/* sd590_fast.cu -- the round of sd590_dev.cu with joins that never read global memory at random and never
 * use atomics on global memory (ASCII only: the platform compiles under an ASCII locale).
 *
 * Steps 0-2 (column order, Gauss-Jordan, Q rows and labels) are those of sd590_dev.cu.
 *   3. Level 1: every thread enumerates a range of base vector numbers of each half.  The base vectors are
 *      counted into regions by the lowest KBITS bits of their Q labels (counters in shared memory) and then
 *      written region by region, each with its label (8 bytes).  A warp joins region b of the left table with
 *      the regions b ^ alpha and b ^ (alpha ^ s_a) of the right table through a small hash table in shared
 *      memory and keeps the pairs whose labels agree exactly: the elements of T1 and of T2, each stored as
 *      its two packed supports (8 bytes).
 *   4. Every projection writes T1 and T2 straight into REG2 regions of CAP places, by the highest bits of the
 *      projected residual label; the other label bits (the sub-bucket) travel in the six free bits of each
 *      word of the record.  The block takes the regions in order: the image of each element on the first 64
 *      residual rows is the sum of the P columns at its positions (32-bit loads), the T1 part goes into
 *      shared memory sorted by sub-bucket, and the T2 part meets the T1 elements of its sub-bucket.  A
 *      collision (e1, e2) whose residual weight on those rows leaves room is weighed exactly from its supports:
 *      x = x1 + x2 as a window vector, y = s_m + P x.
 *
 * Modes, prescribed inputs and compile-time parameters are those of sd590_dev.cu, except that TBL and TBJ are
 * not used, LAM must be at most RBITS + 12, RBITS (default min(LAM, 6)) gives REG2 = 2^RBITS regions and CAP
 * (at most 4096) their size.  Per block the kernel needs AL + BL u64 for the two base tables in region order,
 * 2 * LTC u64 for T1 and T2 and 2 * REG2 * CAP u64 for the regions of the projections.
 * Dynamic shared memory: that of sd590_dev.cu plus 64 KiB for the joins.
 * Dump of mode 1: the words out[0 .. 16 + 2 M + M NW + NW + A1 + NPJ LAM + 8) as in sd590_dev.cu; then
 *   out[D_T1 + i]                  element i of T1 ; out[D_T2 + i]  element i of T2   (one word each)
 *   out[D_C + 4 c], [+1], [+2], [+3]   e1, e2, projection, passes the weight check
 */

typedef unsigned long long u64;
typedef unsigned int u32;
typedef unsigned short u16;

#define M (N / 2)
#define NW ((M + 63) / 64)
#define NWN ((N + 63) / 64)
#define WIN (M + A1)
#define XW ((WIN + 63) / 64)
#define RW (1 + XW + NW)
#define H0 (WIN / 2)
#define H1 (WIN - H0)
#define MR (M - A1)
#define NWARP (NT / 32)
#define AL ((u64)1 + H0 + (BW >= 2 ? (u64)H0 * (H0 - 1) / 2 : 0) + (BW >= 3 ? (u64)H0 * (H0 - 1) * (H0 - 2) / 6 : 0))
#define BL ((u64)1 + H1 + (BW >= 2 ? (u64)H1 * (H1 - 1) / 2 : 0) + (BW >= 3 ? (u64)H1 * (H1 - 1) * (H1 - 2) / 6 : 0))
#define QKEYM ((A1 >= 32) ? ~0u : ((1u << A1) - 1u))
#define PKEYM ((LAM >= 32) ? ~0u : ((1u << LAM) - 1u))
#define D_PIV 16
#define D_OUT (D_PIV + M)
#define D_Q (D_OUT + M)
#define D_S (D_Q + M * NW)
#define D_RA (D_S + NW)
#define D_PR (D_RA + A1)
#define D_T1 (D_PR + NPJ * LAM + 8)
#define D_T2 (D_T1 + (u64)LTC)
#define D_C (D_T2 + (u64)LTC)
#ifndef DBGBLK
#define DBGBLK 0                        /* the block that dumps in modes 1 and 6 */
#endif
#define KBITS (A1 < 12 ? A1 : 12)        /* label bits that form the regions of level 1 */
#define KBM (((u32)1 << KBITS) - 1u)
#define REG1 ((u32)1 << KBITS)
#ifndef RBITS
#define RBITS (LAM < 6 ? LAM : 6)        /* high label bits that form the regions of a projection */
#endif
#define REG2 ((u32)1 << RBITS)
#define SBITS (LAM - RBITS)              /* the other label bits, resolved inside a region */
#define SB ((u32)1 << SBITS)
#define SBM (SB - 1u)
#ifndef CAP
#define CAP 1536u                        /* places per region of a projection (T1 must fit in shared memory) */
#endif
#define SE 2048u                         /* T1 elements of a region that fit in shared memory (16 bytes each) */
#ifndef FILTERALL
#define FILTERALL 0                       /* 1: the statistical filter on the residual rows also in the checking modes */
#endif
/* a support word: bits 0-1 its size, then three positions of 8 bits (bits 2-25), counted from the first
 * position of its half.  Bits 26-31 are free: a region
 * record carries there six bits of the number of its sub-bucket (at most 12 bits, in its two words). */
#define PACKK(e, k) ((e) | ((u64)((k) & 63u) << 26) | ((u64)(((k) >> 6) & 63u) << 58))
#define KOF(e) ((u32)(((e) >> 26) & 63u) | (u32)((((e) >> 58) & 63u) << 6))
#define KMASK (~((63ULL << 26) | (63ULL << 58)))      /* the bits of the support itself */
static_assert(H0 <= 256 && H1 <= 256 && SBITS <= 12, "halves of at most 256 positions; sub-bucket numbers of at most 12 bits");
static_assert(CAP <= NT, "one element of a region per thread");
static_assert((CAP & 3u) == 0u, "a multiple of four elements per region (16-byte aligned images)");
/* numbers of T1 elements indexed per sub-bucket: enough for a region of CAP elements even where a sub-bucket
 * holds many (a sub-bucket with more is met by a scan of the region) */
#define IDXC (((SB) >= 2u * (CAP)) ? 1u : (((CAP) + (SB) - 1u) / (SB) < 2u ? 16u : (((CAP) + (SB) - 1u) / (SB) < 4u ? 16u : (4u * ((CAP) + (SB) - 1u) / (SB)))))
#define SPIW 12                            /* 32-bit words per column of a P block: columns of 16 bytes aligned */
static_assert(2 * NW <= SPIW, "at most 384 residual rows with the fast kernel");
#define SH ((u32 *)(SQC + M * NW + 16 * NW + ((M * NW) & 1)))     /* shared memory of the joins, after the columns: 16-byte aligned */

extern __shared__ u64 dyn[];              /* M * SPIW / 2 + M * NW + 16 * NW words, then a word of padding when M * NW is odd */
#define SPI ((u32 *)dyn)                  /* the P blocks of the columns (Q rows cleared): column p at SPI + p * SPIW */
#define SQC (dyn + (M * SPIW) / 2)        /* the M outside columns after the elimination, all M rows */
#define SPV (SQC + M * NW)                /* the candidate columns of the current block */
#define SU (SPV + 8 * NW)                 /* their row-operation vectors u_s (candidate s without its pivot bit) */

__shared__ u16 sPivCol[M], sOutCol[M], sAllow[M], sRaRow[A1], sResRow[MR], sRowOf[8], sProj[LAM];
__shared__ u32 SQ[WIN], PJ[WIN], sSa, sTgt, sAlpha, sEpJ, sForcedL, sForcedR;
__shared__ u64 sTaken[NW], sRa[NW], sSm[NW], sT[NW], sX0[XW], sR0[NW], sSolX[XW], sSolR[NW];
__shared__ u32 sBlk[64];                  /* warp sums of the counter scans (at most 64 warps) */
static_assert(NWARP <= 64, "at most 64 warps per block");
__shared__ u64 sDbgX[8];                  /* timers of the steps of a region, with -DDBGREG */
__shared__ long long sDbgT;       /* fine timers of a region, with -DTIMERSPLIT */
__shared__ u64 sTim[8], sCnt[7];          /* cycle counts of the phases; counts of the block (see the end) */
__shared__ u32 sNAtt, sNUse, sNRank, sNAbort, sNRS, sNRT, sNOv;     /* rounds of the block, by kind */
__shared__ int sWCnt[NWARP], sT1, sT2, sAbort, sSol, sNPiv, sDSn, sFail6, sCand, sHitC, sTgtC, sBadC, sTgtRound, sRepN, sFound, sLock;

#ifndef STAGE
#define STAGE 0
#endif
/* stage markers for debugging (pb[14]), only with -DSTAGE=1 */
#define MARK(v) do { if (STAGE && tid == 0) { dbg[bid] = (u64)(v); __threadfence(); } } while (0)
#ifndef CUTAT
#define CUTAT 0
#endif
#define CUT(k) do { if (CUTAT == (k)) return; } while (0)       /* debugging: stop after phase k */
static __device__ __forceinline__ int imin(int a, int b) { return a < b ? a : b; }
static __device__ __forceinline__ u64 sm64(u64 z) {
    z += 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static __device__ __forceinline__ u64 rnd(u64 seed, u32 round, int i, int tag) {
    return sm64(sm64(seed + (u64)i * 0xC2B2AE3D27D4EB4FULL + (u64)tag * 0x165667B19E3779F9ULL) + (u64)round * 0x27220A95ULL);
}
/* the next value below `limit` on the orbit of a two-round Feistel permutation of 2^(HB+LB) values; for x
 * below `limit` this is a bijection of [0, limit) (cycle walking) */
static __device__ __forceinline__ int walk(u64 k0, u64 k1, int HB, int LB, int x, int limit) {
    int v = x;
    do {
        const int lo = v & ((1 << HB) - 1), hi = v >> HB;
        const int f1 = (int)(sm64(k0 + (u64)lo * 0x9E3779B97F4A7C15ULL) >> 59) & ((1 << LB) - 1);
        const int mid = hi ^ f1;
        const int f2 = (int)(sm64(k1 + (u64)mid * 0xC2B2AE3D27D4EB4FULL) >> 59) & ((1 << HB) - 1);
        v = (mid << HB) | (lo ^ f2);
    } while (v >= limit);
    return v;
}
/* rank p in lexicographic order of the pairs x1 < x2:  p = x2 (x2 - 1) / 2 + x1 */
static __device__ __forceinline__ void unrank2(int p, int *x1, int *x2) {
    int c = (int)((sqrt((double)(8 * p + 1)) + 1.0) * 0.5);
    while (c * (c + 1) / 2 <= p) ++c;
    while (c * (c - 1) / 2 > p) --c;
    *x2 = c;
    *x1 = p - c * (c - 1) / 2;
}
/* rank p of the triples x1 < x2 < x3 (x3 >= 2):  p = C(x3, 3) + C(x2, 2) + x1 */
static __device__ __forceinline__ void unrank3(int p, int *x1, int *x2, int *x3) {
    int c = (int)(cbrt((double)(6 * p)) + 0.5);
    if (c < 2) c = 2;
    while ((u64)(c + 1) * c * (c - 1) / 6 <= (u64)p) ++c;    /* c is the least x3 with C(x3 + 1, 3) > p */
    while (c > 2 && (u64)c * (c - 1) * (c - 2) / 6 > (u64)p) --c;
    unrank2(p - (int)((u64)c * (c - 1) * (c - 2) / 6), x1, x2);
    *x3 = c;
}
/* base vector number idx of a half of length h at window offset `off`, as a packed support */
static __device__ __forceinline__ u32 decode(int idx, int h, int off) {
    if (idx == 0) return 0u;
    --idx;
    if (idx < h) { const u32 p = (u32)(off + idx); return 1u | (p << 2) | (p << 10) | (p << 18); }
    idx -= h;
    int p, q, r;
    if (BW >= 2) {
        const int np = h * (h - 1) / 2;
        if (idx < np) { unrank2(idx, &p, &q); return 2u | ((u32)(off + p) << 2) | ((u32)(off + q) << 10); }
        idx -= np;
    }
    unrank3(idx, &p, &q, &r);
    return 3u | ((u32)(off + p) << 2) | ((u32)(off + q) << 10) | ((u32)(off + r) << 18);
}
static __device__ __forceinline__ u32 labOf(u32 ps, const u32 *lab) {       /* a base vector of the left half */
    const u32 sz = ps & 3u;
    u32 x = 0u;
    if (sz) {                                 /* the three loads are issued together */
        const u32 l0 = lab[(ps >> 2) & 255u];
        const u32 l1 = (sz > 1u) ? lab[(ps >> 10) & 255u] : 0u;
        const u32 l2 = (sz > 2u) ? lab[(ps >> 18) & 255u] : 0u;
        x = l0 ^ l1 ^ l2;
    }
    return x;
}
/* the rank of this thread among those with `flag`, in thread order, and their number (all threads call it).
 * A barrier follows the reading of the counts, so that the next call cannot overwrite them while slower
 * warps are still reading */
static __device__ __forceinline__ int rankFlag(bool flag, int warp, int lane, int *total) {
    const unsigned m = __ballot_sync(0xFFFFFFFFu, flag);
    if (lane == 0) sWCnt[warp] = __popc(m);
    __syncthreads();
    int base = 0, t = 0;
    for (int w = 0; w < NWARP; ++w) t += sWCnt[w];
    for (int w = 0; w < warp; ++w) base += sWCnt[w];
    *total = t;
    __syncthreads();
    return base + __popc(m & ((1u << lane) - 1u));
}
static __device__ __forceinline__ u32 labOf(u64 e, const u32 *lab) {
    const u32 a = (u32)e, b = (u32)(e >> 32), sa = a & 3u, sb = b & 3u;
    u32 x = 0u;
    if (sa | sb) {                            /* up to six loads, all issued together */
        const u32 a0 = (sa > 0u) ? lab[(a >> 2) & 255u] : 0u, a1 = (sa > 1u) ? lab[(a >> 10) & 255u] : 0u, a2 = (sa > 2u) ? lab[(a >> 18) & 255u] : 0u;
        const u32 b0 = (sb > 0u) ? lab[H0 + ((b >> 2) & 255u)] : 0u, b1 = (sb > 1u) ? lab[H0 + ((b >> 10) & 255u)] : 0u, b2 = (sb > 2u) ? lab[H0 + ((b >> 18) & 255u)] : 0u;
        x = (a0 ^ a1 ^ a2) ^ (b0 ^ b1 ^ b2);
    }
    return x;
}
/* exclusive scan of n counters in shared memory (n a multiple of 32, at most NT times 32): afterwards
 * c[i] is the first free place of bucket i.  Every thread scans its part, then the warp sums by shuffles,
 * then the sums of the warps: no long chain of dependent shared memory operations */
static __device__ __forceinline__ void scanShared(u32 *c, u32 n, int tid) {
    const int lane = tid & 31, w = tid >> 5;
    if (n < 32u) {
        if (tid < 32) {
            const u32 v = (tid < (int)n) ? c[tid] : 0u;
            u32 inc = v;
#pragma unroll
            for (int d = 1; d < 32; d <<= 1) { const u32 o = __shfl_up_sync(0xFFFFFFFFu, inc, d); if (tid >= d) inc += o; }
            if (tid < (int)n) c[tid] = inc - v;
        }
        __syncthreads();
        return;
    }
    const u32 per = (n + (u32)NT - 1u) / (u32)NT;          /* counters per thread: one when n <= NT */
    const u32 base = (u32)tid * per;
    const bool work = base < n;
    u32 sum = 0u;
    if (work) {
        for (u32 i = 0u; i < per; ++i) { const u32 v = c[base + i]; c[base + i] = sum; sum += v; }
    }
    u32 inc = sum;
#pragma unroll
    for (int d = 1; d < 32; d <<= 1) { const u32 o = __shfl_up_sync(0xFFFFFFFFu, inc, d); if (lane >= d) inc += o; }
    const u32 excl = inc - sum;
    if (work && excl) { for (u32 i = 0u; i < per; ++i) c[base + i] += excl; }
    if (lane == 31) sBlk[w] = inc;                         /* the sum of the warp (zero for a warp without work) */
    __syncthreads();
    const u32 nw = (n + per * 32u - 1u) / (per * 32u);     /* warps with work */
    if (tid < 32) {
        const u32 v = ((u32)tid < nw) ? sBlk[tid] : 0u;
        u32 inc2 = v;
#pragma unroll
        for (int d = 1; d < 32; d <<= 1) { const u32 o = __shfl_up_sync(0xFFFFFFFFu, inc2, d); if (tid >= d) inc2 += o; }
        sBlk[tid] = inc2 - v;
    }
    __syncthreads();
    if (work) {
        const u32 off = sBlk[w];
        if (off) { for (u32 i = 0u; i < per; ++i) c[base + i] += off; }
    }
    __syncthreads();
}
/* the slots of the window vector x = x1 + x2 of a candidate: slot k < 12 is the position k % 3 of the
 * support k / 3, used when that position is below the size of the support.  With a constant k the slots
 * stay in registers. */
#define PSLOT(k) ((int)((ps[k / 3] >> (2 + 8 * (k % 3))) & 255u) + ((((k) / 3) & 1) ? H0 : 0))   /* a window position: words 1 and 3 are the right halves */
#define PUSED(k) ((u32)(k % 3) < (ps[k / 3] & 3u))
/* four 32-bit words WA .. WA + 3 of the P image of the window vector of a list element: the sum of the P
 * columns at its at most six positions below M, each read with one 16-byte load.  Words beyond the residual
 * rows are zero; the unit columns of the window have no P block.  Two sums, so that the loads overlap. */
template <int WA>
static __device__ __forceinline__ void imageWords(u64 e, u32 *r) {
    u32 ps[2];
    ps[0] = (u32)e; ps[1] = (u32)(e >> 32);
    u32 a0 = 0u, a1 = 0u, a2 = 0u, a3 = 0u, b0 = 0u, b1 = 0u, b2 = 0u, b3 = 0u;
#pragma unroll
    for (int k = 0; k < 6; ++k) {
        if (PUSED(k)) {
            const int pos = PSLOT(k);
            if (pos < M) {
                const u32 *c = SPI + (size_t)pos * SPIW + WA;
                u32 c0, c1, c2, c3;
                if (WA + 4 <= 2 * NW) {
                    const uint4 v = *(const uint4 *)c;          /* one 16-byte load */
                    c0 = v.x; c1 = v.y; c2 = v.z; c3 = v.w;
                } else {                                       /* fewer than four words left in the column */
                    c0 = (WA < 2 * NW) ? c[0] : 0u; c1 = (WA + 1 < 2 * NW) ? c[1] : 0u;
                    c2 = (WA + 2 < 2 * NW) ? c[2] : 0u; c3 = (WA + 3 < 2 * NW) ? c[3] : 0u;
                }
                if (k & 1) { b0 ^= c0; b1 ^= c1; b2 ^= c2; b3 ^= c3; } else { a0 ^= c0; a1 ^= c1; a2 ^= c2; a3 ^= c3; }
            }
        }
    }
    r[0] = a0 ^ b0; r[1] = a1 ^ b1; r[2] = a2 ^ b2; r[3] = a3 ^ b3;
}
/* the exact weight of a candidate whose weight on the first 256 residual rows is h: the remaining rows and
 * the window part x1 + x2.  Returns the weight.  A function of its own: it runs for about one collision in
 * 6,000 and its arrays must not cost registers in the loop over the candidates. */
static __device__ __noinline__ int deepExact(u64 e1, u64 e2, int h) {
    const u32 *sm = (const u32 *)sSm;          /* the syndrome, in 32-bit words */
    u32 x[4], y[4];
    imageWords<8>(e2, x);
    imageWords<8>(e1, y);
#pragma unroll
    for (int w = 0; w < 4; ++w) if (8 + w < 2 * NW) x[w] ^= sm[8 + w];
    h += __popc(x[0] ^ y[0]) + __popc(x[1] ^ y[1]) + __popc(x[2] ^ y[2]) + __popc(x[3] ^ y[3]);   /* all the residual rows */
    u64 xw[XW];
#pragma unroll
    for (int wd = 0; wd < XW; ++wd) xw[wd] = 0ULL;
#pragma unroll
    for (int k = 0; k < 12; ++k) {
        const u32 pw = (k < 6) ? (u32)((k < 3) ? e1 : (e1 >> 32)) : (u32)((k < 9) ? e2 : (e2 >> 32));
        const int kk = (k < 6) ? k : k - 6;
        if ((u32)(kk % 3) < (pw & 3u)) {
            const int pos = ((int)((pw >> (2 + 8 * (kk % 3))) & 255u)) + (((kk / 3) & 1) ? H0 : 0);
            xw[pos >> 6] ^= 1ULL << (pos & 63);
        }
    }
#pragma unroll
    for (int wd = 0; wd < XW; ++wd) h += __popcll(xw[wd]);      /* the window part: x1 + x2 */
    return h;
}

/* the number of the q-th element of the sub-bucket k of a region whose T1 part has na elements, when the
 * sub-bucket has more than the index holds: a scan.  Rare (small instances only), a function of its own. */
static __device__ __noinline__ u32 scanSlot(u32 k, u32 q, u32 na, const u64 *ev) {
    u32 seen = 0u;
    for (u32 idx = 0u; idx < na; ++idx) {
        if (KOF(ev[idx]) == k) { if (seen++ == q) return idx; }
    }
    return 0u;
}

/* the exact weight of a candidate (e1 in T1, e2 in T2) that passed the test on the first words: xv = x1 + x2
 * as a window vector, yv = s_m + P(x1 + x2) over the residual rows.  Returns wt(x) + wt(yv).  A function of
 * its own: it runs for about one candidate in ten millions and must not cost registers in the join. */
static __device__ __noinline__ int fullWeight(u64 e1, u64 e2, u64 *xv, u64 *yv) {
    u32 ps[4];
    ps[0] = (u32)e1; ps[1] = (u32)(e1 >> 32); ps[2] = (u32)e2; ps[3] = (u32)(e2 >> 32);
#pragma unroll
    for (int wd = 0; wd < XW; ++wd) xv[wd] = 0ULL;
#pragma unroll
    for (int k = 0; k < 12; ++k) if (PUSED(k)) { const int pos = PSLOT(k); xv[pos >> 6] ^= 1ULL << (pos & 63); }
    int tot = 0;
#pragma unroll
    for (int wd = 0; wd < XW; ++wd) tot += __popcll(xv[wd]);
#pragma unroll
    for (int wd = 0; wd < NW; ++wd) {
        u64 y = sSm[wd];
#pragma unroll
        for (int k = 0; k < 12; ++k) if (PUSED(k)) {
            const int pos = PSLOT(k);
            if (pos < M) {
                const u32 *c = SPI + (size_t)pos * SPIW;
                y ^= (u64)c[2 * wd] | ((u64)((2 * wd + 1 < 2 * NW) ? c[2 * wd + 1] : 0u) << 32);
            }
        }
        yv[wd] = y;
        tot += __popcll(y);
    }
    return tot;
}

/* the base vectors of one half (h positions from window offset off) with numbers in [i0, i1), in order,
 * each passed to body(packed support, Q label).  The first number of every kind is unranked once, the
 * others follow by counting. */
template <class F>
static __device__ __forceinline__ void enumerateHalf(int off, int h, u64 i0, u64 i1, F body) {
    const u64 nU = 1u + (u64)h, nP = nU + (u64)h * (h - 1) / 2;
    if (i0 == 0u) body(0u, 0u);
    for (u64 i = (i0 > 1u) ? i0 : 1u; i < ((i1 < nU) ? i1 : nU); ++i) {
        const u32 p = (u32)((int)i - 1);
        body(1u | (p << 2) | (p << 10) | (p << 18), SQ[off + p]);               /* positions of the half */
    }
    if (BW >= 2) {
        const u64 a = (i0 > nU) ? i0 : nU, b = (i1 < nP) ? i1 : nP;
        if (a < b) {
            int p, q;
            unrank2((int)(a - nU), &p, &q);
            for (u64 i = a; i < b; ++i) {
                body(2u | ((u32)p << 2) | ((u32)q << 10), SQ[off + p] ^ SQ[off + q]);
                if (++p == q) { p = 0; ++q; }
            }
        }
    }
    if (BW >= 3) {
        const u64 nT = nP + (u64)h * (h - 1) * (h - 2) / 6;
        const u64 a = (i0 > nP) ? i0 : nP, b = (i1 < nT) ? i1 : nT;
        if (a < b) {
            int p, q, r;
            unrank3((int)(a - nP), &p, &q, &r);
            for (u64 i = a; i < b; ++i) {
                body(3u | ((u32)p << 2) | ((u32)q << 10) | ((u32)r << 18), SQ[off + p] ^ SQ[off + q] ^ SQ[off + r]);
                if (++p == q) { p = 0; ++q; if (q == r) { q = 1; ++r; } }
            }
        }
    }
}

/* the dump of a collision in mode 1 (e1, e2, the projection); returns its number, or -1 */
static __device__ __noinline__ int dumpCollision(u64 e1, u64 e2, int j, u64 *out) {
    const int dc = atomicAdd(&sCand, 1);
    if (dc < CANDCAP) {
        out[D_C + 4 * dc] = e1; out[D_C + 4 * dc + 1] = e2; out[D_C + 4 * dc + 2] = (u64)j; out[D_C + 4 * dc + 3] = 0ULL;
    }
    return dc;
}
/* a collision (e1 in T1, e2 in T2) whose first words left room for the weight: the exact weight, then the
 * bookkeeping of a candidate.  A function of its own: it runs for one collision in about two millions, and
 * its pointers and arrays must not cost registers in the loop over the collisions. */
static __device__ __noinline__ void candidate(u64 e1, u64 e2, int dc, int mode, bool hasTarget, u32 myRound, int bid,
                                              u64 *dsbuf, u64 *rep, u64 *out) {
    u64 xv[XW], yv[NW];
    if (fullWeight(e1, e2, xv, yv) > W) return;
    u64 *const DS = dsbuf + (size_t)bid * (size_t)DCAP * RW;
    u64 *const RP = rep + (size_t)bid * (size_t)DSREP * (NWN + 1);
                                const u32 q = labOf(e1, SQ) ^ labOf(e2, SQ);
                                if (q != sSa) { atomicAdd(&sCnt[4], 1ULL); if (mode == 1) atomicAdd(&sBadC, 1); }
                                else {
                                    atomicAdd(&sCnt[2], 1ULL);
                                    if (mode == 1 && dc >= 0 && dc < CANDCAP) out[D_C + 4 * dc + 3] = 1ULL;
                                    bool isTgt = false;
                                    if (hasTarget) {
                                        isTgt = true;
#pragma unroll
                                        for (int wd = 0; wd < XW; ++wd) if (xv[wd] != sX0[wd]) isTgt = false;
#pragma unroll
                                        for (int wd = 0; wd < NW; ++wd) if (yv[wd] != sR0[wd]) isTgt = false;
                                        if (isTgt) { atomicAdd(&sCnt[3], 1ULL); sTgtRound = 1; if (mode == 1) atomicAdd(&sTgtC, 1); }
                                    }
                                    if (mode == 0) {
                                        if (atomicCAS(&sSol, 0, 1) == 0) {
#pragma unroll
                                            for (int wd = 0; wd < XW; ++wd) sSolX[wd] = xv[wd];
#pragma unroll
                                            for (int wd = 0; wd < NW; ++wd) sSolR[wd] = yv[wd];
                                        }
                                    } else {
                                        while (atomicCAS(&sLock, 0, 1) != 0) { }   /* one new solution at a time */
                                        bool known = false;
                                        for (int k2 = 0; k2 < sDSn; ++k2) {
                                            const u64 *d = DS + (size_t)k2 * RW;
                                            bool same = true;
                                            for (int wd = 0; wd < XW && same; ++wd) same = (d[1 + wd] == xv[wd]);
                                            for (int wd = 0; wd < NW && same; ++wd) same = (d[1 + XW + wd] == yv[wd]);
                                            if (same) { known = true; break; }
                                        }
                                        if (!known && sDSn < DCAP) {     /* a new distinct solution is stored and counted */
                                            atomicAdd(&sCnt[0], 1ULL);
                                            u64 *d = DS + (size_t)sDSn * RW;
                                            d[0] = 0ULL;
#pragma unroll
                                            for (int wd = 0; wd < XW; ++wd) d[1 + wd] = xv[wd];
#pragma unroll
                                            for (int wd = 0; wd < NW; ++wd) d[1 + XW + wd] = yv[wd];
                                            sDSn++;
                                            if (sRepN < DSREP) {              /* to the host, in original coordinates */
                                                u64 ev[NWN];
#pragma unroll
                                                for (int wd = 0; wd < NWN; ++wd) ev[wd] = 0ULL;
#pragma unroll
                                                for (int wd = 0; wd < XW; ++wd) {
                                                    u64 z = xv[wd];
                                                    while (z) {
                                                        const int b2 = __ffsll(z) - 1, pp = (wd << 6) + b2;
                                                        const int c = (pp < M) ? (int)sOutCol[pp] : (int)sPivCol[sRaRow[pp - M]];
                                                        ev[c >> 6] |= 1ULL << (c & 63);
                                                        z &= z - 1ULL;
                                                    }
                                                }
#pragma unroll
                                                for (int wd = 0; wd < NW; ++wd) {
                                                    u64 z = yv[wd];
                                                    while (z) {
                                                        const int b2 = __ffsll(z) - 1, c = (int)sPivCol[(wd << 6) + b2];
                                                        ev[c >> 6] |= 1ULL << (c & 63);
                                                        z &= z - 1ULL;
                                                    }
                                                }
                                                u64 *rp = RP + (size_t)sRepN * (NWN + 1);
#pragma unroll
                                                for (int wd = 0; wd < NWN; ++wd) rp[wd] = ev[wd];
                                                rp[NWN] = (u64)myRound | ((u64)bid << 32);
                                                sRepN++;
                                            }
                                        }
                                        __threadfence_block();
                                        sLock = 0;
                                    }
                                }
}

extern "C" __global__ void __launch_bounds__(NT)
proj_kernel(const u64 * __restrict__ HC, const u64 * __restrict__ S,
            u32 * __restrict__ unused, u64 * __restrict__ basev, u64 * __restrict__ T1, u64 * __restrict__ T2,
            u64 * __restrict__ T1s, u64 * __restrict__ dsbuf, u64 * __restrict__ rep,
            u64 * __restrict__ res, u32 * __restrict__ st, u32 * __restrict__ stop,
            u64 * __restrict__ prof, u64 * __restrict__ out,
            const u32 * __restrict__ gperm, const u32 * __restrict__ gin, const u64 * __restrict__ gtarget,
            u64 seed, u32 maxRounds, long long clockLimit, int mode, u64 * __restrict__ dbg)
{
    const int tid = threadIdx.x, lane = tid & 31, warp = tid >> 5;
    const int nblk = gridDim.x, bid = blockIdx.x;
    const int HBc = PB / 2, LBc = PB - HBc, HBr = PRB / 2, LBr = PRB - HBr;
    u32 *stb = st + (size_t)bid * 16;
    u64 *Lreg = basev + (size_t)bid * (size_t)(AL + BL), *Rreg = Lreg + AL;   /* the base tables in region order */
    u64 *L1 = T1 + (size_t)bid * (size_t)LTC;
    u64 *L2 = T2 + (size_t)bid * (size_t)LTC;
    u64 *L1s = T1s + (size_t)bid * (size_t)(2 * REG2 * CAP);   /* the regions of T1 of a projection */
    u64 *L2s = L1s + REG2 * CAP;                             /* those of T2, after them in the same buffer */
    u64 *DS = dsbuf + (size_t)bid * (size_t)DCAP * RW;
    u64 *RP = rep + (size_t)bid * (size_t)DSREP * (NWN + 1);
    u64 *rb = res + (size_t)bid * (2 + NWN);
    u64 *pb = prof + (size_t)bid * 16;
    if (tid == 0) sRepN = 0;
    if (tid < 8) sTim[tid] = 0ULL;
    if (tid < 7) sCnt[tid] = 0ULL;
    if (tid < 8) sDbgX[tid] = 0ULL;
    if (tid == 0) sNAtt = sNUse = sNRank = sNAbort = sNRS = sNRT = sNOv = 0u;
    __syncthreads();
    if ((mode == 1 || mode == 6) && bid != DBGBLK) return;     /* mode 6: block 0 runs on until a false collision */
    const bool prescribed = (mode == 1 || mode == 5);
    const u32 flags = prescribed ? gin[0] : ((mode == 3) ? (gin[0] & 64u) : 0u);   /* the target also in mode 3 */
    const bool hasTarget = ((flags & 64u) != 0u) && (gtarget != nullptr);
    const u32 *ginProj = gin + 2 + A1;

    u32 myRound = stb[0];
    if (prescribed) myRound = (u32)(seed >> 32);          /* the round index travels in the seed */
    seed ^= 0xD6E8FEB86659FD93ULL * (u64)(bid + 1);      /* every block draws its own rounds */
    u32 myColl = 0;                 /* collisions weighed by this thread in the round */
    const long long t0 = clock64();
    long long tp = t0;

    while (true) {
        if (tid == 0) {
            sFound = (*stop != 0u) || (rb[0] != 0ULL) || (!prescribed && (myRound >= maxRounds)) || ((clock64() - t0) > clockLimit);
        }
        __syncthreads();
        if (sFound) break;

        /* ---------- 0. columns of this round ---------- */
        int cOrig = -1;
        u64 col[NW];
        if (tid < N) {
            cOrig = (flags & 1u) ? (int)gperm[(size_t)bid * N + tid]
                                 : walk(rnd(seed, myRound, 201, 3), rnd(seed, myRound, 202, 3), HBc, LBc, tid, N);
#pragma unroll
            for (int wd = 0; wd < NW; ++wd) col[wd] = HC[(size_t)cOrig * NW + wd];
        } else if (tid == N) {
#pragma unroll
            for (int wd = 0; wd < NW; ++wd) col[wd] = S[wd];
        }
        if (tid < NW) sTaken[tid] = 0ULL;
        if (tid == 0) sNPiv = 0;
        __syncthreads();
        tp = clock64();
        MARK(1); CUT(1);

        /* ---------- 1. Gauss-Jordan by blocks of eight pivot columns ---------- */
        int myRow = -1;
        int iter = 0;
        while (true) {
            MARK(100 + iter);
            ++iter;
            bool cand = false;
            if (tid < N) {
#pragma unroll
                for (int wd = 0; wd < NW; ++wd) if (col[wd] & ~sTaken[wd]) { cand = true; break; }
            }
            int tot;
            const int rk = rankFlag(cand, warp, lane, &tot);
            if (tot == 0) break;
            const int ke = imin(8, tot);
            const int slot = (cand && rk < 8) ? rk : -1;
            if (slot >= 0) {                                /* the candidates are published for warp 0 */
#pragma unroll
                for (int wd = 0; wd < NW; ++wd) SPV[slot * NW + wd] = col[wd];
            }
            __syncthreads();
            MARK(20);
            if (warp == 0 && lane < ke) {                 /* the Gauss-Jordan steps of the block's candidates */
                const unsigned mask = (1u << ke) - 1u;
                u64 row[NW], free[NW];
#pragma unroll
                for (int wd = 0; wd < NW; ++wd) row[wd] = SPV[lane * NW + wd];
                int prow = -1;
                for (int s = 0; s < ke; ++s) {
                    /* free rows of every lane: not taken yet, and not chosen by candidates q < s; all lanes of
                     * the mask run the shuffles */
#pragma unroll
                    for (int wd = 0; wd < NW; ++wd) free[wd] = row[wd] & ~sTaken[wd];
                    for (int q = 0; q < s; ++q) {
                        const int pq = __shfl_sync(mask, prow, q);
                        if (pq >= 0) free[pq >> 6] &= ~(1ULL << (pq & 63));
                    }
                    if (lane == s) {                      /* pivot row: the lowest free row with a 1; none: dependent */
                        int r = -1;
#pragma unroll
                        for (int wd = 0; wd < NW; ++wd) if (free[wd]) { r = wd * 64 + __ffsll(free[wd]) - 1; break; }
                        prow = r;
                    }
                    const int rs = __shfl_sync(mask, prow, s);
                    if (rs >= 0) {
                        /* row operation of this pivot: every row r' != rs carrying a 1 of candidate s is XORed
                         * with row rs.  For a column held by a thread that is col ^= col[rs] * u_s, where u_s is
                         * candidate s at this moment without its bit rs.  Here it is applied to the candidates
                         * after s, and u_s is kept for all other columns. */
                        const bool need = (lane > s) && (((row[rs >> 6] >> (rs & 63)) & 1ULL) != 0ULL);
#pragma unroll
                        for (int wd = 0; wd < NW; ++wd) {
                            u64 us = row[wd];
                            if (wd == (rs >> 6)) us &= ~(1ULL << (rs & 63));
                            us = __shfl_sync(mask, us, s);
                            if (need) row[wd] ^= us;
                            if (lane == s) SU[s * NW + wd] = us;
                        }
                    }
                }
#pragma unroll
                for (int wd = 0; wd < NW; ++wd) SPV[lane * NW + wd] = ((prow >= 0) && (wd == (prow >> 6))) ? (1ULL << (prow & 63)) : 0ULL;
                sRowOf[lane] = (u16)((prow >= 0) ? prow : 0xFFFF);
            }
            __syncthreads();
            MARK(30);
            int nAcc = 0;
            for (int q = 0; q < ke; ++q) nAcc += (sRowOf[q] != 0xFFFF) ? 1 : 0;
            if (tid <= N) {
                if (slot >= 0 && sRowOf[slot] != 0xFFFFu) {   /* a pivot column is the unit vector of its row */
#pragma unroll
                    for (int wd = 0; wd < NW; ++wd) col[wd] = SPV[slot * NW + wd];
                    myRow = sRowOf[slot];
                } else {                                 /* the row operations of the block, one pivot after the other */
                    for (int s = 0; s < ke; ++s) {
                        const int r = sRowOf[s];
                        if (r != 0xFFFF && ((col[r >> 6] >> (r & 63)) & 1ULL) != 0ULL) {
#pragma unroll
                            for (int wd = 0; wd < NW; ++wd) col[wd] ^= SU[s * NW + wd];
                        }
                    }
                }
            }
            if (tid < 8 && tid < ke && sRowOf[tid] != 0xFFFF) { const int r = sRowOf[tid]; atomicOr(&sTaken[r >> 6], 1ULL << (r & 63)); }
            if (tid == 0) sNPiv += nAcc;
            __syncthreads();
            MARK(50);
        }
        if (tid == 0) sTim[0] += clock64() - tp;
        MARK(2); CUT(2);
        if (tid == 0) sNAtt++;
        if (sNPiv != M) { if (tid == 0) sNRank++; myRound += nblk; if (prescribed) break; continue; }   /* not full rank */

        /* ---------- 2. Q rows, window, labels ---------- */
        tp = clock64();
        if (myRow >= 0) sPivCol[myRow] = (u16)cOrig;
        if (tid < NW) sRa[tid] = 0ULL;
        {
            const bool isOut = (tid < N) && (myRow < 0);
            int nOut;
            const int o = rankFlag(isOut, warp, lane, &nOut);
            if (isOut) {
                sOutCol[o] = (u16)cOrig;
#pragma unroll
                for (int wd = 0; wd < NW; ++wd) SQC[(size_t)o * NW + wd] = col[wd];
            }
            if (tid == N) {
#pragma unroll
                for (int wd = 0; wd < NW; ++wd) sT[wd] = col[wd];
            }
        }
        if (mode == 2) {                                    /* self-check: pivot columns are unit vectors, others clear */
            __syncthreads();
            if (tid < N) {
                int bad = 0;
                if (myRow >= 0) {
#pragma unroll
                    for (int wd = 0; wd < NW; ++wd) if (col[wd] != ((wd == (myRow >> 6)) ? (1ULL << (myRow & 63)) : 0ULL)) bad++;
                }
                if (bad) atomicAdd(&stb[7], (u32)bad);
            }
            if (tid == 0) { stb[8]++; sNUse++; }
            myRound += nblk;
            if (prescribed) break;
            continue;
        }
        if (flags & 4u) {                                   /* Q rows among the rows whose pivot column carries no target bit */
            bool forb = false;
            if (tid < M && hasTarget) { const u16 c = sPivCol[tid]; forb = ((gtarget[c >> 6] >> (c & 63)) & 1ULL) != 0ULL; }
            int nAllow;
            const int rk = rankFlag((tid < M) && !forb, warp, lane, &nAllow);
            if (tid < M && !forb) sAllow[rk] = (u16)tid;
            __syncthreads();
            if (tid < A1) sRaRow[tid] = sAllow[walk(rnd(seed, myRound, 211, 5), rnd(seed, myRound, 212, 5), HBr, LBr, tid, nAllow)];
        } else if (tid < A1) {
            sRaRow[tid] = (u16)((flags & 2u) ? gin[2 + tid] : walk(rnd(seed, myRound, 211, 5), rnd(seed, myRound, 212, 5), HBr, LBr, tid, M));
        }
        __syncthreads();
        if (tid < A1) atomicOr(&sRa[sRaRow[tid] >> 6], 1ULL << (sRaRow[tid] & 63));
        __syncthreads();
        {
            const bool isRes = (tid < M) && !((sRa[tid >> 6] >> (tid & 63)) & 1ULL);
            int nRes;
            const int rk = rankFlag(isRes, warp, lane, &nRes);
            if (isRes) sResRow[rk] = (u16)tid;
        }
        if (tid == N) {
#pragma unroll
            for (int wd = 0; wd < NW; ++wd) sSm[wd] = sT[wd] & ~sRa[wd];
        }
        if (tid < M) {                                      /* P blocks of the outside columns, Q labels */
            u32 lab = 0u;
            for (int j = 0; j < A1; ++j) { const int r = sRaRow[j]; lab |= (u32)((SQC[(size_t)tid * NW + (r >> 6)] >> (r & 63)) & 1ULL) << j; }
            SQ[tid] = lab;
            {                                               /* the P block in 32-bit words */
                u32 *const dst = SPI + (size_t)tid * SPIW;
                const u32 *const src = (const u32 *)(SQC + (size_t)tid * NW);
#pragma unroll
                for (int w = 0; w < 2 * NW; ++w) {
                    const u32 m = (w & 1) ? (u32)(sRa[w >> 1] >> 32) : (u32)sRa[w >> 1];
                    dst[w] = src[w] & ~m;
                }
            }
        } else if (tid < WIN) {
            SQ[tid] = 1u << (tid - M);
        }
        if (hasTarget) {                                    /* the target in the coordinates of this round */
            if (tid < XW) {
                u64 x = 0ULL;
                for (int b = 0; b < 64; ++b) {
                    const int p = (tid << 6) + b;
                    if (p < WIN) { const int c = (p < M) ? (int)sOutCol[p] : (int)sPivCol[sRaRow[p - M]]; x |= ((gtarget[c >> 6] >> (c & 63)) & 1ULL) << b; }
                }
                sX0[tid] = x;
            }
            if (tid < NW) {
                u64 x = 0ULL;
                for (int b = 0; b < 64; ++b) {
                    const int r = (tid << 6) + b;
                    if (r < M && !((sRa[r >> 6] >> (r & 63)) & 1ULL)) { const int c = (int)sPivCol[r]; x |= ((gtarget[c >> 6] >> (c & 63)) & 1ULL) << b; }
                }
                sR0[tid] = x;
            }
        }
        if (tid == 0 && (flags & 128u) && hasTarget) {       /* forced alpha: the label of one representation */
            u32 pv[2];
            int cnt[2];
            pv[0] = 0u; pv[1] = 0u; cnt[0] = 0; cnt[1] = 0;
            for (int wd = 0; wd < XW; ++wd) {
                u64 z = sX0[wd];
                while (z) {                           /* the lowest BW positions of each half form v */
                    const int b = __ffsll(z) - 1, p = (wd << 6) + b, half = (p >= H0) ? 1 : 0;
                    if (cnt[half] < BW) {
                        pv[half] = (u32)(cnt[half] + 1) | (pv[half] & 0xFFFFFFFCu) | ((u32)(p - half * H0) << (2 + 8 * cnt[half]));
                        cnt[half]++;
                    }
                    z &= z - 1ULL;
                }
            }
            sForcedL = pv[0];
            sForcedR = pv[1];
        }
        if (tid == 0) {
            u32 sa = 0u;
            for (int j = 0; j < A1; ++j) { const int r = sRaRow[j]; sa |= (u32)((sT[r >> 6] >> (r & 63)) & 1ULL) << j; }
            sSa = sa;
            sT1 = 0; sT2 = 0; sAbort = 0; sSol = 0; sDSn = 0; sFail6 = 0; sCand = 0; sHitC = 0; sTgtC = 0; sBadC = 0; sTgtRound = 0; sLock = 0;
            sAlpha = ((flags & 128u) && hasTarget) ? (labOf(sForcedL, SQ) ^ labOf(sForcedR, SQ + H0))
                     : ((flags & 8u) ? (gin[1] & QKEYM) : (u32)(rnd(seed, myRound, 221, 7) & QKEYM));
        }
        __syncthreads();
        if (tid == 0) sTim[1] += clock64() - tp;
        MARK(3); CUT(3);
        if (mode == 1 || mode == 6) {                        /* systematic form and random choices into the dump */
            for (int r = tid; r < M; r += NT) { out[D_PIV + r] = (u64)sPivCol[r]; out[D_OUT + r] = (u64)sOutCol[r]; }
            for (int i = tid; i < M * NW; i += NT) out[D_Q + i] = SQC[i];
            if (tid < NW) out[D_S + tid] = sT[tid];
            if (tid < A1) out[D_RA + tid] = (u64)sRaRow[tid];
            if (tid == 0) { out[0] = (u64)M; out[1] = (u64)myRound; out[7] = (u64)sAlpha; out[12] = (u64)flags; out[14] = (u64)sNPiv; }
        }
        const u32 alpha = sAlpha, sa = sSa;
        const u32 epL = (u32)(myRound % 251u) + 1u;

        /* ---------- 3. level 1: base vectors counted into regions by the lowest KBITS bits of their Q labels ---------- */
        tp = clock64();
        for (u32 i = tid; i < 2 * REG1; i += NT) SH[i] = 0u;
        __syncthreads();
        {
            u32 *const cntL = SH, *const cntR = SH + REG1;
            const u64 perL = (AL + NT - 1) / NT, perB = (BL + NT - 1) / NT;
            const u64 l0 = (u64)tid * perL, l1v = l0 + perL, r0 = (u64)tid * perB, r1v = r0 + perB;
            enumerateHalf(0, H0, l0, (l1v < AL) ? l1v : AL, [&](u32 ps, u32 lab) { atomicAdd(&cntL[lab & KBM], 1u); });
            enumerateHalf(H0, H1, r0, (r1v < BL) ? r1v : BL, [&](u32 ps, u32 lab) { atomicAdd(&cntR[lab & KBM], 1u); });
        }
        __syncthreads();
        scanShared(SH, REG1, tid);
        scanShared(SH + REG1, REG1, tid);
        {
            u32 *const cntL = SH, *const cntR = SH + REG1;
            const u64 perL = (AL + NT - 1) / NT, perB = (BL + NT - 1) / NT;
            const u64 l0 = (u64)tid * perL, l1v = l0 + perL, r0 = (u64)tid * perB, r1v = r0 + perB;
                /* the counters now start the regions */
            enumerateHalf(0, H0, l0, (l1v < AL) ? l1v : AL, [&](u32 ps, u32 lab) { Lreg[atomicAdd(&cntL[lab & KBM], 1u)] = (u64)ps | ((u64)lab << 32); });
            enumerateHalf(H0, H1, r0, (r1v < BL) ? r1v : BL, [&](u32 ps, u32 lab) { Rreg[atomicAdd(&cntR[lab & KBM], 1u)] = (u64)ps | ((u64)lab << 32); });
        }
        __syncthreads();
        MARK(4); CUT(4);
        if (tid == 0) sTim[2] += clock64() - tp;
        tp = clock64();
        /* the counters now end the regions: region b is [b ? counter[b - 1] : 0, counter[b]); an entry is its
         * packed support in its low word and its label in its high word */
        {
            const int w16 = warp & 15;
            u32 *const tab = SH + 2 * REG1 + w16 * 512;      /* one small hash table for each of the first sixteen warps */
            const auto joinRegion = [&](u32 r) {
                const u32 l0 = r ? SH[r - 1] : 0u, l1 = SH[r];
                if (l0 == l1) return;
                for (int which = 0; which < 2; ++which) {   /* T1: label(u) = alpha ^ label(v); T2: with s_a more */
                    const u32 rr = r ^ (((which ? sa : 0u) ^ alpha) & KBM);
                    const u32 r0 = rr ? SH[REG1 + rr - 1] : 0u, r1 = SH[REG1 + rr];
                    if (r0 == r1) continue;
                    const int nl = (int)(l1 - l0), nr = (int)(r1 - r0);
                    const u32 ckey = alpha ^ (which ? sa : 0u);
                    if (nl < 448) {
                        for (int i = lane; i < 512; i += 32) tab[i] = 0u;
                        __syncwarp();
                        for (int i = lane; i < nl; i += 32) {     /* the left vectors of the region, under their label */
                            const u32 key = (u32)(Lreg[l0 + i] >> 32);
                            u32 slot = ((key * 0x9E3779B1u) >> 21) & 511u;
                            while (atomicCAS(&tab[slot], 0u, (u32)(i + 1)) != 0u) slot = (slot + 1) & 511u;
                        }
                        __syncwarp();
                        for (int j = lane; j < nr; j += 32) {     /* the right vectors look up the label they need */
                            const u64 ent = Rreg[r0 + j];
                            const u32 key = (u32)(ent >> 32) ^ ckey;
                            u32 slot = ((key * 0x9E3779B1u) >> 21) & 511u;
                            for (int t = 0; t < 512; ++t) {
                                const u32 e = tab[slot];
                                if (e == 0u) break;
                                const u64 le = Lreg[l0 + (int)e - 1];
                                if ((u32)(le >> 32) == key) {
                                    const int p = atomicAdd(which ? &sT2 : &sT1, 1);
                                    if (p < LTC) (which ? L2 : L1)[p] = (le & 0xFFFFFFFFULL) | ((ent & 0xFFFFFFFFULL) << 32);
                                    else sAbort = 1;
                                }
                                slot = (slot + 1) & 511u;
                            }
                        }
                        __syncwarp();
                    } else {                                        /* a region too large for the table: all pairs */
                        for (int i = lane; i < nl; i += 32) {
                            const u64 le = Lreg[l0 + i];
                            const u32 key = (u32)(le >> 32) ^ ckey;
                            for (int j = 0; j < nr; ++j) {
                                const u64 ent = Rreg[r0 + j];
                                if ((u32)(ent >> 32) != key) continue;
                                const int p = atomicAdd(which ? &sT2 : &sT1, 1);
                                if (p < LTC) (which ? L2 : L1)[p] = (le & 0xFFFFFFFFULL) | ((ent & 0xFFFFFFFFULL) << 32);
                                else sAbort = 1;
                            }
                        }
                    }
                }
            };
            /* The first sixteen warps join the regions whose number is w mod 32 for their w below 16.  After a
             * barrier the warps from the sixteenth on (the same sixteen if there are no others) join the regions
             * with residues 16..31, with the tables of the first sixteen. */
            if (warp < 16) for (u32 r = (u32)w16; r < REG1; r += 32u) joinRegion(r);
            const bool second = (NWARP > 16) ? (warp >= 16) : (warp < 16);
            if (NWARP > 16) __syncthreads();
            if (second) {
                const int m = (NWARP > 16) ? NWARP - 16 : 16;
                for (int t = w16; t < 16; t += m) for (u32 r = 16u + (u32)t; r < REG1; r += 32u) joinRegion(r);
            }
            __syncthreads();                                 /* both lists are complete */
        }
        MARK(5); CUT(5);
        if (tid == 0) sTim[3] += clock64() - tp;
        if (sAbort) { if (tid == 0) sNAbort++; myRound += nblk; if (prescribed) break; continue; }
        const int n1 = sT1, n2 = sT2;
        if (tid == 0) { sCnt[5] += (u64)(unsigned)n1; sCnt[6] += (u64)(unsigned)n2; }
        if (mode == 1 || mode == 6) {
            for (int i = tid; i < n1; i += NT) out[D_T1 + i] = L1[i];
            for (int i = tid; i < n2; i += NT) out[D_T2 + i] = L2[i];
        }

        /* ---------- 4. the projections ---------- */
        tp = clock64();
        /* weight that a candidate may have on 64, 128, 192 and 256 of its residual rows (four tests in a row;
         * the first two on images computed once per list element, the others only for what survives).  The
         * modes that compare sets of collisions with the reference, or count the hits of a planted error, keep
         * every collision whose weight on 256 rows leaves room: a lower bound loses nothing.  The solver keeps
         * 6 of 100 wrong candidates up to the second test, 4 of 1,000 up to the third and 1.5 of 10,000 up to
         * the fourth, and 99.95 of 100 solutions (w = 72, a = 21, lam = 17, M = 295).  What passes is weighed
         * exactly on all the residual rows and on the window.
         */
        int wi1 = 64, wi2 = 128, wi3 = 192, wi4 = W;   /* exact: the weight on 256 residual rows is a lower bound of the weight */
        if (mode == 0 || FILTERALL) {
            if (NW > 2) {
                /* rows that are neither Q rows nor projected rows carry the weight of the residual part of the
                 * solution (about w - 3 ones); a wrong candidate has one half of them set */
                const double f = (double)(M - A1 - LAM) / (double)M;
                double p = (double)(W > 3 ? W - 3 : 1) / (double)(M - A1 - LAM);
                if (p > 1.0) p = 1.0;
                const double q = 1.0 - p, ws = (double)(W > 3 ? W - 3 : 1) / (double)M;
                wi1 = (int)(ws * 64.0 + 4.2 * sqrt(64.0 * f * p * q) + 0.5);
                wi2 = (int)(ws * 128.0 + 3.3 * sqrt(128.0 * f * p * q) + 0.5);
                wi3 = (int)(ws * 192.0 + 4.0 * sqrt(192.0 * f * p * q) + 0.5);
                wi4 = (int)(ws * 256.0 + 4.0 * sqrt(256.0 * f * p * q) + 0.5);
            }
        }
        for (int j = 0; j < NPJ; ++j) {
            if (sSol && mode == 0) break;
            if (tid < LAM) {
                int r;
                if (flags & 16u) r = (int)ginProj[j * LAM + tid];
                else if ((flags & 32u) && j == 0) r = (int)ginProj[tid];
                else r = (int)sResRow[walk(rnd(seed, myRound, 231 + j, 9), rnd(seed, myRound, 231 + j, 10), HBr, LBr, tid, MR)];
                sProj[tid] = (u16)r;
            }
            if (tid == 0 && j == 0 && (flags & 128u) && hasTarget) {   /* projection 0 avoids the target's residual rows */
                const u64 k0 = rnd(seed, myRound, 241, 11), k1 = rnd(seed, myRound, 242, 11);
                int x = 0, found = 0;
                while (found < LAM) {
                    const int r = (int)sResRow[walk(k0, k1, HBr, LBr, x++, MR)];
                    if (!((sR0[r >> 6] >> (r & 63)) & 1ULL)) sProj[found++] = (u16)r;
                }
            }
            __syncthreads();
            if ((mode == 1 || mode == 6) && tid < LAM) out[D_PR + j * LAM + tid] = (u64)sProj[tid];
            for (int p = tid; p < WIN; p += NT) {           /* projected labels of the window columns */
                u32 lab = 0u;
                if (p < M) {
                    const u64 *c = SQC + (size_t)p * NW;
                    for (int i = 0; i < LAM; ++i) { const int r = sProj[i]; lab |= (u32)((c[r >> 6] >> (r & 63)) & 1ULL) << i; }
                }
                PJ[p] = lab;
            }
            if (tid == 0) {
                u32 tg = 0u;
                for (int i = 0; i < LAM; ++i) { const int r = sProj[i]; tg |= (u32)((sT[r >> 6] >> (r & 63)) & 1ULL) << i; }
                sTgt = tg;
                sEpJ = (sEpJ % 65535u) + 1u;
            }
            __syncthreads();
            MARK(600 + j);
            const u32 tgt = sTgt;
            {
                u32 *const sHT = SH;                           /* region counters */
                u32 *const sCnt = SH + 2 * REG2;               /* for each sub-bucket of a region: the number of its T1 elements */
                u16 *const sIdx = (u16 *)(SH + ((2 * REG2 + SB + 3u) & ~3u));   /* for each sub-bucket: the numbers of its first IDXC elements (16-byte aligned) */
                u64 *const sEv = (u64 *)(sIdx + (((u32)SB * IDXC + 7u) & ~7u));   /* the T1 elements of a region, at their number: the record, with its sub-bucket */
                u32 *const sIm = (u32 *)(sEv + CAP);         /* their images: eight words each, 16-byte aligned */
                for (u32 i = tid; i < 2 * REG2; i += NT) sHT[i] = 0u;
                __syncthreads();
                u64 nx[4];                                            /* the entries of the next group, loaded one group ahead */
                bool nok[4];
                const auto loadGroup = [&](u32 base, int n, const u64 *L) {
#pragma unroll
                    for (int q = 0; q < 4; ++q) {
                        const u32 idx = base + (u32)(q * NT) + (u32)tid;
                        nok[q] = idx < (u32)n;
                        if (nok[q]) nx[q] = L[idx];
                    }
                };
                loadGroup(0u, n1, L1);
                for (u32 base = 0; base < (u32)n1; base += (u32)(4 * NT)) {     /* T1 goes straight into its regions, with its sub-bucket */
                    u64 v[4];
                    bool ok[4];
#pragma unroll
                    for (int q = 0; q < 4; ++q) { v[q] = nx[q]; ok[q] = nok[q]; }
                    if (base + (u32)(4 * NT) < (u32)n1) loadGroup(base + (u32)(4 * NT), n1, L1);
#pragma unroll
                    for (int q = 0; q < 4; ++q) {
                        if (!ok[q]) continue;
                        const u32 lab = labOf(v[q], PJ);
                        const u32 t = atomicAdd(&sHT[lab >> SBITS], 1u);
                        if (t < CAP) L1s[(size_t)(lab >> SBITS) * CAP + t] = PACKK(v[q], lab & SBM);
                        else sAbort = 1;
                    }
                }
                loadGroup(0u, n2, L2);
                for (u32 base = 0; base < (u32)n2; base += (u32)(4 * NT)) {     /* T2 likewise, by the label it must meet */
                    u64 v[4];
                    bool ok[4];
#pragma unroll
                    for (int q = 0; q < 4; ++q) { v[q] = nx[q]; ok[q] = nok[q]; }
                    if (base + (u32)(4 * NT) < (u32)n2) loadGroup(base + (u32)(4 * NT), n2, L2);
#pragma unroll
                    for (int q = 0; q < 4; ++q) {
                        if (!ok[q]) continue;
                        const u32 lab = labOf(v[q], PJ) ^ tgt;
                        const u32 t = atomicAdd(&sHT[REG2 + (lab >> SBITS)], 1u);
                        if (t < CAP) L2s[(size_t)(lab >> SBITS) * CAP + t] = PACKK(v[q], lab & SBM);
                        else sAbort = 1;
                    }
                }
                __syncthreads();
                if (tid == 0) sTim[5] += clock64() - tp;
#ifdef DBGREG
                if (tid == 0) sDbgX[6] += clock64() - tp;
#endif
                {
                    const u32 *const sm = (const u32 *)sSm;          /* the syndrome, in 32-bit words */
                    const u32 s0 = sm[0], s1 = (2 * NW > 1) ? sm[1] : 0u, s2 = (2 * NW > 2) ? sm[2] : 0u, s3 = (2 * NW > 3) ? sm[3] : 0u;
                    u64 a0 = 0ULL, c0 = 0ULL;                            /* what this thread reads of a region: loaded one region ahead */
                    u32 na1 = 0u, nc1 = 0u;
                    const u32 idx0 = (u32)tid;                            /* the number of this thread's element of a region */
                    {                                            /* the first region */
                        na1 = (sHT[0] < CAP) ? sHT[0] : CAP; nc1 = (sHT[REG2] < CAP) ? sHT[REG2] : CAP;
                        if (idx0 < na1) a0 = L1s[idx0];
                        if (idx0 < nc1) c0 = L2s[idx0];
                    }
                    const auto probe = [&](u64 e2, u32 k, u32 na) { /* inlined: its arguments are registers */
                        u32 im[8];                                /* the image of e2 with the syndrome, on 256 residual rows */
                        const u32 *const sm = (const u32 *)sSm;
                        imageWords<0>(e2, im);
                        imageWords<4>(e2, im + 4);
#pragma unroll
                        for (int w = 0; w < 8; ++w) if (w < 2 * NW) im[w] ^= sm[w];
                        const u32 cnt = sCnt[k];                 /* elements of T1 in this sub-bucket */
                        const bool indexed = cnt <= (u32)IDXC;
                        const bool together = ((IDXC & 7u) == 0u);    /* the numbers of eight elements can be read at once */
                        const auto cand = [&](u32 slot) {          /* one T1 element of the sub-bucket against e2: four tests on loaded words */
                            const uint4 a = *(const uint4 *)(sIm + 8 * slot), b = *(const uint4 *)(sIm + 8 * slot + 4);
                            int h = __popc(im[0] ^ a.x) + __popc(im[1] ^ a.y);                            /* the weight on 64 residual rows */
                            myColl++;
                            const int dc = (mode == 1) ? dumpCollision(sEv[slot] & KMASK, e2, j, out) : -1;   /* the checking modes dump every collision */
                            if (h > wi1) return;
                            h += __popc(im[2] ^ a.z) + __popc(im[3] ^ a.w);                            /* ... on 128 */
                            if (h > wi2) return;
                            h += __popc(im[4] ^ b.x) + __popc(im[5] ^ b.y);                            /* ... on 192 */
                            if (h > wi3) return;
                            h += __popc(im[6] ^ b.z) + __popc(im[7] ^ b.w);                            /* ... and on 256 */
                            if (h > wi4) return;
                            const u64 e1 = sEv[slot] & KMASK;
                            if (deepExact(e1, e2, h) <= W) candidate(e1, e2, dc, mode, hasTarget, myRound, bid, dsbuf, rep, out);
                        };
                        if (indexed && together) {               /* the numbers of the elements: eight read at a time (16 bytes) */
                            for (u32 q = 0u; q < cnt; q += 8u) {
                                const u32 n = (cnt - q < 8u) ? cnt - q : 8u;
                                const uint4 iv = *(const uint4 *)(sIdx + k * IDXC + q);
                                if (n > 0u) cand(iv.x & 0xFFFFu);
                                if (n > 1u) cand(iv.x >> 16);
                                if (n > 2u) cand(iv.y & 0xFFFFu);
                                if (n > 3u) cand(iv.y >> 16);
                                if (n > 4u) cand(iv.z & 0xFFFFu);
                                if (n > 5u) cand(iv.z >> 16);
                                if (n > 6u) cand(iv.w & 0xFFFFu);
                                if (n > 7u) cand(iv.w >> 16);
                            }
                        } else {
                            for (u32 q = 0u; q < cnt; ++q) cand(indexed ? (u32)sIdx[k * IDXC + q] : scanSlot(k, q, na, sEv));
                        }
                    };
                    long long tq = 0;
                    for (u32 r = 0; r < REG2; ++r) {
                        const u64 v0 = a0, w0 = c0;
                        const u32 na = na1, nc = nc1;              /* of the current region r */
                        if (r + 1u < REG2) {                      /* read ahead: region r + 1 */
                            na1 = (sHT[r + 1] < CAP) ? sHT[r + 1] : CAP; nc1 = (sHT[REG2 + r + 1] < CAP) ? sHT[REG2 + r + 1] : CAP;
                            const u64 *const An = L1s + (size_t)(r + 1) * CAP, *const Cn = L2s + (size_t)(r + 1) * CAP;
                            if (idx0 < na1) a0 = An[idx0];
                            if (idx0 < nc1) c0 = Cn[idx0];
                        }
                        if (na == 0u || nc == 0u) continue;
#ifdef DBGREG
                        const long long tA = clock64();
#endif
                        for (u32 i = tid; i < SB; i += NT) sCnt[i] = 0u;
                        __syncthreads();
#ifdef DBGREG
                        if (tid == 0) sDbgX[0] += clock64() - tA;
                        const long long tB = clock64();
#endif
                        if (idx0 < na) {                          /* the T1 element of this thread: its image, and its number in the index of its sub-bucket */
                            u32 im0[8];
                            const u32 k0 = KOF(v0);
                            imageWords<0>(v0, im0);
                            imageWords<4>(v0, im0 + 4);
                            sEv[idx0] = v0;
                            *(uint4 *)(sIm + 8 * idx0) = make_uint4(im0[0], im0[1], im0[2], im0[3]);
                            *(uint4 *)(sIm + 8 * idx0 + 4) = make_uint4(im0[4], im0[5], im0[6], im0[7]);
                            const u32 pos = atomicAdd(&sCnt[k0], 1u);
                            if (pos < (u32)IDXC) sIdx[k0 * IDXC + pos] = (u16)idx0;
                        }
                        __syncthreads();
                        tq = clock64();
                        if (tid == 0) sTim[6] += tq - tp;
#ifdef DBGREG
                        if (tid == 0) sDbgX[1] += tq - tB;
#endif
                        if (idx0 < nc) probe(w0 & KMASK, KOF(w0), na);   /* the T2 element of this thread meets the T1 elements of its sub-bucket */
                        __syncthreads();
                        if (tid == 0) { sTim[7] += clock64() - tq; tp = clock64(); }
#ifdef DBGREG
                        if (tid == 0) sDbgX[5] += tp - tq;
#endif
                    }
                }
            }
            if (tid == 0) sTim[4] += clock64() - tp;
            if (sAbort) break;
        }
        MARK(9); CUT(9);
        if (tid == 0) sTim[4] += clock64() - tp;
        if (myColl) { atomicAdd(&sCnt[1], (u64)myColl); myColl = 0u; }
        if (sAbort) { if (tid == 0) sNAbort++; myRound += nblk; if (prescribed) break; continue; }
        if (tid == 0) {
            sNUse++;
            if (sDSn > 0) sNRS++;
            if (sTgtRound) sNRT++;
            if (sDSn >= DCAP) sNOv++;
        }
        myRound += nblk;
        if (prescribed || (sSol && mode == 0) || (mode == 6 && sFail6)) break;   /* the solver and mode 6 stop with their first find */
    }

    /* ---------- a solution: write it in the original coordinates ---------- */
    if (sSol && mode == 0) {
        __syncthreads();
        if (tid == 0) {
            u64 ev[NWN];
#pragma unroll
            for (int wd = 0; wd < NWN; ++wd) ev[wd] = 0ULL;
#pragma unroll
            for (int wd = 0; wd < XW; ++wd) {
                u64 z = sSolX[wd];
                while (z) {
                    const int b = __ffsll(z) - 1, p = (wd << 6) + b;
                    const int c = (p < M) ? (int)sOutCol[p] : (int)sPivCol[sRaRow[p - M]];
                    ev[c >> 6] |= 1ULL << (c & 63);
                    z &= z - 1ULL;
                }
            }
#pragma unroll
            for (int wd = 0; wd < NW; ++wd) {
                u64 z = sSolR[wd];
                while (z) {
                    const int b = __ffsll(z) - 1, c = (int)sPivCol[(wd << 6) + b];
                    ev[c >> 6] |= 1ULL << (c & 63);
                    z &= z - 1ULL;
                }
            }
#pragma unroll
            for (int wd = 0; wd < NWN; ++wd) rb[2 + wd] = ev[wd];
            int t = 0;
#pragma unroll
            for (int wd = 0; wd < NWN; ++wd) t += __popcll(ev[wd]);
            rb[1] = (u64)(unsigned)t;
            __threadfence();
            rb[0] = 1ULL;
            atomicExch(stop, 1u);
        }
    }
    if ((mode == 1 || mode == 6) && bid == DBGBLK && tid == 0) {
        out[5] = (u64)(unsigned)sT1; out[6] = (u64)(unsigned)sT2; out[8] = (u64)(unsigned)sCand; out[9] = (u64)(unsigned)sHitC;
        out[10] = (u64)(unsigned)sDSn; out[11] = (u64)(unsigned)sTgtC; out[13] = (u64)(unsigned)sBadC;
        out[15] = (u64)(unsigned)sAbort;            /* 1: the round was stopped early (a table was full) */
    }
    if (tid == 0) {
        stb[0] = myRound;
        stb[1] += sNAtt; stb[2] += sNUse; stb[3] += sNRank; stb[4] += sNAbort; stb[5] += sNRS; stb[6] += sNRT; stb[9] += sNOv;
        pb[0] += (u64)(clock64() - t0);      /* accumulated over the launches of a run */
        pb[1] += sTim[0]; pb[2] += sTim[1]; pb[3] += sTim[2]; pb[4] += sTim[3]; pb[5] += sTim[4];
#ifdef TIMERSPLIT
        pb[14] += sTim[5]; pb[13] += sTim[6]; pb[15] += sTim[7];       /* debugging: the three parts of a projection */
#else
        pb[14] += sTim[5] + sTim[6]; pb[15] += sTim[7]; pb[13] += sCnt[4];
#endif
        pb[10] += sCnt[5]; pb[11] += sCnt[6];
        atomicAdd(&pb[12], (u64)sRepN);
        pb[6] += sCnt[0]; pb[7] += sCnt[2]; pb[8] += sCnt[3]; pb[9] += sCnt[1];
#ifdef DBGREG
        pb[8] += sDbgX[0]; pb[9] += sDbgX[1]; pb[10] += sDbgX[2]; pb[11] += sDbgX[4]; pb[12] += sDbgX[5];
        pb[13] += sDbgX[6]; pb[14] += sDbgX[3]; pb[15] += sDbgX[7];
#endif
    }
}
