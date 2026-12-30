/*
 * aes7r_mmo_solver.c — High-Performance Multithreaded C11 Solver for
 * 7-Round Standard FIPS-197 AES-128-MMO Semi-Free-Start (SFS) Collisions
 *
 * Architecture:
 *   1. Exact FIPS-197 7-round AES-128-MMO reference (K0..K7 forward & K3->K0..K7 bidirectional).
 *   2. Exact F2 112-equation full-RREF solver (exact 2-DDT & 4-DDT F2-affine linearization),
 *      exact 1-bit v_swap unordered deduplication, optimal 24-permutation R4 staircase ordering,
 *      and exact filtration quotient basis decomposition (B0..B4 internal, B5 cross-side syndrome).
 *   3. Ultra-optimized streaming MITM + 4-layer SB_6 & C[i] early-abort outbound engine:
 *        - Layer 1: L2-fused X6[8] 1-XOR + 1 S-box + 32-byte DDT-compat bitmap (kills 87.5%)
 *        - Layer 2a: Forward K4->K5->K6[8,10] + DDT[dC[8]][dY1[8]] & DDT[dC[2]][dY1[2]] check
 *        - Layer 2b: K3->K2,K1,K0 + Y2[8,9,11] -> MC1 col2 elimination (14*Y1[8]^13*Y1[2] == RHS_2)
 *        - Layer 3: Forward K5[12,14]->K6[9,11] + Y2[1,2,3] -> MC1 col0 elim (11*Y1[5]^9*Y1[15] == RHS_0)
 *        - Layer 4: Full (Y3, K3) affine XOR table -> (H0, M1, M2) + FIPS-197 verification on ~2^-24 survivors
 *
 * Compile:
 *   cc -std=c11 -Wall -Wextra -Werror -O3 -march=native -pthread \
 *       -o aes7r_mmo_solver aes7r_mmo_solver.c
 */

#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <ctype.h>
#include <assert.h>

#define CHECK(cond) do { \
    if (!(cond)) { \
        fprintf(stderr, "FATAL CHECK FAILED at %s:%d: %s\n", __FILE__, __LINE__, #cond); \
        abort(); \
    } \
} while (0)

/* ============================================================================
 * 1. Standard FIPS-197 AES-128 Tables & Primitives
 * ============================================================================ */

static const uint8_t SBOX[256] = {
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16
};

static uint8_t INV_SBOX[256];
static uint8_t XT2[256];          /* L1-resident 256B xtime(x) = 2*x */
static uint8_t XT3[256];          /* L1-resident 256B 3*x */
static uint8_t GINV[256];
static uint8_t GMUL[256][256];
static uint8_t GMUL_BIT_ROW[256][8]; /* GMUL_BIT_ROW[c][ob] = byte mask of ib for bit ob of c*x */
static uint8_t DDT[256][256];
static uint8_t DDT_SOL[256][256][4];
static uint8_t DDT_CNT[256][256];
static uint16_t DDT_CONV[256][256]; /* exact sum_d DDT[a][d]*DDT[d][b] for Section 3.7 */

static const uint8_t SR[16]     = {0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11};
static const uint8_t INV_SR[16] = {0, 13, 10, 7, 4, 1, 14, 11, 8, 5, 2, 15, 12, 9, 6, 3};
static const uint8_t RCON[10]   = {0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b};
static const uint8_t MC[4][4]   = {{2,3,1,1},{1,2,3,1},{1,1,2,3},{3,1,1,2}};
static const uint8_t MINV[4][4] = {{14,11,13,9},{9,14,11,13},{13,9,14,11},{11,13,9,14}};

static const uint8_t Y2_ACT_POS[6] = {1, 2, 3, 8, 9, 11};
static const uint8_t R1_ACT_POS[4] = {2, 5, 8, 15};
static const uint8_t R5_ACT_POS[4] = {2, 7, 8, 13};

static inline uint8_t xtime(uint8_t a) {
    return (uint8_t)((a << 1) ^ ((a & 0x80) ? 0x1b : 0x00));
}

static void init_aes_tables(void) {
    for (int i = 0; i < 256; i++) {
        INV_SBOX[SBOX[i]] = (uint8_t)i;
        XT2[i] = xtime((uint8_t)i);
        XT3[i] = (uint8_t)(XT2[i] ^ (uint8_t)i);
    }
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            uint8_t p = 0, aa = (uint8_t)a, bb = (uint8_t)b;
            for (int i = 0; i < 8; i++) {
                if (bb & 1) p ^= aa;
                aa = xtime(aa);
                bb >>= 1;
            }
            GMUL[a][b] = p;
            if (p == 1) GINV[a] = (uint8_t)b;
        }
    }
    for (int c = 0; c < 256; c++) {
        for (int ob = 0; ob < 8; ob++) {
            uint8_t m = 0;
            for (int ib = 0; ib < 8; ib++) {
                if ((GMUL[c][1u << ib] >> ob) & 1u) m |= (uint8_t)(1u << ib);
            }
            GMUL_BIT_ROW[c][ob] = m;
        }
    }
    memset(DDT, 0, sizeof(DDT));
    memset(DDT_CNT, 0, sizeof(DDT_CNT));
    for (int dx = 0; dx < 256; dx++) {
        for (int x = 0; x < 256; x++) {
            uint8_t dy = (uint8_t)(SBOX[x] ^ SBOX[x ^ dx]);
            if (DDT_CNT[dx][dy] < 4) {
                DDT_SOL[dx][dy][DDT_CNT[dx][dy]] = (uint8_t)x;
            }
            DDT_CNT[dx][dy]++;
            if (DDT[dx][dy] < 255) DDT[dx][dy]++;
        }
    }
    /* Precompute exact double-DDT convolution sum_d DDT[a][d] * DDT[d][b] */
    for (int a = 1; a < 256; a++) {
        /* Collect nonzero d entries for row a */
        int nz_d[128], nz_w[128], nnz = 0;
        for (int d = 1; d < 256; d++) {
            if (DDT[a][d]) { nz_d[nnz] = d; nz_w[nnz] = DDT[a][d]; nnz++; }
        }
        for (int b = 1; b < 256; b++) {
            uint32_t s = 0;
            for (int k = 0; k < nnz; k++) {
                s += (uint32_t)nz_w[k] * (uint32_t)DDT[nz_d[k]][b];
            }
            DDT_CONV[a][b] = (uint16_t)s;
        }
    }
}

static inline uint16_t state_mask16(const uint8_t s[16]) {
    uint16_t m = 0;
    for (int i = 0; i < 16; i++) if (s[i]) m |= (uint16_t)(1u << i);
    return m;
}

static inline void apply_mc(const uint8_t in[16], uint8_t out[16]) {
    for (int c = 0; c < 4; c++) {
        uint8_t a = in[4*c], b = in[4*c+1], cc = in[4*c+2], d = in[4*c+3];
        uint8_t t = a ^ b ^ cc ^ d;
        out[4*c+0] = a ^ t ^ xtime(a ^ b);
        out[4*c+1] = b ^ t ^ xtime(b ^ cc);
        out[4*c+2] = cc ^ t ^ xtime(cc ^ d);
        out[4*c+3] = d ^ t ^ xtime(d ^ a);
    }
}

static inline void apply_inv_mc(const uint8_t in[16], uint8_t out[16]) {
    for (int c = 0; c < 4; c++) {
        uint8_t a = in[4*c], b = in[4*c+1], cc = in[4*c+2], d = in[4*c+3];
        uint8_t u = xtime(xtime(a ^ cc));
        uint8_t v = xtime(xtime(b ^ d));
        a ^= u; b ^= v; cc ^= u; d ^= v;
        uint8_t t = a ^ b ^ cc ^ d;
        out[4*c+0] = a ^ t ^ xtime(a ^ b);
        out[4*c+1] = b ^ t ^ xtime(b ^ cc);
        out[4*c+2] = cc ^ t ^ xtime(cc ^ d);
        out[4*c+3] = d ^ t ^ xtime(d ^ a);
    }
}

static inline void apply_sr(const uint8_t in[16], uint8_t out[16]) {
    for (int i = 0; i < 16; i++) out[i] = in[SR[i]];
}

static inline void apply_inv_sr(const uint8_t in[16], uint8_t out[16]) {
    for (int i = 0; i < 16; i++) out[i] = in[INV_SR[i]];
}

static void aes128_key_expand(const uint8_t k0[16], uint8_t rks[8][16]) {
    memcpy(rks[0], k0, 16);
    for (int r = 1; r <= 7; r++) {
        const uint8_t *prev = rks[r - 1];
        uint8_t *cur = rks[r];
        cur[0] = prev[0] ^ SBOX[prev[13]] ^ RCON[r];
        cur[1] = prev[1] ^ SBOX[prev[14]];
        cur[2] = prev[2] ^ SBOX[prev[15]];
        cur[3] = prev[3] ^ SBOX[prev[12]];
        for (int i = 4; i < 16; i++) cur[i] = prev[i] ^ cur[i - 4];
    }
}

static void aes128_key_expand_from_k3(const uint8_t k3[16], uint8_t rks[8][16]) {
    memcpy(rks[3], k3, 16);
    for (int r = 4; r <= 7; r++) {
        const uint8_t *prev = rks[r - 1];
        uint8_t *cur = rks[r];
        cur[0] = prev[0] ^ SBOX[prev[13]] ^ RCON[r];
        cur[1] = prev[1] ^ SBOX[prev[14]];
        cur[2] = prev[2] ^ SBOX[prev[15]];
        cur[3] = prev[3] ^ SBOX[prev[12]];
        for (int i = 4; i < 16; i++) cur[i] = prev[i] ^ cur[i - 4];
    }
    for (int r = 2; r >= 0; r--) {
        const uint8_t *next = rks[r + 1];
        uint8_t *cur = rks[r];
        for (int row = 0; row < 4; row++) {
            cur[12 + row] = next[12 + row] ^ next[8 + row];
            cur[8 + row]  = next[8 + row]  ^ next[4 + row];
            cur[4 + row]  = next[4 + row]  ^ next[row];
        }
        cur[0] = next[0] ^ SBOX[cur[13]] ^ RCON[r + 1];
        cur[1] = next[1] ^ SBOX[cur[14]];
        cur[2] = next[2] ^ SBOX[cur[15]];
        cur[3] = next[3] ^ SBOX[cur[12]];
    }
}

static void aes7_encrypt_with_rks(const uint8_t rks[8][16], const uint8_t m[16], uint8_t c[16]) {
    uint8_t s[16], y[16], z[16], w[16];
    for (int i = 0; i < 16; i++) s[i] = m[i] ^ rks[0][i];
    for (int r = 1; r <= 6; r++) {
        for (int i = 0; i < 16; i++) y[i] = SBOX[s[i]];
        apply_sr(y, z);
        apply_mc(z, w);
        for (int i = 0; i < 16; i++) s[i] = w[i] ^ rks[r][i];
    }
    for (int i = 0; i < 16; i++) y[i] = SBOX[s[i]];
    apply_sr(y, z);
    for (int i = 0; i < 16; i++) c[i] = z[i] ^ rks[7][i];
}

static void aes7_mmo(const uint8_t h0[16], const uint8_t m[16], uint8_t d[16]) {
    uint8_t rks[8][16], c[16];
    aes128_key_expand(h0, rks);
    aes7_encrypt_with_rks(rks, m, c);
    for (int i = 0; i < 16; i++) d[i] = c[i] ^ m[i];
}

static void bytes_to_hex(const uint8_t in[16], char out[33]) {
    static const char *h = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        out[2*i]     = h[in[i] >> 4];
        out[2*i + 1] = h[in[i] & 0xf];
    }
    out[32] = '\0';
}

/* ============================================================================
 * 2. Trail Representation & Extraction
 * ============================================================================ */

typedef struct {
    char     label[64];
    uint8_t  dX[7][16];
    uint8_t  dY[7][16];
    uint16_t masks[7];
    int      B4;
} Trail;

static bool extract_trail_from_pair(const char *label,
                                    const uint8_t h0[16],
                                    const uint8_t m1[16],
                                    const uint8_t m2[16],
                                    Trail *tr) {
    memset(tr, 0, sizeof(*tr));
    if (label) snprintf(tr->label, sizeof(tr->label), "%s", label);
    uint8_t rks[8][16];
    aes128_key_expand(h0, rks);
    uint8_t s1[16], s2[16];
    for (int i = 0; i < 16; i++) {
        s1[i] = m1[i] ^ rks[0][i];
        s2[i] = m2[i] ^ rks[0][i];
    }
    for (int r = 0; r < 7; r++) {
        uint8_t y1[16], y2[16], z1[16], z2[16], w1[16], w2[16];
        for (int i = 0; i < 16; i++) {
            y1[i] = SBOX[s1[i]];
            y2[i] = SBOX[s2[i]];
        }
        for (int i = 0; i < 16; i++) {
            tr->dX[r][i] = s1[i] ^ s2[i];
            tr->dY[r][i] = y1[i] ^ y2[i];
        }
        tr->masks[r] = state_mask16(tr->dX[r]);
        apply_sr(y1, z1);
        apply_sr(y2, z2);
        if (r < 6) {
            apply_mc(z1, w1);
            apply_mc(z2, w2);
            for (int i = 0; i < 16; i++) {
                s1[i] = w1[i] ^ rks[r + 1][i];
                s2[i] = w2[i] ^ rks[r + 1][i];
            }
        }
    }
    int b4 = 0;
    for (int r = 1; r <= 4; r++) {
        for (int i = 0; i < 16; i++) {
            uint8_t dx = tr->dX[r][i], dy = tr->dY[r][i];
            if (dx) {
                if (DDT_CNT[dx][dy] == 0) return false;
                if (DDT_CNT[dx][dy] == 4) b4++;
            }
        }
    }
    tr->B4 = b4;
    return true;
}

static double compute_exact_p_ff(const Trail *tr) {
    /* Exact Section 3.7 double-DDT convolution probability */
    uint8_t dx6 = tr->dX[5][8];
    const int pos[4] = {2, 5, 8, 15};
    const int mul[4] = {1, 1, 2, 3};
    double p_total = 0.0;
    for (int u = 1; u < 256; u++) {
        double p_u = (double)DDT[dx6][u] / 256.0;
        if (p_u == 0.0) continue;
        double prod = 1.0;
        for (int k = 0; k < 4; k++) {
            uint8_t a = GMUL[mul[k]][u];
            uint8_t dy1 = tr->dY[0][pos[k]];
            uint32_t conv = 0;
            for (int d = 1; d < 256; d++) {
                conv += (uint32_t)DDT[a][d] * (uint32_t)DDT[d][dy1];
            }
            prod *= (double)conv / 65536.0;
        }
        p_total += p_u * prod;
    }
    return p_total;
}

/* ============================================================================
 * 3. Bit-Vectors (u112_t, u128_t) & Symbolic GF(2) Byte Expressions
 * ============================================================================ */

typedef struct { uint64_t lo, hi; } u112_t; /* bits 0..63 in lo, 64..111 in hi */
typedef struct { uint64_t lo, hi; } u128_t; /* bits 0..127 */

static inline bool u128_is_zero(u128_t a) { return (a.lo | a.hi) == 0; }
static inline bool u128_get(u128_t a, int bit) {
    return (bit < 64) ? ((a.lo >> bit) & 1ULL) != 0 : ((a.hi >> (bit - 64)) & 1ULL) != 0;
}
static inline u128_t u128_set(int bit) {
    u128_t r = {0, 0};
    if (bit < 64) r.lo = 1ULL << bit; else r.hi = 1ULL << (bit - 64);
    return r;
}
static inline u128_t u128_xor(u128_t a, u128_t b) {
    u128_t r = {a.lo ^ b.lo, a.hi ^ b.hi};
    return r;
}
static inline int u128_ctz(u128_t a) {
    if (a.lo) return __builtin_ctzll(a.lo);
    return 64 + __builtin_ctzll(a.hi);
}

static inline bool u112_is_zero(u112_t a) { return (a.lo | a.hi) == 0; }
static inline u112_t u112_xor(u112_t a, u112_t b) {
    u112_t r = {a.lo ^ b.lo, a.hi ^ b.hi};
    return r;
}
static inline u112_t u112_or_byte(u112_t a, int byte_idx, uint8_t mask) {
    int shift = 8 * byte_idx;
    if (shift < 64) {
        a.lo |= ((uint64_t)mask) << shift;
    } else {
        a.hi |= ((uint64_t)mask) << (shift - 64);
    }
    return a;
}
static inline uint8_t u112_get_byte(u112_t a, int byte_idx) {
    int shift = 8 * byte_idx;
    if (shift < 64) return (uint8_t)((a.lo >> shift) & 0xffULL);
    return (uint8_t)((a.hi >> (shift - 64)) & 0xffULL);
}

#define MAX_N_LIN 104 /* 67 + B4 <= 102 */

typedef struct {
    uint8_t c;
    uint8_t lin[MAX_N_LIN];
    uint8_t nl[14]; /* 0..6 = u0..u6, 7..13 = S(u0)..S(u6) */
} ByteExpr;

static ByteExpr expr_const(uint8_t v) {
    ByteExpr e;
    memset(&e, 0, sizeof(e));
    e.c = v;
    return e;
}
static ByteExpr expr_xor(ByteExpr a, ByteExpr b) {
    ByteExpr r;
    r.c = a.c ^ b.c;
    for (int i = 0; i < MAX_N_LIN; i++) r.lin[i] = a.lin[i] ^ b.lin[i];
    for (int i = 0; i < 14; i++) r.nl[i] = a.nl[i] ^ b.nl[i];
    return r;
}
static void expr_add_scaled(ByteExpr *acc, const ByteExpr *term, uint8_t s) {
    acc->c ^= GMUL[term->c][s];
    for (int i = 0; i < MAX_N_LIN; i++) acc->lin[i] ^= GMUL[term->lin[i]][s];
    for (int i = 0; i < 14; i++) acc->nl[i] ^= GMUL[term->nl[i]][s];
}

typedef struct {
    uint8_t x0, y0, dx, dy, u0, v0;
    bool    is4;
    int     pBit, cBit;
} ActInfo;

typedef struct {
    int     col;
    u128_t  mB;
    u112_t  mZ;
    uint8_t cBit;
} BPivot;

typedef struct {
    u112_t  mZ;
    uint8_t cBit;
} QuotEq;

/* Pure F2-affine map from z = (u0..u6, S(u0)..S(u6)) in (F2^8)^14 -> (F2^8)^n_bytes
 * out_bit[b][ob] = parity(mZ[b][ob] & z) ^ ((c[b] >> ob) & 1)
 */
typedef struct {
    uint8_t c[34];
    u112_t  mZ[34][8];
} AffineMap;

static void affine_from_byte_expr(const ByteExpr *e, int n_lin,
                                  const BPivot bPivByCol[MAX_N_LIN],
                                  AffineMap *out) {
    uint8_t oc = e->c;
    u112_t om[8];
    memset(om, 0, sizeof(om));
    for (int s = 0; s < 14; s++) {
        uint8_t coeff = e->nl[s];
        if (!coeff) continue;
        for (int ob = 0; ob < 8; ob++) {
            uint8_t r = GMUL_BIT_ROW[coeff][ob];
            if (r) om[ob] = u112_or_byte(om[ob], s, r);
        }
    }
    for (int i = 0; i < n_lin; i++) {
        uint8_t lbm = e->lin[i];
        if (!lbm) continue;
        const BPivot *p = &bPivByCol[i];
        for (int ob = 0; ob < 8; ob++) {
            if ((lbm >> ob) & 1u) {
                if (p->cBit) oc ^= (uint8_t)(1u << ob);
                om[ob] = u112_xor(om[ob], p->mZ);
            }
        }
    }
    out->c[0] = oc;
    memcpy(out->mZ[0], om, sizeof(om));
}

/* Evaluate one byte j of AffineMap on a single S-box s given input m and S(m) */
static uint8_t eval_affine_sbox_byte(const u112_t mZ_row[8], uint8_t c_byte,
                                     int s, uint8_t u, uint8_t su) {
    uint8_t res = c_byte;
    if (!u && !su) return res;
    for (int ob = 0; ob < 8; ob++) {
        uint8_t mu = u112_get_byte(mZ_row[ob], s);
        uint8_t ms = u112_get_byte(mZ_row[ob], 7 + s);
        uint8_t par = (uint8_t)((__builtin_parity(mu & u) ^ __builtin_parity(ms & su)) & 1);
        res ^= (uint8_t)(par << ob);
    }
    return res;
}

/* ============================================================================
 * 4. Exact 112-Equation RREF Solver & Optimal Staircase Filtration Basis
 * ============================================================================ */

typedef struct {
    int     r_idx;
    u112_t  mZ;
    uint8_t cBit;
    int     n_bits;   /* number of equations in this stage B_k */
} StageEqs;

typedef struct {
    Trail   tr;
    int     n_lin;
    int     rank_lin;
    int     free_col;
    int     rank_q;
    int     B4;

    ActInfo act[6][16]; /* act[r][i] for r in {2,3,4,5} */
    ByteExpr orig_eqs[14];
    ByteExpr Y3_expr[16];
    ByteExpr K3_expr[16];
    ByteExpr K4_expr[16];
    ByteExpr Y2_expr[6]; /* active bytes {1,2,3,8,9,11} */

    BPivot  bPivs[MAX_N_LIN];
    BPivot  bPivByCol[MAX_N_LIN];
    bool    hasPiv[MAX_N_LIN];

    QuotEq  Q[64];      /* row-echelon basis of pure-z quotient equations (rank_q <= 48) */

    /* Optimal R4 staircase ordering: ord[0..3] is a perm of {3,4,5,6}, ord[4] = 2 */
    int     ord[5];
    int     stage_n[5];     /* number of new equations in B0..B4 */
    int     stage_off[5];   /* bit offset in 64-bit g_acc */
    int     total_int_eqs;  /* sum(stage_n[0..4]) */
    int     n_cross;        /* e5 = rank_q - total_int_eqs */
    QuotEq  B_int[64];      /* concatenated B0..B4 internal equations (zero on L2={0,1}!) */
    QuotEq  B_cross[64];    /* B5 cross-side equations (syn_L ^ syn_R == 0) */
    int     e_profile[5];   /* cumulative e(A0..A4) */

    /* Pure F2-affine tables after b-elimination (t=0):
     * Byte layout for 24-byte state carried in cold_lut / L2:
     *   [0..15]  = K3[0..15]
     *   [16..21] = Y2[1], Y2[2], Y2[3], Y2[8], Y2[9], Y2[11]
     *   [22]     = X6_pre_lin = W5[8] ^ K3[0] ^ K3[4] ^ K3[8] ^ 0x18
     *   [23]     = K4_13_lin  = K3[13] ^ K3[9] ^ K3[5] ^ K3[1]
     * Also 32-byte full (Y3, K3) affine map for 7x256 table reconstruction!
     */
    AffineMap cold_map;     /* 24 bytes: K3[0..15], Y2[0..5], x6_pre, k4_13_lin */
    AffineMap yk3_map;      /* 32 bytes: Y3[0..15], K3[0..15] */

    /* Valid X6[8] 256-bit DDT-compat bitmap & precomputed u6 */
    uint64_t valid_x6_mask[4];
    uint8_t  valid_x6_u[256];
    bool     fuse_l2_hot; /* true if Layer 1 pass rate >= 50% (1 cache-line fetch per bucket!) */

    /* Precomputed outbound DDT compatibility tables */
    uint64_t ddt_compat_mask[4][4]; /* for dC of R1_ACT_POS {2,5,8,15}: [k][w] tests DDT[dC][dY1[pos[k]]] > 0 */
    uint16_t ddt_cands_off[4][257];
    uint8_t  ddt_cands_y1[4][256];

    /* Precomputed S-box lookup tables for staircase & MITM:
     *   gk_bs[stage][b][bit][4]: 256-bit candidate mask for stage equation b
     *   cross_lut[s][256]:       e5-bit syndrome contribution of S-box s
     *   hot_lut[s][256]:         byte0 = x6_pre contrib (incl const on s=0), byte1 = k4_13_lin contrib
     *   cold_lut[s][4][256]:     4 x uint64_t cold contribution of S-box s (incl const on s=0)
     *   yk3_lut[s][256][32]:     32-byte (Y3, K3) affine contribution of S-box s (incl const on s=0)
     */
    uint64_t gk_bs[5][24][2][4];
    uint64_t gint_lut[7][256];
    uint32_t cross_lut[7][256];
    uint16_t hot_lut[7][256];
    uint64_t cold_lut[7][4][256];
    uint8_t  yk3_lut[7][256][32];
} SolverSetup;

/* Exact GF(2) rank of r equations projected onto col_mask */
static int gf2_rank_projected(const QuotEq *eqs, int n, u112_t col_mask) {
    u112_t pivs[120];
    int pbit[120];
    int np = 0;
    for (int i = 0; i < n; i++) {
        u112_t v = {eqs[i].mZ.lo & col_mask.lo, eqs[i].mZ.hi & col_mask.hi};
        for (int j = 0; j < np; j++) {
            int pb = pbit[j];
            bool set = (pb < 64) ? (((v.lo >> pb) & 1ULL) != 0) : (((v.hi >> (pb - 64)) & 1ULL) != 0);
            if (set) v = u112_xor(v, pivs[j]);
        }
        if (u112_is_zero(v)) continue;
        int pb = (v.lo) ? __builtin_ctzll(v.lo) : (64 + __builtin_ctzll(v.hi));
        for (int j = 0; j < np; j++) {
            bool set = (pb < 64) ? (((pivs[j].lo >> pb) & 1ULL) != 0) : (((pivs[j].hi >> (pb - 64)) & 1ULL) != 0);
            if (set) pivs[j] = u112_xor(pivs[j], v);
        }
        pivs[np] = v;
        pbit[np] = pb;
        np++;
    }
    return np;
}

static u112_t subset_mask_112(const int *sboxes, int count) {
    u112_t m = {0, 0};
    for (int i = 0; i < count; i++) {
        int s = sboxes[i];
        m = u112_or_byte(m, s, 0xff);
        m = u112_or_byte(m, 7 + s, 0xff);
    }
    return m;
}

static u112_t complement_mask_112(u112_t m) {
    u112_t all = {~0ULL, 0xffffULL};
    return (u112_t){all.lo & ~m.lo, all.hi & ~m.hi};
}

/* Helper: compute exact RREF row basis of eqs[0..n-1] on col_mask, returning rank and
 * writing basis rows (expressed as exact original-row combinations via orig_comb) into out_eqs.
 * Also optionally writes reduced full rows. */
typedef struct {
    int      pbit;
    u112_t   key;
    u112_t   full_z;
    uint8_t  full_c;
    uint64_t comb;
} ExtPivot;

static int extract_kernel_basis(const QuotEq *in_eqs, int n,
                                u112_t elim_mask, u112_t pref_mask,
                                QuotEq *out_ker, uint64_t *out_combs,
                                int max_out) {
    /* Put in_eqs into RREF prioritizing elim_mask columns FIRST; track orig_comb.
     * Rows with key == 0 (zero on elim_mask) form ker(in_eqs -> in_eqs|_{elim_mask}). */
    ExtPivot pivs[120];
    int np = 0;
    QuotEq ker_tmp[120];
    uint64_t comb_tmp[120];
    int nk = 0;

    for (int i = 0; i < n; i++) {
        u112_t key = {in_eqs[i].mZ.lo & elim_mask.lo, in_eqs[i].mZ.hi & elim_mask.hi};
        u112_t fz  = in_eqs[i].mZ;
        uint8_t fc  = in_eqs[i].cBit;
        uint64_t comb = (n < 64) ? (1ULL << i) : 0ULL;

        for (int j = 0; j < np; j++) {
            int pb = pivs[j].pbit;
            bool set = (pb < 64) ? (((key.lo >> pb) & 1ULL) != 0) : (((key.hi >> (pb - 64)) & 1ULL) != 0);
            if (set) {
                key = u112_xor(key, pivs[j].key);
                fz  = u112_xor(fz,  pivs[j].full_z);
                fc ^= pivs[j].full_c;
                comb ^= pivs[j].comb;
            }
        }
        if (!u112_is_zero(key)) {
            int pb = (key.lo) ? __builtin_ctzll(key.lo) : (64 + __builtin_ctzll(key.hi));
            for (int j = 0; j < np; j++) {
                bool set = (pb < 64) ? (((pivs[j].key.lo >> pb) & 1ULL) != 0)
                                     : (((pivs[j].key.hi >> (pb - 64)) & 1ULL) != 0);
                if (set) {
                    pivs[j].key    = u112_xor(pivs[j].key,    key);
                    pivs[j].full_z = u112_xor(pivs[j].full_z, fz);
                    pivs[j].full_c ^= fc;
                    pivs[j].comb   ^= comb;
                }
            }
            pivs[np].pbit = pb;
            pivs[np].key = key;
            pivs[np].full_z = fz;
            pivs[np].full_c = fc;
            pivs[np].comb = comb;
            np++;
        } else {
            if (nk < max_out) {
                ker_tmp[nk] = (QuotEq){fz, fc};
                comb_tmp[nk] = comb;
                nk++;
            }
        }
    }

    /* Pass 0: put ker_tmp[0..nk-1] into RREF prioritizing pref_mask first;
     * collect rows whose pref_mask reduces to 0 into rem_ker for Pass 1! */
    ExtPivot kpivs[120];
    int nkp = 0;
    int out_n = 0;
    QuotEq  rem_ker[120];
    uint64_t rem_comb[120];
    int n_rem_ker = 0;

    for (int i = 0; i < nk; i++) {
        u112_t key = {ker_tmp[i].mZ.lo & pref_mask.lo, ker_tmp[i].mZ.hi & pref_mask.hi};
        u112_t fz  = ker_tmp[i].mZ;
        uint8_t fc  = ker_tmp[i].cBit;
        uint64_t comb = comb_tmp[i];
        if (u112_is_zero(fz)) continue;
        for (int j = 0; j < nkp; j++) {
            int pb = kpivs[j].pbit;
            bool set = (pb < 64) ? (((key.lo >> pb) & 1ULL) != 0) : (((key.hi >> (pb - 64)) & 1ULL) != 0);
            if (set) {
                key   = u112_xor(key, kpivs[j].key);
                fz    = u112_xor(fz,  kpivs[j].full_z);
                fc   ^= kpivs[j].full_c;
                comb ^= kpivs[j].comb;
            }
        }
        if (!u112_is_zero(key)) {
            int pb = (key.lo) ? __builtin_ctzll(key.lo) : (64 + __builtin_ctzll(key.hi));
            for (int j = 0; j < nkp; j++) {
                bool set = (pb < 64) ? (((kpivs[j].key.lo >> pb) & 1ULL) != 0)
                                     : (((kpivs[j].key.hi >> (pb - 64)) & 1ULL) != 0);
                if (set) {
                    kpivs[j].key    = u112_xor(kpivs[j].key,    key);
                    kpivs[j].full_z = u112_xor(kpivs[j].full_z, fz);
                    kpivs[j].full_c ^= fc;
                    kpivs[j].comb   ^= comb;
                }
            }
            kpivs[nkp].pbit = pb;
            kpivs[nkp].key = key;
            kpivs[nkp].full_z = fz;
            kpivs[nkp].full_c = fc;
            kpivs[nkp].comb = comb;
            nkp++;
            out_ker[out_n] = (QuotEq){fz, fc};
            if (out_combs) out_combs[out_n] = comb;
            out_n++;
        } else if (!u112_is_zero(fz)) {
            rem_ker[n_rem_ker] = (QuotEq){fz, fc};
            rem_comb[n_rem_ker] = comb;
            n_rem_ker++;
        }
    }

    /* Pass 1: emit any remaining linearly independent rows in rem_ker (zero on pref_mask) */
    ExtPivot rpivs[120];
    int nrp = 0;
    for (int i = 0; i < n_rem_ker; i++) {
        u112_t fz = rem_ker[i].mZ;
        uint8_t fc = rem_ker[i].cBit;
        uint64_t comb = rem_comb[i];
        for (int j = 0; j < nrp; j++) {
            int pb = rpivs[j].pbit;
            bool set = (pb < 64) ? (((fz.lo >> pb) & 1ULL) != 0) : (((fz.hi >> (pb - 64)) & 1ULL) != 0);
            if (set) {
                fz    = u112_xor(fz, rpivs[j].full_z);
                fc   ^= rpivs[j].full_c;
                comb ^= rpivs[j].comb;
            }
        }
        if (!u112_is_zero(fz)) {
            int pb = (fz.lo) ? __builtin_ctzll(fz.lo) : (64 + __builtin_ctzll(fz.hi));
            for (int j = 0; j < nrp; j++) {
                bool set = (pb < 64) ? (((rpivs[j].full_z.lo >> pb) & 1ULL) != 0)
                                     : (((rpivs[j].full_z.hi >> (pb - 64)) & 1ULL) != 0);
                if (set) {
                    rpivs[j].full_z = u112_xor(rpivs[j].full_z, fz);
                    rpivs[j].full_c ^= fc;
                    rpivs[j].comb   ^= comb;
                }
            }
            rpivs[nrp].pbit = pb;
            rpivs[nrp].full_z = fz;
            rpivs[nrp].full_c = fc;
            rpivs[nrp].comb = comb;
            nrp++;
            out_ker[out_n] = (QuotEq){fz, fc};
            if (out_combs) out_combs[out_n] = comb;
            out_n++;
        }
    }
    return out_n;
}

static int cmp_bpivot(const void *a, const void *b) {
    const BPivot *pa = (const BPivot *)a;
    const BPivot *pb = (const BPivot *)b;
    return (pa->col > pb->col) - (pa->col < pb->col);
}

/* Build exact 112-equation system, solve RREF on b, compute staircase basis & LUTs */
static bool setup_solver(SolverSetup *S, const Trail *tr) {
    memset(S, 0, sizeof(*S));
    S->tr = *tr;
    S->B4 = tr->B4;

    /* Step 1: Exact F2-affine active S-box parameterization for SB2..SB5 (r=1..4 in 0-based) */
    int pIdx = 0, cIdx = 0, b4 = 0;
    for (int r = 1; r <= 4; r++) {
        for (int i = 0; i < 16; i++) {
            uint8_t dx = tr->dX[r][i];
            if (!dx) continue;
            uint8_t dy = tr->dY[r][i];
            int cnt = DDT_CNT[dx][dy];
            if (cnt != 2 && cnt != 4) return false;
            ActInfo *a = &S->act[r + 1][i];
            a->dx = dx;
            a->dy = dy;
            a->x0 = DDT_SOL[dx][dy][0];
            a->y0 = SBOX[a->x0];
            a->is4 = (cnt == 4);
            a->pBit = pIdx++;
            if (a->is4) {
                b4++;
                for (int k = 0; k < 4; k++) {
                    uint8_t v = DDT_SOL[dx][dy][k];
                    if (v != a->x0 && v != (a->x0 ^ dx)) {
                        a->u0 = v ^ a->x0;
                        a->v0 = SBOX[v] ^ a->y0;
                        break;
                    }
                }
                a->cBit = 35 + (cIdx++);
            } else {
                a->cBit = -1;
            }
        }
    }
    S->B4 = b4;
    if (pIdx != 35) return false;
    int y3Base = 35 + b4;
    int n_lin = y3Base + 32;
    S->n_lin = n_lin;

    /* Helper lambdas via local functions/macros */
    ByteExpr getX[6][16], getY[6][16];
    memset(getX, 0, sizeof(getX));
    memset(getY, 0, sizeof(getY));
    for (int r = 2; r <= 5; r++) {
        for (int i = 0; i < 16; i++) {
            if (!tr->dX[r - 1][i]) continue;
            const ActInfo *a = &S->act[r][i];
            getX[r][i] = expr_const(a->x0);
            getX[r][i].lin[a->pBit] = a->dx;
            getY[r][i] = expr_const(a->y0);
            getY[r][i].lin[a->pBit] = a->dy;
            if (a->is4) {
                getX[r][i].lin[a->cBit] = a->u0;
                getY[r][i].lin[a->cBit] = a->v0;
            }
        }
    }

    /* Y3[0..15] */
    ByteExpr Y3[16], Z3[16], W3[16], K3[16], K4[16], K2_lin[16];
    for (int i = 0; i < 16; i++) {
        if (i < 4) {
            Y3[i] = expr_const(0);
            for (int b = 0; b < 8; b++) Y3[i].lin[y3Base + 8 * i + b] = (uint8_t)(1u << b);
        } else if (tr->dX[2][i]) {
            Y3[i] = getY[3][i];
        } else {
            Y3[i] = expr_const(0);
            if (i == 7)       Y3[i].nl[7] = 1;
            else if (i == 9)  Y3[i].nl[8] = 1;
            else if (i == 13) Y3[i].nl[9] = 1;
        }
    }
    for (int i = 0; i < 16; i++) Z3[i] = Y3[SR[i]];
    for (int c = 0; c < 4; c++) {
        for (int row = 0; row < 4; row++) {
            W3[4*c + row] = expr_const(0);
            for (int j = 0; j < 4; j++) expr_add_scaled(&W3[4*c + row], &Z3[4*c + j], MC[row][j]);
        }
    }
    for (int i = 0; i < 16; i++) K3[i] = expr_xor(W3[i], getX[4][i]);

    /* K4 from K3 and S(K3[12..15]) = nl[10..13] */
    const int rotOrder[4] = {4, 5, 6, 3}; /* nl[7+4]=nl[11]=S(K3[13]), etc. */
    for (int row = 0; row < 4; row++) {
        ByteExpr t = expr_const(row == 0 ? RCON[4] : 0);
        t.nl[7 + rotOrder[row]] = 1;
        K4[row] = expr_xor(K3[row], t);
    }
    for (int row = 0; row < 4; row++) K4[4 + row]  = expr_xor(K3[4 + row],  K4[row]);
    for (int row = 0; row < 4; row++) K4[8 + row]  = expr_xor(K3[8 + row],  K4[4 + row]);
    for (int row = 0; row < 4; row++) K4[12 + row] = expr_xor(K3[12 + row], K4[8 + row]);

    for (int i = 4; i < 16; i++) K2_lin[i] = expr_xor(K3[i], K3[i - 4]);

    /* W4 = MC(SR(Y4)) */
    ByteExpr Z4[16], W4[16];
    for (int i = 0; i < 16; i++) Z4[i] = getY[4][SR[i]];
    for (int c = 0; c < 4; c++) {
        for (int row = 0; row < 4; row++) {
            W4[4*c + row] = expr_const(0);
            for (int j = 0; j < 4; j++) expr_add_scaled(&W4[4*c + row], &Z4[4*c + j], MC[row][j]);
        }
    }

    /* Save expressions for Y3, K3, K4, and build exact Y2 active bytes {1,2,3,8,9,11} */
    ByteExpr Y2_exprs[6];
    for (int k = 0; k < 6; k++) {
        uint8_t i2 = Y2_ACT_POS[k];
        uint8_t zpos = INV_SR[i2];
        int col = zpos / 4, row = zpos % 4;
        ByteExpr w2 = expr_const(0);
        for (int j = 0; j < 4; j++) {
            int p = 4 * col + j;
            ByteExpr x3e = expr_const(0);
            if (tr->dX[2][p]) x3e = getX[3][p];
            else if (p == 7)  x3e.nl[0] = 1;
            else if (p == 9)  x3e.nl[1] = 1;
            else if (p == 13) x3e.nl[2] = 1;
            ByteExpr sum = expr_xor(x3e, K2_lin[p]);
            expr_add_scaled(&w2, &sum, MINV[row][j]);
        }
        Y2_exprs[k] = w2;
    }
    memcpy(S->Y3_expr, Y3, sizeof(Y3));
    memcpy(S->K3_expr, K3, sizeof(K3));
    memcpy(S->K4_expr, K4, sizeof(K4));
    memcpy(S->Y2_expr, Y2_exprs, sizeof(Y2_exprs));

    /* Build the 14 byte equations (112 bit equations):
     *   Group A (4): K3[12+j] ^ u_{3+j} = 0
     *   Group B (4): W4[pos] ^ K4[pos] ^ X5[pos] = 0, pos in {2,7,8,13}
     *   Group C (6): W2[INV_SR[i2]] ^ Y2[i2] = 0, i2 in {1,2,3,8,9,11}
     */
    ByteExpr eqs[14];
    int neq = 0;
    for (int j = 0; j < 4; j++) {
        ByteExpr u = expr_const(0);
        u.nl[3 + j] = 1;
        eqs[neq++] = expr_xor(K3[12 + j], u);
    }
    for (int k = 0; k < 4; k++) {
        uint8_t pos = R5_ACT_POS[k];
        eqs[neq++] = expr_xor(expr_xor(W4[pos], K4[pos]), getX[5][pos]);
    }
    for (int k = 0; k < 6; k++) {
        eqs[neq++] = expr_xor(Y2_exprs[k], getY[2][Y2_ACT_POS[k]]);
    }
    memcpy(S->orig_eqs, eqs, sizeof(eqs));

    /* Step 2: Exact Sorted Full-RREF on b (columns 0..n_lin-1) fixing freeCol=0 */
    int n_bPivs = 0;
    QuotEq quotRaw[112];
    int n_quotRaw = 0;

    for (int eidx = 0; eidx < 14; eidx++) {
        const ByteExpr *be = &eqs[eidx];
        for (int bit = 0; bit < 8; bit++) {
            u128_t mB = {0, 0};
            u112_t mZ = {0, 0};
            uint8_t cBit = (uint8_t)((be->c >> bit) & 1u);
            for (int i = 0; i < n_lin; i++) {
                if ((be->lin[i] >> bit) & 1u) mB = u128_xor(mB, u128_set(i));
            }
            for (int s = 0; s < 14; s++) {
                uint8_t r = GMUL_BIT_ROW[be->nl[s]][bit];
                if (r) mZ = u112_or_byte(mZ, s, r);
            }
            for (int j = 0; j < n_bPivs; j++) {
                if (u128_get(mB, S->bPivs[j].col)) {
                    mB = u128_xor(mB, S->bPivs[j].mB);
                    mZ = u112_xor(mZ, S->bPivs[j].mZ);
                    cBit ^= S->bPivs[j].cBit;
                }
            }
            if (!u128_is_zero(mB)) {
                int col = u128_ctz(mB);
                for (int j = 0; j < n_bPivs; j++) {
                    if (u128_get(S->bPivs[j].mB, col)) {
                        S->bPivs[j].mB   = u128_xor(S->bPivs[j].mB, mB);
                        S->bPivs[j].mZ   = u112_xor(S->bPivs[j].mZ, mZ);
                        S->bPivs[j].cBit ^= cBit;
                    }
                }
                S->bPivs[n_bPivs].col = col;
                S->bPivs[n_bPivs].mB  = mB;
                S->bPivs[n_bPivs].mZ  = mZ;
                S->bPivs[n_bPivs].cBit = cBit;
                n_bPivs++;
                qsort(S->bPivs, (size_t)n_bPivs, sizeof(BPivot), cmp_bpivot);
            } else {
                quotRaw[n_quotRaw++] = (QuotEq){mZ, cBit};
            }
        }
    }

    S->rank_lin = n_bPivs;
    memset(S->hasPiv, 0, sizeof(S->hasPiv));
    for (int j = 0; j < n_bPivs; j++) {
        S->bPivByCol[S->bPivs[j].col] = S->bPivs[j];
        S->hasPiv[S->bPivs[j].col] = true;
    }
    int free_col = -1;
    for (int i = 0; i < n_lin; i++) {
        if (!S->hasPiv[i]) { free_col = i; break; }
    }
    if (n_bPivs != n_lin - 1 || free_col < 0 || free_col >= 35) return false;
    S->free_col = free_col;

    /* Verify 1-dim kernel is exact v_swap (bits 0..34 only!) */
    for (int i = 0; i < n_lin; i++) {
        if (!S->hasPiv[i]) continue;
        bool depends_on_free = u128_get(S->bPivByCol[i].mB, free_col);
        if (depends_on_free != (i < 35)) return false;
    }

    /* Extract exact row-echelon basis of quotient equations Q */
    S->rank_q = extract_kernel_basis(quotRaw, n_quotRaw,
                                     (u112_t){0, 0}, (u112_t){~0ULL, 0xffffULL},
                                     S->Q, NULL, 64);
    if (S->rank_q != 46 - b4) return false;

    /* Step 3: Automatically test all 24 permutations of {3,4,5,6} for optimal R4 staircase */
    int perms[24][4];
    int np = 0;
    int base4[4] = {3, 4, 5, 6};
    for (int a = 0; a < 4; a++)
      for (int b = 0; b < 4; b++) if (b != a)
        for (int c = 0; c < 4; c++) if (c != a && c != b)
          for (int d = 0; d < 4; d++) if (d != a && d != b && d != c) {
              perms[np][0] = base4[a];
              perms[np][1] = base4[b];
              perms[np][2] = base4[c];
              perms[np][3] = base4[d];
              np++;
          }

    int best_ord[4] = {3, 4, 5, 6};
    double best_score = 1e30;
    int best_peak = 999;
    for (int p = 0; p < 24; p++) {
        int sub[5] = {perms[p][0], perms[p][1], perms[p][2], perms[p][3], 2};
        int e_cum[5];
        int cur_sub[5];
        for (int k = 0; k < 5; k++) {
            cur_sub[k] = sub[k];
            u112_t km = subset_mask_112(cur_sub, k + 1);
            int r_proj = gf2_rank_projected(S->Q, S->rank_q, km);
            e_cum[k] = S->rank_q - r_proj;
        }
        int sz[5];
        int peak = 0;
        double work = 0.0;
        for (int k = 0; k < 5; k++) {
            sz[k] = 8 * (k + 1) - e_cum[k];
            if (k < 4 && sz[k] > peak) peak = sz[k];
            work += pow(2.0, (double)sz[k]);
        }
        work += pow(2.0, (double)(sz[3] + 8)); /* R4->R5 streaming step */
        double score = (double)peak * 100.0 + log2(work);
        if (peak < best_peak || (peak == best_peak && score < best_score)) {
            best_peak = peak;
            best_score = score;
            for (int k = 0; k < 4; k++) best_ord[k] = perms[p][k];
        }
    }
    for (int k = 0; k < 4; k++) S->ord[k] = best_ord[k];
    S->ord[4] = 2;

    /* Step 4: Exact Filtration Basis Extraction (B0..B4 internal, B5 cross-side) */
    QuotEq rem[64];
    int n_rem = S->rank_q;
    memcpy(rem, S->Q, (size_t)n_rem * sizeof(QuotEq));

    int total_int = 0;
    for (int st = 0; st < 5; st++) {
        u112_t keep_m = subset_mask_112(S->ord, st + 1);
        u112_t elim_m = complement_mask_112(keep_m);
        u112_t sbox_m = subset_mask_112(&S->ord[st], 1);

        QuotEq bk[64];
        uint64_t combs[64];
        int nk = extract_kernel_basis(rem, n_rem, elim_m, sbox_m, bk, combs, 64);
        assert(nk <= 24);

        /* Verify every row in bk vanishes outside keep_m */
        for (int j = 0; j < nk; j++) {
            u112_t chk = {bk[j].mZ.lo & elim_m.lo, bk[j].mZ.hi & elim_m.hi};
            if (!u112_is_zero(chk)) { CHECK(0 && "bk leak outside keep_m"); }
        }

        S->stage_n[st] = nk;
        S->stage_off[st] = total_int;
        for (int j = 0; j < nk; j++) S->B_int[total_int + j] = bk[j];
        total_int += nk;
        S->e_profile[st] = total_int;

        /* Quotient out span(bk) from rem: keep exact complement of rem[0..n_rem-1] modulo bk[0..nk-1] */
        if (nk > 0 && n_rem > 0) {
            u112_t pivs[128];
            int pbit[128];
            int np = 0;
            /* Insert bk[0..nk-1] first into RREF */
            for (int j = 0; j < nk; j++) {
                u112_t v = bk[j].mZ;
                for (int q = 0; q < np; q++) {
                    int pb = pbit[q];
                    bool set = (pb < 64) ? (((v.lo >> pb) & 1ULL) != 0) : (((v.hi >> (pb - 64)) & 1ULL) != 0);
                    if (set) v = u112_xor(v, pivs[q]);
                }
                CHECK(!u112_is_zero(v));
                int pb = (v.lo) ? __builtin_ctzll(v.lo) : (64 + __builtin_ctzll(v.hi));
                for (int q = 0; q < np; q++) {
                    bool set = (pb < 64) ? (((pivs[q].lo >> pb) & 1ULL) != 0) : (((pivs[q].hi >> (pb - 64)) & 1ULL) != 0);
                    if (set) pivs[q] = u112_xor(pivs[q], v);
                }
                pivs[np] = v;
                pbit[np] = pb;
                np++;
            }
            /* Now scan rem[0..n_rem-1] and retain those linearly independent of span(bk) */
            QuotEq next_rem[64];
            int next_n = 0;
            for (int i = 0; i < n_rem; i++) {
                u112_t v = rem[i].mZ;
                for (int q = 0; q < np; q++) {
                    int pb = pbit[q];
                    bool set = (pb < 64) ? (((v.lo >> pb) & 1ULL) != 0) : (((v.hi >> (pb - 64)) & 1ULL) != 0);
                    if (set) v = u112_xor(v, pivs[q]);
                }
                if (!u112_is_zero(v)) {
                    int pb = (v.lo) ? __builtin_ctzll(v.lo) : (64 + __builtin_ctzll(v.hi));
                    for (int q = 0; q < np; q++) {
                        bool set = (pb < 64) ? (((pivs[q].lo >> pb) & 1ULL) != 0) : (((pivs[q].hi >> (pb - 64)) & 1ULL) != 0);
                        if (set) pivs[q] = u112_xor(pivs[q], v);
                    }
                    pivs[np] = v;
                    pbit[np] = pb;
                    np++;
                    next_rem[next_n++] = rem[i];
                }
            }
            CHECK(next_n == n_rem - nk);
            memcpy(rem, next_rem, (size_t)next_n * sizeof(QuotEq));
            n_rem = next_n;
        }
    }

    /* Reduce remaining cross-side rows rem[0..n_rem-1] to full rank basis B_cross */
    S->total_int_eqs = total_int;
    S->n_cross = extract_kernel_basis(rem, n_rem,
                                      (u112_t){0, 0}, (u112_t){~0ULL, 0xffffULL},
                                      S->B_cross, NULL, 64);
    CHECK(S->total_int_eqs + S->n_cross == S->rank_q);
    CHECK(S->total_int_eqs <= 64);
    CHECK(S->n_cross <= 28);

    /* Step 5: Compute exact 24-byte cold_map and 32-byte yk3_map by symbolic substitution */
    memset(&S->cold_map, 0, sizeof(S->cold_map));
    memset(&S->yk3_map, 0, sizeof(S->yk3_map));

    AffineMap tmp;
    for (int i = 0; i < 16; i++) {
        /* Y3[0..15] -> yk3_map[0..15] */
        affine_from_byte_expr(&Y3[i], n_lin, S->bPivByCol, &tmp);
        S->yk3_map.c[i] = tmp.c[0];
        memcpy(S->yk3_map.mZ[i], tmp.mZ[0], sizeof(tmp.mZ[0]));

        /* K3[0..15] -> yk3_map[16..31] AND cold_map[0..15] */
        affine_from_byte_expr(&K3[i], n_lin, S->bPivByCol, &tmp);
        S->yk3_map.c[16 + i] = tmp.c[0];
        memcpy(S->yk3_map.mZ[16 + i], tmp.mZ[0], sizeof(tmp.mZ[0]));
        S->cold_map.c[i] = tmp.c[0];
        memcpy(S->cold_map.mZ[i], tmp.mZ[0], sizeof(tmp.mZ[0]));
    }
    for (int k = 0; k < 6; k++) {
        /* Y2[1,2,3,8,9,11] -> cold_map[16..21] */
        affine_from_byte_expr(&Y2_exprs[k], n_lin, S->bPivByCol, &tmp);
        S->cold_map.c[16 + k] = tmp.c[0];
        memcpy(S->cold_map.mZ[16 + k], tmp.mZ[0], sizeof(tmp.mZ[0]));
    }

    /* X6_pre_lin = W5[8] ^ K3[0] ^ K3[8] ^ (RCON[4]^RCON[5] = 0x18) -> cold_map[22]
     * Note: K5[8] = W[22][0] = K3[8] ^ K3[0] ^ S(K3[13]) ^ RCON[4] ^ S(K4[13]) ^ RCON[5] (NO K3[4]!)
     * Z5[8..11] = [Y5[8], Y5[13], Y5[2], Y5[7]] -> W5[8] = 2*Y5[8] ^ 3*Y5[13] ^ Y5[2] ^ Y5[7] */
    {
        ByteExpr w5_8 = expr_const(0x18);
        ByteExpr t = expr_const(0);
        expr_add_scaled(&t, &getY[5][8], 2);  w5_8 = expr_xor(w5_8, t);
        memset(&t, 0, sizeof(t));
        expr_add_scaled(&t, &getY[5][13], 3); w5_8 = expr_xor(w5_8, t);
        w5_8 = expr_xor(w5_8, getY[5][2]);
        w5_8 = expr_xor(w5_8, getY[5][7]);
        w5_8 = expr_xor(w5_8, K3[0]);
        w5_8 = expr_xor(w5_8, K3[8]);
        affine_from_byte_expr(&w5_8, n_lin, S->bPivByCol, &tmp);
        S->cold_map.c[22] = tmp.c[0];
        memcpy(S->cold_map.mZ[22], tmp.mZ[0], sizeof(tmp.mZ[0]));
    }

    /* K4_13_lin = K3[13] ^ K3[9] ^ K3[5] ^ K3[1] -> cold_map[23] */
    {
        ByteExpr k4_13l = expr_xor(expr_xor(K3[13], K3[9]), expr_xor(K3[5], K3[1]));
        affine_from_byte_expr(&k4_13l, n_lin, S->bPivByCol, &tmp);
        S->cold_map.c[23] = tmp.c[0];
        memcpy(S->cold_map.mZ[23], tmp.mZ[0], sizeof(tmp.mZ[0]));
    }

    /* 4 additional inactive X5 linear bases W4[p] ^ K3[p] for p in {5, 10, 9, 14} -> cold_map[12..15]
     * (upper 32b of c1; K3[12..15] are already known as u_sbox[3..6] and stored in yk3_map[28..31]!) */
    {
        const uint8_t inact_pos2[4] = {5, 10, 9, 14};
        for (int k = 0; k < 4; k++) {
            ByteExpr e = expr_xor(W4[inact_pos2[k]], K3[inact_pos2[k]]);
            affine_from_byte_expr(&e, n_lin, S->bPivByCol, &tmp);
            S->cold_map.c[12 + k] = tmp.c[0];
            memcpy(S->cold_map.mZ[12 + k], tmp.mZ[0], sizeof(tmp.mZ[0]));
        }
    }

    /* 8 inactive X5 linear bases W4[p] ^ K3[p] for p in {0, 15, 4, 3, 12, 1, 6, 11} -> cold_map[26..33] (c3) */
    {
        const uint8_t inact_pos[8] = {0, 15, 4, 3, 12, 1, 6, 11};
        for (int k = 0; k < 8; k++) {
            ByteExpr e = expr_xor(W4[inact_pos[k]], K3[inact_pos[k]]);
            affine_from_byte_expr(&e, n_lin, S->bPivByCol, &tmp);
            S->cold_map.c[26 + k] = tmp.c[0];
            memcpy(S->cold_map.mZ[26 + k], tmp.mZ[0], sizeof(tmp.mZ[0]));
        }
    }

    /* Step 6: Build 32-byte valid_X6_8 double-DDT-conv compat bitmap:
     * u = S(x6_8) ^ S(x6_8 ^ dX6[8]) must satisfy exact Section 3.7 double-DDT convolution > 0:
     *   CONV[1*u][dY1[2]] > 0 && CONV[1*u][dY1[5]] > 0 && CONV[2*u][dY1[8]] > 0 && CONV[3*u][dY1[15]] > 0
     */
    uint8_t dx6_8 = tr->dX[5][8];
    uint8_t dy1_2 = tr->dY[0][2], dy1_5 = tr->dY[0][5], dy1_8 = tr->dY[0][8], dy1_15 = tr->dY[0][15];
    memset(S->valid_x6_mask, 0, sizeof(S->valid_x6_mask));
    memset(S->valid_x6_u, 0, sizeof(S->valid_x6_u));
    for (int x = 0; x < 256; x++) {
        uint8_t u = (uint8_t)(SBOX[x] ^ SBOX[x ^ dx6_8]);
        if (u != 0 &&
            DDT_CONV[u][dy1_2] > 0 &&
            DDT_CONV[u][dy1_5] > 0 &&
            DDT_CONV[GMUL[2][u]][dy1_8] > 0 &&
            DDT_CONV[GMUL[3][u]][dy1_15] > 0) {
            S->valid_x6_mask[x >> 6] |= (1ULL << (x & 63));
            S->valid_x6_u[x] = u;
        }
    }
    int valid_x6_cnt = 0;
    for (int w = 0; w < 4; w++) valid_x6_cnt += __builtin_popcountll(S->valid_x6_mask[w]);
    S->fuse_l2_hot = (valid_x6_cnt >= 128);

    /* Step 7: Build outbound DDT root candidate tables for the 4 active R1 bytes {2,5,8,15} */
    for (int k = 0; k < 4; k++) {
        uint8_t dy1 = tr->dY[0][R1_ACT_POS[k]];
        uint16_t off = 0;
        for (int dc = 0; dc < 256; dc++) {
            S->ddt_cands_off[k][dc] = off;
            if (dc != 0 && DDT[dc][dy1] > 0) {
                for (int x = 0; x < 256; x++) {
                    uint8_t y = SBOX[x];
                    uint8_t dm = (uint8_t)(x ^ INV_SBOX[y ^ dy1]);
                    if (dm == dc) {
                        S->ddt_cands_y1[k][off++] = y;
                    }
                }
            }
        }
        S->ddt_cands_off[k][256] = off;
        memset(S->ddt_compat_mask[k], 0, sizeof(S->ddt_compat_mask[k]));
        for (int dc = 1; dc < 256; dc++) {
            if (DDT[dc][dy1] > 0) {
                S->ddt_compat_mask[k][dc >> 6] |= (1ULL << (dc & 63));
            }
        }
    }

    /* Step 8: Precompute S-box LUTs for staircase filters, cross-side syndrome, hot, cold, and (Y3,K3) */
    for (int st = 0; st < 5; st++) {
        int nk = S->stage_n[st];
        int off = S->stage_off[st];
        int s = S->ord[st];
        for (int b = 0; b < nk; b++) {
            uint64_t m0[2][4] = {{0}};
            u112_t ez = S->B_int[off + b].mZ;
            for (int u = 0; u < 256; u++) {
                uint8_t su = SBOX[u];
                uint8_t par = (uint8_t)(__builtin_parity(u112_get_byte(ez, s) & u) ^
                                        __builtin_parity(u112_get_byte(ez, 7 + s) & su));
                m0[par][u >> 6] |= (1ULL << (u & 63));
            }
            memcpy(S->gk_bs[st][b][0], m0[0], 32);
            memcpy(S->gk_bs[st][b][1], m0[1], 32);
        }
    }

    /* Precompute incremental g_acc contribution gint_lut[s][u] across all internal eqs B_int[0..total_int_eqs-1] */
    for (int s = 0; s < 7; s++) {
        for (int u = 0; u < 256; u++) {
            uint8_t su = SBOX[u];
            uint64_t g = 0;
            for (int m = 0; m < S->total_int_eqs; m++) {
                u112_t ez = S->B_int[m].mZ;
                uint8_t par = (uint8_t)((__builtin_parity(u112_get_byte(ez, s) & u) ^
                                         __builtin_parity(u112_get_byte(ez, 7 + s) & su)) & 1);
                if (s == S->ord[0]) par ^= S->B_int[m].cBit;
                g |= ((uint64_t)par << m);
            }
            S->gint_lut[s][u] = g;
        }
    }

    /* Precompute cross_lut, hot_lut, cold_lut, yk3_lut (folding all constants cleanly into s=0!) */
    for (int s = 0; s < 7; s++) {
        for (int u = 0; u < 256; u++) {
            uint8_t su = SBOX[u];

            /* Cross-side syndrome contribution (cBit folded into s=0) */
            uint32_t syn = 0;
            for (int m = 0; m < S->n_cross; m++) {
                u112_t ez = S->B_cross[m].mZ;
                uint8_t par = (uint8_t)((__builtin_parity(u112_get_byte(ez, s) & u) ^
                                         __builtin_parity(u112_get_byte(ez, 7 + s) & su)) & 1);
                uint8_t cb = (s == 0) ? (S->B_cross[m].cBit ^ par) : par;
                syn |= ((uint32_t)cb << m);
            }
            S->cross_lut[s][u] = syn;

            /* Hot 2 bytes (folded into s=0!) */
            uint8_t hx = eval_affine_sbox_byte(S->cold_map.mZ[22], (s == 0) ? S->cold_map.c[22] : 0, s, (uint8_t)u, su);
            uint8_t hk = eval_affine_sbox_byte(S->cold_map.mZ[23], (s == 0) ? S->cold_map.c[23] : 0, s, (uint8_t)u, su);
            S->hot_lut[s][u] = (uint16_t)hx | ((uint16_t)hk << 8);

            /* Cold 4 x uint64_t:
             *   cw[0] (bytes 0..7)  <- cold_map[0..7]   (K3[0..7])
             *   cw[1] (bytes 8..15) <- cold_map[8..15]  (K3[8..11], W4^K3[5,10,9,14])
             *   cw[2] (bytes 16..21)<- cold_map[16..21] (Y2[1,2,3,8,9,11])
             *   cw[3] (bytes 24..31)<- cold_map[26..33] (W4^K3[0,15,4,3,12,1,6,11]) */
            static const uint8_t pack_idx[22] = {
                0,1,2,3,4,5,6,7, 8,9,10,11,12,13,14,15, 16,17,18,19,20,21
            };
            uint64_t cw[4] = {0, 0, 0, 0};
            for (int j = 0; j < 22; j++) {
                int src = pack_idx[j];
                uint8_t v = eval_affine_sbox_byte(S->cold_map.mZ[src], (s == 0) ? S->cold_map.c[src] : 0, s, (uint8_t)u, su);
                cw[j >> 3] |= ((uint64_t)v) << (8 * (j & 7));
            }
            for (int j = 0; j < 8; j++) {
                uint8_t v = eval_affine_sbox_byte(S->cold_map.mZ[26 + j], (s == 0) ? S->cold_map.c[26 + j] : 0, s, (uint8_t)u, su);
                cw[3] |= ((uint64_t)v) << (8 * j);
            }
            S->cold_lut[s][0][u] = cw[0];
            S->cold_lut[s][1][u] = cw[1];
            S->cold_lut[s][2][u] = cw[2];
            S->cold_lut[s][3][u] = cw[3];

            /* Full 32-byte (Y3, K3) affine XOR table (folded into s=0!) */
            for (int j = 0; j < 32; j++) {
                S->yk3_lut[s][u][j] = eval_affine_sbox_byte(S->yk3_map.mZ[j], (s == 0) ? S->yk3_map.c[j] : 0, s, (uint8_t)u, su);
            }
        }
    }

    return true;
}

/* ============================================================================
 * 5. Multithreaded Streaming MITM + 4-Layer Early-Abort Collision Engine
 * ============================================================================ */

typedef struct {
    uint8_t  x6_pre;
    uint8_t  k4_13;
} L2Hot; /* 2 bytes! 65536 * 2 = 128 KiB (sparse Layer 1 fast path) */

typedef struct {
    uint64_t c0;      /* K3[0..7] */
    uint64_t c1;      /* K3[8..11] (low 32b), W4^K3[5,10,9,14] (high 32b) */
    uint64_t c3;      /* W4^K3[0,15,4,3,12,1,6,11] */
    uint8_t  x6_pre;  /* hot byte 0 */
    uint8_t  k4_13;   /* hot byte 1 */
    uint8_t  u0;      /* X3[7] */
    uint8_t  u1;      /* X3[9] */
    uint32_t pad;     /* aligns L2Rec to exact 32 bytes (2 per 64B cache line!) */
} L2Rec; /* EXACTLY 32 bytes: 2 entries per 64B cache line (2.0 MiB total -> 1 cache miss/bucket!) */

typedef struct {
    uint8_t  u[4];       /* u_{s0}..u_{s3} */
    uint64_t g_acc;      /* accumulated internal equations B0..B3 */
    uint32_t syn;        /* partial cross-side syndrome from B5 */
    uint64_t cold0;      /* K3[0..7] */
    uint64_t cold1;      /* K3[8..15] */
    uint64_t cold2;      /* Y2[1,2,3,8,9,11] (bytes 0..5), W5_act[2,7] (bytes 6..7) */
    uint64_t cold3;      /* W4[p]^K3[p] for 8 inactive R5 bytes */
    uint16_t hot;        /* byte0=x6_pre, byte1=k4_13_lin */
} RNode; /* 64 bytes */

typedef struct {
    uint8_t h0[16];
    uint8_t m1[16];
    uint8_t m2[16];
    uint8_t d[16];
    uint8_t u[7];
} CollisionHit;

typedef enum {
    MODE_EARLY_ABORT = 0,
    MODE_NAIVE_FULL  = 1
} EvalMode;

typedef struct {
    uint64_t r4_filter_ops;
    uint64_t r5_filter_ops;
    uint64_t l2_lookups;
    uint64_t pairs_tested;
    uint64_t sb6_compat_pass;
    uint64_t c_ddt2_pass;
    uint64_t c_rhs2_pass;
    uint64_t c_rhs0_pass;
    uint64_t full_inverts;
    uint64_t sbox_evals;
    uint64_t collisions_found;
} SolverStats;

static inline void stats_add(SolverStats *dst, const SolverStats *src) {
    dst->r4_filter_ops    += src->r4_filter_ops;
    dst->r5_filter_ops    += src->r5_filter_ops;
    dst->l2_lookups       += src->l2_lookups;
    dst->pairs_tested     += src->pairs_tested;
    dst->sb6_compat_pass  += src->sb6_compat_pass;
    dst->c_ddt2_pass      += src->c_ddt2_pass;
    dst->c_rhs2_pass      += src->c_rhs2_pass;
    dst->c_rhs0_pass      += src->c_rhs0_pass;
    dst->full_inverts     += src->full_inverts;
    dst->sbox_evals       += src->sbox_evals;
    dst->collisions_found += src->collisions_found;
}

typedef struct {
    const SolverSetup *S;
    uint32_t           num_buckets;
    uint32_t          *bucket_off;
    L2Hot             *l2_hot; /* non-NULL when !S->fuse_l2_hot (128 KiB fast Layer 1 scan) */
    L2Rec             *l2_rec; /* 32B cache-line-coalesced Layer 1 + 2a bucket records (2.0 MiB) */
    uint64_t          *l2_c2;  /* 8B Y2[1,2,3,8,9,11] (512 KiB, ONLY touched in Layer 2b on ~0.1% pairs!) */

    RNode             *r2_nodes;
    size_t             r2_count;

    EvalMode           mode;
    uint64_t           max_pairs; /* 0 = unlimited (exhaustive) */
    int                max_hits;
    _Atomic uint64_t   next_r2_idx;
    _Atomic int        stop_flag;
    _Atomic uint64_t   global_pairs;

    pthread_mutex_t    hit_mu;
    CollisionHit      *hits;
    int                hit_cap;
    int                hit_count;

    SolverStats        total_stats;
} MCtx;

typedef struct {
    uint8_t  u[5];
    uint32_t syn;
    uint64_t c0, c1, c2;
    uint16_t hot;
    uint8_t  pad;
} L2BuildItem;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static double now_thread_cpu_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

typedef struct {
    int             tid;
    MCtx           *ctx;
    SolverStats     stats;
    size_t          r_counts[5];
    double          cpu_sec;
} WorkerArg;

/* Build R0 -> R1 -> R2 sequentially (fast: ~2^15 items, < 2 ms) */
static void build_r0_r1_r2(const SolverSetup *S,
                           RNode **out_r2, size_t *out_r2_cnt,
                           size_t r_counts[4]) {
    RNode *r0 = (RNode *)calloc(256, sizeof(RNode));
    CHECK(r0 != NULL);
    size_t n0 = 0;
    int s0 = S->ord[0];
    int nk0 = S->stage_n[0];

    if (nk0 == 0) {
        for (int u = 0; u < 256; u++) {
            RNode *nd = &r0[n0++];
            nd->u[0] = (uint8_t)u;
            nd->g_acc = S->gint_lut[s0][u];
            nd->syn = S->cross_lut[s0][u];
            nd->hot = S->hot_lut[s0][u];
            nd->cold0 = S->cold_lut[s0][0][u];
            nd->cold1 = S->cold_lut[s0][1][u];
            nd->cold2 = S->cold_lut[s0][2][u];
            nd->cold3 = S->cold_lut[s0][3][u];
            if (s0 == 4) nd->hot ^= (uint16_t)SBOX[u];
            if (s0 == 5) nd->hot ^= (uint16_t)((uint16_t)SBOX[u] << 8);
        }
    } else {
        for (int u = 0; u < 256; u++) {
            bool ok = true;
            uint8_t su = SBOX[u];
            for (int b = 0; b < nk0; b++) {
                u112_t ez = S->B_int[b].mZ;
                uint8_t par = (uint8_t)(S->B_int[b].cBit ^
                                        __builtin_parity(u112_get_byte(ez, s0) & u) ^
                                        __builtin_parity(u112_get_byte(ez, 7 + s0) & su));
                if (par) { ok = false; break; }
            }
            if (!ok) continue;
            RNode *nd = &r0[n0++];
            nd->u[0] = (uint8_t)u;
            nd->g_acc = S->gint_lut[s0][u];
            nd->syn = S->cross_lut[s0][u];
            nd->hot = S->hot_lut[s0][u];
            nd->cold0 = S->cold_lut[s0][0][u];
            nd->cold1 = S->cold_lut[s0][1][u];
            nd->cold2 = S->cold_lut[s0][2][u];
            nd->cold3 = S->cold_lut[s0][3][u];
            if (s0 == 4) nd->hot ^= (uint16_t)su;
            if (s0 == 5) nd->hot ^= (uint16_t)(su << 8);
        }
    }
    r_counts[0] = n0;

    /* Extend R0 -> R1 -> R2 */
    RNode *cur = r0;
    size_t cur_n = n0;
    RNode *nxt = NULL;

    for (int st = 1; st <= 2; st++) {
        size_t cap = cur_n * 16 + 4096;
        nxt = (RNode *)malloc(cap * sizeof(RNode));
        CHECK(nxt != NULL);
        size_t nn = 0;
        int nk = S->stage_n[st];
        int off = S->stage_off[st];
        int s = S->ord[st];

        for (size_t i = 0; i < cur_n; i++) {
            const RNode *p = &cur[i];
            uint64_t m0, m1, m2, m3;
            if (nk == 0) {
                m0 = m1 = m2 = m3 = ~0ULL;
            } else {
                uint64_t tgt = p->g_acc >> off;
                int b0 = (int)(tgt & 1ULL);
                m0 = S->gk_bs[st][0][b0][0];
                m1 = S->gk_bs[st][0][b0][1];
                m2 = S->gk_bs[st][0][b0][2];
                m3 = S->gk_bs[st][0][b0][3];
                for (int b = 1; b < nk; b++) {
                    int bit = (int)((tgt >> b) & 1ULL);
                    m0 &= S->gk_bs[st][b][bit][0];
                    m1 &= S->gk_bs[st][b][bit][1];
                    m2 &= S->gk_bs[st][b][bit][2];
                    m3 &= S->gk_bs[st][b][bit][3];
                    if ((m0 | m1 | m2 | m3) == 0) goto done_parent_build;
                }
            }
            uint64_t words[4] = {m0, m1, m2, m3};
            for (int w = 0; w < 4; w++) {
                uint64_t msk = words[w];
                while (msk) {
                    int bit = __builtin_ctzll(msk);
                    msk &= msk - 1;
                    uint8_t u = (uint8_t)(w * 64 + bit);
                    if (nn >= cap) {
                        cap = cap * 2 + 4096;
                        nxt = (RNode *)realloc(nxt, cap * sizeof(RNode));
                        CHECK(nxt != NULL);
                    }
                    RNode *nd = &nxt[nn++];
                    *nd = *p;
                    nd->u[st] = u;
                    nd->g_acc ^= S->gint_lut[s][u];
                    nd->syn   ^= S->cross_lut[s][u];
                    nd->hot   ^= S->hot_lut[s][u];
                    nd->cold0 ^= S->cold_lut[s][0][u];
                    nd->cold1 ^= S->cold_lut[s][1][u];
                    nd->cold2 ^= S->cold_lut[s][2][u];
                    nd->cold3 ^= S->cold_lut[s][3][u];
                    if (s == 4) nd->hot ^= (uint16_t)SBOX[u];
                    if (s == 5) nd->hot ^= (uint16_t)((uint16_t)SBOX[u] << 8);
                }
            }
        done_parent_build:;
        }
        free(cur);
        cur = nxt;
        cur_n = nn;
        r_counts[st] = cur_n;
    }

    *out_r2 = cur;
    *out_r2_cnt = cur_n;
}

/* Build L2 bucket table (2^{16} entries, split Hot/Cold SoA inside contiguous buckets) */
static void build_l2_table(MCtx *ctx) {
    const SolverSetup *S = ctx->S;
    L2BuildItem *items = (L2BuildItem *)malloc(65536 * sizeof(L2BuildItem));
    uint32_t *counts = (uint32_t *)calloc(ctx->num_buckets, sizeof(uint32_t));
    CHECK(items != NULL && counts != NULL);

    /* cBit is folded into cross_lut[0], so base_syn = 0 */

    for (int u0 = 0; u0 < 256; u0++) {
        uint32_t syn0 = S->cross_lut[0][u0];
        uint16_t hot0 = S->hot_lut[0][u0];
        uint64_t c00  = S->cold_lut[0][0][u0];
        uint64_t c01  = S->cold_lut[0][1][u0];
        uint64_t c02  = S->cold_lut[0][2][u0];
        for (int u1 = 0; u1 < 256; u1++) {
            uint32_t idx = ((uint32_t)u0 << 8) | (uint32_t)u1;
            uint32_t syn = syn0 ^ S->cross_lut[1][u1];
            items[idx].u[0] = (uint8_t)u0;
            items[idx].u[1] = (uint8_t)u1;
            items[idx].syn  = syn;
            items[idx].hot  = hot0 ^ S->hot_lut[1][u1];
            items[idx].c0   = c00 ^ S->cold_lut[1][0][u1];
            items[idx].c1   = c01 ^ S->cold_lut[1][1][u1];
            items[idx].c2   = c02 ^ S->cold_lut[1][2][u1];
            counts[syn]++;
        }
    }

    uint32_t *off = (uint32_t *)malloc((ctx->num_buckets + 1) * sizeof(uint32_t));
    CHECK(off != NULL);
    uint32_t running = 0;
    for (uint32_t b = 0; b < ctx->num_buckets; b++) {
        off[b] = running;
        running += counts[b];
    }
    off[ctx->num_buckets] = running;

    L2Rec    *l2_rec = (L2Rec *)aligned_alloc(64, 65536 * sizeof(L2Rec));
    uint64_t *l2_c2  = (uint64_t *)malloc(65536 * sizeof(uint64_t));
    CHECK(l2_rec != NULL && l2_c2 != NULL);
    CHECK(sizeof(L2Rec) == 32);
    L2Hot *l2_hot = S->fuse_l2_hot ? NULL : (L2Hot *)malloc(65536 * sizeof(L2Hot));
    CHECK(S->fuse_l2_hot || l2_hot != NULL);

    uint32_t *cursor = (uint32_t *)malloc(ctx->num_buckets * sizeof(uint32_t));
    CHECK(cursor != NULL);
    memcpy(cursor, off, ctx->num_buckets * sizeof(uint32_t));

    for (int i = 0; i < 65536; i++) {
        const L2BuildItem *it = &items[i];
        uint32_t dst = cursor[it->syn]++;
        uint8_t x6p = (uint8_t)(it->hot & 0xffu);
        uint8_t k41 = (uint8_t)(it->hot >> 8);
        l2_rec[dst].c0     = it->c0;
        l2_rec[dst].c1     = it->c1;
        l2_rec[dst].c3     = S->cold_lut[0][3][it->u[0]] ^ S->cold_lut[1][3][it->u[1]];
        l2_rec[dst].x6_pre = x6p;
        l2_rec[dst].k4_13  = k41;
        l2_rec[dst].u0     = it->u[0];
        l2_rec[dst].u1     = it->u[1];
        l2_rec[dst].pad    = 0;
        l2_c2[dst]         = it->c2;
        if (l2_hot) {
            l2_hot[dst].x6_pre = x6p;
            l2_hot[dst].k4_13  = k41;
        }
    }

    free(items);
    free(counts);
    free(cursor);

    ctx->bucket_off = off;
    ctx->l2_hot = l2_hot;
    ctx->l2_rec = l2_rec;
    ctx->l2_c2  = l2_c2;
}

/* Reconstruct (Y3, K3) in 7 table lookups + 7 x 32-byte XORs, then invert to (H0, M1, M2)
 * and verify full 7-round FIPS-197 AES-128-MMO collision! */
static bool full_reconstruct_and_verify(const SolverSetup *S,
                                        const uint8_t u[7],
                                        CollisionHit *hit,
                                        uint64_t *sbox_evals) {
    uint8_t yk[32];
    memset(yk, 0, 32);
    for (int s = 0; s < 7; s++) {
        const uint8_t *row = S->yk3_lut[s][u[s]];
        for (int j = 0; j < 32; j++) yk[j] ^= row[j];
    }
    const uint8_t *Y3 = yk;
    const uint8_t *K3 = yk + 16;

    /* Exact S-box count: 28 (K3->K0..K7) + 52 (48 InvSB + 4 active R1 InvSB) + 224 (2x 7r AES) = 304 */
    *sbox_evals += 304;

    uint8_t rks[8][16];
    aes128_key_expand_from_k3(K3, rks);

    /* X3 = InvSB(Y3) -> Z2 = InvMC(X3 ^ K2) -> Y2 = InvSR(Z2) -> X2 = InvSB(Y2) */
    uint8_t X3[16], t[16], Z2[16], Y2[16], X2[16], Z1[16], Y1[16], X1[16], dm[16];
    for (int i = 0; i < 16; i++) X3[i] = INV_SBOX[Y3[i]];
    for (int i = 0; i < 16; i++) t[i]  = X3[i] ^ rks[2][i];
    apply_inv_mc(t, Z2);
    apply_inv_sr(Z2, Y2);
    for (int i = 0; i < 16; i++) X2[i] = INV_SBOX[Y2[i]];

    /* Z1 = InvMC(X2 ^ K1) -> Y1 = InvSR(Z1) -> X1 = InvSB(Y1) -> M1 = X1 ^ K0
     * Note: dY1[0..15] is fixed by the trail; for active R1 bytes {2,5,8,15},
     * X2_i = X1[i] ^ INV_SBOX[Y1[i] ^ dY1[i]] uniquely gives M2[i] = X2_i ^ K0[i]! */
    for (int i = 0; i < 16; i++) t[i] = X2[i] ^ rks[1][i];
    apply_inv_mc(t, Z1);
    apply_inv_sr(Z1, Y1);
    for (int i = 0; i < 16; i++) {
        X1[i] = INV_SBOX[Y1[i]];
        dm[i] = S->tr.dY[0][i] ? (uint8_t)(X1[i] ^ INV_SBOX[Y1[i] ^ S->tr.dY[0][i]]) : 0;
    }
    for (int i = 0; i < 16; i++) {
        hit->h0[i] = rks[0][i];
        hit->m1[i] = X1[i] ^ rks[0][i];
        hit->m2[i] = hit->m1[i] ^ dm[i];
    }
    memcpy(hit->u, u, 7);

    /* Full FIPS-197 7-round AES-128-MMO collision check */
    uint8_t d1[16], d2[16];
    aes7_encrypt_with_rks(rks, hit->m1, d1);
    aes7_encrypt_with_rks(rks, hit->m2, d2);
    uint8_t dig1[16], dig2[16];
    for (int i = 0; i < 16; i++) {
        dig1[i] = d1[i] ^ hit->m1[i];
        dig2[i] = d2[i] ^ hit->m2[i];
        if (dig1[i] != dig2[i]) return false;
    }
    if (memcmp(hit->m1, hit->m2, 16) == 0) return false;
    memcpy(hit->d, dig1, 16);
    return true;
}

static void record_hit(MCtx *ctx, const CollisionHit *hit) {
    pthread_mutex_lock(&ctx->hit_mu);
    if (ctx->hit_count < ctx->hit_cap) {
        ctx->hits[ctx->hit_count++] = *hit;
    }
    if (ctx->max_hits > 0 && ctx->hit_count >= ctx->max_hits) {
        atomic_store_explicit(&ctx->stop_flag, 1, memory_order_relaxed);
    }
    pthread_mutex_unlock(&ctx->hit_mu);
}

/* ============================================================================
 * 5. Multithreaded Streaming MITM + 4-Layer Early-Abort Collision Engine
 * ============================================================================ */

static void *worker_thread_fn(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    MCtx *ctx = wa->ctx;
    const SolverSetup *S = ctx->S;
    EvalMode mode = ctx->mode;
    const bool unlimited = (ctx->max_pairs == 0);
    const uint64_t pair_limit = ctx->max_pairs;

    const int nk3 = S->stage_n[3];
    const int off3 = S->stage_off[3];
    const int nk4 = S->stage_n[4];
    const int off4 = S->stage_off[4];
    const int s3 = S->ord[3];

    const uint8_t inv13 = GINV[13];
    const uint8_t inv9  = GINV[9];

    const uint64_t *valid_x6_mask = S->valid_x6_mask;
    const uint8_t  *valid_x6_u    = S->valid_x6_u;
    const uint32_t *bucket_off    = ctx->bucket_off;
    const L2Hot    *l2_hot        = ctx->l2_hot;
    const L2Rec    *l2_rec        = ctx->l2_rec;
    const uint64_t *l2_c2         = ctx->l2_c2;

    const size_t total_r2 = ctx->r2_count;
    const size_t BATCH = 128;

    uint8_t u_full[7];
    uint8_t K2_buf[16], K1_buf[16];
    size_t local_r3_cnt = 0, local_r4_cnt = 0;
    double tcpu0 = now_thread_cpu_sec();

    while (!atomic_load_explicit(&ctx->stop_flag, memory_order_relaxed)) {
        size_t start = atomic_fetch_add_explicit(&ctx->next_r2_idx, BATCH, memory_order_relaxed);
        if (start >= total_r2) break;
        size_t end = start + BATCH;
        if (end > total_r2) end = total_r2;

        for (size_t i = start; i < end; i++) {
            if (!unlimited && wa->stats.pairs_tested >= pair_limit) goto worker_done;
            if (atomic_load_explicit(&ctx->stop_flag, memory_order_relaxed)) goto worker_done;

            const RNode *p2 = &ctx->r2_nodes[i];

            /* Filter R2 -> R3 (adding s3) with 256-bit bitset */
            uint64_t m0, m1, m2, m3;
            if (nk3 == 0) {
                m0 = m1 = m2 = m3 = ~0ULL;
            } else {
                uint64_t tgt = p2->g_acc >> off3;
                int b0 = (int)(tgt & 1ULL);
                m0 = S->gk_bs[3][0][b0][0];
                m1 = S->gk_bs[3][0][b0][1];
                m2 = S->gk_bs[3][0][b0][2];
                m3 = S->gk_bs[3][0][b0][3];
                for (int b = 1; b < nk3; b++) {
                    int bit = (int)((tgt >> b) & 1ULL);
                    m0 &= S->gk_bs[3][b][bit][0];
                    m1 &= S->gk_bs[3][b][bit][1];
                    m2 &= S->gk_bs[3][b][bit][2];
                    m3 &= S->gk_bs[3][b][bit][3];
                    if ((m0 | m1 | m2 | m3) == 0) goto next_r2;
                }
            }
            wa->stats.r4_filter_ops++;

            uint64_t w3[4] = {m0, m1, m2, m3};
            for (int ww = 0; ww < 4; ww++) {
                uint64_t msk3 = w3[ww];
                while (msk3) {
                    int bit3 = __builtin_ctzll(msk3);
                    msk3 &= msk3 - 1;
                    uint8_t u_s3 = (uint8_t)(ww * 64 + bit3);
                    local_r3_cnt++;

                    /* Now we have a complete R4 = {K3[12..15]} tuple in registers! */
                    uint64_t g_acc4 = p2->g_acc ^ S->gint_lut[s3][u_s3];
                    uint32_t syn4   = p2->syn ^ S->cross_lut[s3][u_s3];
                    uint16_t hot4   = p2->hot ^ S->hot_lut[s3][u_s3];
                    uint64_t r4_c0  = p2->cold0 ^ S->cold_lut[s3][0][u_s3];
                    uint64_t r4_c1  = p2->cold1 ^ S->cold_lut[s3][1][u_s3];
                    uint64_t r4_c2  = p2->cold2 ^ S->cold_lut[s3][2][u_s3];
                    uint64_t r4_c3  = p2->cold3 ^ S->cold_lut[s3][3][u_s3];
                    uint8_t su3     = SBOX[u_s3];
                    if (s3 == 4) hot4 ^= (uint16_t)su3;
                    if (s3 == 5) hot4 ^= (uint16_t)((uint16_t)su3 << 8);

                    /* Complete exact u3..u6 = K3[12..15] directly from staircase bytes! */
                    uint8_t u_sbox[7]; /* indexed by canonical S-box id 0..6 */
                    u_sbox[S->ord[0]] = p2->u[0];
                    u_sbox[S->ord[1]] = p2->u[1];
                    u_sbox[S->ord[2]] = p2->u[2];
                    u_sbox[S->ord[3]] = u_s3;
                    uint8_t su_k3_12 = SBOX[u_sbox[3]];
                    uint8_t su_k3_13 = SBOX[u_sbox[4]];
                    uint8_t su_k3_14 = SBOX[u_sbox[5]];
                    uint8_t su_k3_15 = SBOX[u_sbox[6]];

                    /* Stream R4 -> R5 by adding s4 = 2 = X3[13] */
                    uint64_t f0, f1, f2, f3;
                    if (nk4 == 0) {
                        f0 = f1 = f2 = f3 = ~0ULL;
                    } else if (nk4 == 1) {
                        int b0 = (int)((g_acc4 >> off4) & 1ULL);
                        f0 = S->gk_bs[4][0][b0][0];
                        f1 = S->gk_bs[4][0][b0][1];
                        f2 = S->gk_bs[4][0][b0][2];
                        f3 = S->gk_bs[4][0][b0][3];
                    } else {
                        uint64_t tgt4 = g_acc4 >> off4;
                        int b0 = (int)(tgt4 & 1ULL);
                        f0 = S->gk_bs[4][0][b0][0];
                        f1 = S->gk_bs[4][0][b0][1];
                        f2 = S->gk_bs[4][0][b0][2];
                        f3 = S->gk_bs[4][0][b0][3];
                        for (int b = 1; b < nk4; b++) {
                            int bit = (int)((tgt4 >> b) & 1ULL);
                            f0 &= S->gk_bs[4][b][bit][0];
                            f1 &= S->gk_bs[4][b][bit][1];
                            f2 &= S->gk_bs[4][b][bit][2];
                            f3 &= S->gk_bs[4][b][bit][3];
                            if ((f0 | f1 | f2 | f3) == 0) goto next_r3;
                        }
                    }

                    uint64_t w4[4] = {f0, f1, f2, f3};
                    const uint64_t *cl2_0 = S->cold_lut[2][0];
                    const uint64_t *cl2_1 = S->cold_lut[2][1];
                    const uint64_t *cl2_2 = S->cold_lut[2][2];
                    const uint64_t *cl2_3 = S->cold_lut[2][3];
                    const uint16_t *hl2   = S->hot_lut[2];
                    const uint32_t *syn2  = S->cross_lut[2];

                    for (int ww4 = 0; ww4 < 4; ww4++) {
                        uint64_t msk4 = w4[ww4];
                        while (msk4) {
                            int bit4 = __builtin_ctzll(msk4);
                            msk4 &= msk4 - 1;
                            uint8_t u2 = (uint8_t)(ww4 * 64 + bit4);
                            local_r4_cnt++;
                            wa->stats.r5_filter_ops++;

                            uint32_t syn_r = syn4 ^ syn2[u2];
                            uint32_t beg = bucket_off[syn_r];
                            uint32_t end = bucket_off[syn_r + 1];
                            if (beg == end) continue;

                            uint16_t hot5 = hot4 ^ hl2[u2];
                            uint8_t r5_x6_pre = (uint8_t)(hot5 & 0xffu);
                            uint8_t r5_k4_13  = (uint8_t)(hot5 >> 8);

                            wa->stats.l2_lookups += (end - beg);

                            /* Lazy-init R5 cold state only when needed */
                            bool r5_cold_ready = false;
                            uint64_t r5_c0 = 0, r5_c1_lo = 0, r5_c2 = 0, r5_c3 = 0;

                            for (uint32_t idx = beg; idx < end; idx++) {
                                wa->stats.pairs_tested++;
                                const L2Rec *lr = NULL;
                                uint8_t sbox_k4_13, x6_8;

                                if (mode == MODE_NAIVE_FULL) {
                                    lr = &l2_rec[idx];
                                    wa->stats.full_inverts++;
                                    u_full[0] = lr->u0;
                                    u_full[1] = lr->u1;
                                    u_full[2] = u2;
                                    u_full[3] = u_sbox[3];
                                    u_full[4] = u_sbox[4];
                                    u_full[5] = u_sbox[5];
                                    u_full[6] = u_sbox[6];
                                    CollisionHit hit;
                                    if (full_reconstruct_and_verify(S, u_full, &hit, &wa->stats.sbox_evals)) {
                                        wa->stats.collisions_found++;
                                        record_hit(ctx, &hit);
                                    }
                                    if (!unlimited && wa->stats.pairs_tested >= pair_limit) goto worker_done;
                                    continue;
                                }

                                wa->stats.sbox_evals++; /* 1 SBOX lookup: S(K4[13]) */

                                /* ========== LAYER 1: 1-XOR + 1-SBOX + 32B BITMAP X6[8] CHECK ========== */
                                if (l2_hot) {
                                    const L2Hot h = l2_hot[idx];
                                    sbox_k4_13 = SBOX[r5_k4_13 ^ h.k4_13];
                                    x6_8 = r5_x6_pre ^ h.x6_pre ^ sbox_k4_13;
                                    if (!((valid_x6_mask[x6_8 >> 6] >> (x6_8 & 63)) & 1ULL)) continue;
                                    lr = &l2_rec[idx];
                                } else {
                                    lr = &l2_rec[idx];
                                    sbox_k4_13 = SBOX[r5_k4_13 ^ lr->k4_13];
                                    x6_8 = r5_x6_pre ^ lr->x6_pre ^ sbox_k4_13;
                                    if (!((valid_x6_mask[x6_8 >> 6] >> (x6_8 & 63)) & 1ULL)) continue;
                                }
                                wa->stats.sb6_compat_pass++;

                                /* Materialize R5 cold bytes lazily (once per u2 with >=1 Layer 1 pass) */
                                if (!r5_cold_ready) {
                                    r5_c0 = r4_c0 ^ cl2_0[u2];
                                    r5_c1_lo = r4_c1 ^ cl2_1[u2]; /* full 64b: low32=K3[8..11], high32=W4^K3[5,10,9,14] */
                                    r5_c2 = r4_c2 ^ cl2_2[u2];
                                    r5_c3 = r4_c3 ^ cl2_3[u2];
                                    r5_cold_ready = true;
                                }

                                /* ========== LAYER 2a: Forward K4->K5->K6 + SB_5(inact)->SB_6->SB_7 ==========
                                 * Exact S-box count here: 3 (s5_1..3) + 1 (k5_13) + 12 (inact Y5)
                                 *   + 4 (y6) + 3 (k6_9..11) + 8 (dC8/2/5/15) = 31 SBOX lookups
                                 *   (u6 comes from 256-byte LUT valid_x6_u[x6_8]).
                                 */
                                wa->stats.sbox_evals += 31;
                                uint64_t k3_lo   = lr->c0 ^ r5_c0;
                                uint64_t w5x5_hi = lr->c1 ^ r5_c1_lo;
                                uint64_t w5x5    = lr->c3 ^ r5_c3;

                                uint8_t k3_0  = (uint8_t)(k3_lo);        uint8_t k3_1  = (uint8_t)(k3_lo >> 8);
                                uint8_t k3_2  = (uint8_t)(k3_lo >> 16);  uint8_t k3_3  = (uint8_t)(k3_lo >> 24);
                                uint8_t k3_4  = (uint8_t)(k3_lo >> 32);  uint8_t k3_5  = (uint8_t)(k3_lo >> 40);
                                uint8_t k3_6  = (uint8_t)(k3_lo >> 48);  uint8_t k3_7  = (uint8_t)(k3_lo >> 56);
                                uint8_t k3_8  = (uint8_t)(w5x5_hi);      uint8_t k3_9  = (uint8_t)(w5x5_hi >> 8);
                                uint8_t k3_10 = (uint8_t)(w5x5_hi >> 16); uint8_t k3_11 = (uint8_t)(w5x5_hi >> 24);
                                uint8_t k3_12 = u_sbox[3];               uint8_t k3_13 = u_sbox[4];
                                uint8_t k3_14 = u_sbox[5];               uint8_t k3_15 = u_sbox[6];

                                uint8_t k4_0 = k3_0 ^ su_k3_13 ^ RCON[4];
                                uint8_t k4_2 = k3_2 ^ su_k3_15;
                                uint8_t k4_3 = k3_3 ^ su_k3_12;

                                uint8_t k4_12 = k3_12 ^ k3_8 ^ k3_4 ^ k4_0;
                                uint8_t k4_14 = k3_14 ^ k3_10 ^ k3_6 ^ k4_2;
                                uint8_t k4_15 = k3_15 ^ k3_11 ^ k3_7 ^ k4_3;

                                uint8_t s5_0 = sbox_k4_13 ^ RCON[5];
                                uint8_t s5_1 = SBOX[k4_14];
                                uint8_t s5_2 = SBOX[k4_15];
                                uint8_t s5_3 = SBOX[k4_12];

                                uint8_t k5_13 = k3_13 ^ k3_5 ^ s5_1;
                                uint8_t k6_8  = k3_8  ^ k3_4 ^ s5_0 ^ SBOX[k5_13] ^ RCON[6];

                                /* 12 inactive X5[p] = (W4[p]^K3[p]) ^ K3[p] ^ K4[p] -> 3 inactive Y6 bytes -> E_6[8..11] */
                                uint8_t y5_0  = SBOX[(uint8_t)(w5x5)       ^ su_k3_13 ^ RCON[4]];
                                uint8_t y5_15 = SBOX[(uint8_t)(w5x5 >> 8)  ^ k3_11 ^ k3_7 ^ k4_3];
                                uint8_t y5_4  = SBOX[(uint8_t)(w5x5 >> 16) ^ k4_0];
                                uint8_t y5_3  = SBOX[(uint8_t)(w5x5 >> 24) ^ su_k3_12];
                                uint8_t y5_12 = SBOX[(uint8_t)(w5x5 >> 32) ^ k3_8  ^ k3_4 ^ k4_0];
                                uint8_t y5_1  = SBOX[(uint8_t)(w5x5 >> 40) ^ su_k3_14];
                                uint8_t y5_6  = SBOX[(uint8_t)(w5x5 >> 48) ^ k4_2];
                                uint8_t y5_11 = SBOX[(uint8_t)(w5x5 >> 56) ^ k3_7  ^ k4_3];

                                uint8_t y5_5  = SBOX[(uint8_t)(w5x5_hi >> 32) ^ k3_1  ^ su_k3_14];
                                uint8_t y5_10 = SBOX[(uint8_t)(w5x5_hi >> 40) ^ k3_6  ^ k4_2];
                                uint8_t y5_9  = SBOX[(uint8_t)(w5x5_hi >> 48) ^ k3_5  ^ k3_1 ^ su_k3_14];
                                uint8_t y5_14 = SBOX[(uint8_t)(w5x5_hi >> 56) ^ k3_10 ^ k3_6 ^ k4_2];

                                uint8_t x6_2  = y5_5 ^ XT2[y5_10] ^ k4_2 ^ s5_2 ^ y5_0 ^ XT3[y5_15];
                                uint8_t x6_7  = y5_9 ^ y5_14 ^ k3_7 ^ s5_3 ^ XT3[y5_4] ^ XT2[y5_3];
                                uint8_t x6_13 = k5_13 ^ y5_12 ^ XT2[y5_1] ^ XT3[y5_6] ^ y5_11;

                                uint8_t y6_8  = SBOX[x6_8];
                                uint8_t y6_2  = SBOX[x6_2];
                                uint8_t y6_7  = SBOX[x6_7];
                                uint8_t y6_13 = SBOX[x6_13];

                                uint8_t k6_9  = k3_9  ^ k3_5 ^ s5_1 ^ SBOX[k3_14 ^ k3_6 ^ s5_2];
                                uint8_t k6_10 = k3_10 ^ k3_6 ^ s5_2 ^ SBOX[k3_15 ^ k3_7 ^ s5_3];
                                uint8_t k6_11 = k3_11 ^ k3_7 ^ s5_3 ^ SBOX[k3_12 ^ k3_4 ^ s5_0];

                                /* Branchless pipelined SB_7 4-byte DDT check (0 mispredicts on dC8/dC2/dC5/dC15!) */
                                uint8_t u6   = valid_x6_u[x6_8];
                                uint8_t u6_2 = XT2[u6];
                                uint8_t u6_3 = XT3[u6];

                                uint8_t x7_8  = XT2[y6_8] ^ XT3[y6_13] ^ y6_2 ^ y6_7 ^ k6_8;
                                uint8_t x7_10 = y6_8 ^ y6_13 ^ XT2[y6_2] ^ XT3[y6_7] ^ k6_10;
                                uint8_t x7_9  = y6_8 ^ XT2[y6_13] ^ XT3[y6_2] ^ y6_7 ^ k6_9;
                                uint8_t x7_11 = XT3[y6_8] ^ y6_13 ^ y6_2 ^ XT2[y6_7] ^ k6_11;

                                uint8_t dC8  = SBOX[x7_8]  ^ SBOX[x7_8  ^ u6_2];
                                uint8_t dC2  = SBOX[x7_10] ^ SBOX[x7_10 ^ u6];
                                uint8_t dC5  = SBOX[x7_9]  ^ SBOX[x7_9  ^ u6];
                                uint8_t dC15 = SBOX[x7_11] ^ SBOX[x7_11 ^ u6_3];

                                uint64_t ok_ddt =
                                    ((S->ddt_compat_mask[2][dC8  >> 6] >> (dC8  & 63)) &
                                     (S->ddt_compat_mask[0][dC2  >> 6] >> (dC2  & 63)) &
                                     (S->ddt_compat_mask[1][dC5  >> 6] >> (dC5  & 63)) &
                                     (S->ddt_compat_mask[3][dC15 >> 6] >> (dC15 & 63))) & 1ULL;
                                if (!ok_ddt) continue;
                                wa->stats.c_ddt2_pass++;

                                /* ========== LAYER 2b: Load Y2[6] (ONLY ~0.1% of pairs!) + K3->K2,K1 + MC1 Col 2 ========== */
                                wa->stats.sbox_evals += 11; /* 4 (K2[0..3]) + 4 (K1[0..3]) + 3 (INV_SBOX y2_8,9,11) */
                                uint64_t c2_v = l2_c2[idx] ^ r5_c2;
                                uint8_t K3[16] = {
                                    k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7,
                                    k3_8, k3_9, k3_10, k3_11, k3_12, k3_13, k3_14, k3_15
                                };
                                uint8_t *K2 = K2_buf, *K1 = K1_buf;
                                for (int r = 0; r < 4; r++) {
                                    K2[12+r] = K3[12+r] ^ K3[8+r];
                                    K2[8+r]  = K3[8+r]  ^ K3[4+r];
                                    K2[4+r]  = K3[4+r]  ^ K3[r];
                                }
                                K2[0] = K3[0] ^ SBOX[K2[13]] ^ RCON[3];
                                K2[1] = K3[1] ^ SBOX[K2[14]];
                                K2[2] = K3[2] ^ SBOX[K2[15]];
                                K2[3] = K3[3] ^ SBOX[K2[12]];
                                for (int r = 0; r < 4; r++) {
                                    K1[12+r] = K2[12+r] ^ K2[8+r];
                                    K1[8+r]  = K2[8+r]  ^ K2[4+r];
                                    K1[4+r]  = K2[4+r]  ^ K2[r];
                                }
                                K1[0] = K2[0] ^ SBOX[K1[13]] ^ RCON[2];
                                K1[1] = K2[1] ^ SBOX[K1[14]];
                                K1[2] = K2[2] ^ SBOX[K1[15]];
                                K1[3] = K2[3] ^ SBOX[K1[12]];

                                uint8_t y2_8  = (uint8_t)(c2_v >> 24);
                                uint8_t y2_9  = (uint8_t)(c2_v >> 32);
                                uint8_t y2_11 = (uint8_t)(c2_v >> 40);
                                uint8_t rhs2 = GMUL[5][INV_SBOX[y2_8]] ^
                                               GMUL[7][INV_SBOX[y2_9]] ^
                                               INV_SBOX[y2_11] ^
                                               GMUL[5][K1[8]] ^ GMUL[7][K1[9]] ^ K1[11];

                                uint16_t c8_beg = S->ddt_cands_off[2][dC8], c8_end = S->ddt_cands_off[2][dC8 + 1];
                                uint16_t c2_beg = S->ddt_cands_off[0][dC2], c2_end = S->ddt_cands_off[0][dC2 + 1];
                                uint8_t win_y1_8 = 0, win_y1_2 = 0;
                                bool col2_ok = false;
                                for (uint16_t a = c8_beg; a < c8_end && !col2_ok; a++) {
                                    uint8_t y1_8 = S->ddt_cands_y1[2][a];
                                    uint8_t need_y1_2 = GMUL[inv13][rhs2 ^ GMUL[14][y1_8]];
                                    for (uint16_t b = c2_beg; b < c2_end; b++) {
                                        if (S->ddt_cands_y1[0][b] == need_y1_2) {
                                            win_y1_8 = y1_8;
                                            win_y1_2 = need_y1_2;
                                            col2_ok = true;
                                            break;
                                        }
                                    }
                                }
                                if (!col2_ok) continue;
                                wa->stats.c_rhs2_pass++;

                                /* ========== LAYER 3: MC1 Col 0 Elimination (11*Y1[5] ^ 9*Y1[15] == RHS_0) ========== */
                                wa->stats.sbox_evals += 3; /* 3 INV_SBOX (y2_1,2,3) */
                                uint8_t y2_1 = (uint8_t)(c2_v);
                                uint8_t y2_2 = (uint8_t)(c2_v >> 8);
                                uint8_t y2_3 = (uint8_t)(c2_v >> 16);
                                uint8_t rhs0 = GMUL[7][INV_SBOX[y2_1]] ^
                                               GMUL[4][INV_SBOX[y2_2]] ^
                                               INV_SBOX[y2_3] ^
                                               GMUL[7][K1[1]] ^ GMUL[4][K1[2]] ^ K1[3];

                                uint16_t c5_beg  = S->ddt_cands_off[1][dC5],  c5_end  = S->ddt_cands_off[1][dC5 + 1];
                                uint16_t c15_beg = S->ddt_cands_off[3][dC15], c15_end = S->ddt_cands_off[3][dC15 + 1];
                                uint8_t win_y1_5 = 0, win_y1_15 = 0;
                                bool col0_ok = false;
                                for (uint16_t a = c5_beg; a < c5_end && !col0_ok; a++) {
                                    uint8_t y1_5 = S->ddt_cands_y1[1][a];
                                    uint8_t need_y1_15 = GMUL[inv9][rhs0 ^ GMUL[11][y1_5]];
                                    for (uint16_t b = c15_beg; b < c15_end; b++) {
                                        if (S->ddt_cands_y1[3][b] == need_y1_15) {
                                            win_y1_5  = y1_5;
                                            win_y1_15 = need_y1_15;
                                            col0_ok = true;
                                            break;
                                        }
                                    }
                                }
                                if (!col0_ok) continue;
                                wa->stats.c_rhs0_pass++;

                                /* ========== LAYER 4: Full (Y3, K3) -> (H0, M1, M2) + FIPS-197 Verification ========== */
                                wa->stats.full_inverts++;
                                u_full[0] = lr->u0;
                                u_full[1] = lr->u1;
                                u_full[2] = u2;
                                u_full[3] = u_sbox[3];
                                u_full[4] = u_sbox[4];
                                u_full[5] = u_sbox[5];
                                u_full[6] = u_sbox[6];
                                (void)win_y1_8; (void)win_y1_2; (void)win_y1_5; (void)win_y1_15;
                                CollisionHit hit;
                                if (full_reconstruct_and_verify(S, u_full, &hit, &wa->stats.sbox_evals)) {
                                    wa->stats.collisions_found++;
                                    record_hit(ctx, &hit);
                                }
                                if (!unlimited && wa->stats.pairs_tested >= pair_limit) goto worker_done;
                            }
                        }
                    }
                next_r3:;
                }
            }
        next_r2:;
        }
    }

worker_done:
    wa->r_counts[3] = local_r3_cnt;
    wa->r_counts[4] = local_r4_cnt;
    wa->cpu_sec = now_thread_cpu_sec() - tcpu0;
    return NULL;
}

typedef struct {
    double      wall_sec;
    double      cpu_sec;
    SolverStats stats;
    size_t      r_counts[5];
    size_t      table_bytes;
    int         hit_count;
    CollisionHit *hits;
} RunResult;

static RunResult run_solver(const SolverSetup *S, int n_threads, EvalMode mode,
                            uint64_t max_pairs, int max_hits) {
    RunResult res;
    memset(&res, 0, sizeof(res));
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 64) n_threads = 64;

    double t0 = now_sec();

    MCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.S = S;
    ctx.num_buckets = 1u << S->n_cross;
    ctx.mode = mode;
    ctx.max_pairs = max_pairs;
    ctx.max_hits = max_hits;
    ctx.hit_cap = max_hits;
    ctx.hits = (CollisionHit *)calloc((size_t)max_hits, sizeof(CollisionHit));
    CHECK(ctx.hits != NULL);
    pthread_mutex_init(&ctx.hit_mu, NULL);
    atomic_init(&ctx.next_r2_idx, 0);
    atomic_init(&ctx.stop_flag, 0);
    atomic_init(&ctx.global_pairs, 0);

    build_l2_table(&ctx);
    RNode *r_base = NULL;
    size_t r_base_cnt = 0;
    build_r0_r1_r2(S, &r_base, &r_base_cnt, res.r_counts);
    ctx.r2_nodes = r_base;
    ctx.r2_count = r_base_cnt;

    res.table_bytes = 65536 * sizeof(L2Rec) +
                      65536 * sizeof(uint64_t) +
                      (ctx.l2_hot ? 65536 * sizeof(L2Hot) : 0) +
                      (ctx.num_buckets + 1) * sizeof(uint32_t) +
                      ctx.r2_count * sizeof(RNode);

    pthread_t *threads = (pthread_t *)malloc((size_t)n_threads * sizeof(pthread_t));
    WorkerArg *args    = (WorkerArg *)calloc((size_t)n_threads, sizeof(WorkerArg));
    CHECK(threads != NULL && args != NULL);
    for (int t = 0; t < n_threads; t++) {
        args[t].tid = t;
        args[t].ctx = &ctx;
        if (pthread_create(&threads[t], NULL, worker_thread_fn, &args[t]) != 0) {
            fprintf(stderr, "FATAL: pthread_create failed\n");
            abort();
        }
    }
    for (int t = 0; t < n_threads; t++) {
        pthread_join(threads[t], NULL);
        stats_add(&res.stats, &args[t].stats);
        res.r_counts[3] += args[t].r_counts[3];
        res.r_counts[4] += args[t].r_counts[4];
        res.cpu_sec += args[t].cpu_sec;
    }

    double t1 = now_sec();
    res.wall_sec = t1 - t0;
    res.hit_count = ctx.hit_count;
    res.hits = ctx.hits;

    free(threads);
    free(args);
    free(ctx.r2_nodes);
    free(ctx.bucket_off);
    free(ctx.l2_hot);
    free(ctx.l2_rec);
    free(ctx.l2_c2);
    pthread_mutex_destroy(&ctx.hit_mu);
    return res;
}

/* ============================================================================
 * 6. Direct Algebraic Verification on witness_B15 (14/14 Byte Eqs, 112/112 Bit Eqs,
 *    RREF t=0/t=1, All B0..B5 Filtration Eqs, and End-to-End Affine XOR Table)
 * ============================================================================ */

static void print_state_hex(const char *name, const uint8_t s[16]) {
    char h[33];
    bytes_to_hex(s, h);
    printf("  %-4s = %s\n", name, h);
}

static int run_test_witness(void) {
    printf("========================================================================\n");
    printf("  7-Round Standard FIPS-197 AES-128-MMO SFS — Full witness_B15 Self-Test\n");
    printf("========================================================================\n");

    const uint8_t H0_REF[16] = {0x94,0xe3,0x92,0x8f,0xed,0x69,0x20,0xde,0x10,0x1c,0xff,0xbb,0x85,0x0b,0xbb,0x33};
    const uint8_t M1_REF[16] = {0x86,0x2e,0xaa,0x82,0x49,0x3a,0x23,0xd9,0x7d,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x2e};
    const uint8_t M2_REF[16] = {0x86,0x2e,0xf8,0x82,0x49,0x2d,0x23,0xd9,0x34,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x1a};
    const uint8_t D_REF[16]  = {0xd6,0xc6,0x1a,0x5a,0xa2,0x0d,0x68,0x2c,0x64,0xf8,0x6c,0xc3,0x3c,0xf5,0xd5,0x71};

    /* 1. FIPS-197 Reference Verification */
    printf("\n[1] FIPS-197 7-Round AES-128-MMO Reference & Bidirectional KeySchedule:\n");
    uint8_t rks_fwd[8][16], rks_from_k3[8][16], d1[16], d2[16];
    aes128_key_expand(H0_REF, rks_fwd);
    aes128_key_expand_from_k3(rks_fwd[3], rks_from_k3);
    CHECK(memcmp(rks_fwd, rks_from_k3, sizeof(rks_fwd)) == 0);
    aes7_mmo(H0_REF, M1_REF, d1);
    aes7_mmo(H0_REF, M2_REF, d2);
    CHECK(memcmp(d1, D_REF, 16) == 0);
    CHECK(memcmp(d2, D_REF, 16) == 0);
    CHECK(memcmp(M1_REF, M2_REF, 16) != 0);
    printf("  PASS: AES7_MMO(H0, M1) == AES7_MMO(H0, M2) == D (bidirectional K3->K0..K7 exact)\n");

    /* 2. Dynamic Trail Extraction */
    printf("\n[2] Dynamic 4-Layer Trail Extraction from witness_B15:\n");
    Trail tr;
    CHECK(extract_trail_from_pair("witness_B15", H0_REF, M1_REF, M2_REF, &tr));
    printf("  Active masks: R1=0x%04x R2=0x%04x R3=0x%04x R4=0x%04x R5=0x%04x R6=0x%04x R7=0x%04x\n",
           tr.masks[0], tr.masks[1], tr.masks[2], tr.masks[3], tr.masks[4], tr.masks[5], tr.masks[6]);
    CHECK(tr.masks[0] == 0x8124 && tr.masks[1] == 0x0b0e && tr.masks[2] == 0xdd70 &&
          tr.masks[3] == 0xffff && tr.masks[4] == 0x2184 && tr.masks[5] == 0x0100 &&
          tr.masks[6] == 0x0f00);
    printf("  4-DDT active S-boxes B4 = %d (expected unordered pairs = 2^%d = %u)\n",
           tr.B4, 10 + tr.B4, 1u << (10 + tr.B4));
    double p_ff = compute_exact_p_ff(&tr);
    printf("  Exact analytical P_FF = 2^%.6f (paper: 2^-31.97, exact 2^-31.978488)\n", log2(p_ff));
    CHECK(fabs(log2(p_ff) - (-31.978488)) < 1e-6);

    /* 3. Full Exact RREF & Algebraic Equation Verification */
    printf("\n[3] Exact F2 112-Equation Full-RREF & Optimal Staircase Filtration:\n");
    SolverSetup *S = (SolverSetup *)calloc(1, sizeof(SolverSetup));
    CHECK(setup_solver(S, &tr));

    static const char *nl_names[7] = {"X3[7]", "X3[9]", "X3[13]", "K3[12]", "K3[13]", "K3[14]", "K3[15]"};
    printf("  N_LIN = %d, rank_lin = %d, free_col = %d (verified v_swap), rank_Q = %d\n",
           S->n_lin, S->rank_lin, S->free_col, S->rank_q);
    printf("  Optimal R4 staircase: %s -> %s -> %s -> %s -> %s\n",
           nl_names[S->ord[0]], nl_names[S->ord[1]], nl_names[S->ord[2]],
           nl_names[S->ord[3]], nl_names[S->ord[4]]);
    printf("  Staircase e(A_k): [%d, %d, %d, %d, %d]  =>  log2(|R_k|) = [%d, %d, %d, %d, %d]\n",
           S->e_profile[0], S->e_profile[1], S->e_profile[2], S->e_profile[3], S->e_profile[4],
           8 - S->e_profile[0], 16 - S->e_profile[1], 24 - S->e_profile[2],
           32 - S->e_profile[3], 40 - S->e_profile[4]);
    printf("  Cross-side syndrome equations e5 = %d (2^%d buckets, 2^16 L2 entries)\n",
           S->n_cross, S->n_cross);

    int valid_x6_cnt = 0;
    for (int x = 0; x < 256; x++) {
        if ((S->valid_x6_mask[x >> 6] >> (x & 63)) & 1ULL) valid_x6_cnt++;
    }
    printf("  valid_X6_8 bitmap: %d/256 valid values (kills %.2f%% of pairs in Layer 1 with 0 full inverts!)\n",
           valid_x6_cnt, 100.0 * (256 - valid_x6_cnt) / 256.0);

    /* Extract true state trace of witness_B15 and check 14/14 byte eqs, 112/112 bit eqs, and 31/31 quotient eqs */
    uint8_t s1[16], s2[16], X1[7][16], Y1[7][16];
    memcpy(s1, M1_REF, 16); memcpy(s2, M2_REF, 16);
    for (int i = 0; i < 16; i++) { s1[i] ^= rks_fwd[0][i]; s2[i] ^= rks_fwd[0][i]; }
    for (int r = 0; r < 7; r++) {
        uint8_t y1r[16], y2r[16], z1r[16], w1r[16];
        memcpy(X1[r], s1, 16);
        for (int i = 0; i < 16; i++) { y1r[i] = SBOX[s1[i]]; y2r[i] = SBOX[s2[i]]; }
        memcpy(Y1[r], y1r, 16);
        apply_sr(y1r, z1r);
        if (r < 6) {
            apply_mc(z1r, w1r);
            for (int i = 0; i < 16; i++) {
                s1[i] = w1r[i] ^ rks_fwd[r + 1][i];
                s2[i] = SBOX[s2[i]]; /* recompute below cleanly */
            }
            /* clean s2 trace */
            apply_sr(y2r, z1r); apply_mc(z1r, w1r);
            for (int i = 0; i < 16; i++) s2[i] = w1r[i] ^ rks_fwd[r + 1][i];
            /* restore s1 */
            apply_sr(y1r, z1r); apply_mc(z1r, w1r);
            for (int i = 0; i < 16; i++) s1[i] = w1r[i] ^ rks_fwd[r + 1][i];
        }
    }

    uint8_t true_u[7] = {
        X1[2][7], X1[2][9], X1[2][13],
        rks_fwd[3][12], rks_fwd[3][13], rks_fwd[3][14], rks_fwd[3][15]
    };
    uint8_t true_nl[14];
    for (int i = 0; i < 7; i++) { true_nl[i] = true_u[i]; true_nl[7 + i] = SBOX[true_u[i]]; }
    uint8_t true_b[MAX_N_LIN] = {0};
    for (int r = 2; r <= 5; r++) {
        for (int i = 0; i < 16; i++) {
            if (!tr.dX[r - 1][i]) continue;
            const ActInfo *a = &S->act[r][i];
            uint8_t xt = X1[r - 1][i];
            if (xt == (a->x0 ^ a->dx)) true_b[a->pBit] = 1;
            if (a->is4) {
                if (xt == (a->x0 ^ a->u0)) true_b[a->cBit] = 1;
                else if (xt == (a->x0 ^ a->u0 ^ a->dx)) { true_b[a->pBit] ^= 1; true_b[a->cBit] = 1; }
            }
        }
    }
    for (int i = 0; i < 4; i++)
        for (int b = 0; b < 8; b++)
            true_b[35 + S->B4 + 8 * i + b] = (uint8_t)((Y1[2][i] >> b) & 1u);

    int byte_eq_ok = 0;
    for (int e = 0; e < 14; e++) {
        const ByteExpr *be = &S->orig_eqs[e];
        uint8_t v = be->c;
        for (int i = 0; i < S->n_lin; i++) if (true_b[i]) v ^= be->lin[i];
        for (int s = 0; s < 14; s++) v ^= GMUL[be->nl[s]][true_nl[s]];
        CHECK(v == 0);
        byte_eq_ok++;
    }
    printf("  PASS: Direct algebraic check on true witness_B15: %d/14 byte equations == 0!\n", byte_eq_ok);

    /* Verify quotient equations B_int and B_cross on true_nl */
    for (int m = 0; m < S->total_int_eqs; m++) {
        uint8_t par = S->B_int[m].cBit;
        for (int s = 0; s < 14; s++) par ^= (uint8_t)__builtin_parity(u112_get_byte(S->B_int[m].mZ, s) & true_nl[s]);
        CHECK(par == 0);
    }
    for (int m = 0; m < S->n_cross; m++) {
        uint8_t par = S->B_cross[m].cBit;
        for (int s = 0; s < 14; s++) par ^= (uint8_t)__builtin_parity(u112_get_byte(S->B_cross[m].mZ, s) & true_nl[s]);
        CHECK(par == 0);
    }
    printf("  PASS: All %d internal + %d cross-side quotient equations == 0 on true witness_B15!\n",
           S->total_int_eqs, S->n_cross);

    /* Verify RREF back-substitution at BOTH t=0 and t=1 reproduces (M1, M2) and (M2, M1) bit-for-bit! */
    for (int tBit = 0; tBit <= 1; tBit++) {
        uint8_t bSol[MAX_N_LIN] = {0};
        bSol[S->free_col] = (uint8_t)tBit;
        for (int i = 0; i < S->n_lin; i++) {
            if (!S->hasPiv[i]) continue;
            const BPivot *p = &S->bPivByCol[i];
            uint8_t par = p->cBit;
            if (u128_get(p->mB, S->free_col)) par ^= (uint8_t)tBit;
            for (int s = 0; s < 14; s++)
                par ^= (uint8_t)__builtin_parity(u112_get_byte(p->mZ, s) & true_nl[s]);
            bSol[i] = par;
        }
        int bad_bits = 0;
        for (int e = 0; e < 14; e++) {
            const ByteExpr *be = &S->orig_eqs[e];
            for (int bit = 0; bit < 8; bit++) {
                uint8_t par = (uint8_t)((be->c >> bit) & 1u);
                for (int i = 0; i < S->n_lin; i++) if ((be->lin[i] >> bit) & 1u) par ^= bSol[i];
                for (int s = 0; s < 14; s++) par ^= GMUL_BIT_ROW[be->nl[s]][bit] & true_nl[s];
                if (__builtin_parity(par)) bad_bits++;
            }
        }
        CHECK(bad_bits == 0);
        uint8_t rec_y3[16], rec_k3[16], rec_rks[8][16], rec_x3[16], z2[16], y2[16], x2[16], z1[16], y1[16];
        for (int i = 0; i < 16; i++) {
            uint8_t vy = S->Y3_expr[i].c, vk = S->K3_expr[i].c;
            for (int k = 0; k < S->n_lin; k++) if (bSol[k]) { vy ^= S->Y3_expr[i].lin[k]; vk ^= S->K3_expr[i].lin[k]; }
            for (int s = 0; s < 14; s++) { vy ^= GMUL[S->Y3_expr[i].nl[s]][true_nl[s]]; vk ^= GMUL[S->K3_expr[i].nl[s]][true_nl[s]]; }
            rec_y3[i] = vy; rec_k3[i] = vk;
        }
        aes128_key_expand_from_k3(rec_k3, rec_rks);
        for (int i = 0; i < 16; i++) rec_x3[i] = INV_SBOX[rec_y3[i]];
        uint8_t tmp[16];
        for (int i = 0; i < 16; i++) tmp[i] = rec_x3[i] ^ rec_rks[2][i];
        apply_inv_mc(tmp, z2); apply_inv_sr(z2, y2);
        for (int i = 0; i < 16; i++) x2[i] = INV_SBOX[y2[i]];
        for (int i = 0; i < 16; i++) tmp[i] = x2[i] ^ rec_rks[1][i];
        apply_inv_mc(tmp, z1); apply_inv_sr(z1, y1);
        uint8_t rec_m1[16], rec_m2[16];
        for (int i = 0; i < 16; i++) {
            rec_m1[i] = INV_SBOX[y1[i]] ^ rec_rks[0][i];
            rec_m2[i] = rec_m1[i] ^ tr.dX[0][i];
        }
        CHECK(memcmp(rec_rks[0], H0_REF, 16) == 0);
        bool match_fwd = (memcmp(rec_m1, M1_REF, 16) == 0 && memcmp(rec_m2, M2_REF, 16) == 0);
        bool match_swp = (memcmp(rec_m1, M2_REF, 16) == 0 && memcmp(rec_m2, M1_REF, 16) == 0);
        CHECK(match_fwd || match_swp);
        printf("  PASS: RREF back-sub (t=%d): 112/112 bit eqs == 0, reconstructed %s bit-for-bit!\n",
               tBit, match_fwd ? "(M1, M2)" : "(M2, M1) [v_swap]");
    }

    /* Verify 7x256 affine XOR table matches (Y3, K3) bit-for-bit! */
    {
        uint8_t rec_yk[32];
        memset(rec_yk, 0, 32);
        for (int s = 0; s < 7; s++)
            for (int j = 0; j < 32; j++) rec_yk[j] ^= S->yk3_lut[s][true_u[s]][j];
        CHECK(memcmp(rec_yk, Y1[2], 16) == 0);
        CHECK(memcmp(rec_yk + 16, rks_fwd[3], 16) == 0);
        printf("  PASS: 7x256 affine XOR table reproduces 256-bit (Y3, K3) bit-for-bit in 7 lookups!\n");

        /* Verify hot_lut reproduces K4[13] and X6[8] bit-for-bit and passes valid_X6_8! */
        uint16_t h_l = S->hot_lut[0][true_u[0]] ^ S->hot_lut[1][true_u[1]];
        uint16_t h_r = S->hot_lut[2][true_u[2]] ^ S->hot_lut[3][true_u[3]] ^
                       S->hot_lut[4][true_u[4]] ^ S->hot_lut[5][true_u[5]] ^ S->hot_lut[6][true_u[6]];
        uint16_t h_tot = h_l ^ h_r;
        uint8_t k4_13 = (uint8_t)(h_tot >> 8) ^ SBOX[true_u[5]];
        uint8_t x6_8  = (uint8_t)(h_tot & 0xff) ^ SBOX[true_u[4]] ^ SBOX[k4_13];
        CHECK(k4_13 == rks_fwd[4][13]);
        CHECK(x6_8 == X1[5][8]);
        CHECK((S->valid_x6_mask[x6_8 >> 6] >> (x6_8 & 63)) & 1ULL);
        /* Verify cold_lut reproduces K3 & Y2[1,2,3,8,9,11] bit-for-bit! */
        uint64_t c0 = 0, c1 = 0, c2 = 0;
        for (int s = 0; s < 7; s++) {
            c0 ^= S->cold_lut[s][0][true_u[s]];
            c1 ^= S->cold_lut[s][1][true_u[s]];
            c2 ^= S->cold_lut[s][2][true_u[s]];
        }
        uint8_t ck3[12];
        for (int j = 0; j < 8; j++) ck3[j]     = (uint8_t)(c0 >> (8 * j));
        for (int j = 0; j < 4; j++) ck3[8 + j] = (uint8_t)(c1 >> (8 * j));
        CHECK(memcmp(ck3, rks_fwd[3], 12) == 0);
        uint8_t cy[6] = {(uint8_t)c2, (uint8_t)(c2>>8), (uint8_t)(c2>>16),
                         (uint8_t)(c2>>24), (uint8_t)(c2>>32), (uint8_t)(c2>>40)};
        uint8_t ty[6] = {Y1[1][1], Y1[1][2], Y1[1][3], Y1[1][8], Y1[1][9], Y1[1][11]};
        CHECK(memcmp(ty, cy, 6) == 0);
        printf("  PASS: hot_lut (K4[13], X6[8] -> valid_X6_8 bit=1) & cold_lut (K3, Y2[6]) verified bit-for-bit!\n");
    }

    /* 4. REAL End-to-End Multithreaded MITM Early-Abort Solve on witness_B15's Trail */
    printf("\n[4] Real Multithreaded MITM + 4-Layer SB_6 Early-Abort Search for witness_B15:\n");
    int n_threads = 8;
    RunResult res = run_solver(S, n_threads, MODE_EARLY_ABORT, 0, 16);
    printf("  Table RAM   : %.2f MiB (R0=%zu, R1=%zu, R2=%zu, R3=%zu, R5_streamed=%" PRIu64 ")\n",
           (double)res.table_bytes / (1024.0 * 1024.0),
           res.r_counts[0], res.r_counts[1], res.r_counts[2], res.r_counts[3], res.stats.r5_filter_ops);
    printf("  Wall time   : %.4f s on %d threads\n", res.wall_sec, n_threads);
    printf("  Pairs tested: %" PRIu64 " (expected 2^%d = %u)\n",
           res.stats.pairs_tested, 10 + tr.B4, 1u << (10 + tr.B4));
    printf("  Layer funnel:\n");
    printf("    L2 lookups     : %" PRIu64 "\n", res.stats.l2_lookups);
    printf("    Layer 2a pass  : %" PRIu64 " (SB_5+SB_6+SB_7 4B ok_ddt, %.2f%%; exact (127/255)^4=6.15%%)\n",
           res.stats.c_ddt2_pass, 100.0 * (double)res.stats.c_ddt2_pass / (double)res.stats.pairs_tested);
    printf("    Layer 2b pass  : %" PRIu64 " (dC[8],dC[2] DDT + RHS_2, %.4f%%)\n",
           res.stats.c_rhs2_pass, 100.0 * (double)res.stats.c_rhs2_pass / (double)res.stats.pairs_tested);
    printf("    Layer 3 pass   : %" PRIu64 " (dC[5],dC[15] + RHS_0, %.6f%%)\n",
           res.stats.c_rhs0_pass, 100.0 * (double)res.stats.c_rhs0_pass / (double)res.stats.pairs_tested);
    printf("    Full inverts   : %" PRIu64 " (%.6f%% of pairs!)\n",
           res.stats.full_inverts, 100.0 * (double)res.stats.full_inverts / (double)res.stats.pairs_tested);
    printf("  Collisions  : %d found\n", res.hit_count);

    bool found_witness = false;
    for (int h = 0; h < res.hit_count; h++) {
        const CollisionHit *hit = &res.hits[h];
        bool u_match = (memcmp(hit->u, true_u, 7) == 0);
        bool h0_ok   = (memcmp(hit->h0, H0_REF, 16) == 0);
        bool m_ok    = (memcmp(hit->m1, M1_REF, 16) == 0 && memcmp(hit->m2, M2_REF, 16) == 0) ||
                       (memcmp(hit->m1, M2_REF, 16) == 0 && memcmp(hit->m2, M1_REF, 16) == 0);
        if (u_match && h0_ok && m_ok) {
            found_witness = true;
            printf("\n  *** EXACT witness_B15 RECOVERED INSIDE MITM SOLVER OUTPUT (hit #%d) ***\n", h);
            printf("  7-tuple u0..u6 = [%02x, %02x, %02x, %02x, %02x, %02x, %02x]\n",
                   hit->u[0], hit->u[1], hit->u[2], hit->u[3], hit->u[4], hit->u[5], hit->u[6]);
            print_state_hex("H0", hit->h0);
            print_state_hex("M1", hit->m1);
            print_state_hex("M2", hit->m2);
            print_state_hex("D",  hit->d);
            uint8_t v1[16], v2[16];
            aes7_mmo(hit->h0, hit->m1, v1);
            aes7_mmo(hit->h0, hit->m2, v2);
            CHECK(memcmp(v1, D_REF, 16) == 0 && memcmp(v2, D_REF, 16) == 0);
            printf("  Independent FIPS-197 AES7_MMO(H0, M1) == AES7_MMO(H0, M2) == D_REF: VERIFIED!\n");
        }
    }
    CHECK(found_witness);

    free(res.hits);
    free(S);
    printf("\n========================================================================\n");
    printf("  ALL witness_B15 SELF-TESTS PASSED 100%%!\n");
    printf("========================================================================\n");
    return 0;
}

/* ============================================================================
 * 7. Trail File Loader (supports top_trails.h / C header / hex trail dumps)
 * ============================================================================ */

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

/* Parse trails from either a C header containing arrays like dX2[16]={...}, dX3[16]={...},
 * dX4[16]={...}, dX5[16]={...}, dY2[16]={...}, dY3[16]={...}, dY4[16]={...}, dY5[16]={...}
 * OR flat 80-byte hex lines (dX2..dX5, dY2..dY5) */
static int load_trails_from_file(const char *path, Trail **out_trails, int max_trails) {
    if (max_trails <= 0) {
        *out_trails = NULL;
        return 0;
    }
    FILE *f = fopen(path, "r");
    if (!f) {
        fprintf(stderr, "Warning: cannot open trails file '%s'\n", path);
        *out_trails = NULL;
        return 0;
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz < 0) {
        fclose(f);
        *out_trails = NULL;
        return 0;
    }
    char *buf = (char *)malloc((size_t)sz + 1);
    CHECK(buf != NULL);
    size_t rd = fread(buf, 1, (size_t)sz, f);
    buf[rd] = '\0';
    fclose(f);

    int cap = (max_trails < 64) ? max_trails : 64;
    int cnt = 0;
    Trail *arr = (Trail *)calloc((size_t)cap, sizeof(Trail));
    CHECK(arr != NULL);

    /* Strategy 1: Support top_trails.h (.name/.dx2/.dy2) AND flat dX2..dY5 blocks */
    if (strstr(buf, ".dx2") && strstr(buf, ".dy5")) {
        const char *p = buf;
        while (cnt < max_trails && *p) {
            const char *nm = strstr(p, ".name");
            if (!nm) break;
            const char *qnm = strchr(nm, '"');
            if (!qnm) break;
            const char *qnm2 = strchr(qnm + 1, '"');
            if (!qnm2) break;
            Trail tr;
            memset(&tr, 0, sizeof(tr));
            size_t llen = (size_t)(qnm2 - (qnm + 1));
            if (llen >= sizeof(tr.label)) llen = sizeof(tr.label) - 1;
            memcpy(tr.label, qnm + 1, llen);
            tr.label[llen] = '\0';

            const char *end = strstr(qnm2, ".name");
            size_t blen = end ? (size_t)(end - qnm2) : strlen(qnm2);
            char *blk = (char *)malloc(blen + 1);
            CHECK(blk != NULL);
            memcpy(blk, qnm2, blen);
            blk[blen] = '\0';

            const char *fnames[8] = {".dx2", ".dx3", ".dx4", ".dx5", ".dy2", ".dy3", ".dy4", ".dy5"};
            bool ok = true;
            for (int k = 0; k < 8; k++) {
                const char *q = strstr(blk, fnames[k]);
                if (!q) { ok = false; break; }
                q += 4;
                while (*q && *q != '{') q++;
                if (*q != '{') { ok = false; break; }
                q++;
                int vals[16], nv = 0;
                while (*q && *q != '}' && nv < 16) {
                    while (*q && (isspace((unsigned char)*q) || *q == ',')) q++;
                    if (!*q || *q == '}') break;
                    if (q[0] == '0' && (q[1] == 'x' || q[1] == 'X')) q += 2;
                    int v = 0, digits = 0;
                    while (*q && hex_val(*q) >= 0) { v = (v << 4) | hex_val(*q); q++; digits++; }
                    if (digits == 0) { ok = false; break; }
                    vals[nv++] = v;
                }
                if (!ok || nv != 16) { ok = false; break; }
                int r = (k < 4) ? (k + 1) : (k - 3);
                for (int i = 0; i < 16; i++) {
                    if (k < 4) tr.dX[r][i] = (uint8_t)vals[i];
                    else       tr.dY[r][i] = (uint8_t)vals[i];
                }
            }
            free(blk);
            if (ok) {
                tr.masks[1] = state_mask16(tr.dX[1]);
                tr.masks[2] = state_mask16(tr.dX[2]);
                tr.masks[3] = state_mask16(tr.dX[3]);
                tr.masks[4] = state_mask16(tr.dX[4]);
                uint8_t z2[16], z3[16], z4[16], z5[16], w5[16], chk[16];
                apply_sr(tr.dY[4], z5); apply_mc(z5, w5);
                memset(tr.dX[5], 0, 16); tr.dX[5][8] = w5[8];
                tr.masks[5] = state_mask16(tr.dX[5]);
                apply_inv_mc(tr.dX[1], z2); apply_inv_sr(z2, tr.dY[0]);
                memset(tr.dX[0], 0, 16);
                bool valid = (state_mask16(tr.dY[0]) == 0x8124) && (tr.masks[5] == 0x0100);
                apply_sr(tr.dY[1], z2); apply_mc(z2, chk); if (memcmp(chk, tr.dX[2], 16) != 0) valid = false;
                apply_sr(tr.dY[2], z3); apply_mc(z3, chk); if (memcmp(chk, tr.dX[3], 16) != 0) valid = false;
                apply_sr(tr.dY[3], z4); apply_mc(z4, chk); if (memcmp(chk, tr.dX[4], 16) != 0) valid = false;
                apply_sr(tr.dY[4], z5); apply_mc(z5, chk); if (memcmp(chk, tr.dX[5], 16) != 0) valid = false;
                for (int k = 0; k < 4; k++) {
                    if (tr.dY[0][R1_ACT_POS[k]] == 0) valid = false;
                    else tr.dX[0][R1_ACT_POS[k]] = 1;
                }
                int b4 = 0;
                for (int r = 1; r <= 4 && valid; r++) {
                    for (int i = 0; i < 16; i++) {
                        if (tr.dX[r][i]) {
                            if (DDT_CNT[tr.dX[r][i]][tr.dY[r][i]] == 0) { valid = false; break; }
                            if (DDT_CNT[tr.dX[r][i]][tr.dY[r][i]] == 4) b4++;
                        }
                    }
                }
                if (valid) {
                    tr.B4 = b4;
                    if (cnt >= cap) { cap *= 2; arr = (Trail *)realloc(arr, (size_t)cap * sizeof(Trail)); CHECK(arr != NULL); }
                    arr[cnt++] = tr;
                }
            }
            p = end ? end : (qnm2 + blen);
        }
        free(buf);
        *out_trails = arr;
        return cnt;
    }

    /* Strategy 2: Look for flat blocks containing dX2..dX5 & dY2..dY5 */
    const char *p = buf;
    while (cnt < max_trails && *p) {
        const char *hit = strstr(p, "dX2");
        if (!hit) break;
        const char *end = strstr(hit + 3, "dX2");
        size_t blen = end ? (size_t)(end - hit) : strlen(hit);
        if (blen < 40) { p = hit + 3; continue; }
        char *blk = (char *)malloc(blen + 1);
        memcpy(blk, hit, blen);
        blk[blen] = '\0';

        const char *names[8] = {"dX2", "dX3", "dX4", "dX5", "dY2", "dY3", "dY4", "dY5"};
        bool ok = true;
        Trail tr;
        memset(&tr, 0, sizeof(tr));

        for (int k = 0; k < 8; k++) {
            const char *q = strstr(blk, names[k]);
            if (!q) { ok = false; break; }
            q += 3;
            while (*q && *q != '{') q++;
            if (*q != '{') { ok = false; break; }
            q++;
            int vals[16], nv = 0;
            while (*q && *q != '}' && nv < 16) {
                while (*q && (isspace((unsigned char)*q) || *q == ',')) q++;
                if (!*q || *q == '}') break;
                if (q[0] == '0' && (q[1] == 'x' || q[1] == 'X')) q += 2;
                int v = 0, digits = 0;
                while (*q && hex_val(*q) >= 0) {
                    v = (v << 4) | hex_val(*q);
                    q++;
                    digits++;
                }
                if (digits == 0) { ok = false; break; }
                vals[nv++] = v;
            }
            if (!ok || nv != 16) { ok = false; break; }
            int r = (k < 4) ? (k + 1) : (k - 3); /* dX2..dX5 -> r=1..4, dY2..dY5 -> r=1..4 */
            for (int i = 0; i < 16; i++) {
                if (k < 4) tr.dX[r][i] = (uint8_t)vals[i];
                else       tr.dY[r][i] = (uint8_t)vals[i];
            }
        }
        free(blk);

        if (ok) {
            /* Extract optional preceding "# label" comment line */
            const char *scan = hit;
            while (scan > buf && *scan != '\n') scan--;
            if (scan > buf) {
                const char *prev = scan - 1;
                while (prev > buf && *prev != '\n') prev--;
                if (*prev == '\n') prev++;
                while (prev < scan && isspace((unsigned char)*prev)) prev++;
                if (prev < scan && *prev == '#') {
                    prev++;
                    while (prev < scan && (*prev == ' ' || *prev == '\t')) prev++;
                    size_t j = 0;
                    while (prev + j < scan && prev[j] != '\r' && prev[j] != '\n' && j < 63) { tr.label[j] = prev[j]; j++; }
                    tr.label[j] = '\0';
                }
            }
            /* Propagate dX2..dX5, dY2..dY5 cleanly and verify all MC/SR/DDT constraints */
            tr.masks[1] = state_mask16(tr.dX[1]);
            tr.masks[2] = state_mask16(tr.dX[2]);
            tr.masks[3] = state_mask16(tr.dX[3]);
            tr.masks[4] = state_mask16(tr.dX[4]);
            uint8_t z2[16], z3[16], z4[16], z5[16], w5[16];
            apply_sr(tr.dY[4], z5);
            apply_mc(z5, w5);
            memset(tr.dX[5], 0, 16);
            tr.dX[5][8] = w5[8];
            tr.masks[5] = state_mask16(tr.dX[5]);

            /* Backpropagate R2 -> R1 (dY1 = InvSR(InvMC(dX2))) */
            apply_inv_mc(tr.dX[1], z2);
            apply_inv_sr(z2, tr.dY[0]);
            memset(tr.dX[0], 0, 16);
            bool valid = true;
            int b4 = 0;
            uint16_t m1 = state_mask16(tr.dY[0]);
            if (m1 != 0x8124) valid = false;
            /* Check MC consistency on R2, R3, R4, R5 */
            uint8_t chk[16];
            apply_sr(tr.dY[1], z2); apply_mc(z2, chk); if (memcmp(chk, tr.dX[2], 16) != 0) valid = false;
            apply_sr(tr.dY[2], z3); apply_mc(z3, chk); if (memcmp(chk, tr.dX[3], 16) != 0) valid = false;
            apply_sr(tr.dY[3], z4); apply_mc(z4, chk); if (memcmp(chk, tr.dX[4], 16) != 0) valid = false;
            apply_sr(tr.dY[4], z5); apply_mc(z5, chk); if (memcmp(chk, tr.dX[5], 16) != 0) valid = false;
            if (tr.masks[5] != 0x0100) valid = false;
            for (int k = 0; k < 4; k++) {
                if (tr.dY[0][R1_ACT_POS[k]] == 0) valid = false;
                else tr.dX[0][R1_ACT_POS[k]] = 1; /* nonzero marker */
            }
            for (int r = 1; r <= 4 && valid; r++) {
                for (int i = 0; i < 16; i++) {
                    if (tr.dX[r][i]) {
                        if (DDT_CNT[tr.dX[r][i]][tr.dY[r][i]] == 0) { valid = false; break; }
                        if (DDT_CNT[tr.dX[r][i]][tr.dY[r][i]] == 4) b4++;
                    }
                }
            }
            if (valid) {
                tr.B4 = b4;
                if (tr.label[0] == '\0') snprintf(tr.label, sizeof(tr.label), "trail_%03d_B4_%d", cnt, b4);
                if (cnt >= cap) { cap *= 2; arr = (Trail *)realloc(arr, (size_t)cap * sizeof(Trail)); CHECK(arr != NULL); }
                arr[cnt++] = tr;
            }
        }
        p = end ? end : (hit + blen);
    }

    free(buf);
    *out_trails = arr;
    return cnt;
}

/* ============================================================================
 * 8. Built-in High-B4 Verified Trail Generator (for --attack / --bench fallback)
 * ============================================================================ */

/* Generate a fresh verified B4 >= 14 trail compatible with the exact 7r masks by
 * choosing random compatible active DDT transitions (48% 4-DDT target, rejection on >= target_b4) */
static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    *st = x;
    return x;
}

/* Pick a random DDT-valid dy for fixed dx (avoiding zero, preferring 4-DDT when want4=true) */
static uint8_t sample_ddt_dy(uint64_t *rng, uint8_t dx, bool want4) {
    int start = (int)(xorshift64(rng) & 255);
    if (want4) {
        for (int k = 1; k < 256; k++) {
            uint8_t dy = (uint8_t)((start + k) & 255);
            if (DDT_CNT[dx][dy] == 4) return dy;
        }
    }
    for (int k = 1; k < 256; k++) {
        uint8_t dy = (uint8_t)((start + k) & 255);
        if (DDT_CNT[dx][dy] == 2 || DDT_CNT[dx][dy] == 4) return dy;
    }
    return 1;
}

/* Generate a verified trail variation from base_trail by randomizing R1 outbound
 * transitions (fresh dM/dY1 filters & valid_X6_8 density) and sampling a valid
 * DDT-compatible R5->R6 transition (preserving exact R2..R4 MC masks!).
 * Guaranteed O(1) bounded runtime (~0.1 ms). */
static bool sample_random_trail(uint64_t *rng, int min_b4, const Trail *base_trail, Trail *tr) {
    *tr = *base_trail;
    /* 1. Fresh random R1 active S-box transitions (4 bytes {2,5,8,15}, all DDT-valid!) */
    memset(tr->dX[0], 0, 16);
    memset(tr->dY[0], 0, 16);
    for (int k = 0; k < 4; k++) {
        uint8_t p = R1_ACT_POS[k];
        uint8_t dx = (uint8_t)(1 + (xorshift64(rng) % 255));
        tr->dX[0][p] = dx;
        tr->dY[0][p] = sample_ddt_dy(rng, dx, false);
    }

    /* 2. Enumerate all MC-valid R5->R6 transitions for base_trail->dX[4] */
    int b4_14 = 0;
    for (int r = 1; r <= 3; r++)
        for (int i = 0; i < 16; i++)
            if (tr->dX[r][i] && DDT_CNT[tr->dX[r][i]][tr->dY[r][i]] == 4) b4_14++;

    uint8_t cand_dx6[256], cand_dy5[256][16];
    int cand_b4[256];
    int ncand = 0;
    int max_b4 = -1;
    for (int dx6 = 1; dx6 < 256; dx6++) {
        uint8_t w5[16] = {0}, z5[16], dy5[16];
        w5[8] = (uint8_t)dx6;
        apply_inv_mc(w5, z5);
        if (state_mask16(z5) != 0x0f00) continue;
        apply_inv_sr(z5, dy5);
        bool ok = true;
        int b4_5 = 0;
        for (int k = 0; k < 4; k++) {
            uint8_t p = R5_ACT_POS[k];
            int c = DDT_CNT[tr->dX[4][p]][dy5[p]];
            if (c != 2 && c != 4) { ok = false; break; }
            if (c == 4) b4_5++;
        }
        if (!ok) continue;
        cand_dx6[ncand] = (uint8_t)dx6;
        memcpy(cand_dy5[ncand], dy5, 16);
        cand_b4[ncand] = b4_14 + b4_5;
        if (cand_b4[ncand] > max_b4) max_b4 = cand_b4[ncand];
        ncand++;
    }
    if (ncand == 0) return false;

    int target = (max_b4 >= min_b4) ? min_b4 : max_b4;
    int pick = (int)(xorshift64(rng) % (uint64_t)ncand);
    for (int t = 0; t < ncand; t++) {
        int j = (pick + t) % ncand;
        if (cand_b4[j] >= target) {
            tr->dX[5][8] = cand_dx6[j];
            memcpy(tr->dY[4], cand_dy5[j], 16);
            tr->masks[0] = 0x8124;
            for (int r = 1; r <= 5; r++) tr->masks[r] = state_mask16(tr->dX[r]);
            tr->masks[6] = 0x0f00;
            tr->B4 = cand_b4[j];
            return true;
        }
    }
    return false;
}

/* ============================================================================
 * 9. Benchmarking, Mode Comparison (--compare-modes), and Live Attack (--attack)
 * ============================================================================ */

static void print_run_summary(const char *tag, const RunResult *r, const Trail *tr) {
    double p_ff = compute_exact_p_ff(tr);
    double expected_pairs = 1.0 / p_ff;
    double mpairs_wall = (r->wall_sec > 0) ? ((double)r->stats.pairs_tested / (r->wall_sec * 1e6)) : 0.0;
    double mpairs_cpu  = (r->cpu_sec > 0)  ? ((double)r->stats.pairs_tested / (r->cpu_sec * 1e6)) : 0.0;
    double ns_per_pair_core = (r->stats.pairs_tested > 0 && r->cpu_sec > 0)
        ? (r->cpu_sec * 1e9 / (double)r->stats.pairs_tested) : 0.0;
    double est_7r_time_s = (mpairs_cpu > 0) ? (expected_pairs / (mpairs_cpu * 1e6)) : 0.0;
    double est_7r_wall_s = (mpairs_wall > 0) ? (expected_pairs / (mpairs_wall * 1e6)) : 0.0;
    /* Direct instrumented S-box lookup count per pair (SBOX + INV_SBOX across all stages): */
    double eff_sboxes_per_pair = (r->stats.pairs_tested > 0)
        ? ((double)r->stats.sbox_evals / (double)r->stats.pairs_tested) : 0.0;
    printf("  [%s] wall=%.4f s (%.2f M/s) | cpu=%.4f s (%.2f M/s/core, %.1f ns/pair/core)\n",
           tag, r->wall_sec, mpairs_wall, r->cpu_sec, mpairs_cpu, ns_per_pair_core);
    printf("    cost: RAM=%.2f MiB | avg_Sbox/pair=%.2f (~%.3f 1r-AES/pair @ 16 S-box/r)\n",
           (double)r->table_bytes / (1024.0 * 1024.0), eff_sboxes_per_pair, eff_sboxes_per_pair / 16.0);
    printf("    funnel: r4_ops=%" PRIu64 " r5_ops=%" PRIu64 " l2_lk=%" PRIu64
           " pairs=%" PRIu64 "\n            L2a_ddt=%" PRIu64 " (%.2f%%) -> L2b_rhs2=%" PRIu64
           " (%.4f%%) -> L3_rhs0=%" PRIu64 " (%.6f%%) -> full_inv=%" PRIu64 " hits=%d\n",
           r->stats.r4_filter_ops, r->stats.r5_filter_ops, r->stats.l2_lookups,
           r->stats.pairs_tested,
           r->stats.c_ddt2_pass, 100.0 * (double)r->stats.c_ddt2_pass / (double)(r->stats.pairs_tested ? r->stats.pairs_tested : 1),
           r->stats.c_rhs2_pass, 100.0 * (double)r->stats.c_rhs2_pass / (double)(r->stats.pairs_tested ? r->stats.pairs_tested : 1),
           r->stats.c_rhs0_pass, 100.0 * (double)r->stats.c_rhs0_pass / (double)(r->stats.pairs_tested ? r->stats.pairs_tested : 1),
           r->stats.full_inverts, r->hit_count);
    printf("    expected 1-collision time (P_FF=2^%.2f): %.2f core-s (%.2f s wall @ measured 8T concurrency)\n",
           log2(p_ff), est_7r_time_s, est_7r_wall_s);
}

static int run_compare_modes(int n_threads, uint64_t pair_budget) {
    const uint8_t H0_REF[16] = {0x94,0xe3,0x92,0x8f,0xed,0x69,0x20,0xde,0x10,0x1c,0xff,0xbb,0x85,0x0b,0xbb,0x33};
    const uint8_t M1_REF[16] = {0x86,0x2e,0xaa,0x82,0x49,0x3a,0x23,0xd9,0x7d,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x2e};
    const uint8_t M2_REF[16] = {0x86,0x2e,0xf8,0x82,0x49,0x2d,0x23,0xd9,0x34,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x1a};

    Trail tr;
    CHECK(extract_trail_from_pair("witness_B15", H0_REF, M1_REF, M2_REF, &tr));
    SolverSetup *S = (SolverSetup *)calloc(1, sizeof(SolverSetup));
    CHECK(setup_solver(S, &tr));

    printf("========================================================================\n");
    printf("  Mode Comparison: 4-Layer SB_6 Early-Abort vs Naive Full Reconstruction\n");
    printf("  Trail: witness_B15 (B4=%d, pairs_budget=%" PRIu64 ", threads=%d)\n", tr.B4, pair_budget, n_threads);
    printf("========================================================================\n");

    int cmp_max_hits = (pair_budget == 0) ? 100 : 1;
    RunResult r_ea = run_solver(S, n_threads, MODE_EARLY_ABORT, pair_budget, cmp_max_hits);
    print_run_summary("EARLY-ABORT", &r_ea, &tr);
    free(r_ea.hits);

    RunResult r_nv = run_solver(S, n_threads, MODE_NAIVE_FULL, pair_budget, cmp_max_hits);
    print_run_summary("NAIVE-FULL ", &r_nv, &tr);
    free(r_nv.hits);

    double speedup_wall = r_nv.wall_sec / r_ea.wall_sec;
    double speedup_cpu  = (r_nv.cpu_sec / (double)r_nv.stats.pairs_tested) /
                          (r_ea.cpu_sec / (double)r_ea.stats.pairs_tested);
    double mp_ea = (double)r_ea.stats.pairs_tested / (r_ea.cpu_sec * 1e6);
    double mp_nv = (double)r_nv.stats.pairs_tested / (r_nv.cpu_sec * 1e6);
    printf("\n  >>> CPU-TIME SPEEDUP (scheduler-independent): %.2fx (%.2f vs %.2f M pairs/core-s) <<<\n",
           speedup_cpu, mp_ea, mp_nv);
    printf("  >>> WALL-CLOCK SPEEDUP                      : %.2fx <<<\n", speedup_wall);
    printf("  >>> Full Inversion Reduction                : %" PRIu64 " -> %" PRIu64 " (%.1fx fewer full inverts!) <<<\n",
           r_nv.stats.full_inverts, r_ea.stats.full_inverts,
           (double)r_nv.stats.full_inverts / (double)(r_ea.stats.full_inverts ? r_ea.stats.full_inverts : 1));

    free(S);
    return 0;
}

static int run_bench(const char *trails_path, int max_trails, int n_threads, uint64_t pair_budget) {
    if (max_trails < 1) max_trails = 1;
    Trail *trails = NULL;
    int n_trails = 0;

    if (trails_path && strcmp(trails_path, "builtin") != 0 && strcmp(trails_path, "witness") != 0) {
        n_trails = load_trails_from_file(trails_path, &trails, max_trails);
        if (n_trails == 0) {
            printf("No external trails parsed from '%s'; falling back to built-in witness_B15 + verified B4>=15 trails.\n",
                   trails_path);
        }
    }
    if (n_trails == 0) {
        const uint8_t H0_REF[16] = {0x94,0xe3,0x92,0x8f,0xed,0x69,0x20,0xde,0x10,0x1c,0xff,0xbb,0x85,0x0b,0xbb,0x33};
        const uint8_t M1_REF[16] = {0x86,0x2e,0xaa,0x82,0x49,0x3a,0x23,0xd9,0x7d,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x2e};
        const uint8_t M2_REF[16] = {0x86,0x2e,0xf8,0x82,0x49,0x2d,0x23,0xd9,0x34,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x1a};
        if (max_trails == 1) {
            trails = (Trail *)calloc(1, sizeof(Trail));
            CHECK(extract_trail_from_pair("witness_B15", H0_REF, M1_REF, M2_REF, &trails[0]));
            n_trails = 1;
        } else {
            int cap = max_trails;
            trails = (Trail *)calloc((size_t)cap, sizeof(Trail));
            CHECK(extract_trail_from_pair("witness_B15", H0_REF, M1_REF, M2_REF, &trails[n_trails++]));
            uint64_t rng = 0x7265706c61793232ULL;
            while (n_trails < max_trails) {
                Trail cand;
                if (sample_random_trail(&rng, 15, &trails[0], &cand)) {
                    snprintf(cand.label, sizeof(cand.label), "var_B4_%d_%02d", cand.B4, n_trails);
                    trails[n_trails++] = cand;
                }
            }
        }
    }

    printf("========================================================================\n");
    printf("  7-Round AES-128-MMO SFS Benchmark (%d trail(s), %d threads)\n", n_trails, n_threads);
    printf("========================================================================\n");

    double tot_pairs = 0.0, tot_time = 0.0;
    for (int i = 0; i < n_trails; i++) {
        SolverSetup *S = (SolverSetup *)calloc(1, sizeof(SolverSetup));
        if (!setup_solver(S, &trails[i])) {
            printf("  Trail #%d (%s): setup skipped\n", i, trails[i].label);
            free(S);
            continue;
        }
        printf("\nTrail #%d: %s (B4=%d, e_R5=%d, e_cross=%d, ord=[%d,%d,%d,%d])\n",
               i, trails[i].label, S->B4, S->total_int_eqs, S->n_cross,
               S->ord[0], S->ord[1], S->ord[2], S->ord[3]);
        RunResult r = run_solver(S, n_threads, MODE_EARLY_ABORT, pair_budget, 16);
        print_run_summary("BENCH", &r, &trails[i]);
        for (int h = 0; h < r.hit_count; h++) {
            uint8_t v1[16], v2[16];
            aes7_mmo(r.hits[h].h0, r.hits[h].m1, v1);
            aes7_mmo(r.hits[h].h0, r.hits[h].m2, v2);
            CHECK(memcmp(v1, v2, 16) == 0 && memcmp(r.hits[h].m1, r.hits[h].m2, 16) != 0);
            printf("    VERIFIED COLLISION HIT #%d: H0=", h);
            char hx[33], m1h[33], m2h[33], dh[33];
            bytes_to_hex(r.hits[h].h0, hx); bytes_to_hex(r.hits[h].m1, m1h);
            bytes_to_hex(r.hits[h].m2, m2h); bytes_to_hex(r.hits[h].d, dh);
            printf("%s M1=%s M2=%s D=%s\n", hx, m1h, m2h, dh);
        }
        tot_pairs += (double)r.stats.pairs_tested;
        tot_time  += r.wall_sec;
        free(r.hits);
        free(S);
    }

    printf("\n========================================================================\n");
    printf("  Aggregate Throughput: %.2f M pairs/s across %.2f M pairs in %.4f s\n",
           tot_pairs / (tot_time * 1e6), tot_pairs / 1e6, tot_time);
    printf("========================================================================\n");
    free(trails);
    return 0;
}

static int run_attack(int n_threads, uint64_t seed, const char *trails_file) {
    printf("========================================================================\n");
    printf("  LIVE 7-Round Standard FIPS-197 AES-128-MMO SFS Collision Attack\n");
    printf("  Threads: %d | Seed: 0x%016" PRIx64 "\n", n_threads, seed);
    printf("========================================================================\n");

    uint64_t rng = seed ? seed : 0x9e3779b97f4a7c15ULL;
    Trail *trails = NULL;
    int n_trails = 0;
    Trail base_trail;
    const uint8_t H0_REF[16] = {0x94,0xe3,0x92,0x8f,0xed,0x69,0x20,0xde,0x10,0x1c,0xff,0xbb,0x85,0x0b,0xbb,0x33};
    const uint8_t M1_REF[16] = {0x86,0x2e,0xaa,0x82,0x49,0x3a,0x23,0xd9,0x7d,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x2e};
    const uint8_t M2_REF[16] = {0x86,0x2e,0xf8,0x82,0x49,0x2d,0x23,0xd9,0x34,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x1a};
    CHECK(extract_trail_from_pair("witness_B15", H0_REF, M1_REF, M2_REF, &base_trail));

    if (trails_file) {
        n_trails = load_trails_from_file(trails_file, &trails, 100000);
        printf("  Loaded %d verified trails from '%s'\n", n_trails, trails_file);
    }

    double t_start = now_sec();
    uint64_t total_pairs = 0;
    int trail_idx = 0;

    while (1) {
        Trail tr;
        if (n_trails > 0) {
            tr = trails[trail_idx % n_trails];
        } else {
            while (!sample_random_trail(&rng, 15, &base_trail, &tr)) {}
        }
        trail_idx++;
        snprintf(tr.label, sizeof(tr.label), "attack_t%d_B4_%d", trail_idx, tr.B4);

        SolverSetup *S = (SolverSetup *)calloc(1, sizeof(SolverSetup));
        if (!setup_solver(S, &tr)) {
            free(S);
            continue;
        }

        RunResult r = run_solver(S, n_threads, MODE_EARLY_ABORT, 0, 4);
        total_pairs += r.stats.pairs_tested;
        double elapsed = now_sec() - t_start;

        if (r.hit_count > 0) {
            printf("\n  *** LIVE 7-ROUND FIPS-197 AES-128-MMO SFS COLLISION FOUND! ***\n");
            printf("  Trail #%d (B4=%d) | Total elapsed: %.3f s | Total pairs: %" PRIu64 " (%.2f M pairs/s)\n",
                   trail_idx, tr.B4, elapsed, total_pairs, (double)total_pairs / (elapsed * 1e6));
            const CollisionHit *hit = &r.hits[0];
            char hx[33], m1h[33], m2h[33], dh[33];
            bytes_to_hex(hit->h0, hx); bytes_to_hex(hit->m1, m1h);
            bytes_to_hex(hit->m2, m2h); bytes_to_hex(hit->d, dh);
            printf("  H0 = %s\n  M1 = %s\n  M2 = %s\n  D  = %s\n", hx, m1h, m2h, dh);
            uint8_t v1[16], v2[16];
            aes7_mmo(hit->h0, hit->m1, v1);
            aes7_mmo(hit->h0, hit->m2, v2);
            CHECK(memcmp(v1, v2, 16) == 0 && memcmp(hit->m1, hit->m2, 16) != 0);
            printf("  Independent FIPS-197 verification: PASS (D1 == D2 == %s)\n", dh);
            free(r.hits);
            free(S);
            break;
        }
        if (trail_idx % 16 == 0) {
            printf("  [progress] trails=%d total_pairs=%.2fM elapsed=%.2fs rate=%.2f M pairs/s\n",
                   trail_idx, (double)total_pairs / 1e6, elapsed, (double)total_pairs / (elapsed * 1e6));
            fflush(stdout);
        }
        free(r.hits);
        free(S);
    }

    free(trails);
    return 0;
}

static void print_usage(const char *prog) {
    printf("Usage:\n");
    printf("  %s --test-witness\n", prog);
    printf("  %s --bench [trails_file|builtin] [max_trails] [threads] [max_pairs_per_trail]\n", prog);
    printf("  %s --compare-modes [threads] [pairs_budget]\n", prog);
    printf("  %s --attack [threads] [seed] [--trails-file <path>]\n", prog);
}

int main(int argc, char **argv) {
    init_aes_tables();

    if (argc < 2) {
        print_usage(argv[0]);
        return 0;
    }
    if (strcmp(argv[1], "--test-witness") == 0) {
        return run_test_witness();
    } else if (strcmp(argv[1], "--compare-modes") == 0) {
        int threads = (argc >= 3) ? atoi(argv[2]) : 8;
        uint64_t budget = (argc >= 4) ? strtoull(argv[3], NULL, 10) : 8000000ULL;
        return run_compare_modes(threads, budget);
    } else if (strcmp(argv[1], "--bench") == 0) {
        const char *path = (argc >= 3) ? argv[2] : "builtin";
        int max_t = (argc >= 4) ? atoi(argv[3]) : 1;
        int threads = (argc >= 5) ? atoi(argv[4]) : 8;
        uint64_t budget = (argc >= 6) ? strtoull(argv[5], NULL, 10) : 0ULL;
        return run_bench(path, max_t, threads, budget);
    } else if (strcmp(argv[1], "--attack") == 0) {
        int threads = 8;
        uint64_t seed = (uint64_t)time(NULL);
        const char *trails_file = NULL;
        int pos_idx = 0;
        for (int i = 2; i < argc; i++) {
            if (strcmp(argv[i], "--trails-file") == 0 && i + 1 < argc) {
                trails_file = argv[++i];
            } else if (pos_idx == 0) {
                threads = atoi(argv[i]);
                pos_idx++;
            } else if (pos_idx == 1) {
                seed = strtoull(argv[i], NULL, 0);
                pos_idx++;
            }
        }
        return run_attack(threads, seed, trails_file);
    } else {
        print_usage(argv[0]);
        return 1;
    }
}
