/*
 * verify_theory.c — Standalone Zero-Dependency Algebraic & Trail Proof Verifier
 *
 * Independently verifies all mathematical claims in the accompanying technical
 * note using only standard C11 and the bundled trail catalog (top_trails.h):
 *   [1] FIPS-197 S-box derivation from GF(2^8), DDT uniformity, and 2D affine
 *       flatness across all 255 four-solution (4-DDT) transitions.
 *   [2] Exact 112-bit F2-linearized 5-MixColumns coupling system across three
 *       parameter-fixing regimes:
 *         - Full mode (N_LIN = 67 + B4): rank = 66 + B4, 1D nullspace spanned
 *           by the global pair-swap vector v_swap, 0 extra constraints on z,
 *           end-to-end reconstruction of (M1, M2) at p0=0 and (M2, M1) at p0=1
 *           (verified against the 112 forward bit equations).
 *         - Canonical gauge-fixed mode (p0 = 0): rank = 66 + B4, nullity = 0,
 *           lossless exact reconstruction (112/112 forward bit equations).
 *         - Naive minimal fixing (all p_i = 0 on the witness trail): loses
 *           34 DOF (16/112 forward bit equations satisfied; 96/112 violated).
 *   [3] Exact 112-bit RREF rank (Full & Canonical) and exact Markov outbound
 *       collision probability P_out across all 49/49 trails in top_trails.h,
 *       plus full MixColumns / ShiftRows / DDT / mask checks.
 *   [4] Exhaustive Round-1 MixColumns Column-2 survival proof across all
 *       127*127*256 = 4,129,024 passing triples (65,536 / 4,129,024 = 1 / 63.0039
 *       ~= 2^-5.9774), and single-hop vs. two-hop Round-6 reachability check on the witness.
 *
 * Build:
 *   cc -std=c11 -Wall -Wextra -Werror -O3 verify_theory.c -lm -o verify_theory
 */

#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <math.h>
#include "top_trails.h"

/* =========================================================================
 * 1. Pure GF(2^8) and FIPS-197 AES-128 Primitives (Zero External Tables)
 * ========================================================================= */

static uint8_t gf_mul(uint8_t a, uint8_t b) {
    uint8_t p = 0;
    for (int i = 0; i < 8; i++) {
        if (b & 1) p ^= a;
        uint8_t hi = (uint8_t)(a & 0x80);
        a <<= 1;
        if (hi) a ^= 0x1b;
        b >>= 1;
    }
    return p;
}

static uint8_t gf_inv(uint8_t a) {
    if (a == 0) return 0;
    uint8_t r = 1, base = a;
    int e = 254;
    while (e) {
        if (e & 1) r = gf_mul(r, base);
        base = gf_mul(base, base);
        e >>= 1;
    }
    return r;
}

static uint8_t rotl8(uint8_t x, int s) {
    return (uint8_t)((x << s) | (x >> (8 - s)));
}

static uint8_t SBOX[256], INV_SBOX[256];
static uint8_t GMUL[256][256], GINV[256];
static uint8_t DDT[256][256];
static uint8_t GEN[256], GINV_TAB[256];

static const int SR[16] = {
    0, 5, 10, 15,  4, 9, 14, 3,  8, 13, 2, 7,  12, 1, 6, 11
};
static const int RCON[8] = {0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40};
static const uint8_t MC_MAT[4][4] = {
    {2, 3, 1, 1}, {1, 2, 3, 1}, {1, 1, 2, 3}, {3, 1, 1, 2}
};
static const uint8_t MINV_MAT[4][4] = {
    {14, 11, 13, 9}, {9, 14, 11, 13}, {13, 9, 14, 11}, {11, 13, 9, 14}
};

static void init_aes(void) {
    uint8_t x = 1;
    for (int i = 0; i < 255; i++) {
        GEN[i] = x;
        GINV_TAB[x] = (uint8_t)i;
        x = gf_mul(x, 3);
    }
    GEN[255] = 0;
    GINV_TAB[0] = 0;

    for (int i = 0; i < 256; i++) {
        uint8_t b = gf_inv((uint8_t)i);
        uint8_t s = (uint8_t)(b ^ rotl8(b, 1) ^ rotl8(b, 2) ^ rotl8(b, 3) ^ rotl8(b, 4) ^ 0x63);
        SBOX[i] = s;
        INV_SBOX[s] = (uint8_t)i;
        GINV[i] = gf_inv((uint8_t)i);
        for (int j = 0; j < 256; j++) GMUL[i][j] = gf_mul((uint8_t)i, (uint8_t)j);
    }

    memset(DDT, 0, sizeof(DDT));
    for (int a = 0; a < 256; a++) {
        for (int dx = 0; dx < 256; dx++) {
            DDT[dx][SBOX[a] ^ SBOX[a ^ dx]]++;
        }
    }
}

static void apply_mc(const uint8_t in[16], uint8_t out[16]) {
    for (int c = 0; c < 4; c++) {
        uint8_t x[4] = {in[4 * c], in[4 * c + 1], in[4 * c + 2], in[4 * c + 3]};
        for (int r = 0; r < 4; r++) {
            uint8_t v = 0;
            for (int j = 0; j < 4; j++) v ^= GMUL[MC_MAT[r][j]][x[j]];
            out[4 * c + r] = v;
        }
    }
}

static void apply_inv_mc(const uint8_t in[16], uint8_t out[16]) {
    for (int c = 0; c < 4; c++) {
        uint8_t x[4] = {in[4 * c], in[4 * c + 1], in[4 * c + 2], in[4 * c + 3]};
        for (int r = 0; r < 4; r++) {
            uint8_t v = 0;
            for (int j = 0; j < 4; j++) v ^= GMUL[MINV_MAT[r][j]][x[j]];
            out[4 * c + r] = v;
        }
    }
}

static uint16_t mask16(const uint8_t s[16]) {
    uint16_t m = 0;
    for (int i = 0; i < 16; i++) if (s[i]) m |= (uint16_t)(1u << i);
    return m;
}

/* =========================================================================
 * 2. Exact GF(2) Symbolic Linear Algebra over Bitvectors (up to 256 bits)
 * ========================================================================= */

typedef struct { uint64_t w[4]; } bv256;

static bv256 bv_zero(void) { bv256 r = {{0, 0, 0, 0}}; return r; }
static bv256 bv_bit(int k) {
    bv256 r = bv_zero();
    if (k >= 0 && k < 256) r.w[k >> 6] |= (1ULL << (k & 63));
    return r;
}
static bv256 bv_xor(bv256 a, bv256 b) {
    bv256 r;
    for (int i = 0; i < 4; i++) r.w[i] = a.w[i] ^ b.w[i];
    return r;
}
static bool bv_test(bv256 a, int k) { return ((a.w[k >> 6] >> (k & 63)) & 1ULL) != 0; }
static bv256 bv_low_mask(int n) {
    bv256 r = bv_zero();
    for (int i = 0; i < n; i++) r = bv_xor(r, bv_bit(i));
    return r;
}
static bool bv_nz_low(bv256 a, int n) {
    for (int i = 0; i < n; i++) if (bv_test(a, i)) return true;
    return false;
}

/* Linear expression over GF(2^8):
 *   c (8-bit constant) + n_lin GF(2)-linear bits (each bit scaled by its GF(2^8) coeff)
 *   + 14 GF(2^8)-weighted nonlinear S-box bytes (nl[0..13]). */
#define MAX_LIN 104
typedef struct {
    uint8_t c;
    uint8_t lin[MAX_LIN];
    uint8_t nl[14];
} LinExpr;

static LinExpr le_zero(void) { LinExpr e; memset(&e, 0, sizeof(e)); return e; }
static LinExpr le_konst(uint8_t v) { LinExpr e = le_zero(); e.c = v; return e; }
static LinExpr le_xor(LinExpr a, LinExpr b, int n_lin) {
    LinExpr r = le_zero();
    r.c = a.c ^ b.c;
    for (int i = 0; i < n_lin; i++) r.lin[i] = a.lin[i] ^ b.lin[i];
    for (int i = 0; i < 14; i++) r.nl[i] = a.nl[i] ^ b.nl[i];
    return r;
}
static LinExpr le_scale(LinExpr a, uint8_t s, int n_lin) {
    LinExpr r = le_zero();
    r.c = GMUL[a.c][s];
    for (int i = 0; i < n_lin; i++) r.lin[i] = GMUL[a.lin[i]][s];
    for (int i = 0; i < 14; i++) r.nl[i] = GMUL[a.nl[i]][s];
    return r;
}

typedef struct {
    int n_lin;
    int b4_cnt;
    uint8_t dx[4][16]; /* R2..R5 (idx 0..3) */
    uint8_t dy[4][16];
    int p_bit[4][16];
    int c_bit[4][16];
    uint8_t x0[4][16], y0[4][16], u0[4][16], v0[4][16];
    bool is4[4][16];
    LinExpr Y3[16], X4[16], Y4[16], W4[16], K3[16], K4[16], K2_lin[16], X5[16];
    LinExpr eqs[14];
} LinearizedSystem;

static void apply_mc_sym(const LinExpr Z[16], LinExpr W[16], int n_lin) {
    for (int c = 0; c < 4; c++) {
        for (int r = 0; r < 4; r++) {
            LinExpr acc = le_zero();
            for (int j = 0; j < 4; j++) {
                acc = le_xor(acc, le_scale(Z[4 * c + j], MC_MAT[r][j], n_lin), n_lin);
            }
            W[4 * c + r] = acc;
        }
    }
}

static LinExpr sym_get_x(const LinearizedSystem *sys, const uint8_t dx[4][16],
                         int r, int i) {
    LinExpr e = le_konst(sys->x0[r][i]);
    if (sys->p_bit[r][i] >= 0) e.lin[sys->p_bit[r][i]] ^= dx[r][i];
    if (sys->is4[r][i]) e.lin[sys->c_bit[r][i]] ^= sys->u0[r][i];
    return e;
}

static LinExpr sym_get_y(const LinearizedSystem *sys, const uint8_t dy[4][16],
                         int r, int i) {
    LinExpr e = le_konst(sys->y0[r][i]);
    if (sys->p_bit[r][i] >= 0) e.lin[sys->p_bit[r][i]] ^= dy[r][i];
    if (sys->is4[r][i]) e.lin[sys->c_bit[r][i]] ^= sys->v0[r][i];
    return e;
}

static void build_linearized_system(const concrete_trail_t *tr, LinearizedSystem *sys,
                                    bool fix_p0, bool fix_all_p) {
    memset(sys, 0, sizeof(*sys));
    memcpy(sys->dx, tr->dx2, 16);
    memcpy(sys->dx[1], tr->dx3, 16);
    memcpy(sys->dx[2], tr->dx4, 16);
    memcpy(sys->dx[3], tr->dx5, 16);
    memcpy(sys->dy, tr->dy2, 16);
    memcpy(sys->dy[1], tr->dy3, 16);
    memcpy(sys->dy[2], tr->dy4, 16);
    memcpy(sys->dy[3], tr->dy5, 16);

    int p_idx = 0, c_idx = 0, b4 = 0;
    int p_base = fix_all_p ? 0 : (fix_p0 ? 34 : 35);
    for (int r = 0; r < 4; r++) {
        for (int i = 0; i < 16; i++) {
            sys->p_bit[r][i] = -1;
            sys->c_bit[r][i] = -1;
            if (!sys->dx[r][i]) continue;
            int roots[4], nr = 0;
            for (int x = 0; x < 256; x++) {
                if ((SBOX[x] ^ SBOX[x ^ sys->dx[r][i]]) == sys->dy[r][i]) roots[nr++] = x;
            }
            sys->x0[r][i] = (uint8_t)roots[0];
            sys->y0[r][i] = SBOX[roots[0]];
            sys->is4[r][i] = (nr == 4);
            sys->p_bit[r][i] = p_idx++;
            if (sys->is4[r][i]) {
                b4++;
                uint8_t u = 0;
                for (int k = 1; k < 4; k++) {
                    if (roots[k] != roots[0] && roots[k] != (uint8_t)(roots[0] ^ sys->dx[r][i])) {
                        u = (uint8_t)(roots[k] ^ roots[0]);
                        break;
                    }
                }
                sys->u0[r][i] = u;
                sys->v0[r][i] = (uint8_t)(SBOX[roots[0] ^ u] ^ sys->y0[r][i]);
                sys->c_bit[r][i] = p_base + (c_idx++);
            }
        }
    }
    sys->b4_cnt = b4;
    int act_bits = fix_all_p ? b4 : ((fix_p0 ? 34 : 35) + b4);
    for (int r = 0; r < 4; r++) {
        for (int i = 0; i < 16; i++) {
            if (!sys->dx[r][i]) continue;
            if (fix_all_p) {
                sys->p_bit[r][i] = -1;
            } else if (fix_p0) {
                if (sys->p_bit[r][i] == 0) sys->p_bit[r][i] = -1;
                else if (sys->p_bit[r][i] > 0) sys->p_bit[r][i]--;
            }
        }
    }
    int y3_base = act_bits;
    sys->n_lin = act_bits + 32;

    for (int i = 0; i < 16; i++) sys->X4[i] = sym_get_x(sys, sys->dx, 2, i);
    for (int i = 0; i < 16; i++) sys->Y4[i] = sym_get_y(sys, sys->dy, 2, i);

    /* Y3[0..3] are 32 unconstrained linear variables; active bytes from SB3; 3 inactive NL bytes */
    for (int i = 0; i < 16; i++) {
        if (i < 4) {
            LinExpr e = le_zero();
            for (int b = 0; b < 8; b++) e.lin[y3_base + 8 * i + b] = (uint8_t)(1u << b);
            sys->Y3[i] = e;
        } else if (sys->dx[1][i]) {
            sys->Y3[i] = sym_get_y(sys, sys->dy, 1, i);
        } else {
            LinExpr e = le_zero();
            if (i == 7) e.nl[7] = 1;
            else if (i == 9) e.nl[8] = 1;
            else if (i == 13) e.nl[9] = 1;
            sys->Y3[i] = e;
        }
    }

    LinExpr Z3[16], Z4[16];
    for (int i = 0; i < 16; i++) {
        Z3[i] = sys->Y3[SR[i]];
        Z4[i] = sys->Y4[SR[i]];
    }
    LinExpr W3[16];
    apply_mc_sym(Z3, W3, sys->n_lin);
    apply_mc_sym(Z4, sys->W4, sys->n_lin);
    for (int i = 0; i < 16; i++) sys->K3[i] = le_xor(W3[i], sys->X4[i], sys->n_lin);

    /* Forward key schedule K3 -> K4 (adds only K3[12..15] as nonlinear S-boxes) */
    const int rot[4] = {4, 5, 6, 3};
    for (int r = 0; r < 4; r++) {
        LinExpr sw = le_zero();
        sw.nl[7 + rot[r]] = 1;
        if (r == 0) sw.c = (uint8_t)RCON[4];
        sys->K4[r] = le_xor(sys->K3[r], sw, sys->n_lin);
    }
    for (int r = 0; r < 4; r++) sys->K4[4 + r]  = le_xor(sys->K3[4 + r],  sys->K4[r], sys->n_lin);
    for (int r = 0; r < 4; r++) sys->K4[8 + r]  = le_xor(sys->K3[8 + r],  sys->K4[4 + r], sys->n_lin);
    for (int r = 0; r < 4; r++) sys->K4[12 + r] = le_xor(sys->K3[12 + r], sys->K4[8 + r], sys->n_lin);

    /* Backward linear K2[4..15] = K3[4..15] ^ K3[0..11] (zero SubWord S-boxes) */
    for (int i = 4; i < 16; i++) sys->K2_lin[i] = le_xor(sys->K3[i], sys->K3[i - 4], sys->n_lin);

    /* Active X5 bytes at {2, 7, 8, 13}: all 4 are active SB5 S-boxes parameterized linearly
     * in (p, c) over their DDT solution sets. */
    const int x5_pos_lin[4] = {2, 7, 8, 13};
    for (int k = 0; k < 4; k++) {
        sys->X5[x5_pos_lin[k]] = sym_get_x(sys, sys->dx, 3, x5_pos_lin[k]);
    }

    /* Build the 14 byte (112-bit) coupling equations:
     *   Group A (4B): K3[12+j] = u_{3+j} (j = 0..3)
     *   Group B (4B): W4[i] ^ K4[i] = X5[i] (i in {2, 7, 8, 13})
     *   Group C (6B): InvMC_Col_c(X3 ^ K2_lin)[r] = Y2[i2] (i2 in {1,2,3,8,9,11}) */
    int eq_i = 0;
    for (int j = 0; j < 4; j++) {
        LinExpr u = le_zero();
        u.nl[3 + j] = 1;
        sys->eqs[eq_i++] = le_xor(sys->K3[12 + j], u, sys->n_lin);
    }
    const int x5_pos[4] = {2, 7, 8, 13};
    for (int k = 0; k < 4; k++) {
        int pos = x5_pos[k];
        sys->eqs[eq_i++] = le_xor(le_xor(sys->W4[pos], sys->K4[pos], sys->n_lin),
                                  sys->X5[pos], sys->n_lin);
    }
    int inv_sr[16];
    for (int i = 0; i < 16; i++) inv_sr[SR[i]] = i;
    const int y2_pos[6] = {1, 2, 3, 8, 9, 11};
    for (int k = 0; k < 6; k++) {
        int i2 = y2_pos[k];
        int z = inv_sr[i2], col = z >> 2, row = z & 3;
        LinExpr rhs = sym_get_y(sys, sys->dy, 0, i2);
        LinExpr acc = le_zero();
        for (int j = 0; j < 4; j++) {
            int p = 4 * col + j;
            LinExpr x3p = le_zero();
            if (sys->dx[1][p]) x3p = sym_get_x(sys, sys->dx, 1, p);
            else if (p == 7)  x3p.nl[0] = 1;
            else if (p == 9)  x3p.nl[1] = 1;
            else if (p == 13) x3p.nl[2] = 1;
            LinExpr sum = le_xor(x3p, sys->K2_lin[p], sys->n_lin);
            acc = le_xor(acc, le_scale(sum, MINV_MAT[row][j], sys->n_lin), sys->n_lin);
        }
        sys->eqs[eq_i++] = le_xor(acc, rhs, sys->n_lin);
    }
}

typedef struct {
    int rank_lin;
    int free_col;
    int n_quot;
    int rank_quot;
    bool v_swap_kernel;
    int eqs_with_t_in_quot;
} RankStats;

static RankStats rref_analyze(const LinearizedSystem *sys) {
    int n_lin = sys->n_lin;
    bv256 rows[120];
    int nrows = 0;
    for (int e = 0; e < 14; e++) {
        for (int bit = 0; bit < 8; bit++) {
            bv256 m = bv_zero();
            for (int i = 0; i < n_lin; i++) {
                if ((sys->eqs[e].lin[i] >> bit) & 1) m = bv_xor(m, bv_bit(i));
            }
            if ((sys->eqs[e].c >> bit) & 1) m = bv_xor(m, bv_bit(n_lin));
            for (int s = 0; s < 14; s++) {
                uint8_t cf = sys->eqs[e].nl[s];
                if (!cf) continue;
                for (int k = 0; k < 8; k++) {
                    if ((GMUL[cf][1 << k] >> bit) & 1) {
                        m = bv_xor(m, bv_bit(n_lin + 1 + 8 * s + k));
                    }
                }
            }
            rows[nrows++] = m;
        }
    }

    bv256 piv[120];
    int piv_col[112], npiv = 0;
    bv256 quot[120];
    int nquot = 0;

    for (int r = 0; r < nrows; r++) {
        bv256 m = rows[r];
        for (int p = 0; p < npiv; p++) {
            if (bv_test(m, piv_col[p])) m = bv_xor(m, piv[p]);
        }
        if (bv_nz_low(m, n_lin)) {
            int col = 0;
            while (!bv_test(m, col)) col++;
            for (int p = 0; p < npiv; p++) {
                if (bv_test(piv[p], col)) piv[p] = bv_xor(piv[p], m);
            }
            piv[npiv] = m;
            piv_col[npiv] = col;
            npiv++;
        } else {
            quot[nquot++] = m;
        }
    }

    /* Check if homogeneous linear kernel is spanned by the global pair-swap vector
     *   v_swap = (1^{35}, 0^{B4}, 0^{32})
     * (swapping the two elements of an unordered pair flips all 35 bits p_i while
     * leaving every 4-DDT coset bit c_j and Y3[0..3] invariant):
     *   (1) rank_lin == n_lin - 1 (nullity == 1),
     *   (2) v_swap lies in the homogeneous kernel of all 14 equations (XOR_{i<35} lin[i] == 0),
     *   (3) no quotient row constrains the free variable (col 0). */
    bool kern_ok = (npiv == n_lin - 1);
    if (kern_ok) {
        for (int e = 0; e < 14; e++) {
            uint8_t acc = 0;
            for (int i = 0; i < 35; i++) acc ^= sys->eqs[e].lin[i];
            if (acc != 0) kern_ok = false;
        }
        for (int p = 0; p < npiv; p++) {
            uint8_t par = 0;
            for (int i = 0; i < 35; i++) par ^= (uint8_t)bv_test(piv[p], i);
            if (par != 0) kern_ok = false;
        }
        for (int i = 0; i < nquot; i++) {
            if (bv_test(quot[i], 0)) kern_ok = false;
        }
    }

    /* Check if any quotient equation has a nonzero bit in the t-column (col 0) */
    int t_in_q = 0;
    bv256 qmask[120];
    for (int i = 0; i < nquot; i++) {
        if (bv_test(quot[i], 0)) t_in_q++;
        qmask[i] = bv_xor(quot[i], bv_low_mask(n_lin + 1));
    }

    /* Compute GF(2) rank of quotient matrix on z (112 bits, shifted to bits 0..111) */
    bv256 qpiv[120];
    int nqpiv = 0;
    for (int i = 0; i < nquot; i++) {
        bv256 v = bv_zero();
        for (int b = 0; b < 112; b++) {
            if (bv_test(qmask[i], n_lin + 1 + b)) v = bv_xor(v, bv_bit(b));
        }
        for (int p = 0; p < nqpiv; p++) {
            if (bv_test(v, piv_col[p])) v = bv_xor(v, qpiv[p]);
        }
        if (bv_nz_low(v, 112)) {
            int c = 0;
            while (!bv_test(v, c)) c++;
            for (int p = 0; p < nqpiv; p++) {
                if (bv_test(qpiv[p], c)) qpiv[p] = bv_xor(qpiv[p], v);
            }
            qpiv[nqpiv] = v;
            piv_col[nqpiv] = c;
            nqpiv++;
        }
    }

    RankStats st;
    st.rank_lin = npiv;
    st.free_col = n_lin - npiv;
    st.n_quot = nquot;
    st.rank_quot = nqpiv;
    st.v_swap_kernel = kern_ok;
    st.eqs_with_t_in_quot = t_in_q;
    return st;
}

/* =========================================================================
 * 3. Test Routines
 * ========================================================================= */

#define ASSERT_TRUE(cond) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond); \
        return 1; \
    } \
} while (0)

static int test_sbox_and_ddt(void) {
    int u_fail = 0, flat4_fail = 0, n4_entries = 0;
    for (int dy = 1; dy < 256; dy++) {
        int c4 = 0, c2 = 0, c0 = 0;
        for (int dx = 1; dx < 256; dx++) {
            uint8_t v = DDT[dx][dy];
            if (v == 4) c4++;
            else if (v == 2) c2++;
            else if (v == 0) c0++;
            else u_fail++;
        }
        if (c4 != 1 || c2 != 126 || c0 != 128) u_fail++;
    }
    for (int dx = 1; dx < 256; dx++) {
        for (int dy = 1; dy < 256; dy++) {
            if (DDT[dx][dy] != 4) continue;
            n4_entries++;
            uint8_t r[4];
            int nr = 0;
            for (int x = 0; x < 256; x++) {
                if ((SBOX[x] ^ SBOX[x ^ dx]) == dy) r[nr++] = (uint8_t)x;
            }
            ASSERT_TRUE(nr == 4);
            /* The 4 roots form an exact 2-dimensional F2-affine flat iff
             * r[0] ^ r[1] ^ r[2] ^ r[3] == 0 and r[1]^r[0] != r[2]^r[0]. */
            uint8_t d1 = (uint8_t)(r[1] ^ r[0]);
            uint8_t d2 = (uint8_t)(r[2] ^ r[0]);
            uint8_t d3 = (uint8_t)(r[3] ^ r[0]);
            if (d3 != (uint8_t)(d1 ^ d2) || d1 == d2) flat4_fail++;
            uint8_t y0 = SBOX[r[0]], y1 = (uint8_t)(SBOX[r[1]] ^ y0), y2 = (uint8_t)(SBOX[r[2]] ^ y0);
            if ((uint8_t)(SBOX[r[3]] ^ y0) != (uint8_t)(y1 ^ y2)) flat4_fail++;
        }
    }
    ASSERT_TRUE(u_fail == 0);
    ASSERT_TRUE(n4_entries == 255);
    ASSERT_TRUE(flat4_fail == 0);
    printf("[PASS] S-box DDT uniformity (1x4, 126x2, 128x0) & 2D affine flatness (255/255 4-DDT)\n");
    return 0;
}

static int test_rref_and_reconstruction(void) {
    const uint8_t H0[16] = {0x94,0xe3,0x92,0x8f,0xed,0x69,0x20,0xde,0x10,0x1c,0xff,0xbb,0x85,0x0b,0xbb,0x33};
    const uint8_t M1[16] = {0x86,0x2e,0xaa,0x82,0x49,0x3a,0x23,0xd9,0x7d,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x2e};
    const uint8_t M2[16] = {0x86,0x2e,0xf8,0x82,0x49,0x2d,0x23,0xd9,0x34,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x1a};

    /* Compute true K3 and Y3 from (H0, M1) */
    uint8_t rks[8][16];
    memcpy(rks[0], H0, 16);
    for (int r = 1; r < 8; r++) {
        uint8_t t[4] = {
            (uint8_t)(SBOX[rks[r-1][13]] ^ RCON[r]), SBOX[rks[r-1][14]],
            SBOX[rks[r-1][15]], SBOX[rks[r-1][12]]
        };
        for (int i = 0; i < 4; i++) {
            rks[r][i]      = (uint8_t)(rks[r-1][i] ^ t[i]);
            rks[r][4 + i]  = (uint8_t)(rks[r-1][4 + i] ^ rks[r][i]);
            rks[r][8 + i]  = (uint8_t)(rks[r-1][8 + i] ^ rks[r][4 + i]);
            rks[r][12 + i] = (uint8_t)(rks[r-1][12 + i] ^ rks[r][8 + i]);
        }
    }
    uint8_t s[16];
    for (int i = 0; i < 16; i++) s[i] = (uint8_t)(M1[i] ^ rks[0][i]);
    uint8_t true_Y3[16];
    for (int r = 0; r < 3; r++) {
        uint8_t y[16], z[16];
        for (int i = 0; i < 16; i++) y[i] = SBOX[s[i]];
        if (r == 2) memcpy(true_Y3, y, 16);
        for (int i = 0; i < 16; i++) z[i] = y[SR[i]];
        apply_mc(z, s);
        for (int i = 0; i < 16; i++) s[i] ^= rks[r + 1][i];
    }
    uint8_t u_true[7] = {
        INV_SBOX[true_Y3[7]], INV_SBOX[true_Y3[9]], INV_SBOX[true_Y3[13]],
        rks[3][12], rks[3][13], rks[3][14], rks[3][15]
    };
    uint8_t nl_true[14];
    memcpy(nl_true, u_true, 7);
    for (int i = 0; i < 7; i++) nl_true[7 + i] = SBOX[u_true[i]];

    LinearizedSystem sys_full, sys_canon, sys_min;
    build_linearized_system(&TOP_TRAILS[0], &sys_full,  false, false);
    build_linearized_system(&TOP_TRAILS[0], &sys_canon, true,  false);
    build_linearized_system(&TOP_TRAILS[0], &sys_min,   false, true);

    RankStats st_full  = rref_analyze(&sys_full);
    RankStats st_canon = rref_analyze(&sys_canon);
    RankStats st_min   = rref_analyze(&sys_min);

    ASSERT_TRUE(st_full.rank_lin == 66 + 15 && st_full.free_col == 1 && st_full.v_swap_kernel);
    ASSERT_TRUE(st_full.n_quot == st_full.rank_quot && st_full.rank_quot == 31 && st_full.eqs_with_t_in_quot == 0);
    ASSERT_TRUE(st_canon.rank_lin == 66 + 15 && st_canon.free_col == 0 && st_canon.n_quot == 31);
    ASSERT_TRUE(st_min.rank_lin == 32 + 15 && st_min.free_col == 0 && st_min.n_quot == 65);

    /* Determine which pair member (M1 or M2) satisfies the canonical gauge p0 = 0 */
    const uint8_t *M_canon = M1;
    {
        uint8_t x2_cur[16];
        for (int i = 0; i < 16; i++) x2_cur[i] = (uint8_t)(M1[i] ^ rks[0][i]);
        uint8_t y[16], z[16];
        for (int i = 0; i < 16; i++) y[i] = SBOX[x2_cur[i]];
        for (int i = 0; i < 16; i++) z[i] = y[SR[i]];
        apply_mc(z, x2_cur);
        for (int i = 0; i < 16; i++) x2_cur[i] ^= rks[1][i];
        if (x2_cur[1] != sys_canon.x0[0][1]) M_canon = M2;
    }

    int sat_full = 0, sat_canon = 0, sat_min = 0;
    int true_bits_full[MAX_LIN] = {0};
    {
        uint8_t y3_c[16];
        memcpy(y3_c, true_Y3, 16);
        if (M_canon == M2) {
            uint8_t cur[16];
            for (int i2 = 0; i2 < 16; i2++) cur[i2] = (uint8_t)(M2[i2] ^ rks[0][i2]);
            for (int rr = 0; rr < 3; rr++) {
                uint8_t y[16], z[16];
                for (int i2 = 0; i2 < 16; i2++) y[i2] = SBOX[cur[i2]];
                if (rr == 2) memcpy(y3_c, y, 16);
                for (int i2 = 0; i2 < 16; i2++) z[i2] = y[SR[i2]];
                apply_mc(z, cur);
                for (int i2 = 0; i2 < 16; i2++) cur[i2] ^= rks[rr + 1][i2];
            }
        }
        int idx = 0;
        for (int r = 0; r < 4; r++) {
            for (int i = 0; i < 16; i++) {
                if (!sys_full.dx[r][i]) continue;
                uint8_t cur[16];
                for (int i2 = 0; i2 < 16; i2++) cur[i2] = (uint8_t)(M1[i2] ^ rks[0][i2]);
                for (int rr = 0; rr <= r; rr++) {
                    uint8_t y[16], z[16];
                    for (int i2 = 0; i2 < 16; i2++) y[i2] = SBOX[cur[i2]];
                    for (int i2 = 0; i2 < 16; i2++) z[i2] = y[SR[i2]];
                    apply_mc(z, cur);
                    for (int i2 = 0; i2 < 16; i2++) cur[i2] ^= rks[rr + 1][i2];
                }
                uint8_t diff = (uint8_t)(cur[i] ^ sys_full.x0[r][i]);
                if (diff == sys_full.dx[r][i] ||
                    (sys_full.is4[r][i] && diff == (uint8_t)(sys_full.dx[r][i] ^ sys_full.u0[r][i])))
                    true_bits_full[idx] = 1;
                idx++;
                if (sys_full.is4[r][i] &&
                    (diff == sys_full.u0[r][i] || diff == (uint8_t)(sys_full.u0[r][i] ^ sys_full.dx[r][i])))
                    true_bits_full[sys_full.c_bit[r][i]] = 1;
            }
        }
        for (int i = 0; i < 32; i++) true_bits_full[35 + 15 + i] = (true_Y3[i / 8] >> (i & 7)) & 1;

        /* Verify exact equation satisfaction on Full (M1), Canonical (p0=0 member), and Naive Minimal */
        for (int e = 0; e < 14; e++) {
            uint8_t vf = sys_full.eqs[e].c, vc = sys_canon.eqs[e].c;
            for (int i = 0; i < sys_full.n_lin; i++) {
                if (true_bits_full[i]) vf ^= sys_full.eqs[e].lin[i];
            }
            for (int i = 0; i < sys_canon.n_lin; i++) {
                int bit_val = 0;
                if (i < 49) {
                    bit_val = true_bits_full[i + 1]; /* p0 fixed to 0: cols 0..33 = p1..p34, cols 34..48 = c0..c14 */
                } else {
                    bit_val = (y3_c[(i - 49) / 8] >> ((i - 49) & 7)) & 1;
                }
                if (bit_val) vc ^= sys_canon.eqs[e].lin[i];
            }
            uint8_t vm = sys_min.eqs[e].c;
            int min_y3_base = sys_min.b4_cnt;
            for (int i = 0; i < sys_min.b4_cnt; i++) {
                if (true_bits_full[35 + i]) vm ^= sys_min.eqs[e].lin[i];
            }
            for (int i = 0; i < 32; i++) {
                if ((true_Y3[i / 8] >> (i & 7)) & 1) vm ^= sys_min.eqs[e].lin[min_y3_base + i];
            }
            for (int j = 0; j < 14; j++) {
                vf ^= GMUL[sys_full.eqs[e].nl[j]][nl_true[j]];
                vc ^= GMUL[sys_canon.eqs[e].nl[j]][nl_true[j]];
                vm ^= GMUL[sys_min.eqs[e].nl[j]][nl_true[j]];
            }
            if (vf == 0) sat_full += 8;
            if (vc == 0) sat_canon += 8;
            if (vm == 0) sat_min += 8;
        }
    }
    ASSERT_TRUE(sat_full == 112);
    ASSERT_TRUE(sat_canon == 112);
    ASSERT_TRUE(sat_min < 112);

    /* Verify swapped M2 also satisfies all 112/112 bit equations under Full Mode (t=1) */
    int true_bits_swap[MAX_LIN] = {0};
    uint8_t nl_swap[14] = {0};
    {
        uint8_t cur2[16], y3_m2[16];
        for (int i2 = 0; i2 < 16; i2++) cur2[i2] = (uint8_t)(M2[i2] ^ rks[0][i2]);
        for (int rr = 0; rr < 3; rr++) {
            uint8_t y[16], z[16];
            for (int i2 = 0; i2 < 16; i2++) y[i2] = SBOX[cur2[i2]];
            if (rr == 2) {
                memcpy(y3_m2, y, 16);
                nl_swap[0] = cur2[7]; nl_swap[1] = cur2[9]; nl_swap[2] = cur2[13];
                memcpy(nl_swap + 3, rks[3] + 12, 4);
                for (int k = 0; k < 7; k++) nl_swap[7 + k] = SBOX[nl_swap[k]];
            }
            for (int i2 = 0; i2 < 16; i2++) z[i2] = y[SR[i2]];
            apply_mc(z, cur2);
            for (int i2 = 0; i2 < 16; i2++) cur2[i2] ^= rks[rr + 1][i2];
        }
        int idx = 0;
        for (int r = 0; r < 4; r++) {
            for (int i = 0; i < 16; i++) {
                if (!sys_full.dx[r][i]) continue;
                uint8_t cur[16];
                for (int i2 = 0; i2 < 16; i2++) cur[i2] = (uint8_t)(M2[i2] ^ rks[0][i2]);
                for (int rr = 0; rr <= r; rr++) {
                    uint8_t y[16], z[16];
                    for (int i2 = 0; i2 < 16; i2++) y[i2] = SBOX[cur[i2]];
                    for (int i2 = 0; i2 < 16; i2++) z[i2] = y[SR[i2]];
                    apply_mc(z, cur);
                    for (int i2 = 0; i2 < 16; i2++) cur[i2] ^= rks[rr + 1][i2];
                }
                uint8_t diff = (uint8_t)(cur[i] ^ sys_full.x0[r][i]);
                if (diff == sys_full.dx[r][i] ||
                    (sys_full.is4[r][i] && diff == (uint8_t)(sys_full.dx[r][i] ^ sys_full.u0[r][i])))
                    true_bits_swap[idx] = 1;
                idx++;
                if (sys_full.is4[r][i] &&
                    (diff == sys_full.u0[r][i] || diff == (uint8_t)(sys_full.u0[r][i] ^ sys_full.dx[r][i])))
                    true_bits_swap[sys_full.c_bit[r][i]] = 1;
            }
        }
        for (int i = 0; i < 32; i++) true_bits_swap[35 + 15 + i] = (y3_m2[i / 8] >> (i & 7)) & 1;
    }
    int sat_swap = 0;
    for (int e = 0; e < 14; e++) {
        uint8_t vf = sys_full.eqs[e].c;
        for (int i = 0; i < sys_full.n_lin; i++) if (true_bits_swap[i]) vf ^= sys_full.eqs[e].lin[i];
        for (int j = 0; j < 14; j++) vf ^= GMUL[sys_full.eqs[e].nl[j]][nl_swap[j]];
        if (vf == 0) sat_swap += 8;
    }
    ASSERT_TRUE(sat_swap == 112);
    printf("[PASS] 112-bit F2 rank: Full(rank=%d, null=%d v_swap, q=%d, M1=%d/112, M2=%d/112), Canonical(rank=%d, null=%d, SAT=%d/112), Minimal(rank=%d, SAT=%d/112)\n",
           st_full.rank_lin, st_full.free_col, st_full.rank_quot, sat_full, sat_swap,
           st_canon.rank_lin, st_canon.free_col, sat_canon,
           st_min.rank_lin, sat_min);
    return 0;
}

static int test_catalog_and_mc1(void) {
    /* 1. Verify all 49 trails in top_trails.h */
    double sum_log2_pff = 0.0;
    int cnt_b20 = 0, cnt_b19 = 0;
    for (int t = 0; t < NUM_TOP_TRAILS; t++) {
        const concrete_trail_t *tr = &TOP_TRAILS[t];
        uint8_t y[16], z[16], w[16];
        int b4 = 0;
        for (int i = 0; i < 16; i++) y[i] = tr->dy2[i];
        for (int i = 0; i < 16; i++) z[i] = y[SR[i]];
        apply_mc(z, w);
        ASSERT_TRUE(memcmp(w, tr->dx3, 16) == 0);
        for (int i = 0; i < 16; i++) y[i] = tr->dy3[i];
        for (int i = 0; i < 16; i++) z[i] = y[SR[i]];
        apply_mc(z, w);
        ASSERT_TRUE(memcmp(w, tr->dx4, 16) == 0);
        for (int i = 0; i < 16; i++) y[i] = tr->dy4[i];
        for (int i = 0; i < 16; i++) z[i] = y[SR[i]];
        apply_mc(z, w);
        ASSERT_TRUE(memcmp(w, tr->dx5, 16) == 0);
        for (int i = 0; i < 16; i++) y[i] = tr->dy5[i];
        for (int i = 0; i < 16; i++) z[i] = y[SR[i]];
        apply_mc(z, w);
        ASSERT_TRUE(mask16(w) == 0x0100);
        uint8_t dx6 = w[8];

        for (int r = 0; r < 4; r++) {
            const uint8_t *dx = (r==0)?tr->dx2:(r==1)?tr->dx3:(r==2)?tr->dx4:tr->dx5;
            const uint8_t *dy = (r==0)?tr->dy2:(r==1)?tr->dy3:(r==2)?tr->dy4:tr->dy5;
            for (int i = 0; i < 16; i++) {
                if (dx[i]) {
                    ASSERT_TRUE(DDT[dx[i]][dy[i]] == 2 || DDT[dx[i]][dy[i]] == 4);
                    if (DDT[dx[i]][dy[i]] == 4) b4++;
                }
            }
        }
        ASSERT_TRUE(b4 == tr->B4);
        if (t >= 1 && t <= 8) { ASSERT_TRUE(b4 == 20); cnt_b20++; }
        else if (t >= 9) { ASSERT_TRUE(b4 == 19); cnt_b19++; }

        LinearizedSystem sys_f, sys_c;
        build_linearized_system(tr, &sys_f, false, false);
        build_linearized_system(tr, &sys_c, true,  false);
        RankStats stf = rref_analyze(&sys_f);
        RankStats stc = rref_analyze(&sys_c);
        ASSERT_TRUE(stf.rank_lin == 66 + b4 && stf.free_col == 1 && stf.v_swap_kernel && stf.rank_quot == 46 - b4);
        ASSERT_TRUE(stc.rank_lin == 66 + b4 && stc.free_col == 0 && stc.rank_quot == 46 - b4);

        uint8_t z1[16], dy1[16];
        apply_inv_mc(tr->dx2, z1);
        for (int i = 0; i < 16; i++) dy1[SR[i]] = z1[i];
        ASSERT_TRUE(mask16(dy1) == 0x8124);
        const int pos[4] = {2, 5, 8, 15};
        const uint8_t coeff[4] = {1, 1, 2, 3};
        double pff = 0.0;
        for (int u = 1; u < 256; u++) {
            uint8_t p6 = DDT[dx6][u];
            if (!p6) continue;
            double prod = (double)p6 / 256.0;
            for (int k = 0; k < 4; k++) {
                uint8_t c_u = GMUL[coeff[k]][u];
                uint32_t s = 0;
                for (int d = 1; d < 256; d++) s += (uint32_t)DDT[c_u][d] * (uint32_t)DDT[d][dy1[pos[k]]];
                prod *= (double)s / 65536.0;
            }
            pff += prod;
        }
        ASSERT_TRUE(pff > 0.0);
        ASSERT_TRUE(fabs(log2(pff) - tr->p_ff_log2) < 1e-6);
        sum_log2_pff += log2(pff);
    }
    ASSERT_TRUE(NUM_TOP_TRAILS == 49 && cnt_b20 == 8 && cnt_b19 == 40);

    /* 2. Verify Round-6 two-hop reachability on reference witness (derived from TOP_TRAILS[0]):
     *    Since SB6 is bijective, u = dY6[8] is nonzero (1..255). Witness u=0x9c passes 2-hop
     *    reachability while failing naive 1-hop, and all 255/255 nonzero u pass 2-hop. */
    uint8_t z1_ref[16], dy1_full[16];
    apply_inv_mc(TOP_TRAILS[0].dx2, z1_ref);
    for (int i = 0; i < 16; i++) dy1_full[SR[i]] = z1_ref[i];
    const int pos1[4] = {2, 5, 8, 15};
    uint8_t dy1_ref[4];
    for (int k = 0; k < 4; k++) dy1_ref[k] = dy1_full[pos1[k]];
    const uint8_t coeff[4] = {1, 1, 2, 3};
    int twohop_valid = 0;
    bool witness_0x9c_1hop = true, witness_0x9c_2hop = false;
    for (int u = 1; u < 256; u++) {
        bool ok1 = true, ok2 = true;
        for (int k = 0; k < 4; k++) {
            uint8_t cu = GMUL[coeff[k]][u];
            if (DDT[cu][dy1_ref[k]] == 0) ok1 = false;
            bool exists_d = false;
            for (int d = 1; d < 256; d++) {
                if (DDT[cu][d] > 0 && DDT[d][dy1_ref[k]] > 0) { exists_d = true; break; }
            }
            if (!exists_d) ok2 = false;
        }
        if (ok2) twohop_valid++;
        if (u == 0x9c) { witness_0x9c_1hop = ok1; witness_0x9c_2hop = ok2; }
    }
    ASSERT_TRUE(!witness_0x9c_1hop && witness_0x9c_2hop && twohop_valid == 255);

    /* 3. Exhaustive Round-1 MixColumns Column-2 survival proof:
     *    Among the 127 nonzero dC8 with DDT[dC8][dy1_8]>0 and 127 nonzero dC2 with DDT[dC2][dy1_2]>0,
     *    there are 127*127*256 = 4,129,024 (dC8, dC2, RHS2) triples; exactly 65,536 satisfy
     *    14*Y1[8] ^ 13*Y1[2] == RHS2 (zero collisions => exact survival 65,536 / 4,129,024 = 1/63.0039). */
    const uint8_t dy1_8 = dy1_ref[2], dy1_2 = dy1_ref[0];
    uint8_t roots8[4], roots2[4];
    int cnt8 = 0, cnt2 = 0;
    uint64_t ordered_hits = 0, distinct_hits = 0;
    uint8_t seen[256];
    for (int dc8 = 1; dc8 < 256; dc8++) {
        int n8 = 0;
        for (int x = 0; x < 256; x++) {
            uint8_t y = SBOX[x];
            if (SBOX[x ^ dc8] == (uint8_t)(y ^ dy1_8)) roots8[n8++] = y;
        }
        if (!n8) continue;
        cnt8++;
        for (int dc2 = 1; dc2 < 256; dc2++) {
            int n2 = 0;
            for (int x = 0; x < 256; x++) {
                uint8_t y = SBOX[x];
                if (SBOX[x ^ dc2] == (uint8_t)(y ^ dy1_2)) roots2[n2++] = y;
            }
            if (!n2) continue;
            memset(seen, 0, sizeof(seen));
            for (int a = 0; a < n8; a++) {
                uint8_t v8 = GMUL[14][roots8[a]];
                for (int b = 0; b < n2; b++) {
                    uint8_t R = v8 ^ GMUL[13][roots2[b]];
                    ordered_hits++;
                    seen[R] = 1;
                }
            }
            for (int R = 0; R < 256; R++) distinct_hits += seen[R];
        }
    }
    for (int dc2 = 1; dc2 < 256; dc2++) {
        for (int x = 0; x < 256; x++) {
            if (SBOX[x ^ dc2] == (uint8_t)(SBOX[x] ^ dy1_2)) { cnt2++; break; }
        }
    }
    uint64_t total_triples = (uint64_t)cnt8 * (uint64_t)cnt2 * 256ULL;
    ASSERT_TRUE(cnt8 == 127 && cnt2 == 127 && total_triples == 4129024ULL);
    ASSERT_TRUE(ordered_hits == 65536ULL && distinct_hits == 65536ULL);
    double col2_prob = (double)distinct_hits / (double)total_triples;

    printf("[PASS] All 49 trails (1x B4=15, 8x B4=20, 40x B4=19), exact P_out mean=2^%.4f; R6 2-hop=255/255 (u=0x9c 1-hop=0, 2-hop=1)\n",
           sum_log2_pff / NUM_TOP_TRAILS);
    printf("[PASS] Exhaustive MC1 Col-2 survival over 127x127x256 = 4,129,024 triples: 65,536 hits (1/%.4f = 2^%.4f)\n",
           1.0 / col2_prob, log2(col2_prob));
    return 0;
}

int main(void) {
    printf("=========================================================================\n");
    printf("  7-Round Standard FIPS-197 AES-128-MMO SFS — Theory & Catalog Verifier\n");
    printf("=========================================================================\n");
    init_aes();
    if (test_sbox_and_ddt()) return 1;
    if (test_rref_and_reconstruction()) return 1;
    if (test_catalog_and_mc1()) return 1;
    printf("=========================================================================\n");
    printf("  ALL ALGEBRAIC, PROBABILISTIC, AND CATALOG PROOFS PASSED 100%%!\n");
    printf("=========================================================================\n");
    return 0;
}
