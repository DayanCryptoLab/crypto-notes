/*
 * trail_finder.c — High-B4 Concrete Trail Maximizer for 7-round FIPS-197 AES-128-MMO SFS
 *
 * Truncated trail (1-indexed states X1..X7):
 *   X1 = 0x8124  {2, 5, 8, 15}                    -> SR(X1) = 0x050a  cols [2,0,2,0]
 *   X2 = 0x0b0e  {1, 2, 3, 8, 9, 11}              -> SR(X2) = cols [0,2,2,2]
 *   X3 = 0xdd70  {4, 5, 6, 8, 10, 11, 12, 14, 15} -> SR(X3) = cols [3,2,1,3]
 *   X4 = 0xffff  {0..15}                          -> SR(X4) = 0xffff  cols [4,4,4,4]
 *   X5 = 0x2184  {2, 7, 8, 13}                    -> SR(X5) = 0x0f00  cols [0,0,4,0]
 *   X6 = 0x0100  {8}                              -> SR(X6) = 0x0100  cols [0,0,1,0]
 *   X7 = 0x0f00  {8, 9, 10, 11}                   -> SR(X7) = 0x8124 == X1
 *
 * Exact Structural & Algorithmic Leverage:
 *  1. Exhaustive FIPS-197 SB2 catalog over all 65,025 (a,b) x 16,581,375 (u,v,w):
 *       SB2 == 6 is impossible (0 solutions); SB2=5 (5), SB2=4 (894), SB2=3 (106,401).
 *  2. Exact SB5=4 (255), SB5=3 (128,520), and streaming 100% SB5=2 (8,096,760) catalogs.
 *  3. 64-bit Bitset MITM Pre-Screening on (f0=0 || f3=0) across all dY4 simultaneously:
 *       - SB5=4 (255 bits = 4 x uint64_t): screens 27.1M (SB2=3,SB5=4) pairs in ~2 ms.
 *       - SB5=3 (128,520 bits = 2009 x uint64_t = 16 KB L1-resident): screens 114.9M
 *         (SB2=4,SB5=3) pairs in ~1 ms!
 *  4. Independent 4-column exact decomposition of Z3 = SR(Y3) -> X4 = MC(Z3):
 *       - Direct-DDT zero-table kernels for f=0,1 and Col 1 (f1<=1) & Col 2 (127 evals).
 *       - Sparse-DDT (126-entry) table builder for deep level=2,3 exact column solves.
 *       - Adaptive exact upgrade to full Col 1 (15,876 evals) and Col 0/3 level=2,3
 *         (47,628 / 2,000,376 evals) whenever within reach of target B4.
 *  5. Strict independent trail verifier checking all 6 active masks, exact FIPS-197
 *     MC/MC^{-1} across all 4 rounds, all 35 active S-box DDT entries, and exact P_FF.
 *
 * Compile:
 *   cc -std=c11 -O3 -march=native -Wall -Wextra -Werror -pthread -o trail_finder trail_finder.c -lm
 */

#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <assert.h>
#include <pthread.h>
#include <time.h>

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) { fprintf(stderr, "FATAL: out of memory (%zu bytes)\n", n); exit(1); }
    return p;
}

static void *xcalloc(size_t nmemb, size_t sz) {
    void *p = calloc(nmemb ? nmemb : 1, sz ? sz : 1);
    if (!p) { fprintf(stderr, "FATAL: out of memory (%zu x %zu bytes)\n", nmemb, sz); exit(1); }
    return p;
}

#define NUM_THREADS 8
#define MAX_STORED_TRAILS 262144
#define EXPORT_TOP_N 48

/* ===================== FIPS-197 TABLES ===================== */

static const uint8_t FIPS_SBOX[256] = {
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
0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
};

static const uint8_t MC_MAT[4][4] = {
    {0x02, 0x03, 0x01, 0x01},
    {0x01, 0x02, 0x03, 0x01},
    {0x01, 0x01, 0x02, 0x03},
    {0x03, 0x01, 0x01, 0x02}
};
static const uint8_t IMC_MAT[4][4] = {
    {0x0e, 0x0b, 0x0d, 0x09},
    {0x09, 0x0e, 0x0b, 0x0d},
    {0x0d, 0x09, 0x0e, 0x0b},
    {0x0b, 0x0d, 0x09, 0x0e}
};
static const uint8_t RCON[8] = {0, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40};
static const int SR[16]  = {0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11};
static const int ISR[16] = {0,13, 10,  7, 4, 1, 14,11, 8,  5, 2,15, 12, 9, 6,  3};

static const uint16_t MASK_X1 = 0x8124;
static const uint16_t MASK_X2 = 0x0b0e;
static const uint16_t MASK_X3 = 0xdd70;
static const uint16_t MASK_X4 = 0xffff;
static const uint16_t MASK_X5 = 0x2184;
static const uint16_t MASK_X6 = 0x0100;

static const int SB3_IDX[9] = {4, 5, 6, 8, 10, 11, 12, 14, 15};
static const int SB5_IDX[4] = {2, 7, 8, 13};

static uint8_t GF_EXP[512], GF_LOG[256];
static uint8_t DDT[256][256];
static uint8_t DDT4_IN[256];
static uint8_t DDT4_OUT[256];
static uint8_t DDT2_OUT[256][126];
static uint8_t DDT2_OUT_CNT[256];
static uint8_t DDT2_IN[256][126];
static uint8_t DDT2_IN_CNT[256];

static uint32_t MC3_T[4][256];
static uint32_t IMC4_T[4][256];

static uint8_t X2_COL0_BASE[4];
static uint8_t X2_COL2_BASE[4];
static uint8_t X3_COL1_BASE[4];
static uint8_t X3_COL2_BASE[4];
static uint8_t X3_COL3_BASE[4];

typedef struct {
    uint64_t sb2_ddt_ops;
    uint64_t pair_screened;
    uint64_t pair_survived;
    uint64_t col_evals;
    uint64_t ddt_lookups;
    uint64_t full_dy3_runs;
} op_stats_t;

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
static inline uint8_t gmul(uint8_t a, uint8_t b) {
    return (!a || !b) ? 0 : GF_EXP[GF_LOG[a] + GF_LOG[b]];
}

static void mc_col_ref(const uint8_t z[4], uint8_t x[4]) {
    for (int r = 0; r < 4; r++) {
        uint8_t v = 0;
        for (int k = 0; k < 4; k++) v ^= gmul(MC_MAT[r][k], z[k]);
        x[r] = v;
    }
}
static void imc_col_ref(const uint8_t x[4], uint8_t z[4]) {
    for (int r = 0; r < 4; r++) {
        uint8_t v = 0;
        for (int k = 0; k < 4; k++) v ^= gmul(IMC_MAT[r][k], x[k]);
        z[r] = v;
    }
}
static inline uint32_t pack4(uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
    return (uint32_t)a | ((uint32_t)b << 8) | ((uint32_t)c << 16) | ((uint32_t)d << 24);
}

static void init_aes(void) {
    int x = 1;
    for (int i = 0; i < 255; i++) {
        GF_EXP[i] = GF_EXP[i + 255] = (uint8_t)x;
        GF_LOG[x] = (uint8_t)i;
        uint8_t x2 = (uint8_t)((x << 1) ^ ((x & 0x80) ? 0x1B : 0));
        x = x2 ^ x;
    }
    GF_EXP[510] = GF_EXP[0];
    if (x != 1) { fprintf(stderr, "GF init failed\n"); exit(1); }

    memset(DDT, 0, sizeof(DDT));
    for (int a = 0; a < 256; a++)
        for (int dx = 0; dx < 256; dx++)
            DDT[dx][FIPS_SBOX[a] ^ FIPS_SBOX[a ^ dx]]++;

    memset(DDT2_OUT_CNT, 0, sizeof(DDT2_OUT_CNT));
    memset(DDT2_IN_CNT, 0, sizeof(DDT2_IN_CNT));
    for (int dx = 1; dx < 256; dx++) {
        for (int dy = 1; dy < 256; dy++) {
            if (DDT[dx][dy] == 4) DDT4_OUT[dx] = (uint8_t)dy;
            else if (DDT[dx][dy] == 2) DDT2_OUT[dx][DDT2_OUT_CNT[dx]++] = (uint8_t)dy;
        }
        assert(DDT2_OUT_CNT[dx] == 126);
    }
    for (int dy = 1; dy < 256; dy++) {
        for (int dx = 1; dx < 256; dx++) {
            if (DDT[dx][dy] == 4) DDT4_IN[dy] = (uint8_t)dx;
            else if (DDT[dx][dy] == 2) DDT2_IN[dy][DDT2_IN_CNT[dy]++] = (uint8_t)dx;
        }
        assert(DDT2_IN_CNT[dy] == 126);
    }

    for (int v = 0; v < 256; v++) {
        for (int k = 0; k < 4; k++) {
            uint8_t c3[4], c4i[4];
            for (int r = 0; r < 4; r++) {
                c3[r]  = gmul(MC_MAT[r][k], (uint8_t)v);
                c4i[r] = gmul(IMC_MAT[r][k], (uint8_t)v);
            }
            MC3_T[k][v]  = pack4(c3[0], c3[1], c3[2], c3[3]);
            IMC4_T[k][v] = pack4(c4i[0], c4i[1], c4i[2], c4i[3]);
        }
    }

    uint8_t z1_0[4] = {0, 1, 0, 3}, z1_2[4] = {2, 0, 1, 0};
    mc_col_ref(z1_0, X2_COL0_BASE);
    mc_col_ref(z1_2, X2_COL2_BASE);
    uint8_t z2_1[4] = {0, 2, 0, 1}, z2_2[4] = {3, 0, 1, 0}, z2_3[4] = {0, 1, 0, 2};
    mc_col_ref(z2_1, X3_COL1_BASE);
    mc_col_ref(z2_2, X3_COL2_BASE);
    mc_col_ref(z2_3, X3_COL3_BASE);
}

/* ===================== TRAIL STRUCT & INDEPENDENT VALIDATOR ===================== */

typedef struct {
    char name[32];
    int B4;
    int b2, b3, b4, b5;
    double p_ff_log2;
    uint8_t dx6_8;
    uint8_t u, v, w;
    uint8_t dx2[16], dy2[16], dx3[16], dy3[16], dx4[16], dy4[16], dx5[16], dy5[16];
} trail_rec_t;

static double compute_p_ff_log2(const uint8_t dx2[16], uint16_t *out_dy1_mask) {
    uint8_t dz1[16], dy1[16];
    for (int c = 0; c < 4; c++) imc_col_ref(dx2 + 4 * c, dz1 + 4 * c);
    for (int i = 0; i < 16; i++) dy1[i] = dz1[ISR[i]];
    uint16_t ym = 0;
    for (int i = 0; i < 16; i++) if (dy1[i]) ym |= (1u << i);
    if (out_dy1_mask) *out_dy1_mask = ym;
    double lp = 0.0;
    for (int i = 0; i < 16; i++) {
        if (dy1[i]) {
            uint64_t unord = 0;
            for (int dx = 1; dx < 256; dx++) unord += (DDT[dx][dy1[i]] / 2);
            lp += log2((double)unord / 32640.0);
        }
    }
    return lp;
}

static int verify_trail_strict(const trail_rec_t *tr, int verbose) {
    uint16_t m_x2=0, m_y2=0, m_x3=0, m_y3=0, m_x4=0, m_y4=0, m_x5=0, m_y5=0;
    for (int i = 0; i < 16; i++) {
        if (tr->dx2[i]) m_x2 |= (1u << i);
        if (tr->dy2[i]) m_y2 |= (1u << i);
        if (tr->dx3[i]) m_x3 |= (1u << i);
        if (tr->dy3[i]) m_y3 |= (1u << i);
        if (tr->dx4[i]) m_x4 |= (1u << i);
        if (tr->dy4[i]) m_y4 |= (1u << i);
        if (tr->dx5[i]) m_x5 |= (1u << i);
        if (tr->dy5[i]) m_y5 |= (1u << i);
    }
    if (m_x2 != MASK_X2 || m_x3 != MASK_X3 || m_x4 != MASK_X4 || m_x5 != MASK_X5) {
        if (verbose) fprintf(stderr, "MASK FAIL: X2=%04x X3=%04x X4=%04x X5=%04x\n", m_x2, m_x3, m_x4, m_x5);
        return 0;
    }
    if ((m_y3 & ~MASK_X3) || (m_y3 & 0x2209)) { /* SR rows {0,7,5,9} -> Y3 bytes {0,3,9,13} = 0x2209 */
        if (verbose) fprintf(stderr, "Y3 MASK FAIL: Y3=%04x\n", m_y3);
        return 0;
    }
    /* Check Y1 mask via MC1^{-1}(dx2) */
    uint8_t dz1[16], dx1[16];
    for (int c = 0; c < 4; c++) imc_col_ref(tr->dx2 + 4 * c, dz1 + 4 * c);
    for (int i = 0; i < 16; i++) dx1[i] = dz1[ISR[i]];
    uint16_t m_x1 = 0;
    for (int i = 0; i < 16; i++) if (dx1[i]) m_x1 |= (1u << i);
    if (m_x1 != MASK_X1) {
        if (verbose) fprintf(stderr, "X1 MASK FAIL: got %04x expected %04x\n", m_x1, MASK_X1);
        return 0;
    }
    /* Check MC2, MC3, MC4, MC5 */
    uint8_t dz2[16], dx3_c[16], dz4[16], dx5_c[16], dz5[16], dx6_c[16], dx7_c[16];
    for (int i = 0; i < 16; i++) { dz2[i] = tr->dy2[SR[i]]; dz4[i] = tr->dy4[SR[i]]; }
    for (int c = 0; c < 4; c++) {
        if (c == 0) { if (dz2[0] || dz2[1] || dz2[2] || dz2[3]) { fprintf(stderr, "DZ2_C0 FAIL\n"); return 0; } }
        else if (c == 2) { if (!dz2[8] || dz2[9] || !dz2[10] || dz2[11]) { fprintf(stderr, "DZ2_C2 FAIL\n"); return 0; } }
        else { if (dz2[4*c] || !dz2[4*c+1] || dz2[4*c+2] || !dz2[4*c+3]) { fprintf(stderr, "DZ2_C13 FAIL c=%d\n", c); return 0; } }
    }
    for (int c = 0; c < 4; c++) mc_col_ref(dz2 + 4 * c, dx3_c + 4 * c);
    if (memcmp(dx3_c, tr->dx3, 16) != 0) { if (verbose) fprintf(stderr, "MC2 FAIL\n"); return 0; }

    uint8_t dz3[16], dx4_c[16];
    for (int i = 0; i < 16; i++) dz3[i] = tr->dy3[SR[i]];
    for (int c = 0; c < 4; c++) mc_col_ref(dz3 + 4 * c, dx4_c + 4 * c);
    if (memcmp(dx4_c, tr->dx4, 16) != 0) { if (verbose) fprintf(stderr, "MC3 FAIL\n"); return 0; }

    for (int c = 0; c < 4; c++) mc_col_ref(dz4 + 4 * c, dx5_c + 4 * c);
    if (memcmp(dx5_c, tr->dx5, 16) != 0) {
        if (verbose) {
            fprintf(stderr, "MC4 FAIL d=%02x sb5=%d\n  dx5_c:", tr->dx6_8, tr->b5);
            for (int i = 0; i < 16; i++) fprintf(stderr, " %02x", dx5_c[i]);
            fprintf(stderr, "\n  dx5_t:");
            for (int i = 0; i < 16; i++) fprintf(stderr, " %02x", tr->dx5[i]);
            fprintf(stderr, "\n");
        }
        return 0;
    }

    for (int i = 0; i < 16; i++) dz5[i] = tr->dy5[SR[i]];
    for (int c = 0; c < 4; c++) {
        if (c == 2) {
            if (!dz5[8] || !dz5[9] || !dz5[10] || !dz5[11]) { fprintf(stderr, "DZ5_C2 FAIL\n"); return 0; }
        } else {
            if (dz5[4*c] || dz5[4*c+1] || dz5[4*c+2] || dz5[4*c+3]) { fprintf(stderr, "DZ5_C013 FAIL c=%d\n", c); return 0; }
        }
    }
    for (int c = 0; c < 4; c++) mc_col_ref(dz5 + 4 * c, dx6_c + 4 * c);
    uint16_t m_x6 = 0;
    for (int i = 0; i < 16; i++) if (dx6_c[i]) m_x6 |= (1u << i);
    if (m_x6 != MASK_X6) { if (verbose) fprintf(stderr, "MC5/X6 FAIL: %04x\n", m_x6); return 0; }

    /* Check R6 -> X7 = MC([0, 5*y, 0, 0]) in col 2 -> mask X7 = 0x0f00, SR(X7) = 0x8124 == X1 */
    uint8_t dy6 = DDT4_OUT[dx6_c[8]];
    uint8_t z6_col2[4] = {0, gmul(5, dy6), 0, 0};
    uint8_t x7_col2[4];
    mc_col_ref(z6_col2, x7_col2);
    memset(dx7_c, 0, 16);
    memcpy(dx7_c + 8, x7_col2, 4);
    uint16_t m_x7 = 0, m_z7 = 0;
    for (int i = 0; i < 16; i++) { if (dx7_c[i]) m_x7 |= (1u << i); if (dx7_c[SR[i]]) m_z7 |= (1u << i); }
    if (m_x7 != 0x0f00 || m_z7 != MASK_X1) { if (verbose) fprintf(stderr, "MC6/X7 FAIL: %04x\n", m_x7); return 0; }

    /* Check all 35 active S-box DDT entries & count exact B4 */
    int b[5] = {0};
    (void)m_y2; (void)m_y4; (void)m_y5;
    const uint8_t *px[4] = {tr->dx2, tr->dx3, tr->dx4, tr->dx5};
    const uint8_t *py[4] = {tr->dy2, tr->dy3, tr->dy4, tr->dy5};
    for (int r = 0; r < 4; r++) {
        for (int i = 0; i < 16; i++) {
            if (px[r][i]) {
                uint8_t d = DDT[px[r][i]][py[r][i]];
                if (d != 2 && d != 4) {
                    if (verbose) fprintf(stderr, "DDT FAIL at SB%d[%d]: %02x->%02x (DDT=%d)\n",
                                         r + 2, i, px[r][i], py[r][i], d);
                    return 0;
                }
                if (d == 4) b[r]++;
            } else if (py[r][i] != 0) {
                if (verbose) fprintf(stderr, "INACTIVE DY FAIL at SB%d[%d]\n", r + 2, i);
                return 0;
            }
        }
    }
    if (b[0] != tr->b2 || b[1] != tr->b3 || b[2] != tr->b4 || b[3] != tr->b5 ||
        b[0]+b[1]+b[2]+b[3] != tr->B4) {
        if (verbose) fprintf(stderr, "B4 COUNT MISMATCH\n");
        return 0;
    }
    /* Verify exact P_FF */
    double pff = compute_p_ff_log2(tr->dx2, NULL);
    if (fabs(pff - tr->p_ff_log2) > 1e-6) {
        if (verbose) fprintf(stderr, "P_FF MISMATCH\n");
        return 0;
    }
    return 1;
}

static void extract_witness(trail_rec_t *out) {
    const uint8_t H0[16] = {0x94,0xe3,0x92,0x8f,0xed,0x69,0x20,0xde,0x10,0x1c,0xff,0xbb,0x85,0x0b,0xbb,0x33};
    const uint8_t M[2][16] = {
        {0x86,0x2e,0xaa,0x82,0x49,0x3a,0x23,0xd9,0x7d,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x2e},
        {0x86,0x2e,0xf8,0x82,0x49,0x2d,0x23,0xd9,0x34,0x09,0x6f,0x1a,0x2a,0x19,0x52,0x1a}
    };
    uint8_t xs[2][8][16], ys[2][7][16];
    for (int m = 0; m < 2; m++) {
        uint8_t rk[16], s[16];
        memcpy(rk, H0, 16);
        for (int i = 0; i < 16; i++) s[i] = M[m][i] ^ rk[i];
        memcpy(xs[m][0], s, 16);
        for (int r = 1; r <= 7; r++) {
            uint8_t nrk[16];
            nrk[0] = rk[0] ^ FIPS_SBOX[rk[13]] ^ RCON[r];
            nrk[1] = rk[1] ^ FIPS_SBOX[rk[14]];
            nrk[2] = rk[2] ^ FIPS_SBOX[rk[15]];
            nrk[3] = rk[3] ^ FIPS_SBOX[rk[12]];
            for (int j = 4; j < 16; j++) nrk[j] = nrk[j - 4] ^ rk[j];
            memcpy(rk, nrk, 16);
            uint8_t y[16], z[16];
            for (int i = 0; i < 16; i++) y[i] = FIPS_SBOX[s[i]];
            memcpy(ys[m][r - 1], y, 16);
            for (int i = 0; i < 16; i++) z[i] = y[SR[i]];
            if (r < 7) {
                for (int c = 0; c < 4; c++) mc_col_ref(z + 4 * c, s + 4 * c);
                for (int i = 0; i < 16; i++) s[i] ^= rk[i];
            } else {
                for (int i = 0; i < 16; i++) s[i] = z[i] ^ rk[i];
            }
            memcpy(xs[m][r], s, 16);
        }
    }
    memset(out, 0, sizeof(*out));
    strcpy(out->name, "witness_B15");
    for (int i = 0; i < 16; i++) {
        out->dx2[i] = xs[0][1][i] ^ xs[1][1][i];
        out->dy2[i] = ys[0][1][i] ^ ys[1][1][i];
        out->dx3[i] = xs[0][2][i] ^ xs[1][2][i];
        out->dy3[i] = ys[0][2][i] ^ ys[1][2][i];
        out->dx4[i] = xs[0][3][i] ^ xs[1][3][i];
        out->dy4[i] = ys[0][3][i] ^ ys[1][3][i];
        out->dx5[i] = xs[0][4][i] ^ xs[1][4][i];
        out->dy5[i] = ys[0][4][i] ^ ys[1][4][i];
        if (i == 8) out->dx6_8 = xs[0][5][8] ^ xs[1][5][8];
    }
    int b[4] = {0};
    const uint8_t *px[4] = {out->dx2, out->dx3, out->dx4, out->dx5};
    const uint8_t *py[4] = {out->dy2, out->dy3, out->dy4, out->dy5};
    for (int r = 0; r < 4; r++)
        for (int i = 0; i < 16; i++)
            if (px[r][i] && DDT[px[r][i]][py[r][i]] == 4) b[r]++;
    out->b2 = b[0]; out->b3 = b[1]; out->b4 = b[2]; out->b5 = b[3];
    out->B4 = b[0] + b[1] + b[2] + b[3];
    out->p_ff_log2 = compute_p_ff_log2(out->dx2, NULL);
    out->u = out->dy2[3]; out->v = out->dy2[2]; out->w = out->dy2[1];
    assert(verify_trail_strict(out, 1));
    assert(out->B4 == 15 && out->b2 == 3 && out->b3 == 5 && out->b4 == 3 && out->b5 == 4);
}

/* ===================== EXACT FIPS-197 SB2 & SB5 CATALOGS + BITSETS ===================== */

typedef struct {
    uint8_t u, v, w;
    uint8_t sb2;
    uint8_t a, b;
    uint8_t dx3[16];
    uint8_t dy3_4[16];
    uint32_t w0_f0;
    uint32_t w3_f0;
} dx3_entry_t;

typedef struct {
    uint8_t dx6_8;
    uint8_t sb5;
    uint8_t dx5[16];
    uint8_t dy5[16];
    uint8_t dy4[16];
} dy4_entry_t;

static dx3_entry_t *g_dx3_by_sb2[6];
static int g_dx3_cnt[6];

static dy4_entry_t *g_dy4_sb5_4;
static dy4_entry_t *g_dy4_sb5_3;
static int g_dy4_cnt_4, g_dy4_cnt_3;

/* Precomputed base Z4 for SB5=4/3/2 so streaming & lookup take minimal XORs! */
static uint32_t g_sb5_4_dz4[256][4];
static uint32_t g_sb5_drop_imc[256][4][4];    /* [d][drop][col] IMC_MAT[r][rdrop]*dx5_drop */
static uint8_t  g_sb5_2_vals[256][4][126];    /* [d][drop][0..125] valid 2-DDT dx5 */

static void build_dx3_catalog(op_stats_t *ops) {
    uint8_t *max_sb2_uvw = xcalloc(256 * 256 * 256, 1);
    uint8_t *best_a_uvw  = xcalloc(256 * 256 * 256, 1);
    uint8_t *best_b_uvw  = xcalloc(256 * 256 * 256, 1);

    uint64_t ddt_ops = 0;
    for (int a = 1; a < 256; a++) {
        uint8_t x1 = gmul(X2_COL0_BASE[1], (uint8_t)a);
        uint8_t x2 = gmul(X2_COL0_BASE[2], (uint8_t)a);
        uint8_t x3 = gmul(X2_COL0_BASE[3], (uint8_t)a);
        for (int b = 1; b < 256; b++) {
            uint8_t x8  = gmul(X2_COL2_BASE[0], (uint8_t)b);
            uint8_t x9  = gmul(X2_COL2_BASE[1], (uint8_t)b);
            uint8_t x11 = gmul(X2_COL2_BASE[3], (uint8_t)b);
            uint8_t ul[256], vl[256], wl[256], us[256], vs[256], ws[256];
            int n3 = 0, n2 = 0, n1 = 0;
            for (int y = 1; y < 256; y++) {
                ddt_ops += 6;
                if (DDT[x3][y] && DDT[x9][gmul(2, y)]) {
                    us[n3] = (uint8_t)((DDT[x3][y] == 4) + (DDT[x9][gmul(2, y)] == 4));
                    ul[n3++] = (uint8_t)y;
                }
                if (DDT[x2][y] && DDT[x8][gmul(3, y)]) {
                    vs[n2] = (uint8_t)((DDT[x2][y] == 4) + (DDT[x8][gmul(3, y)] == 4));
                    vl[n2++] = (uint8_t)y;
                }
                if (DDT[x1][y] && DDT[x11][gmul(2, y)]) {
                    ws[n1] = (uint8_t)((DDT[x1][y] == 4) + (DDT[x11][gmul(2, y)] == 4));
                    wl[n1++] = (uint8_t)y;
                }
            }
            if (!n3 || !n2 || !n1) continue;
            for (int i = 0; i < n3; i++) {
                int u = ul[i], u16 = u << 16;
                for (int j = 0; j < n2; j++) {
                    int v = vl[j], uv16 = u16 | (v << 8);
                    uint8_t suv = us[i] + vs[j];
                    for (int k = 0; k < n1; k++) {
                        int s = suv + ws[k];
                        if (s >= 2) {
                            int idx = uv16 | wl[k];
                            if ((uint8_t)(s + 1) > max_sb2_uvw[idx]) {
                                max_sb2_uvw[idx] = (uint8_t)(s + 1);
                                best_a_uvw[idx] = (uint8_t)a;
                                best_b_uvw[idx] = (uint8_t)b;
                            }
                        }
                    }
                }
            }
        }
    }
    ops->sb2_ddt_ops += ddt_ops;

    for (int s = 2; s <= 5; s++) {
        int cnt = 0;
        for (int idx = 0; idx < 256 * 256 * 256; idx++) if (max_sb2_uvw[idx] == s + 1) cnt++;
        g_dx3_by_sb2[s] = xmalloc(sizeof(dx3_entry_t) * (size_t)cnt);
        g_dx3_cnt[s] = cnt;
        int pos = 0;
        for (int u = 1; u < 256; u++)
            for (int v = 1; v < 256; v++)
                for (int w = 1; w < 256; w++) {
                    int idx = (u << 16) | (v << 8) | w;
                    if (max_sb2_uvw[idx] != s + 1) continue;
                    dx3_entry_t *e = &g_dx3_by_sb2[s][pos++];
                    memset(e, 0, sizeof(*e));
                    e->u = (uint8_t)u; e->v = (uint8_t)v; e->w = (uint8_t)w;
                    e->sb2 = (uint8_t)s;
                    e->a = best_a_uvw[idx]; e->b = best_b_uvw[idx];
                    for (int r = 0; r < 4; r++) {
                        e->dx3[4 + r]  = gmul((uint8_t)u, X3_COL1_BASE[r]);
                        e->dx3[8 + r]  = gmul((uint8_t)v, X3_COL2_BASE[r]);
                        e->dx3[12 + r] = gmul((uint8_t)w, X3_COL3_BASE[r]);
                    }
                    for (int k = 0; k < 9; k++) {
                        int bi = SB3_IDX[k];
                        e->dy3_4[bi] = DDT4_OUT[e->dx3[bi]];
                    }
                    e->w0_f0 = MC3_T[1][e->dy3_4[5]] ^ MC3_T[2][e->dy3_4[10]] ^ MC3_T[3][e->dy3_4[15]];
                    e->w3_f0 = MC3_T[0][e->dy3_4[12]] ^ MC3_T[2][e->dy3_4[6]] ^ MC3_T[3][e->dy3_4[11]];
                }
        assert(pos == cnt);
        printf("Catalog SB2=%d: %7d distinct dX3=(u,v,w) tuples\n", s, cnt);
    }
    free(max_sb2_uvw); free(best_a_uvw); free(best_b_uvw);
}

static void build_dy4_catalog(void) {
    /* SB5 == 4: 255 entries */
    g_dy4_sb5_4 = xmalloc(sizeof(dy4_entry_t) * 255);
    g_dy4_cnt_4 = 255;

    for (int d = 1; d < 256; d++) {
        dy4_entry_t *e = &g_dy4_sb5_4[d - 1];
        memset(e, 0, sizeof(*e));
        e->dx6_8 = (uint8_t)d; e->sb5 = 4;
        uint8_t z5c2[4] = {gmul(0x0e, d), gmul(0x09, d), gmul(0x0d, d), gmul(0x0b, d)};
        for (int r = 0; r < 4; r++) e->dy5[SR[8 + r]] = z5c2[r];
        for (int k = 0; k < 4; k++) {
            int bi = SB5_IDX[k];
            e->dx5[bi] = DDT4_IN[e->dy5[bi]];
            g_sb5_drop_imc[d][k][bi >> 2] = IMC4_T[bi & 3][e->dx5[bi]];
            memcpy(g_sb5_2_vals[d][k], DDT2_IN[e->dy5[bi]], 126);
        }
        for (int c = 0; c < 4; c++)
            g_sb5_4_dz4[d][c] = g_sb5_drop_imc[d][0][c] ^ g_sb5_drop_imc[d][1][c] ^
                                g_sb5_drop_imc[d][2][c] ^ g_sb5_drop_imc[d][3][c];
        for (int i = 0; i < 16; i++)
            e->dy4[SR[i]] = (uint8_t)((g_sb5_4_dz4[d][i >> 2] >> ((i & 3) * 8)) & 0xFF);
    }

    /* SB5 == 3: 128,520 exact immutable entries ordered by (d, drop, t) */
    g_dy4_cnt_3 = 255 * 4 * 126;
    g_dy4_sb5_3 = xmalloc(sizeof(dy4_entry_t) * (size_t)g_dy4_cnt_3);
    int p3 = 0;
    for (int d = 1; d < 256; d++) {
        uint8_t dy5[16] = {0}, dx5_base[16] = {0};
        uint8_t z5c2[4] = {gmul(0x0e, d), gmul(0x09, d), gmul(0x0d, d), gmul(0x0b, d)};
        for (int r = 0; r < 4; r++) dy5[SR[8 + r]] = z5c2[r];
        for (int k = 0; k < 4; k++) dx5_base[SB5_IDX[k]] = DDT4_IN[dy5[SB5_IDX[k]]];
        for (int drop = 0; drop < 4; drop++) {
            const uint32_t *dz_base = g_sb5_4_dz4[d];
            const uint32_t *dz_drop = g_sb5_drop_imc[d][drop];
            int bdrop = SB5_IDX[drop], cdrop = bdrop >> 2, rdrop = bdrop & 3;
            for (int t = 0; t < 126; t++) {
                uint8_t v = g_sb5_2_vals[d][drop][t];
                dy4_entry_t *e = &g_dy4_sb5_3[p3];
                memset(e, 0, sizeof(*e));
                e->dx6_8 = (uint8_t)d; e->sb5 = 3;
                memcpy(e->dy5, dy5, 16);
                memcpy(e->dx5, dx5_base, 16);
                e->dx5[bdrop] = v;
                uint32_t delta = IMC4_T[rdrop][v] ^ dz_drop[cdrop];
                for (int c = 0; c < 4; c++) {
                    uint32_t w = (c == cdrop) ? (dz_base[c] ^ delta) : dz_base[c];
                    for (int r = 0; r < 4; r++)
                        e->dy4[SR[4 * c + r]] = (uint8_t)((w >> (r * 8)) & 0xFF);
                }
                p3++;
            }
        }
    }
    assert(p3 == g_dy4_cnt_3);
    printf("Catalogs built: SB5=4 (%d) | SB5=3 (%d) | SB5=2 (streaming 8,096,760)\n",
           g_dy4_cnt_4, g_dy4_cnt_3);
}

/* ===================== COLUMN-PACKED Z3 -> X4 KERNELS ===================== */

typedef struct {
    uint8_t y0, y1, y2;
    uint8_t sb3;
    uint8_t sb4;
    uint8_t tot;
} col_cand_t;

typedef struct {
    trail_rec_t *buf;
    int count;
    int cap;
    int best_B4;
    op_stats_t ops;
} local_result_t;

static inline int eval_col4_ddt(uint32_t w, uint8_t d0, uint8_t d1, uint8_t d2, uint8_t d3) {
    uint8_t v0 = DDT[w & 0xFF][d0];
    if (!v0) return -1;
    uint8_t v1 = DDT[(w >> 8) & 0xFF][d1];
    if (!v1) return -1;
    uint8_t v2 = DDT[(w >> 16) & 0xFF][d2];
    if (!v2) return -1;
    uint8_t v3 = DDT[w >> 24][d3];
    if (!v3) return -1;
    return (v0 == 4) + (v1 == 4) + (v2 == 4) + (v3 == 4);
}

static inline int eval_col4_tbl(uint32_t w, const int8_t sc0[256], const int8_t sc1[256],
                                const int8_t sc2[256], const int8_t sc3[256]) {
    int r0 = sc0[w & 0xFF];
    int r1 = sc1[(w >> 8) & 0xFF];
    int r2 = sc2[(w >> 16) & 0xFF];
    int r3 = sc3[w >> 24];
    if ((r0 | r1 | r2 | r3) >= 0) return r0 + r1 + r2 + r3;
    return -1;
}

/* Sparse-DDT table builder: only 127 writes/row instead of 255 lookups/row */
static inline void init_col_sc_fast(const uint8_t dy4_col[4], int8_t ct[4][256]) {
    for (int r = 0; r < 4; r++) {
        memset(ct[r], -1, 256);
        uint8_t dy = dy4_col[r];
        ct[r][DDT4_IN[dy]] = 1;
        const uint8_t *d2 = DDT2_IN[dy];
        for (int i = 0; i < 126; i++) ct[r][d2[i]] = 0;
    }
}

static void fill_trail_from_parts(trail_rec_t *tr, const dx3_entry_t *xe, const dy4_entry_t *ye,
                                  const uint8_t dy3[16]) {
    memset(tr, 0, sizeof(*tr));
    tr->dx6_8 = ye->dx6_8;
    tr->u = xe->u; tr->v = xe->v; tr->w = xe->w;
    uint8_t a = xe->a, b = xe->b;
    for (int r = 1; r < 4; r++) tr->dx2[r] = gmul(a, X2_COL0_BASE[r]);
    tr->dx2[8]  = gmul(b, X2_COL2_BASE[0]);
    tr->dx2[9]  = gmul(b, X2_COL2_BASE[1]);
    tr->dx2[11] = gmul(b, X2_COL2_BASE[3]);
    tr->dy2[1] = xe->w; tr->dy2[2] = xe->v; tr->dy2[3] = xe->u;
    tr->dy2[8] = gmul(3, xe->v); tr->dy2[9] = gmul(2, xe->u); tr->dy2[11] = gmul(2, xe->w);

    memcpy(tr->dx3, xe->dx3, 16);
    memcpy(tr->dy3, dy3, 16);
    for (int c = 0; c < 4; c++) {
        uint32_t z3c = MC3_T[0][dy3[SR[4*c+0]]] ^ MC3_T[1][dy3[SR[4*c+1]]] ^
                       MC3_T[2][dy3[SR[4*c+2]]] ^ MC3_T[3][dy3[SR[4*c+3]]];
        tr->dx4[4*c+0] = (uint8_t)(z3c);
        tr->dx4[4*c+1] = (uint8_t)(z3c >> 8);
        tr->dx4[4*c+2] = (uint8_t)(z3c >> 16);
        tr->dx4[4*c+3] = (uint8_t)(z3c >> 24);
    }
    memcpy(tr->dy4, ye->dy4, 16);
    memcpy(tr->dx5, ye->dx5, 16);
    memcpy(tr->dy5, ye->dy5, 16);

    int b2 = 0, b3 = 0, b4 = 0, b5 = 0;
    for (int i = 0; i < 16; i++) {
        if (tr->dx2[i] && DDT[tr->dx2[i]][tr->dy2[i]] == 4) b2++;
        if (tr->dx3[i] && DDT[tr->dx3[i]][tr->dy3[i]] == 4) b3++;
        if (tr->dx4[i] && DDT[tr->dx4[i]][tr->dy4[i]] == 4) b4++;
        if (tr->dx5[i] && DDT[tr->dx5[i]][tr->dy5[i]] == 4) b5++;
    }
    tr->b2 = b2; tr->b3 = b3; tr->b4 = b4; tr->b5 = b5;
    tr->B4 = b2 + b3 + b4 + b5;
    tr->p_ff_log2 = compute_p_ff_log2(tr->dx2, NULL);
}

static void emit_trail(local_result_t *lr, const dx3_entry_t *xe, const dy4_entry_t *ye,
                       const uint8_t dy3[16], int min_keep_B4) {
    trail_rec_t tr;
    fill_trail_from_parts(&tr, xe, ye, dy3);
    if (tr.B4 < min_keep_B4) return;
    if (tr.B4 > lr->best_B4) lr->best_B4 = tr.B4;
    if (lr->count < lr->cap) {
        lr->buf[lr->count++] = tr;
    } else {
        int wi = -1, wb = tr.B4;
        for (int i = 0; i < lr->count; i++)
            if (lr->buf[i].B4 < wb) { wb = lr->buf[i].B4; wi = i; }
        if (wi >= 0) lr->buf[wi] = tr;
    }
}

/* Direct-DDT Col 2 (only 127 evals, zero table init!) */
static inline int build_col2(const dx3_entry_t *xe, const dy4_entry_t *ye,
                             col_cand_t L2[128], op_stats_t *ops) {
    uint8_t d0 = ye->dy4[8], d1 = ye->dy4[9], d2 = ye->dy4[10], d3 = ye->dy4[11];
    int n = 0;
    uint8_t x8 = xe->dx3[8], y8_4 = xe->dy3_4[8];
    int sb4 = eval_col4_ddt(MC3_T[0][y8_4], d0, d1, d2, d3);
    ops->col_evals++;
    if (sb4 >= 0) L2[n++] = (col_cand_t){y8_4, 0, 0, 1, (uint8_t)sb4, (uint8_t)(1 + sb4)};
    const uint8_t *y2 = DDT2_OUT[x8];
    for (int i = 0; i < 126; i++) {
        uint8_t y8 = y2[i];
        sb4 = eval_col4_ddt(MC3_T[0][y8], d0, d1, d2, d3);
        ops->col_evals++;
        if (sb4 >= 0) L2[n++] = (col_cand_t){y8, 0, 0, 0, (uint8_t)sb4, (uint8_t)sb4};
    }
    return n;
}

/* Fast Col 1: f1 in {0, 1} (253 evals, direct-DDT) -> always fast exact screen for tot1 >= 1!
 * If allow_f2 is nonzero, also runs f1=2 (15,875 evals) with sparse table. */
static int build_col1(const dx3_entry_t *xe, const dy4_entry_t *ye,
                      int allow_f2, col_cand_t L1[2048], op_stats_t *ops) {
    uint8_t d0 = ye->dy4[4], d1 = ye->dy4[5], d2 = ye->dy4[6], d3 = ye->dy4[7];
    int n = 0;
    uint8_t y4_4 = xe->dy3_4[4], y14_4 = xe->dy3_4[14];
    const uint8_t *a2 = DDT2_OUT[xe->dx3[4]], *b2 = DDT2_OUT[xe->dx3[14]];
    uint32_t base4 = MC3_T[0][y4_4], base14 = MC3_T[2][y14_4];

    /* f1 = 0 (SB3=2) */
    {
        int s4 = eval_col4_ddt(base4 ^ base14, d0, d1, d2, d3);
        ops->col_evals++;
        if (s4 >= 0) L1[n++] = (col_cand_t){y4_4, y14_4, 0, 2, (uint8_t)s4, (uint8_t)(2 + s4)};
    }
    /* f1 = 1 (SB3=1) */
    for (int i = 0; i < 126; i++) {
        uint8_t y4 = a2[i];
        int s4 = eval_col4_ddt(base14 ^ MC3_T[0][y4], d0, d1, d2, d3);
        ops->col_evals++;
        if (s4 >= 0) L1[n++] = (col_cand_t){y4, y14_4, 0, 1, (uint8_t)s4, (uint8_t)(1 + s4)};
    }
    for (int j = 0; j < 126; j++) {
        uint8_t y14 = b2[j];
        int s4 = eval_col4_ddt(base4 ^ MC3_T[2][y14], d0, d1, d2, d3);
        ops->col_evals++;
        if (s4 >= 0) L1[n++] = (col_cand_t){y4_4, y14, 0, 1, (uint8_t)s4, (uint8_t)(1 + s4)};
    }
    if (!allow_f2) return n;

    int8_t ct[4][256];
    init_col_sc_fast(ye->dy4 + 4, ct);
    for (int j = 0; j < 126; j++) {
        uint32_t t14 = MC3_T[2][b2[j]];
        for (int i = 0; i < 126; i++) {
            uint8_t y4 = a2[i];
            int s4 = eval_col4_tbl(t14 ^ MC3_T[0][y4], ct[0], ct[1], ct[2], ct[3]);
            ops->col_evals++;
            if (s4 >= 0 && n < 2048) L1[n++] = (col_cand_t){y4, b2[j], 0, 0, (uint8_t)s4, (uint8_t)s4};
        }
    }
    return n;
}

/* Build valid candidates for 3-byte column:
 *   level = 1: f in {0, 1} (379 evals, direct-DDT, ZERO table init! SB3>=2)
 *   level = 2: f in {0, 1, 2} (48,007 evals, sparse-table, SB3>=1)
 *   level = 3: ALL f in {0, 1, 2, 3} (2,048,383 evals, sparse-table, SB3>=0) */
static int build_col3(const int bi[3], const int mk[3], const uint8_t dy4_col[4],
                      const uint8_t dx3[16], const uint8_t dy3_4[16], uint32_t w_f0,
                      int level, int min_keep_tot, col_cand_t *out, int max_out, op_stats_t *ops) {
    uint8_t a4 = dy3_4[bi[0]], b4 = dy3_4[bi[1]], c4 = dy3_4[bi[2]];
    const uint8_t *a2 = DDT2_OUT[dx3[bi[0]]];
    const uint8_t *b2 = DDT2_OUT[dx3[bi[1]]];
    const uint8_t *c2 = DDT2_OUT[dx3[bi[2]]];
    int k0 = mk[0], k1 = mk[1], k2 = mk[2];
    int n = 0;

    uint32_t ma4 = MC3_T[k0][a4], mb4 = MC3_T[k1][b4], mc4 = MC3_T[k2][c4];
    uint32_t ab4 = ma4 ^ mb4, ac4 = ma4 ^ mc4, bc4 = mb4 ^ mc4;

    #define PUSH3(Y0, Y1, Y2, S3, S4) do { \
        if ((S4) >= 0) { \
            int _t = (S3) + (S4); \
            if (_t >= min_keep_tot && n < max_out) \
                out[n++] = (col_cand_t){(Y0), (Y1), (Y2), (S3), (S4), (uint8_t)_t}; \
        } \
    } while (0)

    if (level == 1) {
        /* Ultra-fast zero-init direct-DDT path for screening! */
        uint8_t d0 = dy4_col[0], d1 = dy4_col[1], d2 = dy4_col[2], d3 = dy4_col[3];
        int s4_0 = eval_col4_ddt(w_f0, d0, d1, d2, d3);
        ops->col_evals++;
        PUSH3(a4, b4, c4, 3, s4_0);
        for (int i = 0; i < 126; i++) {
            uint8_t vc = c2[i];
            int s4 = eval_col4_ddt(ab4 ^ MC3_T[k2][vc], d0, d1, d2, d3);
            ops->col_evals++;
            PUSH3(a4, b4, vc, 2, s4);
        }
        for (int i = 0; i < 126; i++) {
            uint8_t vb = b2[i];
            int s4 = eval_col4_ddt(ac4 ^ MC3_T[k1][vb], d0, d1, d2, d3);
            ops->col_evals++;
            PUSH3(a4, vb, c4, 2, s4);
        }
        for (int i = 0; i < 126; i++) {
            uint8_t va = a2[i];
            int s4 = eval_col4_ddt(bc4 ^ MC3_T[k0][va], d0, d1, d2, d3);
            ops->col_evals++;
            PUSH3(va, b4, c4, 2, s4);
        }
        return n;
    }

    int8_t ct[4][256];
    init_col_sc_fast(dy4_col, ct);

    /* f = 0 (SB3 = 3) */
    {
        int s4 = eval_col4_tbl(w_f0, ct[0], ct[1], ct[2], ct[3]);
        ops->col_evals++;
        PUSH3(a4, b4, c4, 3, s4);
    }
    /* f = 1 (SB3 = 2) */
    for (int i = 0; i < 126; i++) {
        uint8_t vc = c2[i];
        int s4 = eval_col4_tbl(ab4 ^ MC3_T[k2][vc], ct[0], ct[1], ct[2], ct[3]);
        ops->col_evals++;
        PUSH3(a4, b4, vc, 2, s4);
    }
    for (int i = 0; i < 126; i++) {
        uint8_t vb = b2[i];
        int s4 = eval_col4_tbl(ac4 ^ MC3_T[k1][vb], ct[0], ct[1], ct[2], ct[3]);
        ops->col_evals++;
        PUSH3(a4, vb, c4, 2, s4);
    }
    for (int i = 0; i < 126; i++) {
        uint8_t va = a2[i];
        int s4 = eval_col4_tbl(bc4 ^ MC3_T[k0][va], ct[0], ct[1], ct[2], ct[3]);
        ops->col_evals++;
        PUSH3(va, b4, c4, 2, s4);
    }

    /* f = 2 (SB3 = 1): 47,628 trials */
    for (int i = 0; i < 126; i++) {
        uint8_t va = a2[i];
        uint32_t t_a = MC3_T[k0][va];
        for (int j = 0; j < 126; j++) {
            uint8_t vb = b2[j];
            uint32_t t_ab = t_a ^ MC3_T[k1][vb];
            int s4 = eval_col4_tbl(t_ab ^ mc4, ct[0], ct[1], ct[2], ct[3]);
            ops->col_evals++;
            if (s4 >= 0) PUSH3(va, vb, c4, 1, s4);
        }
    }
    for (int i = 0; i < 126; i++) {
        uint8_t va = a2[i];
        uint32_t t_a4 = MC3_T[k0][va] ^ mb4;
        for (int k = 0; k < 126; k++) {
            uint8_t vc = c2[k];
            int s4 = eval_col4_tbl(t_a4 ^ MC3_T[k2][vc], ct[0], ct[1], ct[2], ct[3]);
            ops->col_evals++;
            if (s4 >= 0) PUSH3(va, b4, vc, 1, s4);
        }
    }
    for (int j = 0; j < 126; j++) {
        uint8_t vb = b2[j];
        uint32_t t_b4 = ma4 ^ MC3_T[k1][vb];
        for (int k = 0; k < 126; k++) {
            uint8_t vc = c2[k];
            int s4 = eval_col4_tbl(t_b4 ^ MC3_T[k2][vc], ct[0], ct[1], ct[2], ct[3]);
            ops->col_evals++;
            if (s4 >= 0) PUSH3(a4, vb, vc, 1, s4);
        }
    }
    if (level == 2) return n;

    /* f = 3 (SB3 = 0): 2,000,376 trials */
    int min_s4 = (min_keep_tot > 0) ? min_keep_tot : 0;
    for (int i = 0; i < 126; i++) {
        uint8_t va = a2[i];
        uint32_t t_a = MC3_T[k0][va];
        for (int j = 0; j < 126; j++) {
            uint8_t vb = b2[j];
            uint32_t t_ab = t_a ^ MC3_T[k1][vb];
            for (int k = 0; k < 126; k++) {
                uint8_t vc = c2[k];
                int s4 = eval_col4_tbl(t_ab ^ MC3_T[k2][vc], ct[0], ct[1], ct[2], ct[3]);
                ops->col_evals++;
                if (s4 >= min_s4) PUSH3(va, vb, vc, 0, s4);
            }
        }
    }
    #undef PUSH3
    return n;
}

static inline uint8_t max_tot_list(const col_cand_t *L, int n) {
    uint8_t m = 0;
    for (int i = 0; i < n; i++) if (L[i].tot > m) m = L[i].tot;
    return m;
}

static void combine_4lists(local_result_t *lr, const dx3_entry_t *xe, const dy4_entry_t *ye,
                           const col_cand_t *L0, int n0,
                           const col_cand_t *L3, int n3,
                           const col_cand_t *L2, int n2,
                           const col_cand_t *L1, int n1,
                           int target_K, int min_keep_B4) {
    if (!n0 || !n3 || !n2 || !n1) return;
    int max0 = max_tot_list(L0, n0);
    int max3 = max_tot_list(L3, n3);
    int max2 = max_tot_list(L2, n2);
    int max1 = max_tot_list(L1, n1);
    if (max0 + max3 + max2 + max1 < target_K) return;

    uint8_t dy3[16];
    memcpy(dy3, xe->dy3_4, 16);
    for (int i0 = 0; i0 < n0; i0++) {
        const col_cand_t *a = &L0[i0];
        if (a->tot + max3 + max2 + max1 < target_K) continue;
        for (int i3 = 0; i3 < n3; i3++) {
            const col_cand_t *d = &L3[i3];
            if (a->tot + d->tot + max2 + max1 < target_K) continue;
            for (int i2 = 0; i2 < n2; i2++) {
                const col_cand_t *c = &L2[i2];
                int need1 = target_K - a->tot - d->tot - c->tot;
                if (need1 > max1) continue;
                for (int i1 = 0; i1 < n1; i1++) {
                    const col_cand_t *b = &L1[i1];
                    if (b->tot < need1) continue;
                    dy3[5]  = a->y0; dy3[10] = a->y1; dy3[15] = a->y2;
                    dy3[4]  = b->y0; dy3[14] = b->y1;
                    dy3[8]  = c->y0;
                    dy3[12] = d->y0; dy3[6]  = d->y1; dy3[11] = d->y2;
                    emit_trail(lr, xe, ye, dy3, min_keep_B4);
                }
            }
        }
    }
}

/* Core exact solver for a single (xe, ye) pair known to satisfy ok0 (tot0>=3) OR ok3 (tot3>=3):
 *   - If exact_deep == 0: fast bitset-screened mode (Col2 + Col1(f1<=1) + opp Col(level=1),
 *     escalating to full Col1(f2) and level=2,3 whenever within exact reach of target_K!)
 *   - If exact_deep == 1: full Col2 + full Col1 + exact level=2,3 escalation. */
static inline void solve_pair_known03(const dx3_entry_t *xe, const dy4_entry_t *ye,
                                      int ok0, int tot0, int ok3, int tot3,
                                      int target_K, int min_keep_B4, int exact_deep,
                                      col_cand_t *buf0, col_cand_t *buf3,
                                      col_cand_t L2[128], col_cand_t L1[2048],
                                      local_result_t *lr) {
    const int C0_IDX[3] = {5, 10, 15}, C0_MK[3] = {1, 2, 3};
    const int C3_IDX[3] = {12, 6, 11}, C3_MK[3] = {0, 2, 3};
    int tK = exact_deep ? (target_K - 1) : target_K;

    if (ok0 && ok3) {
        /* Both f0=0 and f3=0 valid (tot0>=3, tot3>=3)! Always worth full Col2 + Col1! */
        col_cand_t L0_s = {xe->dy3_4[5], xe->dy3_4[10], xe->dy3_4[15], 3, (uint8_t)(tot0 - 3), (uint8_t)tot0};
        col_cand_t L3_s = {xe->dy3_4[12], xe->dy3_4[6], xe->dy3_4[11], 3, (uint8_t)(tot3 - 3), (uint8_t)tot3};
        int n2 = build_col2(xe, ye, L2, &lr->ops);
        if (!n2) return;
        int max2 = max_tot_list(L2, n2);
        int n1 = build_col1(xe, ye, exact_deep || (tot0 + tot3 + max2 + 2 >= tK), L1, &lr->ops);
        if (!n1) return;
        int max1 = max_tot_list(L1, n1);
        combine_4lists(lr, xe, ye, &L0_s, 1, &L3_s, 1, L2, n2, L1, n1, target_K, min_keep_B4);
        /* If tot0+tot3+max1+max2 < target_K, check if level=2 on Col 0 or Col 3 can reach target_K! */
        if (tot0 + tot3 + max1 + max2 < target_K) {
            if (tot3 + 5 + max1 + max2 >= target_K) {
                int n0b = build_col3(C0_IDX, C0_MK, ye->dy4 + 0, xe->dx3, xe->dy3_4, xe->w0_f0,
                                     2, 3, buf0, 8192, &lr->ops);
                if (n0b) {
                    if (max_tot_list(buf0, n0b) + tot3 + max1 + max2 < target_K && tot3 + 4 + max1 + max2 >= target_K)
                        n0b = build_col3(C0_IDX, C0_MK, ye->dy4 + 0, xe->dx3, xe->dy3_4, xe->w0_f0,
                                         3, 3, buf0, 65536, &lr->ops);
                    combine_4lists(lr, xe, ye, buf0, n0b, &L3_s, 1, L2, n2, L1, n1, target_K, min_keep_B4);
                }
            }
            if (tot0 + 5 + max1 + max2 >= target_K) {
                int n3b = build_col3(C3_IDX, C3_MK, ye->dy4 + 12, xe->dx3, xe->dy3_4, xe->w3_f0,
                                     2, 3, buf3, 8192, &lr->ops);
                if (n3b) {
                    if (tot0 + max_tot_list(buf3, n3b) + max1 + max2 < target_K && tot0 + 4 + max1 + max2 >= target_K)
                        n3b = build_col3(C3_IDX, C3_MK, ye->dy4 + 12, xe->dx3, xe->dy3_4, xe->w3_f0,
                                         3, 3, buf3, 65536, &lr->ops);
                    combine_4lists(lr, xe, ye, &L0_s, 1, buf3, n3b, L2, n2, L1, n1, target_K, min_keep_B4);
                }
            }
        }
        return;
    }

    if (ok0) {
        if (tot0 + 7 + 6 + 5 < tK) return;
        col_cand_t L0_s = {xe->dy3_4[5], xe->dy3_4[10], xe->dy3_4[15], 3, (uint8_t)(tot0 - 3), (uint8_t)tot0};
        int n3b = build_col3(C3_IDX, C3_MK, ye->dy4 + 12, xe->dx3, xe->dy3_4, xe->w3_f0,
                             1, 3, buf3, 512, &lr->ops);
        int max3 = max_tot_list(buf3, n3b);
        int ub3 = (n3b > 0) ? max3 : 2;
        int n2 = build_col2(xe, ye, L2, &lr->ops);
        if (!n2) return;
        int max2 = max_tot_list(L2, n2);
        int need_f2 = exact_deep || (tot0 + ub3 + max2 + 3 >= tK);
        int n1 = build_col1(xe, ye, need_f2, L1, &lr->ops);
        int max1 = max_tot_list(L1, n1);
        if (n3b && n1)
            combine_4lists(lr, xe, ye, &L0_s, 1, buf3, n3b, L2, n2, L1, n1, target_K, min_keep_B4);
        /* Fast realistic escalation (avoids 48k/2M waste when Col 1 has max1 <= 3):
         * f3=2 achieves tot3=4 (s4=3) at 4% (5 at 0.1%); f1=2 achieves tot1=3 at 0.14% (4 at 9e-8). */
        int ub1 = need_f2 ? max1 : (max1 < 3 ? 3 : max1);
        int hi_f2 = exact_deep ? 5 : 4;
        if (tot0 + ub3 + max2 + ub1 < target_K) {
            if (tot0 + hi_f2 + max2 + ub1 >= target_K) {
                n3b = build_col3(C3_IDX, C3_MK, ye->dy4 + 12, xe->dx3, xe->dy3_4, xe->w3_f0,
                                 2, 3, buf3, 8192, &lr->ops);
                ub3 = max_tot_list(buf3, n3b);
                if (ub3 < 4 && exact_deep && tot0 + 4 + max2 + ub1 >= target_K) {
                    n3b = build_col3(C3_IDX, C3_MK, ye->dy4 + 12, xe->dx3, xe->dy3_4, xe->w3_f0,
                                     3, 3, buf3, 65536, &lr->ops);
                    ub3 = max_tot_list(buf3, n3b);
                }
                if (n3b) {
                    if (!need_f2 && tot0 + ub3 + max2 + 3 >= tK)
                        n1 = build_col1(xe, ye, 1, L1, &lr->ops);
                    if (n1)
                        combine_4lists(lr, xe, ye, &L0_s, 1, buf3, n3b, L2, n2, L1, n1, target_K, min_keep_B4);
                }
            }
        }
        return;
    }

    if (ok3) {
        if (tot3 + 7 + 6 + 5 < tK) return;
        col_cand_t L3_s = {xe->dy3_4[12], xe->dy3_4[6], xe->dy3_4[11], 3, (uint8_t)(tot3 - 3), (uint8_t)tot3};
        int n0b = build_col3(C0_IDX, C0_MK, ye->dy4 + 0, xe->dx3, xe->dy3_4, xe->w0_f0,
                             1, 3, buf0, 512, &lr->ops);
        int max0 = max_tot_list(buf0, n0b);
        int ub0 = (n0b > 0) ? max0 : 2;
        int n2 = build_col2(xe, ye, L2, &lr->ops);
        if (!n2) return;
        int max2 = max_tot_list(L2, n2);
        int need_f2 = exact_deep || (tot3 + ub0 + max2 + 3 >= tK);
        int n1 = build_col1(xe, ye, need_f2, L1, &lr->ops);
        int max1 = max_tot_list(L1, n1);
        if (n0b && n1)
            combine_4lists(lr, xe, ye, buf0, n0b, &L3_s, 1, L2, n2, L1, n1, target_K, min_keep_B4);
        int ub1 = need_f2 ? max1 : (max1 < 3 ? 3 : max1);
        int hi_f2 = exact_deep ? 5 : 4;
        if (tot3 + ub0 + max2 + ub1 < target_K) {
            if (tot3 + hi_f2 + max2 + ub1 >= target_K) {
                n0b = build_col3(C0_IDX, C0_MK, ye->dy4 + 0, xe->dx3, xe->dy3_4, xe->w0_f0,
                                 2, 3, buf0, 8192, &lr->ops);
                ub0 = max_tot_list(buf0, n0b);
                if (ub0 < 4 && exact_deep && tot3 + 4 + max2 + ub1 >= target_K) {
                    n0b = build_col3(C0_IDX, C0_MK, ye->dy4 + 0, xe->dx3, xe->dy3_4, xe->w0_f0,
                                     3, 3, buf0, 65536, &lr->ops);
                    ub0 = max_tot_list(buf0, n0b);
                }
                if (n0b) {
                    if (!need_f2 && tot3 + ub0 + max2 + 3 >= tK)
                        n1 = build_col1(xe, ye, 1, L1, &lr->ops);
                    if (n1)
                        combine_4lists(lr, xe, ye, buf0, n0b, &L3_s, 1, L2, n2, L1, n1, target_K, min_keep_B4);
                }
            }
        }
    }
}

/* ===================== PARALLEL WORKER DISPATCH ===================== */

typedef enum {
    PHASE_FULL_EXACT = 0,       /* 100% exhaustive level=3 on all pairs (P1: SB2=5,SB5=4) */
    PHASE_FAST_BOTH_L1 = 1,     /* ALL pairs: Col0/3 level=1 (f<=1), full Col1 & Col2 (catches f0=1&f3=1!) */
    PHASE_BITSET_SB5_4 = 2,     /* Fast L1-screened (f0=0 || f3=0) + adaptive escalation over SB5=4 */
    PHASE_BITSET_SB5_3 = 3,     /* 63x-Hoisted in-register (f0=0 || f3=0) + adaptive escalation over SB5=3 */
    PHASE_STREAM_SB5_2 = 4,     /* 100% streaming register scan over all 8.09M SB5=2 */
    PHASE_HUNT_B21 = 5          /* Col1+Col2-first exact filter: max1+max2>=4 -> L2, >=5 -> full L3! */
} search_mode_t;

typedef struct {
    int tid;
    int nthreads;
    search_mode_t mode;
    const dx3_entry_t *xlist;
    int nx;
    const dy4_entry_t *ylist;
    int ny;
    int target_B4;
    int exact_deep;
    local_result_t res;
} worker_arg_t;

static inline int eval_s4_col0(uint32_t w, const uint8_t dy4[16]) {
    return eval_col4_ddt(w, dy4[0], dy4[1], dy4[2], dy4[3]);
}
static inline int eval_s4_col3(uint32_t w, const uint8_t dy4[16]) {
    return eval_col4_ddt(w, dy4[12], dy4[13], dy4[14], dy4[15]);
}


static void *search_worker(void *arg) {
    worker_arg_t *wa = (worker_arg_t *)arg;
    const int C0_IDX[3] = {5, 10, 15}, C0_MK[3] = {1, 2, 3};
    const int C3_IDX[3] = {12, 6, 11}, C3_MK[3] = {0, 2, 3};
    int cap_per_thread = MAX_STORED_TRAILS / NUM_THREADS;
    wa->res.buf = xmalloc(sizeof(trail_rec_t) * (size_t)cap_per_thread);
    wa->res.count = 0;
    wa->res.cap = cap_per_thread;
    wa->res.best_B4 = 0;
    memset(&wa->res.ops, 0, sizeof(op_stats_t));
    int min_keep_B4 = wa->target_B4 - 1;

    col_cand_t *buf0 = xmalloc(sizeof(col_cand_t) * 65536);
    col_cand_t *buf3 = xmalloc(sizeof(col_cand_t) * 65536);
    col_cand_t L2[128], L1[2048];

    int ix_start = (int)((int64_t)wa->nx * wa->tid / wa->nthreads);
    int ix_end   = (int)((int64_t)wa->nx * (wa->tid + 1) / wa->nthreads);

    if (wa->mode == PHASE_FULL_EXACT) {
        for (int ix = ix_start; ix < ix_end; ix++) {
            const dx3_entry_t *xe = &wa->xlist[ix];
            for (int iy = 0; iy < wa->ny; iy++) {
                const dy4_entry_t *ye = &wa->ylist[iy];
                int base = xe->sb2 + ye->sb5;
                int target_K = wa->target_B4 - base;
                wa->res.ops.pair_screened++;
                wa->res.ops.full_dy3_runs++;
                int n2 = build_col2(xe, ye, L2, &wa->res.ops);
                int n1 = build_col1(xe, ye, 1, L1, &wa->res.ops);
                int max1 = max_tot_list(L1, n1), max2 = max_tot_list(L2, n2);
                int min03 = target_K - max1 - max2 - 7;
                if (min03 < 1) min03 = 1;
                if (min03 > 3) min03 = 2;
                int n0 = build_col3(C0_IDX, C0_MK, ye->dy4 + 0,  xe->dx3, xe->dy3_4, xe->w0_f0, 3, min03, buf0, 65536, &wa->res.ops);
                int n3 = build_col3(C3_IDX, C3_MK, ye->dy4 + 12, xe->dx3, xe->dy3_4, xe->w3_f0, 3, min03, buf3, 65536, &wa->res.ops);
                combine_4lists(&wa->res, xe, ye, buf0, n0, buf3, n3, L2, n2, L1, n1, target_K, min_keep_B4);
            }
        }
    } else if (wa->mode == PHASE_FAST_BOTH_L1) {
        /* 100% of pairs: checks BOTH Col0(level=1) AND Col3(level=1) (catches f0=1&f3=1!), full Col1 & Col2 */
        int total_tasks = wa->nx * wa->ny;
        int t_start = (int)((int64_t)total_tasks * wa->tid / wa->nthreads);
        int t_end   = (int)((int64_t)total_tasks * (wa->tid + 1) / wa->nthreads);
        for (int task = t_start; task < t_end; task++) {
            int ix = task / wa->ny;
            int iy = task % wa->ny;
            const dx3_entry_t *xe = &wa->xlist[ix];
            const dy4_entry_t *ye = &wa->ylist[iy];
            int target_K = wa->target_B4 - (xe->sb2 + ye->sb5);
            wa->res.ops.pair_screened++;
            int n0 = build_col3(C0_IDX, C0_MK, ye->dy4 + 0,  xe->dx3, xe->dy3_4, xe->w0_f0, 1, 3, buf0, 512, &wa->res.ops);
            if (!n0) continue;
            int n3 = build_col3(C3_IDX, C3_MK, ye->dy4 + 12, xe->dx3, xe->dy3_4, xe->w3_f0, 1, 3, buf3, 512, &wa->res.ops);
            if (!n3) continue;
            int max0 = max_tot_list(buf0, n0), max3 = max_tot_list(buf3, n3);
            if (max0 + max3 + 6 + 5 < target_K) continue;
            int n2 = build_col2(xe, ye, L2, &wa->res.ops);
            if (!n2) continue;
            int max2 = max_tot_list(L2, n2);
            if (max0 + max3 + 6 + max2 < target_K) continue;
            /* Only run f1=2 (15,876 evals, realistic max1=3) when max0+max3+max2+3 >= target_K;
             * f1=0,1 (253 evals) ALWAYS runs and already captures all tot1 in {2..6}! */
            int n1 = build_col1(xe, ye, (max0 + max3 + max2 + 3 >= target_K), L1, &wa->res.ops);
            if (!n1) continue;
            wa->res.ops.pair_survived++;
            combine_4lists(&wa->res, xe, ye, buf0, n0, buf3, n3, L2, n2, L1, n1, target_K, min_keep_B4);
        }
    } else if (wa->mode == PHASE_BITSET_SB5_4) {
        /* Exact L1-cache screening of SB4 (f0=0 || f3=0) against Y4[0..3] & Y4[12..15] (~2 DDT lookups/pair) */
        for (int ix = ix_start; ix < ix_end; ix++) {
            const dx3_entry_t *xe = &wa->xlist[ix];
            int target_K = wa->target_B4 - (xe->sb2 + 4);
            uint32_t w0 = xe->w0_f0, w3 = xe->w3_f0;
            wa->res.ops.pair_screened += (uint64_t)wa->ny;
            for (int iy = 0; iy < wa->ny; iy++) {
                const dy4_entry_t *ye = &wa->ylist[iy];
                int s0 = eval_s4_col0(w0, ye->dy4);
                int s3 = eval_s4_col3(w3, ye->dy4);
                if (s0 < 0 && s3 < 0) continue;
                wa->res.ops.pair_survived++;
                solve_pair_known03(xe, ye, s0 >= 0, s0 >= 0 ? (3 + s0) : 0,
                                   s3 >= 0, s3 >= 0 ? (3 + s3) : 0,
                                   target_K, min_keep_B4, wa->exact_deep, buf0, buf3, L2, L1, &wa->res);
            }
        }
    } else if (wa->mode == PHASE_BITSET_SB5_3) {
        /* Exact 126x-Hoisted SB4 Screening over ALL 100% of immutable g_dy4_sb5_3 ((d, drop, t) layout)!
         * Exact column overlap with SR(Z4 col `drop`):
         *   drop=0 -> varies Y4[0]     (w0 byte 0); Y4[1,2,3] & ALL Y4[12..15] constant!
         *   drop=1 -> varies Y4[3]     (w0 byte 3); Y4[0,1,2] & ALL Y4[12..15] constant!
         *   drop=2 -> varies Y4[2]     (w0 byte 2); Y4[0,1,3] & ALL Y4[12..15] constant!
         *   drop=3 -> varies Y4[1,12]  (w0 byte 1, w3 byte 0); Y4[0,2,3] & Y4[13..15] constant! */
        static const int VAR_B0[4] = {0, 3, 2, 1};
        int total_tasks = wa->nx * 255;
        int t_start = (int)((int64_t)total_tasks * wa->tid / wa->nthreads);
        int t_end   = (int)((int64_t)total_tasks * (wa->tid + 1) / wa->nthreads);
        for (int task = t_start; task < t_end; task++) {
            int ix = task / 255;
            int d  = 1 + (task % 255);
            const dx3_entry_t *xe = &wa->xlist[ix];
            int target_K = wa->target_B4 - (xe->sb2 + 3);
            uint32_t w0 = xe->w0_f0, w3 = xe->w3_f0;
            wa->res.ops.pair_screened += 4ULL * 126ULL;

            for (int drop = 0; drop < 4; drop++) {
                int base_idx = ((d - 1) * 4 + drop) * 126;
                const dy4_entry_t *y0_ptr = &wa->ylist[base_idx];
                /* Pre-check the 3 (or 6) CONSTANT bytes of w0 / w3 ONCE over all 126 t values! */
                int vb = VAR_B0[drop];
                int s0_const_ok = 1, s0_const_cnt = 0;
                for (int r = 0; r < 4; r++) {
                    if (r == vb) continue;
                    uint8_t dv = DDT[(w0 >> (r * 8)) & 255][y0_ptr->dy4[r]];
                    if (!dv) { s0_const_ok = 0; break; }
                    s0_const_cnt += (dv == 4);
                }
                int s3_const = -1;
                if (drop == 1 || drop == 2) {
                    s3_const = eval_s4_col3(w3, y0_ptr->dy4);
                } else {
                    int vb3 = (drop == 0) ? 3 : 0;
                    int ok = 1; s3_const = 0;
                    for (int r = 0; r < 4; r++) {
                        if (r == vb3) continue;
                        uint8_t dv = DDT[(w3 >> (r * 8)) & 255][y0_ptr->dy4[12 + r]];
                        if (!dv) { ok = 0; break; }
                        s3_const += (dv == 4);
                    }
                    if (!ok) s3_const = -1;
                }
                if (!s0_const_ok && s3_const < 0) continue;

                for (int t = 0; t < 126; t++) {
                    const dy4_entry_t *ye = &wa->ylist[base_idx + t];
                    int s0 = -1;
                    if (s0_const_ok) {
                        uint8_t dv = DDT[(w0 >> (vb * 8)) & 255][ye->dy4[vb]];
                        if (dv) s0 = s0_const_cnt + (dv == 4);
                    }
                    int s3 = s3_const;
                    if (drop == 0 || drop == 3) {
                        if (s3_const >= 0) {
                            int vb3 = (drop == 0) ? 3 : 0;
                            uint8_t dv3 = DDT[(w3 >> (vb3 * 8)) & 255][ye->dy4[12 + vb3]];
                            s3 = dv3 ? (s3_const + (dv3 == 4)) : -1;
                        }
                    }
                    if (s0 < 0 && s3 < 0) continue;
                    wa->res.ops.pair_survived++;
                    solve_pair_known03(xe, ye, s0 >= 0, s0 >= 0 ? (3 + s0) : 0,
                                       s3 >= 0, s3 >= 0 ? (3 + s3) : 0,
                                       target_K, min_keep_B4, wa->exact_deep, buf0, buf3, L2, L1, &wa->res);
                }
            }
        }
    } else if (wa->mode == PHASE_STREAM_SB5_2) { /* 100% of all 8,096,760 AES (SB5=2) states across all 8 cores! */
        int total_tasks = wa->nx * 255;
        int t_start = (int)((int64_t)total_tasks * wa->tid / wa->nthreads);
        int t_end   = (int)((int64_t)total_tasks * (wa->tid + 1) / wa->nthreads);
        dy4_entry_t ye;
        memset(&ye, 0, sizeof(ye));
        ye.sb5 = 2;
        for (int task = t_start; task < t_end; task++) {
            int ix = task / 255;
            int d  = 1 + (task % 255);
            const dx3_entry_t *xe = &wa->xlist[ix];
            int target_K = wa->target_B4 - (xe->sb2 + 2);
            uint32_t w0_f0 = xe->w0_f0, w3_f0 = xe->w3_f0;
            wa->res.ops.pair_screened += 6ULL * 126ULL * 126ULL;

            ye.dx6_8 = (uint8_t)d;
            const dy4_entry_t *ref = &g_dy4_sb5_4[d - 1];
            memcpy(ye.dy5, ref->dy5, 16);
            memcpy(ye.dx5, ref->dx5, 16);
            const uint32_t *dz_base = g_sb5_4_dz4[d];
            for (int d1 = 0; d1 < 4; d1++) {
                int b1_idx = SB5_IDX[d1], r1 = b1_idx & 3;
                const uint32_t *dz_d1 = g_sb5_drop_imc[d][d1];
                uint32_t base3[4];
                for (int c = 0; c < 4; c++) base3[c] = dz_base[c] ^ dz_d1[c];
                for (int d2 = d1 + 1; d2 < 4; d2++) {
                    int b2_idx = SB5_IDX[d2], r2 = b2_idx & 3;
                    const uint32_t *dz_d2 = g_sb5_drop_imc[d][d2];
                    for (int c = 0; c < 4; c++) base3[c] ^= dz_d2[c];
                    const uint8_t *v1s = g_sb5_2_vals[d][d1];
                    const uint8_t *v2s = g_sb5_2_vals[d][d2];
                    uint32_t b0 = base3[0], b1 = base3[1], b2c = base3[2], b3 = base3[3];
                    for (int t1 = 0; t1 < 126; t1++) {
                        uint8_t v1 = v1s[t1];
                        uint32_t im1 = IMC4_T[r1][v1];
                        uint32_t p0 = b0 ^ (d1 == 0 ? im1 : 0);
                        uint32_t p1 = b1 ^ (d1 == 1 ? im1 : 0);
                        uint32_t p2 = b2c ^ (d1 == 2 ? im1 : 0);
                        uint32_t p3 = b3 ^ (d1 == 3 ? im1 : 0);
                        for (int t2 = 0; t2 < 126; t2++) {
                            uint8_t v2 = v2s[t2];
                            uint32_t im2 = IMC4_T[r2][v2];
                            /* Exact 1-byte reject checks on dy4[0]=Z4[0], dy4[15]=Z4[3], dy4[3]=Z4[7] */
                            uint32_t zc0 = p0 ^ (d2 == 0 ? im2 : 0);
                            uint32_t zc1 = p1 ^ (d2 == 1 ? im2 : 0);
                            if (!DDT[w0_f0 & 255][(uint8_t)zc0] && !DDT[w3_f0 & 255][(uint8_t)zc0] &&
                                !DDT[w3_f0 >> 24][(uint8_t)(zc0 >> 24)] && !DDT[w0_f0 >> 24][(uint8_t)(zc1 >> 24)])
                                continue;
                            uint32_t zc2 = p2 ^ (d2 == 2 ? im2 : 0);
                            uint32_t zc3 = p3 ^ (d2 == 3 ? im2 : 0);
                            uint32_t ws[4] = {zc0, zc1, zc2, zc3};
                            for (int c = 0; c < 4; c++)
                                for (int r = 0; r < 4; r++)
                                    ye.dy4[SR[4 * c + r]] = (uint8_t)((ws[c] >> (r * 8)) & 0xFF);
                            int s0 = eval_s4_col0(w0_f0, ye.dy4);
                            int s3 = eval_s4_col3(w3_f0, ye.dy4);
                            if (s0 < 0 && s3 < 0) continue;
                            wa->res.ops.pair_survived++;
                            ye.dx5[b1_idx] = v1; ye.dx5[b2_idx] = v2;
                            solve_pair_known03(xe, &ye, s0 >= 0, s0 >= 0 ? (3 + s0) : 0,
                                               s3 >= 0, s3 >= 0 ? (3 + s3) : 0,
                                               target_K, min_keep_B4, 0, buf0, buf3, L2, L1, &wa->res);
                        }
                        ye.dx5[b1_idx] = ref->dx5[b1_idx];
                    }
                    ye.dx5[b2_idx] = ref->dx5[b2_idx];
                    for (int c = 0; c < 4; c++) base3[c] ^= dz_d2[c];
                }
            }
        }
    }
    if (wa->mode == PHASE_HUNT_B21) { /* Col2+Col1 first (~3.4% pass max1+max2>=4 -> L2; ~0.25% pass >=5 -> full L3!) */
        int total_tasks = wa->nx * wa->ny;
        int t_start = (int)((int64_t)total_tasks * wa->tid / wa->nthreads);
        int t_end   = (int)((int64_t)total_tasks * (wa->tid + 1) / wa->nthreads);
        for (int task = t_start; task < t_end; task++) {
            int ix = task / wa->ny;
            int iy = task % wa->ny;
            const dx3_entry_t *xe = &wa->xlist[ix];
            const dy4_entry_t *ye = &wa->ylist[iy];
            int target_K = wa->target_B4 - (xe->sb2 + ye->sb5);
            wa->res.ops.pair_screened++;
            int n2 = build_col2(xe, ye, L2, &wa->res.ops);
            if (!n2) continue;
            int max2 = max_tot_list(L2, n2);
            if (max2 + 6 + 14 < target_K) continue;
            int n1 = build_col1(xe, ye, 1, L1, &wa->res.ops);
            if (!n1) continue;
            int max12 = max2 + max_tot_list(L1, n1);
            if (max12 < 4) continue; /* max12>=4 covers all high-SB4 & high-SB3 combos for target_K=13 */
            wa->res.ops.pair_survived++;
            int lvl = (max12 >= 5) ? 3 : 2; /* max12>=5 (~0.25%): full L3; max12==4 (~3.4%): fast L2 (f0>0 & f3>0) */
            int min03 = target_K - max12 - 7;
            if (min03 < 3) min03 = 3; /* keep tot >= 3 (100% exact for target_K=13) */
            if (lvl == 3) wa->res.ops.full_dy3_runs++;
            int n0 = build_col3(C0_IDX, C0_MK, ye->dy4 + 0,  xe->dx3, xe->dy3_4, xe->w0_f0, lvl, min03, buf0, 65536, &wa->res.ops);
            if (!n0) continue;
            int n3 = build_col3(C3_IDX, C3_MK, ye->dy4 + 12, xe->dx3, xe->dy3_4, xe->w3_f0, lvl, min03, buf3, 65536, &wa->res.ops);
            if (!n3) continue;
            combine_4lists(&wa->res, xe, ye, buf0, n0, buf3, n3, L2, n2, L1, n1, target_K, min_keep_B4);
        }
    }

    free(buf0); free(buf3);
    return NULL;
}

static void run_parallel_phase(const char *label, search_mode_t mode, int exact_deep,
                               const dx3_entry_t *xlist, int nx,
                               const dy4_entry_t *ylist, int ny,
                               int target_B4, trail_rec_t *store, int *store_cnt, int store_cap,
                               op_stats_t *tot_ops) {
    uint64_t t0 = now_ns();
    pthread_t th[NUM_THREADS];
    worker_arg_t args[NUM_THREADS];
    for (int t = 0; t < NUM_THREADS; t++) {
        args[t].tid = t;
        args[t].nthreads = NUM_THREADS;
        args[t].mode = mode;
        args[t].exact_deep = exact_deep;
        args[t].xlist = xlist;
        args[t].nx = nx;
        args[t].ylist = ylist;
        args[t].ny = ny;
        args[t].target_B4 = target_B4;
        if (pthread_create(&th[t], NULL, search_worker, &args[t]) != 0) {
            fprintf(stderr, "FATAL: pthread_create failed\n");
            exit(1);
        }
    }
    int phase_best = 0, phase_found = 0;
    uint64_t p_screen = 0, p_surv = 0, p_evals = 0;
    for (int t = 0; t < NUM_THREADS; t++) {
        pthread_join(th[t], NULL);
        if (args[t].res.best_B4 > phase_best) phase_best = args[t].res.best_B4;
        phase_found += args[t].res.count;
        p_screen += args[t].res.ops.pair_screened;
        p_surv   += args[t].res.ops.pair_survived;
        p_evals  += args[t].res.ops.col_evals;
        tot_ops->pair_screened  += args[t].res.ops.pair_screened;
        tot_ops->pair_survived  += args[t].res.ops.pair_survived;
        tot_ops->col_evals      += args[t].res.ops.col_evals;
        tot_ops->ddt_lookups    += args[t].res.ops.ddt_lookups;
        tot_ops->full_dy3_runs  += args[t].res.ops.full_dy3_runs;
        for (int i = 0; i < args[t].res.count; i++) {
            if (!verify_trail_strict(&args[t].res.buf[i], 1)) {
                fprintf(stderr, "FATAL: INVALID TRAIL GENERATED IN %s!\n", label);
                exit(1);
            }
            if (*store_cnt < store_cap) {
                store[(*store_cnt)++] = args[t].res.buf[i];
            } else {
                int wi = -1, wb = args[t].res.buf[i].B4;
                for (int k = 0; k < *store_cnt; k++)
                    if (store[k].B4 < wb) { wb = store[k].B4; wi = k; }
                if (wi >= 0) store[wi] = args[t].res.buf[i];
            }
        }
        free(args[t].res.buf);
    }
    double dt = (now_ns() - t0) / 1e9;
    printf("[%-22s] screened=%10llu | surv=%8llu | col_evals=%11llu | time=%5.2fs | hits(>=%d)=%6d | best=%d\n",
           label, (unsigned long long)p_screen, (unsigned long long)p_surv,
           (unsigned long long)p_evals, dt, target_B4 - 1, phase_found, phase_best);
}

/* ===================== DEDUP, SELECT & EXPORT top_trails.h ===================== */

static int trails_equal(const trail_rec_t *a, const trail_rec_t *b) {
    return memcmp(a->dx2, b->dx2, 16) == 0 &&
           memcmp(a->dy2, b->dy2, 16) == 0 &&
           memcmp(a->dx3, b->dx3, 16) == 0 &&
           memcmp(a->dy3, b->dy3, 16) == 0 &&
           memcmp(a->dx4, b->dx4, 16) == 0 &&
           memcmp(a->dy4, b->dy4, 16) == 0 &&
           memcmp(a->dx5, b->dx5, 16) == 0 &&
           memcmp(a->dy5, b->dy5, 16) == 0;
}

static int cmp_trail_desc(const void *pa, const void *pb) {
    const trail_rec_t *a = (const trail_rec_t *)pa;
    const trail_rec_t *b = (const trail_rec_t *)pb;
    if (a->B4 != b->B4) return b->B4 - a->B4;
    if (a->b2 != b->b2) return b->b2 - a->b2;
    if (a->b5 != b->b5) return b->b5 - a->b5;
    if (a->b4 != b->b4) return b->b4 - a->b4;
    return memcmp(a->dx4, b->dx4, 16);
}

static void print_c_array(FILE *f, const uint8_t a[16]) {
    fprintf(f, "{");
    for (int i = 0; i < 16; i++) fprintf(f, "%s0x%02x", i ? "," : "", a[i]);
    fprintf(f, "}");
}

static void export_top_trails_header(const char *path, const trail_rec_t *ref_witness,
                                     const trail_rec_t *top, int ntop) {
    FILE *f = fopen(path, "w");
    assert(f != NULL);
    fprintf(f, "/*\n");
    fprintf(f, " * top_trails.h — Verified High-B4 Concrete Trails for 7-round FIPS-197 AES-128-MMO SFS\n");
    fprintf(f, " * Auto-generated and 100%% independently verified by trail_finder.c\n");
    fprintf(f, " * Truncated masks: X1=0x8124, X2=0x0b0e, X3=0xdd70, X4=0xffff, X5=0x2184, X6=0x0100, X7=0x0f00\n");
    fprintf(f, " * Entry 0 is the Reference collision witness (B4 = 15: SB2=3, SB3=5, SB4=3, SB5=4).\n");
    fprintf(f, " * Remaining entries are the top %d highest-B4 verified concrete trails found.\n", ntop);
    fprintf(f, " */\n");
    fprintf(f, "#ifndef TOP_TRAILS_H\n");
    fprintf(f, "#define TOP_TRAILS_H\n\n");
    fprintf(f, "#include <stdint.h>\n\n");
    fprintf(f, "typedef struct {\n");
    fprintf(f, "    const char *name;\n");
    fprintf(f, "    int B4;\n");
    fprintf(f, "    double p_ff_log2;\n");
    fprintf(f, "    uint8_t dx2[16], dy2[16], dx3[16], dy3[16], dx4[16], dy4[16], dx5[16], dy5[16];\n");
    fprintf(f, "} concrete_trail_t;\n\n");

    fprintf(f, "#define NUM_TOP_TRAILS %d\n\n", ntop + 1);
    fprintf(f, "static const concrete_trail_t TOP_TRAILS[NUM_TOP_TRAILS] = {\n");

    fprintf(f, "    /* [0] Reference collision witness: B4=%d (SB2=%d, SB3=%d, SB4=%d, SB5=%d), P_FF=%.6f */\n",
            ref_witness->B4, ref_witness->b2, ref_witness->b3, ref_witness->b4, ref_witness->b5, ref_witness->p_ff_log2);
    fprintf(f, "    {\n");
    fprintf(f, "        .name = \"%s\", .B4 = %d, .p_ff_log2 = %.10f,\n",
            ref_witness->name, ref_witness->B4, ref_witness->p_ff_log2);
    fprintf(f, "        .dx2 = "); print_c_array(f, ref_witness->dx2); fprintf(f, ",\n");
    fprintf(f, "        .dy2 = "); print_c_array(f, ref_witness->dy2); fprintf(f, ",\n");
    fprintf(f, "        .dx3 = "); print_c_array(f, ref_witness->dx3); fprintf(f, ",\n");
    fprintf(f, "        .dy3 = "); print_c_array(f, ref_witness->dy3); fprintf(f, ",\n");
    fprintf(f, "        .dx4 = "); print_c_array(f, ref_witness->dx4); fprintf(f, ",\n");
    fprintf(f, "        .dy4 = "); print_c_array(f, ref_witness->dy4); fprintf(f, ",\n");
    fprintf(f, "        .dx5 = "); print_c_array(f, ref_witness->dx5); fprintf(f, ",\n");
    fprintf(f, "        .dy5 = "); print_c_array(f, ref_witness->dy5); fprintf(f, "\n");
    fprintf(f, "    },\n");

    for (int i = 0; i < ntop; i++) {
        const trail_rec_t *t = &top[i];
        fprintf(f, "    /* [%d] %s: B4=%d (SB2=%d, SB3=%d, SB4=%d, SB5=%d), dX6[8]=0x%02x, P_FF=%.6f */\n",
                i + 1, t->name, t->B4, t->b2, t->b3, t->b4, t->b5, t->dx6_8, t->p_ff_log2);
        fprintf(f, "    {\n");
        fprintf(f, "        .name = \"%s\", .B4 = %d, .p_ff_log2 = %.10f,\n",
                t->name, t->B4, t->p_ff_log2);
        fprintf(f, "        .dx2 = "); print_c_array(f, t->dx2); fprintf(f, ",\n");
        fprintf(f, "        .dy2 = "); print_c_array(f, t->dy2); fprintf(f, ",\n");
        fprintf(f, "        .dx3 = "); print_c_array(f, t->dx3); fprintf(f, ",\n");
        fprintf(f, "        .dy3 = "); print_c_array(f, t->dy3); fprintf(f, ",\n");
        fprintf(f, "        .dx4 = "); print_c_array(f, t->dx4); fprintf(f, ",\n");
        fprintf(f, "        .dy4 = "); print_c_array(f, t->dy4); fprintf(f, ",\n");
        fprintf(f, "        .dx5 = "); print_c_array(f, t->dx5); fprintf(f, ",\n");
        fprintf(f, "        .dy5 = "); print_c_array(f, t->dy5); fprintf(f, "\n");
        fprintf(f, "    }%s\n", (i + 1 < ntop) ? "," : "");
    }
    fprintf(f, "};\n\n");
    fprintf(f, "#endif /* TOP_TRAILS_H */\n");
    fclose(f);
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    int quick_only = 0;
    const char *hdr_path = "generated_trails.h";
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--quick") == 0) {
            quick_only = 1;
        } else if (strcmp(argv[i], "-o") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "Error: -o requires an output path\n");
                return 1;
            }
            hdr_path = argv[++i];
        } else if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            printf("Usage: %s [--quick] [-o output_trails.h]\n", argv[0]);
            return 0;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "Error: unknown option '%s' (use --quick or -o <file>)\n", argv[i]);
            return 1;
        } else {
            hdr_path = argv[i];
        }
    }
    uint64_t t_start = now_ns();
    init_aes();

    trail_rec_t ref_witness;
    extract_witness(&ref_witness);
    printf("Verified Reference collision witness: B4=%d (SB2=%d, SB3=%d, SB4=%d, SB5=%d), P_FF=%.6f\n\n",
           ref_witness.B4, ref_witness.b2, ref_witness.b3, ref_witness.b4, ref_witness.b5, ref_witness.p_ff_log2);

    op_stats_t tot_ops = {0};
    build_dx3_catalog(&tot_ops);
    build_dy4_catalog();
    printf("\n");

    trail_rec_t *store = xmalloc(sizeof(trail_rec_t) * MAX_STORED_TRAILS);
    int store_cnt = 0;

    /* Phase 1: 100% FULL EXACT on ALL (SB2=5, SB5=4) = 1,275 pairs */
    run_parallel_phase("P1_EXACT(SB2=5,SB5=4)", PHASE_FULL_EXACT, 1,
                       g_dx3_by_sb2[5], g_dx3_cnt[5], g_dy4_sb5_4, g_dy4_cnt_4,
                       19, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

    /* Phase 2A: ALL (SB2=4, SB5=4) = 227,970 pairs, f0<=1 & f3<=1, full Col1 & Col2 */
    run_parallel_phase("P2A_BOTH_L1(SB2=4,4) ", PHASE_FAST_BOTH_L1, 0,
                       g_dx3_by_sb2[4], g_dx3_cnt[4], g_dy4_sb5_4, g_dy4_cnt_4,
                       19, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

    /* Phase 2B: HOISTED DEEP (f0=0||f3=0 -> level 2/3) on ALL (SB2=4, SB5=4) */
    run_parallel_phase("P2B_DEEP03(SB2=4,4)  ", PHASE_BITSET_SB5_4, 1,
                       g_dx3_by_sb2[4], g_dx3_cnt[4], g_dy4_sb5_4, g_dy4_cnt_4,
                       20, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

    /* Phase 3A: ALL (SB2=5, SB5=3) = 642,600 pairs, f0<=1 & f3<=1, full Col1 & Col2 */
    run_parallel_phase("P3A_BOTH_L1(SB2=5,3) ", PHASE_FAST_BOTH_L1, 0,
                       g_dx3_by_sb2[5], g_dx3_cnt[5], g_dy4_sb5_3, g_dy4_cnt_3,
                       20, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

    /* Phase 3B: HOISTED DEEP (f0=0||f3=0 -> level 2/3) on ALL (SB2=5, SB5=3) */
    run_parallel_phase("P3B_DEEP03(SB2=5,3)  ", PHASE_BITSET_SB5_3, 1,
                       g_dx3_by_sb2[5], g_dx3_cnt[5], g_dy4_sb5_3, g_dy4_cnt_3,
                       20, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

    /* Phase 3C: EXACT B4=21 HUNT on ALL high-Col1+Col2 pairs of (SB2=5, SB5=3) */
    run_parallel_phase("P3C_B21_EX(SB2=5,3)  ", PHASE_HUNT_B21, 1,
                       g_dx3_by_sb2[5], g_dx3_cnt[5], g_dy4_sb5_3, g_dy4_cnt_3,
                       21, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

    /* Phase 2C: EXACT B4=21 HUNT on ALL high-Col1+Col2 pairs of (SB2=4, SB5=4) */
    run_parallel_phase("P2C_B21_EX(SB2=4,4)  ", PHASE_HUNT_B21, 1,
                       g_dx3_by_sb2[4], g_dx3_cnt[4], g_dy4_sb5_4, g_dy4_cnt_4,
                       21, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

    /* Phase 6: 100% STREAMING on ALL 40,483,800 (SB2=5, SB5=2) pairs (hunting B4=20..22!) */
    run_parallel_phase("P6_STREAM(SB2=5,SB5=2)", PHASE_STREAM_SB5_2, 0,
                       g_dx3_by_sb2[5], g_dx3_cnt[5], NULL, 0,
                       20, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

    /* Phase 5A: 63x-HOISTED (f0=0||f3=0 + level 2) on ALL 114,896,880 (SB2=4, SB5=3) pairs */
    run_parallel_phase("P5A_DEEP03(SB2=4,3)  ", PHASE_BITSET_SB5_3, 0,
                       g_dx3_by_sb2[4], g_dx3_cnt[4], g_dy4_sb5_3, g_dy4_cnt_3,
                       20, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

    /* Phase 4B: HOISTED (f0=0||f3=0 + level 2) on ALL 27,132,255 (SB2=3, SB5=4) pairs */
    run_parallel_phase("P4B_DEEP03(SB2=3,4)  ", PHASE_BITSET_SB5_4, 0,
                       g_dx3_by_sb2[3], g_dx3_cnt[3], g_dy4_sb5_4, g_dy4_cnt_4,
                       20, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

    if (!quick_only) {
        /* Phase 4A: ALL 27,132,255 (SB2=3, SB5=4) pairs, f0<=1 & f3<=1 */
        run_parallel_phase("P4A_BOTH_L1(SB2=3,4) ", PHASE_FAST_BOTH_L1, 0,
                           g_dx3_by_sb2[3], g_dx3_cnt[3], g_dy4_sb5_4, g_dy4_cnt_4,
                           20, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);

        /* Phase 5B: 10x-FAST BOTH_L1 (catches f0=1 & f3=1!) on ALL 114,896,880 (SB2=4, SB5=3) pairs */
        run_parallel_phase("P5B_BOTH_L1(SB2=4,3) ", PHASE_FAST_BOTH_L1, 0,
                           g_dx3_by_sb2[4], g_dx3_cnt[4], g_dy4_sb5_3, g_dy4_cnt_3,
                           20, store, &store_cnt, MAX_STORED_TRAILS, &tot_ops);
    }

    /* Deduplicate & sort descending by B4 */
    qsort(store, (size_t)store_cnt, sizeof(trail_rec_t), cmp_trail_desc);
    trail_rec_t *uniq = xmalloc(sizeof(trail_rec_t) * MAX_STORED_TRAILS);
    /* Fast hash dedup so 262k trails dedup in <0.05s */
    const int HSIZE = 1 << 19;
    int *ht = xmalloc(sizeof(int) * (size_t)HSIZE);
    memset(ht, -1, sizeof(int) * (size_t)HSIZE);
    int uniq_cnt = 0;
    for (int i = 0; i < store_cnt; i++) {
        uint64_t h = 1469598103934665603ULL;
        for (int k = 0; k < 16; k++) h = (h ^ store[i].dx2[k] ^ ((uint64_t)store[i].dy4[k] << 8)) * 1099511628211ULL;
        h ^= ((uint64_t)store[i].B4 << 24) ^ ((uint64_t)store[i].u << 16) ^ ((uint64_t)store[i].v << 8) ^ store[i].w;
        int slot = (int)(h & (HSIZE - 1));
        int dup = 0;
        while (ht[slot] != -1) {
            if (trails_equal(&store[i], &uniq[ht[slot]])) { dup = 1; break; }
            slot = (slot + 1) & (HSIZE - 1);
        }
        if (!dup) { ht[slot] = uniq_cnt; uniq[uniq_cnt++] = store[i]; }
    }
    free(ht);

    int hist[36] = {0};
    for (int i = 0; i < uniq_cnt; i++) hist[uniq[i].B4]++;
    printf("\n=== UNIQUE VERIFIED TRAIL DISTRIBUTION ===\n");
    for (int b = 35; b >= 15; b--)
        if (hist[b]) printf("  B4 = %2d : %6d unique trails\n", b, hist[b]);

    /* Select top EXPORT_TOP_N trails prioritizing highest B4 + diversity */
    trail_rec_t selected[64];
    int nsel = 0;
    int *used = xcalloc((size_t)(uniq_cnt + 1), sizeof(int));
    int max_b4 = (uniq_cnt > 0) ? uniq[0].B4 : 15;
    int start_idx = 0;

    for (int b = max_b4; b >= 17 && nsel < EXPORT_TOP_N; b--) {
        while (start_idx < uniq_cnt && uniq[start_idx].B4 > b) start_idx++;
        int cap_b = (b == max_b4) ? 32 : EXPORT_TOP_N;
        /* Pass A: unseen (b2,b3,b4,b5) AND unseen (u,v,w,dx6_8) */
        for (int i = start_idx; i < uniq_cnt && nsel < cap_b && uniq[i].B4 == b; i++) {
            if (used[i]) continue;
            int ss = 0, sk = 0;
            for (int j = 0; j < nsel; j++) {
                if (selected[j].b2 == uniq[i].b2 && selected[j].b3 == uniq[i].b3 &&
                    selected[j].b4 == uniq[i].b4 && selected[j].b5 == uniq[i].b5) ss = 1;
                if (selected[j].u == uniq[i].u && selected[j].v == uniq[i].v &&
                    selected[j].w == uniq[i].w && selected[j].dx6_8 == uniq[i].dx6_8) sk = 1;
            }
            if (!ss && !sk) { selected[nsel++] = uniq[i]; used[i] = 1; }
        }
        /* Pass B: unseen (u,v,w,dx6_8) */
        for (int i = start_idx; i < uniq_cnt && nsel < cap_b && uniq[i].B4 == b; i++) {
            if (used[i]) continue;
            int sk = 0;
            for (int j = 0; j < nsel; j++)
                if (selected[j].u == uniq[i].u && selected[j].v == uniq[i].v &&
                    selected[j].w == uniq[i].w && selected[j].dx6_8 == uniq[i].dx6_8) sk = 1;
            if (!sk) { selected[nsel++] = uniq[i]; used[i] = 1; }
        }
        /* Pass C: unseen dx6_8 */
        for (int i = start_idx; i < uniq_cnt && nsel < cap_b && uniq[i].B4 == b; i++) {
            if (used[i]) continue;
            int sd = 0;
            for (int j = 0; j < nsel; j++) if (selected[j].dx6_8 == uniq[i].dx6_8) sd = 1;
            if (!sd) { selected[nsel++] = uniq[i]; used[i] = 1; }
        }
        /* Pass D: fill remaining at highest B4 */
        if (b == max_b4 || nsel < EXPORT_TOP_N) {
            for (int i = start_idx; i < uniq_cnt && nsel < EXPORT_TOP_N && uniq[i].B4 == b; i++) {
                if (used[i]) continue;
                selected[nsel++] = uniq[i]; used[i] = 1;
            }
        }
    }
    free(used);

    qsort(selected, (size_t)nsel, sizeof(trail_rec_t), cmp_trail_desc);
    for (int i = 0; i < nsel; i++) {
        snprintf(selected[i].name, sizeof(selected[i].name), "T%02d_%d-%d-%d-%d_B%d",
                 i + 1, selected[i].b2, selected[i].b3, selected[i].b4, selected[i].b5, selected[i].B4);
        assert(verify_trail_strict(&selected[i], 1));
    }

    /* hdr_path parsed cleanly from CLI above */
    export_top_trails_header(hdr_path, &ref_witness, selected, nsel);
    printf("\nExported %d verified trails (+ reference witness ref = %d total) to %s\n",
           nsel, nsel + 1, hdr_path);

    printf("\n=== TOP 20 EXPORTED TRAILS ===\n");
    double pff_min = 1e9, pff_max = -1e9;
    for (int i = 0; i < nsel; i++) {
        if (selected[i].p_ff_log2 < pff_min) pff_min = selected[i].p_ff_log2;
        if (selected[i].p_ff_log2 > pff_max) pff_max = selected[i].p_ff_log2;
        if (i < 20) {
            printf("  %-18s B4=%2d (SB2=%d, SB3=%d, SB4=%d, SB5=%d) dX6[8]=0x%02x P_FF=%.4f\n",
                   selected[i].name, selected[i].B4, selected[i].b2, selected[i].b3,
                   selected[i].b4, selected[i].b5, selected[i].dx6_8, selected[i].p_ff_log2);
        }
    }
    double tot_sec = (now_ns() - t_start) / 1e9;
    uint64_t total_ddt_ops = tot_ops.sb2_ddt_ops + tot_ops.col_evals * 4;
    uint64_t total_byte_ops = tot_ops.col_evals * 6 + tot_ops.sb2_ddt_ops;
    double r_aes_sbox_eq = (double)tot_ops.col_evals * 0.25 + (double)tot_ops.sb2_ddt_ops / 6.0;
    double r_aes_op_eq   = (double)total_byte_ops / 180.0;
    printf("\n=== TRAIL-SEARCH EXACT COST SUMMARY ===\n");
    printf("  Wall-clock time (8 cores) : %.3f s\n", tot_sec);
    printf("  SB2 exhaustive DDT ops    : %llu\n", (unsigned long long)tot_ops.sb2_ddt_ops);
    printf("  Total (dX3,dY4) screened  : %llu\n", (unsigned long long)tot_ops.pair_screened);
    printf("  Bitset-surviving pairs    : %llu\n", (unsigned long long)tot_ops.pair_survived);
    printf("  Full exact 4-col solves   : %llu\n", (unsigned long long)tot_ops.full_dy3_runs);
    printf("  Total 4-byte Z3 col evals : %llu (log2 = %.2f)\n",
           (unsigned long long)tot_ops.col_evals, tot_ops.col_evals ? log2((double)tot_ops.col_evals) : 0.0);
    printf("  Equivalent DDT lookups    : %llu (log2 = %.2f)\n",
           (unsigned long long)total_ddt_ops, total_ddt_ops ? log2((double)total_ddt_ops) : 0.0);
    printf("  Total byte ops            : %llu (log2 = %.2f)\n",
           (unsigned long long)total_byte_ops, total_byte_ops ? log2((double)total_byte_ops) : 0.0);
    printf("  1r-AES eq (S-box=16 unit) : 2^%.2f\n", r_aes_sbox_eq > 0 ? log2(r_aes_sbox_eq) : 0.0);
    printf("  1r-AES eq (180 byte ops)  : 2^%.2f\n", r_aes_op_eq > 0 ? log2(r_aes_op_eq) : 0.0);
    printf("  P_FF range (exported)     : [%.6f, %.6f]\n", pff_min, pff_max);
    printf("  GLOBAL MAX B4 ACHIEVED    : %d\n", max_b4);

    free(g_dy4_sb5_4); free(g_dy4_sb5_3);
    for (int s = 2; s <= 5; s++) free(g_dx3_by_sb2[s]);
    free(store); free(uniq);
    return 0;
}
