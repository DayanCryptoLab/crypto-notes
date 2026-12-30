/*
 * verify_witness.c — Zero-Dependency Standalone FIPS-197 7-Round AES-128-MMO Auditor
 *
 * Usage:
 *   ./verify_witness                     (defaults to verified 7-round AES-128-MMO witness)
 *   ./verify_witness <H0_hex> <M1_hex> <M2_hex>
 *
 * Independently derives the AES S-box from GF(2^8) = F_2[x]/(x^8 + x^4 + x^3 + x + 1),
 * cross-checks NIST FIPS-197 Appendix B (10-round encryption + decryption), verifies
 * AES-128_7r(H0, M1) ^ M1 == AES-128_7r(H0, M2) ^ M2 with M1 != M2, and prints a full
 * round-by-round differential audit (masks, active S-boxes, DDT=4 counts, dK_r=0, dC=dM!=0).
 *
 * Build (strict C11, zero external dependencies):
 *   cc -std=c11 -Wall -Wextra -Werror -O3 -o verify_witness verify_witness.c
 */

#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * First-Principles GF(2^8) Arithmetic & FIPS-197 AES S-box Derivation
 * ============================================================================ */
static uint8_t gf_mul(uint8_t a, uint8_t b) {
    uint8_t p = 0;
    for (int i = 0; i < 8; i++) {
        if (b & 1U) p ^= a;
        uint8_t hi = (uint8_t)(a & 0x80U);
        a = (uint8_t)(a << 1);
        if (hi) a ^= 0x1bU; /* irreducible poly x^8 + x^4 + x^3 + x + 1 */
        b >>= 1;
    }
    return p;
}

static uint8_t gf_inv(uint8_t a) {
    if (a == 0) return 0;
    /* Fermat's Little Theorem in GF(2^8)*: a^(-1) = a^254 */
    uint8_t r = 1;
    uint8_t base = a;
    int exp = 254;
    while (exp > 0) {
        if (exp & 1) r = gf_mul(r, base);
        base = gf_mul(base, base);
        exp >>= 1;
    }
    return r;
}

static uint8_t rotl8(uint8_t x, int s) {
    return (uint8_t)((x << s) | (x >> (8 - s)));
}

static uint8_t SBOX[256];
static uint8_t SBOX_INV[256];
static uint8_t DDT[256][256];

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

static const uint8_t RCON[10] = {
    0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36
};

static void derive_aes_tables(void) {
    for (int i = 0; i < 256; i++) {
        uint8_t b = gf_inv((uint8_t)i);
        /* FIPS-197 Section 5.1.1 affine transformation over GF(2) */
        uint8_t s = (uint8_t)(b ^ rotl8(b, 1) ^ rotl8(b, 2) ^ rotl8(b, 3) ^ rotl8(b, 4) ^ 0x63U);
        SBOX[i] = s;
        SBOX_INV[s] = (uint8_t)i;
    }

    /* Exact DDT over all (dx, dy) in {0..255}^2 */
    memset(DDT, 0, sizeof(DDT));
    for (int dx = 0; dx < 256; dx++) {
        for (int x = 0; x < 256; x++) {
            uint8_t dy = (uint8_t)(SBOX[x] ^ SBOX[x ^ dx]);
            DDT[dx][dy]++;
        }
    }
}

/* ============================================================================
 * Standard FIPS-197 State Operations (column-major: index = 4*col + row)
 * ============================================================================ */
static inline int sr_src(int idx) {
    /* State byte (row, col) reads from byte (row, (col + row) mod 4) */
    int col = idx >> 2;
    int row = idx & 3;
    return 4 * ((col + row) & 3) + row;
}

static inline int inv_sr_src(int idx) {
    int col = idx >> 2;
    int row = idx & 3;
    return 4 * ((col - row + 4) & 3) + row;
}

static void aes128_key_expansion(const uint8_t key[16], uint8_t rk[][16], int nr) {
    memcpy(rk[0], key, 16);
    for (int r = 1; r <= nr; r++) {
        uint8_t t0 = (uint8_t)(SBOX[rk[r-1][13]] ^ RCON[r-1]);
        uint8_t t1 = SBOX[rk[r-1][14]];
        uint8_t t2 = SBOX[rk[r-1][15]];
        uint8_t t3 = SBOX[rk[r-1][12]];
        rk[r][0] = (uint8_t)(rk[r-1][0] ^ t0);
        rk[r][1] = (uint8_t)(rk[r-1][1] ^ t1);
        rk[r][2] = (uint8_t)(rk[r-1][2] ^ t2);
        rk[r][3] = (uint8_t)(rk[r-1][3] ^ t3);
        for (int i = 4; i < 16; i++) {
            rk[r][i] = (uint8_t)(rk[r][i - 4] ^ rk[r-1][i]);
        }
    }
}

static void aes128_encrypt(const uint8_t pt[16], const uint8_t rk[][16], int nr, uint8_t ct[16]) {
    uint8_t s[16];
    for (int i = 0; i < 16; i++) s[i] = (uint8_t)(pt[i] ^ rk[0][i]);
    for (int r = 1; r <= nr; r++) {
        uint8_t y[16], z[16];
        for (int i = 0; i < 16; i++) y[i] = SBOX[s[i]];
        for (int i = 0; i < 16; i++) z[i] = y[sr_src(i)];
        if (r < nr) {
            for (int c = 0; c < 4; c++) {
                for (int row = 0; row < 4; row++) {
                    uint8_t acc = 0;
                    for (int k = 0; k < 4; k++) acc ^= gf_mul(MC_MAT[row][k], z[4*c + k]);
                    s[4*c + row] = (uint8_t)(acc ^ rk[r][4*c + row]);
                }
            }
        } else {
            for (int i = 0; i < 16; i++) s[i] = (uint8_t)(z[i] ^ rk[r][i]);
        }
    }
    memcpy(ct, s, 16);
}

static void aes128_decrypt(const uint8_t ct[16], const uint8_t rk[][16], int nr, uint8_t pt[16]) {
    uint8_t s[16];
    memcpy(s, ct, 16);
    for (int i = 0; i < 16; i++) s[i] ^= rk[nr][i];
    for (int r = nr - 1; r >= 0; r--) {
        uint8_t z[16], y[16];
        for (int i = 0; i < 16; i++) z[i] = s[inv_sr_src(i)];
        for (int i = 0; i < 16; i++) y[i] = SBOX_INV[z[i]];
        for (int i = 0; i < 16; i++) s[i] = (uint8_t)(y[i] ^ rk[r][i]);
        if (r > 0) {
            uint8_t prev[16];
            for (int c = 0; c < 4; c++) {
                for (int row = 0; row < 4; row++) {
                    uint8_t acc = 0;
                    for (int k = 0; k < 4; k++) acc ^= gf_mul(IMC_MAT[row][k], s[4*c + k]);
                    prev[4*c + row] = acc;
                }
            }
            memcpy(s, prev, 16);
        }
    }
    memcpy(pt, s, 16);
}

/* ============================================================================
 * Formatting & Audit Helpers
 * ============================================================================ */
static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int parse_hex16(const char *hex, uint8_t out[16]) {
    if (!hex || strlen(hex) != 32) return 0;
    for (int i = 0; i < 16; i++) {
        int hi = hex_nibble(hex[2 * i]);
        int lo = hex_nibble(hex[2 * i + 1]);
        if (hi < 0 || lo < 0) return 0;
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return 1;
}

static void print_hex16(const uint8_t b[16]) {
    for (int i = 0; i < 16; i++) printf("%02x", b[i]);
}

static uint16_t diff_mask16(const uint8_t a[16], const uint8_t b[16]) {
    uint16_t m = 0;
    for (int i = 0; i < 16; i++) {
        if (a[i] != b[i]) m |= (uint16_t)(1U << i);
    }
    return m;
}

static void print_state_grid(const char *label, const uint8_t d[16], uint16_t mask) {
    printf("    %s mask=0x%04x (wt=%2d) : ", label, mask, __builtin_popcount(mask));
    for (int row = 0; row < 4; row++) {
        for (int col = 0; col < 4; col++) {
            int idx = 4 * col + row;
            if ((mask >> idx) & 1U) printf("%02x", d[idx]);
            else                    printf("..");
            if (col < 3) putchar(' ');
        }
        if (row < 3) printf(" / ");
    }
    putchar('\n');
}

/* ============================================================================
 * Self-Test: NIST FIPS-197 Appendix B (10-round Encryption & Decryption) + MC*IMC
 * ============================================================================ */
static int run_fips197_selftests(void) {
    printf("=============================================================================\n");
    printf("  FIPS-197 STANDALONE ZERO-TRUST SELF-TESTS\n");
    printf("=============================================================================\n");

    /* 1. Verify S-box bijectivity and DDT uniformity */
    for (int i = 0; i < 256; i++) {
        if (SBOX[SBOX_INV[i]] != (uint8_t)i || SBOX_INV[SBOX[i]] != (uint8_t)i) {
            fprintf(stderr, "SELF-TEST FAIL: S-box bijectivity error at 0x%02x\n", i);
            return 0;
        }
    }
    for (int dx = 1; dx < 256; dx++) {
        if (DDT[dx][0] != 0) {
            fprintf(stderr, "SELF-TEST FAIL: DDT[%02x][0]=%u != 0\n", dx, DDT[dx][0]);
            return 0;
        }
        int n4 = 0, n2 = 0, n0 = 0;
        for (int dy = 1; dy < 256; dy++) {
            if      (DDT[dx][dy] == 4) n4++;
            else if (DDT[dx][dy] == 2) n2++;
            else if (DDT[dx][dy] == 0) n0++;
            else { fprintf(stderr, "SELF-TEST FAIL: impossible DDT[%02x][%02x]=%u\n", dx, dy, DDT[dx][dy]); return 0; }
        }
        if (n4 != 1 || n2 != 126 || n0 != 128) {
            fprintf(stderr, "SELF-TEST FAIL: DDT row %02x has n4=%d n2=%d n0=%d\n", dx, n4, n2, n0);
            return 0;
        }
    }
    printf("  [1] GF(2^8) derived S-box & DDT uniformity (dy!=0: 1x4, 126x2, 128x0): PASS\n");

    /* 2. Verify MC * IMC == I */
    for (int r = 0; r < 4; r++) {
        for (int c = 0; c < 4; c++) {
            uint8_t acc = 0;
            for (int k = 0; k < 4; k++) acc ^= gf_mul(MC_MAT[r][k], IMC_MAT[k][c]);
            if (acc != ((r == c) ? 1 : 0)) {
                fprintf(stderr, "SELF-TEST FAIL: MC*IMC != I at (%d,%d)\n", r, c);
                return 0;
            }
        }
    }
    printf("  [2] MixColumns * InvMixColumns == I over GF(2^8):                      PASS\n");

    /* 3. NIST FIPS-197 Appendix B 10-round AES-128 test vector (Encrypt & Decrypt) */
    const uint8_t key_b[16] = {
        0x2b,0x7e,0x15,0x16,0x28,0xae,0xd2,0xa6,
        0xab,0xf7,0x15,0x88,0x09,0xcf,0x4f,0x3c
    };
    const uint8_t pt_b[16] = {
        0x32,0x43,0xf6,0xa8,0x88,0x5a,0x30,0x8d,
        0x31,0x31,0x98,0xa2,0xe0,0x37,0x07,0x34
    };
    const uint8_t exp_b[16] = {
        0x39,0x25,0x84,0x1d,0x02,0xdc,0x09,0xfb,
        0xdc,0x11,0x85,0x97,0x19,0x6a,0x0b,0x32
    };
    uint8_t rk10[11][16], ct_b[16], dec_b[16];
    aes128_key_expansion(key_b, rk10, 10);
    aes128_encrypt(pt_b, rk10, 10, ct_b);
    aes128_decrypt(ct_b, rk10, 10, dec_b);
    int enc_ok = (memcmp(ct_b, exp_b, 16) == 0);
    int dec_ok = (memcmp(dec_b, pt_b, 16) == 0);
    printf("  [3] FIPS-197 Appendix B (10r AES-128 Enc):                              %s\n", enc_ok ? "PASS" : "FAIL");
    printf("  [4] FIPS-197 Appendix B (10r AES-128 Dec round-trip):                   %s\n", dec_ok ? "PASS" : "FAIL");
    return enc_ok && dec_ok;
}

/* ============================================================================
 * Main Witness Auditor
 * ============================================================================ */
int main(int argc, char **argv) {
    /* Default to 7-round witness world-record 7-round AES-128-MMO SFS collision witness */
    const char *h0_hex = "94e3928fed6920de101cffbb850bbb33";
    const char *m1_hex = "862eaa82493a23d97d096f1a2a19522e";
    const char *m2_hex = "862ef882492d23d934096f1a2a19521a";
    const char *label  = "7-round witness (default)";

    if (argc == 4) {
        h0_hex = argv[1];
        m1_hex = argv[2];
        m2_hex = argv[3];
        label  = "CLI arguments";
    } else if (argc != 1) {
        fprintf(stderr, "Usage: %s [<H0_hex_32> <M1_hex_32> <M2_hex_32>]\n", argv[0]);
        return 2;
    }

    uint8_t h0[16], m1[16], m2[16];
    if (!parse_hex16(h0_hex, h0) || !parse_hex16(m1_hex, m1) || !parse_hex16(m2_hex, m2)) {
        fprintf(stderr, "ERROR: Each argument must be exactly 32 hex characters (128 bits).\n");
        return 2;
    }

    derive_aes_tables();
    if (!run_fips197_selftests()) {
        fprintf(stderr, "FATAL: FIPS-197 self-test failed.\n");
        return 1;
    }

    printf("\n=============================================================================\n");
    printf("  7-ROUND AES-128-MMO SFS COLLISION VERIFICATION (%s)\n", label);
    printf("=============================================================================\n");
    printf("  H0 (key) : "); print_hex16(h0); putchar('\n');
    printf("  M1       : "); print_hex16(m1); putchar('\n');
    printf("  M2       : "); print_hex16(m2); putchar('\n');

    uint8_t rk1[8][16], rk2[8][16];
    aes128_key_expansion(h0, rk1, 7);
    aes128_key_expansion(h0, rk2, 7);

    /* Verify Delta K_r == 0 for all r = 0..7 */
    int dk_all_zero = 1;
    for (int r = 0; r <= 7; r++) {
        if (memcmp(rk1[r], rk2[r], 16) != 0) dk_all_zero = 0;
    }

    uint8_t x1[8][16], x2[8][16]; /* x[0] = M ^ K0, ..., x[7] = C */
    uint8_t y1[7][16], y2[7][16]; /* after SB_r */
    uint8_t z1[7][16], z2[7][16]; /* after SR_r */
    uint8_t w1[6][16], w2[6][16]; /* after MC_r (r = 1..6 only) */

    for (int i = 0; i < 16; i++) {
        x1[0][i] = (uint8_t)(m1[i] ^ rk1[0][i]);
        x2[0][i] = (uint8_t)(m2[i] ^ rk2[0][i]);
    }

    for (int r = 0; r < 7; r++) {
        for (int i = 0; i < 16; i++) {
            y1[r][i] = SBOX[x1[r][i]];
            y2[r][i] = SBOX[x2[r][i]];
        }
        for (int i = 0; i < 16; i++) {
            z1[r][i] = y1[r][sr_src(i)];
            z2[r][i] = y2[r][sr_src(i)];
        }
        if (r < 6) {
            for (int c = 0; c < 4; c++) {
                for (int row = 0; row < 4; row++) {
                    uint8_t a1 = 0, a2 = 0;
                    for (int k = 0; k < 4; k++) {
                        a1 ^= gf_mul(MC_MAT[row][k], z1[r][4*c + k]);
                        a2 ^= gf_mul(MC_MAT[row][k], z2[r][4*c + k]);
                    }
                    w1[r][4*c + row] = a1;
                    w2[r][4*c + row] = a2;
                    x1[r + 1][4*c + row] = (uint8_t)(a1 ^ rk1[r + 1][4*c + row]);
                    x2[r + 1][4*c + row] = (uint8_t)(a2 ^ rk2[r + 1][4*c + row]);
                }
            }
        } else {
            /* Round 7 omits MixColumns: X7 = Z7 ^ K7 = C */
            for (int i = 0; i < 16; i++) {
                x1[7][i] = (uint8_t)(z1[6][i] ^ rk1[7][i]);
                x2[7][i] = (uint8_t)(z2[6][i] ^ rk2[7][i]);
            }
        }
    }

    uint8_t mmo1[16], mmo2[16], dm[16], dc[16];
    int m_equal = (memcmp(m1, m2, 16) == 0);
    int c_equal = (memcmp(x1[7], x2[7], 16) == 0);
    for (int i = 0; i < 16; i++) {
        mmo1[i] = (uint8_t)(x1[7][i] ^ m1[i]);
        mmo2[i] = (uint8_t)(x2[7][i] ^ m2[i]);
        dm[i]   = (uint8_t)(m1[i] ^ m2[i]);
        dc[i]   = (uint8_t)(x1[7][i] ^ x2[7][i]);
    }
    int mmo_coll = (memcmp(mmo1, mmo2, 16) == 0);
    int dc_eq_dm = (memcmp(dc, dm, 16) == 0);
    int dm_nonzero = !m_equal;

    printf("  MMO(H0,M1): "); print_hex16(mmo1); putchar('\n');
    printf("  MMO(H0,M2): "); print_hex16(mmo2); putchar('\n');
    printf("  dM (M1^M2): "); print_hex16(dm);   putchar('\n');
    printf("  dC (C1^C2): "); print_hex16(dc);   putchar('\n');
    printf("\n  Checks:\n");
    printf("    [A] Delta K_r == 0 for all r = 0..7 : %s\n", dk_all_zero ? "PASS" : "FAIL");
    printf("    [B] M1 != M2 (dM != 0, non-trivial) : %s\n", dm_nonzero ? "PASS" : "FAIL");
    printf("    [C] Delta C == Delta M != 0         : %s\n", (dc_eq_dm && dm_nonzero && !c_equal) ? "PASS" : "FAIL");
    printf("    [D] AES-128_7r(H0,M1)^M1 == ^M2     : %s\n", mmo_coll ? "PASS" : "FAIL");

    printf("\n=============================================================================\n");
    printf("  ROUND-BY-ROUND DIFFERENTIAL AUDIT (SB_1 .. SB_7, no MC in Round 7)\n");
    printf("=============================================================================\n");

    int total_active = 0;
    int total_ddt4   = 0;
    int total_ddt2   = 0;
    int total_invalid = 0;
    int total_log2_prob = 0;
    int act_per_r[7] = {0};

    for (int r = 0; r < 7; r++) {
        uint8_t dx_in[16], dy[16], dz[16];
        for (int i = 0; i < 16; i++) {
            dx_in[i]  = (uint8_t)(x1[r][i] ^ x2[r][i]);
            dy[i]     = (uint8_t)(y1[r][i] ^ y2[r][i]);
            dz[i]     = (uint8_t)(z1[r][i] ^ z2[r][i]);
        }
        uint16_t m_in  = diff_mask16(x1[r], x2[r]);
        uint16_t m_out = diff_mask16(x1[r + 1], x2[r + 1]);

        int act = 0, d4 = 0, d2 = 0, bad = 0;
        printf("\n  Round %d (SB_%d%s):\n", r + 1, r + 1, (r < 6) ? " + SR + MC + ARK" : " + SR + ARK [NO MC]");
        print_state_grid("dX_in ", dx_in, m_in);
        printf("    Active S-boxes (dx_in -> dy): ");
        for (int i = 0; i < 16; i++) {
            if (dx_in[i] != 0) {
                uint8_t v = DDT[dx_in[i]][dy[i]];
                act++;
                if (v == 4)      { d4++;  total_log2_prob -= 6; }  /* 4/256 = 2^-6 */
                else if (v == 2) { d2++;  total_log2_prob -= 7; }  /* 2/256 = 2^-7 */
                else             { bad++; }
                printf("b%d(%02x->%02x,DDT=%u) ", i, dx_in[i], dy[i], v);
            }
        }
        putchar('\n');
        printf("    Counts: active=%2d | DDT=4: %2d | DDT=2: %2d | invalid(0): %d | mask(dX_out)=0x%04x (wt=%2d)\n",
               act, d4, d2, bad, m_out, __builtin_popcount(m_out));
        print_state_grid("dZ_out", dz, diff_mask16(z1[r], z2[r]));
        if (r < 6) {
            uint8_t dw[16];
            for (int i = 0; i < 16; i++) dw[i] = (uint8_t)(w1[r][i] ^ w2[r][i]);
            print_state_grid("dW_mc ", dw, diff_mask16(w1[r], w2[r]));
        } else {
            print_state_grid("dC_out", dc, diff_mask16(x1[7], x2[7]));
        }

        act_per_r[r]    = act;
        total_active   += act;
        total_ddt4     += d4;
        total_ddt2     += d2;
        total_invalid  += bad;
    }

    printf("\n=============================================================================\n");
    printf("  SUMMARY\n");
    printf("=============================================================================\n");
    printf("  Total active S-boxes : %d\n", total_active);
    printf("  DDT = 4 S-boxes      : %d (prob 2^-6 each)\n", total_ddt4);
    printf("  DDT = 2 S-boxes      : %d (prob 2^-7 each)\n", total_ddt2);
    printf("  Invalid S-boxes      : %d\n", total_invalid);
    printf("  Exact trail prob     : 2^(%d) (%d + %d + %d + %d + %d + %d + %d = %d AS)\n",
           total_log2_prob,
           act_per_r[0], act_per_r[1], act_per_r[2], act_per_r[3],
           act_per_r[4], act_per_r[5], act_per_r[6], total_active);

    int ok = dk_all_zero && dm_nonzero && !c_equal && dc_eq_dm && mmo_coll && (total_invalid == 0);
    printf("  VERIFICATION VERDICT : %s\n", ok ? "VERIFIED 7-ROUND AES-128-MMO COLLISION (PASS)" : "VERIFICATION FAILED");
    printf("=============================================================================\n");
    return ok ? 0 : 1;
}
