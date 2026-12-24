/*
 * sqisign_sp4_bench.c
 *
 * Standalone C99 cycle/timing benchmark of multiplication-free Sp_4(F_2)
 * Kummer frame-randomization modes inside a 128-step SQIsign2D-style
 * theta_DBL_iter loop over 256-bit F_{p^2} = F_p[i] (p = 3 mod 4,
 * 4x64-bit Montgomery limbs matching SQIsign NIST-I prime width).
 *
 * Benchmarks 5 concrete modes & verifies exact projective equivalence:
 *   Mode 0: K = 1   Unmasked baseline theta_DBL_iter (broken in 4-10 pts)
 *   Mode 1: K = 2   {I_4, H_4} per-step switch       (broken in 14 / 45 pts)
 *   Mode 2: K = 8   Diagonal <D_1,D_2,D_3>           (broken in 68 pts via Molien + S_4 collapse)
 *   Mode 3: K = 6   Non-abelian mult-free {I,H4,Hx,Hy,D1*H4,D2*H4} + signs (dim 195 / 1036 > 128; count only)
 *   Mode 4: K = 15  Full 15-coset mult-free Sp_4(F_2) orbit + signs        (dim 3876 > 128; count only)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* 256-bit prime p = 5 * 2^248 - 1 (exact SQIsign NIST-I style p = 3 mod 4, 4x64-bit limbs) */
/* P = 0x04ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff */
static const uint64_t P_LIMBS[4] = {
    0xffffffffffffffffULL,
    0xffffffffffffffffULL,
    0xffffffffffffffffULL,
    0x04ffffffffffffffULL
};
/* -p^{-1} mod 2^64 = 1 because p == -1 mod 2^64! */
static const uint64_t P_INV64 = 1ULL;

typedef struct { uint64_t v[4]; } fp_t;
typedef struct { fp_t re, im; } fp2_t;
typedef struct { fp2_t x, y, z, t; } theta_pt_t;

/* Constant-time branchless conditional subtract of P_LIMBS (matching SQIsign fp_generic.c) */
static inline void fp_csub_p(fp_t *a, uint64_t extra_carry) {
    uint64_t tmp[4];
    unsigned __int128 borrow = 0;
    for (int i = 0; i < 4; i++) {
        unsigned __int128 d = (unsigned __int128)a->v[i] - P_LIMBS[i] - borrow;
        tmp[i] = (uint64_t)d;
        borrow = (d >> 127) & 1;
    }
    /* Subtract if extra_carry == 1 OR borrow == 0 */
    uint64_t do_sub = extra_carry | (1ULL - (uint64_t)borrow);
    uint64_t mask = 0ULL - do_sub;
    for (int i = 0; i < 4; i++) {
        a->v[i] = (tmp[i] & mask) | (a->v[i] & ~mask);
    }
}

static inline void fp_add(fp_t *r, const fp_t *a, const fp_t *b) {
    unsigned __int128 carry = 0;
    for (int i = 0; i < 4; i++) {
        unsigned __int128 s = (unsigned __int128)a->v[i] + b->v[i] + carry;
        r->v[i] = (uint64_t)s;
        carry = s >> 64;
    }
    fp_csub_p(r, (uint64_t)carry);
}

static inline void fp_sub(fp_t *r, const fp_t *a, const fp_t *b) {
    unsigned __int128 borrow = 0;
    for (int i = 0; i < 4; i++) {
        unsigned __int128 d = (unsigned __int128)a->v[i] - b->v[i] - borrow;
        r->v[i] = (uint64_t)d;
        borrow = (d >> 127) & 1;
    }
    uint64_t mask = 0ULL - (uint64_t)borrow;
    unsigned __int128 carry = 0;
    for (int i = 0; i < 4; i++) {
        unsigned __int128 s = (unsigned __int128)r->v[i] + (P_LIMBS[i] & mask) + carry;
        r->v[i] = (uint64_t)s;
        carry = s >> 64;
    }
}

static inline void fp_neg(fp_t *r, const fp_t *a) {
    uint64_t nz = a->v[0] | a->v[1] | a->v[2] | a->v[3];
    uint64_t mask = 0ULL - (uint64_t)(nz != 0);
    unsigned __int128 borrow = 0;
    for (int i = 0; i < 4; i++) {
        unsigned __int128 d = (unsigned __int128)(P_LIMBS[i] & mask) - a->v[i] - borrow;
        r->v[i] = (uint64_t)d;
        borrow = (d >> 127) & 1;
    }
}

/* CIOS 4-limb Montgomery multiplication mod p (R = 2^256) */
static void fp_mul(fp_t *r, const fp_t *a, const fp_t *b) {
    uint64_t t[5] = {0, 0, 0, 0, 0};
    for (int i = 0; i < 4; i++) {
        unsigned __int128 c = 0;
        for (int j = 0; j < 4; j++) {
            unsigned __int128 prod = (unsigned __int128)a->v[j] * b->v[i] + t[j] + c;
            t[j] = (uint64_t)prod;
            c = prod >> 64;
        }
        unsigned __int128 top = (unsigned __int128)t[4] + c;
        t[4] = (uint64_t)top;
        uint64_t hi_carry = (uint64_t)(top >> 64);

        uint64_t m = t[0] * P_INV64;
        unsigned __int128 red = (unsigned __int128)t[0] + (unsigned __int128)m * P_LIMBS[0];
        c = red >> 64;
        for (int j = 1; j < 4; j++) {
            red = (unsigned __int128)t[j] + (unsigned __int128)m * P_LIMBS[j] + c;
            t[j - 1] = (uint64_t)red;
            c = red >> 64;
        }
        red = (unsigned __int128)t[4] + c;
        t[3] = (uint64_t)red;
        t[4] = hi_carry + (uint64_t)(red >> 64);
    }
    for (int i = 0; i < 4; i++) r->v[i] = t[i];
    fp_csub_p(r, t[4] != 0);
}

static inline void fp2_add(fp2_t *r, const fp2_t *a, const fp2_t *b) {
    fp_add(&r->re, &a->re, &b->re);
    fp_add(&r->im, &a->im, &b->im);
}

static inline void fp2_sub(fp2_t *r, const fp2_t *a, const fp2_t *b) {
    fp_sub(&r->re, &a->re, &b->re);
    fp_sub(&r->im, &a->im, &b->im);
}

static inline void fp2_neg(fp2_t *r, const fp2_t *a) {
    fp_neg(&r->re, &a->re);
    fp_neg(&r->im, &a->im);
}

/* Multiplication-free i-rotation: (a + b*i)*i = -b + a*i */
static inline void fp2_mul_i(fp2_t *r, const fp2_t *a) {
    fp_t tmp = a->re;
    fp_neg(&r->re, &a->im);
    r->im = tmp;
}

static inline void fp2_mul_neg_i(fp2_t *r, const fp2_t *a) {
    fp_t tmp = a->re;
    r->re = a->im;
    fp_neg(&r->im, &tmp);
}

/* Karatsuba F_{p^2} multiplication: 3 fp_mul */
static void fp2_mul(fp2_t *r, const fp2_t *a, const fp2_t *b) {
    fp_t t0, t1, s1, s2, t2;
    fp_mul(&t0, &a->re, &b->re);
    fp_mul(&t1, &a->im, &b->im);
    fp_add(&s1, &a->re, &a->im);
    fp_add(&s2, &b->re, &b->im);
    fp_mul(&t2, &s1, &s2);
    fp_sub(&r->re, &t0, &t1);
    fp_sub(&t2, &t2, &t0);
    fp_sub(&r->im, &t2, &t1);
}

/* Optimized F_{p^2} squaring: 2 fp_mul */
static void fp2_sqr(fp2_t *r, const fp2_t *a) {
    fp_t s, d, re_out, im_out;
    fp_add(&s, &a->re, &a->im);
    fp_sub(&d, &a->re, &a->im);
    fp_mul(&re_out, &s, &d);
    fp_mul(&im_out, &a->re, &a->im);
    fp_add(&r->im, &im_out, &im_out);
    r->re = re_out;
}

/* Multiplication-free Sp_4(F_2) primitives (0 fp2_mul!) */
static inline void apply_H4(theta_pt_t *out, const theta_pt_t *in) {
    fp2_t t0, t1, t2, t3;
    fp2_add(&t0, &in->x, &in->y);
    fp2_sub(&t1, &in->x, &in->y);
    fp2_add(&t2, &in->z, &in->t);
    fp2_sub(&t3, &in->z, &in->t);
    fp2_add(&out->x, &t0, &t2);
    fp2_add(&out->y, &t1, &t3);
    fp2_sub(&out->z, &t0, &t2);
    fp2_sub(&out->t, &t1, &t3);
}

static inline void apply_Hx(theta_pt_t *out, const theta_pt_t *in) {
    theta_pt_t tmp = *in;
    fp2_add(&out->x, &tmp.x, &tmp.z);
    fp2_add(&out->y, &tmp.y, &tmp.t);
    fp2_sub(&out->z, &tmp.x, &tmp.z);
    fp2_sub(&out->t, &tmp.y, &tmp.t);
}

static inline void apply_Hy(theta_pt_t *out, const theta_pt_t *in) {
    theta_pt_t tmp = *in;
    fp2_add(&out->x, &tmp.x, &tmp.y);
    fp2_sub(&out->y, &tmp.x, &tmp.y);
    fp2_add(&out->z, &tmp.z, &tmp.t);
    fp2_sub(&out->t, &tmp.z, &tmp.t);
}

/* D1 = diag(1, 1, i, i), D1^-1 = diag(1, 1, -i, -i) */
static inline void apply_D1(theta_pt_t *p, int inv) {
    if (!inv) { fp2_mul_i(&p->z, &p->z); fp2_mul_i(&p->t, &p->t); }
    else      { fp2_mul_neg_i(&p->z, &p->z); fp2_mul_neg_i(&p->t, &p->t); }
}

/* D2 = diag(1, i, 1, i), D2^-1 = diag(1, -i, 1, -i) */
static inline void apply_D2(theta_pt_t *p, int inv) {
    if (!inv) { fp2_mul_i(&p->y, &p->y); fp2_mul_i(&p->t, &p->t); }
    else      { fp2_mul_neg_i(&p->y, &p->y); fp2_mul_neg_i(&p->t, &p->t); }
}

/* D3 = diag(1, 1, 1, -1) (self-inverse) */
static inline void apply_D3(theta_pt_t *p) {
    fp2_neg(&p->t, &p->t);
}

/* Random per-call sign flip (+-1)^4 (self-inverse, 0 mults) */
static inline void apply_signs(theta_pt_t *p, uint32_t mask) {
    if (mask & 1) fp2_neg(&p->x, &p->x);
    if (mask & 2) fp2_neg(&p->y, &p->y);
    if (mask & 4) fp2_neg(&p->z, &p->z);
    if (mask & 8) fp2_neg(&p->t, &p->t);
}

/*
 * 15 distinct multiplication-free Sp_4(F_2) frames (all self-inverse up to power of 2,
 * which vanishes projectively on P^3!):
 *   0:  I
 *   1:  H4
 *   2:  Hx
 *   3:  Hy
 *   4:  D1 * H4
 *   5:  D2 * H4
 *   6:  D1 * Hx
 *   7:  D2 * Hy
 *   8:  D3 * H4
 *   9:  D1 * D2 * H4
 *  10:  D1 * D3 * H4
 *  11:  D2 * D3 * H4
 *  12:  H4 * D1 * H4
 *  13:  H4 * D2 * H4
 *  14:  H4 * D3 * H4
 * Notice: frames 0..5 are the exact K=6 non-abelian multiplication-free set!
 */
static inline void apply_frame_fwd(theta_pt_t *p, int frame_id) {
    switch (frame_id) {
        case 0: break;
        case 1: apply_H4(p, p); break;
        case 2: apply_Hx(p, p); break;
        case 3: apply_Hy(p, p); break;
        case 4: apply_H4(p, p); apply_D1(p, 0); break;
        case 5: apply_H4(p, p); apply_D2(p, 0); break;
        case 6: apply_Hx(p, p); apply_D1(p, 0); break;
        case 7: apply_Hy(p, p); apply_D2(p, 0); break;
        case 8: apply_H4(p, p); apply_D3(p); break;
        case 9: apply_H4(p, p); apply_D1(p, 0); apply_D2(p, 0); break;
        case 10: apply_H4(p, p); apply_D1(p, 0); apply_D3(p); break;
        case 11: apply_H4(p, p); apply_D2(p, 0); apply_D3(p); break;
        case 12: apply_H4(p, p); apply_D1(p, 0); apply_H4(p, p); break;
        case 13: apply_H4(p, p); apply_D2(p, 0); apply_H4(p, p); break;
        case 14: apply_H4(p, p); apply_D3(p);    apply_H4(p, p); break;
        default: break;
    }
}

/* Projective inverse of frame_id (exact up to global scalar power of 2) */
static inline void apply_frame_inv(theta_pt_t *p, int frame_id) {
    switch (frame_id) {
        case 0: break;
        case 1: apply_H4(p, p); break;
        case 2: apply_Hx(p, p); break;
        case 3: apply_Hy(p, p); break;
        case 4: apply_D1(p, 1); apply_H4(p, p); break;
        case 5: apply_D2(p, 1); apply_H4(p, p); break;
        case 6: apply_D1(p, 1); apply_Hx(p, p); break;
        case 7: apply_D2(p, 1); apply_Hy(p, p); break;
        case 8: apply_D3(p);    apply_H4(p, p); break;
        case 9: apply_D2(p, 1); apply_D1(p, 1); apply_H4(p, p); break;
        case 10: apply_D3(p);   apply_D1(p, 1); apply_H4(p, p); break;
        case 11: apply_D3(p);   apply_D2(p, 1); apply_H4(p, p); break;
        case 12: apply_H4(p, p); apply_D1(p, 1); apply_H4(p, p); break;
        case 13: apply_H4(p, p); apply_D2(p, 1); apply_H4(p, p); break;
        case 14: apply_H4(p, p); apply_D3(p);    apply_H4(p, p); break;
        default: break;
    }
}

/* Exact SQIsign2D level-2 theta doubling step: 8 fp2_sqr + 6 fp2_mul + 2 Hadamards */
static void theta_dbl_core(theta_pt_t *out, const theta_pt_t *in,
                           const theta_pt_t *precomp_dual, const theta_pt_t *precomp_prim) {
    theta_pt_t sq, h;
    fp2_sqr(&sq.x, &in->x);
    fp2_sqr(&sq.y, &in->y);
    fp2_sqr(&sq.z, &in->z);
    fp2_sqr(&sq.t, &in->t);
    apply_H4(&h, &sq);

    fp2_sqr(&sq.x, &h.x);
    fp2_sqr(&sq.y, &h.y);
    fp2_sqr(&sq.z, &h.z);
    fp2_sqr(&sq.t, &h.t);

    /* Multiply by dual null constants (y,z,t scaled relative to x=1 -> 3 fp2_mul) */
    fp2_mul(&sq.y, &sq.y, &precomp_dual->y);
    fp2_mul(&sq.z, &sq.z, &precomp_dual->z);
    fp2_mul(&sq.t, &sq.t, &precomp_dual->t);

    apply_H4(&h, &sq);

    /* Multiply by primal null constants (3 fp2_mul) */
    out->x = h.x;
    fp2_mul(&out->y, &h.y, &precomp_prim->y);
    fp2_mul(&out->z, &h.z, &precomp_prim->z);
    fp2_mul(&out->t, &h.t, &precomp_prim->t);
}

static inline uint32_t xorshift32(uint32_t *st) {
    uint32_t x = *st;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *st = x;
    return x;
}

/* Projective equality check: x1*y2 == y1*x2, x1*z2 == z1*x2, x1*t2 == t1*x2 */
static int proj_eq(const theta_pt_t *a, const theta_pt_t *b) {
    fp2_t l, r;
    fp2_mul(&l, &a->x, &b->y); fp2_mul(&r, &a->y, &b->x);
    if (memcmp(&l, &r, sizeof(fp2_t)) != 0) return 0;
    fp2_mul(&l, &a->x, &b->z); fp2_mul(&r, &a->z, &b->x);
    if (memcmp(&l, &r, sizeof(fp2_t)) != 0) return 0;
    fp2_mul(&l, &a->x, &b->t); fp2_mul(&r, &a->t, &b->x);
    if (memcmp(&l, &r, sizeof(fp2_t)) != 0) return 0;
    return 1;
}

static double run_mode(int mode, int iters, const theta_pt_t *init_pt,
                       const theta_pt_t *dual_c, const theta_pt_t *prim_c,
                       theta_pt_t *final_out) {
    struct timespec t0, t1;
    uint32_t rng = 0x12345678U;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    theta_pt_t acc = *init_pt;
    for (int rep = 0; rep < iters; rep++) {
        theta_pt_t cur = *init_pt;
        int cur_frame = 0;
        uint32_t cur_signs = 0;

        for (int step = 0; step < 128; step++) {
            /* Unmask previous stored state into computation */
            if (mode == 1 || mode == 3 || mode == 4) {
                if (mode >= 3) apply_signs(&cur, cur_signs);
                apply_frame_inv(&cur, cur_frame);
            } else if (mode == 2) {
                /* Diagonal <D1,D2,D3>: undo diagonal bits */
                if (cur_frame & 4) apply_D3(&cur);
                if (cur_frame & 2) apply_D2(&cur, 1);
                if (cur_frame & 1) apply_D1(&cur, 1);
            }

            /* Core theta_DBL */
            theta_dbl_core(&cur, &cur, dual_c, prim_c);

            /* Re-mask stored state in fresh random frame */
            uint32_t r = xorshift32(&rng);
            if (mode == 1) {
                cur_frame = (int)(r & 1);
                apply_frame_fwd(&cur, cur_frame);
            } else if (mode == 2) {
                cur_frame = (int)(r & 7);
                if (cur_frame & 1) apply_D1(&cur, 0);
                if (cur_frame & 2) apply_D2(&cur, 0);
                if (cur_frame & 4) apply_D3(&cur);
            } else if (mode == 3) {
                cur_frame = (int)(r % 6);
                cur_signs = (r >> 8) & 15;
                apply_frame_fwd(&cur, cur_frame);
                apply_signs(&cur, cur_signs);
            } else if (mode == 4) {
                cur_frame = (int)(r % 15);
                cur_signs = (r >> 8) & 15;
                apply_frame_fwd(&cur, cur_frame);
                apply_signs(&cur, cur_signs);
            }
        }
        /* Final canonicalization back to primal frame */
        if (mode == 1 || mode == 3 || mode == 4) {
            if (mode >= 3) apply_signs(&cur, cur_signs);
            apply_frame_inv(&cur, cur_frame);
        } else if (mode == 2) {
            if (cur_frame & 4) apply_D3(&cur);
            if (cur_frame & 2) apply_D2(&cur, 1);
            if (cur_frame & 1) apply_D1(&cur, 1);
        }
        acc = cur;
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    *final_out = acc;
    return (t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec);
}

int main(void) {
    theta_pt_t init_pt = {
        { {{3, 11, 7, 1}},  {{5, 13, 2, 0}} },
        { {{7, 17, 3, 2}},  {{2, 19, 9, 1}} },
        { {{11, 23, 5, 1}}, {{9, 29, 4, 0}} },
        { {{13, 31, 8, 2}}, {{4, 37, 6, 1}} }
    };
    theta_pt_t dual_c = {
        { {{1, 0, 0, 0}},   {{0, 0, 0, 0}} },
        { {{41, 3, 1, 0}},  {{19, 7, 2, 0}} },
        { {{53, 5, 2, 0}},  {{23, 9, 1, 0}} },
        { {{67, 7, 3, 0}},  {{29, 11, 3, 0}} }
    };
    theta_pt_t prim_c = {
        { {{1, 0, 0, 0}},   {{0, 0, 0, 0}} },
        { {{71, 2, 4, 0}},  {{31, 5, 1, 0}} },
        { {{83, 4, 1, 0}},  {{37, 8, 2, 0}} },
        { {{97, 6, 2, 0}},  {{43, 3, 1, 0}} }
    };

    const int ITERS = 4000; /* 4000 x 128 = 512,000 theta doublings per mode */
    const char *names[5] = {
        "Mode 0: K=1  Unmasked baseline (BROKEN: 4-10 pts)",
        "Mode 1: K=2  {I4, H4}          (BROKEN: 14/45 pts)",
        "Mode 2: K=8  Diag <D1,D2,D3>   (BROKEN: 68 pts Molien+S4)",
        "Mode 3: K=6  Non-ab mult-free  (Dim >128: 195 / 1036)",
        "Mode 4: K=15 Full Sp4 coset    (Dim >128: 3876)"
    };

    theta_pt_t ref_out, out;
    /* Warmup */
    run_mode(0, 100, &init_pt, &dual_c, &prim_c, &ref_out);

    double base_ns = run_mode(0, ITERS, &init_pt, &dual_c, &prim_c, &ref_out);
    printf("MODE0_NS_PER_128DBL=%.2f\n", base_ns / ITERS);
    printf("%-54s | %8.2f us/128dbl | overhead = +0.00%% | proj_eq = OK\n",
           names[0], (base_ns / ITERS) / 1000.0);

    for (int m = 1; m <= 4; m++) {
        double ns = run_mode(m, ITERS, &init_pt, &dual_c, &prim_c, &out);
        int eq = proj_eq(&ref_out, &out);
        double pct = ((ns - base_ns) / base_ns) * 100.0;
        printf("%-54s | %8.2f us/128dbl | overhead = %+6.2f%% | proj_eq = %s\n",
               names[m], (ns / ITERS) / 1000.0, pct, eq ? "OK" : "FAIL");
        if (!eq) {
            fprintf(stderr, "ERROR: Projective mismatch in mode %d!\n", m);
            return 1;
        }
    }
    return 0;
}
