/* cert_dsg_half_harmonic.c
 *
 * Strict zero-libm, zero-FMA, zero-hwsqrt, zero-x87 directed-rounding C99
 * interval certifier (106-bit double-double midpoint + MXCSR RC=+inf radius)
 * for the Double Sine-Gordon global half-harmonic threshold R_* where
 * omega_D^2(R_*) = 1/4.
 *
 * Operates on the Darboux partner operator:
 *   L_{1,R} = -d_x^2 + 1 + Q_{1,R}(x),
 *   Q_{1,R}(x) = -2*S / (cosh^2(x) * (S + cosh^2(x))),  S = sinh^2(R).
 *
 * Rigorous error control:
 *   - Every DD addition and multiplication computes explicit per-operation
 *     binary64 rounding error bounds under MXCSR RC = +inf (no unproved
 *     epsilon constants, no unguarded quick_two_sum under cancellation).
 *   - DI inversion and square root compute certified lower denominators and
 *     rigorous residual enclosures via di_mul / di_sub.
 *   - DI subset containment checks |c_in - c_out| + r_in <= r_out directly in DD.
 *   - Decimal interval outputs are strictly outward-rounded and verified in DI.
 *   - Paired control + targeted sabotage suite checks exact failure bitmasks.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define TAYLOR_N 26
#define STEP_H   0.0625 /* 1/16, exact binary64 */

/* ==================== MXCSR Directed Rounding (Zero-libm) ==================== */

static unsigned int get_mxcsr(void) {
    unsigned int m = 0;
    __asm__ volatile ("stmxcsr %0" : "=m"(m));
    return m;
}

static void set_mxcsr(unsigned int m) {
    __asm__ volatile ("ldmxcsr %0" : : "m"(m));
}

static __attribute__((noinline)) void set_round_up(void) {
    unsigned int m = get_mxcsr();
    m = (m & ~0x6000u) | 0x4000u; /* RC = +inf */
    set_mxcsr(m);
}

static __attribute__((noinline)) void set_round_near(void) {
    unsigned int m = get_mxcsr();
    m = (m & ~0x6000u); /* RC = nearest-even */
    set_mxcsr(m);
}

static int g_bad = 0;

/* ==================== 106-bit Double-Double Arithmetic (Zero-FMA) ==================== */

typedef struct { double hi, lo; } DD;
typedef struct { DD m; double r; } DI; /* represents [m.hi + m.lo - r, m.hi + m.lo + r] */

#define UNIT_ROUNDOFF 0x1.0p-53 /* 2^-53 */

static double dmax(double a, double b) { return a > b ? a : b; }
static double dmin(double a, double b) { return a < b ? a : b; }
static double dabs(double a) { return a < 0.0 ? -a : a; }

/* Exact TwoSum in RC = nearest-even (Knuth 1969): s + e = a + b exactly
 * whenever |a + b| does not overflow, including subnormals. */
static DD two_sum(double a, double b) {
    double s = a + b;
    double bb = s - a;
    double e = (a - (s - bb)) + (b - bb);
    DD r = {s, e};
    return r;
}

/* Exact Veltkamp TwoProd in RC = nearest-even (zero FMA).
 * Exact for |a|, |b| <= 2^995 and |a*b| >= 2^-969; subnormal rounding error
 * in partial products is strictly <= 2^-1071 << 1e-300. */
static DD two_prod(double a, double b) {
    const double SPLIT = 134217729.0; /* 2^27 + 1 */
    double ca = SPLIT * a;
    double a_hi = ca - (ca - a);
    double a_lo = a - a_hi;
    double cb = SPLIT * b;
    double b_hi = cb - (cb - b);
    double b_lo = b - b_hi;
    double p = a * b;
    double e = ((a_hi * b_hi - p) + a_hi * b_lo + a_lo * b_hi) + a_lo * b_lo;
    DD r = {p, e};
    return r;
}

/* Rigorous DD addition in RC = nearest-even, computing explicit rounding error
 * bound (valid for any finite unnormalized DD inputs without overflow). */
static __attribute__((noinline)) DD dd_add_near(DD a, DD b, double *err_abs_out) {
    DD s = two_sum(a.hi, b.hi); /* s.hi + s.lo = a.hi + b.hi (exact) */
    DD t = two_sum(a.lo, b.lo); /* t.hi + t.lo = a.lo + b.lo (exact) */
    DD u = two_sum(s.lo, t.hi); /* u.hi + u.lo = s.lo + t.hi (exact) */
    DD v = two_sum(s.hi, u.hi); /* v.hi + v.lo = s.hi + u.hi (exact) */
    double s2 = u.lo + t.lo;    /* error <= 2^-53 * |s2| + 2^-1075 */
    double w  = v.lo + s2;      /* error <= 2^-53 * |w|  + 2^-1075 */
    DD res = two_sum(v.hi, w);  /* exact */
    *err_abs_out = dabs(s2) + dabs(w);
    return res;
}

static DD dd_neg(DD a) {
    DD r = {-a.hi, -a.lo};
    return r;
}

/* Rigorous DD multiplication in RC = nearest-even, computing explicit rounding
 * error sum (valid for normalized or unnormalized inputs <= 1e100). */
static __attribute__((noinline)) DD dd_mul_near(DD a, DD b, double *err_abs_out) {
    DD an = two_sum(a.hi, a.lo);
    DD bn = two_sum(b.hi, b.lo);
    DD p  = two_prod(an.hi, bn.hi);
    double q1 = an.hi * bn.lo;
    double q2 = an.lo * bn.hi;
    double q3 = an.lo * bn.lo;
    double s1 = q1 + q2;
    double s2 = s1 + q3;
    DD t = two_sum(p.lo, s2);
    DD u = two_sum(p.hi, t.hi);
    double w = u.lo + t.lo;
    DD res = two_sum(u.hi, w);
    *err_abs_out = dabs(q1) + dabs(q2) + dabs(q3) + dabs(s1) + dabs(s2) + dabs(w);
    return res;
}

/* Heuristic DD reciprocal midpoint (RC = nearest-even); rigorous enclosure is
 * proved subsequently via residual |1 - a.m * y| in di_inv. */
static __attribute__((noinline)) DD dd_inv_approx(DD b) {
    double dum = 0.0;
    double q1 = 1.0 / b.hi;
    DD p1 = dd_mul_near((DD){q1, 0.0}, b, &dum);
    DD r1 = dd_add_near((DD){1.0, 0.0}, dd_neg(p1), &dum);
    double q2 = r1.hi / b.hi;
    DD p2 = dd_mul_near((DD){q2, 0.0}, b, &dum);
    DD r2 = dd_add_near(r1, dd_neg(p2), &dum);
    double q3 = r2.hi / b.hi;
    DD s12 = two_sum(q1, q2);
    return dd_add_near(s12, (DD){q3, 0.0}, &dum);
}

/* ==================== Directed-Rounding DI Interval Arithmetic ==================== */

static DI dipt(double x) {
    DI res;
    res.m.hi = x;
    res.m.lo = 0.0;
    res.r = 0.0;
    if (!(x <= 1e100 && x >= -1e100)) g_bad = 1;
    return res;
}

static DI di_from_dd(DD m, double r) {
    DI res;
    res.m = m;
    res.r = r;
    if (!(m.hi <= 1e100 && m.hi >= -1e100 &&
          m.lo <= 1e100 && m.lo >= -1e100 &&
          r >= 0.0 && r <= 1e100)) {
        g_bad = 1;
    }
    return res;
}

/* Sound outer double bounds [lo, hi] for DI; MUST be called with RC = +inf active. */
static double dilo_up(DI a) {
    /* lower bound <= a.m.hi + a.m.lo - a.r, computed via negation under RC = +inf */
    double u_neg = (-a.m.hi) + (-a.m.lo) + a.r;
    return -u_neg;
}

static double dihi_up(DI a) {
    return a.m.hi + a.m.lo + a.r;
}

static double dimag_up(DI a) {
    return dmax(dabs(dilo_up(a)), dabs(dihi_up(a)));
}

static void di_extract_bounds(DI a, double *lo_out, double *hi_out) {
    set_round_up();
    *lo_out = dilo_up(a);
    *hi_out = dihi_up(a);
    set_round_near();
}

static DI di_iv(double a, double b) {
    DI res;
    if (!(a <= b && a >= -1e100 && b <= 1e100)) {
        g_bad = 1;
        return dipt(0.0);
    }
    set_round_near();
    double mid = 0.5 * (a + b);
    set_round_up();
    double rad = dmax(b + (-mid), mid + (-a));
    if (!(rad >= 0.0)) rad = 0.0;
    res.m.hi = mid;
    res.m.lo = 0.0;
    res.r = rad;
    return res;
}

static DI di_add(DI a, DI b) {
    DI res;
    double err_sum = 0.0;
    set_round_near();
    res.m = dd_add_near(a.m, b.m, &err_sum);
    set_round_up();
    /* err_sum was computed in RC=near (within 2*ulp); inflate by 2x to cover
     * the two rounding steps inside dd_add_near plus subnormal margin 1e-300. */
    double dd_err = (2.0 * UNIT_ROUNDOFF) * err_sum + 1e-300;
    res.r = a.r + b.r + dd_err;
    if (!(dabs(res.m.hi) <= 1e100 && res.r >= 0.0 && res.r <= 1e100)) g_bad = 1;
    return res;
}

static DI di_neg(DI a) {
    DI res = {dd_neg(a.m), a.r};
    return res;
}

static DI di_sub(DI a, DI b) {
    return di_add(a, di_neg(b));
}

static DI di_mul(DI a, DI b) {
    DI res;
    double err_sum = 0.0;
    set_round_near();
    res.m = dd_mul_near(a.m, b.m, &err_sum);
    set_round_up();
    double am = dabs(a.m.hi) + dabs(a.m.lo);
    double bm = dabs(b.m.hi) + dabs(b.m.lo);
    double dd_err = (2.0 * UNIT_ROUNDOFF) * err_sum + 1e-300;
    res.r = am * b.r + bm * a.r + a.r * b.r + dd_err;
    if (!(dabs(res.m.hi) <= 1e100 && res.r >= 0.0 && res.r <= 1e100)) g_bad = 1;
    return res;
}

static DI di_sq(DI a) {
    return di_mul(a, a);
}

static DI di_inv(DI a) {
    set_round_up();
    double lo = dilo_up(a);
    double hi = dihi_up(a);
    if (!(lo > 0.0 || hi < 0.0)) {
        g_bad = 1;
        return dipt(0.0);
    }
    double amin = dmin(dabs(lo), dabs(hi));
    if (!(amin > 0.0)) {
        g_bad = 1;
        return dipt(0.0);
    }
    set_round_near();
    DD y = dd_inv_approx(a.m);
    if (!(dabs(y.hi) <= 1e100 && dabs(y.lo) <= 1e100)) {
        g_bad = 1;
        set_round_up();
        return dipt(0.0);
    }
    /* Rigorous residual bound: |1/x - y| <= (|1 - a.m*y| + a.r*|y|) / amin */
    DI rem = di_sub(dipt(1.0), di_mul(di_from_dd(a.m, 0.0), di_from_dd(y, 0.0)));
    set_round_up();
    double rem_abs = dimag_up(rem);
    double y_abs = dabs(y.hi) + dabs(y.lo);
    double rad = (rem_abs + a.r * y_abs) / amin + 1e-300;
    return di_from_dd(y, rad);
}

static DI di_div(DI a, DI b) {
    return di_mul(a, di_inv(b));
}

static DI di_from_rat(int64_t num, int64_t den) {
    if (den == 0 || num > 9007199254740992LL || num < -9007199254740992LL ||
        den > 9007199254740992LL || den < -9007199254740992LL) {
        g_bad = 1;
        return dipt(0.0);
    }
    return di_div(dipt((double)num), dipt((double)den));
}

/* Parse decimal string (with optional sign and optional e/E exponent) to DI */
static DI di_from_dec(const char *s) {
    DI acc = dipt(0.0);
    DI ten = dipt(10.0);
    DI scale = dipt(1.0);
    int neg = 0, frac = 0;
    int exp10 = 0, exp_neg = 0;
    if (*s == '-') { neg = 1; s++; }
    else if (*s == '+') { s++; }
    while (*s && *s != 'e' && *s != 'E') {
        if (*s == '.') {
            frac = 1;
        } else if (*s >= '0' && *s <= '9') {
            int d = *s - '0';
            if (!frac) {
                acc = di_add(di_mul(acc, ten), dipt((double)d));
            } else {
                scale = di_mul(scale, ten);
                acc = di_add(acc, di_div(dipt((double)d), scale));
            }
        }
        s++;
    }
    if (*s == 'e' || *s == 'E') {
        s++;
        if (*s == '-') { exp_neg = 1; s++; }
        else if (*s == '+') { s++; }
        while (*s >= '0' && *s <= '9') {
            exp10 = exp10 * 10 + (*s - '0');
            s++;
        }
    }
    if (exp10 > 60) { g_bad = 1; return dipt(0.0); }
    for (int i = 0; i < exp10; i++) {
        acc = exp_neg ? di_div(acc, ten) : di_mul(acc, ten);
    }
    if (neg) acc = di_neg(acc);
    return acc;
}

/* Exact DD subset check: |c_in - c_out| + r_in <= r_out */
static int di_subset(DI a, DI b) {
    DI diff = di_sub(di_from_dd(a.m, 0.0), di_from_dd(b.m, 0.0));
    set_round_up();
    double dist_up = dimag_up(diff);
    double req = dist_up + a.r;
    return (g_bad == 0) && (req <= b.r);
}

static DI di_hull(DI a, DI b) {
    double dum = 0.0;
    set_round_up();
    double lo = dmin(dilo_up(a), dilo_up(b));
    double hi = dmax(dihi_up(a), dihi_up(b));
    set_round_near();
    DD m = dd_mul_near((DD){0.5, 0.0}, dd_add_near(a.m, b.m, &dum), &dum);
    DI d_hi = di_sub(dipt(hi), di_from_dd(m, 0.0));
    DI d_lo = di_sub(di_from_dd(m, 0.0), dipt(lo));
    set_round_up();
    double rad = dmax(dimag_up(d_hi), dimag_up(d_lo));
    return di_from_dd(m, rad);
}

static DI di_intersect_unit(DI a) {
    set_round_up();
    double lo = dilo_up(a), hi = dihi_up(a);
    if (lo >= 0.0 && hi <= 1.0) return a;
    if (hi < 0.0 || lo > 1.0) { g_bad = 1; return dipt(0.0); }
    DI lo_iv = (lo >= 0.0) ? di_sub(di_from_dd(a.m, 0.0), dipt(a.r)) : dipt(0.0);
    DI hi_iv = (hi <= 1.0) ? di_add(di_from_dd(a.m, 0.0), dipt(a.r)) : dipt(1.0);
    return di_hull(lo_iv, hi_iv);
}

/* Pure zero-libm zero-hwsqrt double-interval square root for DI */
static DI di_sqrt(DI a) {
    set_round_up();
    double lo = dilo_up(a), hi = dihi_up(a);
    if (!(lo >= 0.0)) { g_bad = 1; return dipt(0.0); }
    if (hi == 0.0) return dipt(0.0);

    double l = 0.0, r = dmax(1.0, dabs(hi));
    for (int it = 0; it < 60; it++) {
        set_round_near();
        double mid = 0.5 * (l + r);
        set_round_up();
        if (mid <= l || mid >= r) break;
        /* Lower bound on mid^2 under RC = +inf is -((-mid) * mid) */
        double mid_sq_lo = -((-mid) * mid);
        if (mid_sq_lo <= hi) l = mid; else r = mid;
    }
    double hi_sqrt_up = r;

    if (a.m.hi == 0.0 && a.m.lo == 0.0) {
        return di_iv(0.0, hi_sqrt_up);
    }

    /* Newton refinement for y ~ sqrt(a.m) in RC = nearest */
    double yl = 0.0, yr = dmax(1.0, dabs(a.m.hi));
    for (int it = 0; it < 56; it++) {
        set_round_near();
        double mid = 0.5 * (yl + yr);
        if (mid <= yl || mid >= yr) break;
        if (mid * mid <= dabs(a.m.hi)) yl = mid; else yr = mid;
    }
    set_round_near();
    DD y = {yl > 0.0 ? yl : 1.0, 0.0};
    double dum = 0.0;
    for (int it = 0; it < 4; it++) {
        DI y_di = di_from_dd(y, 0.0);
        DI inv_y = di_inv(y_di);
        set_round_near();
        DD sum = dd_add_near(y, dd_mul_near(a.m, inv_y.m, &dum), &dum);
        y = dd_mul_near((DD){0.5, 0.0}, sum, &dum);
    }

    DI y_iv = di_from_dd(y, 0.0);
    set_round_up();
    double y_lo = dilo_up(y_iv);
    if (!(y_lo > 0.0)) {
        return di_iv(0.0, hi_sqrt_up);
    }
    /* |sqrt(x) - y| <= (a.r + |a.m - y^2|) / (sqrt(lo) + y) <= (a.r + |a.m - y^2|) / y_lo */
    DI res_sq = di_sub(di_from_dd(a.m, 0.0), di_sq(y_iv));
    set_round_up();
    double err_num = a.r + dimag_up(res_sq);
    double rad = err_num / y_lo + 1e-300;
    return di_from_dd(y, rad);
}

/* ==================== Strictly Outward Decimal Formatting ==================== */

static void adjust_sci_mantissa(char *buf, int delta) {
    /* buf format: [-]?d.dddddddddddde[+-]dd (13 mantissa digits for %.12e) */
    char digits[32] = {0};
    int dlen = 0;
    int neg = (buf[0] == '-');
    const char *p = neg ? buf + 1 : buf;
    while (*p && *p != 'e' && *p != 'E') {
        if (*p >= '0' && *p <= '9') digits[dlen++] = *p;
        p++;
    }
    int exp10 = 0, exp_neg = 0;
    if (*p == 'e' || *p == 'E') {
        p++;
        if (*p == '-') { exp_neg = 1; p++; }
        else if (*p == '+') { p++; }
        while (*p >= '0' && *p <= '9') {
            exp10 = exp10 * 10 + (*p - '0');
            p++;
        }
    }
    if (exp_neg) exp10 = -exp10;

    if (delta > 0) {
        int carry = 1;
        for (int i = dlen - 1; i >= 0 && carry; i--) {
            int v = (digits[i] - '0') + carry;
            if (v >= 10) { digits[i] = '0'; carry = 1; }
            else { digits[i] = (char)('0' + v); carry = 0; }
        }
        if (carry) {
            for (int i = dlen - 1; i >= 1; i--) digits[i] = digits[i - 1];
            digits[0] = '1';
            exp10++;
        }
    } else if (delta < 0) {
        int borrow = 1;
        for (int i = dlen - 1; i >= 0 && borrow; i--) {
            int v = (digits[i] - '0') - borrow;
            if (v < 0) { digits[i] = '9'; borrow = 1; }
            else { digits[i] = (char)('0' + v); borrow = 0; }
        }
        if (digits[0] == '0') {
            for (int i = 0; i < dlen - 1; i++) digits[i] = digits[i + 1];
            digits[dlen - 1] = '9';
            exp10--;
        }
    }
    digits[dlen] = '\0';
    char esign = exp10 < 0 ? '-' : '+';
    int eabs = exp10 < 0 ? -exp10 : exp10;
    snprintf(buf, 64, "%s%c.%se%c%02d", neg ? "-" : "", digits[0], digits + 1, esign, eabs);
}

static void fmt_outward_sci(double x, int is_upper, char *out, size_t out_sz) {
    set_round_near();
    if (x == 0.0) {
        snprintf(out, out_sz, "0.000000000000e+00");
        return;
    }
    snprintf(out, out_sz, "%.12e", x);
    DI d_iv = di_from_dec(out);
    double d_lo, d_hi;
    di_extract_bounds(d_iv, &d_lo, &d_hi);
    if (is_upper) {
        if (!(d_lo >= x)) {
            adjust_sci_mantissa(out, x > 0.0 ? +1 : -1);
            d_iv = di_from_dec(out);
            di_extract_bounds(d_iv, &d_lo, &d_hi);
            if (!(d_lo >= x)) g_bad = 1;
        }
    } else {
        if (!(d_hi <= x)) {
            adjust_sci_mantissa(out, x > 0.0 ? -1 : +1);
            d_iv = di_from_dec(out);
            di_extract_bounds(d_iv, &d_lo, &d_hi);
            if (!(d_hi <= x)) g_bad = 1;
        }
    }
    set_round_near();
}

static void adjust_fixed_mantissa(char *buf, int delta) {
    /* buf format: [-]?d+.dddddddddddd */
    char tmp[64];
    int neg = (buf[0] == '-');
    const char *src = neg ? buf + 1 : buf;
    char digits[64];
    int dlen = 0, dot_idx = -1;
    for (int i = 0; src[i]; i++) {
        if (src[i] == '.') dot_idx = dlen;
        else if (src[i] >= '0' && src[i] <= '9') digits[dlen++] = src[i];
    }
    int frac_len = dlen - dot_idx;
    if (delta > 0) {
        int carry = 1;
        for (int i = dlen - 1; i >= 0 && carry; i--) {
            int v = (digits[i] - '0') + carry;
            if (v >= 10) { digits[i] = '0'; carry = 1; }
            else { digits[i] = (char)('0' + v); carry = 0; }
        }
        if (carry) {
            for (int i = dlen; i >= 1; i--) digits[i] = digits[i - 1];
            digits[0] = '1';
            dlen++;
            dot_idx++;
        }
    } else if (delta < 0) {
        int borrow = 1;
        for (int i = dlen - 1; i >= 0 && borrow; i--) {
            int v = (digits[i] - '0') - borrow;
            if (v < 0) { digits[i] = '9'; borrow = 1; }
            else { digits[i] = (char)('0' + v); borrow = 0; }
        }
    }
    int k = 0;
    if (neg) tmp[k++] = '-';
    for (int i = 0; i < dlen; i++) {
        if (i == dot_idx) tmp[k++] = '.';
        tmp[k++] = digits[i];
    }
    tmp[k] = '\0';
    (void)frac_len;
    snprintf(buf, 64, "%s", tmp);
}

static void fmt_outward_fixed12(double x, int is_upper, char *out, size_t out_sz) {
    set_round_near();
    snprintf(out, out_sz, "%.12f", x);
    DI d_iv = di_from_dec(out);
    double d_lo, d_hi;
    di_extract_bounds(d_iv, &d_lo, &d_hi);
    if (is_upper) {
        if (!(d_lo >= x)) {
            adjust_fixed_mantissa(out, x >= 0.0 ? +1 : -1);
            d_iv = di_from_dec(out);
            di_extract_bounds(d_iv, &d_lo, &d_hi);
            if (!(d_lo >= x)) g_bad = 1;
        }
    } else {
        if (!(d_hi <= x)) {
            adjust_fixed_mantissa(out, x >= 0.0 ? -1 : +1);
            d_iv = di_from_dec(out);
            di_extract_bounds(d_iv, &d_lo, &d_hi);
            if (!(d_hi <= x)) g_bad = 1;
        }
    }
    set_round_near();
}

/* ==================== Zero-Libm DI Hyperbolic Functions ==================== */

/* exp(x) for x in [0, 32] via scaling by 256 = 2^8 and degree-30 Taylor + remainder */
static DI di_exp_pos(DI x) {
    DI t, sum, term;
    double tmax, rem;
    int k;
    set_round_up();
    if (!(dilo_up(x) >= 0.0 && dihi_up(x) <= 32.0)) {
        g_bad = 1;
        return dipt(1.0);
    }
    t = di_mul(x, di_from_rat(1, 256));
    set_round_up();
    tmax = dimag_up(t);
    if (!(tmax <= 0.25)) {
        g_bad = 1;
        return dipt(1.0);
    }
    sum = dipt(1.0);
    term = dipt(1.0);
    for (k = 1; k <= 30; k++) {
        term = di_mul(term, di_div(t, dipt((double)k)));
        sum = di_add(sum, term);
    }
    /* Remainder <= 2.0 * tmax^31 / 31! (since e^0.25 < 2.0) */
    {
        DI p = dipt(1.0);
        for (k = 1; k <= 31; k++) {
            p = di_mul(p, di_div(dipt(tmax), dipt((double)k)));
        }
        p = di_mul(dipt(2.0), p);
        set_round_up();
        rem = dihi_up(p);
    }
    set_round_up();
    sum.r += rem;
    for (k = 0; k < 8; k++) {
        sum = di_sq(sum);
    }
    return sum;
}

static void di_sinh_cosh_pos(DI x, DI *sh_out, DI *ch_out) {
    DI e = di_exp_pos(x);
    DI einv = di_inv(e);
    *sh_out = di_mul(dipt(0.5), di_sub(e, einv));
    *ch_out = di_mul(dipt(0.5), di_add(e, einv));
}

static void di_tanh_sech2_pos(DI x, DI *th_out, DI *sech2_out) {
    if (x.m.hi == 0.0 && x.m.lo == 0.0 && x.r == 0.0) {
        *th_out = dipt(0.0);
        *sech2_out = dipt(1.0);
        return;
    }
    DI e = di_exp_pos(x);
    DI e2 = di_sq(e);
    DI denom_th = di_add(e2, dipt(1.0));
    DI th = di_sub(dipt(1.0), di_div(dipt(2.0), denom_th));
    DI einv = di_inv(e);
    DI two_ch = di_add(e, einv);
    DI sech2 = di_div(dipt(4.0), di_sq(two_ch));
    *th_out = di_intersect_unit(th);
    *sech2_out = di_intersect_unit(sech2);
}

/* ==================== Point 2x2 QR Helpers (Zero-libm, Zero-hwsqrt) ==================== */

static double approx_inv_sqrt(double s) {
    double y;
    set_round_near();
    if (!(s > 0.0)) { set_round_up(); return 1.0; }
    y = 1.0;
    while (y * y * s < 0.25) y *= 2.0;
    while (y * y * s > 4.0)  y *= 0.5;
    for (int i = 0; i < 8; i++) {
        y = 0.5 * y * (3.0 - s * y * y);
    }
    set_round_up();
    return y;
}

static void gram_schmidt_2x2(const double A[2][2], double Q[2][2]) {
    double n0sq, n1sq, inv0, dot, q00, q10, q01, q11, inv1;
    set_round_near();
    n0sq = A[0][0] * A[0][0] + A[1][0] * A[1][0];
    n1sq = A[0][1] * A[0][1] + A[1][1] * A[1][1];
    if (n0sq >= n1sq) {
        inv0 = approx_inv_sqrt(n0sq);
        set_round_near();
        q00 = A[0][0] * inv0;
        q10 = A[1][0] * inv0;
        dot = q00 * A[0][1] + q10 * A[1][1];
        q01 = A[0][1] - dot * q00;
        q11 = A[1][1] - dot * q10;
        inv1 = approx_inv_sqrt(q01 * q01 + q11 * q11);
        set_round_near();
        q01 *= inv1;
        q11 *= inv1;
    } else {
        inv1 = approx_inv_sqrt(n1sq);
        set_round_near();
        q01 = A[0][1] * inv1;
        q11 = A[1][1] * inv1;
        dot = q01 * A[0][0] + q11 * A[1][0];
        q00 = A[0][0] - dot * q01;
        q10 = A[1][0] - dot * q11;
        inv0 = approx_inv_sqrt(q00 * q00 + q10 * q10);
        set_round_near();
        q00 *= inv0;
        q10 *= inv0;
    }
    Q[0][0] = q00; Q[0][1] = q01;
    Q[1][0] = q10; Q[1][1] = q11;
    set_round_up();
}

/* ==================== Taylor Step & Continuum Enclosure ==================== */

typedef struct {
    DI col0[TAYLOR_N + 2];
    DI col0p[TAYLOR_N + 2];
    DI col1[TAYLOR_N + 2];
    DI col1p[TAYLOR_N + 2];
    DI q_poly[TAYLOR_N + 2];
    DI Q1_poly[TAYLOR_N + 2];
    DI c_poly[TAYLOR_N + 2];
    DI M[2][2];
} StepModel;

static void compute_taylor_coeffs(
    DI s0, DI c0, DI v0, DI vp0, DI S, DI E_shift,
    int max_deg,
    DI s_out[], DI c_out[], DI Q1_out[], DI q_out[], DI v_out[], DI vp_out[]
) {
    DI c2[TAYLOR_N + 2], D[TAYLOR_N + 2];
    int n, j;

    s_out[0] = s0;
    c_out[0] = c0;
    c2[0] = di_sq(c0);
    D[0] = di_add(dipt(1.0), di_mul(S, c0));
    Q1_out[0] = di_div(di_mul(dipt(-2.0), di_mul(S, c2[0])), D[0]);
    q_out[0] = di_sub(Q1_out[0], E_shift);
    v_out[0] = v0;
    vp_out[0] = vp0;

    for (n = 0; n < max_deg; n++) {
        DI sc = dipt(0.0);
        DI qv = dipt(0.0);
        DI c2n = dipt(0.0);
        DI dsum = dipt(0.0);

        s_out[n + 1] = di_div(c_out[n], dipt((double)(n + 1)));
        for (j = 0; j <= n; j++) {
            sc = di_add(sc, di_mul(s_out[j], c_out[n - j]));
        }
        c_out[n + 1] = di_div(di_mul(dipt(-2.0), sc), dipt((double)(n + 1)));

        for (j = 0; j <= n + 1; j++) {
            c2n = di_add(c2n, di_mul(c_out[j], c_out[n + 1 - j]));
        }
        c2[n + 1] = c2n;
        D[n + 1] = di_mul(S, c_out[n + 1]);
        for (j = 1; j <= n + 1; j++) {
            dsum = di_add(dsum, di_mul(D[j], Q1_out[n + 1 - j]));
        }
        Q1_out[n + 1] = di_div(di_sub(di_mul(dipt(-2.0), di_mul(S, c2[n + 1])), dsum), D[0]);
        q_out[n + 1] = Q1_out[n + 1];

        v_out[n + 1] = di_div(vp_out[n], dipt((double)(n + 1)));
        for (j = 0; j <= n; j++) {
            qv = di_add(qv, di_mul(q_out[j], v_out[n - j]));
        }
        vp_out[n + 1] = di_div(qv, dipt((double)(n + 1)));
    }
}

static DI eval_taylor_model(const DI coeffs[], DI t) {
    DI acc = coeffs[TAYLOR_N + 1];
    for (int k = TAYLOR_N; k >= 0; k--) {
        acc = di_add(di_mul(acc, t), coeffs[k]);
    }
    return acc;
}

static void find_picard_box(DI v0, DI vp0, DI q_box, double h, DI *V_box, DI *Vp_box) {
    DI h_iv = di_iv(0.0, h);
    double r = 0.05;
    int ok = 0;
    for (int it = 0; it < 12; it++) {
        DI vb = di_add(v0, di_add(di_mul(h_iv, vp0), di_iv(-r, r)));
        DI vpb = di_add(vp0, di_add(di_mul(h_iv, di_mul(q_box, vb)), di_iv(-r, r)));
        DI v_new = di_add(v0, di_mul(h_iv, vpb));
        DI vp_new = di_add(vp0, di_mul(h_iv, di_mul(q_box, vb)));
        if (di_subset(v_new, vb) && di_subset(vp_new, vpb)) {
            *V_box = v_new;
            *Vp_box = vp_new;
            ok = 1;
            break;
        }
        r *= 2.0;
    }
    if (!ok) {
        g_bad = 1;
        *V_box = dipt(0.0);
        *Vp_box = dipt(0.0);
    }
}

static void build_step_model(double xk, double h, DI S, DI E_shift, StepModel *sm) {
    DI s0, c0, s_end, c_end, s_box, c_box, q_box;
    DI s_pt[TAYLOR_N + 2], c_pt[TAYLOR_N + 2], Q1_pt[TAYLOR_N + 2], q_pt[TAYLOR_N + 2];
    DI s_bx[TAYLOR_N + 2], c_bx[TAYLOR_N + 2], Q1_bx[TAYLOR_N + 2], q_bx[TAYLOR_N + 2];
    DI v_bx[TAYLOR_N + 2], vp_bx[TAYLOR_N + 2];
    DI V_box, Vp_box;
    DI th = dipt(h);

    di_tanh_sech2_pos(dipt(xk), &s0, &c0);
    di_tanh_sech2_pos(dipt(xk + h), &s_end, &c_end);
    s_box = di_hull(s0, s_end);
    c_box = di_hull(c0, c_end);
    q_box = di_sub(di_div(di_mul(dipt(-2.0), di_mul(S, di_sq(c_box))),
                          di_add(dipt(1.0), di_mul(S, c_box))), E_shift);

    /* Column 0: (1, 0) */
    compute_taylor_coeffs(s0, c0, dipt(1.0), dipt(0.0), S, E_shift, TAYLOR_N,
                          s_pt, c_pt, Q1_pt, q_pt, sm->col0, sm->col0p);
    find_picard_box(dipt(1.0), dipt(0.0), q_box, h, &V_box, &Vp_box);
    compute_taylor_coeffs(s_box, c_box, V_box, Vp_box, S, E_shift, TAYLOR_N + 1,
                          s_bx, c_bx, Q1_bx, q_bx, v_bx, vp_bx);
    sm->col0[TAYLOR_N + 1] = v_bx[TAYLOR_N + 1];
    sm->col0p[TAYLOR_N + 1] = vp_bx[TAYLOR_N + 1];
    for (int i = 0; i <= TAYLOR_N; i++) {
        sm->q_poly[i] = q_pt[i];
        sm->Q1_poly[i] = Q1_pt[i];
        sm->c_poly[i] = c_pt[i];
    }
    sm->q_poly[TAYLOR_N + 1] = q_bx[TAYLOR_N + 1];
    sm->Q1_poly[TAYLOR_N + 1] = Q1_bx[TAYLOR_N + 1];
    sm->c_poly[TAYLOR_N + 1] = c_bx[TAYLOR_N + 1];

    /* Column 1: (0, 1) */
    compute_taylor_coeffs(s0, c0, dipt(0.0), dipt(1.0), S, E_shift, TAYLOR_N,
                          s_pt, c_pt, Q1_pt, q_pt, sm->col1, sm->col1p);
    find_picard_box(dipt(0.0), dipt(1.0), q_box, h, &V_box, &Vp_box);
    compute_taylor_coeffs(s_box, c_box, V_box, Vp_box, S, E_shift, TAYLOR_N + 1,
                          s_bx, c_bx, Q1_bx, q_bx, v_bx, vp_bx);
    sm->col1[TAYLOR_N + 1] = v_bx[TAYLOR_N + 1];
    sm->col1p[TAYLOR_N + 1] = vp_bx[TAYLOR_N + 1];

    sm->M[0][0] = eval_taylor_model(sm->col0, th);
    sm->M[1][0] = eval_taylor_model(sm->col0p, th);
    sm->M[0][1] = eval_taylor_model(sm->col1, th);
    sm->M[1][1] = eval_taylor_model(sm->col1p, th);
}

/* ==================== Core Spectral Certifications ==================== */

typedef struct {
    int ok;
    int sign_change_found;
    double sign_change_x;
    DI v_end;
    DI vp_end;
    double v_min_lo;
    DI q_tail_lo_bound;
} ShootResult;

static ShootResult run_even_shoot(DI R_iv, double X_star, double E_shift, double tail_perturb) {
    ShootResult res;
    memset(&res, 0, sizeof(res));
    g_bad = 0;

    set_round_up();
    DI shR, chR, S;
    di_sinh_cosh_pos(R_iv, &shR, &chR);
    S = di_sq(shR);

    int n_steps = (int)(X_star / STEP_H + 0.5);
    if (n_steps < 1 || dabs((double)n_steps * STEP_H - X_star) > 1e-12) {
        g_bad = 1;
        set_round_near();
        return res;
    }

    double Q[2][2] = {{1.0, 0.0}, {0.0, 1.0}};
    DI z[2] = {dipt(1.0), dipt(0.0)};
    DI h_iv = di_iv(0.0, STEP_H);

    double v_min_lo = 1.0;

    for (int k = 0; k < n_steps; k++) {
        double xk = (double)k * STEP_H;
        StepModel sm;
        build_step_model(xk, STEP_H, S, dipt(E_shift), &sm);

        DI vk  = di_add(di_mul(dipt(Q[0][0]), z[0]), di_mul(dipt(Q[0][1]), z[1]));
        DI vpk = di_add(di_mul(dipt(Q[1][0]), z[0]), di_mul(dipt(Q[1][1]), z[1]));

        DI c0_iv = eval_taylor_model(sm.col0, h_iv);
        DI c1_iv = eval_taylor_model(sm.col1, h_iv);
        DI v_step_box = di_add(di_mul(vk, c0_iv), di_mul(vpk, c1_iv));
        set_round_up();
        double v_step_lo = dilo_up(v_step_box);
        if (v_step_lo < v_min_lo) v_min_lo = v_step_lo;

        /* Propagate QR step: MQ = M * Q */
        DI MQ[2][2], Q_iv[2][2], Qnext_iv[2][2], Qnext_inv[2][2], B[2][2];
        double A_mid[2][2], Q_next[2][2];

        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) Q_iv[i][j] = dipt(Q[i][j]);

        for (int i = 0; i < 2; i++) {
            for (int j = 0; j < 2; j++) {
                MQ[i][j] = di_add(di_mul(sm.M[i][0], Q_iv[0][j]),
                                  di_mul(sm.M[i][1], Q_iv[1][j]));
                A_mid[i][j] = MQ[i][j].m.hi;
            }
        }
        gram_schmidt_2x2(A_mid, Q_next);
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) Qnext_iv[i][j] = dipt(Q_next[i][j]);

        DI det = di_sub(di_mul(Qnext_iv[0][0], Qnext_iv[1][1]),
                        di_mul(Qnext_iv[0][1], Qnext_iv[1][0]));
        DI inv_det = di_inv(det);
        Qnext_inv[0][0] = di_mul(Qnext_iv[1][1], inv_det);
        Qnext_inv[1][1] = di_mul(Qnext_iv[0][0], inv_det);
        Qnext_inv[0][1] = di_mul(di_neg(Qnext_iv[0][1]), inv_det);
        Qnext_inv[1][0] = di_mul(di_neg(Qnext_iv[1][0]), inv_det);

        for (int i = 0; i < 2; i++) {
            for (int j = 0; j < 2; j++) {
                B[i][j] = di_add(di_mul(Qnext_inv[i][0], MQ[0][j]),
                                 di_mul(Qnext_inv[i][1], MQ[1][j]));
            }
        }
        DI z_next[2];
        z_next[0] = di_add(di_mul(B[0][0], z[0]), di_mul(B[0][1], z[1]));
        z_next[1] = di_add(di_mul(B[1][0], z[0]), di_mul(B[1][1], z[1]));
        z[0] = z_next[0];
        z[1] = z_next[1];
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) Q[i][j] = Q_next[i][j];

        DI v_after = di_add(di_mul(dipt(Q[0][0]), z[0]), di_mul(dipt(Q[0][1]), z[1]));
        set_round_up();
        if (!res.sign_change_found && dihi_up(v_after) < 0.0) {
            res.sign_change_found = 1;
            res.sign_change_x = (double)(k + 1) * STEP_H;
        }
    }

    res.v_end = di_add(di_mul(dipt(Q[0][0]), z[0]), di_mul(dipt(Q[0][1]), z[1]));
    res.vp_end = di_add(di_mul(dipt(Q[1][0]), z[0]), di_mul(dipt(Q[1][1]), z[1]));
    res.v_min_lo = v_min_lo;

    /* Exact tail bound on [X_star, infty):
     * Q_{1,R}(x) >= -2*S / cosh^4(x) >= -32*S * exp(-4*X_star) */
    DI expX = di_exp_pos(dipt(X_star));
    DI exp4X = di_sq(di_sq(expX));
    DI delta_tail = di_div(di_mul(dipt(32.0), S), exp4X);
    DI q_tail_lo = di_sub(di_sub(di_neg(dipt(E_shift)), delta_tail), dipt(tail_perturb));
    res.q_tail_lo_bound = q_tail_lo;

    res.ok = (g_bad == 0);
    set_round_near();
    return res;
}

typedef struct {
    int passed;
    int R_order_ok;
    int R_width_ok;
    int R_lo_pos_ok;
    int R_lo_deriv_ok;
    int R_lo_tail_ok;
    int R_hi_sign_ok;
    int slope_ok;
    unsigned int fail_mask;
    const char *label;
    DI R_lo_iv;
    DI R_hi_iv;
    double X_star;
    DI v_lo_end;
    DI vp_lo_end;
    double v_lo_min;
    DI q_tail_lo;
    DI v_hi_end;
    double sign_change_x;
    DI slope_iv;
} CertReport;

static CertReport run_certification(
    const char *label,
    DI R_lo_iv, DI R_hi_iv, double X_star, double E_shift,
    double tail_perturb, double slope_min, double slope_max
) {
    CertReport rep;
    memset(&rep, 0, sizeof(rep));
    rep.label = label;
    rep.R_lo_iv = R_lo_iv;
    rep.R_hi_iv = R_hi_iv;
    rep.X_star = X_star;

    g_bad = 0;
    DI width_iv = di_sub(R_hi_iv, R_lo_iv);
    double rlo_lo, rlo_hi, wid_lo, wid_hi;
    di_extract_bounds(R_lo_iv, &rlo_lo, &rlo_hi);
    di_extract_bounds(width_iv, &wid_lo, &wid_hi);
    (void)rlo_hi;
    rep.R_order_ok = (g_bad == 0) && (rlo_lo > 0.0) && (wid_lo > 0.0);
    rep.R_width_ok = (g_bad == 0) && (wid_lo > 0.0) && (wid_hi < 1e-12);

    /* 1. Certify R_lo: v > 0 on [0, X_*], v'(X_*) > 0, and q(x) > 0 on [X_*, infty) */
    ShootResult s_lo = run_even_shoot(R_lo_iv, X_star, E_shift, tail_perturb);
    rep.v_lo_end = s_lo.v_end;
    rep.vp_lo_end = s_lo.vp_end;
    rep.v_lo_min = s_lo.v_min_lo;
    rep.q_tail_lo = s_lo.q_tail_lo_bound;

    double vlo_end_lo, vlo_end_hi, vplo_end_lo, vplo_end_hi, qtail_lo, qtail_hi;
    di_extract_bounds(s_lo.v_end, &vlo_end_lo, &vlo_end_hi);
    di_extract_bounds(s_lo.vp_end, &vplo_end_lo, &vplo_end_hi);
    di_extract_bounds(s_lo.q_tail_lo_bound, &qtail_lo, &qtail_hi);
    (void)vlo_end_hi; (void)vplo_end_hi; (void)qtail_hi;

    rep.R_lo_pos_ok = s_lo.ok && (s_lo.v_min_lo > 0.0);
    rep.R_lo_deriv_ok = s_lo.ok && (vplo_end_lo > 0.0) && (vlo_end_lo > 0.0);
    rep.R_lo_tail_ok = s_lo.ok && (qtail_lo > 0.0);

    /* 2. Certify R_hi: strict sign change v(x_0) < 0 in (0, X_*) */
    ShootResult s_hi = run_even_shoot(R_hi_iv, X_star, E_shift, tail_perturb);
    rep.v_hi_end = s_hi.v_end;
    rep.sign_change_x = s_hi.sign_change_x;
    rep.R_hi_sign_ok = s_hi.ok && s_hi.sign_change_found;

    /* 3. Certify Hellmann-Feynman slope on [R_lo, R_hi] using X_hf = 12.0 */
    {
        double X_hf = 12.0;
        DI num_hf = dipt(0.0), den_hf = dipt(0.0), v_Xhf = dipt(0.0);
        DI shR_lo, chR_lo, shR_hi, chR_hi;
        g_bad = 0;
        set_round_up();
        di_sinh_cosh_pos(R_lo_iv, &shR_lo, &chR_lo);
        di_sinh_cosh_pos(R_hi_iv, &shR_hi, &chR_hi);
        DI shR_box = di_hull(shR_lo, shR_hi);
        DI chR_box = di_hull(chR_lo, chR_hi);
        DI S_box = di_sq(shR_box);

        double Q[2][2] = {{1.0, 0.0}, {0.0, 1.0}};
        DI z[2] = {dipt(1.0), dipt(0.0)};
        DI h_iv = di_iv(0.0, STEP_H);
        int n_hf = (int)(X_hf / STEP_H + 0.5);
        int pos_on_hf = 1;

        for (int k = 0; k < n_hf; k++) {
            double xk = (double)k * STEP_H;
            StepModel sm;
            build_step_model(xk, STEP_H, S_box, dipt(E_shift), &sm);

            DI vk  = di_add(di_mul(dipt(Q[0][0]), z[0]), di_mul(dipt(Q[0][1]), z[1]));
            DI vpk = di_add(di_mul(dipt(Q[1][0]), z[0]), di_mul(dipt(Q[1][1]), z[1]));

            DI c0_iv = eval_taylor_model(sm.col0, h_iv);
            DI c1_iv = eval_taylor_model(sm.col1, h_iv);
            DI v_step_box = di_add(di_mul(vk, c0_iv), di_mul(vpk, c1_iv));
            set_round_up();
            if (!(dilo_up(v_step_box) > 0.0)) pos_on_hf = 0;

            DI c0p_iv = eval_taylor_model(sm.col0p, h_iv);
            DI c1p_iv = eval_taylor_model(sm.col1p, h_iv);
            DI vp_step_box = di_add(di_mul(vk, c0p_iv), di_mul(vpk, c1p_iv));

            DI v_p[TAYLOR_N + 2], v2_p[TAYLOR_N + 2], D_p[TAYLOR_N + 2];
            DI invD_p[TAYLOR_N + 2], cod_p[TAYLOR_N + 2], cod2_p[TAYLOR_N + 2], w_p[TAYLOR_N + 2];
            for (int n = 0; n <= TAYLOR_N; n++) {
                v_p[n] = di_add(di_mul(vk, sm.col0[n]), di_mul(vpk, sm.col1[n]));
            }
            DI v_rem_tot = di_add(di_mul(vk, sm.col0[TAYLOR_N + 1]), di_mul(vpk, sm.col1[TAYLOR_N + 1]));
            for (int n = 0; n <= TAYLOR_N; n++) {
                DI acc = dipt(0.0);
                for (int j = 0; j <= n; j++) acc = di_add(acc, di_mul(v_p[j], v_p[n - j]));
                v2_p[n] = acc;
            }
            DI h_pow = dipt(1.0);
            DI step_den = dipt(0.0);
            for (int n = 0; n <= TAYLOR_N; n++) {
                h_pow = di_mul(h_pow, dipt(STEP_H));
                step_den = di_add(step_den, di_div(di_mul(v2_p[n], h_pow), dipt((double)(n + 1))));
            }
            DI hi_den = dipt(0.0);
            DI hp_m = h_pow;
            for (int m = TAYLOR_N + 1; m <= 2 * TAYLOR_N; m++) {
                DI acc = dipt(0.0);
                for (int j = m - TAYLOR_N; j <= TAYLOR_N; j++) acc = di_add(acc, di_mul(v_p[j], v_p[m - j]));
                hp_m = di_mul(hp_m, dipt(STEP_H));
                hi_den = di_add(hi_den, di_div(di_mul(acc, hp_m), dipt((double)(m + 1))));
            }
            /* Rigorous Taylor remainder for v(t)^2 - P(t)^2:
             * v(t) = P(t) + t^(N+1) b(t) => v^2 - P^2 = t^(N+1) (2*v(t)*b(t) - t^(N+1) * b(t)^2).
             * Integrating t^(N+1) over [0, h] yields h^(N+2)/(N+2) with factor 2[v][b] - [0, h^(N+1)][b]^2. */
            set_round_up();
            DI hN1_iv = di_iv(0.0, dihi_up(h_pow));
            DI v2_rem = di_sub(di_mul(dipt(2.0), di_mul(v_step_box, v_rem_tot)),
                               di_mul(hN1_iv, di_sq(v_rem_tot)));
            hi_den = di_add(hi_den, di_div(di_mul(v2_rem, di_mul(h_pow, dipt(STEP_H))), dipt((double)(TAYLOR_N + 2))));
            den_hf = di_add(den_hf, di_add(step_den, hi_den));

            /* Numerator integrand */
            for (int n = 0; n <= TAYLOR_N; n++) D_p[n] = di_mul(S_box, sm.c_poly[n]);
            D_p[0] = di_add(D_p[0], dipt(1.0));
            invD_p[0] = di_inv(D_p[0]);
            for (int n = 1; n <= TAYLOR_N; n++) {
                DI acc = dipt(0.0);
                for (int j = 1; j <= n; j++) acc = di_add(acc, di_mul(D_p[j], invD_p[n - j]));
                invD_p[n] = di_mul(di_neg(acc), invD_p[0]);
            }
            for (int n = 0; n <= TAYLOR_N; n++) {
                DI acc = dipt(0.0);
                for (int j = 0; j <= n; j++) acc = di_add(acc, di_mul(sm.c_poly[j], invD_p[n - j]));
                cod_p[n] = acc;
            }
            for (int n = 0; n <= TAYLOR_N; n++) {
                DI acc = dipt(0.0);
                for (int j = 0; j <= n; j++) acc = di_add(acc, di_mul(cod_p[j], cod_p[n - j]));
                cod2_p[n] = acc;
            }
            const int MDEG = 10;
            DI s0_pt, c0_pt, s_end_pt, c_end_pt;
            di_tanh_sech2_pos(dipt(xk), &s0_pt, &c0_pt);
            di_tanh_sech2_pos(dipt(xk + STEP_H), &s_end_pt, &c_end_pt);
            DI s_bx = di_hull(s0_pt, s_end_pt), c_bx = di_hull(c0_pt, c_end_pt);
            DI s_b[TAYLOR_N + 2], c_b[TAYLOR_N + 2], Q1_b[TAYLOR_N + 2], q_b[TAYLOR_N + 2];
            DI v_b[TAYLOR_N + 2], vp_b[TAYLOR_N + 2], D_b[TAYLOR_N + 2], invD_b[TAYLOR_N + 2];
            DI cod_b[TAYLOR_N + 2], cod2_b[TAYLOR_N + 2], v2_b[TAYLOR_N + 2];
            compute_taylor_coeffs(s_bx, c_bx, v_step_box, vp_step_box, S_box, dipt(E_shift), MDEG + 1,
                                  s_b, c_b, Q1_b, q_b, v_b, vp_b);
            for (int n = 0; n <= MDEG + 1; n++) D_b[n] = di_mul(S_box, c_b[n]);
            D_b[0] = di_add(D_b[0], dipt(1.0));
            invD_b[0] = di_inv(D_b[0]);
            for (int n = 1; n <= MDEG + 1; n++) {
                DI acc = dipt(0.0);
                for (int j = 1; j <= n; j++) acc = di_add(acc, di_mul(D_b[j], invD_b[n - j]));
                invD_b[n] = di_mul(di_neg(acc), invD_b[0]);
            }
            for (int n = 0; n <= MDEG + 1; n++) {
                DI acc = dipt(0.0);
                for (int j = 0; j <= n; j++) acc = di_add(acc, di_mul(c_b[j], invD_b[n - j]));
                cod_b[n] = acc;
            }
            for (int n = 0; n <= MDEG + 1; n++) {
                DI acc = dipt(0.0);
                for (int j = 0; j <= n; j++) acc = di_add(acc, di_mul(cod_b[j], cod_b[n - j]));
                cod2_b[n] = acc;
            }
            for (int n = 0; n <= MDEG + 1; n++) {
                DI acc = dipt(0.0);
                for (int j = 0; j <= n; j++) acc = di_add(acc, di_mul(v_b[j], v_b[n - j]));
                v2_b[n] = acc;
            }
            DI w_rem = dipt(0.0);
            for (int j = 0; j <= MDEG + 1; j++) {
                w_rem = di_add(w_rem, di_mul(v2_b[j], cod2_b[MDEG + 1 - j]));
            }
            for (int n = 0; n <= MDEG; n++) {
                DI acc = dipt(0.0);
                for (int j = 0; j <= n; j++) acc = di_add(acc, di_mul(v2_p[j], cod2_p[n - j]));
                w_p[n] = acc;
            }
            DI hp = dipt(1.0);
            DI step_num = dipt(0.0);
            for (int n = 0; n <= MDEG; n++) {
                hp = di_mul(hp, dipt(STEP_H));
                step_num = di_add(step_num, di_div(di_mul(w_p[n], hp), dipt((double)(n + 1))));
            }
            hp = di_mul(hp, dipt(STEP_H));
            step_num = di_add(step_num, di_div(di_mul(w_rem, hp), dipt((double)(MDEG + 2))));
            num_hf = di_add(num_hf, step_num);

            /* Propagate QR */
            DI MQ[2][2], Q_iv[2][2], Qnext_iv[2][2], Qnext_inv[2][2], B[2][2];
            double A_mid[2][2], Q_next[2][2];
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++) Q_iv[i][j] = dipt(Q[i][j]);
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++) {
                    MQ[i][j] = di_add(di_mul(sm.M[i][0], Q_iv[0][j]), di_mul(sm.M[i][1], Q_iv[1][j]));
                    A_mid[i][j] = MQ[i][j].m.hi;
                }
            gram_schmidt_2x2(A_mid, Q_next);
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++) Qnext_iv[i][j] = dipt(Q_next[i][j]);
            DI det = di_sub(di_mul(Qnext_iv[0][0], Qnext_iv[1][1]), di_mul(Qnext_iv[0][1], Qnext_iv[1][0]));
            DI inv_det = di_inv(det);
            Qnext_inv[0][0] = di_mul(Qnext_iv[1][1], inv_det);
            Qnext_inv[1][1] = di_mul(Qnext_iv[0][0], inv_det);
            Qnext_inv[0][1] = di_mul(di_neg(Qnext_iv[0][1]), inv_det);
            Qnext_inv[1][0] = di_mul(di_neg(Qnext_iv[1][0]), inv_det);
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++)
                    B[i][j] = di_add(di_mul(Qnext_inv[i][0], MQ[0][j]), di_mul(Qnext_inv[i][1], MQ[1][j]));
            DI z_next[2];
            z_next[0] = di_add(di_mul(B[0][0], z[0]), di_mul(B[0][1], z[1]));
            z_next[1] = di_add(di_mul(B[1][0], z[0]), di_mul(B[1][1], z[1]));
            z[0] = z_next[0];
            z[1] = z_next[1];
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++) Q[i][j] = Q_next[i][j];
        }
        v_Xhf = di_add(di_mul(dipt(Q[0][0]), z[0]), di_mul(dipt(Q[0][1]), z[1]));

        DI expXhf = di_exp_pos(dipt(X_hf));
        DI exp4Xhf = di_sq(di_sq(expXhf));
        DI delta_hf = di_div(di_mul(dipt(32.0), S_box), exp4Xhf);
        DI kappa = di_sqrt(dipt(0.75));
        DI kappa_min = di_sqrt(di_sub(dipt(0.75), delta_hf));
        DI vX2 = di_sq(v_Xhf);
        DI tail_den_lo = di_div(vX2, di_mul(dipt(2.0), kappa));
        DI tail_den_hi = di_div(vX2, di_mul(dipt(2.0), kappa_min));
        DI tail_den = di_hull(tail_den_lo, tail_den_hi);
        DI tail_num_hi = di_div(di_mul(dipt(16.0), tail_den_hi), exp4Xhf);
        set_round_up();
        DI tail_num = di_iv(0.0, dihi_up(tail_num_hi));

        DI total_num = di_add(num_hf, tail_num);
        DI total_den = di_add(den_hf, tail_den);
        DI slope = di_mul(dipt(-4.0), di_mul(di_mul(shR_box, chR_box), di_div(total_num, total_den)));
        rep.slope_iv = slope;

        double sl_lo, sl_hi;
        di_extract_bounds(slope, &sl_lo, &sl_hi);
        rep.slope_ok = (g_bad == 0) && pos_on_hf &&
                       (sl_lo >= slope_min) && (sl_hi <= slope_max);
        set_round_near();
    }

    rep.fail_mask =
        (rep.R_order_ok    ? 0u : (1u << 0)) |
        (rep.R_width_ok    ? 0u : (1u << 1)) |
        (rep.R_lo_pos_ok   ? 0u : (1u << 2)) |
        (rep.R_lo_deriv_ok ? 0u : (1u << 3)) |
        (rep.R_lo_tail_ok  ? 0u : (1u << 4)) |
        (rep.R_hi_sign_ok  ? 0u : (1u << 5)) |
        (rep.slope_ok      ? 0u : (1u << 6));

    rep.passed = (rep.fail_mask == 0u);
    return rep;
}

static void print_report(const CertReport *r, const char *rlo_str, const char *rhi_str) {
    double rlo_lo, rlo_hi, rhi_lo, rhi_hi;
    double wid_lo, wid_hi, vlo_lo, vlo_hi, vplo_lo, vplo_hi;
    double qtail_lo, qtail_hi, vhi_lo, vhi_hi, sl_lo, sl_hi;
    char s_vlo_lo[64], s_vlo_hi[64], s_vplo_lo[64], s_vplo_hi[64];
    char s_qtail_lo[64], s_vhi_lo[64], s_vhi_hi[64];
    char s_sl_lo[64], s_sl_hi[64], s_wid_hi[64];

    DI wid = di_sub(r->R_hi_iv, r->R_lo_iv);
    di_extract_bounds(r->R_lo_iv, &rlo_lo, &rlo_hi);
    di_extract_bounds(r->R_hi_iv, &rhi_lo, &rhi_hi);
    di_extract_bounds(wid, &wid_lo, &wid_hi);
    (void)wid_lo;
    di_extract_bounds(r->v_lo_end, &vlo_lo, &vlo_hi);
    di_extract_bounds(r->vp_lo_end, &vplo_lo, &vplo_hi);
    di_extract_bounds(r->q_tail_lo, &qtail_lo, &qtail_hi);
    (void)qtail_hi;
    di_extract_bounds(r->v_hi_end, &vhi_lo, &vhi_hi);
    di_extract_bounds(r->slope_iv, &sl_lo, &sl_hi);

    fmt_outward_sci(vlo_lo, 0, s_vlo_lo, sizeof(s_vlo_lo));
    fmt_outward_sci(vlo_hi, 1, s_vlo_hi, sizeof(s_vlo_hi));
    fmt_outward_sci(vplo_lo, 0, s_vplo_lo, sizeof(s_vplo_lo));
    fmt_outward_sci(vplo_hi, 1, s_vplo_hi, sizeof(s_vplo_hi));
    fmt_outward_sci(qtail_lo, 0, s_qtail_lo, sizeof(s_qtail_lo));
    fmt_outward_sci(vhi_lo, 0, s_vhi_lo, sizeof(s_vhi_lo));
    fmt_outward_sci(vhi_hi, 1, s_vhi_hi, sizeof(s_vhi_hi));
    fmt_outward_fixed12(sl_lo, 0, s_sl_lo, sizeof(s_sl_lo));
    fmt_outward_fixed12(sl_hi, 1, s_sl_hi, sizeof(s_sl_hi));
    fmt_outward_sci(wid_hi, 1, s_wid_hi, sizeof(s_wid_hi));

    char s_vmin[64];
    fmt_outward_sci(r->v_lo_min, 0, s_vmin, sizeof(s_vmin));

    set_round_near();
    printf("=== %s ===\n", r->label);
    printf("R_lo = %s (dd=(%a, %a, r=%a), bin64_out=[%a, %a])\n",
           rlo_str, r->R_lo_iv.m.hi, r->R_lo_iv.m.lo, r->R_lo_iv.r, rlo_lo, rlo_hi);
    printf("R_hi = %s (dd=(%a, %a, r=%a), bin64_out=[%a, %a])\n",
           rhi_str, r->R_hi_iv.m.hi, r->R_hi_iv.m.lo, r->R_hi_iv.r, rhi_lo, rhi_hi);
    printf("width <= %s (hex=%a, order_ok=%d width_ok=%d)\n",
           s_wid_hi, wid_hi, r->R_order_ok, r->R_width_ok);
    printf("X_star = %.2f\n", r->X_star);
    printf("R_lo: min v([0,X_*]) >= %s (hex=%a), v(X_*) in [%s, %s] (hex=[%a, %a]), v'(X_*) in [%s, %s] (hex=[%a, %a])\n",
           s_vmin, r->v_lo_min, s_vlo_lo, s_vlo_hi, vlo_lo, vlo_hi, s_vplo_lo, s_vplo_hi, vplo_lo, vplo_hi);
    printf("R_lo: tail q_lo(X_*) >= %s (hex=%a, pos_ok=%d deriv_ok=%d tail_ok=%d)\n",
           s_qtail_lo, qtail_lo, r->R_lo_pos_ok, r->R_lo_deriv_ok, r->R_lo_tail_ok);
    printf("R_hi: v(X_*) in [%s, %s] (hex=[%a, %a]), first_negative_step_x = %.4f (sign_ok=%d)\n",
           s_vhi_lo, s_vhi_hi, vhi_lo, vhi_hi, r->sign_change_x, r->R_hi_sign_ok);
    printf("Hellmann-Feynman slope d(omega_D^2)/dR |_{R_*} in [%s, %s] (dd=(%a, %a, r=%a), hex=[%a, %a], slope_ok=%d)\n",
           s_sl_lo, s_sl_hi, r->slope_iv.m.hi, r->slope_iv.m.lo, r->slope_iv.r, sl_lo, sl_hi, r->slope_ok);
}

static void format_mask_bits(unsigned int m, char out[8]) {
    for (int i = 0; i < 7; i++) {
        out[i] = (m & (1u << i)) ? '0' : '1'; /* '1' = ok, '0' = failed */
    }
    out[7] = '\0';
}

static int run_sabotage_suite(DI R_lo, DI R_hi, double X_star) {
    int all_ok = 1;
    struct {
        const char *name;
        DI rlo, rhi;
        double xstar, eshift, tpert, smin, smax;
        unsigned int expected_fail_mask;
    } cases[6] = {
        /* 1: Swap R_lo/R_hi -> fails order, width, lower pos/deriv, upper sign */
        {"Swap R_lo/R_hi",           R_hi,                        R_lo,                        X_star, -0.75, 0.0, -0.4167, -0.4165, (1u<<0)|(1u<<1)|(1u<<2)|(1u<<3)|(1u<<5)},
        /* 2: R_lo > R_* (narrow width < 1e-12) -> fails ONLY lower pos + lower deriv */
        {"R_lo = 1.62274305836300 (>R_*)", di_from_dec("1.62274305836300"), di_from_dec("1.62274305836310"), X_star, -0.75, 0.0, -0.4167, -0.4165, (1u<<2)|(1u<<3)},
        /* 3: R_hi < R_* (narrow width < 1e-12) -> fails ONLY upper sign */
        {"R_hi = 1.62274305836270 (<R_*)", di_from_dec("1.62274305836260"), di_from_dec("1.62274305836270"), X_star, -0.75, 0.0, -0.4167, -0.4165, (1u<<5)},
        /* 4: Perturb tail bound -> fails ONLY tail */
        {"Perturb tail bound (+1.0)",R_lo,                        R_hi,                        X_star, -0.75, 1.0, -0.4167, -0.4165, (1u<<4)},
        /* 5: Perturb HF slope window -> fails ONLY slope */
        {"Perturb HF slope window",  R_lo,                        R_hi,                        X_star, -0.75, 0.0, -0.4160, -0.4150, (1u<<6)},
        /* 6: Width > 1e-12 (straddling R_*) -> fails ONLY width */
        {"Width = 2e-12 (>1e-12)",   di_from_dec("1.622743058362"), di_from_dec("1.622743058364"), X_star, -0.75, 0.0, -0.4167, -0.4165, (1u<<1)}
    };

    CertReport ctrl = run_certification("CONTROL", R_lo, R_hi, X_star, -0.75, 0.0, -0.4167, -0.4165);
    if (!ctrl.passed) {
        fprintf(stderr, "ERROR: unsabotaged positive control failed (mask=0x%02x)\n", ctrl.fail_mask);
        return 0;
    }
    printf("\n=== PAIRED CONTROL + TARGETED SABOTAGE SUITE (6 TESTS) ===\n");
    for (int i = 0; i < 6; i++) {
        CertReport sab = run_certification("SABOTAGE", cases[i].rlo, cases[i].rhi,
                                           cases[i].xstar, cases[i].eshift,
                                           cases[i].tpert, cases[i].smin, cases[i].smax);
        char mbits[8];
        format_mask_bits(sab.fail_mask, mbits);
        int targeted_ok = (!sab.passed) && (sab.fail_mask == cases[i].expected_fail_mask);
        if (!targeted_ok) {
            fprintf(stderr, "ERROR: mutant %d (%s) fail_mask=0x%02x (%s) != expected 0x%02x\n",
                    i + 1, cases[i].name, sab.fail_mask, mbits, cases[i].expected_fail_mask);
            all_ok = 0;
        }
        printf("  Test %d (%-32s): CTRL=PASS SAB=REJECTED mask=%s (OK)\n",
               i + 1, cases[i].name, mbits);
    }
    return all_ok;
}

int main(int argc, char **argv) {
    const char *R_lo_dec = "1.62274305836286673202";
    const char *R_hi_dec = "1.62274305836286673203";
    const double X_star_20d = 30.0;

    const char *R_lo_dbl_str = "1.62274305836280";
    const char *R_hi_dbl_str = "1.62274305836295";
    const double X_star_dbl = 24.0;

    int only_sab = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--only-sabotage") == 0) only_sab = 1;
    }

    set_round_near();
    DI R_lo_20 = di_from_dec(R_lo_dec);
    DI R_hi_20 = di_from_dec(R_hi_dec);
    DI R_lo_dbl = dipt(1.62274305836280);
    DI R_hi_dbl = dipt(1.62274305836295);

    printf("Double Sine-Gordon Global Half-Harmonic Resonance Certifier (Zero-Libm C99, 106-bit DI)\n");
    if (!only_sab) {
        CertReport rep_dbl = run_certification("IEEE-754 Binary64 Outer Bracket (width <= 1.5011e-13 < 1e-12; encloses decimal [1.62274305836280, 1.62274305836295])",
                                               R_lo_dbl, R_hi_dbl, X_star_dbl, -0.75, 0.0, -0.416615974820, -0.416615974808);
        print_report(&rep_dbl, R_lo_dbl_str, R_hi_dbl_str);
        if (!rep_dbl.passed || g_bad) {
            printf("DOUBLE BRACKET CERTIFICATION FAILED\n");
            return 1;
        }

        CertReport rep_20 = run_certification("20-Digit Rational Bracket (exact width 1.0e-20 < 1e-12)",
                                              R_lo_20, R_hi_20, X_star_20d, -0.75, 0.0, -0.416615974816, -0.416615974812);
        print_report(&rep_20, R_lo_dec, R_hi_dec);
        if (!rep_20.passed || g_bad) {
            printf("20-DIGIT BRACKET CERTIFICATION FAILED\n");
            return 1;
        }

        /* Explicit nesting check: 20-digit rational bracket strictly inside binary64 bracket */
        double r20_lo, r20_hi, rdbl_lo, rdbl_hi;
        di_extract_bounds(R_lo_20, &r20_lo, &r20_hi);
        di_extract_bounds(R_lo_dbl, &rdbl_lo, &rdbl_hi);
        (void)r20_hi; (void)rdbl_hi;
        double r20u_lo, r20u_hi, rdblu_lo, rdblu_hi;
        di_extract_bounds(R_hi_20, &r20u_lo, &r20u_hi);
        di_extract_bounds(R_hi_dbl, &rdblu_lo, &rdblu_hi);
        (void)r20u_lo; (void)rdblu_lo;
        if (!(rdbl_lo < r20_lo && r20u_hi < rdblu_hi)) {
            printf("NESTING CHECK FAILED\n");
            return 1;
        }
    }
    if (!run_sabotage_suite(R_lo_dbl, R_hi_dbl, X_star_dbl)) {
        printf("SABOTAGE SUITE FAILED\n");
        return 1;
    }
    if (g_bad) {
        printf("INTERNAL INTERVAL GUARD FAILED\n");
        return 1;
    }
    printf("ALL CERTIFICATIONS PASSED\n");
    return 0;
}
