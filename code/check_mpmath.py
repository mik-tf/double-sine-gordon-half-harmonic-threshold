#!/usr/bin/env python3
"""
Independent 60-digit working-precision mpmath cross-check for Candidate 3:
Double Sine-Gordon global half-harmonic threshold R_* where omega_D^2(R_*) = 1/4.

Verifies (with assertions explicitly enforced via require()):
  1. Algebraic potential and Darboux partner identities to < 1e-50.
  2. Crossing R_* on both L_{1,R} (even, E=1/4) and L_{0,R} (odd, E=1/4)
     with finite Robin boundary at L = 24, agreeing to |R_*_L1 - R_*_L0| < 1e-34
     (printing 52 significant digits for R_* and 30 for the slope).
  3. Containment of R_* inside both certified C99 intervals:
       [1.62274305836280, 1.62274305836295]
       [1.62274305836286673202, 1.62274305836286673203]
  4. Endpoint values v(X_*), v'(X_*) at R_lo and sign change at R_hi.
  5. Hellmann-Feynman slope d(omega_D^2)/dR |_{R_*} by BOTH centered finite
     differentiation (step 1e-14) and a high-precision numerical approximation
     to the Hellmann-Feynman integral formula (13) (degree-36 Taylor quadrature
     on [0, 24] plus free exponential denominator tail on [24, infty),
     omitting the O(e^{-96}) numerator tail), verifying agreement to < 1e-18
     and containment inside [-0.416615974816, -0.416615974812].
"""

import mpmath as mp

mp.mp.dps = 60


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def taylor_step_L1(x0, h, u0, v0, S, E_shift, N=44):
    s = [mp.mpf(0)] * (N + 1)
    c = [mp.mpf(0)] * (N + 1)
    D = [mp.mpf(0)] * (N + 1)
    Q = [mp.mpf(0)] * (N + 1)
    u = [mp.mpf(0)] * (N + 1)
    v = [mp.mpf(0)] * (N + 1)

    s[0] = mp.tanh(x0)
    c[0] = 1 - s[0] ** 2
    D[0] = 1 + S * c[0]
    c2_0 = c[0] ** 2
    Q[0] = -2 * S * c2_0 / D[0]
    u[0], v[0] = u0, v0

    for n in range(N):
        s[n + 1] = c[n] / (n + 1)
        c[n + 1] = -2 * mp.fsum(s[j] * c[n - j] for j in range(n + 1)) / (n + 1)
        D[n + 1] = S * c[n + 1]
        c2_np1 = mp.fsum(c[j] * c[n + 1 - j] for j in range(n + 2))
        Q[n + 1] = (-2 * S * c2_np1 - mp.fsum(D[j] * Q[n + 1 - j] for j in range(1, n + 2))) / D[0]
        u[n + 1] = v[n] / (n + 1)
        v[n + 1] = (mp.fsum(Q[j] * u[n - j] for j in range(n + 1)) - E_shift * u[n]) / (n + 1)

    def horner(coeffs):
        acc = coeffs[N]
        for k in range(N - 1, -1, -1):
            acc = acc * h + coeffs[k]
        return acc

    return horner(u), horner(v)


def shoot_L1_even(R, E_shift=mp.mpf("-0.75"), L=24, h=mp.mpf("0.05"), N=44):
    S = mp.sinh(R) ** 2
    n_steps = int(mp.ceil(mp.mpf(L) / h))
    hs = mp.mpf(L) / n_steps
    u, v = mp.mpf(1), mp.mpf(0)
    x = mp.mpf(0)
    nodes = 0
    first_neg_x = None
    prev_u = u
    for _ in range(n_steps):
        u, v = taylor_step_L1(x, hs, u, v, S, E_shift, N=N)
        x += hs
        if prev_u * u < 0:
            nodes += 1
        if first_neg_x is None and u < 0:
            first_neg_x = x
        prev_u = u
    kap = mp.sqrt(-E_shift)
    ev = v + kap * u
    return ev, nodes, u, v, first_neg_x


def hf_integral_slope_L1(R, E_shift=mp.mpf("-0.75"), L=24, h=mp.mpf("0.0625"), N=36):
    """High-precision numerical approximation to the Hellmann-Feynman integral (13)
    at (R, E_shift) using degree-N Taylor quadrature on [0, L] plus the free
    exponential denominator tail u(L)^2 / (2 kappa) on [L, infty) (no numerator tail)."""
    S = mp.sinh(R) ** 2
    n_steps = int(mp.ceil(mp.mpf(L) / h))
    hs = mp.mpf(L) / n_steps
    u, v = mp.mpf(1), mp.mpf(0)
    x = mp.mpf(0)
    num_int = mp.mpf(0)
    den_int = mp.mpf(0)

    for _ in range(n_steps):
        s = [mp.mpf(0)] * (N + 1)
        c = [mp.mpf(0)] * (N + 1)
        D = [mp.mpf(0)] * (N + 1)
        invD = [mp.mpf(0)] * (N + 1)
        Q = [mp.mpf(0)] * (N + 1)
        uc = [mp.mpf(0)] * (N + 1)
        vc = [mp.mpf(0)] * (N + 1)

        s[0] = mp.tanh(x)
        c[0] = 1 - s[0] ** 2
        D[0] = 1 + S * c[0]
        invD[0] = 1 / D[0]
        Q[0] = -2 * S * (c[0] ** 2) * invD[0]
        uc[0], vc[0] = u, v

        for n in range(N):
            s[n + 1] = c[n] / (n + 1)
            c[n + 1] = -2 * mp.fsum(s[j] * c[n - j] for j in range(n + 1)) / (n + 1)
            D[n + 1] = S * c[n + 1]
            invD[n + 1] = -mp.fsum(D[j] * invD[n + 1 - j] for j in range(1, n + 2)) * invD[0]
            c2_np1 = mp.fsum(c[j] * c[n + 1 - j] for j in range(n + 2))
            Q[n + 1] = (-2 * S * c2_np1 - mp.fsum(D[j] * Q[n + 1 - j] for j in range(1, n + 2))) * invD[0]
            uc[n + 1] = vc[n] / (n + 1)
            vc[n + 1] = (mp.fsum(Q[j] * uc[n - j] for j in range(n + 1)) - E_shift * uc[n]) / (n + 1)

        u2 = [mp.fsum(uc[j] * uc[n - j] for j in range(n + 1)) for n in range(N + 1)]
        cod = [mp.fsum(c[j] * invD[n - j] for j in range(n + 1)) for n in range(N + 1)]
        cod2 = [mp.fsum(cod[j] * cod[n - j] for j in range(n + 1)) for n in range(N + 1)]
        w = [mp.fsum(u2[j] * cod2[n - j] for j in range(n + 1)) for n in range(N + 1)]

        hp = hs
        for n in range(N + 1):
            den_int += u2[n] * hp / (n + 1)
            num_int += w[n] * hp / (n + 1)
            hp *= hs

        u = mp.fsum(uc[k] * (hs ** k) for k in range(N + 1))
        v = mp.fsum(vc[k] * (hs ** k) for k in range(N + 1))
        x += hs

    kap = mp.sqrt(-E_shift)
    tail_den = (u ** 2) / (2 * kap)
    return -4 * mp.sinh(R) * mp.cosh(R) * (num_int / (den_int + tail_den))


def taylor_step_L0(x0, h, u0, v0, S, E, N=44):
    s = [mp.mpf(0)] * (N + 1)
    c = [mp.mpf(0)] * (N + 1)
    D = [mp.mpf(0)] * (N + 1)
    D2 = [mp.mpf(0)] * (N + 1)
    num = [mp.mpf(0)] * (N + 1)
    U = [mp.mpf(0)] * (N + 1)
    u = [mp.mpf(0)] * (N + 1)
    v = [mp.mpf(0)] * (N + 1)

    s[0] = mp.tanh(x0)
    c[0] = 1 - s[0] ** 2
    D[0] = 1 + S * c[0]
    D2[0] = D[0] ** 2
    num[0] = (-2 - 8 * S) * c[0] + 6 * S * (c[0] ** 2)
    U[0] = 1 + num[0] / D2[0]
    u[0], v[0] = u0, v0

    for n in range(N):
        s[n + 1] = c[n] / (n + 1)
        c[n + 1] = -2 * mp.fsum(s[j] * c[n - j] for j in range(n + 1)) / (n + 1)
        D[n + 1] = S * c[n + 1]
        D2[n + 1] = mp.fsum(D[j] * D[n + 1 - j] for j in range(n + 2))
        c2_np1 = mp.fsum(c[j] * c[n + 1 - j] for j in range(n + 2))
        num[n + 1] = (-2 - 8 * S) * c[n + 1] + 6 * S * c2_np1
        Um1_np1 = (
            num[n + 1]
            - mp.fsum(D2[j] * (U[n + 1 - j] - (1 if n + 1 - j == 0 else 0)) for j in range(1, n + 2))
        ) / D2[0]
        U[n + 1] = Um1_np1
        u[n + 1] = v[n] / (n + 1)
        v[n + 1] = (mp.fsum(U[j] * u[n - j] for j in range(n + 1)) - E * u[n]) / (n + 1)

    def horner(coeffs):
        acc = coeffs[N]
        for k in range(N - 1, -1, -1):
            acc = acc * h + coeffs[k]
        return acc

    return horner(u), horner(v)


def shoot_L0_odd(R, E=mp.mpf("0.25"), L=24, h=mp.mpf("0.1"), N=44):
    S = mp.sinh(R) ** 2
    n_steps = int(mp.ceil(mp.mpf(L) / h))
    hs = mp.mpf(L) / n_steps
    u, v = mp.mpf(0), mp.mpf(1)
    x = mp.mpf(0)
    nodes = 0
    prev_u = u
    for i in range(n_steps):
        u, v = taylor_step_L0(x, hs, u, v, S, E, N=N)
        x += hs
        if i > 0 and prev_u * u < 0:
            nodes += 1
        prev_u = u
    kap = mp.sqrt(1 - E)
    ev = v + kap * u
    return ev, nodes, u, v


def check_identities():
    for R_str, x_str in [("1.62274305836286673202", "0.73"), ("0.45", "2.1"), ("3.2", "-1.4")]:
        R = mp.mpf(R_str)
        x = mp.mpf(x_str)
        S = mp.sinh(R) ** 2
        ch = mp.cosh(R)
        sech2R = 1 / (ch * ch)
        den = 1 + sech2R * mp.sinh(x) ** 2
        U_1711 = 8 * mp.tanh(R) ** 2 / den ** 2 + 2 * (3 - 4 * ch * ch) / (ch * ch * den) + 1
        U_S = 1 - 2 / (S + mp.cosh(x) ** 2) - 8 * S * mp.sinh(x) ** 2 / (S + mp.cosh(x) ** 2) ** 2
        require(abs(U_1711 - U_S) < mp.mpf("1e-55"), "U_1711 != U_S")

        V0 = lambda t: mp.tanh(t) * (S - mp.cosh(t) ** 2) / (S + mp.cosh(t) ** 2)
        V0p = mp.diff(V0, x)
        L0_pot = V0(x) ** 2 + V0p
        L1_pot = V0(x) ** 2 - V0p
        Q1 = -2 * S / (mp.cosh(x) ** 2 * (S + mp.cosh(x) ** 2))
        require(abs(L0_pot - U_S) < mp.mpf("1e-50"), "Darboux L0 mismatch")
        require(abs(L1_pot - (1 + Q1)) < mp.mpf("1e-50"), "Darboux L1 mismatch")
        require(-2 / mp.cosh(x) ** 2 < Q1 < 0, "Q1 sandwich failed")

        dQ1_num = mp.diff(lambda r: -2 * mp.sinh(r) ** 2 / (mp.cosh(x) ** 2 * (mp.sinh(r) ** 2 + mp.cosh(x) ** 2)), R)
        dQ1_exact = -4 * mp.sinh(R) * mp.cosh(R) / (S + mp.cosh(x) ** 2) ** 2
        require(abs(dQ1_num - dQ1_exact) < mp.mpf("1e-50"), "dQ1/dR mismatch")
        require(dQ1_exact < 0, "dQ1/dR not negative")
    print("PASS: Algebraic, Darboux, comparison, and dQ1/dR identities verified to < 1e-50")


def main():
    check_identities()

    R_star_L1 = mp.findroot(
        lambda R: shoot_L1_even(R, mp.mpf("-0.75"), L=24, h=mp.mpf("0.05"), N=44)[0],
        (mp.mpf("1.62274305836280"), mp.mpf("1.62274305836295")),
        solver="anderson",
        tol=mp.mpf("1e-52"),
    )
    R_star_L0 = mp.findroot(
        lambda R: shoot_L0_odd(R, mp.mpf("0.25"), L=24, h=mp.mpf("0.1"), N=44)[0],
        (R_star_L1 - mp.mpf("1e-10"), R_star_L1 + mp.mpf("1e-10")),
        solver="anderson",
        tol=mp.mpf("1e-48"),
    )
    diff_L1_L0 = abs(R_star_L1 - R_star_L0)
    require(diff_L1_L0 < mp.mpf("1e-34"), f"L1 vs L0 mismatch: {diff_L1_L0}")
    print(f"R_* (60-dps L1, 52 sig): {mp.nstr(R_star_L1, 52)}")
    print(f"R_* (60-dps L0, 52 sig): {mp.nstr(R_star_L0, 52)}")
    print(f"|R_*_L1 - R_*_L0| = {mp.nstr(diff_L1_L0, 6)}")

    # Containment inside certified C99 intervals
    R_lo_dbl = mp.mpf(float("1.62274305836280"))
    R_hi_dbl = mp.mpf(float("1.62274305836295"))
    R_lo_20d = mp.mpf("1.62274305836286673202")
    R_hi_20d = mp.mpf("1.62274305836286673203")
    require(R_lo_dbl < R_star_L1 < R_hi_dbl, "R_* outside double bracket")
    require(R_lo_20d < R_star_L1 < R_hi_20d, "R_* outside 20-digit bracket")
    print("PASS: R_* strictly inside [1.62274305836280, 1.62274305836295] and [1.62274305836286673202, 1.62274305836286673203]")

    # Endpoint checks
    _, n_lo_24, u_lo_24, vp_lo_24, _ = shoot_L1_even(R_lo_dbl, L=24, h=mp.mpf("0.0625"), N=44)
    _, n_hi_24, u_hi_24, _, fn_hi_24 = shoot_L1_even(R_hi_dbl, L=24, h=mp.mpf("0.0625"), N=44)
    _, n_lo_30, u_lo_30, vp_lo_30, _ = shoot_L1_even(R_lo_20d, L=30, h=mp.mpf("0.0625"), N=44)
    _, n_hi_30, u_hi_30, _, fn_hi_30 = shoot_L1_even(R_hi_20d, L=30, h=mp.mpf("0.0625"), N=44)
    require(n_lo_24 == 0 and mp.mpf("1.068663876513e-5") < u_lo_24 < mp.mpf("1.068663876516e-5"), "u_lo_24 mismatch")
    require(mp.mpf("9.252189068072e-6") < vp_lo_24 < mp.mpf("9.252189068077e-6"), "vp_lo_24 mismatch")
    require(n_hi_24 == 1 and mp.mpf("-1.333776838389e-5") < u_hi_24 < mp.mpf("-1.333776838386e-5"), "u_hi_24 mismatch")
    require(n_lo_30 == 0 and mp.mpf("8.04501591e-11") < u_lo_30 < mp.mpf("8.04501592e-11"), "u_lo_30 mismatch")
    require(mp.mpf("5.46555905e-11") < vp_lo_30 < mp.mpf("5.46555906e-11"), "vp_lo_30 mismatch")
    require(n_hi_30 == 1 and mp.mpf("-2.08568634e-10") < u_hi_30 < mp.mpf("-2.08568633e-10"), "u_hi_30 mismatch")
    print(f"R_lo_dbl (X=24): u={mp.nstr(u_lo_24, 14)}, u'={mp.nstr(vp_lo_24, 14)}, nodes={n_lo_24}")
    print(f"R_hi_dbl (X=24): u={mp.nstr(u_hi_24, 14)}, first_neg_x={fn_hi_24}, nodes={n_hi_24}")
    print(f"R_lo_20d (X=30): u={mp.nstr(u_lo_30, 14)}, u'={mp.nstr(vp_lo_30, 14)}, nodes={n_lo_30}")
    print(f"R_hi_20d (X=30): u={mp.nstr(u_hi_30, 14)}, first_neg_x={fn_hi_30}, nodes={n_hi_30}")

    # Hellmann-Feynman slope check via BOTH finite-difference eigenvalue differentiation
    # and the numerical Hellmann-Feynman integral approximation (13)
    def omega2_of_R(R):
        E_sh = mp.findroot(
            lambda E: shoot_L1_even(R, E, L=24, h=mp.mpf("0.05"), N=44)[0],
            (mp.mpf("-0.76"), mp.mpf("-0.74")),
            solver="anderson",
            tol=mp.mpf("1e-50"),
        )
        return 1 + E_sh

    eps = mp.mpf("1e-14")
    slope_fd = (omega2_of_R(R_star_L1 + eps) - omega2_of_R(R_star_L1 - eps)) / (2 * eps)
    slope_int = hf_integral_slope_L1(R_star_L1, mp.mpf("-0.75"), L=24, h=mp.mpf("0.0625"), N=36)
    slope_diff = abs(slope_fd - slope_int)
    require(slope_diff < mp.mpf("1e-18"), f"FD vs HF integral slope mismatch: {slope_diff}")
    require(mp.mpf("-0.416615974816") < slope_int < mp.mpf("-0.416615974812"), "HF slope outside narrow bracket")
    print(f"Hellmann-Feynman slope (FD, eps=1e-14) = {mp.nstr(slope_fd, 30)}")
    print(f"Hellmann-Feynman slope (numerical HF integral approx) = {mp.nstr(slope_int, 30)}")
    print(f"|slope_FD - slope_integral| = {mp.nstr(slope_diff, 6)}")
    print("ALL MPMATH CROSS-CHECKS PASSED")


if __name__ == "__main__":
    main()
