#!/usr/bin/env python3
"""
Generate two publication-grade Okabe-Ito figures for the Double Sine-Gordon
Global Half-Harmonic Resonance manuscript:
  1. figures/fig1_darboux_potential_and_spectrum.pdf (and .png)
  2. figures/fig2_sturm_bracket.pdf (and .png)

All certified bounds are parsed directly from results/cert_output.txt and
results/mpmath_crosscheck.txt (no hardcoded duplicate certificate tables).
"""

import math
import os
import re
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Okabe-Ito colorblind-safe palette
OI_BLUE = "#0072B2"
OI_VERM = "#D55E00"
OI_GREEN = "#009E73"
OI_ORANGE = "#E69F00"
OI_PURPLE = "#CC79A7"
OI_SKY = "#56B4E9"
OI_BLACK = "#000000"
OI_GREY = "#555555"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 10.0,
    "axes.titlesize": 10.4,
    "axes.labelsize": 10.0,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.7,
    "savefig.dpi": 300,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.normpath(os.path.join(SCRIPT_DIR, ".."))
CERT_PATH = os.path.join(ROOT_DIR, "results", "cert_output.txt")
MPMATH_PATH = os.path.join(ROOT_DIR, "results", "mpmath_crosscheck.txt")


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def parse_cert(path):
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()

    m_dbl = re.search(
        r"=== IEEE-754 Binary64 Outer Bracket.*?===\s+"
        r"R_lo = ([0-9.]+) \(dd=\([^)]+\),\s*bin64_out=\[([^,]+),\s*([^\]]+)\]\)\s+"
        r"R_hi = ([0-9.]+) \(dd=\([^)]+\),\s*bin64_out=\[([^,]+),\s*([^\]]+)\]\)",
        text,
        re.S,
    )
    require(m_dbl is not None, f"Missing IEEE-754 Binary64 Outer Bracket in {path}")

    m_20 = re.search(
        r"=== 20-Digit Rational Bracket.*?===\s+"
        r"R_lo = ([0-9.]+).*?\n"
        r"R_hi = ([0-9.]+).*?\n"
        r".*?Hellmann-Feynman slope.*?in \[([+-]?[0-9.]+),\s*([+-]?[0-9.]+)\]",
        text,
        re.S,
    )
    require(m_20 is not None, f"Missing 20-Digit Rational Bracket in {path}")

    m_v = re.search(
        r"X_star = 24\.00\s+"
        r"R_lo: min v\(\[0,X_\*\]\) >= ([0-9.eE+-]+), v\(X_\*\) in \[([0-9.eE+-]+),\s*([0-9.eE+-]+)\].*?\n"
        r"R_lo: tail.*?\n"
        r"R_hi: v\(X_\*\) in \[([0-9.eE+-]+),\s*([0-9.eE+-]+)\].*?first_negative_step_x = ([0-9.]+)",
        text,
        re.S,
    )
    require(m_v is not None, f"Missing X_star = 24.00 diagnostics in {path}")

    return {
        "R_lo_dbl": float.fromhex(m_dbl.group(2).strip()),
        "R_hi_dbl": float.fromhex(m_dbl.group(6).strip()),
        "R_lo_dbl_hex": m_dbl.group(2).strip(),
        "R_hi_dbl_hex": m_dbl.group(6).strip(),
        "R_lo_20d_str": m_20.group(1),
        "R_hi_20d_str": m_20.group(2),
        "slope_lo": float(m_20.group(3)),
        "slope_hi": float(m_20.group(4)),
        "v_lo_min": float(m_v.group(1)),
        "v_lo_end": 0.5 * (float(m_v.group(2)) + float(m_v.group(3))),
        "v_hi_end": 0.5 * (float(m_v.group(4)) + float(m_v.group(5))),
        "first_neg_x_24": float(m_v.group(6)),
    }


def parse_mpmath(path):
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    m_r = re.search(r"R_\*\s*\(60-dps L1,\s*52 sig\):\s*([0-9.]+)", text)
    m_s = re.search(r"Hellmann-Feynman slope \((?:exact integral|numerical HF integral approx)\)\s*=\s*([+-]?[0-9.]+)", text)
    require(m_r is not None and m_s is not None, f"Missing R_* or slope in {path}")
    return float(m_r.group(1)), float(m_s.group(1))


def taylor_step_L1(x0, h, u0, v0, S, E_shift, N=30):
    s = [mp.mpf(0)] * (N + 1)
    c = [mp.mpf(0)] * (N + 1)
    D = [mp.mpf(0)] * (N + 1)
    Q = [mp.mpf(0)] * (N + 1)
    u = [mp.mpf(0)] * (N + 1)
    v = [mp.mpf(0)] * (N + 1)

    s[0] = mp.tanh(x0)
    c[0] = 1 - s[0] ** 2
    D[0] = 1 + S * c[0]
    Q[0] = -2 * S * (c[0] ** 2) / D[0]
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


def shoot_L1_even_profile(R_mp, E_shift=mp.mpf("-0.75"), L=24, h=mp.mpf("0.0625"), N=30):
    mp.mp.dps = 35
    S = mp.sinh(R_mp) ** 2
    n_steps = int(round(float(L) / float(h)))
    hs = mp.mpf(L) / n_steps
    u, v = mp.mpf(1), mp.mpf(0)
    xs = [0.0]
    us = [1.0]
    x = mp.mpf(0)
    for _ in range(n_steps):
        u, v = taylor_step_L1(x, hs, u, v, S, E_shift, N=N)
        x += hs
        xs.append(float(x))
        us.append(float(u))
    return np.array(xs), np.array(us)


def compute_omega_D_sq_curve(R_vals):
    """Compute ground eigenvalue omega_D^2(R) = 1 + E_shift(R) of L_{1,R} accurately."""
    mp.mp.dps = 30
    out = []
    # For small R, omega_D^2(R) = 1 - kappa^2 where kappa ~ integral Q_{1,R} / 2 ~ R^2,
    # so shooting/FD needs a wider domain when R is small.
    for R in R_vals:
        if R < 1e-4:
            out.append(1.0)
            continue
        S = math.sinh(R) ** 2
        if R < 0.35:
            # Accurate small-R shooting with mpmath on L=60
            def ev_fn(E_sh):
                # Shoot from 0 to L=40
                u, _ = taylor_step_L1(mp.mpf(0), mp.mpf("0.25"), mp.mpf(1), mp.mpf(0), mp.mpf(S), E_sh, N=20)
                x = mp.mpf("0.25")
                v = mp.mpf(0)
                # Fast adaptive FD on [-60, 60] with M=600
                return u
            L = 60.0
            M = 500
        else:
            L = 16.0
            M = 280
        dx = 2.0 * L / (M + 1)
        x_grid = np.linspace(-L + dx, L - dx, M)
        diag = np.full(M, 2.0 / (dx * dx))
        off = np.full(M - 1, -1.0 / (dx * dx))
        ch2 = np.cosh(x_grid) ** 2
        Q = -2.0 * S / (ch2 * (S + ch2))
        H = np.diag(diag + Q) + np.diag(off, 1) + np.diag(off, -1)
        # Only need lowest eigenvalue via scipy.linalg.eigh_tridiagonal
        from scipy.linalg import eigh_tridiagonal
        evals = eigh_tridiagonal(diag + Q, off, eigvals_only=True, select="i", select_range=(0, 0))
        out.append(min(1.0, 1.0 + float(evals[0])))
    return np.array(out)


def make_fig1(cert, R_star, slope_mp):
    """Fig 1: Darboux partner potential Q_{1,R}(x) vs -2 sech^2(x) and global monotone omega_D^2(R)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.45), constrained_layout=True)

    # Panel (a): Q_{1,R}(x) sandwich -2 sech^2(x) < Q_{1,R}(x) < 0
    x = np.linspace(-4.2, 4.2, 500)
    ch2 = np.cosh(x) ** 2
    q_pt = -2.0 / ch2

    def Q1(R):
        S = math.sinh(R) ** 2
        return -2.0 * S / (ch2 * (S + ch2))

    q_r08 = Q1(0.8)
    q_rstar = Q1(R_star)
    q_r25 = Q1(2.5)

    ax1.axhline(0.0, color=OI_BLACK, ls="--", lw=1.0, label=r"Continuum edge $Q = 0$")
    ax1.fill_between(x, q_pt, 0.0, color=OI_SKY, alpha=0.12)
    ax1.plot(x, q_pt, color=OI_BLACK, ls="-.", lw=1.6,
             label=r"Pöschl-Teller $-2\,\mathrm{sech}^2 x$ (1 bound state)")
    ax1.plot(x, q_r08, color=OI_GREEN, lw=1.7, label=r"$Q_{1,R}(x)$ at $R = 0.8$")
    ax1.plot(x, q_rstar, color=OI_VERM, lw=2.0, label=rf"$Q_{{1,R_*}}(x)$ at $R_* \approx {R_star:.4f}$")
    ax1.plot(x, q_r25, color=OI_BLUE, lw=1.7, label=r"$Q_{1,R}(x)$ at $R = 2.5$")

    ax1.annotate("", xy=(0.0, -1.90), xytext=(0.0, -0.78),
                 arrowprops=dict(arrowstyle="->", color=OI_PURPLE, lw=1.5))
    ax1.text(0.42, -1.42, r"$\partial_R Q_{1,R} < 0$" + "\n" + r"(all $R > 0$)",
             fontsize=8.3, color="#7A1F52", va="center",
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec=OI_PURPLE, lw=0.65, alpha=0.92))

    ax1.set_xlim(-4.2, 4.2)
    ax1.set_ylim(-2.14, 0.82)
    ax1.set_xlabel(r"Spatial coordinate $x$")
    ax1.set_ylabel(r"Darboux partner potential $Q_{1,R}(x)$")
    ax1.set_title(r"(a) Pointwise sandwich $-2\,\mathrm{sech}^2 x < Q_{1,R}(x) < 0$")
    ax1.grid(True, ls=":", lw=0.5, alpha=0.55)
    ax1.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, fontsize=7.4, columnspacing=0.9)

    # Panel (b): Monotone omega_D^2(R) crossing 1/4 uniquely at R_*
    R_grid = np.linspace(0.0, 3.3, 180)
    om2 = compute_omega_D_sq_curve(R_grid)

    ax2.axhspan(0.0, 0.25, color=OI_ORANGE, alpha=0.09, zorder=0)
    ax2.axhspan(0.25, 1.0, color=OI_SKY, alpha=0.09, zorder=0)
    ax2.axhline(1.0, color=OI_GREY, ls=":", lw=1.0)
    ax2.axhline(0.25, color=OI_BLACK, ls="--", lw=1.1, label=r"Half-harmonic threshold $\omega_D^2 = 1/4$")
    ax2.plot(R_grid, om2, color=OI_BLUE, lw=2.1, label=r"Illustrative $\omega_D^2(R)$ (finite-box FD, clipped at $1$)")

    # Certified tangent at R_*
    Rt = np.linspace(R_star - 0.55, R_star + 0.55, 50)
    slope_lo_out = math.floor(cert["slope_lo"] * 1e6) / 1e6
    slope_hi_out = math.ceil(cert["slope_hi"] * 1e6) / 1e6
    ax2.plot(Rt, 0.25 + slope_mp * (Rt - R_star), color=OI_VERM, ls="--", lw=1.4,
             label=rf"Certified slope $\in [{slope_lo_out:.6f}, {slope_hi_out:.6f}]$")
    ax2.plot([R_star], [0.25], "o", color=OI_VERM, mec="white", mew=1.0, ms=7.0, zorder=6)

    ax2.text(0.58, 0.42, r"$\omega_D > 1/2$ ($2\omega_D > 1$)", fontsize=8.0, color=OI_BLUE,
             ha="center", bbox=dict(boxstyle="round,pad=0.2", fc="white", ec=OI_BLUE, lw=0.6, alpha=0.9))
    ax2.text(2.62, 0.11, r"$\omega_D < 1/2$ ($2\omega_D < 1$)", fontsize=8.0, color="#994F00",
             ha="center", bbox=dict(boxstyle="round,pad=0.2", fc="white", ec=OI_ORANGE, lw=0.6, alpha=0.9))
    ax2.annotate(rf"Unique root $R_*$" + "\n" + rf"$\approx {R_star:.8f}$",
                 xy=(R_star, 0.25), xytext=(2.05, 0.42),
                 fontsize=8.2, color=OI_BLACK,
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec=OI_VERM, lw=0.75, alpha=0.94),
                 arrowprops=dict(arrowstyle="->", color=OI_VERM, lw=1.1))

    # Zoomed inset placed cleanly below y = 1.0 line
    ax_in = ax2.inset_axes([0.52, 0.51, 0.45, 0.34])
    r_lo_d, r_hi_d = cert["R_lo_dbl"], cert["R_hi_dbl"]
    ax_in.axvspan(r_lo_d, r_hi_d, color=OI_SKY, alpha=0.25, label="IEEE-754 bracket")
    ax_in.axvline(R_star, color=OI_VERM, lw=1.8, label=r"Schematic 20d $[R_{\mathrm{lo}}, R_{\mathrm{hi}}]$")
    ax_in.axhline(0.25, color=OI_BLACK, ls="--", lw=0.9)
    r_in = np.linspace(r_lo_d - 3e-14, r_hi_d + 3e-14, 30)
    ax_in.plot(r_in, 0.25 + slope_mp * (r_in - R_star), color=OI_BLUE, lw=1.5)
    ax_in.set_xlim(r_lo_d - 3e-14, r_hi_d + 3e-14)
    ax_in.set_ylim(0.25 - 6e-14, 0.25 + 6e-14)
    ax_in.set_xticks([r_lo_d, r_hi_d])
    ax_in.set_xticklabels([r"$R_{\mathrm{lo}}^{\mathrm{dbl}}$", r"$R_{\mathrm{hi}}^{\mathrm{dbl}}$"], fontsize=7.3)
    ax_in.set_yticks([0.25])
    ax_in.set_yticklabels(["0.25"], fontsize=7.3)
    ax_in.set_title(r"Schematic zoom: bin64 $\leq 1.5011\times 10^{-13}$ (20d: $10^{-20}$)", fontsize=6.7, pad=2)
    ax_in.grid(True, ls=":", lw=0.45, alpha=0.6)

    ax2.set_xlim(0.0, 3.3)
    ax2.set_ylim(0.0, 1.07)
    ax2.set_xlabel(r"Double sine-Gordon parameter $R$ ($S = \sinh^2 R$)")
    ax2.set_ylabel(r"Odd shape eigenvalue $\omega_D^2(R)$")
    ax2.set_title(r"(b) Global strict monotonicity $d\omega_D^2/dR < 0$ on $(0, \infty)$")
    ax2.grid(True, ls=":", lw=0.5, alpha=0.55)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.94, fontsize=7.4)

    out_pdf = os.path.join(SCRIPT_DIR, "fig1_darboux_potential_and_spectrum.pdf")
    out_png = os.path.join(SCRIPT_DIR, "fig1_darboux_potential_and_spectrum.png")
    fig.savefig(out_pdf)
    fig.savefig(out_png)
    plt.close(fig)
    print(f"Wrote {out_pdf} and {out_png}")


def _hex_to_mpf(hex_str):
    from fractions import Fraction
    fr = Fraction.from_float(float.fromhex(hex_str))
    return mp.mpf(fr.numerator) / mp.mpf(fr.denominator)


def make_fig2(cert):
    """Fig 2: Certified Sturm bracket v(x) at R_lo vs R_hi and Riccati tail q_half(x)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.45), constrained_layout=True)

    r_lo = _hex_to_mpf(cert["R_lo_dbl_hex"])
    r_hi = _hex_to_mpf(cert["R_hi_dbl_hex"])
    xs, v_lo = shoot_L1_even_profile(r_lo, L=25.0, h=mp.mpf("0.0625"))
    _, v_hi = shoot_L1_even_profile(r_hi, L=25.0, h=mp.mpf("0.0625"))

    # Panel (a): Bifurcation tail on x in [14.5, 25.0] with zero vertical clipping
    mask = xs >= 14.5
    scale = 1e5
    ax1.axhline(0.0, color=OI_BLACK, ls="--", lw=1.05, label=r"Zero crossing threshold $v = 0$")
    ax1.axvline(24.0, color=OI_GREY, ls=":", lw=1.1, label=r"Tail match $X_* = 24$")
    ax1.axvspan(24.0, 25.0, color=OI_GREEN, alpha=0.10)

    ax1.plot(xs[mask], scale * v_lo[mask], color=OI_BLUE, lw=2.0,
             label=rf"$R_{{\mathrm{{lo}}}}$ ($v > 0$ on $[0, 24]$, $v'(24) > 0$)")
    ax1.plot(xs[mask], scale * v_hi[mask], color=OI_VERM, lw=2.0,
             label=rf"$R_{{\mathrm{{hi}}}}$ (first neg. step $x_0 = {cert['first_neg_x_24']:.4f}$)")

    # Mark first negative step and endpoints at X_* = 24.0
    idx_neg = int(round(cert["first_neg_x_24"] / 0.0625))
    idx_24 = int(round(24.0 / 0.0625))
    ax1.plot([xs[idx_neg]], [scale * v_hi[idx_neg]], "o", color=OI_VERM, mec="white", mew=0.9, ms=6.0, zorder=6)
    ax1.plot([24.0], [scale * v_lo[idx_24]], "s", color=OI_BLUE, mec="white", mew=0.9, ms=6.0, zorder=6)
    ax1.plot([24.0], [scale * v_hi[idx_24]], "s", color=OI_VERM, mec="white", mew=0.9, ms=6.0, zorder=6)

    ax1.annotate(rf"First neg. sample" + "\n" + rf"$x_0 = {xs[idx_neg]:.4f}$" + "\n" + r"(zero $< 18.8125$)",
                 xy=(xs[idx_neg], scale * v_hi[idx_neg]), xytext=(16.9, 0.55),
                 fontsize=7.7, color=OI_BLACK,
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec=OI_VERM, lw=0.7, alpha=0.94),
                 arrowprops=dict(arrowstyle="->", color=OI_VERM, lw=1.0))
    ax1.text(24.08, 0.45, r"Tail" + "\n" + r"$[X_*,\infty)$" + "\n" + r"$v\to+\infty$",
             fontsize=7.3, color=OI_GREEN, va="center")

    ax1.set_xlim(14.5, 25.0)
    ax1.set_ylim(-3.55, 2.85)
    ax1.set_xlabel(r"Spatial coordinate $x$")
    ax1.set_ylabel(r"Scaled solution $10^{5}\,v(x)$")
    ax1.set_title(r"(a) Sturm bracket on $[14.5, 25.0]$ ($E = 1/4$, unclipped ends)")
    ax1.grid(True, ls=":", lw=0.5, alpha=0.55)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.4)

    # Inset cleanly placed in lower-left empty quadrant, well below y = 0 dashed line
    mask_24 = xs <= 24.0
    ax_in = ax1.inset_axes([0.07, 0.07, 0.42, 0.34])
    ax_in.semilogy(xs[mask_24], np.maximum(np.abs(v_lo[mask_24]), 1e-12), color=OI_BLUE, lw=1.3, label=r"$|v_{\mathrm{lo}}|$")
    ax_in.semilogy(xs[mask_24], np.maximum(np.abs(v_hi[mask_24]), 1e-12), color=OI_VERM, ls="--", lw=1.2, label=r"$|v_{\mathrm{hi}}|$")
    ax_in.set_xlim(0.0, 24.0)
    ax_in.set_ylim(1e-8, 2.0)
    ax_in.set_xticks([0, 12, 24])
    ax_in.set_yticks([1e-6, 1e-3, 1.0])
    ax_in.tick_params(labelsize=6.8)
    ax_in.set_title(r"Full $[0, 24]$ profile $|v(x)|$", fontsize=7.2, pad=2)
    ax_in.grid(True, ls=":", lw=0.4, alpha=0.55)

    # Panel (b): Riccati tail potential q_half(x) = 3/4 + Q_{1,R}(x)
    xq = np.linspace(0.0, 10.0, 500)
    S_star = math.sinh(float(r_lo)) ** 2
    ch2q = np.cosh(xq) ** 2
    q_half = 0.75 - 2.0 * S_star / (ch2q * (S_star + ch2q))
    q_lower = 0.75 - 32.0 * S_star * np.exp(-4.0 * xq)

    ax2.axhspan(0.0, 0.75, color=OI_SKY, alpha=0.08, zorder=0)
    ax2.axhline(0.75, color=OI_BLACK, ls="--", lw=1.1, label=r"Asymptotic limit $q_{\mathrm{half}} \to 3/4$")
    ax2.axhline(0.0, color=OI_GREY, ls=":", lw=1.0, label=r"Convexity threshold $q_{\mathrm{half}} = 0$")
    ax2.plot(xq, q_half, color=OI_BLUE, lw=2.0, label=r"$q_{\mathrm{half}}(x; R_{\mathrm{lo}}) = \frac{3}{4} + Q_{1,R_{\mathrm{lo}}}(x)$")
    mask_l = q_lower > -1.3
    ax2.plot(xq[mask_l], q_lower[mask_l], color=OI_VERM, ls="-.", lw=1.5,
             label=r"Lower bound $\frac{3}{4} - 32 S e^{-4x}$ (truncated below $-1.15$)")

    ax2.fill_between(xq[xq >= 3.0], 0.0, q_half[xq >= 3.0], color=OI_GREEN, alpha=0.14)
    ax2.text(6.5, 0.35, r"Strictly positive tail:" + "\n" + r"$q_{\mathrm{half}}(x) \geq \frac{3}{4} - 32 S e^{-4X_*}$" + "\n" + r"($> 0.7499999999$ for $X_* \geq 24$)",
             ha="center", va="center", fontsize=8.0, color=OI_GREEN,
             bbox=dict(boxstyle="round,pad=0.22", fc="white", ec=OI_GREEN, lw=0.7, alpha=0.92))

    ax2.set_xlim(0.0, 10.0)
    ax2.set_ylim(-1.15, 0.90)
    ax2.set_xlabel(r"Spatial coordinate $x$")
    ax2.set_ylabel(r"ODE coefficient $q_{\mathrm{half}}(x)$")
    ax2.set_title(r"(b) Riccati tail potential $q_{\mathrm{half}} = \frac{3}{4} + Q_{1,R} \to \frac{3}{4}$")
    ax2.grid(True, ls=":", lw=0.5, alpha=0.55)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=7.5)

    out_pdf = os.path.join(SCRIPT_DIR, "fig2_sturm_bracket.pdf")
    out_png = os.path.join(SCRIPT_DIR, "fig2_sturm_bracket.png")
    fig.savefig(out_pdf)
    fig.savefig(out_png)
    plt.close(fig)
    print(f"Wrote {out_pdf} and {out_png}")


def main():
    cert = parse_cert(CERT_PATH)
    R_star, slope_mp = parse_mpmath(MPMATH_PATH)
    make_fig1(cert, R_star, slope_mp)
    make_fig2(cert)
    print("ALL 2 FIGURES GENERATED CLEANLY")


if __name__ == "__main__":
    main()
