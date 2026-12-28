---
title: "When a kink vibration splits the continuum: the double sine-Gordon half-harmonic threshold"
description: "A plain-language introduction to the global spectral count, strict monotonicity, and 20-digit computer-assisted enclosure of the half-harmonic resonance threshold R_* = 1.62274306 of the double sine-Gordon kink."
author: "Michaël Perreault"
date: "2026-12-28"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "The double sine-Gordon half-harmonic threshold"
---

**Abstract.** In the integrable sine-Gordon equation, a topological kink can translate freely without vibrating: its internal spectrum holds zero localized oscillatory modes. Deforming the potential by a single shape parameter $R > 0$ produces the *double sine-Gordon* kink, which traps a single internal vibration (shape mode) of frequency $\omega_D(R) \in (0, 1)$ below the continuous meson band $[1, \infty)$. When $\omega_D(R)$ drops to exactly $1/2$, its second harmonic $2\omega_D(R)$ reaches the continuum band edge $1$ from above: for $R < R_*$ ($2\omega_D(R) > 1$) the direct second-harmonic radiation channel is open, and for $R > R_*$ ($2\omega_D(R) < 1$) it closes, a threshold transition investigated numerically in kink collisions. While earlier analytical work focused primarily on perturbative expansions near $R = 0$ and large-$R$ asymptotics, this plain-language essay explains how a supersymmetric Darboux transformation turns the complicated fluctuation potential into a clean single-well problem sandwiched above the classic Pöschl-Teller potential. That single step proves that the kink supports exactly one vibrational mode for all $R > 0$, that its frequency drops strictly monotonically across the entire half-line $(0, \infty)$, and that the half-harmonic threshold occurs at a unique parameter $R_* \in [1.62274305836286673202, 1.62274305836286673203]$, certified by zero-`libm` C99 interval arithmetic and a standalone Lean 4 formalization. It accompanies the research paper *Certified Global Spectral Count, Monotonicity, and Half-Harmonic Resonance Threshold of the Double Sine-Gordon Kink*.

**Keywords.** Double sine-Gordon equation; kink shape mode; half-harmonic threshold; Darboux transformation; Pöschl-Teller potential; computer-assisted proof; Lean 4.

**MSC 2020.** 35P15 (primary); 35Q51, 34L15, 65G40, 81T10 (secondary).

*Version 1.0.1, 2026-12-28. DOI: [10.5281/zenodo.25729832](https://doi.org/10.5281/zenodo.25729832). Research note. This text is licensed under CC BY 4.0.*

# A solitary wave with a tunable internal note {#sec.kink}

In one-dimensional field theory, the sine-Gordon equation describes smooth topological twists called *kinks* that interpolate between two adjacent vacuum states. A pure sine-Gordon kink is remarkably rigid: aside from sliding sideways at zero energy cost, it has no internal vibrational mode. Add a second harmonic term controlled by a parameter $R > 0$, however, and the kink splits into two overlapping sub-kinks separated by a distance proportional to $R$. As soon as $R > 0$, a genuine localized vibration called the *shape mode* emerges below the radiation continuum with squared frequency $\omega_D^2(R) < 1$ [CPS86; SEBW86; GMABS18].

In nonlinear wave dynamics, a vibration at frequency $\omega_D$ acts as a periodic source at multiples $2\omega_D, 3\omega_D, \dots$ through quadratic and higher-order nonlinearities. As long as $\omega_D > 1/2$, the second harmonic $2\omega_D$ already exceeds the continuum threshold $1$ and radiates waves efficiently into empty space. When $\omega_D$ drops below $1/2$, that direct second-harmonic radiation channel closes, leaving only weaker higher-order radiation. Campos and Mohammadi [CM21] observed this half-harmonic crossing $\omega_D(R_*) = 1/2$ ($\omega_D^2(R_*) = 1/4$) numerically and showed how it alters wobbling kink collisions.

Why was a global non-perturbative proof across all $R > 0$ still needed? Near $R = 0$, perturbation theory gives $\omega_D^2 = 1 - (256/9)\eta^2 + O(\eta^3)$ in terms of $4\eta = \sinh^2 R$ [CLY26], which works only when $\eta \ll 1$, while large-$R$ asymptotics treat two weakly overlapping sub-kinks [SS79; CSW83; Mal07]. At the half-harmonic threshold, $\eta_* \approx 1.482$, well beyond small-parameter expansions.

# A Darboux mirror reveals global order {#sec.darboux}

Linearizing around the double sine-Gordon kink yields a complicated Schrödinger potential $U_R(x)$ with a central barrier and side wells. Yet because the kink can translate freely, $\phi_R'(x) > 0$ is an exact zero-energy ground state of the linearized operator $L_{0,R}$. Factoring out that zero mode with a first-order Darboux (supersymmetric) transformation replaces $L_{0,R}$ with its partner operator $L_{1,R} = -\partial_x^2 + 1 + Q_{1,R}(x)$, where the new potential well is remarkably simple [CLY26]:
$$Q_{1,R}(x) = -\frac{2\sinh^2 R}{\cosh^2 x\,(\sinh^2 R + \cosh^2 x)}.$$

This single formula unlocks the entire parameter half-line $R \in (0, \infty)$ at once:

1. **Sandwiched above Pöschl-Teller.** Everywhere on the real line, $Q_{1,R}(x)$ lies strictly between $-2\,\mathrm{sech}^2 x$ and $0$. Because the classic Pöschl-Teller potential $-2\,\mathrm{sech}^2 x$ traps exactly one bound state [PT33], variational comparison proves immediately that $L_{1,R}$ has at most one bound state below $1$, while a broad plateau test function proves at least one exists. Thus $L_{0,R}$ has **exactly two** discrete eigenvalues below $1$ for every $R > 0$: the zero translation mode and the unique odd shape mode $\omega_D^2(R) \in (0, 1)$.
2. **Everywhere downward in $R$.** Differentiating $Q_{1,R}(x)$ with respect to $R$ gives $-4\sinh R \cosh R / (\sinh^2 R + \cosh^2 x)^2 < 0$ at every point $x$ and every $R > 0$. By the Hellmann-Feynman principle [Fey39], pulling the sub-kinks farther apart deepens $Q_{1,R}$ everywhere, so $\omega_D^2(R)$ drops strictly monotonically from $1$ (at $R = 0$) to $0$ (as $R \to \infty$). Therefore $\omega_D^2(R) = 1/4$ can happen at **one and only one** parameter $R_*$.

Figure 1 shows the pointwise sandwich $-2\,\mathrm{sech}^2 x < Q_{1,R}(x) < 0$ together with the strictly decreasing eigenvalue curve $\omega_D^2(R)$ crossing $1/4$ at $R_*$.

![Darboux partner potential sandwich and global monotone eigenvalue curve. Left: pointwise ordering between the lower Pöschl-Teller well and the zero continuum edge for three parameter values. Right: strictly decreasing shape eigenvalue crossing 1/4 uniquely at R_* near 1.62274306 with zoomed inset of the certified enclosure.](../figures/fig1_darboux_potential_and_spectrum.png){width=90%}

<!-- audio-description
Two-panel plot showing the Darboux partner potential Q_{1,R}(x) sandwiched strictly between -2 sech^2(x) and 0 on the left, and the strictly decreasing eigenvalue omega_D^2(R) crossing the dashed threshold 1/4 at a single vermilion point R_* near 1.62274306 on the right, with a zoomed inset of the certified bracket.
-->

Because the curve crosses $\omega_D^2 = 1/4$ strictly downward at $R_*$, locating the threshold reduces to enclosing the parameter value where the even solution of the Darboux partner equation changes its oscillation count from zero to one.

# Trapping the root to 20 digits with zero finite-box gap {#sec.sturm}

To pin down $R_*$ without finite-box boundary errors, we integrate the even shooting equation $v'' = (3/4 + Q_{1,R}) v$ from $x = 0$ out to $X_* = 24$ (for the IEEE-754 binary64 outer bracket) and $X_* = 30$ (for the 20-digit rational bracket). At $R_{\mathrm{lo}} = 1.62274305836286673202$, $v(x)$ remains strictly positive all the way to $X_* = 30$ with $v'(30) > 0$. Beyond $X_*$, the exponential tail bound $Q_{1,R}(x) \ge -32\sinh^2 R\,e^{-4x}$ keeps $3/4 + Q_{1,R}(x)$ positive and increasing, so convexity forces $v(x)$ to grow monotonically to infinity and Green's identity certifies $\omega_D^2(R_{\mathrm{lo}}) > 1/4$. At $R_{\mathrm{hi}} = 1.62274305836286673203$, $v(x)$ has its first negative sampled mesh point at $x_0 = 28.1875 < 30$ (so the true zero lies strictly earlier), certifying $\omega_D^2(R_{\mathrm{hi}}) < 1/4$. Figure 2 shows this bifurcation and the Riccati tail potential.

![Sturm shooting bifurcation at energy 1/4 and Riccati tail potential. Left: solution at R_lo stays strictly positive past the tail match X_* = 24 while the solution at R_hi has its first negative mesh sample at 18.8125. Right: ODE coefficient 3/4 + Q_{1,R}(x) and its analytic lower bound converging monotonically toward 3/4.](../figures/fig2_sturm_bracket.png){width=90%}

<!-- audio-description
Two-panel plot of the Sturm bracket at energy 1/4. Panel (a) shows the blue curve for R_lo bending upward into the positive Riccati tail past X_* = 24 and the vermilion curve for R_hi hitting its first negative mesh sample at x_0 = 18.8125 (zero strictly earlier), with a log-scale inset over [0, 24]. Panel (b) plots 3/4 + Q_{1,R}(x) and its analytic exponential lower bound rising into the strictly positive tail above 0.7499999999.
-->

Repeating the same enclosure at $X_* = 30$ narrows the parameter interval all the way down to $20$ decimal digits while keeping a wide positive safety margin in the Riccati tail.

# Three independent verification pillars {#sec.verification}

Every numerical inequality is proved by a standalone strict-C99 interval certifier using 106-bit double-double midpoint arithmetic and hardware MXCSR upward rounding with zero `libm` calls, audited at the machine-instruction level for zero FMA, hardware square-root, or x87 instructions, verified byte-identically across `-O0`, `-O2`, and `UBSan`, and tested against six targeted sabotage perturbations [Moo66; Tuc11]. An independent 60-digit working-precision `mpmath` script verifies all algebraic identities, locates the crossing on both the original operator $L_{0,R}$ and the Darboux partner $L_{1,R}$ to agreement $5.94 \times 10^{-36}$, and cross-checks the Hellmann-Feynman derivative via centered finite differences and a high-precision numerical integral approximation. Finally, a standalone zero-`sorry` Lean 4.36.0 formalization proves 42 audited structural declarations across ordered-field hyperbolic calculus, Darboux factorizations, Pöschl-Teller comparison, global monotonicity, Riccati tail non-oscillation, zero-energy algebraic model checks over the rationals and $\mathbb{Q}(\sqrt{2})$ (witnessing non-contradiction of the algebraic field and spectral structures and rejecting trivial constant shots, while the real Sobolev $H^2(\mathbb{R})$ realization and $\omega_D^2 = 1/4$ crossing remain analytic prose), and exact rational certificate bounds using standard axioms only.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI), Qwen (Alibaba) and Grok (xAI) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read-paper .unnumbered}

This introduction accompanies the research paper *Certified Global Spectral Count, Monotonicity, and Half-Harmonic Resonance Threshold of the Double Sine-Gordon Kink* by Michaël Perreault (version 1.0, December 2026), which contains all formal proofs, exact hexadecimal certificates, the C99 certifier, the 60-digit working-precision `mpmath` cross-check (displaying 52 significant root digits and a high-precision numerical Hellmann-Feynman integral approximation), and the Lean 4.36.0 formalization (target public repository: https://github.com/mik-tf/double-sine-gordon-half-harmonic-threshold).

# References {#sec.refs .unnumbered}

- **[CM21]** J. G. F. Campos, A. Mohammadi, *Wobbling double sine-Gordon kinks*, J. High Energy Phys. **2021** (2021), no. 9, 067, doi:10.1007/JHEP09(2021)067, arXiv:2103.04908.
- **[CPS86]** D. K. Campbell, M. Peyrard, P. Sodano, *Kink-antikink interactions in the double sine-Gordon equation*, Physica D **19** (1986), no. 2, 165-205, doi:10.1016/0167-2789(86)90019-9.
- **[CLY26]** G. Chen, Y. Li, Z. Yang, *Asymptotic stability of moving kinks with an internal mode*, arXiv:2611.13279 (2026).
- **[Fey39]** R. P. Feynman, *Forces in molecules*, Phys. Rev. **56** (1939), no. 4, 340-343, doi:10.1103/PhysRev.56.340.
- **[GMABS18]** V. A. Gani, A. Moradi Marjaneh, A. Askari, E. Belendryasova, D. Saadatmand, *Scattering of the double sine-Gordon kinks*, Eur. Phys. J. C **78** (2018), no. 4, 345, doi:10.1140/epjc/s10052-018-5813-1, arXiv:1711.01918.
- **[Moo66]** R. E. Moore, *Interval Analysis*, Prentice-Hall, Englewood Cliffs, NJ, 1966.
- **[PT33]** G. Pöschl, E. Teller, *Bemerkungen zur Quantenmechanik des anharmonischen Oszillators*, Z. Phys. **83** (1933), 143-151.
- **[SEBW86]** P. Sodano, M. El-Batanouny, C. R. Willis, *Eigenfunctions of the small oscillations about the double-sine-Gordon kink*, Phys. Rev. B **34** (1986), no. 7, 4936-4939, doi:10.1103/PhysRevB.34.4936.
- **[Tuc11]** W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton University Press, Princeton, NJ, 2011.
