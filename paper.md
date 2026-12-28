---
title: "Certified Global Spectral Count, Monotonicity, and Half-Harmonic Resonance Threshold of the Double Sine-Gordon Kink"
description: "We prove global spectral count, strict monotonicity, and R_* in [1.62274305836286673202, 1.62274305836286673203] with slope in [-0.416615974816, -0.416615974812], certified via zero-libm C99 and Lean 4."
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
header_title: "Double sine-Gordon half-harmonic threshold"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We prove global spectral uniqueness, strict monotonicity, and a 20-digit enclosure for the half-harmonic threshold $\omega_D^2(R_*) = 1/4$ of the 1D double sine-Gordon kink across $R \in (0, \infty)$. Linearizing around $\phi_R(x) = 4\arctan(\sinh x / \cosh R)$ yields $L_{0,R} = -\partial_x^2 + U_R(x)$ with essential spectrum $[1, \infty)$ and even zero mode $\phi_R' > 0$. Darboux factorization $L_{0,R} = A_R^* A_R$ gives $L_{1,R} = A_R A_R^* = -\partial_x^2 + 1 + Q_{1,R}(x)$ with $Q_{1,R}(x) = -2 S / (\cosh^2 x\,(S + \cosh^2 x))$ and $S = \sinh^2 R > 0$. Comparing $-2\,\mathrm{sech}^2 x < Q_{1,R}(x) < 0$ against Pöschl-Teller proves that $L_{1,R}$ has one discrete eigenvalue $\omega_D^2(R) \in (0, 1)$ (even, simple) for every $R > 0$, so $L_{0,R}$ has two discrete eigenvalues below $1$: $0$ and the odd shape mode $\omega_D^2(R)$. Since $\partial_R Q_{1,R}(x) = -4\sinh R \cosh R / (\sinh^2 R + \cosh^2 x)^2 < 0$ everywhere, $d\omega_D^2/dR < 0$ on $(0, \infty)$ with limits $1$ ($R \to 0^+$) and $0$ ($R \to \infty$), yielding a unique $R_* > 0$ with $\omega_D(R_*) = 1/2$. Combining Sturm oscillation, Riccati tail non-oscillation ($3/4 + Q_{1,R}(x) \ge 3/4 - 32 S e^{-4 X_*} > 0$ on $[X_*, \infty)$), a zero-`libm` 106-bit C99 certifier (`-O0 == -O2 == UBSan`, zero FMA/hwsqrt/x87, $6/6$ sabotage rejections, $0$ inward decimal endpoints), 60-digit `mpmath` cross-checks, and a zero-`sorry` Lean 4.36.0 formalization (`42` audited out of `161` public theorems), we certify $R_* \in [1.62274305836286673202, 1.62274305836286673203]$ (width $10^{-20}$) inside $[1.62274305836280, 1.62274305836295]$ and $[\mathtt{0x1.9f6c16cd7aafdp+0}, \mathtt{0x1.9f6c16cd7ada1p+0}]$, with slope $d\omega_D^2/dR|_{R_*} \in [-0.416615974816, -0.416615974812] < 0$.

**Keywords.** Double sine-Gordon equation, kink internal mode, half-harmonic threshold, Darboux factorization, Pöschl-Teller comparison, Hellmann-Feynman monotonicity, computer-assisted proof, interval arithmetic, Lean 4.

**MSC 2020.** 35P15 (primary); 35Q51, 34L15, 65G40, 81T10 (secondary).

*Version 1.0.1, 2026-12-28. DOI: [10.5281/zenodo.25729832](https://doi.org/10.5281/zenodo.25729832). Research paper. The text and figures are licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Background and prior work {#sec.background}

The one-dimensional double sine-Gordon equation is a canonical non-integrable deformation of the integrable sine-Gordon model, arising in spin-wave propagation in superfluid ${}^3\mathrm{He}$-B, Josephson junctions, and quasi-one-dimensional magnetic chains. Unlike the pure sine-Gordon kink, whose small-oscillation spectrum consists of the zero-energy translation mode, the bounded odd threshold resonance $\tanh x$ at the continuum edge $E = 1$, and the continuous spectrum $[1, \infty)$ (with no discrete internal mode in $(0, 1)$), the double sine-Gordon kink supports a genuine localized vibrational internal (shape) mode of squared frequency $\omega_D^2(R) \in (0, 1)$ below the meson continuum $[1, \infty)$.

In pioneering investigations of double sine-Gordon kink-antikink scattering, Campbell, Peyrard, and Sodano [CPS86] reported multi-bounce collision resonances numerically and interpreted them via energy exchange between the translational and internal modes, while Sodano, El-Batanouny, and Willis [SEBW86] explicitly applied a supersymmetric operator analysis to small oscillations about the double sine-Gordon kink. Gani, Moradi Marjaneh, Askari, Belendryasova, and Saadatmand [GMABS18] wrote out the explicit fluctuation potential $U_R(x)$ in kink-scattering studies and documented capture, escape, and oscillon phenomena across the model parameter. More recently, Campos and Mohammadi [CM21] observed physically and numerically the half-harmonic threshold $\omega_D(R_*) = 1/2$ (corresponding to the band-edge equality $\omega_D^2(R_*) = 1/4$, where $2\omega_D = 1$ meets the bottom of the continuous spectrum $[1, \infty)$, separating the $R < R_*$ regime with an open propagating second-harmonic channel $2\omega_D > 1$ from $R > R_*$, though the linear spectral theorem does not determine collision windows or nonlinear radiative decay at equality), and noted its role in changing the decay and collision dynamics of excited kinks. Most recently, in a rigorous asymptotic stability study of moving kinks with an internal mode, Chen, Li, and Yang [CLY26, sec. 10, prop. 10.1] derived the exact first Darboux partner operator $L_{1,R}$ (in parameter $4\eta = \sinh^2 R$) and carried out a small-$\eta$ perturbative expansion $\omega_D^2 = 1 - (256/9)\eta^2 + O(\eta^3)$ for $0 < \eta \ll 1$ (valid near the sine-Gordon limit $R = 0$, whereas the half-harmonic threshold $R_* \approx 1.62274$ corresponds to $\eta_* = \frac{1}{4}\sinh^2 R_* \approx 1.482$, far outside the perturbative regime). Broader soliton-resonance and spectral-threshold phenomena also appear in impurity-kink scattering [AORW19].

To state our contribution honestly and precisely: the double sine-Gordon kink profile and fluctuation operator [SEBW86; GMABS18], the physical identification of the half-harmonic threshold $\omega_D = 1/2$ and its second-harmonic radiation mechanism [CM21], and the exact Darboux partner potential formula and small-$\eta$ perturbative expansion [CLY26] are all prior work. To the extent established in the literature located in this section and our dated search, what remained open is a complete, non-perturbative global mathematical proof covering the entire parameter half-line $R \in (0, \infty)$ together with a machine-checked structural formalization and a rigorous, zero-`libm` computer-assisted enclosure of $R_*$ and its crossing slope. Specifically, the present paper contributes four new results:

1. **Exact global discrete eigenvalue count for all $R > 0$.** Using the Pöschl-Teller comparison $-2\,\mathrm{sech}^2 x < Q_{1,R}(x) < 0$, we prove that $L_{1,R}$ possesses exactly one discrete eigenvalue $\omega_D^2(R) \in (0, 1)$ for every $R \in (0, \infty)$, and hence $L_{0,R}$ possesses exact discrete spectrum $\{0, \omega_D^2(R)\}$ below $[1, \infty)$ (the even zero mode $E_0 = 0$ and the unique odd shape mode $\omega_D^2(R)$).
2. **Global strict monotonicity and uniqueness on $(0, \infty)$.** From $\partial_R Q_{1,R}(x) < 0$ pointwise everywhere, Hellmann-Feynman / Rayleigh-quotient comparison gives $d\omega_D^2/dR < 0$ globally on $(0, \infty)$ (ruling out any non-monotonicity or multiple crossings), proving that $\omega_D^2(R) = 1/4$ (and indeed every sub-continuum resonance threshold $\omega_D = 1/n$ for integer $n \ge 2$) occurs at a globally unique $R \in (0, \infty)$.
3. **20-digit zero-`libm` C99 enclosure of $R_*$ and its Hellmann-Feynman slope.** Combining Picard-validated degree-26 Taylor ODE propagation with 2D Lohner QR and a rigorous Riccati tail bound on $[X_*, \infty)$, we enclose $R_*$ to exact rational width $10^{-20}$ (nested strictly inside the exact decimal bracket $[1.62274305836280, 1.62274305836295]$ of width $1.5 \times 10^{-13}$ and its IEEE-754 binary64 enclosure of width $\le 1.5011 \times 10^{-13}$) and certify the negative Hellmann-Feynman slope $d\omega_D^2/dR|_{R_*} \in [-0.416615974816, -0.416615974812] < 0$.
4. **Standalone zero-`sorry` Lean 4.36.0 formalization.** All algebraic potential identities, Darboux factorizations with supplied derivatives, pointwise comparison bounds, $R$-derivative negativity, abstract Rayleigh-quotient monotonicity and uniqueness, Riccati tail non-oscillation, normalized-shot global enclosure assembly, concrete `ExactRat.Q` and `Q(sqrt 2)` zero-energy algebraic model checks, and exact rational comparisons of supplied certificate bounds are verified in Lean 4 with zero external dependencies and standard kernel axioms only (while real-analytic continuum bridges are proved in prose).

Together, these four components promote the double sine-Gordon half-harmonic threshold from small-parameter perturbation theory and numerical shooting to a global theorem on $(0, \infty)$ with a 20-digit machine-checked certificate and explicit verification boundary.

## Main result {#sec.main-result}

For $R > 0$ with $S := \sinh^2 R > 0$, consider the double sine-Gordon kink
$$\phi_R(x) := 4\arctan\!\left(\frac{\sinh x}{\cosh R}\right), \qquad \phi_R'(x) = \frac{4\cosh R\,\cosh x}{S + \cosh^2 x} > 0, \tag{1}$$
which solves $-\phi_R'' + V_R'(\phi_R) = 0$ for the double sine-Gordon potential $V_R(\phi) = \tanh^2 R\,(1 - \cos\phi) + 4\,\mathrm{sech}^2 R\,(1 + \cos(\phi/2))$. Linearizing $\phi = \phi_R + \psi$ around $\phi_R$ produces the self-adjoint Schrödinger operator on $L^2(\mathbb{R})$:
$$L_{0,R} := -\frac{d^2}{dx^2} + U_R(x), \qquad U_R(x) := 1 - \frac{2}{S + \cosh^2 x} - \frac{8 S \sinh^2 x}{(S + \cosh^2 x)^2}, \tag{2}$$
with essential spectrum $\sigma_{\mathrm{ess}}(L_{0,R}) = [1, \infty)$. Using the superpotential $W_R(x) := \phi_R''(x)/\phi_R'(x) = \tanh x \cdot \frac{S - \cosh^2 x}{S + \cosh^2 x}$ and first-order differential operators $A_R := \partial_x - W_R(x)$ and $A_R^* := -\partial_x - W_R(x)$, we have the global Darboux factorization $L_{0,R} = A_R^* A_R$ and supersymmetric partner
$$L_{1,R} := A_R A_R^* = -\frac{d^2}{dx^2} + 1 + Q_{1,R}(x), \qquad Q_{1,R}(x) := -\frac{2 S}{\cosh^2 x\,(S + \cosh^2 x)}. \tag{3}$$

```{=latex}
\begin{theorem}[Global spectral count, strict monotonicity, and half-harmonic enclosure]\label{thm:main}
```

For the one-dimensional double sine-Gordon fluctuation operator $L_{0,R}$ in (2) and its Darboux partner $L_{1,R}$ in (3), the following hold across the entire parameter half-line $R \in (0, \infty)$:

1. **Exact discrete spectrum for all $R > 0$.** Pointwise for every $R > 0$ and $x \in \mathbb{R}$,
   $$-2\,\mathrm{sech}^2 x < Q_{1,R}(x) < 0. \tag{4}$$
   Consequently, $L_{1,R}$ has **exactly one** discrete eigenvalue $\omega_D^2(R) \in (0, 1)$, which is simple with a strictly positive even eigenfunction $v_R \in H^2(\mathbb{R})$. Equivalently, $L_{0,R}$ has **exactly two** discrete eigenvalues in $[0, 1)$: the simple even translation zero mode $E_0 = 0$ (spanned by $\phi_R'$) and the simple odd shape mode $\omega_D^2(R) \in (0, 1)$ (spanned by $A_R^* v_R$).
2. **Global strict monotonicity and limits.** For all $R > 0$ and $x \in \mathbb{R}$, $\partial_R Q_{1,R}(x) = -4\sinh R \cosh R / (\sinh^2 R + \cosh^2 x)^2 < 0$. By Hellmann-Feynman / Rayleigh-quotient comparison, $R \mapsto \omega_D^2(R)$ is continuous and strictly decreasing on $(0, \infty)$ with
   $$\lim_{R \to 0^+} \omega_D^2(R) = 1, \qquad \lim_{R \to \infty} \omega_D^2(R) = 0, \qquad \frac{d\omega_D^2}{dR}(R) < 0 \quad \text{for all } R > 0. \tag{5}$$
3. **Global uniqueness and 20-digit enclosure of the half-harmonic threshold.** There exists a **globally unique** $R_* \in (0, \infty)$ solving $\omega_D^2(R_*) = 1/4$ (equivalently $\omega_D(R_*) = 1/2$), strictly enclosed in the certified 20-digit rational bracket, exact decimal outer bracket, and IEEE-754 binary64 outer bracket
   $$\begin{aligned} R_* &\in [1.62274305836286673202,\; 1.62274305836286673203] \\ &\subset [1.62274305836280,\; 1.62274305836295] \\ &\subset [\mathtt{0x1.9f6c16cd7aafdp+0},\; \mathtt{0x1.9f6c16cd7ada1p+0}] \end{aligned} \tag{6}$$
   (exact rational width $10^{-20}$, exact decimal width $1.5 \times 10^{-13}$, and binary64 width $\le 1.5011 \times 10^{-13}$). In particular, $\omega_D(R) > 1/2$ for all $R \in (0, R_*)$ and $\omega_D(R) < 1/2$ for all $R \in (R_*, \infty)$.
4. **Certified Hellmann-Feynman crossing slope.** At the unique threshold $R_*$, the eigenvalue slope obeys the certified outward-rounded enclosure
   $$\begin{aligned} \left.\frac{d\omega_D^2}{dR}\right|_{R=R_*} &\in [-0.416615974816,\; -0.416615974812] \\ &\subset [-0.4167,\; -0.4165] < 0 \end{aligned} \tag{7}$$
   with exact IEEE-754 hexadecimal bounds
   $$[\mathtt{-0x1.aa9d60cb4da0bp{-}2},\; \mathtt{-0x1.aa9d60cb3c8ap{-}2}].$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.main
label: PROVED
certificate: results/cert_output.txt
-->

Figure 1 summarizes the global Darboux comparison geometry and the monotone eigenvalue trajectory $\omega_D^2(R)$ across $(0, \infty)$.

![Darboux partner potential sandwich and global monotone eigenvalue curve. Left: pointwise ordering $-2\,\mathrm{sech}^2 x < Q_{1,R}(x) < 0$ across $R \in \{0.8, R_*, 2.5\}$, with $\partial_R Q_{1,R} < 0$ everywhere. Right: illustrative finite-box finite-difference curve of the odd shape eigenvalue $\omega_D^2(R)$ (clipped at $1$ near $R \to 0$) crossing the half-harmonic threshold $1/4$ uniquely at $R_* \approx 1.62274306$ with certified tangent slope between $-0.416616$ and $-0.416615$ and a schematic zoomed inset representing the IEEE-754 binary64 outer bracket (width $\le 1.5011 \times 10^{-13}$) containing the 20-digit enclosure (width $10^{-20}$).](figures/fig1_darboux_potential_and_spectrum.pdf){width=98%}

<!-- audio-description
Two-panel figure illustrating Theorem 1. Panel (a) plots the Darboux partner potential Q_{1,R}(x) at R = 0.8 (green), R_* = 1.6227 (vermilion), and R = 2.5 (blue), strictly sandwiched between the dash-dotted Poschl-Teller well -2 sech^2(x) below and the dashed continuum edge 0 above, with a downward arrow indicating dQ_{1,R}/dR < 0. Panel (b) plots an illustrative finite-box finite-difference curve of omega_D^2(R) (clipped at 1 near R -> 0) decreasing toward 0 as R grows, crossing the dashed threshold 1/4 at a vermilion dot near R_* = 1.62274306 with a dashed vermilion certified tangent line and a schematic zoomed inset representing the 20-digit enclosure nested strictly inside the IEEE-754 binary64 outer bracket.
-->

*Proof of Theorem \ref{thm:main}.* Theorem \ref{thm:main} follows from Propositions \ref{prop:pot-eq} through \ref{prop:hf-tail}, organized as follows. Section \ref{sec.darboux} verifies the equivalence of the fluctuation potentials across the literature (Proposition \ref{prop:pot-eq}) and establishes the exact Darboux factorizations $L_{0,R} = A_R^* A_R$ and $L_{1,R} = A_R A_R^*$ (Proposition \ref{prop:darboux}). Section \ref{sec.monotonicity} proves the exact discrete eigenvalue count for all $R > 0$ (Proposition \ref{prop:count}), global strict monotonicity of $\omega_D^2(R)$, and the global uniqueness of $R_*$ (Proposition \ref{prop:mono}). Section \ref{sec.sturm} establishes the Sturm oscillation and Riccati tail non-oscillation theorem (Proposition \ref{prop:sturm}) together with the certified Hellmann-Feynman slope bounds (Proposition \ref{prop:hf-tail}). Section \ref{sec.verification} documents the zero-`libm` C99 directed-rounding implementation, the 60-digit working-precision `mpmath` cross-check, the standalone Lean 4.36.0 formalization, and the exact trust boundary, completing Theorem \ref{thm:main}, followed by Section \ref{sec.concluding} on scope. $\square$

# Double sine-Gordon kink and global Darboux factorization {#sec.darboux}

## Equivalence of fluctuation potentials and $R = 0$ limit {#sec.potentials}

In the parameterization of [GMABS18, eq. (34)] (with $\phi_R$ solving $-\phi_R'' + V_R'(\phi_R) = 0$), the fluctuation potential of $L_{0,R} = -\partial_x^2 + U_R(x)$ is written in trigonometric-hyperbolic form as
$$U_{\mathrm{GM}}(x; R) := 1 + \frac{8\tanh^2 R}{\bigl(1 + \mathrm{sech}^2 R\,\sinh^2 x\bigr)^2} + \frac{2(3 - 4\cosh^2 R)}{\cosh^2 R\,\bigl(1 + \mathrm{sech}^2 R\,\sinh^2 x\bigr)}. \tag{8}$$
In [CLY26, sec. 10], the model is written with parameter $\eta > 0$ related to $R > 0$ by $4\eta = \sinh^2 R =: S$.

```{=latex}
\begin{proposition}[Algebraic potential equivalence and sine-Gordon limit]\label{prop:pot-eq}
```

For all $R \ge 0$ and all $x \in \mathbb{R}$, setting $S = \sinh^2 R$ and $C = \cosh^2 x$, the potential (8) coincides identically with $U_R(x)$ in (2):
$$U_{\mathrm{GM}}(x; R) = 1 - \frac{2}{S + C} - \frac{8 S \sinh^2 x}{(S + C)^2} = U_R(x). \tag{9}$$
At $R = 0$ ($S = 0$), $U_0(x) = 1 - 2\,\mathrm{sech}^2 x$ and $Q_{1,0}(x) = 0$ identically.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.pot_eq
label: PROVED
certificate: results/cert_output.txt
-->

*Proof of Proposition \ref{prop:pot-eq}.* Using $\cosh^2 R = 1 + S$ and $\cosh^2 x = 1 + \sinh^2 x$, we have $1 + \mathrm{sech}^2 R\,\sinh^2 x = (1 + S + \sinh^2 x)/\cosh^2 R = (S + C)/\cosh^2 R$. Substituting this into (8) and using $\tanh^2 R = S/\cosh^2 R$ gives
$$\begin{aligned} U_{\mathrm{GM}}(x; R) - 1 &= \frac{8 S (1 + S) + 2(3 - 4(1 + S))(S + C)}{(S + C)^2} \\ &= \frac{-2(S + C) - 8 S (C - 1)}{(S + C)^2} = -\frac{2}{S + C} - \frac{8 S \sinh^2 x}{(S + C)^2}, \end{aligned}$$
which is (9). Setting $S = 0$ gives $U_0(x) = 1 - 2/C = 1 - 2\,\mathrm{sech}^2 x$ and $Q_{1,0}(x) = 0$. (Formalized in Lean 4 as `DsgHalfHarmonic.U_1711_eq_U_R`, `DsgHalfHarmonic.U_R_zero`, and `DsgHalfHarmonic.Q_1_zero`.) $\square$

## Darboux factorization and spectral correspondence {#sec.factorization}

Differentiating $\phi_R(x) = 4\arctan(\sinh x / \cosh R)$ twice gives $\phi_R'(x) = 4\cosh R\,\cosh x / (S + \cosh^2 x) > 0$ and $\phi_R''(x) = 4\cosh R\,\sinh x\,(S - \cosh^2 x) / (S + \cosh^2 x)^2$. Define the smooth, bounded superpotential
$$W_R(x) := \frac{\phi_R''(x)}{\phi_R'(x)} = \tanh x\,\frac{S - \cosh^2 x}{S + \cosh^2 x}, \tag{10}$$
together with the first-order operators $A_R := \partial_x - W_R(x)$ and $A_R^* := -\partial_x - W_R(x)$ on $H^1(\mathbb{R})$.

```{=latex}
\begin{proposition}[Global Darboux factorization and isospectrality]\label{prop:darboux}
```

For every $R \ge 0$:

1. **Exact Riccati identities.** With $C = \cosh^2 x$, the derivative $W_R'(x) = \mathrm{sech}^2 x\,\frac{S - C}{S + C} - \frac{4 S \sinh^2 x}{(S + C)^2}$ satisfies
   $$W_R(x)^2 + W_R'(x) = U_R(x), \qquad W_R(x)^2 - W_R'(x) = 1 + Q_{1,R}(x). \tag{11}$$
   Hence on $H^2(\mathbb{R})$, $L_{0,R} = A_R^* A_R \ge 0$ and $L_{1,R} = A_R A_R^* = -\partial_x^2 + 1 + Q_{1,R}(x)$.
2. **Simple ground state and parity-flipping isospectrality.** The function $\phi_R' \in H^2(\mathbb{R})$ satisfies $A_R \phi_R' = 0$ and $\phi_R'(x) > 0$ everywhere, so $E_0 = 0$ is the simple ground state of $L_{0,R}$. On $(0, 1)$, $\sigma_d(L_{0,R}) \setminus \{0\} = \sigma_d(L_{1,R})$ with identical multiplicities; specifically, $v \in H^2(\mathbb{R})$ is an even eigenfunction of $L_{1,R}$ at eigenvalue $\lambda \in (0, 1)$ if and only if $A_R^* v \in H^2(\mathbb{R})$ is an odd eigenfunction of $L_{0,R}$ at $\lambda$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.darboux
label: PROVED
certificate: results/cert_output.txt
-->

*Proof of Proposition \ref{prop:darboux}.* Part 1: Using $\tanh^2 x = 1 - \mathrm{sech}^2 x$ and $(S - C)^2 = (S + C)^2 - 4 S C$, direct expansion gives
$$W_R(x)^2 = (1 - \mathrm{sech}^2 x)\left(1 - \frac{4 S C}{(S + C)^2}\right) = 1 - \mathrm{sech}^2 x - \frac{4 S \sinh^2 x}{(S + C)^2}.$$
Adding $W_R'(x)$ yields $1 - \mathrm{sech}^2 x\bigl(1 - \frac{S - C}{S + C}\bigr) - \frac{8 S \sinh^2 x}{(S + C)^2} = U_R(x)$, while subtracting $W_R'(x)$ yields $1 - \mathrm{sech}^2 x\bigl(1 + \frac{S - C}{S + C}\bigr) = 1 - \frac{2 S}{C(S + C)} = 1 + Q_{1,R}(x)$. (Formalized in Lean 4 as `W_R_sq_add_deriv`, `W_R_sq_sub_deriv`, `darboux_factorization_L0`, and `darboux_factorization_L1`.)

Part 2: Since $W_R \in W^{1,\infty}(\mathbb{R})$, both first-order operators $A_R, A_R^*$ have domain $H^1(\mathbb{R})$ and the product operators $L_{0,R} = A_R^* A_R$, $L_{1,R} = A_R A_R^*$ have domain $H^2(\mathbb{R})$. By definition of $W_R$, $(\partial_x - W_R)\phi_R' = 0$ (`zero_mode_in_ker_A` in Lean). Since $\phi_R' \in L^2(\mathbb{R})$ is strictly positive everywhere (asymptotic to $8\cosh R\,e^{-|x|}$), $E_0 = 0$ is the simple ground state of $L_{0,R}$ and $0$ is not an eigenvalue of $L_{1,R}$ (any nonzero solution of $A_R^* g = 0$ is a nonzero multiple of $\phi_R'(x)^{-1} \sim e^{|x|}/(8\cosh R) \notin L^2(\mathbb{R})$). For any $\lambda > 0$, if $L_{1,R} v = \lambda v$ with $v \in H^2(\mathbb{R})$, then $A_R^* v \in H^1(\mathbb{R}) \setminus \{0\}$ (since $\langle A_R^* v, A_R^* v \rangle = \langle v, L_{1,R} v \rangle = \lambda \|v\|^2 > 0$) satisfies $L_{0,R}(A_R^* v) = \lambda A_R^* v$ in distributions, whence $(A_R^* v)'' = (U_R - \lambda) A_R^* v \in L^2(\mathbb{R})$ and $A_R^* v \in H^2(\mathbb{R})$ by $U_R \in L^\infty(\mathbb{R})$. Conversely, if $L_{0,R} \psi = \lambda \psi$ with $\lambda > 0$, then $A_R \psi \in H^2(\mathbb{R}) \setminus \{0\}$ satisfies $L_{1,R}(A_R \psi) = \lambda A_R \psi$ and $A_R^*(A_R \psi) = \lambda \psi$. Because $W_R(-x) = -W_R(x)$ is odd, $A_R^*$ maps even functions to odd functions and odd functions to even functions; moreover, $\sigma_{\mathrm{ess}}(L_{1,R}) = [1, \infty)$ because $Q_{1,R}(x) \to 0$ exponentially as $|x| \to \infty$ (relative compactness against the free resolvent). $\square$

# Exact discrete spectrum and global strict monotonicity {#sec.monotonicity}

## Exact discrete eigenvalue count via Pöschl-Teller comparison {#sec.count}

```{=latex}
\begin{proposition}[Exact discrete spectrum for all $R > 0$]\label{prop:count}
```

For every $R \in (0, \infty)$:

1. Pointwise for all $x \in \mathbb{R}$, $-2\,\mathrm{sech}^2 x < Q_{1,R}(x) < 0$.
2. The shifted partner operator $H_{1,R} := -\partial_x^2 + Q_{1,R}(x) = L_{1,R} - 1$ has **at most one** negative eigenvalue, and **at least one** negative eigenvalue. Consequently, $L_{1,R}$ has **exactly one** discrete eigenvalue $\omega_D^2(R) \in (0, 1)$, which is simple with an even, strictly positive eigenfunction $v_R \in H^2(\mathbb{R})$.
3. Equivalently, $L_{0,R}$ has **exactly two** discrete eigenvalues below the essential spectrum $[1, \infty)$: the even ground state $E_0 = 0$ and the unique odd shape mode $\omega_D^2(R) \in (0, 1)$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.count
label: PROVED
certificate: results/cert_output.txt
-->

*Proof of Proposition \ref{prop:count}.* Part 1: Since $S = \sinh^2 R > 0$ and $C = \cosh^2 x \ge 1 > 0$, we have $0 < S < S + C$, hence $0 < \frac{2 S}{C(S + C)} < \frac{2(S + C)}{C(S + C)} = 2\,\mathrm{sech}^2 x$. Negating gives $-2\,\mathrm{sech}^2 x < Q_{1,R}(x) < 0$ everywhere (`Q_1_sandwich` in Lean).

Part 2: Let $H_{\mathrm{PT}} := -\partial_x^2 - 2\,\mathrm{sech}^2 x$ be the Pöschl-Teller comparison operator [PT33]. Setting $B := \partial_x + \tanh x$ and $B^* := -\partial_x + \tanh x$, the identity $\tanh^2 x + \mathrm{sech}^2 x = 1$ gives $B^* B = H_{\mathrm{PT}} + 1$ and $B B^* = -\partial_x^2 + 1 \ge 1$ on $H^2(\mathbb{R})$. In particular, $H_{\mathrm{PT}} \ge -1$ with simple ground state $\mathrm{sech}\,x \in \ker B$ at eigenvalue $-1$, and every nonzero $f \in H^1(\mathbb{R})$ orthogonal to $\mathrm{sech}\,x$ satisfies $\langle f, H_{\mathrm{PT}} f \rangle \ge 0$ (since $B^* B$ and $B B^*$ have the same positive spectrum and $B B^* \ge 1$ implies no eigenvalue of $H_{\mathrm{PT}}$ lies in $(-1, 0)$). By Part 1, for every nonzero $f \in H^1(\mathbb{R})$ with $\langle f, \mathrm{sech} \rangle_{L^2} = 0$,
$$\langle f, H_{1,R} f \rangle = \int_{\mathbb{R}} |f'(x)|^2\,dx + \int_{\mathbb{R}} Q_{1,R}(x) |f(x)|^2\,dx > \langle f, H_{\mathrm{PT}} f \rangle \ge 0.$$
Thus $H_{1,R}$ has no two-dimensional subspace on which the quadratic form is negative (`at_most_one_bound_state_below_one` and `H1_orth_sech_pos` in Lean), so by the Courant-Fischer min-max principle [RS78] $H_{1,R}$ has at most one eigenvalue in $(-\infty, 0)$ and $\omega_D^2(R) > 0$.

For existence of a negative eigenvalue, since $Q_{1,R} \in L^1(\mathbb{R})$ is strictly negative with $\int_{\mathbb{R}} Q_{1,R}(x)\,dx < 0$, take the continuous plateau trial family $\chi_A(x) := 1$ for $|x| \le A$ and $\chi_A(x) := \max(0, 1 - (|x| - A)/A)$ for $A \le |x| \le 2A$ ($A \ge 1$). Then $\int_{\mathbb{R}} |\chi_A'(x)|^2\,dx = 2/A \to 0$ as $A \to \infty$, while $\int_{\mathbb{R}} Q_{1,R}(x) \chi_A(x)^2\,dx \le \int_{-A}^A Q_{1,R}(x)\,dx < 0$. Choosing $A$ sufficiently large yields $\langle \chi_A, H_{1,R} \chi_A \rangle < 0$, so $\inf \sigma(H_{1,R}) = \omega_D^2(R) - 1 < 0$. By standard Sturm-Liouville / Schrödinger ground-state theory and evenness $Q_{1,R}(-x) = Q_{1,R}(x)$, the unique discrete eigenvalue $\omega_D^2(R) \in (0, 1)$ of $L_{1,R}$ is simple with an even, strictly positive eigenfunction $v_R$. Part 3 follows immediately from Proposition \ref{prop:darboux}. $\square$

## Global strict monotonicity and uniqueness on $(0, \infty)$ {#sec.global-mono}

```{=latex}
\begin{proposition}[Global strict monotonicity and uniqueness of $R_*$]\label{prop:mono}
```

The discrete eigenvalue function $R \mapsto \omega_D^2(R)$ satisfies:

1. For all $R > 0$ and $x \in \mathbb{R}$,
   $$\frac{\partial Q_{1,R}}{\partial R}(x) = -\frac{4\sinh R\,\cosh R}{(\sinh^2 R + \cosh^2 x)^2} < 0. \tag{12}$$
2. $R \mapsto \omega_D^2(R)$ is continuously differentiable and strictly decreasing on $(0, \infty)$ with the exact Hellmann-Feynman formula
   $$\begin{aligned} \frac{d\omega_D^2}{dR}(R) &= \frac{\int_{\mathbb{R}} (\partial_R Q_{1,R}(x))\,v_R(x)^2\,dx}{\int_{\mathbb{R}} v_R(x)^2\,dx} \\ &= -\frac{4\sinh R\,\cosh R\,\int_{\mathbb{R}} \frac{v_R(x)^2}{(\sinh^2 R + \cosh^2 x)^2}\,dx}{\int_{\mathbb{R}} v_R(x)^2\,dx} < 0. \end{aligned} \tag{13}$$
3. $\lim_{R \to 0^+} \omega_D^2(R) = 1$ and $\lim_{R \to \infty} \omega_D^2(R) = 0$. Consequently, for every target energy $E \in (0, 1)$ (in particular $E = 1/4$), there exists a **globally unique** $R \in (0, \infty)$ satisfying $\omega_D^2(R) = E$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.mono
label: PROVED
certificate: results/cert_output.txt
-->

*Proof of Proposition \ref{prop:mono}.* Part 1: Writing $Q_{1,R}(x) = -\frac{2}{C} + \frac{2}{S + C}$ and differentiating $S = \sinh^2 R$ ($S'(R) = 2\sinh R\cosh R$) yields (12) immediately (`Q_1_hasDeriv_R` and `Q_1_dR_neg` in Lean).

Part 2: Because $R \mapsto Q_{1,R} \in L^\infty(\mathbb{R})$ is real-analytic in $R \in (0, \infty)$ and $\omega_D^2(R) < 1$ is a simple isolated eigenvalue of $L_{1,R}$ for every $R > 0$, standard analytic perturbation theory and the Hellmann-Feynman theorem [Fey39] yield $C^\infty$ regularity of $R \mapsto \omega_D^2(R)$ and $R \mapsto v_R \in H^2(\mathbb{R})$ together with (13) (`Q_1_strictAnti_direct` and `omega_D_sq_strictAnti` in Lean give strict decrease directly from the Rayleigh quotient even without differentiating). Since $v_R(x) > 0$ everywhere and $\partial_R Q_{1,R}(x) < 0$ everywhere, $d\omega_D^2/dR < 0$ for all $R > 0$.

Part 3: As $R \to 0^+$, $S = \sinh^2 R \to 0$, so $\|Q_{1,R}\|_{L^\infty(\mathbb{R})} \le 2 S / (S + 1) \to 0$, whence $1 - 2 S \le \omega_D^2(R) < 1$ and $\lim_{R \to 0^+} \omega_D^2(R) = 1$. As $R \to \infty$, $Q_{1,R}(x) \to -2\,\mathrm{sech}^2 x$ uniformly on $\mathbb{R}$ (explicitly, $0 < Q_{1,R}(x) + 2\,\mathrm{sech}^2 x = \frac{2}{S + \cosh^2 x} \le \frac{2}{S + 1} \to 0$), so by min-max comparison with $H_{\mathrm{PT}}$ (whose ground eigenvalue is $-1$), $0 < \omega_D^2(R) \le \frac{2}{S + 1} \to 0$. Continuity, strict decrease, and the intermediate value theorem yield a globally unique root $R_* \in (0, \infty)$ for $\omega_D^2(R_*) = 1/4$ (`at_most_one_crossing` in Lean). $\square$

# Sturm bracket, Riccati tail, and certified slope {#sec.sturm}

## Sturm oscillation and Riccati tail non-oscillation {#sec.riccati}

To enclose $R_*$ rigorously without floating-point boundary gaps, we evaluate the even solution $v(x) = v(x; R)$ of $(L_{1,R} - 1/4) v = 0$ on $[0, \infty)$, i.e.,
$$v''(x) = q_{\mathrm{half}}(x; R)\,v(x), \qquad v(0) = 1, \quad v'(0) = 0, \qquad q_{\mathrm{half}}(x; R) := \frac{3}{4} + Q_{1,R}(x). \tag{14}$$

```{=latex}
\begin{proposition}[Riccati tail non-oscillation and Green's identity bracketing]\label{prop:sturm}
```

Let $R > 0$ and let $v \in C^2([0, \infty))$ solve (14).

1. **Explicit exponential tail lower bound.** For all $x \in \mathbb{R}$,
   $$q_{\mathrm{half}}(x; R) \ge \frac{3}{4} - \frac{2 S}{\cosh^4 x} \ge \frac{3}{4} - 32 S\,e^{-4x}. \tag{15}$$
2. **Riccati tail non-oscillation lemma.** Suppose $X_* > 0$ satisfies $v(X_*) > 0$, $v'(X_*) > 0$, and $2 S\,\mathrm{sech}^4(X_*) < 3/4$ (for which $3/4 - 32 S e^{-4 X_*} > 0$ is a sufficient condition). Then for all $x \ge X_*$, $v'(x) > 0$ and $v(x) \ge v(X_*) > 0$. If in addition $v(x) > 0$ on $[0, X_*]$, then $\omega_D^2(R) > 1/4$.
3. **Upper endpoint sign change.** If there exists $x_0 \in (0, X_*)$ such that $v(x_0) < 0$, then $\omega_D^2(R) < 1/4$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.sturm
label: PROVED
certificate: results/cert_output.txt
-->

*Proof of Proposition \ref{prop:sturm}.* Part 1: Since $S > 0$, $\cosh^2 x\,(S + \cosh^2 x) > \cosh^4 x$, giving $Q_{1,R}(x) > -2 S / \cosh^4 x$ (`neg_two_S_div_C_sq_lt_Q_1` in Lean), and $\cosh x > \frac{1}{2} e^x$ for $x \ge 0$ gives $\cosh^4 x > \frac{1}{16} e^{4x}$, proving (15).

Part 2: On $[X_*, \infty)$, $q_{\mathrm{half}}(x; R) > 0$ monotonically (`q_half_pos_of_tail_bound` in Lean). If $v'(b) \le 0$ at some $b > X_*$, let $c \in (X_*, b]$ be the first point where $v'(c) \le 0$; on $[X_*, c)$ we have $v' > 0$, so $v(x) \ge v(X_*) > 0$ on $[X_*, c]$, whence $v''(x) = q_{\mathrm{half}}(x; R) v(x) > 0$ on $[X_*, c]$, giving $v'(c) > v'(X_*) > 0$, a contradiction (`riccati_tail_stays_positive` in Lean). Thus $v'(x) > 0$ and $v(x) \ge v(X_*) > 0$ for all $x \ge X_*$.

To deduce $\omega_D^2(R) > 1/4$, let $v_R \in H^2(\mathbb{R})$ be the even, strictly positive ground eigenfunction of $L_{1,R}$ at eigenvalue $E = \omega_D^2(R)$ (Proposition \ref{prop:count}). Since $v_R(x) = c_0 e^{-\kappa_R x}(1 + o(1))$ and $v_R'(x) = -\kappa_R c_0 e^{-\kappa_R x}(1 + o(1))$ as $x \to \infty$ (where $\kappa_R = \sqrt{1 - \omega_D^2(R)} > 0$), while $v'(0) = v_R'(0) = 0$, Green's identity on $[0, L]$ gives
$$(E - 1/4) \int_0^L v(x) v_R(x)\,dx = \bigl[v'(x) v_R(x) - v(x) v_R'(x)\bigr]_0^L = v'(L) v_R(L) - v(L) v_R'(L).$$
For $L \ge X_*$, $v'(L) > 0$, $v(L) > 0$, $v_R(L) > 0$, and for sufficiently large finite $L$ we also have $v_R'(L) < 0$; hence the right-hand side is strictly positive while $\int_0^L v(x) v_R(x)\,dx > 0$. Therefore $E - 1/4 > 0$, i.e. $\omega_D^2(R) > 1/4$.

Part 3: If $v(x_0) < 0$ for some $x_0 \in (0, X_*)$, let $z \in (0, x_0)$ be the first positive zero of $v$ ($v > 0$ on $[0, z)$, $v(z) = 0$, $v'(z) < 0$ by uniqueness of ODE solutions). Integrating Green's identity on $[0, z]$ gives
$$(E - 1/4) \int_0^z v(x) v_R(x)\,dx = v'(z) v_R(z) < 0,$$
and since $v > 0$ and $v_R > 0$ on $[0, z)$, we conclude $\omega_D^2(R) < 1/4$. (Assembled conditionally on `CalculusBridge` and `SpectralBoundaryBridge` with `IsHalfHarmonicShot` at both endpoints in Lean 4 as `dsg_global_half_harmonic_uniqueness_and_enclosure`.) $\square$

Figure 2 displays the certified Sturm shooting bifurcation between $R_{\mathrm{lo}}$ and $R_{\mathrm{hi}}$ together with the Riccati tail potential $q_{\mathrm{half}}(x; R_{\mathrm{lo}})$ entering $[X_*, \infty)$.

![Certified Sturm bracket and Riccati tail potential at $E = 1/4$. Left: even solutions $v(x)$ plotted unclipped across $14.5 \le x \le 25.0$ (generated from the exact binary64 endpoint inputs on an ODE mesh extending past the vertical tail match $X_* = 24$, where $v_{\mathrm{lo}} \to +\infty$ and $v_{\mathrm{hi}} \to -\infty$ exponentially; inset: full profile $|v(x)|$ on $0 \le x \le 24$) for the IEEE-754 binary64 lower endpoint $\mathtt{0x1.9f6c16cd7aafdp+0}$ (blue, staying strictly positive with $v'(24) > 0$ into the green Riccati tail $x \ge 24$) and upper endpoint $\mathtt{0x1.9f6c16cd7ada1p+0}$ (vermilion, hitting its first negative mesh sample at $x_0 = 18.8125$, so the exact zero lies strictly earlier in $0 < x < 18.8125$). Right: ODE coefficient $q_{\mathrm{half}}(x; R_{\mathrm{lo}}) = \frac{3}{4} + Q_{1,R_{\mathrm{lo}}}(x)$ (blue) and analytic lower bound $\frac{3}{4} - 32 S e^{-4x}$ (dash-dotted vermilion, truncated below $-1.15$ at small $x$), remaining strictly positive and monotonically approaching $3/4$ in the tail.](figures/fig2_sturm_bracket.pdf){width=98%}

<!-- audio-description
Two-panel figure illustrating the Sturm bracket and Riccati tail proof of Proposition 6. Panel (a) plots 10^5 v(x) across x = 14.5 to 25.0 without vertical clipping, showing the blue solution for R_lo bending upward to positive value and positive slope at the dotted vertical match line X_* = 24 and growing positively into the green tail region, while the vermilion solution for R_hi hits its first negative sampled mesh point at x_0 = 18.8125 (true zero strictly earlier) and diverges negatively; an inset shows |v(x)| on a log scale over [0, 24]. Panel (b) plots q_half(x) = 3/4 + Q_{1,R}(x) and its analytic lower bound 3/4 - 32 S e^{-4x} (truncated below -1.15 at small x), showing strict positivity above 0.7499999999 on x >= 24.
-->

As Figure 2 illustrates, the shooting separation between $v(x; R_{\mathrm{lo}})$ and $v(x; R_{\mathrm{hi}})$ amplifies cleanly across $[14.5, 25.0]$, leaving $q_{\mathrm{half}}(x; R_{\mathrm{lo}}) > 0.7499999$ uniformly in the Riccati tail $[24, \infty)$ while $v(x; R_{\mathrm{hi}})$ turns strictly negative well before $X_* = 24$.

## Picard Taylor propagation and certified Hellmann-Feynman slope {#sec.slope}

To propagate the interval initial-value problem (14) rigorously in C99 across $[0, X_*]$ with step $h = 1/16$ (exact binary64) and degree $N = 26$, `code/cert_dsg_half_harmonic.c` computes exact Taylor models for $s = \tanh x$, $c = \mathrm{sech}^2 x$, $D = 1 + S c$, and $Q_{1,R} = -2 S c^2 / D$ using the autonomous recurrences $s' = c$ and $c' = -2 s c$, coupled with Picard remainder validation over the box $[0, h]$ and 2D Lohner QR orthogonalization to suppress interval wrapping across $384$ steps ($X_* = 24$) and $480$ steps ($X_* = 30$).

For the Hellmann-Feynman slope (13), let $X_{\mathrm{hf}} = 12$, let $R \in [R_{\mathrm{lo}}, R_{\mathrm{hi}}]$, and let $v = v_R \in H^2(\mathbb{R})$ be the decaying positive ground eigenfunction solving the general eigenvalue equation $-v'' + (1 + Q_{1,R}(x))\,v = E v$, i.e., $v''(x) = (1 - E + Q_{1,R}(x))\,v(x)$, at $E = \omega_D^2(R)$.

```{=latex}
\begin{proposition}[Rigorous Hellmann-Feynman tail enclosure on {$[12, \infty)$}]\label{prop:hf-tail}
```

For $X_{\mathrm{hf}} = 12$, $R \in [R_{\mathrm{lo}}, R_{\mathrm{hi}}]$, and $E = \omega_D^2(R)$ with $\delta_{\mathrm{hf}} := 32 S e^{-4 X_{\mathrm{hf}}} < 2.8 \times 10^{-19}$ (evaluated explicitly as $32\sinh^2(R)e^{-48} \approx 2.7036 \times 10^{-19}$ across the bracket), $\kappa := \sqrt{1 - E}$, and $\kappa_{\min} := \sqrt{1 - E - \delta_{\mathrm{hf}}} > 0$, if $v$ is the decaying positive ground eigenfunction of $L_{1,R}$ at eigenvalue $E$ normalized on $[0, X_{\mathrm{hf}}]$ with $v(X_{\mathrm{hf}}) > 0$, then on $[X_{\mathrm{hf}}, \infty)$:
$$v(X_{\mathrm{hf}})\,e^{-\kappa(x - X_{\mathrm{hf}})} \le v(x) \le v(X_{\mathrm{hf}})\,e^{-\kappa_{\min}(x - X_{\mathrm{hf}})}. \tag{16}$$
Consequently, the tail contributions to the numerator and denominator of (13) satisfy
$$\begin{aligned} \frac{v(X_{\mathrm{hf}})^2}{2\kappa} &\le \int_{X_{\mathrm{hf}}}^\infty v(x)^2\,dx \le \frac{v(X_{\mathrm{hf}})^2}{2\kappa_{\min}}, \\ 0 &\le \int_{X_{\mathrm{hf}}}^\infty \frac{v(x)^2}{(S + \cosh^2 x)^2}\,dx \le 16\,e^{-4 X_{\mathrm{hf}}} \int_{X_{\mathrm{hf}}}^\infty v(x)^2\,dx. \end{aligned} \tag{17}$$

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.hf_tail
label: PROVED
certificate: results/cert_output.txt
-->

*Proof of Proposition \ref{prop:hf-tail}.* On $[X_{\mathrm{hf}}, \infty)$, $v'' = (1 - E + Q_{1,R}) v$ satisfies $\kappa_{\min}^2 v \le v'' \le \kappa^2 v$ since $-\delta_{\mathrm{hf}} \le Q_{1,R}(x) < 0$ and $v > 0$. Setting $u_+(x) := v(X_{\mathrm{hf}}) e^{-\kappa_{\min}(x - X_{\mathrm{hf}})}$ and $u_-(x) := v(X_{\mathrm{hf}}) e^{-\kappa(x - X_{\mathrm{hf}})}$, we have $u_+'' - \kappa_{\min}^2 u_+ = 0 \le v'' - \kappa_{\min}^2 v$ and $u_-'' - \kappa^2 u_- = 0 \ge v'' - \kappa^2 v$ on $(X_{\mathrm{hf}}, \infty)$, with equality at $x = X_{\mathrm{hf}}$ and decay to $0$ as $x \to \infty$. By the one-dimensional maximum principle for $-\partial_x^2 + \kappa_{\min}^2$ and $-\partial_x^2 + \kappa^2$, $u_-(x) \le v(x) \le u_+(x)$ for all $x \ge X_{\mathrm{hf}}$. Squaring and integrating over $[X_{\mathrm{hf}}, \infty)$ yields the first inequality of (17), and using $(S + \cosh^2 x)^{-2} \le \cosh^{-4} x \le 16 e^{-4 X_{\mathrm{hf}}}$ on $[X_{\mathrm{hf}}, \infty)$ yields the second. $\square$

Specializing Proposition \ref{prop:hf-tail} at the unique crossing $R = R_* \in [R_{\mathrm{lo}}, R_{\mathrm{hi}}]$ where $E = \omega_D^2(R_*) = 1/4$ (so $v_{R_*}$ coincides with the normalized even IVP solution of (14) at $R_*$), `code/cert_dsg_half_harmonic.c` encloses $v_{R_*}$ on $[0, 12]$ by propagating (14) with $E - 1 = -3/4$ across the entire parameter box $[R_{\mathrm{lo}}, R_{\mathrm{hi}}]$, integrating $\int_0^{12} v(x)^2\,dx$ and $\int_0^{12} v(x)^2 (\sinh^2 R + \cosh^2 x)^{-2}\,dx$ analytically step-by-step from the degree-26 Taylor models of $v$ (with rigorous $v^2$ remainder $2[v][b] - [0, h^{27}][b]^2$ and degree-10 Taylor enclosure of $(S + \cosh^2 x)^{-2}$), and combining them with the Proposition \ref{prop:hf-tail} tail bounds at $R_*$ to yield the certified slope enclosure (7).

# Verification architecture, Lean 4 formalization, and trust boundary {#sec.verification}

## Certified brackets and 60-digit working-precision `mpmath` cross-check {#sec.results}

Table 1 summarizes the certified, strictly outward-rounded C99 interval brackets archived in `results/cert_output.txt` alongside the independent 60-digit working-precision `mpmath` cross-checks (`code/check_mpmath.py`, `results/mpmath_crosscheck.txt`), and Table 2 lists the exact lossless IEEE-754 hexadecimal (`%a`) bounds.

| Quantity | Certified outward decimal enclosure | `mpmath` (`dps=60`) |
|:---------------|:--------------------------|:-----------------------------|
| $R_*$ (outer, $X_*=24$) | $[1.62274305836280,$ $1.62274305836295]$ | $1.622743058362866732022\ldots$ |
| $R_*$ (20d, $X_*=30$) | $[1.62274305836286673202,$ $1.62274305836286673203]$ | $1.622743058362866732022\ldots$ |
| $v(24; R_{\mathrm{lo}}^{\mathrm{dbl}})$ | $[1.068663876514,$ $1.068663876515]\times 10^{-5}$ | $1.0686638765143\times 10^{-5}$ |
| $v'(24; R_{\mathrm{lo}}^{\mathrm{dbl}})$ | $[9.252189068073,$ $9.252189068076]\times 10^{-6}$ | $9.2521890680746\times 10^{-6}$ |
| $v(24; R_{\mathrm{hi}}^{\mathrm{dbl}})$ | $[-1.333776838388,$ $-1.333776838387]\times 10^{-5}$ | $-1.3337768383874\times 10^{-5}$ |
| $v(30; R_{\mathrm{lo}}^{\mathrm{20d}})$ | $[8.044996448899,$ $8.045035381194]\times 10^{-11}$ | $8.04501591246\times 10^{-11}$ |
| $v'(30; R_{\mathrm{lo}}^{\mathrm{20d}})$ | $[5.465542199771,$ $5.465575916128]\times 10^{-11}$ | $5.46555905571\times 10^{-11}$ |
| $v(30; R_{\mathrm{hi}}^{\mathrm{20d}})$ | $[-2.085688280003,$ $-2.085684386774]\times 10^{-10}$ | $-2.08568633389\times 10^{-10}$ |
| $d\omega_D^2/dR|_{R_*}$ | $[-0.416615974816,$ $-0.416615974812]$ | $-0.41661597481404\ldots$ |

: Certified C99 directed-rounding interval bounds from `results/cert_output.txt` (verified with `0` inward decimal endpoints via `code/check_outward_decimals.py`) and independent 60-digit working-precision `mpmath` cross-check (`results/mpmath_crosscheck.txt`). On $L_{0,R}$ (odd channel) and $L_{1,R}$ (even channel) with finite Robin boundary at $24$, the two `mpmath` roots agree to $|R_{*,L_1} - R_{*,L_0}| = 5.93836 \times 10^{-36}$, and the centered finite-difference slope ($\epsilon = 10^{-14}$) agrees to $6.07002 \times 10^{-30}$ with the high-precision numerical approximation of the Hellmann-Feynman integral (13) (degree-36 Taylor quadrature on $[0, 24]$ plus the free exponential denominator tail on $[24, \infty)$).

For bit-exact reproducibility, Table 2 records the underlying IEEE-754 hexadecimal (`%a`) bounds printed directly by `code/cert_dsg_half_harmonic.c` under `RC = +inf` outward extraction.

| Quantity | Exact hex lower bound | Exact hex upper bound |
|:--|:--:|:--:|
| $R_*$ (outer bin64 bracket) | `0x1.9f6c16cd7aafdp+0` | `0x1.9f6c16cd7ada1p+0` |
| $v(24; R_{\mathrm{lo}}^{\mathrm{dbl}})$ | `0x1.6695872b1135bp-17` | `0x1.6695872b117b2p-17` |
| $v'(24; R_{\mathrm{lo}}^{\mathrm{dbl}})$ | `0x1.3673b2ecead5p-17` | `0x1.3673b2eceb113p-17` |
| $v(24; R_{\mathrm{hi}}^{\mathrm{dbl}})$ | `-0x1.bf8a8eda7255ap-17` | `-0x1.bf8a8eda72161p-17` |
| $v(30; R_{\mathrm{lo}}^{\mathrm{20d}})$ | `0x1.61d29b86ab74dp-34` | `0x1.61d30bbda202p-34` |
| $v'(30; R_{\mathrm{lo}}^{\mathrm{20d}})$ | `0x1.e0c111aea8b18p-35` | `0x1.e0c1d40b37f4bp-35` |
| $v(30; R_{\mathrm{hi}}^{\mathrm{20d}})$ | `-0x1.caa5cfdfbfad5p-33` | `-0x1.caa597c4453bep-33` |
| $d\omega_D^2/dR|_{R_*}$ | `-0x1.aa9d60cb4da0bp-2` | `-0x1.aa9d60cb3c8ap-2` |

: Lossless IEEE-754 hexadecimal (`%a`) certificates from `results/cert_output.txt` underlying Theorem \ref{thm:main} and Table 1. For the 20-digit rational bracket, the endpoints $1.62274305836286673202$ and $1.62274305836286673203$ are represented internally as 106-bit double-double intervals (`dd=(0x1.9f6c16cd7ac2ap+0, -0x1.5f1a0ccceb572p-54, r=0x1.a93ea0148543cp-102)` and `dd=(0x1.9f6c16cd7ac2ap+0, -0x1.5f0e3e7c650ep-54, r=0x1.a93de32f7cdf3p-102)`), both enclosed by the binary64 outer projection `[0x1.9f6c16cd7ac28p+0, 0x1.9f6c16cd7ac2bp+0]`.

Every independent `mpmath` value lies strictly inside both the corresponding outward-rounded decimal enclosure in Table 1 and the hexadecimal interval in Table 2, confirming full numerical consistency between the $L_{1,R}$ and $L_{0,R}$ formulations.

## Zero-`libm` C99 hygiene, multi-build parity, and sabotage controls {#sec.c99-audit}

The standalone certifier `code/cert_dsg_half_harmonic.c` follows validated-numerics standards [Moo66; Tuc11] and compiles under `gcc` with flags `-std=c99`, `-Wall -Wextra -Werror`, `-ffp-contract=off`, `-frounding-math`, `-fno-math-errno`, `-fno-trapping-math`, `-mno-fma`, `-mno-80387`, and `-fno-builtin`. Every double-double addition and multiplication forms its binary64 rounding-error sum in nearest mode (`RC = near`) and inflates it upward under MXCSR `RC = +inf` by the certified unit-roundoff factor, `di_inv` and `di_sqrt` use certified lower denominators with residual enclosure checks via `di_mul`/`di_sub`, `di_subset` checks $|c_{\mathrm{in}} - c_{\mathrm{out}}| + r_{\mathrm{in}} \le r_{\mathrm{out}}$ directly in double-double, all decimal intervals are strictly outward-rounded and verified (`0` inward endpoints via `code/check_outward_decimals.py`), and all elementary/hyperbolic functions (`exp`, `sinh`, `cosh`, `tanh`, `sech2`, `sqrt`) are built from scratch with zero `libm` imports. Disassembly (`objdump -d`) and dynamic-section checks (`readelf -d`) across `-O0`, `-O2`, and `-O1 -fsanitize=undefined,address` (`UBSan`) verify `FMA=0`, `hwsqrt=0`, `x87=0`, and `libm=0` on all three binaries (`results/c99_verify.txt`, `code/c99_parity_record.txt`), with 100% byte-identical output across `-O0 == -O2 == UBSan`. Six paired positive-control and targeted negative-control sabotage tests (`Swap R_lo/R_hi` -> mask `0000101`, `R_lo > R_*` -> `1100111`, `R_hi < R_*` -> `1111101`, `Perturb tail bound (+1.0)` -> `1111011`, `Perturb HF slope window` -> `1111110`, `Width = 2e-12 > 1e-12` -> `1011111`) all fail on their exact target gates (`6/6`).

## Lean 4.36.0 formalization and trust boundary {#sec.lean-audit}

The standalone zero-dependency Lean 4.36.0 project (`lean/`, `results/lean_verify.txt`, `results/axioms_check.txt`) builds cleanly (`lake build`, 16 jobs, zero `sorry`, zero `native_decide`), passes independent kernel verification (`lake env leanchecker DsgHalfHarmonic` exit `0`), and passes `#print axioms` (`lean/AxiomsCheck.lean`) across `42` selected declarations (with all `161` public theorems across the six modules verified free of `sorry`, `native_decide`, and non-standard axioms, using only `propext`, `Classical.choice`, `Quot.sound`):

```text
DsgHalfHarmonic.HyperbolicCalculus:
  darboux_AStar_A, darboux_A_AStar
DsgHalfHarmonic.DarbouxPotential:
  U_1711_eq_U_R, U_R_zero, Q_1_zero, W_R_sq_sub_deriv,
  W_R_sq_add_deriv, W_R_hasDeriv, darboux_factorization_L0,
  darboux_factorization_L1, zero_mode_in_ker_A
DsgHalfHarmonic.ComparisonAndMonotonicity:
  Q_1_lt_zero, neg_two_sech2_lt_Q_1, Q_1_sandwich,
  Q_1_strictAnti_direct, Q_1_hasDeriv_R, Q_1_dR_neg,
  Q_1_strictAnti_via_deriv, at_most_one_bound_state_below_one,
  H1_orth_sech_pos, omega_D_sq_strictAnti, at_most_one_crossing
DsgHalfHarmonic.RiccatiTailAndEnclosure:
  q_half_pos_and_lt_three_quarters, neg_two_S_div_C_sq_lt_Q_1,
  q_half_pos_of_tail_bound, riccati_tail_stays_positive,
  dsg_global_half_harmonic_uniqueness_and_enclosure,
  const_neg_one_not_shot, const_one_zero_not_shot,
  ConsistencyWitness.hyperbolic_spectral_model_nonempty,
  ConsistencyWitness.Q_toySpectralModel_omega2_ne_zero,
  ConsistencyWitness.hyperbolic_spectral_model_QSqrt2_nonempty,
  ConsistencyWitness.QSqrt2_omega2_zero_witness
DsgHalfHarmonic.RationalWitness:
  R_20d_order, R_20d_width_lt_1e12, R_dbl_order,
  R_dbl_width_lt_1e12, R_20d_nested_in_dbl,
  slope_certified_in_window, witness_pythagorean,
  witness_Q1_sandwich, witness_tail_bound
```

To state the verification trust boundary explicitly across the six Lean modules and analytic prose:

- `OrderedField` constructs quotient rational arithmetic (`ExactRat.Q`).
- `HyperbolicCalculus` assumes hyperbolic and differential laws.
- `DarbouxPotential` checks pointwise formulas with supplied derivatives (including `phi_R' in ker(A_R)`) without constructing Sobolev operators.
- `ComparisonAndMonotonicity` (`at_most_one_bound_state_below_one`) proves strict Rayleigh comparison and at-most-one crossing given ground-state existence, the variational principle, and Pöschl-Teller orthogonal positivity, restricting `potForm_lt` to `Admissible` potentials and returning explicit span coefficients.
- `RiccatiTailAndEnclosure` separates `CalculusBridge` (IVT/MVT) from `SpectralBoundaryBridge` (explicitly binding both Green implications to the normalized even IVP shot `IsHalfHarmonicShot` and carrying the tail derivative condition) and rejects constant counterexamples (`const_neg_one_not_shot`, `const_one_zero_not_shot`). Within `ConsistencyWitness`:
  - `hyperbolic_spectral_model_nonempty` checks `(HyperbolicField, SpectralModel)` over `ExactRat.Q` (without `DiffOps`).
  - `Q_toySpectralModel_omega2_ne_zero` proves `omega2` never vanishes in that rational toy model (since `sh^2 = 1` has no rational root).
  - `hyperbolic_spectral_model_QSqrt2_nonempty` constructs the ordered quadratic extension `QSqrt2 = Q(sqrt 2)` inhabiting `(HyperbolicField, SpectralModel)` (again without `DiffOps`), and `QSqrt2_omega2_zero_witness` provides an explicit zero-energy algebraic model witness (`sh(1/sqrt 2) = 1`, `ch^2 = 2`, `omega2 = 0`), witnessing non-contradiction of the algebraic field and spectral structures while rejecting trivial constant shots (`const_neg_one_not_shot`, `const_one_zero_not_shot`).
  - A half-harmonic $\omega_D^2 = 1/4$ witness (requiring $S = \mathrm{sh}(r)^2 = 3/5$, whereas $3/5$ is not a square in $\mathbb{Q}(\sqrt{2})$), full Dedekind-complete IVT (`CalculusBridge`), and real $\mathbb{R}$-valued Sobolev $H^2(\mathbb{R})$ `DiffOps` / `SpectralBoundaryBridge` realizations remain external to these countable ordered-field toy models and are proved in analytic prose in Sections \ref{sec.darboux} through \ref{sec.sturm}.
- `RationalWitness` compares supplied decimal rationals and tests the slope window (neither importing C outputs nor proving that a spectral derivative lies in that window).

The standalone zero-`libm` C99 certifier proves the finite-interval ODE propagation, sign changes, and Hellmann-Feynman integral enclosures (cross-checked at 60-digit working precision in `code/check_mpmath.py`), while the real-analytic continuum bridges (isospectrality on $H^2(\mathbb{R})$, Pöschl-Teller orthogonal positivity and plateau trial-state existence on $H^1(\mathbb{R})$, Green's identity integration on $[0, L]$, $C^\infty$ Kato-Hellmann-Feynman differentiation, and the Proposition \ref{prop:hf-tail} maximum-principle bounds on $[12, \infty)$) are proved in prose in Sections \ref{sec.darboux} through \ref{sec.sturm}.

# Scope and consequences {#sec.concluding}

Theorem \ref{thm:main} establishes an exact global discrete spectral count, global strict monotonicity $d\omega_D^2/dR < 0$ across all $R \in (0, \infty)$, and a 20-digit certified enclosure of the unique half-harmonic threshold $R_* \in [1.62274305836286673202, 1.62274305836286673203]$ together with its negative crossing slope $d\omega_D^2/dR|_{R_*} \in [-0.416615974816, -0.416615974812]$. Because the global monotonicity proof covers every $R > 0$, it likewise ensures that every higher harmonic threshold $\omega_D(R) = 1/n$ ($n \ge 2$) is attained at a unique parameter $R_n > 0$.

Two scope boundaries apply cleanly. First, the spectral theorem is proved for the static one-dimensional double sine-Gordon kink fluctuation operator $L_{0,R}$; time-dependent kink-antikink scattering windows, multi-kink collisions, and nonlinear radiative decay rates beyond the linear threshold equality $\omega_D(R_*) = 1/2$ lie outside the scope of this theorem. Second, only the certified outward-rounded C99 bounds in (6) and (7) are claimed as proved; the 60-digit working-precision `mpmath` digits serve solely as an independent numerical cross-check.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/double-sine-gordon-half-harmonic-threshold (DOI: 10.5281/zenodo.25729832).

The top-level `verify.sh` script and `Makefile` provide self-contained verification:

```text
./verify.sh       # SHA-256, C99 parity, sabotage, mpmath, Lean
make all          # build, audit, parity, sabotage, mpmath, Lean
make figures      # regenerate fig1 and fig2 in figures/
make check-sums   # verify SHA-256 digests in results/SHA256SUMS
```

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI), Qwen (Alibaba) and Grok (xAI) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, Lean 4 formalization, literature search, figures and drafting.

# References {#sec.refs .unnumbered}

- **[AORW19]** C. Adam, K. Oles, T. Romanczukiewicz, A. Wereszczynski, *Spectral walls in soliton collisions*, Phys. Rev. Lett. **122** (2019), no. 24, 241601, doi:10.1103/PhysRevLett.122.241601, arXiv:1903.12100.
- **[CM21]** J. G. F. Campos, A. Mohammadi, *Wobbling double sine-Gordon kinks*, J. High Energy Phys. **2021** (2021), no. 9, 067, doi:10.1007/JHEP09(2021)067, arXiv:2103.04908.
- **[CPS86]** D. K. Campbell, M. Peyrard, P. Sodano, *Kink-antikink interactions in the double sine-Gordon equation*, Physica D **19** (1986), no. 2, 165-205, doi:10.1016/0167-2789(86)90019-9.
- **[CLY26]** G. Chen, Y. Li, Z. Yang, *Asymptotic stability of moving kinks with an internal mode*, arXiv:2611.13279 (2026).
- **[Fey39]** R. P. Feynman, *Forces in molecules*, Phys. Rev. **56** (1939), no. 4, 340-343, doi:10.1103/PhysRev.56.340.
- **[GMABS18]** V. A. Gani, A. Moradi Marjaneh, A. Askari, E. Belendryasova, D. Saadatmand, *Scattering of the double sine-Gordon kinks*, Eur. Phys. J. C **78** (2018), no. 4, 345, doi:10.1140/epjc/s10052-018-5813-1, arXiv:1711.01918.
- **[Moo66]** R. E. Moore, *Interval Analysis*, Prentice-Hall, Englewood Cliffs, NJ, 1966.
- **[PT33]** G. Pöschl, E. Teller, *Bemerkungen zur Quantenmechanik des anharmonischen Oszillators*, Z. Phys. **83** (1933), 143-151.
- **[RS78]** M. Reed, B. Simon, *Methods of Modern Mathematical Physics. IV: Analysis of Operators*, Academic Press, New York, 1978.
- **[SEBW86]** P. Sodano, M. El-Batanouny, C. R. Willis, *Eigenfunctions of the small oscillations about the double-sine-Gordon kink*, Phys. Rev. B **34** (1986), no. 7, 4936-4939, doi:10.1103/PhysRevB.34.4936.
- **[Tuc11]** W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton University Press, Princeton, NJ, 2011.
