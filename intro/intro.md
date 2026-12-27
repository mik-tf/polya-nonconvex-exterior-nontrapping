---
title: "Positive light filters for convex and dented drums: high-frequency Dirichlet Pólya bounds when most light escapes after one bounce"
description: "A plain-language companion introduction to Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants."
author: "Michaël Perreault"
date: "2026-12-26"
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
header_title: "Positive light filters for convex and dented drums"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction to the research paper *Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants* explains how a single algebraic trick removes both strict convexity and multi-bounce cavity analysis from exterior-scattering proofs of high-frequency Dirichlet Pólya bounds in dimensions $d \ge 2$. Stronger unconditional asymptotic Pólya bounds ($-B_d/2$ in all $d \ge 2$ and $-3 B_2/5$ in $d = 2$) for all bounded smooth Euclidean domains were already proved by Filonov and Safarov [FS10] (with [Vor94] and [GK12]); here we give an independent, self-contained exterior-scattering proof. We replace the standard Vaaler trigonometric floor $P_2(x)$, which dips slightly below zero and forces careful control of glancing rays and indented cavities, by an explicit rational trigonometric floor $P_2^+(x)$ that stays non-negative everywhere while keeping an average value of $119/400 = 0.2975 > 1/4$. Turned into a self-adjoint operator on exterior scattering waves, non-negativity allows the entire glancing rim and all multi-bounce indentations to be dropped in one line with zero error, giving unconditional high-frequency Dirichlet Pólya bounds for every smooth weakly convex drum (flat faces allowed) and every smooth non-convex exterior-nontrapping drum whose two-step single-bounce shadow ratio exceeds $100/119$ (sharpened to $27/34$ via a floor-controlled Vaaler bound), alongside convex boundary constants $-1/2$ (all $d \ge 2$) and $-3/5$ ($d = 2$) independent of Ivrii's higher-period billiard hypothesis.

**Keywords.** Pólya's conjecture; Dirichlet eigenvalues; Weyl law; non-convex domains; weakly convex domains; exterior scattering; positive-operator minorants; Lean 4.

*Version 1.1, 2026-12-26. DOI: [doi:10.5281/zenodo.25428329](https://doi.org/10.5281/zenodo.25428329). This text is licensed under CC BY 4.0.*

# From strictly convex mirrors to dented drums {#sec.dents}

Imagine a bounded drum or acoustic cavity $\Omega$ in $d$-dimensional space, clamped along its smooth boundary $\partial\Omega$. Its resonant squared frequencies $0 < \lambda_1 \le \lambda_2 \le \cdots$ are the eigenvalues of the Dirichlet Laplacian, and $N_D(\Omega, k^2)$ counts how many lie at or below $k^2$. Weyl's 1911 theorem [Wey11] shows that at high frequencies the count tracks the $d$-dimensional volume term $W_d(\Omega, k^2) = \omega_d |\Omega| (2\pi)^{-d} k^d$, and Pólya conjectured in 1954 [Pol54] that $N_D(\Omega, k^2) \le W_d(\Omega, k^2)$ holds for every $k > 0$.

A closely related earlier paper [Per26e] established the high-frequency inequality $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \frac{1}{3} B_d(\Omega, k^2) + o(k^{d-1})$ (where $B_d(\Omega, k^2) = \frac{1}{4}\omega_{d-1}|\partial\Omega|(2\pi)^{1-d} k^{d-1}$ is the boundary area term) for every smooth **strictly convex** drum in all dimensions $d \ge 2$, without assuming Ivrii's unproved conjecture about periodic billiard trajectories [Ivr80]. That earlier proof stepped outside the drum and bounced waves off the exterior boundary using inside-outside spectral duality [DS92, EP95, Pus11]:
$$N_D(\Omega, k^2) = s_{\mathrm{ext}}^D(\Omega, k^2) - \sum_{m=1}^\infty \left\{\frac{-\theta_m(k)}{2\pi}\right\},$$
where $s_{\mathrm{ext}}^D(\Omega, k^2) = W_d + B_d + o(k^{d-1})$ is the classical exterior scattering phase [PP82, Rob96, Chr98] and $\{e^{i\theta_m(k)}\}$ are the eigenvalues of the exterior scattering matrix $S(k)$.

Two obstacles blocked that method from leaving the strictly convex world. First, the earlier trace calculation relied on a delicate strictly convex Kirchhoff approximation [MT85, GRI19] that breaks down the moment the boundary develops a flat face or a concave dent. Second, once a drum has a concave indentation, light rays arriving from outside can bounce two, three, or ten times inside the pocket before escaping, creating complicated multi-bounce dynamics near the dent.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/fig1_nonconvex_light_filter.pdf}
\caption{How a non-negative light filter handles a non-convex peanut-shaped drum. Clean single-bounce rays (teal) strike the boundary transversely once and escape to infinity, and their reflected lines also bounce cleanly once; their contributions supply the full lower bound. Multi-bounce pocket rays inside the concave waist (amber) and grazing rays along the rim (dashed slate) are discarded with zero error because the minorant operator $Q_2^+(k)$ is positive semidefinite.}
\end{figure}

Figure 1 illustrates the geometric shift that breaks through both obstacles at once. On a curved peanut-shaped drum, most exterior rays still strike the outer surface cleanly once and escape straight to infinity (teal). Only a fraction of incoming rays enter the concave waist and bounce several times (amber) or skim the boundary tangentially (dashed slate). Instead of analyzing those messy pocket reflections or grazing rays, we design a filter on the scattering phases that is **never negative**, so discarding every complicated ray can only make our lower bound smaller, never invalid.

# The positive-operator light filter {#sec.filter}

To turn the sawtooth sum $\sum_m \{-\theta_m(k)/(2\pi)\}$ into a trace of powers of $S(k)$, one replaces the jagged sawtooth function $\{x\} = x - \lfloor x \rfloor$ by a smooth low-degree trigonometric polynomial $P(x) \le \{x\}$ with $P(0) = 0$. Each harmonic $\cos(2\pi p x)$ or $\sin(2\pi p x)$ translates into $S(k)^p$, which propagates waves through $p$ reflections.

The classical degree-2 Vaaler minorant $P_2(x)$ [Vaa85] achieves an average value of $1/3 > 1/4$, which is why it flips the $+B_d$ boundary term of $s_{\mathrm{ext}}^D$ into $+(1 - 4/3) B_d = -B_d/3$. However, $P_2(x)$ dips below zero near $x = 0$, reaching a minimum of roughly $-0.0707$. Because of that negative dip, the corresponding operator $Q_2(k) = P_2(-\Theta(k)/(2\pi))$ can assign negative energy to glancing or multi-bounce rays, forcing an analyst to bound those regions explicitly.

Our key algebraic observation is that one does not need the maximum possible mean $1/3$. Any degree-2 minorant with average value strictly above $1/4$ still beats the $+1$ exterior boundary term. By multiplying $(1 - \cos 2\pi x) \ge 0$ by a strictly positive first-order trigonometric factor, we obtain the explicit rational minorant
$$P_2^+(x) = \big(1 - \cos(2\pi x)\big)\!\left(\frac{9}{25} + \frac{1}{8}\cos(2\pi x) - \frac{3}{25}\sin(2\pi x)\right).$$
Because $\sqrt{(1/8)^2 + (3/25)^2} = \sqrt{1201}/200 < 35/200 = 7/40 < 9/25$, the second factor never drops below $37/200 > 0$, so $P_2^+(x) \ge 0$ everywhere. At the same time, $P_2^+(x) \le \{x\}$ for every real $x$, and its exact mean is $\bar{P}_2^+ = 119/400 = 0.2975 > 1/4$.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/fig2_positive_sawtooth_floor.pdf}
\caption{Comparison of degree-2 trigonometric lower bounds to the sawtooth $\{x\}$ (navy). (a) The classical Vaaler minorant $P_2(x)$ (dashed crimson, mean $1/3 \approx 0.3333$) dips below zero near $x = 0$ (coral shading, minimum $\approx -0.0707 > -1/14$), whereas our rational minorant $P_2^+(x)$ (solid teal, mean $119/400 = 0.2975$) stays non-negative everywhere on $[0, 1]$ while still staying strictly below $\{x\}$. (b) Mean values $4\bar{P}$ against the break-even threshold $1.0$ needed to cancel the $+B_d$ exterior boundary term: both $P_2^+$ ($1.19$) and $P_2$ ($4/3 \approx 1.333$) clear $1.0$ with margin to spare.}
\end{figure}

Figure 2 displays this trade-off directly. Trading a small slice of the mean (from $4/3 \approx 1.333$ down to $1.19$) buys complete positivity: the operator $Q_2^+(k) = P_2^+(-\Theta(k)/(2\pi))$ is **positive semidefinite** on $L^2(S^{d-1})$. Expanding its trace as an integral over Gaussian wave packets on exterior ray phase space, every ray contributes a non-negative number $\langle \phi_z, Q_2^+(k)\phi_z \rangle \ge 0$. Dropping the entire deep exterior, the entire glancing rim, and every multi-bounce cavity leaves a clean lower bound over just the well-behaved two-step single-bounce rays, with **zero error** and **zero curvature assumptions**. On those clean rays, a self-contained 1-bounce Gaussian beam calculation [Ral82] shows that the $p = 1$ and $p = 2$ cross terms vanish faster than any power of $k^{-1}$, leaving the constant density $119/400$.

# What the shadow ratio and conjugacy buy {#sec.results}

Measure the fraction of all rays hitting the drum that belong to the clean two-step single-bounce set by the **two-step single-bounce shadow ratio** $\rho_1(\Omega) \in [0, 1]$. For every smooth convex drum, even one with completely flat faces or vanishing curvature, no exterior ray ever bounces twice, so $\rho_1(\Omega) = 1$. For a non-convex drum with small or moderate indentations, $\rho_1(\Omega)$ stays close to $1$. Integrating the constant density $119/400$ over the clean set yields, in **every dimension $d \ge 2$** for every smooth exterior-nontrapping domain (including every smooth strictly star-shaped domain):
$$N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \left(\frac{119}{100}\,\rho_1(\Omega) - 1\right) B_d(\Omega, k^2) + o(k^{d-1}).$$
Whenever $\rho_1(\Omega) > 100/119 \approx 0.84034$, the boundary coefficient is strictly negative, proving the strict high-frequency Dirichlet Pólya inequality $N_D(\Omega, k^2) < W_d(\Omega, k^2)$ for all $k \ge K_0(\Omega)$. By proving an exact 3-square algebraic lower bound $P_2(x) > -1/14$ for the standard Vaaler minorant, we also obtain a floor-controlled variant that lowers the required shadow ratio to $\rho_1(\Omega) > 27/34 \approx 0.79412$ (and gives $-B_d/3$ on every smooth weakly convex domain in all $d \ge 2$). Because $\rho_1$ is lower semicontinuous under $C^2$ boundary perturbations of strictly convex bodies, these bounds automatically cover a $C^2$-open neighborhood of non-convex smooth shapes around every strictly convex body in every dimension $d \ge 2$.

Finally, on smooth convex domains, the exterior scattering map $\kappa$ turns out to be globally anti-symplectically conjugate to the inverse interior billiard map $\beta^{-1}$ via $\Psi \circ \kappa = \beta^{-1} \circ \Psi$. Pushing our Gaussian beam calculation to $p = 3$ and $p = 4$ bounces and importing the proved measure-zero theorems for triangular billiards in all dimensions [Vor94] and quadrilateral planar billiards [GK12] sharpens the two-term boundary constant to $-B_d/2 + o(k^{d-1})$ in all $d \ge 2$ and $-3 B_2/5 + o(k)$ in $d = 2$, still completely independent of Ivrii's higher-period billiard conjecture.

# Scope and verification {#sec.scope}

Four scope boundaries are essential. First, stronger unconditional asymptotic Dirichlet Pólya bounds ($-B_d/2$ in all $d \ge 2$ and $-3 B_2/5$ in $d = 2$) for all bounded smooth Euclidean domains were already established by Filonov and Safarov [FS10] (with [Vor94] and [GK12]); no priority claim is made over those results, and version 1.1 of the accompanying paper proves all three analytic ingredients (inside-outside duality, unsmoothed exterior scattering-phase asymptotics, and total-field microlocal propagation) self-containedly as an independent exterior-scattering method. Second, every inequality proved is **asymptotic and non-effective** ($k \ge K_0(\Omega)$ with an $o(k^{d-1})$ remainder); no explicit value of $K_0(\Omega)$ and no all-$k$ Pólya bound are claimed. Third, in two dimensions ($d = 2$), every bounded domain with connected exterior is simply connected, where Q. Tang and Z. Wang [TW26] prove strict all-$k$ Dirichlet Pólya by planar conformal methods; the paper's contribution is the positive-operator exterior-scattering method and exact convex conjugacy across all $d \ge 2$. Fourth, deeply indented non-convex shapes whose two-step single-bounce ratio falls below $27/34$ (such as a 5-lobe star with $\rho_1 \approx 0.717$) lie outside what our flat-space multi-bounce-free lower bound can certify without cavity analysis, even though boundary-element computations at $k = 100.3$ still observe $\mathrm{Tr}(Q_2^+(k))/B_2 \approx 1.068 > 1$.

Every algebraic identity, the non-negativity of $P_2^+$, the 3-square floor $P_2 \ge -1/14$, all eight special-angle sign and derivative inequalities feeding the minorant proof, the positive-operator trace-drop step, and the conditional master assemblies are machine-checked in a standalone zero-Mathlib Lean 4 formalization of 3,405 lines and 33 theorems with zero unproved steps and independent kernel checking. The analytic PDE, microlocal, and real-calculus inputs (inside-outside duality, exterior scattering-phase asymptotics, Intermediate and Mean Value Theorem assembly, Gaussian beams, and the period-3 and period-4 measure-zero theorems) are proved or cited in the paper and enter the formalization as explicit hypotheses. Reproducible boundary-element and ray-tracing programs (verified to contain zero fused multiply-add instructions and to produce byte-identical outputs across compiler optimization levels) corroborate the positivity of $Q_2^+(k)$, the shadow ratios $\rho_1(\Omega)$ in 2D and 3D, and the 3D anti-symplectic conjugacy.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to J. D. Vaaler, whose extremal trigonometric minorants [Vaa85] underlie the positive filter, and to J. Gell-Redman and M. Ingremeau, whose coherent-state scattering trace framework [GRI19] underlies the wave-packet decomposition; together their work led us to the positive-operator scattering method on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read-paper .unnumbered}

The full proofs, bibliography, exact rational interval certificates, reproducible boundary-element and ray-tracing verifiers, and standalone Lean 4 formalization are in the accompanying research paper, *Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants*.

# References {#sec.refs .unnumbered}

[Chr98] T. Christiansen, "Spectral asymptotics for compactly supported perturbations of the Laplacian on $\mathbb{R}^n$", Comm. Partial Differential Equations 23 (1998), 933-948. https://doi.org/10.1080/03605309808821373

[DS92] E. Doron, U. Smilansky, "Semiclassical quantization of chaotic billiards: a scattering theory approach", Nonlinearity 5 (1992), 1055-1084. https://doi.org/10.1088/0951-7715/5/5/003

[EP95] J. P. Eckmann, C. A. Pillet, "Spectral duality for planar billiards", Comm. Math. Phys. 170 (1995), 283-313. https://doi.org/10.1007/BF02108330

[FS10] N. D. Filonov, Yu. G. Safarov, "Asymptotic estimates of the difference between the Dirichlet and Neumann counting functions", Funct. Anal. Appl. 44 (2010), 286-294. https://doi.org/10.1007/s10688-010-0039-5

[GK12] A. A. Glutsyuk, Yu. G. Kudryashov, "No planar billiard possesses an open set of quadrilateral trajectories", J. Mod. Dyn. 6 (2012), 287-326.

[GRI19] J. Gell-Redman, M. Ingremeau, "Equidistribution of phase shifts in obstacle scattering", Comm. Partial Differential Equations 44 (2019), 1-19; arXiv:1704.00966. https://doi.org/10.1080/03605302.2018.1499778

[Ivr80] V. Ya. Ivrii, "Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary", Funct. Anal. Appl. 14 (1980), 98-106. https://doi.org/10.1007/BF01086550

[MT85] R. B. Melrose, M. E. Taylor, "Near peak scattering and the corrected Kirchhoff approximation for a convex obstacle", Adv. Math. 55 (1985), 242-315. https://doi.org/10.1016/0001-8708(85)90093-3

[Per26e] M. Perreault, "Asymptotic Dirichlet Pólya Inequality for Strictly Convex Domains in All Dimensions via Exterior Scattering and Vaaler Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25422489

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[PP82] V. Petkov, G. Popov, "Asymptotic behaviour of the scattering phase for non-trapping obstacles", Ann. Inst. Fourier (Grenoble) 32 (1982), 111-149. https://doi.org/10.5802/aif.882

[Pus11] A. Pushnitski, "The Birman-Schwinger principle on the essential spectrum", J. Funct. Anal. 261 (2011), 2053-2081. https://doi.org/10.1016/j.jfa.2011.06.002

[Ral82] J. Ralston, "Gaussian beams and the propagation of singularities", in: Studies in Partial Differential Equations, MAA Studies in Mathematics 23, Mathematical Association of America, Washington, D.C., 1982, 206-248.

[Rob96] D. Robert, "On the Weyl formula for obstacles", in: Partial Differential Equations and Mathematical Physics, Progr. Nonlinear Differential Equations Appl. 21, Birkhäuser, Boston, 1996, 264-285.

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Vor94] Ya. B. Vorobets, "On the measure of the set of periodic points of a billiard", Math. Notes 55 (1994), 455-460. https://doi.org/10.1007/BF02110371

[Wey11] H. Weyl, "Über die asymptotische Verteilung der Eigenwerte", Nachr. Kgl. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1911), 110-117.
