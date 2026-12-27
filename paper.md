---
title: "Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants"
description: "An independent, self-contained positive-operator exterior-scattering proof of unconditional asymptotic Dirichlet Pólya bounds in all dimensions (d >= 2) for smooth weakly convex domains and exterior-nontrapping non-convex domains with large single-bounce shadow ratio (rho_1 > 100/119, sharpened to > 27/34), with Lean 4 and C++17 verification."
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
header_title: "Asymptotic Dirichlet Pólya via positive minorants"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ domain with connected exterior $\Omega^c := \mathbb{R}^d \setminus \overline{\Omega}$ that is exterior-nontrapping in the generalized-geodesic sense (including every smooth weakly convex domain, with flat faces allowed, and every smooth strictly star-shaped domain). Stronger unconditional asymptotic Pólya bounds ($1/2$ in all $d \ge 2$ and $3/5$ in $d = 2$) for all bounded smooth Euclidean domains were already proved by Filonov and Safarov [FS10, Theorem 1.4 and proof of Theorem 2.1 at (2.3)] (with [Vor94] and [GK12]); without convexity, strict curvature, symmetry, or periodic-billiard hypotheses, this paper gives an independent, self-contained exterior-scattering and positive-operator proof. We introduce the rational non-negative degree-2 minorant $P_2^+(x) := (1 - \cos(2\pi x))(\frac{9}{25} + \frac{1}{8}\cos(2\pi x) - \frac{3}{25}\sin(2\pi x))$ satisfying $0 \le P_2^+(x) \le \{x\}$, $P_2^+(0) = 0$, and mean $\bar{P}_2^+ = \frac{119}{400} > \frac{1}{4}$. Because $Q_2^+(k) := P_2^+(-\Theta(k)/(2\pi)) \ge 0$, its coherent-state trace drops the deep exterior, glancing set, and multi-bounce cavities with zero error. Combining a self-contained proof of inside-outside spectral duality (uniform forbidden-arc form comparison and resolvent-power trace smoothness [Yaf07]), unsmoothed two-term exterior scattering-phase asymptotics (compact torus comparison [Saf89] and dilation-commutator unsmoothing [DG14]), and Vasy propagation of the total solution [Vas08] with total-field plane-transform outgoing extraction, we prove unconditionally in all $d \ge 2$ (Theorem 1) that $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - (\frac{119}{100}\rho_1(\Omega) - 1) B_d(\Omega, k^2) + o(k^{d-1})$, giving strict asymptotic Dirichlet Pólya ($k \ge K_0(\Omega)$, non-effective) whenever the two-step single-bounce shadow ratio satisfies $\rho_1(\Omega) > \frac{100}{119}$ (and $> \frac{27}{34}$ via a 3-square proof that Vaaler's $P_2 > -\frac{1}{14}$). This covers all smooth weakly convex domains ($-19 B_d/100$ and $-B_d/3$) and a $C^2$-open neighborhood of every smooth convex body. On smooth convex domains we prove $\Psi \circ \kappa = \beta^{-1} \circ \Psi$ and boundary constants $-B_d/2$ (all $d \ge 2$) and $-3 B_2/5$ ($d = 2$) independently of Ivrii's higher-period hypothesis (Theorem 2). The algebraic proofs and conditional assemblies are machine-checked in a standalone Lean 4 formalization of 3,405 lines and 33 theorems with zero unproved steps, corroborated by 2D boundary-element and 2D/3D ray-tracing computations. Version 1.1 installs self-contained unconditional proofs of Theorems 3 and 4 and Lemma 4 and updates the literature positioning to credit [FS10] and [GK12]; see the Version history.

**Keywords.** Pólya's conjecture; Dirichlet Laplacian; Weyl asymptotics; non-convex domains; weakly convex domains; exterior-nontrapping obstacles; exterior scattering; positive-operator minorants; Lean 4.

*Version 1.1, 2026-12-26. DOI: [doi:10.5281/zenodo.25428329](https://doi.org/10.5281/zenodo.25428329). This work is licensed under CC BY 4.0.*

# Introduction and Main Results {#sec.intro}

Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with $C^\infty$ boundary $\partial\Omega$ and connected exterior $\Omega^c := \mathbb{R}^d \setminus \overline{\Omega}$. Let $|\Omega| = \mathrm{Vol}_d(\Omega)$, $|\partial\Omega| = \mathrm{Vol}_{d-1}(\partial\Omega)$, $\omega_n := \pi^{n/2}/\Gamma(n/2 + 1)$ (volume of the unit ball $\mathbb{B}^n \subset \mathbb{R}^n$), and let
$$N_D(\Omega, k^2) := \#\big\{ j \ge 1 : \lambda_j^D(\Omega) \le k^2 \big\}$$
be the interior Dirichlet Laplacian eigenvalue counting function, counted with multiplicity. The leading Weyl volume term and second Weyl boundary term are
$$W_d(\Omega, k^2) := \frac{\omega_d |\Omega|}{(2\pi)^d}\, k^d, \qquad B_d(\Omega, k^2) := \frac{\omega_{d-1} |\partial\Omega|}{4(2\pi)^{d-1}}\, k^{d-1}.$$

## Prior Literature and Scope of Novelty {#sec.prior-art}

Unconditional asymptotic Dirichlet and Neumann Pólya bounds for **all** bounded smooth Euclidean domains $\Omega \subset \mathbb{R}^d$ ($d \ge 2$), without any convexity, exterior-nontrapping, or periodic-billiard assumptions, were already proved by N. D. Filonov and Yu. G. Safarov [FS10, Theorem 1.4, (1.1)-(1.5), and proof of Theorem 2.1 at (2.3)]. Specifically, bounding the oscillatory periodic-billiard correction $Q_b$ via the primitive $j$-reflection section sets $M_j$ gives $\sup_\lambda |Q_b(\lambda)| \le \frac{\pi}{(2\pi)^d} \sum_{j \ge 1} |M_j|/j$. Because $M_1 = \emptyset$ and $M_2$ lies in the null normal-incidence section ($d \ge 2$), elementary exclusions already yield $|Q_b| \le \frac{2}{3} B_d$ (so $N_D \le W_d - \frac{1}{3} B_d + o(k^{d-1})$); incorporating Vorobets [Vor94] to remove $M_3$ yields the published Filonov-Safarov bound $|N_b(\Omega, k^2) - W_d(\Omega, k^2) - s_b B_d(\Omega, k^2)| \le \frac{1}{2} B_d(\Omega, k^2) + o(k^{d-1})$ ($b \in \{D, N\}$, $s_D = -1$, $s_N = +1$, giving $N_D \le W_d - \frac{1}{2} B_d + o(k^{d-1})$) in every $d \ge 2$; and in $d = 2$, incorporating Glutsyuk and Kudryashov [GK12, Theorem 2] to remove $M_4$ sharpens this to $|N_b - W_2 - s_b B_2| \le \frac{2}{5} B_2 + o(k)$ (giving $N_D \le W_2 - \frac{3}{5} B_2 + o(k)$). Accordingly, **no priority claim** is made here for the unconditional asymptotic Dirichlet Pólya inequality in any dimension $d \ge 2$, nor is it claimed that bounding the two-term correction requires excluding periodic billiard trajectories of all lengths.

Other major progress on Pólya's conjecture for the Dirichlet Laplacian includes the all-$k$ resolution for Euclidean balls and circular sectors by N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher [FLPS23], semiclassical Riesz-mean inequalities ($\gamma < 1$) on convex domains by R. L. Frank and S. Larson [FL24], the planar all-$k$ strict Dirichlet Pólya theorem for all simply connected domains in $\mathbb{R}^2$ by Q. Tang and Z. Wang [TW26] (via planar conformal exhaustion), the strictly convex all-dimension exterior-scattering and Vaaler-minorant proof by M. Perreault [Per26e], and unrefereed Zenodo preprints by P. Wu and Q. Peng [WP26a, WP26b, WP26c] treating compact flat or hyperbolic manifolds and 2D and 3D convex bodies.

Our contribution relative to this literature is strictly **methodological**: an independent, self-contained exterior-scattering and positive-operator proof that derives asymptotic Dirichlet Pólya bounds without invoking interior wave parametrices:

1. **Positive-operator scattering minorant ($Q_2^+(k) \ge 0$):** Lemmas 1 and 3 introduce the strictly non-negative rational degree-2 minorant $P_2^+$ (mean $119/400 > 1/4$), whose self-adjoint scattering operator $Q_2^+(k) \ge 0$ drops the deep exterior, glancing set, and multi-bounce cavities with zero error via positivity.
2. **Self-contained unconditional exterior scattering engine:** Theorems 3 and 4 and Lemma 4 establish inside-outside spectral duality (uniform forbidden-arc form comparison and resolvent-power trace smoothness [Yaf07]), unsmoothed two-term exterior scattering-phase asymptotics (compact torus comparison [Saf89] and dilation-commutator unsmoothing [DG14]), and microlocal total-field propagation ([Vas08] and plane-transform outgoing extraction) across smooth weakly convex domains (flat faces allowed) and large-shadow exterior-nontrapping non-convex domains ($\rho_1(\Omega) > \frac{100}{119}$, sharpened to $> \frac{27}{34}$ via Lemma 2, and noting that the signed rational witness $P_2^{\mathrm{fl,rat}} = (28(1-c) + 26 s^2 - 24 s)/125$ covers the single-bounce ratio $\rho^{(1)} > \frac{791}{986}$ by the same proof).
3. **Exact global anti-symplectic conjugacy on smooth convex domains:** Theorem 2 proves $\Psi \circ \kappa = \beta^{-1} \circ \Psi$ globally on smooth weakly convex domains in all $d \ge 2$ and recovers the $-B_d/2$ (all $d \ge 2$, via [Vor94]) and $-3 B_2/5$ ($d = 2$, via [GK12]) boundary constants by the exterior scattering mechanism alone.

## Relationship to Ivrii's Two-Term Weyl Law {#sec.ivrii}

Whenever a smooth bounded domain $\Omega \subset \mathbb{R}^d$ satisfies Ivrii's periodic-billiard measure-zero condition $\mu_{\mathrm{Liouville}}\big(\bigcup_{p \ge 1} \mathrm{Fix}(\beta^p)\big) = 0$, Ivrii's theorem [Ivr80] yields the full two-term Weyl equality
$$N_D(\Omega, k^2) = W_d(\Omega, k^2) - B_d(\Omega, k^2) + o(k^{d-1}),$$
whose boundary coefficient $-1$ is strictly stronger than $-(\frac{119}{100}\rho_1(\Omega) - 1)$ in Theorem 1(a), $-\frac{1}{3}$ in Corollary 1, $-\frac{1}{2}$ in Theorem 2(b)(1), and $-\frac{3}{5}$ in Theorem 2(b)(2). While Ivrii's full non-periodicity condition for all periods remains open for general smooth Euclidean domains ($p \ge 5$ in $d = 2$, $p \ge 4$ in $d \ge 3$), Filonov and Safarov [FS10] proved that full non-periodicity is not needed for unconditional one-sided asymptotic Pólya bounds. Independently of both Ivrii's full hypothesis and the interior wave-trace parametrix of [FS10], Theorem 1 obtains one-sided Dirichlet bounds purely from exterior scattering with zero periodic-orbit theorems of order $p \ge 3$, while Theorem 2(b) transfers [Vor94] ($p = 3$) and [GK12] ($p = 4$) through the global anti-symplectic conjugacy $\Psi \circ \kappa = \beta^{-1} \circ \Psi$.

## Notation and Phase-Space Geometry {#sec.notation}

Throughout this paper, we adopt the $L^2$ inner-product convention
$$\langle u, v \rangle_{L^2} := \int \overline{u}\, v,$$
which is antilinear in the first argument and linear in the second argument.

Identify the cotangent bundle $T^* S^{d-1}$ with $\{(\omega, \eta) \in S^{d-1} \times \mathbb{R}^d : \omega \cdot \eta = 0\}$, equipped with canonical 1-form $\vartheta_{\mathrm{can}} := \eta \cdot d\omega$, canonical symplectic 2-form $\varpi_{\mathrm{can}} := d\vartheta_{\mathrm{can}}$, and $(2d-2)$-dimensional Liouville measure $dz := d\omega\, d\eta$ (round surface measure on $S^{d-1}$ times $(d-1)$-dimensional Lebesgue measure on $\omega^\perp$). Each $z = (\omega, \eta) \in T^* S^{d-1}$ parametrizes the directed straight line $L(z) = L(\omega, \eta) := \{\eta + t\omega : t \in \mathbb{R}\}$. Denote by $\nu(y)$ the outward unit normal to $\partial\Omega$ (pointing out of $\Omega$ and into $\Omega^c$) and by $\pi_{\omega^\perp}(x) := x - (x \cdot \omega)\omega$ orthogonal projection onto $\omega^\perp$.

We define the following geometric subsets of $T^* S^{d-1}$:

- The **interacting region** $\mathcal{I} := \{(\omega, \eta) \in T^* S^{d-1} : L(\omega, \eta) \cap \Omega \neq \emptyset\}$ and its **total shadow ratio**
  $$\rho(\Omega) := \frac{\mathrm{Vol}_{2d-2}(\mathcal{I})}{\omega_{d-1}|\partial\Omega|} = \frac{\int_{S^{d-1}} \mathrm{Vol}_{d-1}(\pi_{\omega^\perp}\Omega)\, d\omega}{\omega_{d-1}|\partial\Omega|} \in (0, 1].$$
  Because every point of $\pi_{\omega^\perp}\Omega$ has at least two preimages on $\partial\Omega$, $\mathrm{Vol}_{d-1}(\pi_{\omega^\perp}\Omega) \le \frac{1}{2}\int_{\partial\Omega} |\nu(y)\cdot\omega|\, dS(y)$, with equality iff every line meets $\Omega$ in a single interval; integrating over $\omega \in S^{d-1}$ via $\int_{S^{d-1}} |\nu \cdot \omega|\, d\omega = 2\omega_{d-1}$ gives $\rho(\Omega) \le 1$, with $\rho(\Omega) = 1$ for every convex domain.
- The **glancing set** $\Sigma_{\mathrm{glanc}} := \{(\omega, \pi_{\omega^\perp}(y)) : y \in \partial\Omega,\; \omega \in S^{d-1},\; \omega \cdot \nu(y) = 0\}$.
- The **strictly transverse single-bounce set** $\mathcal{I}_1 \subset T^* S^{d-1}$: the set of all $z = (\omega, \eta)$ such that: (i) the incoming open half-ray $\{\eta + t\omega : t < t_-(z)\}$ is disjoint from $\overline{\Omega}$ (in particular, $L(z)$ has no earlier grazing contact with $\partial\Omega$ before first entry) and $L(z)$ meets $\overline{\Omega}$ for the first time at $y_-(z) = \eta + t_-(z)\omega \in \partial\Omega$ ($t_-(z) := \min\{t \in \mathbb{R} : \eta + t\omega \in \overline{\Omega}\}$) strictly transversely, that is, $\omega \cdot \nu(y_-(z)) < 0$; and (ii) the reflected outgoing open half-ray $\{y_-(z) + s\omega'(z) : s > 0\}$, where $\omega'(z) := \omega - 2(\omega \cdot \nu(y_-(z)))\nu(y_-(z))$, lies completely in $\Omega^c$.
- On $\mathcal{I}_1$, the **single-bounce classical scattering map** $\kappa: \mathcal{I}_1 \to T^* S^{d-1}$ is defined by $\kappa(\omega, \eta) := (\omega'(z), \pi_{\omega'(z)^\perp}(y_-(z)))$.
- The **backscattering set** $\Gamma_{\mathrm{back}} := \{(-\nu(y), \pi_{\nu(y)^\perp}(y)) : y \in \partial\Omega\} \subset T^* S^{d-1}$.
- The **two-step single-bounce non-backscattering set** $\mathcal{G}_2 := (\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)) \setminus \Gamma_{\mathrm{back}}$, and the **two-step single-bounce shadow ratio**
  $$\rho_1(\Omega) := \frac{\mathrm{Vol}_{2d-2}\big(\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)\big)}{\omega_{d-1}|\partial\Omega|} \in [0, \rho(\Omega)].$$

A bounded open $C^\infty$ domain $\Omega \subset \mathbb{R}^d$ with connected exterior $\Omega^c$ is called **exterior-nontrapping** (in the generalized-geodesic sense of Melrose-Sjöstrand and Vasy [MS78, MS82, Hor85, Vas08, Definition 1.1(iii)]) if for every $R > 0$ there exists $T(R) < \infty$ such that no generalized broken bicharacteristic in $\overline{\Omega^c}$ (including gliding rays) remains inside $B_R \cap \overline{\Omega^c}$ for a time interval exceeding $T(R)$ in either time direction.

## Main Results {#sec.main-results}

```{=latex}
\begin{theorem}[All-Dimension Weakly Convex and Large-Shadow Exterior-Nontrapping Asymptotic Dirichlet Pólya]\label{thm:1}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ exterior-nontrapping domain with connected exterior $\Omega^c$. Unconditionally (with Theorems 3 and 4 and Lemma 4 proved self-containedly below) and without any convexity, strict curvature, symmetry, real-analyticity, or periodic-orbit hypothesis:*

*(a) (Positive-operator $P_2^+$ bound; zero deep-exterior, glancing, or multi-bounce analysis): As $k \to \infty$,*
$$N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \left(\frac{119}{100}\,\rho_1(\Omega) - 1\right) B_d(\Omega, k^2) + o(k^{d-1}).$$
*Consequently, whenever $\rho_1(\Omega) > \frac{100}{119} \approx 0.84034$, there exists a finite (non-effective) threshold $K_0(\Omega) < \infty$ such that the strict Dirichlet Pólya inequality $N_D(\Omega, k^2) < W_d(\Omega, k^2)$ holds for all $k \ge K_0(\Omega)$.*

*(b) (Floor-controlled Vaaler $P_2$ bound; still zero multi-bounce periodicity hypothesis): Letting $m_2 := -\min_{x \in [0, 1]} P_2(x) < \frac{1}{14}$ denote the negative floor of the degree-2 Vaaler minorant $P_2$ (proved algebraically in Lemma 2), as $k \to \infty$,*
$$N_D(\Omega, k^2) \le W_d(\Omega, k^2) + \left(1 - \frac{4}{3}\,\rho_1(\Omega) + 4 m_2\big(\rho(\Omega) - \rho_1(\Omega)\big)\right) B_d(\Omega, k^2) + o(k^{d-1}).$$
*In particular, since $\rho(\Omega) \le 1$ and $m_2 < \frac{1}{14}$, strict asymptotic Dirichlet Pólya holds whenever $\rho_1(\Omega) > \frac{27}{34} \approx 0.79412$ (and with the numerical floor $m_2 \approx 0.070694$, whenever $\rho_1(\Omega) > 0.7937$). Moreover, the same proof applied to the rational signed witness $P_2^{\mathrm{fl,rat}}(x) := \frac{1}{125}(28(1 - \cos 2\pi x) + 26\sin^2 2\pi x - 24\sin 2\pi x)$ (mean $\frac{41}{125}$, floor $\ge -\frac{18}{625}$) with Santaló conservation $2\rho(\Omega) - \rho^{(1)}(\Omega) \le 1$ gives $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \frac{986\rho^{(1)}(\Omega) - 791}{625} B_d(\Omega, k^2) + o(k^{d-1})$, covering all $\rho^{(1)}(\Omega) > \frac{791}{986} \approx 0.80223$ (where $\rho^{(1)}(\Omega) := \mathrm{Vol}_{2d-2}(\mathcal{I}_1)/(\omega_{d-1}|\partial\Omega|) \ge \rho_1(\Omega)$).*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-1
label: PROVED
-->

Applying Theorem 1 to smooth convex bodies (where flat faces and vanishing curvature are permitted) and to strictly star-shaped non-convex domains yields two immediate corollaries.

```{=latex}
\begin{corollary}[All Smooth Weakly Convex Domains in All Dimensions $d \ge 2$]\label{cor:1}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ convex domain (flat boundary faces and vanishing sectional or Gaussian curvature allowed). Then $\Omega$ is strictly star-shaped about every interior point, hence exterior-nontrapping, and satisfies $\rho_1(\Omega) = \rho(\Omega) = 1$. Consequently, unconditionally and independently of Ivrii's periodic-orbit hypothesis, Theorem 1(a) gives $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \frac{19}{100} B_d(\Omega, k^2) + o(k^{d-1})$ and Theorem 1(b) gives $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \frac{1}{3} B_d(\Omega, k^2) + o(k^{d-1})$ (with $-\frac{39}{125} B_d$ from $P_2^{\mathrm{fl,rat}}$), so $N_D(\Omega, k^2) < W_d(\Omega, k^2)$ for all $k \ge K_0(\Omega)$ (non-effective).*

```{=latex}
\end{corollary}
```

<!-- statement
id: cor-1
label: PROVED
-->

```{=latex}
\begin{corollary}[Smooth Strictly Star-Shaped Non-Convex Domains in All Dimensions $d \ge 2$]\label{cor:2}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ domain that is strictly star-shaped about some $x_0 \in \Omega$, meaning $(x - x_0) \cdot \nu(x) \ge c_* > 0$ for all $x \in \partial\Omega$. Then $\Omega$ is strictly exterior-nontrapping with universal escape time $T(R) \le 2R$ (Lemma 5(b)). Thus Theorem 1(a) and Theorem 1(b) apply unconditionally whenever $\rho_1(\Omega) > \frac{100}{119}$ (respectively $\frac{27}{34}$, or $\rho^{(1)}(\Omega) > \frac{791}{986}$). In particular, since $\rho_1(\Omega) \to 1$ along $C^2$-convergent sequences of smooth domains approaching any smooth convex body $\Omega_0$ (proved explicitly in Section 8, yielding continuity of $\rho_1$ at $\Omega_0$ without requiring strict convexity), Theorem 1(a) and Theorem 1(b) apply to a $C^2$-open neighborhood (including non-convex perturbations) of every smooth convex body in $\mathbb{R}^d$ ($d \ge 2$).*

```{=latex}
\end{corollary}
```

<!-- statement
id: cor-2
label: PROVED
-->

**Remark 1 (Numerically Observed Non-Convex Families).** Numerical ray-tracing with shadow-adapted quadrature, indicator quantization checks, and Monte Carlo error bars (Section 9.2) indicates that strongly non-convex strictly star-shaped domains well outside any convex neighborhood also clear the thresholds $\rho_1 > 100/119$ and $\rho_1 > 27/34$: in 2D, peanuts $r(\theta) = 1 + \varepsilon\cos(2\theta)$ up to $\varepsilon = 0.65$ ($\kappa_{\min} = -18.37$, $\rho_1 \approx 0.8838$), kidneys $r(\theta) = 1 + 0.35\cos(2\theta) + 0.15\sin(3\theta)$ ($\kappa_{\min} = -9.00$, $\rho_1 \approx 0.9482$), and 4-lobe stars $r(\theta) = 1 + 0.25\cos(4\theta)$ ($\kappa_{\min} = -5.78$, $\rho_1 \approx 0.8610$); in 3D, axisymmetric non-convex peanuts $r(\theta) = 1 + \varepsilon P_2(\cos\theta)$ up to $\varepsilon = 0.65$ ($\rho_1 = 0.9825 \pm 0.0030$). By contrast, more deeply indented domains such as the 2D 5-lobe star ($\varepsilon = 0.25$, $\rho_1 \approx 0.7172$) fall below the $27/34$ threshold (Table 2). These numerical observations are corroborating evidence and are not part of the formal statement of Corollary 2.

On smooth convex domains, the exterior scattering map connects directly to the interior billiard map, yielding a hierarchy of sharpened boundary constants.

```{=latex}
\begin{theorem}[Exact Global Anti-Symplectic Conjugacy and Sharp-Constant Hierarchy on Smooth Convex Domains]\label{thm:2}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ convex domain, with inward-pointing interior billiard phase space $\mathcal{B}_{\mathrm{in}} := \{(x, v) \in \partial\Omega \times S^{d-1} : v \cdot \nu(x) < 0\}$, standard billiard map $\beta: \mathcal{B}_{\mathrm{in}} \to \mathcal{B}_{\mathrm{in}}$, and canonical billiard symplectic 2-form $\varpi_{\mathcal{B}} := d(v \cdot dx)$.*

*(a) (Exact global anti-symplectic conjugacy and relation to Ivrii's barrier): The map $\Psi: \mathcal{I} \to \mathcal{B}_{\mathrm{in}}$ defined by $\Psi(\omega, \eta) := (y_-(\omega, \eta), \omega)$ is a global $C^\infty$ diffeomorphism and exact anti-symplectomorphism ($\Psi^*\varpi_{\mathcal{B}} = -\varpi_{\mathrm{can}}$, preserving $(2d-2)$-dimensional Liouville measure) satisfying*
$$\Psi \circ \kappa = \beta^{-1} \circ \Psi \qquad \text{on all of } \mathcal{I}$$
*(since every chord of a smooth weakly convex domain is visible, so $\mathcal{I}_1 = \mathcal{I}$ by Lemma 5(c)). Hence $\mathrm{Vol}_{2d-2}(\mathcal{P}'_p) = \mu_{\mathrm{Liouville}}(\mathrm{Fix}(\beta^p))$ for every integer $p \ge 1$, where $\mathcal{P}'_p := \{z \in \mathcal{I} : \kappa^p(z) = z\}$. For each $p \ge 1$, the trace asymptotic $\mathrm{Tr}(I - S(k)^p) = 4 B_d(\Omega, k^2) + o(k^{d-1})$ holds under the measure-zero hypothesis $\mathrm{Vol}_{2d-2}(\mathcal{P}'_p) = 0$ (equivalently $\mu_{\mathrm{Liouville}}(\mathrm{Fix}(\beta^p)) = 0$). Pushing the Vaaler degree $N \to \infty$ via this asymptotic for all $p \ge 1$ therefore hits the exact periodic-orbit measure-zero barrier of Ivrii's conjecture: Ivrii's condition implies $\mathrm{Vol}_{2d-2}(\mathcal{P}'_p) = 0$ for every $p \ge 1$ and hence recovers the sharp boundary constant $-B_d$ in the $N \to \infty$ limit.*

*(b) (Finite-$N$ sharpenings on smooth convex domains, independent of higher periodic-orbit hypotheses): Combining $p$-step microlocal scattering propagation (Lemma 4(4)) with exact Vaaler minorants $P_3$ and $P_4$ [Vaa85, Theorem 18] and the proved measure-zero theorems for 3-periodic and 4-periodic billiards [Vor94, GK12] yields unconditionally:*
1. *For every $d \ge 2$ ($N = 3$, via Vorobets [Vor94]): $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \frac{1}{2}\, B_d(\Omega, k^2) + o(k^{d-1})$.*
2. *For $d = 2$ ($N = 4$, via Glutsyuk-Kudryashov [GK12]): $N_D(\Omega, k^2) \le W_2(\Omega, k^2) - \frac{3}{5}\, B_2(\Omega, k^2) + o(k)$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-2
label: PROVED
-->

**Scope Boundaries.** Theorems 1 and 2 are strictly asymptotic and non-effective ($k \ge K_0(\Omega)$) with an $o(k^{d-1})$ remainder: no explicit upper bound on $K_0(\Omega)$, no remainder rate sharper than $o(k^{d-1})$, and no all-$k$ Dirichlet Pólya inequality are claimed. Both theorems are proved unconditionally below: inside-outside spectral duality (Theorem 3), two-term exterior scattering-phase asymptotics (Theorem 4), and total-field microlocal propagation (Lemma 4) are all established directly in Sections 2, 4, and 6 without importing any unproved resolvent or parametrix hypothesis. For deeply indented non-convex shapes whose two-step single-bounce ratio drops below the threshold (for example, the 5-lobe star $\varepsilon = 0.25$ with $\rho = 0.8960$ and $\rho_1 \approx 0.7172 < 0.7937$), our flat-space multi-bounce-free lower bound cannot conclude $N_D < W_d$ without analyzing multi-bounce cavities, even though numerical boundary-element computations show $\mathrm{Tr}(Q_2^+(k))/B_2 \approx 1.068 > 1$ remains strictly above $1$ at $k = 100.3$.

# Exact Inside-Outside Spectral Duality {#sec.duality}

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be any bounded open $C^\infty$ domain with connected exterior $\Omega^c$. Let $H_0 = -\Delta$ on $L^2(\mathbb{R}^d)$ with domain $H^2(\mathbb{R}^d)$. For each coupling parameter $r \in (0, \infty)$ (writing $\alpha = r^{-1} \in (0, \infty)$), define the self-adjoint delta-shell operator $H^{(r)} := -\Delta + r^{-1}\delta_{\partial\Omega}$ on $L^2(\mathbb{R}^d)$ via the closed non-negative quadratic form $q^{(r)}(u) := \int_{\mathbb{R}^d} |\nabla u|^2\,dx + r^{-1}\int_{\partial\Omega} |\gamma u|^2\,dS$ on $H^1(\mathbb{R}^d)$, with free endpoint $H^{(\infty)} := H_0$ and decoupled Dirichlet endpoint $H^{(0)} := H_\infty := H_{\mathrm{int}}^D \oplus H_{\mathrm{ext}}^D$ on $L^2(\Omega) \oplus L^2(\Omega^c)$.

Let $\Lambda := (1 - \Delta_{\partial\Omega})^{1/2}$ on $L^2(\partial\Omega)$, so $\Lambda^{1/2}$ gives unitary isomorphisms $H^{1/2}(\partial\Omega) \to L^2(\partial\Omega)$ and $L^2(\partial\Omega) \to H^{-1/2}(\partial\Omega)$. For $z \in \mathbb{C} \setminus [0, \infty)$, put $R_0(z) := (H_0 - z)^{-1}$, $R_r(z) := (H^{(r)} - z)^{-1}$, and $\mathcal{V}(z) := \gamma R_0(z)\gamma^*: H^{-1/2}(\partial\Omega) \to H^{1/2}(\partial\Omega)$. For $k > 0$, set $\mathcal{V}_k := \gamma R_0(k^2 + i0)\gamma^* = \mathcal{A}_k + i\mathcal{B}_k$, and define the far-field restriction operator $\Gamma_0(k): H^{-1/2}(\partial\Omega) \to L^2(S^{d-1})$ by
$$(\Gamma_0(k) w)(\omega) := \frac{k^{(d-2)/2}}{\sqrt{2}\,(2\pi)^{(d-1)/2}} \int_{\partial\Omega} e^{-i k \omega \cdot y}\, w(y)\, dS(y),$$
so $\mathcal{B}_k = \mathrm{Im}\,\mathcal{V}_k = \frac{1}{2}\,\Gamma_0(k)^*\Gamma_0(k) \ge 0$ [Yaf10, BEL14]. Conjugating on both sides by $\Lambda^{1/2}$ so every coupling acts on $L^2(\partial\Omega)$, set
$$G(k) := \frac{1}{\sqrt{2}}\,\Lambda^{1/2}\Gamma_0(k)^*, \qquad H(k) := \Lambda^{1/2}\mathcal{A}_k\Lambda^{1/2}, \qquad C(k) := \Lambda^{1/2}\mathcal{B}_k\Lambda^{1/2} = G(k) G(k)^* \ge 0,$$
$$M_r(k) := \Lambda^{1/2}(\mathcal{V}_k + r I)\Lambda^{1/2} = H(k) + r\Lambda + i C(k) \qquad (r \in [0, \infty)).$$
At $z = -1$, $\mathcal{V}(-1)$ is strictly coercive on $H^{-1/2}(\partial\Omega)$, so $H_i := \Lambda^{1/2}\mathcal{V}(-1)\Lambda^{1/2} \ge c_0 I$ on $L^2(\partial\Omega)$ for some $c_0 = c_0(\Omega) > 0$. By the resolvent identity $R_0(k^2 + i0) - R_0(-1) = (k^2 + 1) R_0(k^2 + i0) R_0(-1)$, the difference $\mathcal{V}_k - \mathcal{V}(-1)$ has boundary order $-3$, so $P(k) := \Lambda^{1/2}(\mathcal{V}_k - \mathcal{V}(-1))\Lambda^{1/2} = -K(k) + i C(k)$ is norm-continuous into $\mathfrak{S}_\infty(L^2(\partial\Omega))$ (order $-2$), giving $H(k) = H_i - K(k) \ge c_0 I - K(k)$ and $M_r(k) = (H_i + r\Lambda) + P(k)$. For $(k, r)$ where $M_r(k)$ is invertible, the unitary scattering matrix of $(H^{(r)}, H_0)$ on $L^2(S^{d-1})$ is
$$S^{(r)}(k) = I - i\,\Gamma_0(k)(\mathcal{V}_k + r I)^{-1}\Gamma_0(k)^* = I - 2i\, G(k)^* M_r(k)^{-1} G(k),$$
with $S^{(\infty)}(k) = I$ and $S(k) := S^{(0)}(k)$ the exterior Dirichlet scattering matrix, where $S(k) - I \in \mathfrak{S}_1(L^2(S^{d-1}))$ extends real-analytically in trace norm to all $k > 0$ (and $S(k)$ extends real-analytically in operator norm). Extending exterior test functions by $0$ on $L^2(\Omega)$, the exterior Dirichlet scattering phase $s_{\mathrm{ext}}^D(\Omega, \lambda) \in C^\infty((0, \infty))$ (normalized to $0$ on $(-\infty, 0)$) satisfies $\mathrm{Tr}((0 \oplus e^{-t H_{\mathrm{ext}}^D}) - e^{-t H_0}) = -\int_0^\infty t e^{-t\lambda}\, s_{\mathrm{ext}}^D(\Omega, \lambda)\,d\lambda$ for all $t > 0$ and $\det S(k) = e^{-2\pi i s_{\mathrm{ext}}^D(\Omega, k^2)}$ [BK62, JK78, BGR82, GMWZ24].

```{=latex}
\begin{theorem}[Exact Inside-Outside Spectral Duality for Smooth Bounded Domains in All $d \ge 2$]\label{thm:duality}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded $C^\infty$ domain with connected exterior $\Omega^c$. For every $k > 0$ with $k^2 \notin \sigma(H_{\mathrm{int}}^D)$, denote the eigenvalues of $S(k)$ (counted with multiplicity) by $\{e^{i\theta_m(k)}\}_{m=1}^\infty$. Then $1 \notin \sigma_p(S(k))$, the eigenvalues accumulate at $1$ exclusively from the lower half-plane ($\theta_m(k) \to 0^-$), and the absolutely convergent identity*
$$s_{\mathrm{ext}}^D(\Omega, k^2) - N_D(\Omega, k^2) = \sum_{m=1}^\infty \left\{\frac{-\theta_m(k)}{2\pi}\right\}$$
*holds, where $\{x\} := x - \lfloor x \rfloor \in [0, 1)$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-duality
label: PROVED
-->

```{=latex}
\begin{proof}
```

Fix any compact interval $J = [a, b] \subset (0, \infty)$ with $J^2 := [a^2, b^2]$ disjoint from $\sigma(H_{\mathrm{int}}^D)$; we prove the identity on $\mathrm{int}(J)$ in five self-contained steps without assuming convexity (following the uniform forbidden-arc form comparison and resolvent-power smoothness method of [Per26e, Theorem 1] and [Yaf07]).

**Step 1 (Injectivity of $C(k)$, invertibility of $M_r(k)$, and $1 \notin \sigma_p(S^{(r)}(k))$).**
If $C(k) u = 0$ for $k \in J$, then $w := \Lambda^{1/2} u \in H^{-1/2}(\partial\Omega)$ satisfies $\Gamma_0(k) w = 0$, so the outgoing single-layer potential $v := R_0(k^2 + i0)\gamma^* w$ has vanishing far-field pattern in connected $\Omega^c$. Rellich uniqueness forces $v \equiv 0$ in $\Omega^c$, trace continuity gives $v|_{\partial\Omega} = 0$, $k^2 \notin \sigma(H_{\mathrm{int}}^D)$ gives $v \equiv 0$ in $\Omega$, and the normal-derivative jump gives $w = 0$, hence $u = 0$. Setting $A_r := H_i + r\Lambda \ge c_0 I$ ($A_\infty^{-1} := 0$), $M_r(k) = A_r(I + A_r^{-1} P(k))$ has compact $A_r^{-1} P(k)$, hence Fredholm index $0$; if $M_r(k) u = 0$, taking imaginary parts of $\langle u, M_r(k) u \rangle$ gives $\langle u, C(k) u \rangle = 0$, so $u = 0$ and $M_r(k)$ is boundedly invertible on $J \times [0, \infty)$. If $S^{(r)}(k) g = g$, put $\psi := M_r(k)^{-1} G(k) g$; since the inner product is antilinear in the first slot, $0 = \mathrm{Re}\langle g, (I - S^{(r)}(k)) g \rangle = \mathrm{Re}(2i\langle M_r(k)\psi, \psi \rangle) = 2\langle C(k)\psi, \psi \rangle$, so $\psi = 0$ and $\Gamma_0(k)^* g = 0$. The Herglotz wave $v_g$ vanishes on $\partial\Omega$, hence in $\Omega$ (as $k^2 \notin \sigma(H_{\mathrm{int}}^D)$) and on $\mathbb{R}^d$ by analytic continuation, forcing $g = 0$. Thus $1 \notin \sigma_p(S^{(r)}(k))$ on $J \times [0, \infty)$.

**Step 2 (Uniform forbidden arc $H(k) + L C(k) \ge 0$ and trace-norm continuous normalized lift $F$).**
We claim there exists $L = L(\Omega, J) > 0$ uniform on $J$ such that $H(k) + L C(k) \ge 0$ on $L^2(\partial\Omega)$ for all $k \in J$. Otherwise take $L_n \to \infty$, $k_n \in J$, and unit vectors $u_n \in L^2(\partial\Omega)$ with $\langle u_n, (H(k_n) + L_n C(k_n)) u_n \rangle < 0$. Passing to a subsequence $k_n \to k_* \in J$ and $u_n \rightharpoonup u$, uniform boundedness of $H(k)$ on $J$ forces $\langle u_n, C(k_n) u_n \rangle \to 0$. Norm continuity of $C(k)$ into compact operators yields $\langle u, C(k_*) u \rangle = 0$, so $u = 0$ by Step 1. Compactness and norm continuity of $K(k)$ then give $K(k_n) u_n \to 0$, contradicting $0 > \langle u_n, H(k_n) u_n \rangle \ge c_0 - \langle u_n, K(k_n) u_n \rangle = c_0 - o(1)$.

Now for any $(k, r) \in J \times [0, \infty)$ and any eigenvalue $s = e^{-ia} \in \sigma(S^{(r)}(k)) \setminus \{1\}$ ($a \in (0, 2\pi)$) with normalized eigenvector $g$, put $\psi := M_r(k)^{-1} G(k) g \neq 0$. From $(e^{-ia} - 1) g = -2i G(k)^*\psi$, we have $g = (\cot(a/2) + i) G(k)^*\psi$; multiplying on the left by $G(k)$ and comparing with $G(k) g = (H(k) + r\Lambda + i C(k))\psi$ cancels $i C(k)\psi$ and yields $(H(k) + r\Lambda)\psi = \cot(a/2)\, C(k)\psi$. Pairing with $\psi$, using $r\langle \psi, \Lambda\psi \rangle \ge 0$ and $H(k) + L C(k) \ge 0$, gives $(\cot(a/2) + L)\langle \psi, C(k)\psi \rangle \ge 0$, hence $\cot(a/2) \ge -L$ since $\langle \psi, C(k)\psi \rangle > 0$. Setting $\gamma_0(J) := 2\,\mathrm{arccot}(L) \in (0, \pi)$, we have uniformly on $J \times [0, \infty]$:
$$\sigma\big(S^{(r)}(k)\big) \subset K_J := \big\{ e^{-ia} : a \in [0, 2\pi - \gamma_0(J)] \big\}.$$
Thus no eigenphase turn can vanish at the essential spectrum point $1$ from the upper end $a = 2\pi$. Moreover, $\|A_r^{-1}\| \le c_0^{-1}$ is strongly continuous on $[0, \infty]$ (with $\|A_r^{-1}\| \le r^{-1} \to 0$ as $r \to \infty$ and $\|(A_r^{-1} - H_i^{-1}) f\|_{L^2} = r\|A_r^{-1}\Lambda H_i^{-1} f\|_{L^2} \to 0$ on $H^1(\partial\Omega)$ as $r \to 0^+$), so $A_r^{-1} P(k)$ is norm-continuous on $J \times [0, \infty]$, $(I + A_r^{-1} P(k))^{-1}$ is norm-continuous on $J \times [0, \infty]$, and $A_r^{-1} G(k)$ is $\mathfrak{S}_1$-continuous on $J \times [0, \infty]$ (as $G(k) \in \mathfrak{S}_1$). Hence $(k, r) \mapsto S^{(r)}(k) - I$ is jointly $\mathfrak{S}_1$-continuous on $J \times [0, \infty]$ with $S^{(\infty)}(k) - I = 0$. Choosing a smooth closed positively oriented contour $\Gamma_J$ surrounding $K_J$ in $\mathbb{C} \setminus \{t e^{i\gamma_0(J)/2} : t \ge 0\}$ and the holomorphic branch $\mathrm{Log}_J$ normalized by $\mathrm{Log}_J(1) = 0$, the holomorphic functional calculus $L_J(U) := \frac{i}{2\pi}\mathrm{Log}_J(U) = \frac{1}{4\pi^2}\oint_{\Gamma_J} \mathrm{Log}_J(z)((z - U)^{-1} - (z - I)^{-1})\,dz \in \mathfrak{S}_1$ is Lipschitz in $\mathfrak{S}_1$-norm on $\{U : \sigma(U) \subset K_J,\; U - I \in \mathfrak{S}_1\}$. Therefore $F(\lambda, r) := \mathrm{Tr}(L_J(S^{(r)}(\sqrt{\lambda}))) = \sum_{m=1}^\infty a_m(r, \sqrt{\lambda})/(2\pi)$ converges absolutely, is jointly continuous on $J^2 \times [0, \infty]$ with $F(\lambda, \infty) = 0$, satisfies $\det S^{(r)}(\sqrt{\lambda}) = e^{-2\pi i F(\lambda, r)}$, and equals $\sum_{m=1}^\infty \{-\theta_m(\sqrt{\lambda})/(2\pi)\}$ at $r = 0$.

**Step 3 (Resolvent-power $\mathfrak{S}_1$-continuity and $L^1(J^2)$-continuity of $\xi$ via [Yaf07]).**
Fix an integer $m > d + 2$. With $K_+(z) := R_0(z)\gamma^*\Lambda^{1/2}$, $K_-(z) := \Lambda^{1/2}\gamma R_0(z)$, and $M_r(z) := \Lambda^{1/2}(\mathcal{V}(z) + r I)\Lambda^{1/2}$, Krein's resolvent formula $R_r(z) - R_0(z) = -K_+(z) M_r(z)^{-1} K_-(z)$ differentiated $(m-1)$ times at $z = -1$ expresses $T_r - T_\infty := -(H^{(r)} + 1)^{-m} + (H_0 + 1)^{-m}$ as a finite sum of words of total boundary order $-2m < -(d-1)$ in $A_r^{-1}$ and compact factors in Schatten classes whose reciprocal exponents sum to $1$. By Schatten-Hölder and strong continuity of $A_r^{-1}$ on $[0, \infty]$, $r \mapsto T_r - T_\infty$ is $\mathfrak{S}_1$-continuous on $[0, \infty]$ and vanishes at $r = \infty$. By Yafaev [Yaf07, Theorem 2.6 and Corollary 2.7], $\xi(\lambda; H^{(r)}, H_0)$ (normalized to $0$ on $(-\infty, 0)$) satisfies $\int_0^\infty |\xi(\lambda; H^{(r)}, H_0)|(\lambda + 1)^{-m-1}\,d\lambda < \infty$, invariance $\xi(\lambda; H^{(r)}, H_0) = \xi(-(\lambda + 1)^{-m}; T_r, T_\infty)$ a.e., and
$$\mathrm{Tr}_{L^2(\mathbb{R}^d)}\big(R_r(z)^m - R_0(z)^m\big) = -m \int_0^\infty \xi(\lambda; H^{(r)}, H_0)\,(\lambda - z)^{-m-1}\,d\lambda \qquad (\mathrm{Im}\,z \neq 0).$$
Splitting $T_{r_1} - T_{r_2} = V_+ - V_-$ ($V_\pm \ge 0$, $\mathrm{Tr}(V_+) + \mathrm{Tr}(V_-) = \|T_{r_1} - T_{r_2}\|_{\mathfrak{S}_1}$) yields $m \int_0^\infty |\xi(\lambda; H^{(r_1)}, H_0) - \xi(\lambda; H^{(r_2)}, H_0)|(\lambda + 1)^{-m-1}\,d\lambda \le \|T_{r_1} - T_{r_2}\|_{\mathfrak{S}_1} \to 0$, proving $r \mapsto \xi(\cdot; H^{(r)}, H_0)$ is continuous from $[0, \infty]$ into $L^1(J^2)$.

**Step 4 (Smoothness of $\xi^{(m)}$ on $\mathrm{int}(J^2)$ and vanishing of the integer ambiguity).**
For fixed $r \in [0, \infty)$ and $z \in \mathbb{C}_+$ with $\mathrm{Re}\,z \in J^2$, differentiating Krein's formula $(m-1)$ times before cycling the trace (never tracing $M_r^{-1} M_r'$ alone) and using $K_-^{(r')}(z) K_+^{(p)}(z) = \frac{p!\, r'!}{(p + r' + 1)!} M_r^{(p+r'+1)}(z)$ gives
$$\Phi_r(z) := \mathrm{Tr}_{L^2(\mathbb{R}^d)}\big(R_r(z)^m - R_0(z)^m\big) = -\frac{1}{(m-1)!}\,\mathrm{Tr}_{L^2(\partial\Omega)}\Big(\partial_z^{m-1}\big(M_r(z)^{-1} M_r'(z)\big)\Big).$$
Each summand in $\partial_z^{m-1}(M_r^{-1} M_r')$ has total boundary order $-2m < -(d-1)$ and continues smoothly across $J^2 + i0$ into $\mathfrak{S}_1$ by Step 1 invertibility of $M_r(\lambda + i0)$, so $\Phi_r(\lambda + i0) \in C^\infty(J^2)$. Fixing $\eta \in C_c^\infty((0, \infty))$ equal to $1$ on a neighborhood $U$ of $J^2$ and splitting $\xi = \eta\xi + (1 - \eta)\xi$ inside [Yaf07, Corollary 2.7] makes the $(1 - \eta)\xi$ integral holomorphic across $U$ with real boundary values on $\mathbb{R} \cap U$, while $\partial_z^m((t - z)^{-1}) = m!(t - z)^{-m-1}$ yields $-\frac{\pi}{(m-1)!}\xi^{(m)}(\lambda; H^{(r)}, H_0) = \mathrm{Im}\,\Phi_r(\lambda + i0) \in C^\infty(\mathrm{int}(J^2))$ in $\mathcal{D}'(\mathrm{int}(J^2))$. Integrating $m$ times gives a $C^\infty$ representative of $\xi(\cdot; H^{(r)}, H_0)$ on $\mathrm{int}(J^2)$. Because $\det S^{(r)}(\sqrt{\lambda}) = e^{-2\pi i \xi} = e^{-2\pi i F}$ a.e., $n(\lambda, r) := \xi(\lambda; H^{(r)}, H_0) - F(\lambda, r) \in \mathbb{Z}$ is constant on $\mathrm{int}(J^2)$ ($n(\lambda, r) \equiv n_J(r)$), and $L^1(J^2)$-continuity of $\xi$ with $C(J^2)$-continuity of $F$ makes $r \mapsto n_J(r) \in \mathbb{Z}$ continuous on $[0, \infty]$. Hence $n_J(r) \equiv n_J(\infty) = 0$; at $r = 0$, $\xi(\lambda; H_\infty, H_0) = F(\lambda, 0)$ on $\mathrm{int}(J^2)$.

**Step 5 (Zero extension, interior-trace subtraction, and pole cancellation at $\sigma(H_{\mathrm{int}}^D)$).**
Extending exterior test operators by $0$ on $L^2(\Omega)$ and subtracting $\mathrm{Tr}(e^{-t H_{\mathrm{int}}^D}) = -\int_0^\infty N_D(\Omega, \lambda)(-t e^{-t\lambda})\,d\lambda$ from $\mathrm{Tr}(e^{-t H_\infty} - e^{-t H_0})$ gives, by Laplace uniqueness, $s_{\mathrm{ext}}^D(\Omega, \lambda) = \xi(\lambda; H_\infty, H_0) + N_D(\Omega, \lambda)$ a.e. At any interior Dirichlet eigenvalue $\lambda_0 = k_0^2$ of multiplicity $\mu_0$, $K := \ker M_0(\lambda_0 + i0) = \ker M_0(\lambda_0 + i0)^*$ maps bijectively onto $\ker(H_{\mathrm{int}}^D - \lambda_0)$ via $u \mapsto R_0(\lambda_0 + i0)\gamma^*\Lambda^{1/2} u|_\Omega$, and $G_{\mathrm{int}} := P_K M_0'(\lambda_0 + i0) P_K$ is the positive definite Gram matrix of these eigenfunctions. Block elimination gives $M_0(z)^{-1} = (z - \lambda_0)^{-1} P_K G_{\mathrm{int}}^{-1} P_K + B(z)$ with $B(z)$ holomorphic near $\lambda_0$, so $\Phi_0(z) = \mu_0(\lambda_0 - z)^{-m} + H_0^{\mathrm{reg}}(z)$. Subtracting $\mathrm{Tr}_{L^2(\Omega)}((H_{\mathrm{int}}^D - z)^{-m})$ cancels the pole identically and proves that $s_{\mathrm{ext}}^D(\Omega, \lambda)$ extends smoothly across all $\lambda > 0$, taking the right-continuous representative $\xi(\lambda; H_\infty, H_0) := s_{\mathrm{ext}}^D(\Omega, \lambda) - N_D(\Omega, \lambda)$ everywhere. Combining with Step 4 completes the proof.

```{=latex}
\end{proof}
```

# Positive Rational Minorant and Algebraic Lower Floor {#sec.minorants}

We now construct our strictly non-negative degree-2 rational minorant $P_2^+$ (Lemma 1) and prove an exact algebraic 3-square lower floor for the classical degree-2 Vaaler minorant $P_2$ (Lemma 2).

```{=latex}
\begin{lemma}[Exact Rational Non-Negative Degree-2 Minorant $P_2^+$]\label{lem:p2plus}
```

*Define the 1-periodic degree-2 trigonometric polynomial*
$$P_2^+(x) := \big(1 - \cos(2\pi x)\big)\!\left(\frac{9}{25} + \frac{1}{8}\cos(2\pi x) - \frac{3}{25}\sin(2\pi x)\right).$$
*Then:*
1. *(Exact Fourier expansion and mean):* $P_2^+(x) = a_1^+(1 - \cos 2\pi x) + a_2^+(1 - \cos 4\pi x) - b_1^+ \sin 2\pi x - b_2^+ \sin 4\pi x$, *with exact rational coefficients $a_1^+ = \frac{47}{200}$, $a_2^+ = \frac{1}{16}$, $b_1^+ = \frac{3}{25}$, $b_2^+ = -\frac{3}{50}$, $P_2^+(0) = 0$, exact mean $\bar{P}_2^+ := \int_0^1 P_2^+(x)\, dx = a_1^+ + a_2^+ = \frac{119}{400} > \frac{1}{4}$, and $1 - 4\bar{P}_2^+ = -\frac{19}{100} < 0$.*
2. *(Strict pointwise non-negativity):* *$P_2^+(x) \ge 0$ for all $x \in \mathbb{R}$, with $P_2^+(x) = 0$ if and only if $x \in \mathbb{Z}$.*
3. *(Global sawtooth upper bound):* *$P_2^+(x) \le \{x\}$ for all $x \in \mathbb{R}$, with strict inequality $P_2^+(x) < \{x\}$ for all $x \notin \mathbb{Z}$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-p2plus
label: PROVED
certificate: results/verify_p2plus_and_vaaler.txt
-->

```{=latex}
\begin{proof}
```

Set $t := 2\pi x$ and $\alpha := \frac{9}{25}$, $\beta := \frac{1}{8}$, $\gamma := -\frac{3}{25}$, and write $f(t) := P_2^+(t/(2\pi)) = (1 - \cos t)(\alpha + \beta\cos t + \gamma\sin t)$.

*Proof of (1).* Using $\cos^2 t = \frac{1 + \cos 2t}{2}$ and $\sin t \cos t = \frac{\sin 2t}{2}$,
$$f(t) = (\alpha - \beta)(1 - \cos t) + \frac{\beta}{2}(1 - \cos 2t) - (-\gamma)\sin t - \frac{\gamma}{2}\sin 2t.$$
Substituting $\alpha = \frac{9}{25}$, $\beta = \frac{1}{8}$, $\gamma = -\frac{3}{25}$ gives $a_1^+ = \frac{47}{200}$, $a_2^+ = \frac{1}{16}$, $b_1^+ = \frac{3}{25}$, $b_2^+ = -\frac{3}{50}$, $P_2^+(0) = 0$, $\bar{P}_2^+ = \frac{119}{400}$, and $1 - 4\bar{P}_2^+ = -\frac{19}{100} < 0$.

*Proof of (2).* For every $t \in \mathbb{R}$, $1 - \cos t \ge 0$ (vanishing iff $t \in 2\pi\mathbb{Z}$), and by Cauchy-Schwarz (equivalently Lagrange's identity),
$$\left|\frac{1}{8}\cos t - \frac{3}{25}\sin t\right| \le \sqrt{\frac{1}{64} + \frac{9}{625}} = \sqrt{\frac{1201}{40000}} < \sqrt{\frac{1225}{40000}} = \frac{7}{40} < \frac{9}{25}.$$
Hence the second factor is at least $\frac{9}{25} - \frac{7}{40} = \frac{37}{200} > 0$ everywhere, so $f(t) \ge 0$ with equality iff $x \in \mathbb{Z}$.

*Proof of (3).* By 1-periodicity, it suffices to prove that
$$g(t) := \frac{t}{2\pi} - f(t) = \frac{t}{2\pi} - \frac{119}{400} + \frac{47}{200}\cos t + \frac{1}{16}\cos 2t + \frac{3}{25}\sin t - \frac{3}{50}\sin 2t$$
satisfies $g(t) > 0$ on $(0, 2\pi)$ (since $g(0) = 0$ and $\lim_{t \to 2\pi^-} g(t) = 1$). Differentiating three times yields
$$\begin{aligned}
g'(t) &= \frac{1}{2\pi} - \frac{47}{200}\sin t - \frac{1}{8}\sin 2t + \frac{3}{25}\cos t - \frac{3}{25}\cos 2t, \\
g''(t) &= -\frac{47}{200}\cos t - \frac{1}{4}\cos 2t - \frac{3}{25}\sin t + \frac{6}{25}\sin 2t, \\
g'''(t) &= \frac{47}{200}\sin t + \frac{1}{2}\sin 2t - \frac{3}{25}\cos t + \frac{12}{25}\cos 2t.
\end{aligned}$$
By the triangle inequality, $|g'''(t)| \le \frac{47}{200} + \frac{1}{2} + \frac{3}{25} + \frac{12}{25} = \frac{267}{200} < \frac{3}{2}$ for all $t \in \mathbb{R}$.

All eight exact special-angle sign and derivative inequalities below (including both $0 < g'(7\pi/6)$ and $g'(7\pi/6) \le 46/10000$, and $0 < g'(5\pi/12) \le 47/10000$) and the algebraic endpoint inequalities feeding both Mean Value Theorem steps are machine-checked over any ordered field in the accompanying Lean 4 development (using $3.14159 \le \pi \le 3.14160$ and exact algebraic defining equations for $\sqrt{2}, \sqrt{3}, \sqrt{5}, \sqrt{6}, \sqrt{10 \pm 2\sqrt{5}}$) and independently verified in exact rational interval arithmetic with zero floating-point reliance (Section 9 and Code and data); the Intermediate Value Theorem and Mean Value Theorem calculus steps assembling these endpoint inequalities are analytic below. Evaluating $g'$ at five elementary angles gives $g'(0) = \frac{1}{2\pi} > 0$, $g'(\frac{\pi}{3}) = \frac{1}{2\pi} + \frac{3}{25} - \frac{9\sqrt{3}}{50} < -0.0325 < 0$, $g'(\frac{2\pi}{3}) = \frac{1}{2\pi} - \frac{11\sqrt{3}}{200} > +0.0638 > 0$, $g'(\pi) = \frac{1}{2\pi} - \frac{6}{25} < -0.0808 < 0$, and $g'(\frac{4\pi}{3}) = \frac{1}{2\pi} + \frac{11\sqrt{3}}{200} > 0$. By the Intermediate Value Theorem, $g'$ has at least four distinct zeros $c_1 \in (0, \frac{\pi}{3})$, $c_2 \in (\frac{\pi}{3}, \frac{2\pi}{3})$, $c_3 \in (\frac{2\pi}{3}, \pi)$, and $c_4 \in (\pi, \frac{4\pi}{3})$. Because $e^{2it} g'(t)$ is a nonzero polynomial of degree $4$ in $z = e^{it}$, $g'$ has at most $4$ zeros in $[0, 2\pi)$ counted with multiplicity. Thus $c_1 < c_2 < c_3 < c_4$ are all zeros of $g'$ in $[0, 2\pi)$, all four are simple, and the only interior local minima of $g$ on $(0, 2\pi)$ are $c_2$ and $c_4$.

- *Positivity at $c_2$:* Evaluate at $t_0 := \frac{2\pi}{5}$ and $t_1 := \frac{5\pi}{12}$ ($t_1 - t_0 = \frac{\pi}{60} < 0.0524$). Using the exact surds at $t_0$ gives $g'(t_0) < -0.0036 < 0$. At $t_1 = \frac{5\pi}{12}$, exact surd evaluation yields $g(t_1) = -\frac{143}{1200} + \frac{71}{800}\sqrt{6} - \frac{23}{800}\sqrt{2} - \frac{1}{32}\sqrt{3} > 0.00342$, $g'(t_1) = \frac{1}{2\pi} - \frac{1}{16} - \frac{23}{800}\sqrt{6} - \frac{71}{800}\sqrt{2} + \frac{3}{50}\sqrt{3} \in (0.0045, 0.0047)$, and $g''(t_1) = \frac{3}{25} - \frac{71}{800}\sqrt{6} + \frac{23}{800}\sqrt{2} + \frac{1}{8}\sqrt{3} > 0.1597$. Since $g'(t_0) < 0 < g'(t_1)$, we have $c_2 \in (t_0, t_1)$. For every $t \in [t_0, t_1]$, $|g'''| < \frac{3}{2}$ implies $g''(t) \ge g''(t_1) - \frac{3}{2}(t_1 - t_0) > 0.1597 - \frac{3}{2}(0.0524) = 0.0811 > 0$. Hence $g'$ is strictly increasing on $[t_0, t_1]$, so $0 < g'(t) < g'(t_1) < 0.0047$ on $(c_2, t_1]$, and
  $$g(c_2) = g(t_1) - \int_{c_2}^{t_1} g'(t)\, dt > 0.00342 - 0.0047 \cdot 0.0524 = 0.00317372 > 0$$
  (and with the tighter exact rational enclosure verified in Section 9.2, $g(c_2) \ge 0.003197 > 0$).
- *Positivity at $c_4$:* At $t_2 := \frac{7\pi}{6}$ (using $\sqrt{3} \le 1.73206$), $g(t_2) = \frac{617}{2400} - \frac{59\sqrt{3}}{400} > 0.0016$, $g'(t_2) = \frac{1}{2\pi} + \frac{23}{400} - \frac{49\sqrt{3}}{400} \in (0.0044, 0.0046)$, and $g''(t_2) = \frac{19\sqrt{3}}{80} - \frac{13}{200} > 0.346$. On $[t_2 - \frac{1}{40}, t_2]$, $|g'''| < \frac{3}{2}$ gives $g''(t) > 0.346 - \frac{3}{80} = 0.3085 > \frac{3}{10}$. By the Mean Value Theorem, $g'(t_2 - \frac{1}{40}) \le g'(t_2) - \frac{3}{10}\cdot\frac{1}{40} < 0.0046 - 0.0075 = -0.0029 < 0 < g'(t_2)$. Thus $c_4 \in (t_2 - \frac{1}{40}, t_2)$ and $0 < g'(t) < 0.0046$ on $(c_4, t_2]$, giving
  $$g(c_4) = g(t_2) - \int_{c_4}^{t_2} g'(t)\, dt > 0.0016 - 0.0046 \cdot \frac{1}{40} = 0.001485 > 0$$
  (and $g(c_4) \ge 0.001494 > 0$ in exact rational interval arithmetic).

Hence $g(t) > 0$ on $(0, 2\pi)$.

```{=latex}
\end{proof}
```

```{=latex}
\begin{lemma}[Exact Algebraic Lower Floor $P_2(x) > -1/14$ for Theorem 1(b)]\label{lem:p2floor}
```

*For the standard degree-2 Vaaler minorant [Vaa85, Theorem 18]*
$$P_2(x) = \frac{2}{9}(1 - \cos 2\pi x) + \frac{1}{9}(1 - \cos 4\pi x) - b_1 \sin 2\pi x - b_2 \sin 4\pi x, \qquad b_1 = \frac{1}{3\pi} + \frac{2}{9\sqrt{3}},\quad b_2 = \frac{1}{3\pi} - \frac{1}{9\sqrt{3}},$$
*one has $P_2(x) > -\frac{1}{14}$ for all $x \in \mathbb{R}$, so $m_2 := -\min_{x \in [0, 1]} P_2(x) < \frac{1}{14}$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-p2floor
label: PROVED
certificate: results/verify_p2plus_and_vaaler.txt
-->

```{=latex}
\begin{proof}
```

Set $c := \cos(2\pi x)$, $s := \sin(2\pi x)$ ($c^2 + s^2 = 1$), so $P_2(x) = \frac{2}{9}(1 - c) + \frac{2}{9}(1 - c^2) - (b_1 + 2 b_2 c)\, s$. Let $b_{1,0} := \frac{293}{1250}$ and $b_{2,0} := \frac{21}{500}$ (so $2 b_{2,0} = \frac{21}{250}$), and define $P_2^{\mathrm{rat}}(c, s) := \frac{2}{9}(1 - c) + \frac{2}{9}(1 - c^2) - (b_{1,0} + 2 b_{2,0} c) s$. Adding $0 = \frac{9}{25}(c^2 + s^2 - 1)$ and completing the square in $s$ and $c$ yields the exact identity on $c^2 + s^2 = 1$ (machine-checked in Lean 4; Section 9.1):
$$P_2^{\mathrm{rat}}(c, s) + \frac{1}{14} - \frac{1}{5000} = \frac{9}{25}\left(s - \frac{7}{60} c - \frac{293}{900}\right)^2 + \frac{11959}{90000}\left(c - \frac{56153}{59795}\right)^2 + \frac{1257619}{3767085000} > 0.$$
Hence $P_2^{\mathrm{rat}}(c, s) > -\frac{1}{14} + \frac{1}{5000}$ everywhere on $c^2 + s^2 = 1$. From $3.1415 \le \pi \le 3.1416$ and $1.7320 \le \sqrt{3} \le 1.7321$, we obtain $|b_1 - b_{1,0}| \le \frac{3}{10^5}$ and $|b_2 - b_{2,0}| \le \frac{6}{10^5}$. Since $|s| \le 1$ and $|cs| \le 1$, $|P_2(x) - P_2^{\mathrm{rat}}(c, s)| \le \frac{3}{10^5} + \frac{12}{10^5} = \frac{15}{10^5} < \frac{1}{5000}$, proving $P_2(x) > -\frac{1}{14}$ for all $x \in \mathbb{R}$.

```{=latex}
\end{proof}
```

The geometric relationship between $P_2^+$, $P_2$, and the sawtooth $\{x\}$, together with the strictly positive gap $g(t)$ certified in Lemma 1, is shown in Figure 1.

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig1_positive_minorant.pdf}
\caption{Degree-2 trigonometric minorants of the sawtooth $\{x\}$. (a) The classical Vaaler minorant $P_2(x)$ (dashed crimson, mean $1/3$) dips into a negative trough near $x = 0$ (coral shading, minimum $\approx -0.0707 > -1/14$ certified by Lemma 2), whereas the explicit rational minorant $P_2^+(x)$ (solid teal, mean $119/400 = 0.2975 > 1/4$) remains strictly non-negative everywhere on $[0, 1]$ while staying below $\{x\}$. (b) The gap $g(t) = t/(2\pi) - P_2^+(t/(2\pi))$ on $[0, 2\pi]$ with its two interior local minima $c_2$ ($g(c_2) \ge 0.003197$) and $c_4$ ($g(c_4) \ge 0.001494$) bracketed by the certified special-angle inequalities of Lemma 1.}
\end{figure}

As Figure 1 illustrates, sacrificing a small portion of the mean (from $1/3$ down to $119/400 = 0.2975$) eliminates the negative trough entirely, converting $Q_2^+(k)$ into a positive-semidefinite operator while retaining a strictly positive surplus $4\bar{P}_2^+ - 1 = 19/100 > 0$ over the exterior boundary term.

# Unconditional Exterior Scattering-Phase Asymptotics {#sec.scattering-phase}

Because the short-time wave-trace singularity is local on $\partial\Omega$, the two-term exterior Dirichlet scattering-phase asymptotic holds with the true boundary area $|\partial\Omega|$ for every smooth bounded exterior-nontrapping obstacle in every dimension $d \ge 2$ without convexity. We prove it directly in all $d \ge 2$ via compact torus comparison [Saf89], a $T$-independent local spectral-window bound, and dilation-commutator unsmoothing [DG14] (avoiding any differentiation of an asymptotic expansion or reliance on heat coefficients alone).

```{=latex}
\begin{theorem}[Unconditional Two-Term Exterior Scattering-Phase Asymptotic in All $d \ge 2$]\label{thm:phase}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ exterior-nontrapping domain with connected exterior $\Omega^c$. Then as $k \to \infty$,*
$$s_{\mathrm{ext}}^D(\Omega, k^2) = W_d(\Omega, k^2) + B_d(\Omega, k^2) + o(k^{d-1}).$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-phase
label: PROVED
-->

```{=latex}
\begin{proof}
```

Set $P_X := H_{\mathrm{ext}}^D$ on $\Omega^c$ and $P_Y := H_0$ on $\mathbb{R}^d$ (agreeing on the Euclidean end, extending by $0$ on $\Omega$), and write $\sigma(r) := s_{\mathrm{ext}}^D(\Omega, r^2)$ for $r > 0$. By Krein's trace formula (with our Krein sign convention),
$$\mathrm{Tr}_{\mathrm{rel}}\big(f(\sqrt{P_X}) - f(\sqrt{P_Y})\big) = \int_0^\infty f'(r)\,\sigma(r)\,dr.$$
For even Schwartz test functions, a smooth time cutoff supported in $[-L, L]$ gives diagonal cancellation of the cosine kernel outside the perturbation enlarged by $L$ by finite propagation speed; partitioning into unit patches and factoring through a local Sobolev space of order $> d$ via powers of $(1 + P)$ yields polynomial bounds in $1 + L$ times finitely many Schwartz seminorms, and summing a dyadic time partition establishes continuity of the relative spectral distribution $d\sigma$ on even Schwartz tests.

**Step 1 (Compact comparison on a fixed time window $T \ge 1$).**
Fix an even non-negative Schwartz function $\rho$ with $\int \rho = 1$, $\rho > 0$ on $[-1, 1]$, and $\mathrm{supp}\,\widehat{\rho} \subset (-1, 1)$, and set $\rho_T(s) := T\rho(Ts)$ for fixed $T \ge 1$. Close the Euclidean end on a flat torus $\mathbb{T}_L^d$ of side $L \gg \mathrm{diam}(\Omega) + 10T$, leaving $\Omega$ unchanged. No regular periodic billiard orbit of length $\le T$ can wrap around $\mathbb{T}_L^d$, while any non-wrapping periodic orbit lifts to $\Omega^c$; since $\Omega^c$ is non-trapping, the set of regular periodic orbits of length $\le T$ on $\mathbb{T}_L^d \setminus \overline{\Omega}$ (and on $\mathbb{T}_L^d$) has measure zero. Because the scalar Laplacian has simple reflection and the Dirichlet problem is a regular self-adjoint elliptic boundary problem, Safarov [Saf89, Theorem 1.2, (1.7), Section 5 (which dispenses with Condition 2), Propositions 2.3 and 2.4, and proof of (2.10)] applies on both compact spaces. Convolving both inequalities of [Saf89, (1.7)] with $\rho_T \ge 0$ (first with fixed shift $\varepsilon > 0$, then sending $\varepsilon \to 0$) annihilates every surviving periodic sawtooth term (whose primitive frequency exceeds $T$, with Fubini justified by the positive minimum period on a smooth compact billiard), yielding
$$(\rho_T * N_{\mathbb{T}_L^d \setminus \overline{\Omega}}^D)(k) = c_d\big(L^d - |\Omega|\big) k^d - \frac{c_{d-1}|\partial\Omega|}{4}\, k^{d-1} + o_T(k^{d-1}),$$
$$(\rho_T * N_{\mathbb{T}_L^d})(k) = c_d L^d k^d + o_T(k^{d-1}),$$
where $c_j := \omega_j/(2\pi)^j$. Forming the odd primitive of the even reflection of the spectral density difference ($Y - X$, counting zero modes with the jump at $0$), its cosine transform after differentiation agrees for $|t| < T$ with the compact difference by finite propagation speed, so their convolutions with $\rho_T$ agree identically (the integration constant vanishes by oddness). Positive-axis counts differ from odd extensions after smoothing only by rapidly small tails or a bounded constant, giving
$$(\rho_T * \sigma)(k) = W_d(\Omega, k^2) + B_d(\Omega, k^2) + o_T(k^{d-1}).$$

**Step 2 (Local window bound with constant independent of $T$).**
Fix a compact ball $K \supset \overline{\Omega}$ and real smooth $\chi, \psi$ with $\chi^2 + \psi^2 = 1$, $\chi = 1$ on $K$ and near $\partial\Omega$, and $\chi$ compactly supported independently of $T$. On the compact torus cap, apply [Saf89, (2.8)] to multiplication by $\psi$ at short times, and split $\psi^2$ microlocally into a good part avoiding the finite-time exceptional set of [Saf89, (2.9)] and a bad part of arbitrarily small principal phase volume $a_{\mathrm{bad}} > 0$ (composing $\psi$ with cosine and sine of a self-adjoint order-0 cutoff, constant near $\partial\Omega$). Because no short periodic orbit contributes, the good part agrees to $o_T(k^{d-1})$ with its short-time smoothing, while the bad part differs by at most $C_T a_{\mathrm{bad}} k^{d-1} + o_T(k^{d-1})$ as in the proof of [Saf89, (2.10)]; letting $a_{\mathrm{bad}} \to 0$ shows the $\psi^2$-weighted smoothed count has leading coefficient $c_d \int \psi^2$ and zero second term. Subtracting from the global smoothed count cancels the $T$-growing torus volume and yields a $\chi^2$-weighted smoothed count whose leading coefficient is independent of $T$. Transferring to open space by finite speed and dominating the local mass in $[k - 1/T, k + 1/T]$ by the smoothed increment between $k - 2/T$ and $k + 2/T$ gives
$$\limsup_{k \to \infty}\, k^{1-d}\,\mathrm{Tr}\big(\chi E_{\sqrt{P}}([k - 1/T, k + 1/T])\chi\big) \le \frac{C_\chi}{T}$$
for $P \in \{P_X, P_Y\}$, with $C_\chi$ independent of $T$.

**Step 3 (Unsmoothing via dilation commutator [DG14]).**
Let $A$ be a smooth first-order differential operator equal to $x \cdot \partial_x + d/2$ outside a ball enclosing $\overline{\Omega}$ and equal to $0$ on a neighborhood of $\overline{\Omega}$ (using the same transition in the flat annulus on both spaces), and set $C_P := P - \frac{1}{2}[P, A]$. Then $C_P$ has compactly supported coefficients and equals $P$ near $\partial\Omega$. For any even bandlimited Schwartz function $f$, truncating $A$ far beyond the propagation range, comparing on a large torus (where $\langle [P, A] u_j, u_j \rangle = 0$ for each eigenfunction $u_j$ since the truncated $A$ vanishes near $\partial\Omega$), and cancelling distant terms by finite speed yields
$$\mathrm{Tr}_{\mathrm{rel}}\big(P_X f(\sqrt{P_X}) - P_Y f(\sqrt{P_Y})\big) = \mathrm{Tr}\big(C_X f(\sqrt{P_X})\big) - \mathrm{Tr}\big(C_Y f(\sqrt{P_Y})\big),$$
which extends to all even Schwartz $f$ by continuity. Away from zero, the signed measure $r^2 d\sigma$ is therefore the difference of localized weighted spectral measures in order $Y - X$ (without requiring positivity of $d\sigma$). For any interval $I \subset [k - 1, k + 1]$ ($k > 2$), interior elliptic estimates on $P u = r^2 u$ give $\|C_P u\| \le C(1 + r^2)\|\tilde\chi u\|$ for an enlarged fixed compact cutoff $\tilde\chi$; factoring the localized projector into Hilbert-Schmidt factors and applying Cauchy-Schwarz over disjoint partitions of $I$ bounds the total variation of each weighted measure on $I$ by $C k^2 \mathrm{Tr}(\tilde\chi E_{\sqrt{P}}(I)\tilde\chi)$. Dividing by $r^2$ transfers Step 2 to the total variation of $\sigma$ itself: $\limsup_{k\to\infty} k^{1-d} |d\sigma|([k - 1/T, k + 1/T]) \le C_1/T$ (and polynomial growth at $T = 1$). Telescoping $|\sigma(k) - \sigma(k - s/T)|$ in at most $1 + |s|$ windows of width $1/T$ and integrating against $\rho(s)$ (using domination from the $T = 1$ bound and rapid decay of $\rho$) gives
$$\limsup_{k \to \infty}\, k^{1-d}\,\big|\sigma(k) - (\rho_T * \sigma)(k)\big| \le \frac{C'}{T}$$
with $C'$ independent of $T$. Combining with Step 1 and sending $T \to \infty$ proves $\sigma(k) = W_d(\Omega, k^2) + B_d(\Omega, k^2) + o(k^{d-1})$ unconditionally in every dimension $d \ge 2$.

```{=latex}
\end{proof}
```

For supporting literature context, Table 1 records the classical exterior Dirichlet scattering-phase references and sign-convention reconciliation across odd and even dimensions.

| Dim. | Primary Sources | Asymptotic Statement | Sign Reconciliation |
|----------|----------------------|----------------------------------|------------------------|
| $d \ge 3$ | Petkov-Popov [PP82, Thm. 1]; Melrose [Mel88] | $s_+ = W_d + B_d + O(k^{d-2})$ (smooth exterior-nontrapping) | [PP82] uses $e^{-2\pi i s_+} = \det S_+$, giving $s_{\mathrm{ext}}^D = s_+$ |
| All $d \ge 2$ | Robert [Rob94, Rob96]; Christiansen [Chr98]; McGillivray [McG13]; Strohmaier-Waters [SW20]; GMWZ [GMWZ24] | $\sigma = -W_d - B_d + o(k^{d-1})$ with $\sigma(0) = 0$ | [GMWZ24] uses $\sigma = \frac{1}{2\pi i}\log\det S$, so $s_{\mathrm{ext}}^D = -\sigma$ |

: Primary literature sources and sign-convention reconciliation for the two-term exterior Dirichlet scattering-phase asymptotic (Theorem 4).

Both sign conventions in Table 1 agree on the positive boundary coefficient $+B_d(\Omega, k^2)$ in $s_{\mathrm{ext}}^D(\Omega, k^2) = W_d(\Omega, k^2) + B_d(\Omega, k^2) + o(k^{d-1})$ across all dimensions $d \ge 2$.

# Positive-Operator Coherent-State Lower Bound {#sec.positive-operator}

For every $k > 0$, define the self-adjoint operator $Q_2^+(k)$ on $L^2(S^{d-1})$ by
$$Q_2^+(k) := \sum_{p=1}^2 a_p^+\left(I - \frac{S(k)^p + (S(k)^*)^p}{2}\right) + \sum_{p=1}^2 b_p^+\,\frac{S(k)^p - (S(k)^*)^p}{2i},$$
where $a_1^+ = \frac{47}{200}$, $a_2^+ = \frac{1}{16}$, $b_1^+ = \frac{3}{25}$, $b_2^+ = -\frac{3}{50}$. Fix a smooth cutoff $\chi \in C_c^\infty([0, \infty); [0, 1])$ supported in $[0, 1/2]$ with $\chi \equiv 1$ on $[0, 1/4]$. For each $z = (\omega_0, \eta_0) \in T^* S^{d-1}$ and $k \ge 16$, define the exactly $L^2$-normalized rotational-cap Gaussian coherent state on $S^{d-1}$:
$$\phi_z(\omega; k) = \phi_{\omega_0, \eta_0}(\omega; k) := b_k(\omega; \omega_0)\, e^{-i k \eta_0 \cdot \omega}, \qquad b_k(\omega; \omega_0) := \widetilde{A}_k\, \chi\big(k^{1/4}|\omega - \omega_0|\big)\, e^{-\frac{k}{2}|\omega - \omega_0|^2},$$
where the scalar normalization constant $\widetilde{A}_k = (k/\pi)^{(d-1)/4}(1 + O(k^{-1})) > 0$ (independent of $\omega_0$ by $O(d)$-invariance) is chosen so that $\|\phi_z(\cdot; k)\|_{L^2(S^{d-1})} = \|b_k(\cdot; \omega_0)\|_{L^2(S^{d-1})} = 1$ identically (note $-k\eta_0\cdot\omega = -k\eta_0\cdot(\omega - \omega_0)$ since $\eta_0 \cdot \omega_0 = 0$).

```{=latex}
\begin{lemma}[Positive-Operator Coherent-State Lower Bound and Exact Frame Bound on $S^{d-1}$]\label{lem:frame}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ domain with connected exterior $\Omega^c$. Then:*
1. *(Trace-class positivity and all-$k$ duality bound): For every $k > 0$ (including interior Dirichlet eigenvalues $k^2 \in \sigma(H_{\mathrm{int}}^D)$), $Q_2^+(k) \in \mathfrak{S}_1(L^2(S^{d-1}))$ is self-adjoint and positive semidefinite ($Q_2^+(k) \ge 0$), and $N_D(\Omega, k^2) \le s_{\mathrm{ext}}^D(\Omega, k^2) - \mathrm{Tr}(Q_2^+(k))$.*
2. *(Exact $O(d)$-invariant unit-packet frame operator and trace formula): For $k \ge 16$, with $I_k := \int_{S^{d-1}} |b_k(\omega; \omega_0)|^2 / |\omega \cdot \omega_0|\, d\omega_0 = 1 + O(k^{-1})$ (independent of $\omega$) and $c_k := (k/(2\pi))^{d-1}/I_k = (k/(2\pi))^{d-1}(1 + O(k^{-1}))$, the global frame operator satisfies $A_{T^* S^{d-1}} := c_k \int_{T^* S^{d-1}} |\phi_z\rangle\langle \phi_z|\, dz = I$. Consequently, for every measurable subset $K \subset T^* S^{d-1}$, $0 \le A_K := c_k \int_K |\phi_z\rangle\langle \phi_z|\, dz \le I$, and for every $T \in \mathfrak{S}_1(L^2(S^{d-1}))$, $\mathrm{Tr}(T) = c_k \int_{T^* S^{d-1}} \langle \phi_z, T \phi_z \rangle_{L^2(S^{d-1})}\, dz$.*
3. *(One-line subset drop with zero error): For every measurable subset $K \subset T^* S^{d-1}$ and every $k \ge 16$,*
   $$\mathrm{Tr}\big(Q_2^+(k)\big) \ge c_k \int_K \langle \phi_z,\, Q_2^+(k) \phi_z \rangle_{L^2(S^{d-1})}\, dz,$$
   *where under $\langle u, v \rangle_{L^2} = \int \overline{u} v$ the integrand expands explicitly as*
   $$\begin{aligned}
   \langle \phi_z,\, Q_2^+(k) \phi_z \rangle &= \frac{119}{400} - a_1^+ \mathrm{Re}\langle \phi_z, S(k)\phi_z \rangle + b_1^+ \mathrm{Im}\langle \phi_z, S(k)\phi_z \rangle \\
   &\quad - a_2^+ \mathrm{Re}\langle \phi_z, S(k)^2\phi_z \rangle + b_2^+ \mathrm{Im}\langle \phi_z, S(k)^2\phi_z \rangle.
   \end{aligned}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-frame
label: PROVED
-->

```{=latex}
\begin{proof}
```

*(1)* Since $S(k) - I \in \mathfrak{S}_1(L^2(S^{d-1}))$, all four differences $I - S$, $I - S^*$, $I - S^2$, and $I - (S^*)^2$ lie in $\mathfrak{S}_1$, so $Q_2^+(k) \in \mathfrak{S}_1$ is self-adjoint and depends continuously on $k > 0$ in $\mathfrak{S}_1$-norm. Diagonalizing $S(k)$ in an orthonormal eigenbasis $\{e_m\}_{m=1}^\infty$ with $S(k) e_m = e^{i\theta_m(k)} e_m$ ($\theta_m \in (-2\pi, 0]$), setting $x_m := -\theta_m(k)/(2\pi)$ gives $Q_2^+(k) e_m = P_2^+(x_m) e_m \ge 0$ by Lemma 1(2), so $Q_2^+(k) \ge 0$. For $k^2 \notin \sigma(H_{\mathrm{int}}^D)$, Lemma 1(3) and Theorem 3 yield $\mathrm{Tr}(Q_2^+(k)) = \sum_m P_2^+(x_m) \le \sum_m \{x_m\} = s_{\mathrm{ext}}^D(\Omega, k^2) - N_D(\Omega, k^2)$. Taking $k_n \downarrow k_0$ with $k_n^2 \notin \sigma(H_{\mathrm{int}}^D)$ extends the inequality to all $k_0 > 0$ by right-continuity of $N_D$, smoothness of $s_{\mathrm{ext}}^D$ (Theorem 3, Step 5), and $\mathfrak{S}_1$-continuity of $Q_2^+$ (without asserting continuity of the fractional-phase sum across interior eigenvalues).

*(2)* On $\mathrm{supp}\,b_k(\cdot; \omega_0)$ ($k \ge 16$), $|\omega - \omega_0| \le \frac{1}{2} k^{-1/4} \le \frac{1}{4}$, so $\omega \cdot \omega_0 \ge \frac{31}{32} > 0$, and orthogonal projection $x' = \pi_{\omega_0^\perp}(\omega')$ has Jacobian $d\omega' = dx'/(\omega' \cdot \omega_0)$. For any $f \in C^\infty(S^{d-1})$, Fourier inversion in $\eta_0 \in \omega_0^\perp$ gives
$$\int_{\omega_0^\perp} \phi_{\omega_0, \eta_0}(\omega)\, \langle \phi_{\omega_0, \eta_0}, f \rangle_{L^2(S^{d-1})}\, d\eta_0 = \left(\frac{2\pi}{k}\right)^{d-1} \frac{|b_k(\omega; \omega_0)|^2}{|\omega \cdot \omega_0|}\, f(\omega).$$
Integrating over $\omega_0 \in S^{d-1}$, $O(d)$-invariance makes $I_k := \int_{S^{d-1}} |b_k(\omega; \omega_0)|^2/|\omega \cdot \omega_0|\, d\omega_0 = 1 + O(k^{-1})$ strictly independent of $\omega$ (as $|\omega \cdot \omega_0|^{-1} = 1 + \frac{1}{2}|\omega - \omega_0|^2 + O(|\omega - \omega_0|^4)$ and $\|b_k\|_{L^2}^2 = 1$). Setting $c_k := (k/(2\pi))^{d-1}/I_k$ yields $A_{T^* S^{d-1}} = I$ identically, hence $0 \le A_K \le I$ for every measurable $K \subset T^* S^{d-1}$, and Fubini-Tonelli via singular-value decomposition yields $\mathrm{Tr}(T) = c_k \int_{T^* S^{d-1}} \langle \phi_z, T \phi_z \rangle\, dz$.

*(3)* Because $Q_2^+(k) \ge 0$, $\langle \phi_z, Q_2^+(k)\phi_z \rangle \ge 0$ everywhere, so dropping $T^* S^{d-1} \setminus K$ loses nothing. Antilinearity in the first slot and $\|\phi_z\|_{L^2} = 1$ give the displayed expansion.

```{=latex}
\end{proof}
```

# Total-Field Propagation and Outgoing Extraction {#sec.gaussian-beams}

Lemma 4 removes both the strictly convex Kirchhoff parametrix of [MT85, GRI19] and any reflected-beam-only construction (which cannot by itself cancel the forward shadow continuation). Instead, we propagate the **total** outgoing exterior solution via Vasy's propagation of singularities [Vas08, Definition 1.1(iii), Theorems 8.1 and 8.5] (Melrose-Sjöstrand generalized broken bicharacteristics at a smooth face; no strict curvature, finite-type assumption, or sharp resolvent rate is required) and extract the total outgoing field directly by a plane semiclassical Fourier transform.

```{=latex}
\begin{lemma}[Unconditional Microlocal Propagation, Total-Field Outgoing Extraction, and Missing-Line Decay]\label{lem:beams}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ exterior-nontrapping domain with connected exterior $\Omega^c$.*
1. *(Openness and smoothness): The sets $\mathcal{I}_1$ and $\mathcal{G}_2 = (\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)) \setminus \Gamma_{\mathrm{back}}$ are open in $T^* S^{d-1}$, and $\kappa: \mathcal{I}_1 \to T^* S^{d-1}$ is $C^\infty$.*
2. *(Pointwise microlocal localization of $S(k)\phi_z$ on transverse rays): For every $z_0 \in \mathcal{I}_1$ and every open neighborhood $U \subset T^* S^{d-1}$ of $\kappa(z_0)$ (and more generally for any polynomially smooth $L^2$-normalized family microlocalized at $z_0$), the outgoing wave packet $S(k)\phi_{z_0}$ has $L^2$-norm $O_{z_0, U}(k^{-\infty})$ outside $U$ (i.e. $\|A S(k)\phi_{z_0}\|_{L^2(S^{d-1})} = O_{z_0, A}(k^{-\infty})$ for every $k$-pseudodifferential cutoff $A$ on $S^{d-1}$ whose microsupport is disjoint from $\kappa(z_0)$).*
3. *(Pointwise vanishing of diagonal matrix elements on $\mathcal{G}_2$): For every $z \in \mathcal{G}_2$, $\lim_{k \to \infty} \langle \phi_z, S(k)\phi_z \rangle = 0$ and $\lim_{k \to \infty} \langle \phi_z, S(k)^2\phi_z \rangle = 0$, and consequently $\lim_{k \to \infty} \langle \phi_z, Q_2^+(k)\phi_z \rangle = \frac{119}{400}$.*
4. *(Finite $p$-step iteration on smooth convex domains): If $\Omega$ is smooth and convex (so $\mathcal{I}_1 = \mathcal{I}$ and $\kappa(\mathcal{I}) = \mathcal{I}$), then for every fixed integer $p \ge 1$ and every $z \in \mathcal{I} \setminus \bigcup_{j=1}^p \mathcal{P}'_j$, $\lim_{k \to \infty} \langle \phi_z, S(k)^p \phi_z \rangle = 0$.*
5. *(Missing-line and large-offset rapid decay): Fix $R > \max_{y \in \overline{\Omega}} |y|$ so $\overline{\Omega} \subset B_R$. For every integer $N \ge 1$, $\|(S(k) - I)\phi_z\|_{L^2(S^{d-1})} \le C_{N, \Omega} k^{-N} (1 + |\eta_0|)^{-N}$ for all $z = (\omega_0, \eta_0)$ with $|\eta_0| > 2R + 2$ and $k \ge 16$; and for every bounded missing ray $z \in T^* S^{d-1} \setminus \overline{\mathcal{I}}$, $\|(S(k) - I)\phi_z\|_{L^2(S^{d-1})} = O_z(k^{-\infty})$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-beams
label: PROVED
-->

```{=latex}
\begin{proof}
```

*Step 1 (Openness of $\mathcal{I}_1$ and $\mathcal{G}_2$, smoothness of $\kappa$).* Fix $z_0 = (\omega_0, \eta_0) \in \mathcal{I}_1$ with first impact point $y_0 = y_-(z_0) = \eta_0 + t_0\omega_0 \in \partial\Omega$ and $\omega_0 \cdot \nu(y_0) < 0$. By the Implicit Function Theorem applied to a local boundary-defining function near $y_0$, there is a neighborhood $U_0$ of $z_0$ and a unique smooth map $z \mapsto (t(z), y(z)) \in \mathbb{R} \times \partial\Omega$ with $y(z) = \eta + t(z)\omega$, $t(z_0) = t_0$, $y(z_0) = y_0$, and $\omega \cdot \nu(y(z)) < 0$ on $U_0$. Pick $\delta > 0$ so the local segments $\{y_0 + s\omega_0 : -\delta \le s < 0\}$ and $\{y_0 + s\omega'_0 : 0 < s \le \delta\}$ stay in $\Omega^c$. Because $z_0 \in \mathcal{I}_1$ has no earlier grazing contact on $\{t < t_0\}$ and no later re-hit on $\{s > 0\}$, the closed half-rays $\{y_0 + s\omega_0 : s \le -\delta\}$ and $\{y_0 + s\omega'_0 : s \ge \delta\}$ lie at strictly positive distance from compact $\overline{\Omega}$. Shrinking $U_0$ keeps both half-rays strictly disjoint from $\overline{\Omega}$ while preserving transversality near $y_0$, so $U_0 \subset \mathcal{I}_1$ and $\kappa: \mathcal{I}_1 \to T^* S^{d-1}$ is $C^\infty$. Since $\Gamma_{\mathrm{back}}$ is compact, $\mathcal{G}_2 = (\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)) \setminus \Gamma_{\mathrm{back}}$ is open.

*Step 2 (Total outgoing solution and annular free representation).* Set $h := 1/k$ and normalize the incoming free Herglotz wave by $H_h f(x) := \int_{S^{d-1}} e^{i x \cdot \omega / h} f(\omega)\, d\omega$, with angular scattering $S(k)$ normalized to be the identity on free space. For $f \in L^2(S^{d-1})$, let $u$ be the unique total solution of $(-h^2\Delta - 1) u = 0$ in $\Omega^c$ with homogeneous Dirichlet data $u|_{\partial\Omega} = 0$ and $u - H_h f$ outgoing at infinity (existence follows from the Fredholm exterior problem obtained by cutting on a sphere with the outgoing free Dirichlet-to-Neumann map, whose negative has positive elliptic principal symbol, and uniqueness follows by imaginary flux, Rellich's theorem, and unique continuation). Fix a smooth cutoff $\theta \in C^\infty(\mathbb{R}^d)$ equal to $0$ on a ball enclosing $\overline{\Omega}$ and $1$ outside a larger ball. Applying $(-h^2\Delta - 1)$ and outgoing uniqueness yields
$$\theta u = H_h f + R_{0,h}^+\big([-h^2\Delta, \theta]\, u\big) \qquad \text{on } \mathbb{R}^d,$$
where $R_{0,h}^+ := (-h^2\Delta - 1 - i0)^{-1}$. Thus the scattered part is generated by compact annular data supported in $\mathrm{supp}(\nabla\theta)$. Off that annulus, the outgoing free kernel is a classical symbol times $e^{i|x-y|/h}$ by the Hankel formula, so at larger radii it carries no inward wavefront for polynomially bounded sources; on bounded sets, it has polynomial operator bounds by the integrable small-argument singularity (logarithmic in $d = 2$) and large-argument Hankel bounds.

*Step 3 (Lacunary wave lift to Vasy propagation [Vas08] and polynomial local bounds).* Let $\{u_h\}$ be a polynomially locally bounded family solving $(-h^2\Delta - 1) u_h = O(h^\infty)$ smoothly in $\Omega^c$ with $u_h|_{\partial\Omega} = 0$. Any failure of rapid microlocal decay along a sequence persists along a lacunary subsequence $k_{j+1} > 4 k_j$ ($h_j = 1/k_j$). Form the single spacetime wave
$$U(t, x) := \sum_{j=1}^\infty k_j^{-M} e^{-i k_j t}\, u_{1/k_j}(x),$$
choosing $M$ large enough (via local elliptic regularity) for local $H^1$ convergence. Then $(\partial_t^2 - \Delta) U \in C^\infty$ and $U|_{\partial\Omega} = 0$ termwise. On a bounded time interval, localizing time by a smooth function of nonzero integral and taking the time Fourier transform near $\tau = -k_j$ isolates the $j$-th term modulo $O(k_j^{-\infty})$ by Schwartz decay and lacunarity, lifting any spatial symbol $b(x, hD)$ to $b(x, D/|\tau|)$ in that cone (using boundary tangential and scaled normal b-variables at $\partial\Omega$). Conversely, rapid spatial decay in a slightly larger cone yields absence of the lifted wavefront by the same Fourier estimate (splitting $|\tau + k_j|$ at a small fixed multiple of $k_j$). If the lifted wavefront is empty everywhere, then all time derivatives of $U$ are locally $H^1$, giving rapid local norm decay by extraction. Hence Vasy's propagation theorem [Vas08, Theorems 8.1 and 8.5] propagates any failure of rapid decay backward along a complete generalized broken bicharacteristic to the incoming end.

This immediately yields the polynomial local bound needed here by contradiction: for unit incoming data $f_h$ ($\|f_h\|_{L^2(S^{d-1})} = 1$), if $\|u_h\|_{L^2(B)}$ on a ball $B$ containing $\mathrm{supp}(\nabla\theta)$ with room to spare grew faster than every power of $k = 1/h$ along a sequence, dividing by $\|u_h\|_{L^2(B)}$ would yield a normalized solution with a common polynomial local bound on every larger ball (by Step 2 and interior elliptic estimates) and $O(h^\infty)$ incoming data. Its lifted wave $U$ would have empty incoming wavefront, hence empty wavefront everywhere by exterior non-trapping and [Vas08, Theorems 8.1 and 8.5], contradicting unit $L^2(B)$ norm. The identical contradiction proof applies to outgoing solutions of $(-h^2\Delta - 1) w_h = F_h$ with compact smooth forcing bounded polynomially in every fixed Sobolev order (putting $\theta = 0$ on $\mathrm{supp}\,F_h$); in particular, $O(h^\infty)$ compact smooth forcing produces $O(h^\infty)$ local solutions and (via Step 2) $O(h^\infty)$ outgoing far-field amplitude.

*Step 4 (Total-field plane-transform outgoing extraction and proof of Part (2)).* For $z_0 = (\omega_0, \eta_0) \in \mathcal{I}_1$, the unit packet $\phi_{z_0}(\omega; k) = b_k(\omega; \omega_0) e^{-i \eta_0 \cdot \omega / h}$ has angular covector $-\eta_0$, so $H_h\phi_{z_0}$ has semiclassical wavefront solely along the oriented line $L(z_0) = \{\eta_0 + t\omega_0\}$ by stationary phase. In the outer flat incoming annulus, the scattered term $R_{0,h}^+([-h^2\Delta, \theta] u)$ has no inward wavefront (Step 2). By Step 3, every wavefront point of the total solution $u$ propagates backward to the incoming end along generalized broken bicharacteristics. Because $z_0 \in \mathcal{I}_1$ has a unique strictly transverse first hit at $y_-(z_0)$ and no re-hit along the reflected ray, the incoming ray has a unique continuation through that hit (tangential momentum preserved, normal momentum reversed), so the only possible outgoing wavefront of $u$ is the outgoing line $L(\kappa(z_0))$. The identical propagation applies to any polynomially smooth family microlocalized at $z_0$.

To extract the total outgoing angular field without double-counting the incident continuation, choose a unit vector $e \in S^{d-1}$ and a plane $x = R e + y$ ($y \perp e$) beyond $\mathrm{supp}(\nabla\theta)$, and define the semiclassical Fourier transform in $y$: $\widehat{u}(R, p) := (2\pi h)^{-(d-1)} \int_{e^\perp} e^{-i y \cdot p / h} u(R e + y)\, dy$. For $|p| < 1$, put $q := \sqrt{1 - |p|^2} > 0$. On this plane,
$$\big(S(k) f\big)(p + q e) = q\, e^{-i R q / h}\,\tfrac{1}{2}\big(1 + h D_R / q\big)\,\widehat{u}(R, p), \qquad D_R := -i\partial_R.$$
Indeed, in $\theta u = H_h f + R_{0,h}^+([-h^2\Delta, \theta] u)$, the free field $H_h f$ contributes the two plane waves $f(p \pm q e) e^{\pm i R q / h}/q$ (whose negative root $e^{-i R q / h}$ is annihilated identically by $\frac{1}{2}(1 + h D_R/q)$), while the one-dimensional outgoing Green kernel of $R_{0,h}^+$ contributes solely the positive root $e^{+i R q / h}$ with coefficient equal to the scattered outgoing angular density divided by $q$ by stationary phase. Thus the plane formula extracts the **total** outgoing field $S(k) f$ directly, automatically cancelling the forward shadow continuation. Working in angular charts $q > c > 0$, we localize $y$ to a bounded set modulo $O(h^\infty \langle y \rangle^{-\infty})$: for the annular source $R_{0,h}^+([-h^2\Delta, \theta] u)$, at large $|y|$ the tangential gradient of $|x - y'|$ has norm approaching $1$ uniformly, strictly separated from $|p| \le \sqrt{1 - c^2}$, so repeated integration by parts yields integrable $O(h^N \langle y \rangle^{-N})$ tails after absorbing the polynomial bound of Step 3; for the free term $H_h f$, restricting angular support to neighborhoods of the two roots $p \pm q e$ by $y$-Fourier projection gives zero full transform outside and rapid compact-cutoff transform by separation, while non-stationary angular phase on the retained packet gives rapid decay outside a sufficiently large compact $y$-set (for iterates, first microlocalize the input to a compact covector neighborhood, using unitarity to discard $O(h^\infty)$ $L^2$ errors). On that compact $y$-set, the plane formula maps the positive-root outgoing line $L(\kappa(z_0))$ to angular covector minus its transverse offset (the negative root is annihilated for the free term and absent for the scattered term). Consequently, outside every phase-space neighborhood of $\kappa(z_0)$, the angular $L^2$ norm of $S(k)\phi_{z_0}$ is $O(h^\infty) = O(k^{-\infty})$, proving Part (2) (unitarity supplies $\|S(k)\phi_{z_0}\|_{L^2} = 1$, without needing any unsqueezed-Gaussian assertion).

*Step 5 (Time reversal, finite-$p$ iteration, and missing-line/large-offset decay: Parts (3), (4), (5)).*
Define the antiunitary time-reversal involution $(J f)(\omega) := \overline{f(-\omega)}$ on $L^2(S^{d-1})$. Conjugating the incoming and outgoing asymptotics yields exact time-reversal reciprocity $S(k)^* = J S(k) J$ for all $k > 0$, with $J\phi_{\omega, \eta} = \phi_{-\omega, \eta} = \phi_{\tau(z)}$ where $\tau(\omega, \eta) := (-\omega, \eta)$. For $z \in \mathcal{G}_2$:

- For $p = 1$, Lemma 5(a) gives $\kappa(z) \neq z$, so choosing disjoint $k$-pseudodifferential cutoffs around $z$ and $\kappa(z)$ yields $\langle \phi_z, S(k)\phi_z \rangle \to 0$ by Part (2).
- For $p = 2$, write $\langle \phi_z, S(k)^2\phi_z \rangle = \langle S(k)^*\phi_z, S(k)\phi_z \rangle = \langle J S(k)\phi_{\tau(z)}, S(k)\phi_z \rangle$ (alternatively, iterate Part (2) once by microlocalizing $S(k)\phi_z$ to a compact covector neighborhood of $\kappa(z)$ and discarding the $O(k^{-\infty})$ complement via unitarity of $S(k)$). Since $z \in \mathcal{G}_2 = (\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)) \setminus \Gamma_{\mathrm{back}}$, $\kappa^2(z) \neq z$ by Lemma 5(a), so the microlocal supports of $\phi_z$ and $S(k)^2\phi_z$ are strictly disjoint, giving $\langle \phi_z, S(k)^2\phi_z \rangle \to 0$ and $\langle \phi_z, Q_2^+(k)\phi_z \rangle \to \frac{119}{400}$.

For Part (4), when $\Omega$ is smooth and convex, $\kappa: \mathcal{I} \to \mathcal{I}$ is a global diffeomorphism, so iterating Part (2) $p$ times via microlocal cutoff to a compact neighborhood of $\kappa^m(z)$ and unitarity of $S(k)$ localizes $S(k)^p \phi_z$ to $\kappa^p(z)$ modulo $O(k^{-\infty})$ in $L^2(S^{d-1})$. Since $z \notin \mathcal{P}'_p$, $\kappa^p(z) \neq z$, giving $\langle \phi_z, S(k)^p \phi_z \rangle \to 0$.

For Part (5), fix $R > \max_{y \in \overline{\Omega}} |y|$ and take any $z = (\omega_0, \eta_0)$ with $|\eta_0| > 2R + 2$. Choose a smooth cutoff $\chi_0 \in C^\infty(\mathbb{R}^d)$ equal to $0$ on $B_{R + 1/2}$ (containing $\overline{\Omega}$) and $1$ outside $B_{R + 1}$, and set $\widetilde{u} := \chi_0 H_h \phi_z$. Then $\widetilde{u}$ vanishes identically near $\partial\Omega$ (satisfying homogeneous Dirichlet data identically) and solves $(-h^2\Delta - 1)\widetilde{u} = [-h^2\Delta, \chi_0] H_h\phi_z$. On $\{R + 1/2 \le |x| \le R + 1\} \times \mathrm{supp}\,b_k(\cdot; \omega_0)$ ($k \ge 16$), the tangential phase gradient satisfies $|\nabla_{S^{d-1}}((x - \eta_0)\cdot\omega)| = |\pi_{\omega^\perp}(x - \eta_0)| \ge \frac{1}{4}|\eta_0|$, so repeated angular integration by parts gains $(h^{1/2}/|\eta_0|)^M$ for every $M \ge 1$ (up to fixed powers of $k$). Multiplying the compact annular forcing by $\langle\eta_0\rangle^N$ and applying Step 3 by linearity proves $\|(S(k) - I)\phi_z\|_{L^2(S^{d-1})} \le C_{N, \Omega} k^{-N}(1 + |\eta_0|)^{-N}$ for every $N \ge 1$. For any individual bounded missing ray $z \in T^* S^{d-1} \setminus \overline{\mathcal{I}}$, $L(z)$ misses $\overline{\Omega}$ by $\delta_z > 0$; cutting $H_h\phi_z$ to $0$ on the $\delta_z/2$-neighborhood of $\overline{\Omega}$ leaves compact $O_z(k^{-\infty})$ forcing, and Step 3 yields $\|(S(k) - I)\phi_z\|_{L^2(S^{d-1})} = O_z(k^{-\infty})$.

```{=latex}
\end{proof}
```

# Measure-Zero Geometry, Star-Shaped Nontrapping, and Weak Convexity {#sec.geometry}

```{=latex}
\begin{lemma}[Measure Zero of $\Gamma_{\mathrm{back}}$ and $\Sigma_{\mathrm{glanc}}$, Star-Shaped Nontrapping, and Weak Convexity]\label{lem:geom}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ domain with connected exterior $\Omega^c$.*
*(a) For every $z \in \mathcal{I}_1$, $\kappa(z) \neq z$. For every $z \in \mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)$ with $\kappa^2(z) = z$, necessarily $z \in \Gamma_{\mathrm{back}}$. Moreover, without any curvature assumption, $\mathrm{Vol}_{2d-2}(\Gamma_{\mathrm{back}}) = 0$ and $\mathrm{Vol}_{2d-2}(\Sigma_{\mathrm{glanc}}) = 0$.*
*(b) If $\Omega$ is strictly star-shaped about $x_0 \in \Omega$, meaning $(x - x_0) \cdot \nu(x) \ge c_* > 0$ for all $x \in \partial\Omega$, then every Melrose-Sjöstrand generalized broken bicharacteristic in $\overline{\Omega^c}$ leaves $B_R(x_0) \cap \overline{\Omega^c}$ within time at most $2R$. In particular, $\Omega$ is strictly exterior-nontrapping in the generalized-geodesic sense. (The non-strict condition $(x - x_0)\cdot \nu(x) \ge 0$ already suffices off tangencies where $(x - x_0)\cdot\nu(x) = 0$; strict star-shapedness $c_* > 0$ is adopted for uniform simplicity.)*
*(c) If $\Omega$ is bounded, open, $C^\infty$, and convex (flat boundary faces allowed), then $\Omega$ is strictly star-shaped about every interior point, $\mathcal{I} = \mathcal{I}_1 = \mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)$, and $\rho_1(\Omega) = \rho(\Omega) = 1$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-geom
label: PROVED
-->

```{=latex}
\begin{proof}
```

*(a)* If $z = (\omega, \eta) \in \mathcal{I}_1$ with $y_1 := y_-(z)$, then $\omega \cdot \nu(y_1) < 0$, so $\omega' = \omega - 2(\omega \cdot \nu(y_1))\nu(y_1) \neq \omega$ and $\kappa(z) \neq z$. If $z \in \mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)$ satisfies $\kappa^2(z) = z$, set $z' = (\omega', \eta') := \kappa(z)$ and $y_2 := y_-(z')$. Since $y_1, y_2$ both lie on $L(z)$ and $L(z')$ with $\omega' \cdot \nu(y_1) > 0 > \omega' \cdot \nu(y_2)$, we have $y_1 \neq y_2$ and $y_1 - y_2 \parallel \omega'$, $y_1 - y_2 \parallel \omega$, forcing $\omega' = -\omega$ and hence $\omega = -\nu(y_1)$, $\eta = \pi_{\nu(y_1)^\perp}(y_1)$, so $z \in \Gamma_{\mathrm{back}}$. By an elementary dimension count, $\Gamma_{\mathrm{back}}$ is the smooth image of the $(d-1)$-dimensional manifold $\partial\Omega$ ($d - 1 < 2d - 2$ for $d \ge 2$) and $\Sigma_{\mathrm{glanc}}$ is the smooth image of the $(2d-3)$-dimensional unit tangent bundle $S(T\partial\Omega)$ ($2d - 3 < 2d - 2$), giving $\mathrm{Vol}_{2d-2}(\Gamma_{\mathrm{back}}) = \mathrm{Vol}_{2d-2}(\Sigma_{\mathrm{glanc}}) = 0$.

*(b)* Translate so $x_0 = 0$, so $x \cdot \nu(x) \ge c_* > 0$ on $\partial\Omega$. Let $\gamma(t) = (q(t), v(t))$ ($|v(t)| = 1$) be any generalized broken bicharacteristic in $\overline{\Omega^c}$ [MS78, MS82, Hor85, Vol. III, Definition 24.3.7; Vas08, Definition 1.1(iii)], set $M(t) := q(t) \cdot v(t)$, and let $b$ be the signed distance to $\partial\Omega$ ($b > 0$ in $\Omega^c$, $\nabla b = +\nu$ on $\partial\Omega$). In boundary normal coordinates on a collar of $\partial\Omega$, tangential coordinates and momenta obey Hamilton's equations also at glancing and are locally Lipschitz. The normal momentum $p = \dot b$ has bounded free derivative $F$, jumps from $-a_i$ to $+a_i$ at transverse reflections, and vanishes on the closed glancing set. On any compact collar interval, each outgoing jump requires waiting time at least $a_i / \sup|F|$ before the next contact (except possibly a final truncated interval), so the reflection jumps are summable; integrating on the open complement of the closed glancing set (using zero one-sided $p$ at glancing endpoints) yields $dp = F \mathbf{1}_{\mathrm{free}}\, dt + \sum 2 a_i \delta_{t_i}$ with no singular continuous part. At glancing, $F > 0$ is strictly diffractive and contact is isolated, so the distribution $dp - F\,dt$ is a non-negative measure supported on the contact set. Transforming back gives a non-negative outward conormal reaction measure on $\partial\Omega$, proving $dM \ge dt$ distributionally (including across accumulated contacts and infinite-order contact), whence $2R \ge M(t_2) - M(t_1) \ge t_2 - t_1$ while $q(t) \in B_R(0)$.

*(c)* Pick $x_0 \in \Omega$ with $B_r(x_0) \subset \Omega$. Supporting hyperplanes at every $x \in \partial\Omega$ satisfy $(x - x_0)\cdot \nu(x) \ge r > 0$, so $\Omega$ is strictly star-shaped. For every $z = (\omega, \eta) \in \mathcal{I}$, $L(z)$ meets the open convex set $\Omega$ at $y_{\mathrm{int}} = y_-(z) + t_0\omega$ ($t_0 > 0$), whence $t_0(\omega \cdot \nu(y_-(z))) = (y_{\mathrm{int}} - y_-(z))\cdot \nu(y_-(z)) < 0$, so $\omega \cdot \nu(y_-(z)) < 0$ strictly (even on flat faces), the reflected ray lies in the open exterior half-space $\subset \Omega^c$, and the backward reflected ray enters $\Omega$. Thus $\mathcal{I} = \mathcal{I}_1 = \mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)$, and Cauchy's surface area formula gives $\rho_1(\Omega) = \rho(\Omega) = 1$.

```{=latex}
\end{proof}
```

# Proofs of Theorems 1 and 2 {#sec.proofs}

## Proof of Theorem 1 and Corollaries 1 and 2 {#sec.proof-thm1}

```{=latex}
\begin{proof}[Proof of Theorem 1]
```

*(a) Positive-operator $P_2^+$ bound.* By Lemma 3(3) with $K = \mathcal{G}_2 = (\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)) \setminus \Gamma_{\mathrm{back}}$,
$$\mathrm{Tr}\big(Q_2^+(k)\big) \ge c_k \int_{\mathcal{G}_2} \langle \phi_z, Q_2^+(k)\phi_z \rangle\, dz.$$
Because $S(k)$ is unitary and $\|\phi_z\|_{L^2} = 1$, $0 \le \langle \phi_z, Q_2^+(k)\phi_z \rangle \le \|Q_2^+(k)\| \le 1$ on $\mathcal{G}_2$ (which has finite Liouville volume $\omega_{d-1}|\partial\Omega|\rho_1(\Omega)$ by Lemma 5(a)). By Lemma 4(3), $\langle \phi_z, Q_2^+(k)\phi_z \rangle \to \frac{119}{400}$ pointwise on $\mathcal{G}_2$. Lebesgue's Dominated Convergence Theorem, $c_k = (k/(2\pi))^{d-1}(1 + O(k^{-1}))$, and $(k/(2\pi))^{d-1}\omega_{d-1}|\partial\Omega| = 4 B_d(\Omega, k^2)$ yield $\liminf_{k\to\infty} \mathrm{Tr}(Q_2^+(k))/B_d(\Omega, k^2) \ge \frac{119}{100}\rho_1(\Omega)$. Combining with Lemma 3(1) and Theorem 4 gives
$$N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \left(\frac{119}{100}\,\rho_1(\Omega) - 1\right) B_d(\Omega, k^2) + o(k^{d-1}),$$
which forces $N_D(\Omega, k^2) < W_d(\Omega, k^2)$ for all $k \ge K_0(\Omega)$ whenever $\rho_1(\Omega) > \frac{100}{119}$.

*(b) Floor-controlled Vaaler $P_2$ bound and rational signed witness.* Let $Q_2(k) := P_2(-\Theta(k)/(2\pi)) \in \mathfrak{S}_1(L^2(S^{d-1}))$ (mean $\bar{P}_2 = \frac{1}{3}$, global floor $Q_2(k) \ge -m_2 I$ with $m_2 < \frac{1}{14}$ by Lemma 2). By Theorem 3, Vaaler [Vaa85, Theorem 18], and right limits at interior eigenvalues, $N_D \le s_{\mathrm{ext}}^D - \mathrm{Tr}(Q_2)$. Fix $R > \max_{y \in \overline{\Omega}} |y|$ and set $B_R := \{z = (\omega, \eta) \in T^* S^{d-1} : |\eta| \le 2R + 2\}$ (which contains $\overline{\mathcal{I}}$). Split $\mathrm{Tr}(Q_2(k)) = c_k \int_{T^* S^{d-1}} \langle \phi_z, Q_2(k)\phi_z \rangle\, dz$ into $\{|\eta| > 2R + 2\}$ and $B_R$:

1. On $\{|\eta| > 2R + 2\}$, telescoping $I - S(k)^p = (\sum_{j=0}^{p-1} S(k)^j)(I - S(k))$ and applying Lemma 4(5) with $N \ge d + 1$ gives $|\langle \phi_z, Q_2(k)\phi_z \rangle| \le C_{N,\Omega} k^{-N}(1 + |\eta|)^{-N}$, so $c_k \int_{|\eta| > 2R + 2} |\langle \phi_z, Q_2(k)\phi_z \rangle|\, dz = O(k^{-\infty})$.
2. On the compact set $B_R$, unitarity gives $|\langle \phi_z, Q_2(k)\phi_z \rangle| \le 1 + m_2$ everywhere, while $\partial\mathcal{I} \subset \Sigma_{\mathrm{glanc}}$ and $\Gamma_{\mathrm{back}}$ have measure zero (Lemma 5(a)). By Lemma 4(5), $\langle \phi_z, Q_2(k)\phi_z \rangle \to 0$ on $B_R \setminus \overline{\mathcal{I}}$; by Lemma 4(3), $\langle \phi_z, Q_2(k)\phi_z \rangle \to \frac{1}{3}$ on $\mathcal{G}_2$; and on $\mathcal{I} \setminus \mathcal{G}_2$, $\langle \phi_z, Q_2(k)\phi_z \rangle \ge -m_2$.

Applying Fatou's lemma (or Dominated Convergence on $B_R \setminus (\mathcal{I} \setminus \mathcal{G}_2)$) on $B_R$ yields $\liminf_{k\to\infty} \mathrm{Tr}(Q_2(k))/B_d(\Omega, k^2) \ge 4(\frac{1}{3}\rho_1(\Omega) - m_2(\rho(\Omega) - \rho_1(\Omega)))$, proving Theorem 1(b). At $\rho \le 1$ and $m_2 < \frac{1}{14}$, $\frac{4}{3}\rho_1 - \frac{2}{7}(1 - \rho_1) - 1 = \frac{34}{21}\rho_1 - \frac{27}{21} > 0 \iff \rho_1 > \frac{27}{34}$.

For the rational signed witness $P_2^{\mathrm{fl,rat}}(x) = \frac{1}{125}(28(1 - c) + 26 s^2 - 24 s)$ ($c = \cos 2\pi x$, $s = \sin 2\pi x$, mean $\frac{41}{125}$, $P_2^{\mathrm{fl,rat}} + \frac{18}{625} = \frac{8}{25}(s - \frac{3}{10})^2 + \frac{14}{125}(1 - c)^2 \ge 0$), on $\mathcal{I}_1 \setminus \mathcal{I}_2$ the first harmonic vanishes by Lemma 4(2) while unitarity costs at most $\frac{13}{125}$ on the second harmonic, giving $625 L \ge 205\rho^{(1)} - 65(\rho^{(1)} - \rho_1) - 18(\rho - \rho^{(1)})$. Because the reflected line passes through $\Omega$ just before the bounce, measure preservation gives $\rho^{(1)} - \rho_1 \le \rho - \rho^{(1)}$, while disjoint injectivity of the first two regular collision maps into the boundary state space gives $2\rho - \rho^{(1)} \le 1$, hence $4L - 1 \ge (986\rho^{(1)} - 791)/625 > 0$ whenever $\rho^{(1)} > 791/986$.

```{=latex}
\end{proof}
```

```{=latex}
\begin{proof}[Proof of Corollary 1]
```

By Lemma 5(c), any bounded open $C^\infty$ convex domain $\Omega \subset \mathbb{R}^d$ (flat faces allowed) is strictly star-shaped about every interior point (hence exterior-nontrapping by Lemma 5(b)) and satisfies $\rho_1(\Omega) = \rho(\Omega) = 1$. Substituting $\rho_1(\Omega) = \rho(\Omega) = 1$ into Theorem 1(a) and Theorem 1(b) gives the stated bounds $-19 B_d/100 + o(k^{d-1})$ and $-B_d/3 + o(k^{d-1})$.

```{=latex}
\end{proof}
```

```{=latex}
\begin{proof}[Proof of Corollary 2]
```

The first assertion follows directly from Lemma 5(b) and Theorem 1. For the $C^2$-open neighborhood claim, fix any bounded open $C^\infty$ convex body $\Omega_0 \subset \mathbb{R}^d$ (strict convexity is not required) translated so $0 \in \Omega_0$, and parameterize any $C^2$-close smooth domain $\Omega$ radially by $\partial\Omega = \{r_\Omega(\theta)\theta : \theta \in S^{d-1}\}$ with defining function $\Phi_\Omega(x) := |x| - r_\Omega(x/|x|)$ ($\Omega = \{\Phi_\Omega < 0\}$), so $\|r_\Omega - r_{\Omega_0}\|_{C^2(S^{d-1})} \to 0$ implies $\Phi_\Omega \to \Phi_{\Omega_0}$ with respect to the $C^2$ norm on a compact annulus enclosing $\partial\Omega_0$. We prove along any $C^2$-convergent sequence $\Omega \to \Omega_0$ that $\rho_1(\Omega) \to 1 = \rho_1(\Omega_0)$ (continuity of $\rho_1$ at $\Omega_0$, since $\rho_1 \le 1$ always):

1. *Persistence of strict star-shapedness:* Since $x \cdot \nu_{\Omega_0}(x) \ge c_* > 0$ on compact $\partial\Omega_0$ and $\nu_\Omega$ depends continuously on the 1-jet of $r_\Omega$, every sufficiently $C^2$-close $\Omega$ satisfies $x \cdot \nu_\Omega(x) \ge c_*/2 > 0$, hence is strictly exterior-nontrapping by Lemma 5(b).
2. *Persistence of $\mathcal{I}_1(\Omega) \cap \kappa_\Omega^{-1}(\mathcal{I}_1(\Omega))$ away from grazing chords:* By Lemma 5(c), the open interacting set $\mathcal{I}_0 := \mathcal{I}(\Omega_0)$ satisfies $\mathcal{I}_0 = \mathcal{I}_1(\Omega_0) \cap \kappa_{\Omega_0}^{-1}(\mathcal{I}_1(\Omega_0))$, and its boundary $\partial\mathcal{I}_0 \subset \Sigma_{\mathrm{glanc}}(\Omega_0)$ (grazing chords) has $\mathrm{Vol}_{2d-2}(\partial\mathcal{I}_0) = 0$ by Lemma 5(a). Fix any $z = (\omega, \eta) \in \mathcal{I}_0$, with unique entry point $y_0 = y_-(z; \Omega_0) = \eta + t_0\omega \in \partial\Omega_0$ and reflected direction $\omega'_0 = \omega'(z; \Omega_0)$. Along $L(z)$, $f_\Omega(t) := \Phi_\Omega(\eta + t\omega) \to f_{\Omega_0}(t)$ in $C^2([-R, R])$. Because $f_{\Omega_0}(t_0) = 0$, $f'_{\Omega_0}(t_0) = \omega \cdot \nabla\Phi_{\Omega_0}(y_0) < 0$, and $f_{\Omega_0} > 0$ strictly on $[-R, t_0 - \delta]$, the Implicit Function Theorem yields a unique first zero $t_-(\Omega) \to t_0$ with $y_-(\Omega) \to y_0$, $\nu_\Omega(y_-(\Omega)) \to \nu_{\Omega_0}(y_0)$, $\omega \cdot \nu_\Omega(y_-(\Omega)) < 0$, and $\omega'(\Omega) \to \omega'_0$. Along the reflected half-ray, set $g_\Omega(s) := \Phi_\Omega(y_-(\Omega) + s\omega'(\Omega))$. We have $g_\Omega(0) = 0$, $g'_\Omega(0) = \omega'(\Omega)\cdot\nabla\Phi_\Omega(y_-(\Omega)) \to \omega'_0 \cdot \nabla\Phi_{\Omega_0}(y_0) > 0$, and $|g''_\Omega(s)| \le C$ uniformly for all $C^2$-close $\Omega$. Hence there exists $\delta_1 > 0$ (independent of $\Omega$ near $\Omega_0$) such that $g_\Omega(s) \ge \frac{1}{2} g'_{\Omega_0}(0) s > 0$ for all $s \in (0, \delta_1]$, while on $[\delta_1, R]$ the closed segment $\{y_0 + s\omega'_0 : s \in [\delta_1, R]\}$ lies in the open exterior half-space $\{(x - y_0)\cdot \nu_{\Omega_0}(y_0) > 0\} \subset \Omega_0^c$ at strictly positive distance from $\overline{\Omega_0}$ and therefore stays strictly inside $\Omega^c$ for all sufficiently $C^2$-close $\Omega$. Thus $z \in \mathcal{I}_1(\Omega)$ and $\kappa_\Omega(z) \to \kappa_{\Omega_0}(z) \in \mathcal{I}_0$ (uniformly on compact subsets of $\mathcal{I}_0$). Applying the identical argument to $(\Omega, \kappa_\Omega(z))$ near $(\Omega_0, \kappa_{\Omega_0}(z))$ shows $\kappa_\Omega(z) \in \mathcal{I}_1(\Omega)$ as well. Hence for every fixed $z \in \mathcal{I}_0$,
   $$\liminf_{\Omega \to \Omega_0 \text{ in } C^2} \mathbf{1}_{\mathcal{I}_1(\Omega) \cap \kappa_\Omega^{-1}(\mathcal{I}_1(\Omega))}(z) = 1 = \mathbf{1}_{\mathcal{I}_0}(z).$$
3. *Fatou's lemma on fixed $(\omega, \eta)$ coordinates:* Integrating over the fixed phase space $(T^* S^{d-1}, d\omega\, d\eta)$ and applying Fatou's lemma gives $\liminf_{\Omega \to \Omega_0} \mathrm{Vol}_{2d-2}(\mathcal{I}_1(\Omega) \cap \kappa_\Omega^{-1}(\mathcal{I}_1(\Omega))) \ge \mathrm{Vol}_{2d-2}(\mathcal{I}_0) = \omega_{d-1}|\partial\Omega_0|$. Since $|\partial\Omega| \to |\partial\Omega_0|$ continuously under $C^2$ perturbations and $\rho_1(\Omega) \le 1$, dividing by $\omega_{d-1}|\partial\Omega|$ yields $\lim_{\Omega \to \Omega_0 \text{ in } C^2} \rho_1(\Omega) = 1$. Thus every $\Omega$ in a sufficiently small $C^2$-open neighborhood of $\Omega_0$ satisfies $\rho_1(\Omega) > \frac{100}{119}$ (and $> \frac{27}{34}$).

```{=latex}
\end{proof}
```

## Proof of Theorem 2 {#sec.proof-thm2}

```{=latex}
\begin{proof}[Proof of Theorem 2]
```

*(a) Exact global anti-symplectic conjugacy $\Psi \circ \kappa = \beta^{-1} \circ \Psi$.* By Lemma 5(c), every $z = (\omega, \eta) \in \mathcal{I}$ lies in $\mathcal{I}_1$ and has a unique entry point $y_-(z) \in \partial\Omega$ with $\omega \cdot \nu(y_-(z)) < 0$, so $\Psi(\omega, \eta) := (y_-(\omega, \eta), \omega)$ maps $\mathcal{I}$ into $\mathcal{B}_{\mathrm{in}}$ with explicit $C^\infty$ two-sided inverse $\Psi^{-1}(x, v) = (v, \pi_{v^\perp}(x))$. On $\mathcal{I}$, $y_- = \eta + (y_- \cdot \omega)\omega$ and $\omega \cdot d\omega = 0$ imply $\eta \cdot d\omega = y_- \cdot d\omega$, so
$$\Psi^*(v \cdot dx) = \omega \cdot dy_- = d(y_- \cdot \omega) - y_- \cdot d\omega = d(y_- \cdot \omega) - \vartheta_{\mathrm{can}}.$$
Taking the exterior derivative yields $\Psi^* \varpi_{\mathcal{B}} = -\varpi_{\mathrm{can}}$, preserving Liouville measure. For $(x, v) \in \mathcal{B}_{\mathrm{in}}$, set $(x_0, v_0) := \beta^{-1}(x, v)$, so $(x_0, x) \subset \Omega$ with $x - x_0 = t v_0$ ($t > 0$) and $v_0 = v - 2(v \cdot \nu(x))\nu(x)$. Applying $\kappa$ to $\Psi^{-1}(x, v) = (v, \pi_{v^\perp}(x))$ gives entry point $x$, reflected direction $\omega' = v_0$, and impact parameter $\eta' = \pi_{v_0^\perp}(x) = \pi_{v_0^\perp}(x_0)$, whose entry point is $x_0$. Hence $\Psi(\kappa(\Psi^{-1}(x, v))) = (x_0, v_0) = \beta^{-1}(x, v)$, so $\Psi \circ \kappa = \beta^{-1} \circ \Psi$ on all of $\mathcal{I}$ and $\mathrm{Vol}_{2d-2}(\mathcal{P}'_p) = \mu_{\mathrm{Liouville}}(\mathrm{Fix}(\beta^p))$ for every $p \ge 1$. Under $\mathrm{Vol}_{2d-2}(\mathcal{P}'_p) = 0$, combining Lemma 4(4) on $\mathcal{I} \setminus \mathcal{P}'_p$ with Lemma 4(5) on $B_R \setminus \overline{\mathcal{I}}$ and $\{|\eta| > 2R + 2\}$ and Dominated Convergence on $B_R$ gives $\mathrm{Tr}(I - S(k)^p) = 4 B_d(\Omega, k^2) + o(k^{d-1})$.

*(b) Finite-$N$ sharpenings.* For any degree $N \ge 1$, the Vaaler minorant $P_N(x) \le \{x\}$ with $P_N(0) = 0$ [Vaa85, Theorem 18] has mean $\bar{P}_N = \frac{N}{2(N+1)}$. On any bounded open $C^\infty$ convex domain $\Omega \subset \mathbb{R}^d$, $\mathrm{Vol}_{2d-2}(\mathcal{P}'_1) = \mathrm{Vol}_{2d-2}(\mathcal{P}'_2) = 0$ (Lemma 5(a)).

For $N = 3$ in all $d \ge 2$, Vorobets [Vor94] (preceded in $d = 2$ by Rychlik [Ryc89], Stojanov [Sto91], and Wojtkowski [Woj94]) proves that for any bounded domain in $\mathbb{R}^d$ ($d \ge 2$) with piecewise $C^3$-smooth boundary (without requiring strict convexity or excluding flat boundary pieces), the set of 3-periodic billiard trajectories has Liouville measure zero. Since every bounded $C^\infty$ weakly convex domain lies in this hypothesis class, $\mu_{\mathrm{Liouville}}(\mathrm{Fix}(\beta^3)) = 0$, so Part (a) gives $\mathrm{Vol}_{2d-2}(\mathcal{P}'_3) = 0$, $\mathrm{Tr}(Q_3(k)) = 4\bar{P}_3 B_d + o(k^{d-1}) = \frac{3}{2} B_d + o(k^{d-1})$, and $N_D \le W_d - \frac{1}{2} B_d + o(k^{d-1})$.

For $N = 4$ in $d = 2$, Glutsyuk and Kudryashov [GK12] prove that for any planar billiard table with piecewise $C^4$-smooth boundary (without requiring strict convexity or excluding flat boundary segments), no open set of quadrilateral (4-periodic) trajectories exists and the set of 4-periodic points has measure zero. Since every bounded $C^\infty$ weakly convex domain in $\mathbb{R}^2$ lies in this class, $\mu_{\mathrm{Liouville}}(\mathrm{Fix}(\beta^4)) = 0$, giving $\mathrm{Vol}_2(\mathcal{P}'_4) = 0$, $\mathrm{Tr}(Q_4(k)) = 4\bar{P}_4 B_2 + o(k) = \frac{8}{5} B_2 + o(k)$, and $N_D \le W_2 - \frac{3}{5} B_2 + o(k)$.

```{=latex}
\end{proof}
```

# Formalization and Reproducible Numerical Verification {#sec.verification}

## Standalone Lean 4 Formalization {#sec.lean}

A standalone, zero-Mathlib Lean 4 formalization of 3,405 lines and 33 exported theorems accompanies this paper (file layout and verification commands are listed in Code and data). The formalization is organized into two layers:

- **Exact rational algebra, non-negativity, sum-of-squares floor, and special angles:** verifies the Fourier expansion, exact mean $119/400$, zero value at $0$, boundary deficit $-19/100$, non-negativity $0 \le P_2^+$ over an arbitrary ordered field, the threshold equivalence $\rho_1 > 100/119$, the exact 3-square sum-of-squares plus perturbation proof of $P_2 \ge -1/14$ (Lemma 2), all eight exact special-angle sign and derivative inequalities (including $0 < g'(7\pi/6) \le 46/10000$ and $0 < g'(5\pi/12) \le 47/10000$) plus the algebraic endpoint inequalities feeding both Mean Value Theorem steps of Lemma 1, the Vaaler $N = 3$ ($-1/2$) and $N = 4$ ($-3/5$) boundary deficits, and the floor-controlled threshold $\rho_1 > 27/34$.
- **Trace drop and conditional master assemblies:** verifies the finite positive-semidefinite trace-drop inequality, the all-dimension ($d \ge 2$) one-sided Weyl and strict asymptotic Pólya assemblies for Theorem 1(a) and Theorem 1(b) (linking the floor parameter directly to the certified rational Vaaler polynomial and the $-1/14$ bound), Corollary 1, the Theorem 2(b) $N = 3$ (all $d \ge 2$) and $N = 4$ ($d = 2$, with dimension equality enforced explicitly) assemblies, and four non-degenerate exact-rational satisfiability witnesses proving non-vacuity of every master hypothesis record.

**Scope boundary and kernel audit:** The Lean 4 development certifies the exact rational polynomial identities, non-negativity of $P_2^+$, the 3-square floor $P_2 \ge -1/14$, all eight exact special-angle sign and derivative inequalities and algebraic endpoint inequalities feeding Lemma 1, the scalar trace-drop inequality, and the conditional asymptotic assemblies of Theorems 1(a), 1(b), and 2(b). The analytic PDE, microlocal, and real-calculus inputs (Theorems 3 and 4, Vaaler's theorem $P_N \le \{x\}$, the Intermediate and Mean Value Theorem assembly of Lemma 1, Lemma 4 Gaussian beams, and [Vor94, GK12]) enter as explicit unformalized hypotheses proved or cited in Sections 2 to 8; in particular, the period-3 and period-4 null-measure flags in the Theorem 2(b) hypothesis records are opaque propositional labels, and Lean does not formalize the dynamical proofs of [Vor94] or [GK12]. Every exported theorem depends exclusively on standard Lean 4 kernel axioms, with zero unproved steps, zero custom axioms, and independent kernel checking passing cleanly.

## Reproducible Numerical Verification {#sec.numerics}

All verification programs rely exclusively on standard libraries (Python 3 and C++17). Both C++17 verifiers were built at both unoptimized and optimized compiler levels with floating-point contraction and fused multiply-add disabled, checked to contain zero fused multiply-add instructions, and verified to produce byte-identical outputs across optimization levels (exact build flags, filenames, and SHA-256 checksums are given in Code and data).

First, an exact rational interval-arithmetic program certifies all eight special angles of Lemma 1 ($g(c_2) \ge 0.003197 > 0$, $g(c_4) \ge 0.001494 > 0$) and all six monomial coefficients plus perturbation margin of Lemma 2 ($P_2(x) \ge -\frac{1}{14} + 4.37 \times 10^{-4}$) without floating-point arithmetic.

Second, a 2D and 3D ray-tracing verifier evaluates $\rho(\Omega)$ and $\rho_1(\Omega)$ across non-convex strictly star-shaped domains. For each 2D direction $\theta_i$, golden-section search locates the exact shadow projection interval $[\eta_{\mathrm{lo}}(\theta_i), \eta_{\mathrm{hi}}(\theta_i)]$ to $\sim 10^{-13}$, guaranteeing $\rho_{\mathrm{ray}} \le 1$ identically with zero outer-box quantization and agreement to $\le 5.3 \times 10^{-6}$ against an 8192-node discretized Cauchy-Crofton hull quadrature $\rho_{\mathrm{hq}}$ (disk: $\rho_{\mathrm{ray}} = \rho_1 = 1.00000$, $|\Delta\rho| = 2.97 \times 10^{-12}$; peanut $\varepsilon = 0.25$: $\rho_{\mathrm{ray}} = 0.99988 \le 1$). Across $N \in \{120, 240, 480\}$, the first-order indicator quantization difference $|\rho_{1,480} - \rho_{1,240}|$ is at most $1.52 \times 10^{-3}$ (over 13 times smaller than the tightest threshold margin, 4-star $\rho_1 = 0.86104$ vs. $100/119 = 0.84034$). In 3D, 150,000 Monte Carlo rays with $8\times$ near-grazing sub-refinement give binomial 1-$\sigma$ standard errors $\le 0.0030$. Figure 2 depicts the ray decomposition on a non-convex peanut alongside the certified $\rho_1(\Omega)$ values across all tested 2D and 3D domains.

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig2_nonconvex_ray_geometry.pdf}
\caption{Non-convex exterior ray geometry and certified shadow ratios. (a) Ray tracing on the 2D non-convex peanut $r(\theta) = 1 + 0.55\cos(2\theta)$ showing a clean 1-bounce transverse beam in $\mathcal{G}_2$ (teal, retained), a 2-bounce pocket ray in the concave indentation (amber, dropped with zero error), and a glancing ray (dashed slate, dropped with zero error). (b) Two-step single-bounce shadow ratios $\rho_1(\Omega)$ across tested 2D (shadow-adapted $480 \times 480$ grid) and 3D (150,000 MC rays with 1-$\sigma$ error bars) domains against the Theorem 1(a) threshold $100/119 \approx 0.840$ and Theorem 1(b) threshold $27/34 \approx 0.794$.}
\end{figure}

Figure 2 confirms that deeply curved non-convex peanuts in both 2D and 3D, kidneys, and 4-lobe stars clear both analytic thresholds cleanly, while only the deeply indented 5-lobe star falls below $27/34$. Table 2 records the complete geometric parameters, curvature minima, bounce maxima, shadow ratios, and resulting boundary deficit coefficients: the column $P_2^+$ lists $1 - \frac{119}{100}\rho_1(\Omega)$ from Theorem 1(a), and the column $P_2$-safe lists the conservative Theorem 1(b) boundary coefficient $1 - \frac{4}{3}\rho_1(\Omega) + 4 m_2(\rho_{\mathrm{hq}} - \rho_1(\Omega))$ evaluated at the certified floor $m_2 = \frac{1}{14}$. In Table 2, n/c marks 3D non-convex surfaces where a single signed planar curvature $\kappa_{\min}$ does not apply, and n/a marks entries where the 2D deterministic hull quadrature $\rho_{\mathrm{hq}}$ is not used.

| Domain | $\kappa_{\min}$ | $|\partial\Omega|$ | $\max B$ | $\rho_{\mathrm{hq}}$ / 3D MC | $\rho_1(\Omega)$ | $P_2^+$ | $P_2$-safe |
|-----------------|-------:|----------:|--------:|---------------------:|---------------------:|----------:|----------:|
| 2D disk | +1.00 | 6.2832 | 1 | 1.00000 | 1.00000 | **-0.1900** | **-0.3333** |
| 2D peanut $\varepsilon = 0.25$ | -0.44 | 6.6645 | 3 | 0.99988 | 0.99967 | **-0.1896** | **-0.3328** |
| 2D peanut $\varepsilon = 0.35$ | -1.78 | 7.0118 | 6 | 0.99667 | 0.99058 | **-0.1788** | **-0.3190** |
| 2D peanut $\varepsilon = 0.45$ | -4.13 | 7.4515 | 9 | 0.98740 | 0.96391 | **-0.1471** | **-0.2785** |
| 2D peanut $\varepsilon = 0.55$ | -8.64 | 7.9706 | 8 | 0.97253 | 0.92178 | **-0.0969** | **-0.2145** |
| 2D peanut $\varepsilon = 0.65$ | -18.37 | 8.5578 | 7 | 0.95365 | 0.88380 | **-0.0517** | **-0.1584** |
| 2D kidney $(0.35, 0.15)$ | -9.00 | 7.2542 | 14 | 0.98219 | 0.94820 | **-0.1284** | **-0.2546** |
| 2D 4-star $\varepsilon = 0.25$ | -5.78 | 7.6548 | 9 | 0.94937 | 0.86104 | **-0.0246** | **-0.1228** |
| 2D 5-star $\varepsilon = 0.25$ | -9.78 | 8.2981 | 12 | 0.89602 | 0.71721 | +0.1465 | +0.0948 |
| 3D peanut $\varepsilon = 0.35$ | n/c | 13.7578 | 2 | $0.9977 \pm 0.0025$ | $0.9977 \pm 0.0025$ | **-0.1872** | n/a |
| 3D peanut $\varepsilon = 0.50$ | n/c | 14.9299 | 6 | $0.9963 \pm 0.0028$ | $0.9939 \pm 0.0028$ | **-0.1827** | n/a |
| 3D peanut $\varepsilon = 0.65$ | n/c | 16.4321 | 7 | $0.9925 \pm 0.0030$ | $0.9825 \pm 0.0030$ | **-0.1692** | n/a |

: Certified 2D shadow-adapted ray-tracing and 3D Monte Carlo geometric parameters, two-step single-bounce shadow ratios $\rho_1(\Omega)$, and resulting Theorem 1(a) ($P_2^+$) and Theorem 1(b) ($P_2$-safe) boundary deficit coefficients.

Zero trapped rays occurred across all 2D and 3D tests in Table 2. In addition, an independent 3D cross-check tests Theorem 2(a) on the triaxial ellipsoid $(x/1.5)^2 + (y/1.2)^2 + (z/0.9)^2 = 1$ using a ray-marching and bisection solver with central finite-difference normals for $\kappa_{\mathrm{indep}}$ and $\Psi_{\mathrm{indep}}$ implemented independently of the analytic billiard map $\beta, \beta^{-1}$, yielding $\max \|\beta(\beta^{-1}(x,v)) - (x,v)\| = 1.695 \times 10^{-15}$, $\max \|\Psi_{\mathrm{indep}}(\kappa_{\mathrm{indep}}(z)) - \beta^{-1}(\Psi(z))\| = 5.095 \times 10^{-12}$ (2,000 rays), $\max \|\Psi_{\mathrm{indep}}(\kappa_{\mathrm{indep}}^5(z)) - \beta^{-5}(\Psi(z))\| = 5.497 \times 10^{-10}$, $\max \|\Psi^*\varpi_{\mathcal{B}} + \varpi_{\mathrm{can}}\|_{\max} = 2.885 \times 10^{-10}$ (direct $4 \times 4$ numerical Jacobian in local orthonormal tangent charts across 1,000 points), and $\max |\det(\Psi^*\varpi_{\mathcal{B}}) - 1| = 7.005 \times 10^{-10}$.

Third, a 2D boundary-element verifier computes the exterior Dirichlet scattering matrix $S(k)$ via Martensen-Kussmaul Nyström quadrature up to $k = 100.3$, forms $Q_2^+(k)$ explicitly, and computes its full Hermitian eigenspectrum via complex Householder tridiagonalization and implicit shifted QL. On the unit disk at $k \in \{20.3, 40.3, 60.3\}$, the boundary-element trace $\mathrm{Tr}(Q_2^+(k))$ matches the independent analytic Bessel and Hankel phase sum to $\le 1.21 \times 10^{-13}$, and the duality consistency check $N_D(\mathbb{D}, k^2) \le s_{\mathrm{ext}}^D(\mathbb{D}, k^2) - \mathrm{Tr}(Q_2^+(k)) < W_2(\mathbb{D}, k^2)$ holds across all three frequencies (for example, at $k = 60.3$: $N_D = 877 \le s_{\mathrm{ext}}^D - \mathrm{Tr}(Q_2^+) = 903.21 < W_2 = 909.02$). Across all non-convex shapes and frequencies in Table 3, every eigenvalue satisfies $\lambda_{\min}(Q_2^+(k)) \ge -1.37 \times 10^{-15}$, with trace cross-check $|\sum \lambda_m - \mathrm{Tr}(Q_2^+)| \le 9.9 \times 10^{-14}$ and relative Frobenius-norm cross-check $|\sum \lambda_m^2 - \|Q_2^+\|_F^2|/\|Q_2^+\|_F^2 \le 4.7 \times 10^{-14}$. Increasing both $N$ and $M_\theta$ by $+25\%$ at fixed $k = 100.3$ ($N: 680 \to 852$ for peanuts, $720 \to 900$ for stars; $M_\theta: 340 \to 426$) changes $\mathrm{Tr}(Q_2^+)/B_2$ by at most $1.11 \times 10^{-15}$ on the peanuts and 4-lobe star and $1.18 \times 10^{-11}$ on the 5-lobe star, confirming spectral convergence. In Table 3, n/a denotes lower wavenumbers where the $+25\%$ fixed-$k$ refinement check was not run (it is performed at the highest frequency $k = 100.3$ for each obstacle).

| Domain | $k$ | $N$ | $\|S^*S-I\|$ | $\mathrm{Re}_1/B_2$ | $\mathrm{Im}_1/B_2$ | $\mathrm{Tr}/B_2$ | $1-\mathrm{Tr}/B_2$ | $\lambda_{\min}$ | $|\Delta|/B_2$ |
|------------------|-------:|----:|---------------:|-----------:|-----------:|----------:|---------------:|-----------:|----------:|
| Peanut 0.30 | 20.3 | 280 | 1.4e-15 | 4.2274 | -0.4203 | 1.2498 | **-0.2498** | -5.9e-16 | n/a |
| Peanut 0.30 | 60.3 | 520 | 1.3e-14 | 4.1068 | -0.2005 | 1.2081 | **-0.2081** | -7.4e-16 | n/a |
| Peanut 0.30 | 100.3 | 680 | 2.4e-14 | 4.0746 | -0.1419 | 1.2025 | **-0.2025** | -2.1e-16 | 6.7e-16 |
| Peanut 0.45 | 20.3 | 280 | 1.9e-15 | 4.1554 | -0.3800 | 1.2025 | **-0.2025** | -4.5e-17 | n/a |
| Peanut 0.45 | 60.3 | 520 | 1.7e-14 | 4.0490 | -0.1803 | 1.1906 | **-0.1906** | -6.3e-17 | n/a |
| Peanut 0.45 | 100.3 | 680 | 1.0e-12 | 4.0204 | -0.1275 | 1.1869 | **-0.1869** | -4.4e-16 | 1.1e-15 |
| 4-star 0.25 | 20.3 | 320 | 1.3e-15 | 3.9514 | -0.3221 | 1.1536 | **-0.1536** | -9.7e-17 | n/a |
| 4-star 0.25 | 60.3 | 560 | 1.3e-14 | 3.8722 | -0.1478 | 1.1476 | **-0.1476** | -4.2e-16 | n/a |
| 4-star 0.25 | 100.3 | 720 | 3.5e-14 | 3.8507 | -0.1032 | 1.1380 | **-0.1380** | -2.9e-16 | 1.1e-15 |
| 5-star 0.25 | 20.3 | 320 | 2.9e-15 | 3.7080 | -0.2814 | 1.1250 | **-0.1250** | -4.6e-16 | n/a |
| 5-star 0.25 | 60.3 | 560 | 1.2e-14 | 3.6443 | -0.1264 | 1.0822 | **-0.0822** | -8.2e-17 | n/a |
| 5-star 0.25 | 100.3 | 720 | 3.3e-14 | 3.6271 | -0.0876 | 1.0684 | **-0.0684** | -5.9e-16 | 1.2e-11 |

: High-frequency 2D Nyström boundary-element verification of $S(k)$ unitarity ($\|S^*S-I\| := \|S^*S-I\|_\infty$), positive-operator trace $\mathrm{Tr}/B_2 := \mathrm{Tr}(Q_2^+(k))/B_2 > 1$, minimum eigenvalue $\lambda_{\min}(Q_2^+(k))$, and $+25\%$ discretization refinement $|\Delta|/B_2 := |\Delta\mathrm{Tr}(Q_2^+)|/B_2$ at $k = 100.3$.

To visualize the high-frequency behavior of both the positive-operator trace and the imaginary-part decay across the full frequency sweep $k \in \{20.3, 40.3, 60.3, 80.3, 100.3\}$, Figure 3 plots $\mathrm{Tr}(Q_2^+(k))/B_2$ alongside log-log fits of $|\mathrm{Im}\,\mathrm{Tr}(S(k) - I)/B_2|$.

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig3_bem_convergence.pdf}
\caption{High-frequency 2D Nyström BEM verification across four non-convex obstacles for $k \in [20.3, 100.3]$. (a) Normalized positive-operator trace $\mathrm{Tr}(Q_2^+(k))/B_2$ remains strictly above the Pólya break-even line $1.0$ (dashed black) for all four shapes, tracking above the labeled Theorem 1(a) lower bounds $\frac{119}{100}\rho_1(\Omega)$ (dotted horizontal lines, color-matched to each obstacle). (b) Log-log decay of $|\mathrm{Im}\,\mathrm{Tr}(S(k) - I)/B_2|$ over $k \in [20.3, 100.3]$, showing empirical decay exponents between $0.68$ and $0.73$ alongside a $k^{-2/3}$ reference slope.}
\end{figure}

As Figure 3 illustrates, least-squares log-log fits across the five frequencies $k \in \{20.3, 40.3, 60.3, 80.3, 100.3\}$ yield empirical decay exponents near $0.7$ ($3.253\,k^{-0.680}$ for peanut $0.30$, $2.971\,k^{-0.683}$ for peanut $0.45$, $2.747\,k^{-0.713}$ for 4-star, and $2.537\,k^{-0.731}$ for 5-star), consistent with $o(1)$ decay of $\mathrm{Im}\,\mathrm{Tr}(S - I)/B_2$, while $\mathrm{Tr}(Q_2^+(k))/B_2$ remains strictly above $1$ across every tested shape and wavenumber.

# Concluding Remarks {#sec.concluding}

Unconditionally and self-containedly (with inside-outside spectral duality Theorem 3, two-term exterior scattering-phase asymptotics Theorem 4, and total-field microlocal propagation Lemma 4 all proved directly in this paper), Theorem 1 gives an independent positive-operator exterior-scattering proof in every dimension $d \ge 2$ of an asymptotic one-sided two-term Weyl upper bound and strict asymptotic Dirichlet Pólya inequality ($k \ge K_0(\Omega)$, non-effective) for smooth exterior-nontrapping domains whenever $\rho_1(\Omega) > \frac{100}{119}$ (via $P_2^+$), $\rho_1(\Omega) > \frac{27}{34}$ (via floor-controlled Vaaler $P_2$), or $\rho^{(1)}(\Omega) > \frac{791}{986}$ (via $P_2^{\mathrm{fl,rat}}$), covering all smooth weakly convex domains with flat faces allowed (Corollary 1) and a $C^2$-open neighborhood of every smooth convex body (Corollary 2). Theorem 2 establishes the exact global anti-symplectic conjugacy $\Psi \circ \kappa = \beta^{-1} \circ \Psi$ on smooth convex domains and recovers $-B_d/2 + o(k^{d-1})$ in all $d \ge 2$ and $-3 B_2/5 + o(k)$ in $d = 2$ without Ivrii's higher-period billiard hypothesis. Stronger unconditional bounds ($-B_d/2$ in all $d \ge 2$ and $-3 B_2/5$ in $d = 2$) for all bounded smooth Euclidean domains were already established by Filonov and Safarov [FS10, Theorem 1.4 and proof of Theorem 2.1 at (2.3)] (with [Vor94]) and Glutsyuk and Kudryashov [GK12, Theorem 2]; no priority claim is made over those results. No effective formula for $K_0(\Omega)$, no remainder rate sharper than $o(k^{d-1})$, no all-$k$ Pólya bound, and no bound for deeply indented obstacles with $\rho_1(\Omega) \le 27/34$ and $\rho^{(1)}(\Omega) \le 791/986$ are claimed.

# Version history {#sec.version-history .unnumbered}

**Version 1.1 (26 December 2026).** Replaces the imported summaries of Theorems 3 and 4 and the reflected-beam construction of Lemma 4 with self-contained unconditional proofs: uniform forbidden-arc form comparison $H(k) + L C(k) \ge 0$, holomorphic normalized phase lift, and resolvent-power trace smoothness [Yaf07] in Theorem 3; compact torus comparison [Saf89], $T$-independent local spectral-window bounds, and dilation-commutator unsmoothing [DG14] in Theorem 4; exact unit-packet frame normalization in Lemma 3; Vasy propagation of the total solution [Vas08], total-field plane-transform outgoing extraction, time reversal $S^* = J S J$, and missing-line/large-offset cutoff bounds in Lemma 4; and the distributional positive conormal reaction argument for accumulated contacts in Lemma 5(b). Updates the literature positioning across the paper to credit Filonov and Safarov [FS10, Theorem 1.4 and proof of Theorem 2.1 at (2.3)] and Glutsyuk and Kudryashov [GK12, Theorem 2], withdrawing any first-proof claim and reframing the manuscript as an independent positive-operator exterior-scattering proof.

**Version 1.0.1 (19 December 2026).** Stamped the Zenodo DOI and bibliographic metadata.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-nonconvex-exterior-nontrapping (DOI: 10.5281/zenodo.25428329).

The repository contains:

- `code/`: the exact rational interval-arithmetic certificate script `verify_p2plus_and_vaaler.py`, the C++17 ray-tracing and 3D triaxial conjugacy verifier `verify_rays_and_conjugacy.cpp`, the C++17 2D Nyström boundary-element verifier `verify_bem_nonconvex.cpp`, the algebraic and SHA-256 crosscheck script `crosscheck_results.py`, and the figure generator `make_figures.py`.
- `results/`: the archived verification outputs `verify_p2plus_and_vaaler.txt`, `verify_rays_and_conjugacy.txt`, `verify_bem_nonconvex.txt`, `build_and_parity.log`, `crosscheck_results.txt`, and `SHA256SUMS.txt` (15 SHA-256 digests covering the verification scripts, Lean sources, and logs).
- `lean/`: the standalone zero-Mathlib Lean 4 (`v4.36.0`) package `PolyaNonconvex` (3,405 lines across five files: `PolyaNonconvex.lean`, `OrderedField.lean`, `PositiveMinorant.lean`, `PositiveOperatorAssembly.lean`, and `AxiomsCheck.lean`), together with `axioms_check.txt` (all 33 exported theorems audited under `#print axioms`, depending only on standard kernel axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry` and zero `native_decide`) and `leanchecker.txt` (independent kernel check exit code `0`).
- `intro/`: a plain-language companion introduction with figures.

Both C++17 verifiers compile under `g++ 13.3.0` with `-std=c++17 -ffp-contract=off -mno-fma -Wall -Wextra -Werror` at `-O0` and `-O2`, with `objdump -d` confirming zero FMA instructions and `cmp -s` confirming byte-identical outputs across optimization levels. Reproduction commands for the Python, C++17, and Lean 4 checks (`lake clean && lake build`, `lake env lean AxiomsCheck.lean`, and `lake env leanchecker PolyaNonconvex`) are given in the repository `README.md`.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to J. D. Vaaler, whose extremal trigonometric minorants [Vaa85] underlie Section 3, and to J. Gell-Redman and M. Ingremeau, whose coherent-state scattering trace framework [GRI19] underlies Section 5; together their work led us to the positive-operator scattering method of this paper.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, figures, literature search and drafting.

# References {#sec.references .unnumbered}

[Agm75] S. Agmon, "Spectral properties of Schrödinger operators and scattering theory", Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 2 (1975), 151-218.

[BEL14] J. Behrndt, P. Exner, V. Lotoreichik, "Schrödinger operators with $\delta$ and $\delta'$-interactions on Lipschitz surfaces and chromatic numbers of associated partitions", Rev. Math. Phys. 26 (2014), 1450015. https://doi.org/10.1142/S0129055X14500159

[BGLL15] J. Behrndt, G. Grubb, M. Langer, V. Lotoreichik, "Spectral asymptotics for resolvent differences of elliptic operators with $\delta$ and $\delta'$-interactions on hypersurfaces", J. Spectr. Theory 5 (2015), 697-729. https://doi.org/10.4171/JST/111

[BGR82] C. Bardos, J.-C. Guillot, J. Ralston, "La relation de Poisson pour l'équation des ondes dans un ouvert non borné. Application à la théorie de la diffusion", Comm. Partial Differential Equations 7 (1982), 905-958. https://doi.org/10.1080/03605308208820241

[BK62] M. Sh. Birman, M. G. Krein, "On the theory of wave operators and scattering operators", Dokl. Akad. Nauk SSSR 144 (1962), 475-478.

[BMN08] J. Behrndt, M. M. Malamud, H. Neidhardt, "Scattering matrices and Weyl functions", Proc. London Math. Soc. (3) 97 (2008), 568-598. https://doi.org/10.1112/plms/pdn016

[BSW16] D. Baskin, E. A. Spence, J. Wunsch, "Sharp high-frequency estimates for the Helmholtz equation and applications to boundary integral equations", SIAM J. Math. Anal. 48 (2016), 229-267; arXiv:1504.01037. https://doi.org/10.1137/15M102530X

[BY93] M. Sh. Birman, D. R. Yafaev, "The spectral shift function. The papers of M. G. Krein and their further development", St. Petersburg Math. J. 4 (1993), 833-870.

[Chr98] T. Christiansen, "Spectral asymptotics for compactly supported perturbations of the Laplacian on $\mathbb{R}^n$", Comm. Partial Differential Equations 23 (1998), 933-948. https://doi.org/10.1080/03605309808821373

[CR12] M. Combescure, D. Robert, "Coherent States and Applications in Mathematical Physics", Theoretical and Mathematical Physics, Springer, Dordrecht, 2012. https://doi.org/10.1007/978-94-007-0196-0

[DG14] S. Dyatlov, C. Guillarmou, "Microlocal limits of plane waves and Eisenstein functions", Ann. Sci. Éc. Norm. Supér. (4) 47 (2014), 371-448 (and "Scattering phase asymptotics", preprint). https://doi.org/10.24033/asens.2217

[DS92] E. Doron, U. Smilansky, "Semiclassical quantization of chaotic billiards: a scattering theory approach", Nonlinearity 5 (1992), 1055-1084. https://doi.org/10.1088/0951-7715/5/5/003

[EP95] J. P. Eckmann, C. A. Pillet, "Spectral duality for planar billiards", Comm. Math. Phys. 170 (1995), 283-313. https://doi.org/10.1007/BF02108330

[EP97] J. P. Eckmann, C. A. Pillet, "Zeta functions with Dirichlet and Neumann boundary conditions for exterior domains", Helv. Phys. Acta 70 (1997), 44-65.

[FL24] R. L. Frank, S. Larson, "Semiclassical inequalities for Dirichlet and Neumann Laplacians on convex domains", arXiv:2410.04769 (2024). https://arxiv.org/abs/2410.04769

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[FS10] N. D. Filonov, Yu. G. Safarov, "Asymptotic estimates of the difference between the Dirichlet and Neumann counting functions", Funct. Anal. Appl. 44 (2010), 286-294. https://doi.org/10.1007/s10688-010-0039-5

[GK12] A. A. Glutsyuk, Yu. G. Kudryashov, "No planar billiard possesses an open set of quadrilateral trajectories", J. Mod. Dyn. 6 (2012), 287-326.

[GKS95] R. Geisler, V. Kostrykin, R. Schrader, "Concavity properties of Krein's spectral shift function", Rev. Math. Phys. 7 (1995), 161-181. https://doi.org/10.1142/S0129055X95000098

[GMWZ24] J. Galkowski, P. Marchand, J. Wang, M. Zworski, "The scattering phase: seen at last", SIAM J. Appl. Math. 84 (2024), 246-261; arXiv:2210.09908. https://doi.org/10.1137/23M1547147

[GRI19] J. Gell-Redman, M. Ingremeau, "Equidistribution of phase shifts in obstacle scattering", Comm. Partial Differential Equations 44 (2019), 1-19; arXiv:1704.00966. https://doi.org/10.1080/03605302.2018.1499778

[Hor85] L. Hörmander, "The Analysis of Linear Partial Differential Operators", Vols. I and III, Springer, Berlin, 1983 and 1985.

[Ivr80] V. Ya. Ivrii, "Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary", Funct. Anal. Appl. 14 (1980), 98-106. https://doi.org/10.1007/BF01086550

[JK78] A. Jensen, T. Kato, "Asymptotic behavior of the scattering phase for exterior domains", Comm. Partial Differential Equations 3 (1978), 1165-1195.

[Kat78] T. Kato, "Monotonicity theorems in scattering theory", Hadronic J. 1 (1978), 134-154.

[McG13] I. McGillivray, "The spectral shift function for planar obstacle scattering at low energy", Math. Nachr. 286 (2013), 1208-1239. https://doi.org/10.1002/mana.201100317

[Mel88] R. B. Melrose, "Weyl asymptotics for the phase in obstacle scattering", Comm. Partial Differential Equations 13 (1988), 1431-1439. https://doi.org/10.1080/03605308808820582

[Mor75] C. S. Morawetz, "Decay for solutions of the exterior problem for the wave equation", Comm. Pure Appl. Math. 28 (1975), 229-264. https://doi.org/10.1002/cpa.3160280204

[MRS77] C. S. Morawetz, J. V. Ralston, W. A. Strauss, "Decay of solutions of the wave equation outside nontrapping obstacles", Comm. Pure Appl. Math. 30 (1977), 447-508. https://doi.org/10.1002/cpa.3160300405

[MS78] R. B. Melrose, J. Sjöstrand, "Singularities of boundary value problems. I", Comm. Pure Appl. Math. 31 (1978), 593-617. https://doi.org/10.1002/cpa.3160310504

[MS82] R. B. Melrose, J. Sjöstrand, "Singularities of boundary value problems. II", Comm. Pure Appl. Math. 35 (1982), 129-168. https://doi.org/10.1002/cpa.3160350202

[MT85] R. B. Melrose, M. E. Taylor, "Near peak scattering and the corrected Kirchhoff approximation for a convex obstacle", Adv. Math. 55 (1985), 242-315. https://doi.org/10.1016/0001-8708(85)90093-3

[Per26e] M. Perreault, "Asymptotic Dirichlet Pólya Inequality for Strictly Convex Domains in All Dimensions via Exterior Scattering and Vaaler Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25422489

[Pop02] M. M. Popov, "Ray Theory and Gaussian Beam Method for Geophysicists", EDUFBA, Salvador, 2002 (and Wave Motion 4 (1982), 85-97).

[PP82] V. Petkov, G. Popov, "Asymptotic behaviour of the scattering phase for non-trapping obstacles", Ann. Inst. Fourier (Grenoble) 32 (1982), 111-149. https://doi.org/10.5802/aif.882

[Pus11] A. Pushnitski, "The Birman-Schwinger principle on the essential spectrum", J. Funct. Anal. 261 (2011), 2053-2081. https://doi.org/10.1016/j.jfa.2011.06.002

[Ral82] J. Ralston, "Gaussian beams and the propagation of singularities", in: Studies in Partial Differential Equations, MAA Studies in Mathematics 23, Mathematical Association of America, Washington, D.C., 1982, 206-248.

[Rob94] D. Robert, "A trace formula for obstacles problems and applications", in: Mathematical Results in Quantum Mechanics, Oper. Theory Adv. Appl. 70, Birkhäuser, Basel, 1994, 283-292.

[Rob96] D. Robert, "On the Weyl formula for obstacles", in: Partial Differential Equations and Mathematical Physics, Progr. Nonlinear Differential Equations Appl. 21, Birkhäuser, Boston, 1996, 264-285.

[Ryc89] M. R. Rychlik, "Periodic points of the billiard ball map in a convex domain", J. Differential Geom. 30 (1989), 191-205. https://doi.org/10.4310/jdg/1214443290

[Saf89] Yu. G. Safarov, "Exact asymptotics of the spectrum of a boundary value problem, and periodic billiards", Math. USSR Izv. 33 (1989), 553-573. https://doi.org/10.1070/IM1989v033n03ABEH000856

[Sto91] L. Stojanov, "Note on the periodic points of the billiard", J. Differential Geom. 34 (1991), 835-837. https://doi.org/10.4310/jdg/1214447542

[SW20] A. Strohmaier, A. Waters, "Geometric and obstacle scattering at low energy", Comm. Partial Differential Equations 45 (2020), 1451-1511. https://doi.org/10.1080/03605302.2020.1774898

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Vai89] B. R. Vainberg, "Asymptotic Methods in Equations of Mathematical Physics", Gordon and Breach, New York, 1989 (Russian original: Moscow Univ. Press, 1982). https://doi.org/10.1201/9781003580423

[Vas08] A. Vasy, "Propagation of singularities for the wave equation on manifolds with corners", Ann. of Math. (2) 168 (2008), 749-812. https://doi.org/10.4007/annals.2008.168.749

[Vor94] Ya. B. Vorobets, "On the measure of the set of periodic points of a billiard", Math. Notes 55 (1994), 455-460. https://doi.org/10.1007/BF02110371

[Woj94] M. P. Wojtkowski, "Two applications of Jacobi fields to the billiard ball problem", J. Differential Geom. 40 (1994), 155-164. https://doi.org/10.4310/jdg/1214455290

[WP26a] P. Wu, Q. Peng, "Unconditional Ivrii Conjecture, Two-Term Weyl Laws, and Asymptotic Pólya Inequalities on Compact Flat and Hyperbolic Manifolds with Boundary", Zenodo preprint (2026), unrefereed. https://doi.org/10.5281/zenodo.25225557

[WP26b] P. Wu, Q. Peng, "A Uniform Perimeter Deficit for the Dirichlet Counting Function on Planar Convex Domains", Zenodo preprint (2026), unrefereed. https://doi.org/10.5281/zenodo.25319548

[WP26c] P. Wu, Q. Peng, "A Uniform High-Frequency Dirichlet Deficit and Three-Dimensional Pólya Bounds on Convex Bodies", Zenodo preprint (2026), unrefereed. https://doi.org/10.5281/zenodo.25321139

[Yaf92] D. R. Yafaev, "Mathematical Scattering Theory: General Theory", Translations of Mathematical Monographs 105, AMS, Providence, RI, 1992.

[Yaf07] D. R. Yafaev, "The Schrödinger operator: perturbation determinants, the spectral shift function, trace identities, and more", Funct. Anal. Appl. 41 (2007), 217-236; arXiv:math/0701301. https://doi.org/10.1007/s10688-007-0019-6

[Yaf10] D. R. Yafaev, "Mathematical Scattering Theory: Analytic Theory", Mathematical Surveys and Monographs 158, AMS, Providence, RI, 2010.

[Zwo12] M. Zworski, "Semiclassical Analysis", Graduate Studies in Mathematics 138, AMS, Providence, RI, 2012. https://doi.org/10.1090/gsm/138
