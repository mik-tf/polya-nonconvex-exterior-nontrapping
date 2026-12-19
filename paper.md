---
title: "Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants"
description: "Asymptotic Dirichlet Pólya bounds in all dimensions (d >= 2) for smooth weakly convex domains and exterior-nontrapping non-convex domains with large single-bounce shadow ratio (rho_1 > 100/119, sharpened to > 27/34), conditional on classical inside-outside duality and exterior scattering-phase asymptotics, with Lean 4 and C++17 verification."
author: "Michaël Perreault"
date: "2026-12-19"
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

**Abstract.** Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ domain with connected exterior $\Omega^c := \mathbb{R}^d \setminus \overline{\Omega}$ that is exterior-nontrapping in the Melrose-Sjöstrand sense (including every smooth weakly convex domain, with flat faces allowed, and every smooth strictly star-shaped domain). Conditional on the classical inside-outside spectral duality (Theorem 3) and two-term exterior scattering-phase asymptotics (Theorem 4), and without convexity, strict curvature, symmetry, or periodic-billiard hypotheses, we introduce the rational non-negative degree-2 minorant $P_2^+(x) := (1 - \cos(2\pi x))(\frac{9}{25} + \frac{1}{8}\cos(2\pi x) - \frac{3}{25}\sin(2\pi x))$ satisfying $0 \le P_2^+(x) \le \{x\}$, $P_2^+(0) = 0$, and mean $\bar{P}_2^+ = \frac{119}{400} > \frac{1}{4}$. Because $Q_2^+(k) := P_2^+(-\Theta(k)/(2\pi)) \ge 0$, its coherent-state trace drops the deep exterior, glancing set, and multi-bounce cavities with zero error via a single-bounce Gaussian beam lemma. Writing $\rho_1(\Omega)$ for the two-step single-bounce shadow ratio, we prove in all $d \ge 2$ (Theorem 1) that $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - (\frac{119}{100}\rho_1(\Omega) - 1) B_d(\Omega, k^2) + o(k^{d-1})$, giving strict asymptotic Dirichlet Pólya ($k \ge K_0(\Omega)$, non-effective) whenever $\rho_1(\Omega) > \frac{100}{119}$ (and $> \frac{27}{34}$ via a 3-square proof that Vaaler's $P_2 > -\frac{1}{14}$). This covers all smooth weakly convex domains and a $C^2$-open neighborhood of every smooth convex body. On smooth convex domains we prove $\Psi \circ \kappa = \beta^{-1} \circ \Psi$ and boundary constants $-B_d/2$ (all $d \ge 2$) and $-3 B_2/5$ ($d = 2$) independently of Ivrii's higher-period hypothesis (Theorem 2). The algebraic proofs and conditional assemblies are machine-checked in a standalone Lean 4 formalization of 3,405 lines and 33 theorems with zero unproved steps, corroborated by 2D boundary-element and 2D/3D ray-tracing computations.

**Keywords.** Pólya's conjecture; Dirichlet Laplacian; Weyl asymptotics; non-convex domains; weakly convex domains; exterior-nontrapping obstacles; exterior scattering; positive-operator minorants; Lean 4.

*Version 1.0.1, 2026-12-19. DOI: [doi:10.5281/zenodo.25428329](https://doi.org/10.5281/zenodo.25428329). This work is licensed under CC BY 4.0.*

# Introduction and Main Results {#sec.intro}

Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with $C^\infty$ boundary $\partial\Omega$ and connected exterior $\Omega^c := \mathbb{R}^d \setminus \overline{\Omega}$. Let $|\Omega| = \mathrm{Vol}_d(\Omega)$, $|\partial\Omega| = \mathrm{Vol}_{d-1}(\partial\Omega)$, $\omega_n := \pi^{n/2}/\Gamma(n/2 + 1)$ (volume of the unit ball $\mathbb{B}^n \subset \mathbb{R}^n$), and let
$$N_D(\Omega, k^2) := \#\big\{ j \ge 1 : \lambda_j^D(\Omega) \le k^2 \big\}$$
be the interior Dirichlet Laplacian eigenvalue counting function, counted with multiplicity. The leading Weyl volume term and second Weyl boundary term are
$$W_d(\Omega, k^2) := \frac{\omega_d |\Omega|}{(2\pi)^d}\, k^d, \qquad B_d(\Omega, k^2) := \frac{\omega_{d-1} |\partial\Omega|}{4(2\pi)^{d-1}}\, k^{d-1}.$$

## Prior Literature and Scope of Novelty {#sec.prior-art}

Recent progress on Pólya's conjecture for the Dirichlet Laplacian includes the all-$k$ resolution for Euclidean balls and circular sectors by N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher [FLPS23], semiclassical Riesz-mean inequalities ($\gamma < 1$) on convex domains by R. L. Frank and S. Larson [FL24], the planar all-$k$ strict Dirichlet Pólya theorem for all simply connected domains in $\mathbb{R}^2$ by Q. Tang and Z. Wang [TW26] (via planar conformal exhaustion), the strictly convex all-dimension asymptotic Dirichlet Pólya proof via exterior scattering and degree-2 Vaaler minorants by M. Perreault [Per26e] (relying on the strictly convex Kirchhoff parametrix of [MT85, GRI19]), and recent unrefereed Zenodo preprints by P. Wu and Q. Peng [WP26a, WP26b, WP26c] treating compact flat or hyperbolic manifolds and 2D and 3D convex bodies. A search of arXiv, OpenAlex, Crossref, Zenodo, GitHub, and the mathematical preprint aggregator Hexagon (hexagonmath.org) on 19 December 2026, together with the Lean Zulip archive, found no earlier proof or formalization of asymptotic Dirichlet Pólya bounds for $d \ge 3$ non-convex exterior-nontrapping domains or positive-operator minorants of the exterior scattering matrix.

Our contribution relative to this literature is the following:

1. **Planar $d = 2$ scope:** Every bounded open domain $\Omega \subset \mathbb{R}^2$ with connected exterior $\Omega^c$ is simply connected. Consequently, in dimension $d = 2$, the strict Pólya inequality $N_D(\Omega, k^2) < W_2(\Omega, k^2)$ of Theorem 1 and its corollaries is already covered (in stronger, all-$k$ form) by Q. Tang and Z. Wang [TW26]. In $d = 2$, Theorem 1 contributes the positive-operator scattering method and explicit one-sided two-term boundary constants, whereas Theorem 2(b)(2) contributes the sharpened two-term boundary constant $-3 B_2/5 + o(k)$, which is not implied by strict Pólya $N_D < W_2$ alone.
2. **Higher-dimensional $d \ge 3$ non-convex exterior-nontrapping domains:** Neither [TW26] (strictly planar), nor [FLPS23] (balls and sectors), nor [FL24] (Riesz means $\gamma < 1$ on convex domains), nor [Per26e] (strictly convex bodies with positive definite second fundamental form), nor [WP26a, WP26b, WP26c] (compact manifolds and 2D and 3D convex bodies) treats non-convex exterior-nontrapping domains in dimensions $d \ge 3$. Theorem 1 establishes asymptotic strict Dirichlet Pólya and explicit one-sided two-term boundary bounds in all dimensions $d \ge 3$ for smooth exterior-nontrapping non-convex domains (including strictly star-shaped domains) with $\rho_1(\Omega) > \frac{100}{119}$ (Theorem 1(a)) and $\rho_1(\Omega) > \frac{27}{34}$ (Theorem 1(b)).
3. **All-dimension $d \ge 2$ smooth weakly convex domains:** Corollary 1 removes strict convexity and positive-curvature hypotheses completely across all dimensions $d \ge 2$ (flat faces and vanishing sectional or Gaussian curvature allowed), without invoking the strictly convex Kirchhoff parametrix of [MT85, GRI19].
4. **Two-term boundary constants and positive-operator method:** Theorem 2(b) gives the sharpened two-term boundary constants $-B_d/2 + o(k^{d-1})$ in all $d \ge 2$ and $-3 B_2/5 + o(k)$ in $d = 2$ on smooth convex domains, and Lemmas 1 and 3 introduce the positive-semidefinite minorant operator $Q_2^+(k) \ge 0$ requiring only single-bounce transverse Gaussian beams.

## Relationship to Ivrii's Two-Term Weyl Law {#sec.ivrii}

Whenever a smooth bounded domain $\Omega \subset \mathbb{R}^d$ satisfies Ivrii's periodic-billiard measure-zero condition $\mu_{\mathrm{Liouville}}\big(\bigcup_{p \ge 1} \mathrm{Fix}(\beta^p)\big) = 0$, Ivrii's theorem [Ivr80] already yields the full two-term Weyl asymptotic
$$N_D(\Omega, k^2) = W_d(\Omega, k^2) - B_d(\Omega, k^2) + o(k^{d-1}),$$
whose boundary coefficient $-1$ is strictly stronger than $-(\frac{119}{100}\rho_1(\Omega) - 1)$ in Theorem 1(a), $-\frac{1}{3}$ in Corollary 1, $-\frac{1}{2}$ in Theorem 2(b)(1), and $-\frac{3}{5}$ in Theorem 2(b)(2). However, Ivrii's periodic-orbit condition remains open even for general smooth convex domains in $\mathbb{R}^2$ (for periods $p \ge 5$) and in $\mathbb{R}^d$, $d \ge 3$ (for periods $p \ge 4$), and is completely open for general non-convex domains. The contribution of Theorems 1 and 2(b) is independence from Ivrii's periodic-orbit hypothesis: Theorem 1 uses zero periodic-orbit hypotheses of any order $p \ge 3$, while Theorem 2(b) uses only the already-proved measure-zero theorems for periods $p = 3$ [Vor94] and $p = 4$ [GK12].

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
- The **strictly transverse single-bounce set** $\mathcal{I}_1 \subset T^* S^{d-1}$: the set of all $z = (\omega, \eta)$ such that: (i) $L(z)$ meets $\overline{\Omega}$ for the first time at a point $y_-(z) = \eta + t_-(z)\omega \in \partial\Omega$ (where $t_-(z) := \min\{t \in \mathbb{R} : \eta + t\omega \in \overline{\Omega}\}$) strictly transversely, that is, $\omega \cdot \nu(y_-(z)) < 0$; and (ii) the reflected outgoing open half-ray $\{y_-(z) + s\omega'(z) : s > 0\}$, where $\omega'(z) := \omega - 2(\omega \cdot \nu(y_-(z)))\nu(y_-(z))$, lies completely in $\Omega^c$.
- On $\mathcal{I}_1$, the **single-bounce classical scattering map** $\kappa: \mathcal{I}_1 \to T^* S^{d-1}$ is defined by $\kappa(\omega, \eta) := (\omega'(z), \pi_{\omega'(z)^\perp}(y_-(z)))$.
- The **backscattering set** $\Gamma_{\mathrm{back}} := \{(-\nu(y), \pi_{\nu(y)^\perp}(y)) : y \in \partial\Omega\} \subset T^* S^{d-1}$.
- The **two-step single-bounce non-backscattering set** $\mathcal{G}_2 := (\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)) \setminus \Gamma_{\mathrm{back}}$, and the **two-step single-bounce shadow ratio**
  $$\rho_1(\Omega) := \frac{\mathrm{Vol}_{2d-2}\big(\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)\big)}{\omega_{d-1}|\partial\Omega|} \in [0, \rho(\Omega)].$$

A bounded open $C^\infty$ domain $\Omega \subset \mathbb{R}^d$ with connected exterior $\Omega^c$ is called **exterior-nontrapping** (in the Melrose-Sjöstrand generalized-geodesic sense [MS78, MS82, Hor85]) if for every $R > 0$ there exists $T(R) < \infty$ such that no Melrose-Sjöstrand generalized broken bicharacteristic in $\overline{\Omega^c}$ remains inside $B_R \cap \overline{\Omega^c}$ for a time interval exceeding $T(R)$.

## Main Results {#sec.main-results}

```{=latex}
\begin{theorem}[All-Dimension Weakly Convex and Large-Shadow Exterior-Nontrapping Asymptotic Dirichlet Pólya]\label{thm:1}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ exterior-nontrapping domain with connected exterior $\Omega^c$. Without periodic-orbit hypotheses (assuming only the imported inside-outside spectral duality Theorem 3 and exterior scattering-phase asymptotic Theorem 4), and without any convexity, strict curvature, symmetry, or real-analyticity hypothesis:*

*(a) (Positive-operator $P_2^+$ bound; zero deep-exterior, glancing, or multi-bounce analysis): As $k \to \infty$,*
$$N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \left(\frac{119}{100}\,\rho_1(\Omega) - 1\right) B_d(\Omega, k^2) + o(k^{d-1}).$$
*Consequently, whenever $\rho_1(\Omega) > \frac{100}{119} \approx 0.84034$, there exists a finite (non-effective) threshold $K_0(\Omega) < \infty$ such that the strict Dirichlet Pólya inequality $N_D(\Omega, k^2) < W_d(\Omega, k^2)$ holds for all $k \ge K_0(\Omega)$.*

*(b) (Floor-controlled Vaaler $P_2$ bound; still zero multi-bounce periodicity hypothesis): Letting $m_2 := -\min_{x \in [0, 1]} P_2(x) < \frac{1}{14}$ denote the negative floor of the degree-2 Vaaler minorant $P_2$ (proved algebraically in Lemma 2), as $k \to \infty$,*
$$N_D(\Omega, k^2) \le W_d(\Omega, k^2) + \left(1 - \frac{4}{3}\,\rho_1(\Omega) + 4 m_2\big(\rho(\Omega) - \rho_1(\Omega)\big)\right) B_d(\Omega, k^2) + o(k^{d-1}).$$
*In particular, since $\rho(\Omega) \le 1$ and $m_2 < \frac{1}{14}$, strict asymptotic Dirichlet Pólya holds whenever $\rho_1(\Omega) > \frac{27}{34} \approx 0.79412$ (and with the numerical floor $m_2 \approx 0.070694$, whenever $\rho_1(\Omega) > 0.7937$).*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-1
label: CONDITIONAL
-->

Applying Theorem 1 to smooth convex bodies (where flat faces and vanishing curvature are permitted) and to strictly star-shaped non-convex domains yields two immediate corollaries.

```{=latex}
\begin{corollary}[All Smooth Weakly Convex Domains in All Dimensions $d \ge 2$]\label{cor:1}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ convex domain (flat boundary faces and vanishing sectional or Gaussian curvature allowed). Then $\Omega$ is strictly star-shaped about every interior point, hence exterior-nontrapping, and satisfies $\rho_1(\Omega) = \rho(\Omega) = 1$. Consequently, independently of Ivrii's periodic-orbit hypothesis (assuming Theorems 3 and 4), Theorem 1(a) gives $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \frac{19}{100} B_d(\Omega, k^2) + o(k^{d-1})$ and Theorem 1(b) gives $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \frac{1}{3} B_d(\Omega, k^2) + o(k^{d-1})$, so $N_D(\Omega, k^2) < W_d(\Omega, k^2)$ for all $k \ge K_0(\Omega)$ (non-effective).*

```{=latex}
\end{corollary}
```

<!-- statement
id: cor-1
label: CONDITIONAL
-->

```{=latex}
\begin{corollary}[Smooth Strictly Star-Shaped Non-Convex Domains in All Dimensions $d \ge 2$]\label{cor:2}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ domain that is strictly star-shaped about some $x_0 \in \Omega$, meaning $(x - x_0) \cdot \nu(x) \ge c_* > 0$ for all $x \in \partial\Omega$. Then $\Omega$ is strictly exterior-nontrapping with universal escape time $T(R) \le 2R$ (Lemma 5(b)). Thus Theorem 1(a) and Theorem 1(b) apply whenever $\rho_1(\Omega) > \frac{100}{119}$ (respectively $\frac{27}{34}$). In particular, since $\rho_1(\Omega) \to 1$ along $C^2$-convergent sequences of smooth domains approaching any smooth convex body $\Omega_0$ (proved explicitly in Section 8, yielding continuity of $\rho_1$ at $\Omega_0$ without requiring strict convexity), Theorem 1(a) and Theorem 1(b) apply to a $C^2$-open neighborhood (including non-convex perturbations) of every smooth convex body in $\mathbb{R}^d$ ($d \ge 2$).*

```{=latex}
\end{corollary}
```

<!-- statement
id: cor-2
label: CONDITIONAL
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

*(b) (Finite-$N$ sharpenings on smooth convex domains, independent of higher periodic-orbit hypotheses): Assuming Theorems 3 and 4, combining $p$-step Gaussian beam iteration (Lemma 4(4)) with exact Vaaler minorants $P_3$ and $P_4$ [Vaa85, Theorem 18] and the proved measure-zero theorems for 3-periodic and 4-periodic billiards [Vor94, GK12] yields:*
1. *For every $d \ge 2$ ($N = 3$, via Vorobets [Vor94]): $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \frac{1}{2}\, B_d(\Omega, k^2) + o(k^{d-1})$.*
2. *For $d = 2$ ($N = 4$, via Glutsyuk-Kudryashov [GK12]): $N_D(\Omega, k^2) \le W_2(\Omega, k^2) - \frac{3}{5}\, B_2(\Omega, k^2) + o(k)$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-2
label: CONDITIONAL
-->

**Scope Boundaries.** Theorems 1 and 2 are strictly asymptotic and non-effective ($k \ge K_0(\Omega)$) with an $o(k^{d-1})$ remainder: no explicit upper bound on $K_0(\Omega)$, no remainder rate sharper than $o(k^{d-1})$, and no all-$k$ Dirichlet Pólya inequality are claimed. Both theorems rely on the imported analytic results Theorem 3 (inside-outside duality), Theorem 4 (exterior scattering-phase asymptotics), and (for Theorem 1(b) and Theorem 2(b)) the nontrapping high-frequency Dirichlet-to-Neumann bound [BSW16, Theorem 1.6]. For deeply indented non-convex shapes whose two-step single-bounce ratio drops below the threshold (for example, the 5-lobe star $\varepsilon = 0.25$ with $\rho = 0.8960$ and $\rho_1 \approx 0.7172 < 0.7937$), our multi-bounce-free lower bound cannot conclude $N_D < W_d$ without analyzing multi-bounce cavities, even though numerical boundary-element computations show $\mathrm{Tr}(Q_2^+(k))/B_2 \approx 1.068 > 1$ remains strictly above $1$ at $k = 100.3$.

# Exact Inside-Outside Spectral Duality {#sec.duality}

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be any bounded open $C^\infty$ domain with connected exterior $\Omega^c$. Let $H_0 = -\Delta$ on $L^2(\mathbb{R}^d)$, let $R_0(k^2 + i0) := (-\Delta - k^2 - i0)^{-1}$ be the outgoing free resolvent, let $\gamma: H^1(\mathbb{R}^d) \to H^{1/2}(\partial\Omega)$ be the boundary trace, let $\mathcal{V}_k := \gamma R_0(k^2 + i0) \gamma^*: H^{-1/2}(\partial\Omega) \to H^{1/2}(\partial\Omega)$ be the single-layer boundary integral operator, and define the far-field restriction operator $\Gamma_0(k): H^{-1/2}(\partial\Omega) \to L^2(S^{d-1})$ by
$$(\Gamma_0(k) w)(\omega) := \frac{k^{(d-2)/2}}{\sqrt{2}\,(2\pi)^{(d-1)/2}} \int_{\partial\Omega} e^{-i k \omega \cdot y}\, w(y)\, dS(y).$$
Because $\mathrm{Im}\,R_0(k^2 + i0)(x, y) = \frac{k^{d-2}}{4(2\pi)^{d-1}} \int_{S^{d-1}} e^{i k \omega \cdot (x - y)}\, d\omega$, this prefactor satisfies $\mathrm{Im}\,\mathcal{V}_k = \frac{1}{2}\,\Gamma_0(k)^*\,\Gamma_0(k) \ge 0$ (see [Yaf10, BEL14]). For $k > 0$ with $k^2 \notin \sigma(H_{\mathrm{int}}^D)$, $\mathcal{V}_k: H^{-1/2}(\partial\Omega) \to H^{1/2}(\partial\Omega)$ is boundedly invertible and the unitary exterior Dirichlet scattering matrix $S(k)$ on $L^2(S^{d-1})$ is
$$S(k) = I - i\,\Gamma_0(k)\,\mathcal{V}_k^{-1}\,\Gamma_0(k)^*,$$
with $S(k) - I \in \mathfrak{S}_1(L^2(S^{d-1}))$ extending real-analytically in trace norm to all $k > 0$. The exterior Dirichlet scattering phase $s_{\mathrm{ext}}^D(\Omega, \lambda) \in C^\infty((0, \infty))$ is uniquely characterized by
$$\mathrm{Tr}\big((0 \oplus e^{-t H_{\mathrm{ext}}^D}) - e^{-t H_0}\big) = -\int_0^\infty t e^{-t\lambda}\, s_{\mathrm{ext}}^D(\Omega, \lambda)\, d\lambda \quad (\forall\, t > 0), \qquad \lim_{\lambda \to 0^+} s_{\mathrm{ext}}^D(\Omega, \lambda) = 0,$$
and satisfies the Birman-Krein determinant identity $\det S(k) = \exp\big(-2\pi i\, s_{\mathrm{ext}}^D(\Omega, k^2)\big)$ for all $k > 0$ [BK62, JK78, BGR82, GMWZ24].

```{=latex}
\begin{theorem}[Inside-Outside Spectral Duality for Smooth Bounded Domains in All $d \ge 2$; Imported]\label{thm:duality}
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
\begin{proof}[Proof summary (imported; no convexity used)]
```

This identity is established in [DS92, EP95, EP97, BMN08, Pus11, BEL14, BGLL15] and assembled in full for all $d \ge 2$ as Theorem 1 of [Per26e], using only smoothness and boundedness of $\partial\Omega$ plus connectedness of $\Omega^c$: (1) injectivity of $\mathcal{B}_k = \frac{1}{2}\Gamma_0^*\Gamma_0$ via Rellich's uniqueness theorem on connected $\Omega^c$ and absence of Dirichlet eigenvalues at $k^2$, yielding $1 \notin \sigma_p(S_\alpha(k))$ for all $\alpha \in (0, \infty]$; (2) locally uniform upper spectral gap near $1$ via Gårding's inequality for $\mathcal{A}_k = \mathrm{Re}\,\mathcal{V}_k$; (3) joint $\mathfrak{S}_1$-continuity of $(k, \alpha) \mapsto S_\alpha(k) - I$; (4) heat-trace identification $\xi(\lambda; H_\infty, H_0) = s_{\mathrm{ext}}^D(\Omega, \lambda) - N_D(\Omega, \lambda)$ and low-energy normalization via enclosing-ball monotonicity [GKS95, Kat78, JK78, McG13, SW20]; and (5) $m$-th power resolvent $\mathfrak{S}_1$-continuity at $m := \lfloor d/2 \rfloor + 1 > d/2$ combined with the Birman-Krein invariance principle [BK62, BY93, Yaf92] to force the integer ambiguity $n_J(\alpha) \equiv n_J(0) = 0$.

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

# Classical Exterior Scattering-Phase Asymptotics {#sec.scattering-phase}

Because the $t = 0$ heat and wave trace singularity is local on $\partial\Omega$, the two-term exterior Dirichlet scattering-phase asymptotic holds with the true boundary area $|\partial\Omega|$ for every smooth bounded exterior-nontrapping obstacle in every dimension $d \ge 2$, with zero convexity hypothesis.

```{=latex}
\begin{theorem}[Classical Two-Term Exterior Scattering-Phase Asymptotic; Imported]\label{thm:phase}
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
\begin{proof}[Source summary (imported)]
```

For $d \ge 3$, Petkov and Popov [PP82, Theorem 1] and Melrose [Mel88] establish the two-term expansion $s_{\mathrm{ext}}^D = W_d + B_d + O(k^{d-2})$ for smooth exterior-nontrapping obstacles. Across all dimensions $d \ge 2$ (odd and even, including $d = 2$), Robert [Rob94, Rob96], Christiansen [Chr98], McGillivray [McG13], Strohmaier and Waters [SW20], and Galkowski, Marchand, Wang, and Zworski [GMWZ24] establish the same two-term asymptotic up to the low-energy normalization. In even dimensions ($d = 2$ in particular), the low-energy logarithmic branch at $k \to 0^+$ contributes at most $O(1)$ [McG13, SW20], which is absorbed into the $o(k^{d-1})$ remainder.

```{=latex}
\end{proof}
```

Because the literature uses two opposite sign conventions for the scattering phase ($\det S(k) = e^{-2\pi i s_{\mathrm{ext}}^D}$ versus $\sigma(k) = \frac{1}{2\pi i}\log\det S(k)$), Table 1 records the primary sources and exact sign reconciliation across odd and even dimensions.

| Dim. | Primary Sources | Asymptotic Statement | Sign Reconciliation |
|----------|----------------------|----------------------------------|------------------------|
| $d \ge 3$ | Petkov-Popov [PP82, Thm. 1]; Melrose [Mel88] | $s_+ = W_d + B_d + O(k^{d-2})$ (smooth exterior-nontrapping) | [PP82] uses $e^{-2\pi i s_+} = \det S_+$, giving $s_{\mathrm{ext}}^D = s_+$ |
| All $d \ge 2$ | Robert [Rob94, Rob96]; Christiansen [Chr98]; McGillivray [McG13]; Strohmaier-Waters [SW20]; GMWZ [GMWZ24] | $\sigma = -W_d - B_d + o(k^{d-1})$ with $\sigma(0) = 0$ | [GMWZ24] uses $\sigma = \frac{1}{2\pi i}\log\det S$, so $s_{\mathrm{ext}}^D = -\sigma$ |

: Primary literature sources and sign-convention reconciliation for the two-term exterior Dirichlet scattering-phase asymptotic (Theorem 4).

Both sign conventions in Table 1 agree on the positive boundary coefficient $+B_d(\Omega, k^2)$ in $s_{\mathrm{ext}}^D(\Omega, k^2) = W_d(\Omega, k^2) + B_d(\Omega, k^2) + o(k^{d-1})$ across all dimensions $d \ge 2$.

# Positive-Operator Coherent-State Lower Bound {#sec.positive-operator}

For every $k > 0$, define the self-adjoint operator $Q_2^+(k)$ on $L^2(S^{d-1})$ by
$$Q_2^+(k) := \sum_{p=1}^2 a_p^+\left(I - \frac{S(k)^p + (S(k)^*)^p}{2}\right) + \sum_{p=1}^2 b_p^+\,\frac{S(k)^p - (S(k)^*)^p}{2i},$$
where $a_1^+ = \frac{47}{200}$, $a_2^+ = \frac{1}{16}$, $b_1^+ = \frac{3}{25}$, $b_2^+ = -\frac{3}{50}$. Fix a smooth cutoff $\chi \in C_c^\infty([0, \infty); [0, 1])$ supported in $[0, 1/2]$ with $\chi \equiv 1$ on $[0, 1/4]$. For each $z = (\omega_0, \eta_0) \in T^* S^{d-1}$ and $k \ge 16$, define the $L^2$-normalized Gaussian coherent state on $S^{d-1}$:
$$\phi_z(\omega; k) = \phi_{\omega_0, \eta_0}(\omega; k) := A_k\, \chi\big(k^{1/4}|\omega - \omega_0|\big)\, e^{-i k \eta_0 \cdot (\omega - \omega_0)}\, e^{-\frac{k}{2}|\omega - \omega_0|^2}, \qquad A_k := \left(\frac{k}{\pi}\right)^{(d-1)/4}.$$

```{=latex}
\begin{lemma}[Positive-Operator Coherent-State Lower Bound and Exact Frame Bound on $S^{d-1}$]\label{lem:frame}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ domain with connected exterior $\Omega^c$. Then:*
1. *(Trace-class positivity and all-$k$ duality bound): For every $k > 0$ (including interior Dirichlet eigenvalues $k^2 \in \sigma(H_{\mathrm{int}}^D)$), $Q_2^+(k) \in \mathfrak{S}_1(L^2(S^{d-1}))$ is self-adjoint and positive semidefinite ($Q_2^+(k) \ge 0$), and $N_D(\Omega, k^2) \le s_{\mathrm{ext}}^D(\Omega, k^2) - \mathrm{Tr}(Q_2^+(k))$.*
2. *(Exact $O(d)$-invariant coherent-state frame operator and trace formula): For $k \ge 16$, there is a scalar constant $c_k = (\frac{k}{2\pi})^{d-1}(1 + O(k^{-1}))$ (independent of $z$) such that $\|\phi_z\|_{L^2(S^{d-1})}^2 = 1 + O(k^{-1})$ uniformly in $z \in T^* S^{d-1}$ and the global frame operator satisfies the exact identity $A_{T^* S^{d-1}} := c_k \int_{T^* S^{d-1}} |\phi_z\rangle\langle \phi_z|\, dz = I$. Consequently, for every measurable subset $K \subset T^* S^{d-1}$, the restricted frame operator $A_K := c_k \int_K |\phi_z\rangle\langle \phi_z|\, dz$ satisfies $0 \le A_K \le I$, and for every $T \in \mathfrak{S}_1(L^2(S^{d-1}))$, $\mathrm{Tr}(T) = c_k \int_{T^* S^{d-1}} \langle \phi_z, T \phi_z \rangle_{L^2(S^{d-1})}\, dz$.*
3. *(One-line subset drop with zero error): For every measurable subset $K \subset T^* S^{d-1}$ and every $k \ge 16$,*
   $$\mathrm{Tr}\big(Q_2^+(k)\big) \ge c_k \int_K \langle \phi_z,\, Q_2^+(k) \phi_z \rangle_{L^2(S^{d-1})}\, dz,$$
   *where under $\langle u, v \rangle_{L^2} = \int \overline{u} v$ the integrand expands explicitly as*
   $$\begin{aligned}
   \langle \phi_z,\, Q_2^+(k) \phi_z \rangle &= \frac{119}{400}\|\phi_z\|_{L^2}^2 - a_1^+ \mathrm{Re}\langle \phi_z, S(k)\phi_z \rangle + b_1^+ \mathrm{Im}\langle \phi_z, S(k)\phi_z \rangle \\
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

*(1)* Since $S(k) - I \in \mathfrak{S}_1(L^2(S^{d-1}))$, all four differences $I - S$, $I - S^*$, $I - S^2$, and $I - (S^*)^2$ lie in $\mathfrak{S}_1$, so $Q_2^+(k) \in \mathfrak{S}_1$ is self-adjoint and depends continuously on $k > 0$ in $\mathfrak{S}_1$-norm. Diagonalizing the unitary operator $S(k)$ in an orthonormal eigenbasis $\{e_m\}_{m=1}^\infty$ with $S(k) e_m = e^{i\theta_m(k)} e_m$ ($\theta_m \in (-2\pi, 0]$), setting $x_m := -\theta_m(k)/(2\pi)$ gives $Q_2^+(k) e_m = P_2^+(x_m) e_m$. By Lemma 1(2), $P_2^+(x_m) \ge 0$ for every $m$ (including $\theta_m = 0$, where $P_2^+(0) = 0$), so for all $f \in L^2(S^{d-1})$,
$$\langle f, Q_2^+(k) f \rangle = \sum_{m=1}^\infty P_2^+(x_m)\, |\langle e_m, f \rangle|^2 \ge 0.$$
For $k^2 \notin \sigma(H_{\mathrm{int}}^D)$, Lemma 1(3) and Theorem 3 yield $\mathrm{Tr}(Q_2^+(k)) = \sum_{m=1}^\infty P_2^+(x_m) \le \sum_{m=1}^\infty \{x_m\} = s_{\mathrm{ext}}^D(\Omega, k^2) - N_D(\Omega, k^2)$. Taking $k_n \downarrow k_0$ with $k_n^2 \notin \sigma(H_{\mathrm{int}}^D)$ extends the bound to all $k_0 > 0$ by right-continuity of $N_D$, smoothness of $s_{\mathrm{ext}}^D$, and $\mathfrak{S}_1$-continuity of $Q_2^+$.

*(2)* Following standard semiclassical coherent-state frame constructions on compact manifolds (cf. [Zwo12, Ch. 13], [CR12]), orthogonal projection $x' = \pi_{\omega_0^\perp}(\omega')$ on the hemisphere $\{\omega' \cdot \omega_0 > 0\}$ gives $d\omega' = dx'/\sqrt{1 - |x'|^2}$ and $|\omega' - \omega_0|^2 = |x'|^2 + \frac{1}{4}|x'|^4 + O(|x'|^6)$, so $\|\phi_z\|_{L^2}^2 = 1 + O(k^{-1})$ uniformly in $z$. For any $f \in C^\infty(S^{d-1})$, Fourier inversion in $\eta_0 \in \omega_0^\perp$ yields
$$\int_{\omega_0^\perp} \phi_{\omega_0, \eta_0}(\omega)\, \langle \phi_{\omega_0, \eta_0}, f \rangle_{L^2(S^{d-1})}\, d\eta_0 = A_k^2 \left(\frac{2\pi}{k}\right)^{d-1} \frac{\chi(k^{1/4}|\omega - \omega_0|)^2 e^{-k|\omega - \omega_0|^2}}{\omega \cdot \omega_0}\, f(\omega).$$
Integrating over $\omega_0 \in S^{d-1}$, $O(d)$-invariance makes $J_k := \int_{S^{d-1}} \frac{\chi(k^{1/4}|\omega - \omega_0|)^2 e^{-k|\omega - \omega_0|^2}}{\omega \cdot \omega_0}\, d\omega_0 = (\frac{\pi}{k})^{(d-1)/2}(1 + O(k^{-1}))$ strictly independent of $\omega$ and strictly positive for all $k \ge 16$ (since $|\omega - \omega_0| \le \frac{1}{4}$ implies $\omega \cdot \omega_0 \ge \frac{31}{32} > 0$). Setting $c_k := (A_k^2 (2\pi/k)^{d-1} J_k)^{-1} = (\frac{k}{2\pi})^{d-1}(1 + O(k^{-1}))$ yields $A_{T^* S^{d-1}} = I$ identically, hence $0 \le A_K \le I$ for every measurable $K \subset T^* S^{d-1}$. Expanding any $T \in \mathfrak{S}_1$ by its singular-value decomposition and applying Fubini-Tonelli yields $\mathrm{Tr}(T) = c_k \int_{T^* S^{d-1}} \langle \phi_z, T \phi_z \rangle\, dz$.

*(3)* Because $Q_2^+(k) \ge 0$, every $z \in T^* S^{d-1}$ satisfies $\langle \phi_z, Q_2^+(k)\phi_z \rangle \ge 0$. Dropping the non-negative integral over $T^* S^{d-1} \setminus K$ (which contains the entire deep exterior, the entire glancing and gliding set $\Sigma_{\mathrm{glanc}}$, and all multi-bounce cavities) yields $\mathrm{Tr}(Q_2^+(k)) \ge c_k \int_K \langle \phi_z, Q_2^+(k)\phi_z \rangle\, dz$ with zero error. Antilinearity in the first slot gives $\langle \phi_z, (S^*)^p \phi_z \rangle = \overline{\langle \phi_z, S^p \phi_z \rangle}$, producing the stated expansion.

```{=latex}
\end{proof}
```

# Self-Contained Transverse Gaussian Beam Reflection {#sec.gaussian-beams}

Lemma 4 removes the strictly convex Kirchhoff parametrix of [MT85, GRI19]. On any compact $K \subset \mathcal{G}_2 = (\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)) \setminus \Gamma_{\mathrm{back}}$, we construct an explicit incoming, shadow, and reflected 1-bounce Ralston Gaussian beam parametrix [Ral82, Pop02] whose error is controlled directly by the exterior-nontrapping resolvent bound [Mor75, MRS77, Vai89, BSW16], yielding uniform superpolynomial decay $O_K(k^{-\infty})$ of $\langle \phi_z, S(k)^p \phi_z \rangle$ for $p = 1, 2$ without any convexity or curvature assumption, and an explicit $p$-step induction on smooth convex domains.

```{=latex}
\begin{lemma}[Self-Contained 1-Bounce and $p$-Step Transverse Gaussian Beam Reflection]\label{lem:beams}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be any bounded open $C^\infty$ exterior-nontrapping domain with connected exterior $\Omega^c$.*
1. *(Openness and smoothness): The sets $\mathcal{I}_1$ and $\mathcal{G}_2 = (\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)) \setminus \Gamma_{\mathrm{back}}$ are open in $T^* S^{d-1}$, and $\kappa: \mathcal{I}_1 \to T^* S^{d-1}$ is $C^\infty$.*
2. *(Single-bounce Gaussian beam approximation): For any compact subset $K' \subset \mathcal{I}_1$ and any $\delta \in (0, 1/4)$, there exist a threshold $k_0(K') \ge 16$ and an explicit family of functions $A_1(\cdot; z_0, k) \in C^\infty(S^{d-1})$ ($z_0 \in K'$, $k \ge k_0(K')$) such that, for every integer $N \ge 1$, uniformly for all $z_0 \in K'$ and $k \ge k_0(K')$,*
   $$S(k)\phi_{z_0} = A_1(\cdot; z_0, k) + E_1(\cdot; z_0, k), \qquad \|E_1(\cdot; z_0, k)\|_{L^2(S^{d-1})} \le C_{N, K'}\, k^{-N},$$
   *and uniformly for all $z_0 \in K'$, all $k \ge k_0(K')$, and all $z' = (\omega', \eta') \in T^* S^{d-1}$ with $\mathrm{dist}(z', \kappa(z_0)) > k^{-1/2 + \delta}$,*
   $$\big|\langle \phi_{z'},\, A_1(\cdot; z_0, k) \rangle_{L^2(S^{d-1})}\big| \le C_{N, K', \delta}\, k^{-N} (1 + |\eta'|)^{-N}.$$
3. *(Uniform vanishing of diagonal matrix elements on $K \subset \mathcal{G}_2$): For every compact subset $K \subset \mathcal{G}_2$, $\sup_{z \in K} |\langle \phi_z, S(k)\phi_z \rangle| = O_K(k^{-\infty})$ and $\sup_{z \in K} |\langle \phi_z, S(k)^2\phi_z \rangle| = O_K(k^{-\infty})$ as $k \to \infty$, and consequently $\langle \phi_z, Q_2^+(k)\phi_z \rangle = \frac{119}{400} + O_K(k^{-1})$ uniformly for $z \in K$.*
4. *(Arbitrary finite $p$-step iteration on convex domains): If $\Omega$ is smooth and convex (so $\mathcal{I}_1 = \mathcal{I}$ and $\kappa(\mathcal{I}) = \mathcal{I}$), then for every fixed integer $p \ge 1$ and every compact $K \subset \mathcal{I} \setminus \bigcup_{j=1}^p \mathcal{P}'_j$, $\sup_{z \in K} |\langle \phi_z, S(k)^p \phi_z \rangle| = O_{K, p}(k^{-\infty})$ as $k \to \infty$.*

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

Let $R_\Omega := \max_{y \in \partial\Omega} |y|$.

*Step 1 (Openness of $\mathcal{I}_1$ and $\mathcal{G}_2$, smoothness of $\kappa$).* Fix $z_0 = (\omega_0, \eta_0) \in \mathcal{I}_1$ with first impact point $y_0 = y_-(z_0) = \eta_0 + t_0\omega_0 \in \partial\Omega$ and $\omega_0 \cdot \nu(y_0) < 0$. By the Implicit Function Theorem applied to a local boundary-defining function near $y_0$, there is a neighborhood $U_0$ of $z_0$ and a unique smooth map $z \mapsto (t(z), y(z)) \in \mathbb{R} \times \partial\Omega$ with $y(z) = \eta + t(z)\omega$, $t(z_0) = t_0$, $y(z_0) = y_0$, and $\omega \cdot \nu(y(z)) < 0$ on $U_0$. Pick $\delta > 0$ so the local segments $\{y_0 + s\omega_0 : -\delta \le s < 0\}$ and $\{y_0 + s\omega'_0 : 0 < s \le \delta\}$ stay in $\Omega^c$. Because $z_0 \in \mathcal{I}_1$, the closed half-rays $\{y_0 + s\omega_0 : s \le -\delta\}$ and $\{y_0 + s\omega'_0 : s \ge \delta\}$ lie at positive distance from compact $\overline{\Omega}$. Shrinking $U_0$ keeps both half-rays strictly disjoint from $\overline{\Omega}$ while maintaining strict transversality on the local $\delta$-segments, so $U_0 \subset \mathcal{I}_1$ and $\kappa: \mathcal{I}_1 \to T^* S^{d-1}$ is $C^\infty$. Since $\Gamma_{\mathrm{back}}$ is compact, $\mathcal{G}_2 = (\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)) \setminus \Gamma_{\mathrm{back}}$ is open.

*Step 2 (Exact Herglotz wave packet and far-field relation).* For $f \in L^2(S^{d-1})$, define the incoming Herglotz wave function
$$v_f(x) := \frac{k^{(d-2)/2}}{\sqrt{2}\,(2\pi)^{(d-1)/2}} \int_{S^{d-1}} e^{i k \omega \cdot x}\, f(\omega)\, d\omega \qquad (x \in \mathbb{R}^d),$$
solving $(\Delta + k^2) v_f = 0$ with $v_f|_{\partial\Omega} = \Gamma_0(k)^* f$. By stationary phase on $S^{d-1}$ as $r = |x| \to \infty$ ($x = r\theta$),
$$v_f(r\theta) \sim \frac{1}{\sqrt{2k}\, r^{(d-1)/2}}\left(e^{i\left(kr - \frac{\pi}{4}(d-1)\right)} f(\theta) + e^{-i\left(kr - \frac{\pi}{4}(d-1)\right)} f(-\theta)\right).$$
Letting $u_{\mathrm{sc}}$ be the unique outgoing solution to $(\Delta + k^2) u_{\mathrm{sc}} = 0$ in $\Omega^c$ with $u_{\mathrm{sc}}|_{\partial\Omega} = -v_f|_{\partial\Omega}$, the outgoing free Green's function $G_k(x - y) = \frac{i}{4}(\frac{k}{2\pi|x-y|})^{(d-2)/2} H_{(d-2)/2}^{(1)}(k|x - y|)$ yields $u_{\mathrm{sc}}(r\theta) \sim \frac{e^{i\left(kr - \frac{\pi}{4}(d-1)\right)}}{\sqrt{2k}\, r^{(d-1)/2}} ((S(k) - I) f)(\theta)$ as $r \to \infty$. Denoting by $\mathcal{F}[u] \in L^2(S^{d-1})$ the far-field amplitude of any outgoing solution normalized by $u(r\theta) \sim \frac{e^{i\left(kr - \frac{\pi}{4}(d-1)\right)}}{\sqrt{2k}\, r^{(d-1)/2}} \mathcal{F}[u](\theta)$, we have $S(k) f = f + \mathcal{F}[u_{\mathrm{sc}}]$ and, for every $g \in C_c^\infty(\mathbb{R}^d)$,
$$\mathcal{F}\big[R_0(k^2 + i0) g\big](\theta) = i\,\frac{k^{(d-2)/2}}{\sqrt{2}\,(2\pi)^{(d-1)/2}} \int_{\mathbb{R}^d} e^{-i k \theta \cdot y}\, g(y)\, dy.$$

*Step 3 (Incoming Herglotz Gaussian beam and explicit slanted-cone shadow killer).* Fix compact $K' \subset \mathcal{I}_1$. By Step 1 and compactness, there exist constants $c_0, \rho_0, \delta_1, \delta_{\mathrm{end}}, r_{\mathrm{tube}} > 0$ ($r_{\mathrm{tube}} < \rho_0/4$) and $R_2 > 4 R_\Omega + 4$ such that for every $z_0 = (\omega_0, \eta_0) \in K'$ with $y_0 = y_-(z_0)$ and $\omega'_0 = \omega'(z_0)$: (i) $-\omega_0 \cdot \nu(y) \ge c_0/2 > 0$ and $\omega'_0 \cdot \nu(y) \ge c_0/2 > 0$ uniformly on $\partial\Omega \cap B_{\rho_0/2}(y_0)$; (ii) in coordinates $x = y_0 + t\omega_0 + x'$ ($x' \in \omega_0^\perp$), the closed cylinder $C_{\mathrm{trans}}(z_0) := \{y_0 + t\omega_0 + x' : \delta_1 \le t \le 2\delta_1,\; |x'| \le 2\rho_0\}$ lies strictly inside $\Omega$; and (iii) the $2 r_{\mathrm{tube}}$-tube around $\{y_0 + s\omega'_0 : 0 \le s \le s_{\mathrm{exit}}(z_0) + 3\}$ (where $s_{\mathrm{exit}}(z_0)$ exits $\partial B_{R_2}$) meets $\partial\Omega$ solely inside $B_{\rho_0/2}(y_0)$, while its entry end-cap $\{y_0 + s\omega'_0 + y_\perp : -2\delta_{\mathrm{end}} \le s \le -\delta_{\mathrm{end}},\; |y_\perp| \le 2 r_{\mathrm{tube}}\}$ lies strictly inside $\Omega$.

Complex stationary phase [Hor85, Vol. I, Theorem 7.7.5] evaluates $v_{\phi_{z_0}}(x)$ for $k \ge k_0(K')$ inside $\{|x| \le R_2 + 2,\; |x'| \le \rho_0\}$ as an incoming Gaussian beam up to $O_{K'}(k^{-\infty})$, namely
$$v_{\phi_{z_0}}(x) = e^{i k \Phi_{\mathrm{in}}(x; z_0)} \sum_{j=0}^{M} k^{-j} a_{j,\mathrm{in}}(x; z_0) + O_{M, K'}(k^{-M}),$$
with $\nabla\Phi_{\mathrm{in}}(y_0) = \omega_0$ and $\mathrm{Im}\,D_\perp^2 \Phi_{\mathrm{in}}(y_0) = \frac{1}{1 + \tilde t_0^2} I_{d-1} > 0$. Define the smooth slanted-cone shadow cutoff $\chi_{\mathrm{shad}}(x; z_0) := \psi_1(t)\, \psi_2(|x'|/(\rho_0 + \beta_0 \sqrt{1 + t^2}))$ with $\beta_0 := \min(\frac{\rho_0}{2\sqrt{1 + 4\delta_1^2}}, \frac{1}{8})$, $\psi_1 = 0$ on $(-\infty, \delta_1]$, $\psi_1 = 1$ on $[2\delta_1, \infty)$, $\psi_2 = 1$ on $[0, 1/2]$, $\psi_2 = 0$ on $[1, \infty)$, and set $u_{\mathrm{shad}}(x; z_0) := -\chi_{\mathrm{shad}}(x; z_0)\, v_{\phi_{z_0}}(x)$ in $\Omega^c$. Because $\mathrm{supp}(\psi_1'(t)\psi_2(\cdots)) \subset C_{\mathrm{trans}}(z_0) \subset \Omega$, all commutator derivatives in $\Omega^c$ occur where $|x'| \ge \frac{1}{2}(\rho_0 + \beta_0\sqrt{1 + t^2})$, so smooth non-stationary phase in $\omega$ gives $|(\Delta + k^2) u_{\mathrm{shad}}(x; z_0)| \le C_{N, K'} k^{-N}(1 + |x|)^{-N}$ for every $N \ge 1$ and $k \ge k_0(K')$. Moreover, $u_{\mathrm{shad}}$ is outgoing with far-field amplitude $\mathcal{F}[u_{\mathrm{shad}}] = -\phi_{z_0}$ (since $\chi_{\mathrm{shad}}(r\theta; z_0) = 1$ on a conic neighborhood of $\mathrm{supp}\,\phi_{z_0}$ for all sufficiently large $r$ and $k \ge k_0(K')$, and vanishes on the opposite hemisphere), and $(v_{\phi_{z_0}} + u_{\mathrm{shad}})|_{\partial\Omega}$ equals $v_{\phi_{z_0}}$ on $\partial\Omega \cap B_{\rho_0/2}(y_0)$ and is $O_{K'}(k^{-\infty})$ in $H^2(\partial\Omega \setminus B_{\rho_0/2}(y_0))$.

*Step 4 (1-bounce reflected Ralston Gaussian beam).* Fix any target order $N \ge 1$. In rotated boundary coordinates $(u', u_d)$ centered at $y_0$ with $\partial\Omega \cap B_{\rho_0/2}(y_0) = \{u_d = h(u')\}$, $h(0) = 0$, $\nabla h(0) = 0$, and real Hessian $H := D^2 h(0) = -II_{y_0}$, introduce reflected ray coordinates $x = y_0 + s\omega'_0 + y_\perp$ ($y_\perp \in (\omega'_0)^\perp$). Matching $\Phi_{\mathrm{refl}}(u', h(u')) = \Phi_{\mathrm{in}}(u', h(u')) + O(|u'|^{2N+6})$ with $(\nabla\Phi_{\mathrm{refl}})^2 = 1 + O(|y_\perp|^{2N+5})$ and $\nabla\Phi_{\mathrm{refl}}(y_0) = \omega'_0$ uniquely determines the jet of $\Phi_{\mathrm{refl}}$ at $y_0$ since $\partial_{u_d}\Phi_{\mathrm{refl}}(0) = \omega'_0 \cdot \nu(y_0) \ge c_0 > 0$. Taking imaginary parts of $\partial_{u'}^2 \Phi_{\mathrm{refl}}(0) + (\omega'_0 \cdot \nu(y_0)) H = \partial_{u'}^2 \Phi_{\mathrm{in}}(0) + (\omega_0 \cdot \nu(y_0)) H$ cancels the real boundary curvature $H$ identically, yielding $\mathrm{Im}\,M(0) > 0$ for the transverse Hessian $M(0) := D_\perp^2\Phi_{\mathrm{refl}}(y_0)|_{(\omega'_0)^\perp}$. Along the reflected ray, the Riccati ODE $M'(s) + M(s)^2 = 0$ is solved globally without caustics by $M(s) = Z(s)^{-1}$ where $Z(s) := M(0)^{-1} + s I_{d-1}$. Since $\mathrm{Im}(M(0)^{-1}) < 0$ is strictly negative definite and $s I_{d-1}$ is real, every eigenvalue $\mu_j(s)$ of $Z(s)$ stays strictly in the open lower half-plane $\mathbb{C}_-$, so $\det Z(s) \neq 0$, $\mathrm{Im}\,M(s) \ge c_*(K', R_2) I_{d-1} > 0$, and the principal branch $(\det Z(s))^{-1/2} := \exp(-\frac{1}{2}\sum_{j=1}^{d-1} \log\mu_j(s))$ ($\arg\mu_j \in (-\pi, 0)$) is smooth everywhere and solves the leading transport ODE [Ral82, Sec. 2]. Solving the higher-order eikonal and transport ODEs up to $j = N + 2$ with Dirichlet data $a_j = -a_{j, \mathrm{in}}$ on $\partial\Omega$ and cutting off by $\chi_{\mathrm{tube}}(x; z_0) := \psi_{\mathrm{rad}}(|y_\perp|/r_{\mathrm{tube}})\psi_{\mathrm{end}}(s; z_0)$ (whose entry end-cap lies inside $\Omega$ and whose exit end-cap lies outside $B_{R_2 + 1}$, leaving only lateral derivatives where $\mathrm{Im}\,\Phi_{\mathrm{refl}} \ge \frac{1}{2} c_* r_{\mathrm{tube}}^2 > 0$) yields $u_{\mathrm{gb}}(x; z_0) := \chi_{\mathrm{tube}} e^{ik\Phi_{\mathrm{refl}}}\sum_{j=0}^{N+2} k^{-j} a_j$ satisfying $\|(\Delta + k^2) u_{\mathrm{gb}}\|_{L^2(B_{R_2+1} \cap \Omega^c)} = O_{N, K'}(k^{-N})$ and $\|(u_{\mathrm{gb}} + v_{\phi_{z_0}} + u_{\mathrm{shad}})|_{\partial\Omega}\|_{H^2(\partial\Omega)} = O_{N, K'}(k^{-N})$ uniformly on $K'$.

*Step 5 (Outgoing continuation and nontrapping resolvent error).* Fix $\eta_R \in C_c^\infty(\mathbb{R}^d; [0, 1])$ equal to $1$ on $B_{R_2}$ and $0$ outside $B_{R_2 + 1}$, let $A_R := \{R_2 \le |y| \le R_2 + 1\}$, and define
$$u_{\mathrm{refl}}(x; z_0) := \eta_R(x)\, u_{\mathrm{gb}}(x; z_0) + R_0(k^2 + i0)\big([\Delta, \eta_R]\, u_{\mathrm{gb}}(\cdot; z_0)\big)(x).$$
Then $(\Delta + k^2) u_{\mathrm{refl}} = \eta_R(\Delta + k^2) u_{\mathrm{gb}}$ has $L^2$-norm $O_{N, K'}(k^{-N})$. For $x \in \partial\Omega \subset B_{R_\Omega}$ and $y \in A_R \cap \mathrm{supp}\,u_{\mathrm{gb}}$, the total phase $\Psi_{\mathrm{back}}(y; x) = |x - y| + \Phi_{\mathrm{refl}}(y; z_0)$ has $\mathrm{Re}\,\nabla_y\Psi_{\mathrm{back}} \cdot \omega'_0 > 1$, so integration by parts gives $\|R_0(k^2 + i0)([\Delta, \eta_R] u_{\mathrm{gb}})\|_{H^2(\partial\Omega)} = O_{N, K'}(k^{-N})$. Outside $B_{R_2 + 1}$, $u_{\mathrm{refl}}$ is strictly outgoing with exact far-field amplitude
$$A_1(\theta; z_0, k) := \mathcal{F}[u_{\mathrm{refl}}(\cdot; z_0)](\theta) = i\,\frac{k^{(d-2)/2}}{\sqrt{2}\,(2\pi)^{(d-1)/2}} \int_{A_R} e^{-i k \theta \cdot y}\, \big([\Delta, \eta_R]\, u_{\mathrm{gb}}(\cdot; z_0)\big)(y)\, dy.$$
Setting $e := u_{\mathrm{sc}} - (u_{\mathrm{shad}} + u_{\mathrm{refl}})$, lifting the $O_{N, K'}(k^{-N})$ boundary trace by a $k$-independent extension operator, and applying the exterior-nontrapping cutoff resolvent estimate $\|\chi R_{\mathrm{ext}}(k^2 + i0)\chi\|_{L^2 \to L^2} \le C(\Omega, \chi) k^{-1}$ [Mor75, MRS77, MS78, MS82, Vai89, BSW16] together with Agmon's free weighted estimate [Agm75] yields $\|E_1(\cdot; z_0, k)\|_{L^2(S^{d-1})} := \|\mathcal{F}[e]\|_{L^2(S^{d-1})} \le C_{N, K'} k^{-N}$ uniformly on $K'$ for $k \ge k_0(K')$, with $S(k)\phi_{z_0} = \phi_{z_0} - \phi_{z_0} + A_1 + E_1 = A_1 + E_1$.

*Step 6 (Exact pairing identity and uniform off-diagonal decay).* Fubini's theorem on $S^{d-1} \times A_R$ gives
$$\langle \phi_{z'},\, A_1(\cdot; z_0, k) \rangle_{L^2(S^{d-1})} = i \int_{A_R} \overline{v_{\phi_{z'}}(y)}\, \big([\Delta, \eta_R]\, u_{\mathrm{gb}}(\cdot; z_0)\big)(y)\, dy.$$
For $|\eta'| > 2 R_2 + 4$, smooth non-stationary phase in $\omega$ inside $v_{\phi_{z'}}$ yields $|\langle \phi_{z'}, A_1 \rangle| \le C_{N, K'} k^{-N}(1 + |\eta'|)^{-N}$. For $|\eta'| \le 2 R_2 + 4$ and $\mathrm{dist}(z', \kappa(z_0)) > k^{-1/2 + \delta}$, the combined phase $\Psi(y) := \Phi_{\mathrm{refl}}(y; z_0) - \overline{\Phi_{\mathrm{in}}(y; z')}$ satisfies $\mathrm{Im}\,\Psi(y) \ge c_3(\mathrm{dist}(y, L(\kappa(z_0)))^2 + \mathrm{dist}(y, L(z'))^2)$ and $\mathrm{Re}\,\nabla_y \Psi = \omega'_0 - \omega' + O(\mathrm{dist}(y, L(\kappa(z_0))) + \mathrm{dist}(y, L(z')))$. Thus at every $y \in A_R$, either $\mathrm{Im}\,\Psi(y) \ge c_5 k^{-1 + 2\delta}$ (exponential decay $O(e^{-c_5 k^{2\delta}})$) or $|\mathrm{Re}\,\nabla_y \Psi(y)| \ge c_4 k^{-1/2 + \delta}$ (repeated integration by parts gaining $k^{-2\delta}$ per step), proving Part (2).

*Step 7 (Proof of Parts (3) and (4): 2-step bound and explicit $p$-step induction).* For Part (3), let $K \subset \mathcal{G}_2$ be compact, pick a compact neighborhood $K' \subset \mathcal{I}_1$ of $K \cup \kappa(K)$ with $\delta_0 := \mathrm{dist}(K \cup \kappa(K), T^* S^{d-1} \setminus K') > 0$, and let $L_{K'} := \sup_{z \in K'} \|D\kappa(z)\| < \infty$. By Lemma 5(a) below, $\kappa(z) \neq z$ and $\kappa^2(z) \neq z$ on $\mathcal{G}_2$, so $d_K := \min_{z \in K} \min(\mathrm{dist}(z, \kappa(z)), \mathrm{dist}(z, \kappa^2(z))) > 0$. At $\delta = 1/8$, Part (2) gives $\sup_{z \in K} |\langle \phi_z, S(k)\phi_z \rangle| = O_K(k^{-\infty})$. Expanding $S(k) A_1(\cdot; z_0, k)$ via Lemma 3(2) into $B(\kappa(z_0), k^{-1/2+\delta})$ and its complement and applying Part (2) twice gives $\sup_{z \in K} |\langle \phi_z, S(k)^2\phi_z \rangle| = O_K(k^{-\infty})$, hence $\langle \phi_z, Q_2^+(k)\phi_z \rangle = \frac{119}{400} + O_K(k^{-1})$ uniformly on $K$.

For Part (4), assume $\Omega$ is smooth and convex, so $\mathcal{I}_1 = \mathcal{I}$ and $\kappa: \mathcal{I} \to \mathcal{I}$ is a $C^\infty$ diffeomorphism (Lemma 5(c), Theorem 2(a)). Fix an integer $p \ge 1$ and a compact subset $K \subset \mathcal{I} \setminus \bigcup_{j=1}^p \mathcal{P}'_j$. Choose a single compact neighborhood $K' \subset \mathcal{I}$ of $\bigcup_{m=0}^p \kappa^m(K)$ with $\delta_0 := \mathrm{dist}(\bigcup_{m=0}^p \kappa^m(K), T^* S^{d-1} \setminus K') > 0$, and let $L := \max(1, \sup_{z \in K'} \|D\kappa(z)\|) < \infty$. Because $K$ is compact and disjoint from the closed-in-$\mathcal{I}$ periodic set $\mathcal{P}'_p = \{z \in \mathcal{I} : \kappa^p(z) = z\}$ (whose measure vanishes whenever $\mu_{\mathrm{Liouville}}(\mathrm{Fix}(\beta^p)) = 0$), the separation $d_{K,p} := \min_{z \in K} \mathrm{dist}(z, \kappa^p(z)) > 0$ is strictly positive. Fix $\delta := 1/8$, set $r_m(k) := (2L)^m k^{-1/2+\delta}$ ($0 \le m \le p$), and take $k \ge k_0(K')$ large enough that $r_p(k) < \min(\delta_0/2, d_{K,p}/2)$. We prove by induction on $m = 1, \dots, p$ that for every $z_0 \in K$,
$$S(k)^m \phi_{z_0} = W_m(\cdot; z_0, k) + R_m(\cdot; z_0, k), \qquad \sup_{z_0 \in K} \|R_m(\cdot; z_0, k)\|_{L^2(S^{d-1})} = O_{K', m}(k^{-\infty}),$$
where for every $N \ge 1$, uniformly for $z_0 \in K$ and all $z' = (\omega', \eta')$ with $\mathrm{dist}(z', \kappa^m(z_0)) > r_m(k)$,
$$\big|\langle \phi_{z'}, W_m(\cdot; z_0, k) \rangle_{L^2(S^{d-1})}\big| \le C_{N, K', m}\, k^{-N}(1 + |\eta'|)^{-N}.$$
The base case $m = 1$ holds by Part (2) with $W_1 = A_1$, $R_1 = E_1$ since $r_1(k) = 2 L k^{-1/2+\delta} > k^{-1/2+\delta}$. Assume the statement holds for $m \in \{1, \dots, p - 1\}$. By unitarity of $S(k)$, $S(k)^{m+1}\phi_{z_0} = S(k) W_m(\cdot; z_0, k) + S(k) R_m(\cdot; z_0, k)$ with $\|S(k) R_m\|_{L^2} = \|R_m\|_{L^2} = O_{K', m}(k^{-\infty})$. Expanding $W_m$ via Lemma 3(2) and splitting $T^* S^{d-1}$ into $B_m := B(\kappa^m(z_0), r_m(k))$ and $B_m^c$ yields
$$\begin{aligned}
S(k) W_m(\cdot; z_0, k) &= W_{m+1}(\cdot; z_0, k) + c_k \int_{B_m} \langle \phi_{z'}, W_m \rangle\, E_1(\cdot; z', k)\, dz' \\
&\quad + c_k \int_{B_m^c} \langle \phi_{z'}, W_m \rangle\, S(k)\phi_{z'}\, dz',
\end{aligned}$$
where $W_{m+1}(\cdot; z_0, k) := c_k \int_{B_m} \langle \phi_{z'}, W_m \rangle\, A_1(\cdot; z', k)\, dz'$, and $R_{m+1}$ collects $S(k) R_m$ plus the last two integrals. Since $r_m(k) < \delta_0/2$, every $z' \in B_m$ lies inside $K' \subset \mathcal{I}$, where $|\langle \phi_{z'}, W_m \rangle| \le 2$ and $\|E_1(\cdot; z', k)\|_{L^2} = O_{K'}(k^{-\infty})$ uniformly, giving $O_{K', m}(k^{-\infty})$ for the second integral; the third integral is $O_{K', m}(k^{-\infty})$ by the induction hypothesis with $N \ge 2d + 2$ and $\|S(k)\phi_{z'}\|_{L^2} = 1 + O(k^{-1})$. Thus $\sup_{z_0 \in K} \|R_{m+1}\|_{L^2} = O_{K', m+1}(k^{-\infty})$ (errors accumulate only additively in $m \le p$, hence uniformly over $1 \le m \le N_{\max}$ for any fixed Vaaler degree $N_{\max}$). Moreover, for any $z' \in B_m$ the Lipschitz bound on $K'$ gives $\mathrm{dist}(\kappa(z'), \kappa^{m+1}(z_0)) \le L r_m(k)$, so any $z'' = (\omega'', \eta'')$ with $\mathrm{dist}(z'', \kappa^{m+1}(z_0)) > r_{m+1}(k) = 2 L r_m(k)$ satisfies $\mathrm{dist}(z'', \kappa(z')) \ge r_{m+1}(k) - L r_m(k) = L r_m(k) \ge k^{-1/2+\delta}$. Applying Part (2) to $\langle \phi_{z''}, A_1(\cdot; z', k) \rangle$ uniformly over $z' \in B_m \subset K'$ and integrating over $B_m$ yields $|\langle \phi_{z''}, W_{m+1}(\cdot; z_0, k) \rangle| \le C_{N, K', m+1} k^{-N}(1 + |\eta''|)^{-N}$, closing the induction. At $m = p$, since $\mathrm{dist}(z_0, \kappa^p(z_0)) \ge d_{K,p} > r_p(k)$ for every $z_0 \in K$, evaluating at $z'' = z_0$ gives $\sup_{z_0 \in K} |\langle \phi_{z_0}, S(k)^p \phi_{z_0} \rangle| = O_{K, p}(k^{-\infty})$.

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

*(b)* Translate so $x_0 = 0$, so $x \cdot \nu(x) \ge c_* > 0$ on $\partial\Omega$. Let $\gamma(t) = (q(t), v(t))$ ($|v(t)| = 1$) be any Melrose-Sjöstrand generalized broken bicharacteristic in $\overline{\Omega^c}$ [MS78, MS82, Hor85, Vol. III, Definition 24.3.7], set $M(t) := q(t) \cdot v(t)$, and let $\phi$ be the signed distance to $\partial\Omega$ ($\Omega^c = \{\phi > 0\}$, $\nabla\phi = +\nu$ on $\partial\Omega$). Along free flight, $M'(t) = |v(t)|^2 = 1$. At a transverse reflection $q(t) = x \in \partial\Omega$, $M(t^+) - M(t^-) = -2(v(t^-)\cdot \nu(x))(x \cdot \nu(x)) > 0$. At any gliding or grazing boundary point ($v(t)\cdot \nu(q(t)) = 0$), exterior gliding in $\overline{\Omega^c} = \{\phi \ge 0\}$ occurs only at locally concave boundary points of $\Omega$ ($D^2\phi(q)(v, v) \le 0$), where $v(t)$ is continuous and $\dot{v}(t^+) = \lambda(t)\nu(q(t))$ with $\lambda(t) = \max(-D^2\phi(q)(v, v), 0) \ge 0$; thus $M'_+(t) = 1 + \lambda(t)(q(t)\cdot \nu(q(t))) \ge 1$. At any accumulation point $t_*$ of transverse reflections [MS82, Hor85], the jump sizes are all positive and sum to a non-negative contribution. Hence $M(t) - t$ is non-decreasing everywhere, so $2R \ge M(t_2) - M(t_1) \ge t_2 - t_1$ while $q(t) \in B_R(0)$.

*(c)* Pick $x_0 \in \Omega$ with $B_r(x_0) \subset \Omega$. Supporting hyperplanes at every $x \in \partial\Omega$ satisfy $(x - x_0)\cdot \nu(x) \ge r > 0$, so $\Omega$ is strictly star-shaped. For every $z = (\omega, \eta) \in \mathcal{I}$, $L(z)$ meets the open convex set $\Omega$ at $y_{\mathrm{int}} = y_-(z) + t_0\omega$ ($t_0 > 0$), whence $t_0(\omega \cdot \nu(y_-(z))) = (y_{\mathrm{int}} - y_-(z))\cdot \nu(y_-(z)) < 0$, so $\omega \cdot \nu(y_-(z)) < 0$ strictly (even on flat faces), the reflected ray lies in the open exterior half-space $\subset \Omega^c$, and the backward reflected ray enters $\Omega$. Thus $\mathcal{I} = \mathcal{I}_1 = \mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)$, and Cauchy's surface area formula gives $\rho_1(\Omega) = \rho(\Omega) = 1$.

```{=latex}
\end{proof}
```

# Proofs of Theorems 1 and 2 {#sec.proofs}

## Proof of Theorem 1 and Corollaries 1 and 2 {#sec.proof-thm1}

```{=latex}
\begin{proof}[Proof of Theorem 1]
```

*(a) Positive-operator $P_2^+$ bound.* Fix $\varepsilon > 0$. By inner regularity on the open set $\mathcal{G}_2 = (\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)) \setminus \Gamma_{\mathrm{back}}$ and $\mathrm{Vol}_{2d-2}(\Gamma_{\mathrm{back}}) = 0$ (Lemma 5(a)), pick compact $K \subset \mathcal{G}_2$ with $\mathrm{Vol}_{2d-2}(K) \ge \omega_{d-1}|\partial\Omega|\,\rho_1(\Omega) - \varepsilon$. By Lemma 3(1)-(3) and Lemma 4(3),
$$\mathrm{Tr}\big(Q_2^+(k)\big) \ge c_k \int_K \langle \phi_z, Q_2^+(k)\phi_z \rangle\, dz = \frac{119}{400}\left(\frac{k}{2\pi}\right)^{d-1}\mathrm{Vol}_{2d-2}(K) + O_K(k^{d-2}).$$
Using $(\frac{k}{2\pi})^{d-1}\omega_{d-1}|\partial\Omega| = 4 B_d(\Omega, k^2)$ and letting $k \to \infty$ then $\varepsilon \downarrow 0$ yields $\mathrm{Tr}(Q_2^+(k)) \ge \frac{119}{100}\rho_1(\Omega) B_d(\Omega, k^2) - o(k^{d-1})$. Combining with Lemma 3(1) and Theorem 4 gives
$$N_D(\Omega, k^2) \le W_d(\Omega, k^2) - \left(\frac{119}{100}\,\rho_1(\Omega) - 1\right) B_d(\Omega, k^2) + o(k^{d-1}),$$
which forces $N_D(\Omega, k^2) < W_d(\Omega, k^2)$ for all $k \ge K_0(\Omega)$ whenever $\rho_1(\Omega) > \frac{100}{119}$.

*(b) Floor-controlled Vaaler $P_2$ bound.* Let $Q_2(k) := P_2(-\Theta(k)/(2\pi)) \in \mathfrak{S}_1(L^2(S^{d-1}))$ (mean $\bar{P}_2 = \frac{1}{3}$, global floor $Q_2(k) \ge -m_2 I$ with $m_2 < \frac{1}{14}$ by Lemma 2). By Theorem 3, Vaaler [Vaa85, Theorem 18], and right-continuity, $N_D \le s_{\mathrm{ext}}^D - \mathrm{Tr}(Q_2)$. Since $\partial\mathcal{I} \subset \Sigma_{\mathrm{glanc}}$ is compact with $\mathrm{Vol}_{2d-2}(\partial\mathcal{I}) = 0$, set $G_{\varepsilon_0} := \{z : \mathrm{dist}(z, \partial\mathcal{I}) < \varepsilon_0\}$ (with $\mathrm{Vol}_{2d-2}(G_{\varepsilon_0}) \to 0$ as $\varepsilon_0 \downarrow 0$) and split $\mathrm{Tr}(Q_2(k)) = c_k \int_{T^* S^{d-1}} \langle \phi_z, Q_2(k)\phi_z \rangle\, dz$ into four disjoint pieces:

1. On the deep exterior $(T^* S^{d-1} \setminus \mathcal{I}) \setminus G_{\varepsilon_0}$, smooth Herglotz non-stationary phase plus the nontrapping Dirichlet-to-Neumann bound $\|\Lambda_k^{\mathrm{ext}}\|_{H^1 \to L^2} \le C(\Omega) k$ [BSW16, Theorem 1.6] yields $\|(S(k) - I)\phi_z\|_{L^2} \le C_{M, \varepsilon_0} k^{-M}(1 + |\eta|)^{-M}$, contributing $O_{\varepsilon_0}(k^{-\infty})$.
2. On the collar $G_{\varepsilon_0}$, $\|Q_2(k)\| \le 1 + m_2$ gives $O(\mathrm{Vol}_{2d-2}(G_{\varepsilon_0}) k^{d-1})$.
3. On compact $K \subset \mathcal{G}_2 \setminus G_{\varepsilon_0}$, Lemma 4(3) gives $\langle \phi_z, Q_2(k)\phi_z \rangle = \frac{1}{3} + O_K(k^{-1})$.
4. On the remaining cavity $(\mathcal{I} \setminus G_{\varepsilon_0}) \setminus K$, $Q_2(k) \ge -m_2 I$ gives $\langle \phi_z, Q_2(k)\phi_z \rangle \ge -m_2(1 + O(k^{-1}))$.

Letting $k \to \infty$, then $K \uparrow \mathcal{G}_2 \setminus G_{\varepsilon_0}$, then $\varepsilon_0 \downarrow 0$ yields $\mathrm{Tr}(Q_2(k)) \ge 4(\frac{1}{3}\rho_1(\Omega) - m_2(\rho(\Omega) - \rho_1(\Omega))) B_d(\Omega, k^2) - o(k^{d-1})$, proving Theorem 1(b). At $\rho \le 1$ and $m_2 < \frac{1}{14}$, $\frac{4}{3}\rho_1 - \frac{2}{7}(1 - \rho_1) - 1 = \frac{34}{21}\rho_1 - \frac{27}{21} > 0 \iff \rho_1 > \frac{27}{34}$.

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
Taking the exterior derivative yields $\Psi^* \varpi_{\mathcal{B}} = -\varpi_{\mathrm{can}}$, preserving Liouville measure. For $(x, v) \in \mathcal{B}_{\mathrm{in}}$, set $(x_0, v_0) := \beta^{-1}(x, v)$, so $(x_0, x) \subset \Omega$ with $x - x_0 = t v_0$ ($t > 0$) and $v_0 = v - 2(v \cdot \nu(x))\nu(x)$. Applying $\kappa$ to $\Psi^{-1}(x, v) = (v, \pi_{v^\perp}(x))$ gives entry point $x$, reflected direction $\omega' = v_0$, and impact parameter $\eta' = \pi_{v_0^\perp}(x) = \pi_{v_0^\perp}(x_0)$, whose entry point is $x_0$. Hence $\Psi(\kappa(\Psi^{-1}(x, v))) = (x_0, v_0) = \beta^{-1}(x, v)$, so $\Psi \circ \kappa = \beta^{-1} \circ \Psi$ on all of $\mathcal{I}$ and $\mathrm{Vol}_{2d-2}(\mathcal{P}'_p) = \mu_{\mathrm{Liouville}}(\mathrm{Fix}(\beta^p))$ for every $p \ge 1$. Under $\mathrm{Vol}_{2d-2}(\mathcal{P}'_p) = 0$, combining Lemma 4(4) on compact $K \subset \mathcal{I} \setminus \mathcal{P}'_p$ with the deep-exterior decay and glancing-collar estimate of Theorem 1(b) gives $\mathrm{Tr}(I - S(k)^p) = 4 B_d(\Omega, k^2) + o(k^{d-1})$.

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

Conditional on the classical inside-outside spectral duality (Theorem 3) and exterior scattering-phase asymptotics (Theorem 4), Theorem 1 proves in every dimension $d \ge 2$ an asymptotic one-sided two-term Weyl upper bound and strict asymptotic Dirichlet Pólya inequality ($k \ge K_0(\Omega)$, non-effective) for smooth exterior-nontrapping domains whenever $\rho_1(\Omega) > \frac{100}{119}$ (via $P_2^+$) or $\rho_1(\Omega) > \frac{27}{34}$ (via floor-controlled Vaaler $P_2$), covering all smooth weakly convex domains with flat faces allowed (Corollary 1) and a $C^2$-open neighborhood of every smooth convex body (Corollary 2). Theorem 2 establishes the exact global anti-symplectic conjugacy $\Psi \circ \kappa = \beta^{-1} \circ \Psi$ on smooth convex domains and sharpens the asymptotic boundary constants to $-B_d/2 + o(k^{d-1})$ in all $d \ge 2$ and $-3 B_2/5 + o(k)$ in $d = 2$ without Ivrii's higher-period billiard hypothesis. No effective formula for $K_0(\Omega)$, no remainder rate sharper than $o(k^{d-1})$, no all-$k$ Pólya bound, and no bound for deeply indented obstacles with $\rho_1(\Omega) \le 27/34$ are claimed.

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

[DS92] E. Doron, U. Smilansky, "Semiclassical quantization of chaotic billiards: a scattering theory approach", Nonlinearity 5 (1992), 1055-1084. https://doi.org/10.1088/0951-7715/5/5/003

[EP95] J. P. Eckmann, C. A. Pillet, "Spectral duality for planar billiards", Comm. Math. Phys. 170 (1995), 283-313. https://doi.org/10.1007/BF02108330

[EP97] J. P. Eckmann, C. A. Pillet, "Zeta functions with Dirichlet and Neumann boundary conditions for exterior domains", Helv. Phys. Acta 70 (1997), 44-65.

[FL24] R. L. Frank, S. Larson, "Semiclassical inequalities for Dirichlet and Neumann Laplacians on convex domains", arXiv:2410.04769 (2024). https://arxiv.org/abs/2410.04769

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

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

[Sto91] L. Stojanov, "Note on the periodic points of the billiard", J. Differential Geom. 34 (1991), 835-837. https://doi.org/10.4310/jdg/1214447542

[SW20] A. Strohmaier, A. Waters, "Geometric and obstacle scattering at low energy", Comm. Partial Differential Equations 45 (2020), 1451-1511. https://doi.org/10.1080/03605302.2020.1774898

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Vai89] B. R. Vainberg, "Asymptotic Methods in Equations of Mathematical Physics", Gordon and Breach, New York, 1989 (Russian original: Moscow Univ. Press, 1982). https://doi.org/10.1201/9781003580423

[Vor94] Ya. B. Vorobets, "On the measure of the set of periodic points of a billiard", Math. Notes 55 (1994), 455-460. https://doi.org/10.1007/BF02110371

[Woj94] M. P. Wojtkowski, "Two applications of Jacobi fields to the billiard ball problem", J. Differential Geom. 40 (1994), 155-164. https://doi.org/10.4310/jdg/1214455290

[WP26a] P. Wu, Q. Peng, "Unconditional Ivrii Conjecture, Two-Term Weyl Laws, and Asymptotic Pólya Inequalities on Compact Flat and Hyperbolic Manifolds with Boundary", Zenodo preprint (2026), unrefereed. https://doi.org/10.5281/zenodo.25225557

[WP26b] P. Wu, Q. Peng, "A Uniform Perimeter Deficit for the Dirichlet Counting Function on Planar Convex Domains", Zenodo preprint (2026), unrefereed. https://doi.org/10.5281/zenodo.25319548

[WP26c] P. Wu, Q. Peng, "A Uniform High-Frequency Dirichlet Deficit and Three-Dimensional Pólya Bounds on Convex Bodies", Zenodo preprint (2026), unrefereed. https://doi.org/10.5281/zenodo.25321139

[Yaf92] D. R. Yafaev, "Mathematical Scattering Theory: General Theory", Translations of Mathematical Monographs 105, AMS, Providence, RI, 1992.

[Yaf10] D. R. Yafaev, "Mathematical Scattering Theory: Analytic Theory", Mathematical Surveys and Monographs 158, AMS, Providence, RI, 2010.

[Zwo12] M. Zworski, "Semiclassical Analysis", Graduate Studies in Mathematics 138, AMS, Providence, RI, 2012. https://doi.org/10.1090/gsm/138
