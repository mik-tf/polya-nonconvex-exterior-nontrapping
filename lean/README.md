# PolyaNonconvex (Standalone Lean 4 v4.36.0 Formalization)

Zero-Mathlib standalone Lean 4 (`v4.36.0`) package certifying the exact rational
algebra, algebraic non-negativity of `P_2^+`, exact algebraic lower floor
`P_2 >= -1/14`, all 8 exact special-angle sign/derivative inequalities and
algebraic endpoint inequalities feeding the MVT steps of Lemma 1, the scalar
positive-operator trace-drop step, and the conditional all-dimension (`d >= 2`)
master assemblies of Theorems 1(a), 1(b), and 2(b) of the accompanying paper.

## Modules (3,405 lines total)

- `PolyaNonconvex/OrderedField.lean` (849 lines): standalone `OrderedField` abstraction with `ofNatF`, `powF`, `maxF`, and constructive exact-rational model `ExactRat.Q`.
- `PolyaNonconvex/PositiveMinorant.lean` (1,717 lines):
  - exact rational identities for `P_2^+(x) = (1 - cos(2*pi*x)) * (9/25 + (1/8)cos(2*pi*x) - (3/25)sin(2*pi*x))`, Fourier equivalence (`a1+ = 47/200`, `a2+ = 1/16`, `b1+ = 3/25`, `b2+ = -3/50`), mean `119/400`, deficit `-19/100`, threshold `rho_1 > 100/119`;
  - purely algebraic non-negativity `p2p_nonneg` via Lagrange's identity and `1201/40000 <= (7/40)^2 < (9/25)^2`;
  - exact algebraic proof of `P_2(x) >= -1/14` (`m_2 < 1/14`, `vaalerP2_ge_neg_one_fourteenth`) via an explicit 3-square sum-of-squares certificate (`circle_quad_sos_nonneg`, `vaalerP2Rat_lower_bound`) plus exact perturbation bounds from `pi in [31415/10000, 31416/10000]` and `sqrt(3)^2 = 3`;
  - exact algebraic certification of all 8 special-angle sign/derivative inequalities (including both `0 < g'(7*pi/6)` and `g'(7*pi/6) <= 46/10000`, and `0 < g'(5*pi/12) <= 47/10000`) and the algebraic endpoint inequalities feeding both MVT critical-point estimates in Lemma 1 (`lemma1_special_angles_certified`);
  - exact Vaaler `N = 3, 4` mean and deficit identities (`3/8 -> -1/2`, `2/5 -> -3/5`) and the general floor-controlled `P_2` threshold (`p2_floor_general_deficit_pos`, `rho_1 > 27/34`).
- `PolyaNonconvex/PositiveOperatorAssembly.lean` (782 lines):
  - finite spectral positivity (`fin_psd_sum_nonneg`) and scalar positive-operator trace drop (`positive_operator_trace_drop`);
  - conditional master assembly for Theorem 1(a) (`NonconvexP2PlusInputs` with `dim >= 2` and `0 <= rho1 <= 1`, `theorem_1a_nonconvex_one_sided_weyl`, `theorem_1a_nonconvex_strict_polya`) and Corollary 1.1 (`corollary_weakly_convex_p2plus`);
  - conditional master assembly for Theorem 1(b) (`NonconvexVaalerP2FloorInputs` with `dim >= 2`, `0 <= rho1 <= rho <= 1`, `0 <= m2 <= 1/14`, and `hm2_bounds_vaalerP2Rat` linking `m2` directly to `vaalerP2Rat`; plus `theorem_1b_certified_vaalerP2_floor` linking `vaalerP2_ge_neg_one_fourteenth` directly into the assembly);
  - conditional master assembly for Theorem 2(b) (`ConvexVaalerN3Inputs` fixing mean `3/8` and naming Vorobets's period-3 measure-zero hypothesis `vorobets_period3_null`; `ConvexVaalerN4Dim2Inputs` enforcing `dim = 2`, fixing mean `2/5`, and naming Glutsyuk-Kudryashov's period-4 measure-zero hypothesis `gk_period4_null`);
  - non-degenerate constructive `ExactRat.Q` satisfiability witnesses for all four structures (`witnessNonconvex1a`, `witnessNonconvex1b` with `m2 = 1/14` proved via `vaalerP2Rat_lower_bound`, `witnessConvexN3`, `witnessConvexN4Dim2`).
- `PolyaNonconvex.lean` (14 lines): root import file.
- `AxiomsCheck.lean` (43 lines): prints kernel axioms for all 33 exported theorems.

## Verification Commands

```bash
lake clean && lake build
lake env lean AxiomsCheck.lean
lake env leanchecker PolyaNonconvex
```

Verified with `leanprover/lean4:v4.36.0`: 0 errors, 0 warnings, 0 `sorry`,
standard Lean 4 kernel axioms only (`propext`, `Classical.choice`, `Quot.sound`),
0 custom axioms, 0 `native_decide`, `leanchecker` exit code `0`.

## Scope Boundary

This Lean 4 package certifies the exact rational polynomial identities,
algebraic non-negativity of `P_2^+`, exact algebraic proof of the Vaaler `P_2`
lower floor `P_2 >= -1/14`, all 8 exact special-angle sign/derivative
inequalities and algebraic endpoint inequalities feeding Lemma 1, the scalar
positive-operator trace-drop inequality, and the conditional all-dimension
asymptotic assemblies of Theorems 1(a), 1(b), and 2(b). The analytic PDE,
microlocal, and real-calculus inputs (inside-outside spectral duality
Proposition 2.1, classical two-term exterior scattering-phase asymptotics
Proposition 4.1, Vaaler's theorem `P_N <= {x}`, the IVT/MVT calculus steps
assembling Lemma 1 from the certified special-angle inequalities, 1-bounce and
p-step Gaussian beam propagation Lemma 3, and the periodic-orbit measure-zero
theorems of Vorobets and Glutsyuk-Kudryashov) enter as explicit unformalized
hypotheses proved or cited in the accompanying paper.
