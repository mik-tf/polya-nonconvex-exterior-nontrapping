import PolyaNonconvex.PositiveMinorant

/-!
# PolyaNonconvex.PositiveOperatorAssembly

Certified non-effective, all-dimension (`d >= 2`) conditional algebraic assembly
of Theorems 1 and 2 of the accompanying manuscript:

1. **Positive-operator trace drop (`positive_operator_trace_drop`, `fin_psd_sum_nonneg`):**
   If `Q_2^+(k) >= 0` is positive semidefinite, then splitting the coherent-state
   trace over a compact subset `K` and its complement `K^c` drops `K^c` (deep
   exterior, glancing/gliding set, and multi-bounce cavity) with zero error.
2. **Theorem 1(a) (`theorem_1a_nonconvex_one_sided_weyl`, `theorem_1a_nonconvex_strict_polya`):**
   For any `d >= 2` and any single-bounce shadow ratio `rho1 in (100/119, 1]`,
   from inside-outside duality, the positive-operator trace drop, two-term
   exterior scattering-phase asymptotics, and 1-bounce Gaussian beam asymptotics
   on `K subset G_2`, we deduce
     `N_D(k) <= W_d(k) - ((119/100) * rho1 - 1) * B_d(k) + o(k^{d-1})`
   and strict asymptotic Dirichlet Polya `N_D(k) < W_d(k)` for `k >= K_0`.
3. **Theorem 1(b) (`theorem_1b_nonconvex_floor_weyl`, `theorem_1b_nonconvex_floor_strict_polya`):**
   Combining the algebraically certified floor `m_2 <= 1/14` (`vaalerP2_ge_neg_one_fourteenth`)
   with `rho1 <= rho <= 1` and the floor-controlled Vaaler `P_2` trace lower bound,
   we deduce
     `N_D(k) <= W_d(k) - ((4/3) * rho1 - 4 * m_2 * (rho - rho1) - 1) * B_d(k) + o(k^{d-1})`
   and strict asymptotic Dirichlet Polya whenever `rho1 > 27/34`.
4. **Corollary 1.1 (`corollary_weakly_convex_p2plus`):**
   Specializing `rho1 = 1` gives `N_D(k) <= W_d(k) - (19/100) * B_d(k) + o(k^{d-1})`
   for all smooth weakly convex domains in all `d >= 2`.
5. **Theorem 2(b) (`theorem_2b_convex_N3_all_dim`, `theorem_2b_convex_N4_dim2`):**
   Sharp two-term convex bounds `- (1/2) B_d(k) + o(k^{d-1})` (all `d >= 2`,
   `N = 3`, explicitly recording the Vorobets [Vor94] period-3 measure-zero
   hypothesis) and `- (3/5) B_2(k) + o(k)` (`d = 2` enforced explicitly,
   `N = 4`, recording the Glutsyuk-Kudryashov [GK12] period-4 measure-zero
   hypothesis), unconditional on higher periodic-orbit hypotheses (assuming the
   imported analytic Propositions 2.1 and 4.1 and Lemma 3 trace asymptotics).
6. **Non-degenerate constructive `ExactRat.Q` satisfiability witnesses**
   confirming joint consistency of every hypothesis structure (`Theorem 1(a)`,
   `Theorem 1(b)`, `Theorem 2(b) N = 3`, and `Theorem 2(b) N = 4, d = 2`).

Scope statement: this package verifies the exact rational identities, algebraic
non-negativity of `P_2^+`, exact algebraic lower floor `P_2 >= -1/14`, exact
algebraic special-angle and MVT inequalities of Lemma 1, the scalar trace-drop
inequality, and the conditional asymptotic assemblies using standard Lean 4
kernel axioms only (`propext`, `Classical.choice`, `Quot.sound`), with `0 sorry`,
`0 custom axioms`, and `0 native_decide`. The analytic PDE/microlocal inputs
(inside-outside spectral duality Proposition 2.1, exterior scattering-phase
asymptotics Proposition 4.1, Vaaler's theorem `P_N <= {x}`, the calculus steps
of Lemma 1, and 1-bounce Gaussian beam propagation Lemma 3) enter as explicit
unformalized hypotheses proved analytically in the accompanying manuscript.
-/

namespace PolyaNonconvex

section CoreLemmas

variable {R : Type} [OrderedField R]

/-- Symmetric bound `|x| <= b`. -/
def absLe (x b : R) : Prop := -b ≤ x ∧ x ≤ b

/-- Absolute value in an `OrderedField R`. -/
noncomputable def absVal (x : R) : R := maxF x (-x)

theorem absVal_nonneg (x : R) : (0 : R) ≤ absVal x := by
  rcases OrderedField.le_total 0 x with hx | hx
  · exact OrderedField.le_trans hx (le_maxF_left x (-x))
  · exact OrderedField.le_trans (neg_nonneg_of_nonpos hx) (le_maxF_right x (-x))

theorem le_absVal (x : R) : x ≤ absVal x := le_maxF_left x (-x)

theorem neg_le_absVal (x : R) : -x ≤ absVal x := le_maxF_right x (-x)

theorem neg_mul_le_absVal_mul {c x b : R} (hb : (0 : R) ≤ b) (hx : absLe x b) :
    -(c * x) ≤ absVal c * b := by
  rcases OrderedField.le_total 0 c with hc | hc
  · have h1 : c * (-b) ≤ c * x := mul_le_mul_of_nonneg_left hx.1 hc
    rw [mul_neg] at h1
    have h2 : -(c * x) ≤ c * b := by
      have h := neg_le_neg h1
      rwa [neg_neg] at h
    exact OrderedField.le_trans h2 (mul_le_mul_of_nonneg_right (le_absVal c) hb)
  · have hnc : (0 : R) ≤ -c := neg_nonneg_of_nonpos hc
    have h1 : (-c) * x ≤ (-c) * b := mul_le_mul_of_nonneg_left hx.2 hnc
    rw [neg_mul] at h1
    exact OrderedField.le_trans h1 (mul_le_mul_of_nonneg_right (neg_le_absVal c) hb)

/-- Standard `eps`-`K` definition of `E(k) = o(k^m)` as `k -> infinity`. -/
def IsLittleO (m : Nat) (E : R → R) : Prop :=
  ∀ eps : R, (0 : R) < eps → ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → absLe (E k) (eps * powF k m)

/-- One-sided lower asymptotic `f(k) >= L(k) - o(k^m)` as `k -> infinity`. -/
def IsLowerAsymp (m : Nat) (f L : R → R) : Prop :=
  ∀ eps : R, (0 : R) < eps → ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → L k - eps * powF k m ≤ f k

/-- Finite sum over `0 .. n-1` in an `OrderedField R`. -/
def finSum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

/-- Finite spectral quadratic form of a positive semidefinite operator:
    `sum_{m=0}^{n-1} p_m * w_m >= 0` whenever `p_m >= 0` and `w_m >= 0`. -/
theorem fin_psd_sum_nonneg (n : Nat) (p w : Nat → R)
    (hp : ∀ m, m < n → (0 : R) ≤ p m)
    (hw : ∀ m, m < n → (0 : R) ≤ w m) :
    (0 : R) ≤ finSum n (fun m => p m * w m) := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ k ih =>
    unfold finSum
    have hprev : (0 : R) ≤ finSum k (fun m => p m * w m) :=
      ih (fun m hm => hp m (Nat.lt_succ_of_lt hm)) (fun m hm => hw m (Nat.lt_succ_of_lt hm))
    have hlast : (0 : R) ≤ p k * w k :=
      OrderedField.mul_nonneg (hp k (Nat.lt_succ_self k)) (hw k (Nat.lt_succ_self k))
    exact add_nonneg hprev hlast

/-- **Positive-Operator Trace Drop Inequality (scalar core of Lemma 2):**
    If `Tr(Q) = I_K + I_comp` with `0 <= I_comp` (from `Q >= 0` on the complement
    of `K`), and `N_D <= s_ext - Tr(Q)` (from inside-outside duality + `P_2^+ <= {x}`),
    then `N_D <= s_ext - I_K`. -/
theorem positive_operator_trace_drop {N_D s_ext trQ I_K I_comp : R}
    (hdual : N_D ≤ s_ext - trQ)
    (hsplit : trQ = I_K + I_comp)
    (hcomp : (0 : R) ≤ I_comp) :
    N_D ≤ s_ext - I_K := by
  have hle : I_K ≤ trQ := by
    rw [hsplit]
    have h0 := OrderedField.add_le_add_left 0 I_comp I_K hcomp
    rwa [add_zero] at h0
  have hsub : s_ext - trQ ≤ s_ext - I_K :=
    sub_le_sub (OrderedField.le_refl s_ext) hle
  exact OrderedField.le_trans hdual hsub

/-- Reusable helper: from `N_D(k) <= W_d(k) - c_def * B_d(k) + o(k^{d-1})` with
    `c_def > 0` and `c_B > 0`, deduce strict Dirichlet Polya `N_D(k) < W_d(k)` for `k >= K_0`. -/
theorem strict_polya_from_negative_deficit
    {dim : Nat} {c_W c_B c_def : R} {N_D : R → R}
    (hc_B_pos : (0 : R) < c_B) (hc_def_pos : (0 : R) < c_def)
    (hweyl : ∀ eps : R, (0 : R) < eps →
      ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
        N_D k ≤ c_W * powF k dim - c_def * (c_B * powF k (dim - 1)) + eps * powF k (dim - 1)) :
    ∃ K0 : R, (0 : R) < K0 ∧ ∀ k : R, K0 ≤ k → N_D k < c_W * powF k dim := by
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have h2ne : ofNatF (R := R) 2 ≠ 0 := ne_zero_of_pos h2pos
  let halfDef : R := c_def / ofNatF 2
  have hhalf_pos : (0 : R) < halfDef := div_pos hc_def_pos h2pos
  have heps_pos : (0 : R) < halfDef * c_B := mul_pos hhalf_pos hc_B_pos
  obtain ⟨K0, hK0_pos, hbound⟩ := hweyl (halfDef * c_B) heps_pos
  refine ⟨K0, hK0_pos, ?_⟩
  intro k hk
  have hk_pos : (0 : R) < k := lt_of_lt_of_le hK0_pos hk
  have hB_pos : (0 : R) < c_B * powF k (dim - 1) :=
    mul_pos hc_B_pos (powF_pos hk_pos (dim - 1))
  have hle := hbound k hk
  have hc_def_split : c_def = halfDef + halfDef := by
    unfold halfDef
    rw [← add_div]
    have h2 : ofNatF (R := R) 2 = 1 + 1 := rfl
    have hsum : c_def + c_def = c_def * ofNatF 2 := by
      rw [h2, OrderedField.left_distrib, mul_one]
    rw [hsum, mul_div_cancel c_def (ofNatF 2) h2ne]
  have hrew :
      c_W * powF k dim - c_def * (c_B * powF k (dim - 1)) + (halfDef * c_B) * powF k (dim - 1)
      = c_W * powF k dim - halfDef * (c_B * powF k (dim - 1)) := by
    rw [OrderedField.mul_assoc halfDef c_B (powF k (dim - 1)), hc_def_split, right_distrib]
    simp only [sub_eq_add_neg, neg_add]
    rw [OrderedField.add_assoc, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]
  rw [hrew] at hle
  have hlt : c_W * powF k dim - halfDef * (c_B * powF k (dim - 1)) < c_W * powF k dim := by
    apply lt_of_sub_pos
    have hsub :
        c_W * powF k dim - (c_W * powF k dim - halfDef * (c_B * powF k (dim - 1)))
        = halfDef * (c_B * powF k (dim - 1)) := by
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      rw [← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
    rw [hsub]
    exact mul_pos hhalf_pos hB_pos
  exact lt_of_le_of_lt hle hlt

/-- Reusable asymptotic subtraction helper: combines `s_ext = W_d + B_d + o(k^{d-1})`
    and `I(k) >= coeff * B_d - o(k^{d-1})` with `N_D <= s_ext - I` to produce
    `N_D <= W_d - (coeff - 1) * B_d + o(k^{d-1})`. -/
theorem combine_phase_and_lower_trace
    {dim : Nat} {c_W c_B coeff : R} {N_D s_ext I_low : R → R}
    (hbound_all : ∀ k : R, (0 : R) < k → N_D k ≤ s_ext k - I_low k)
    (hphase : IsLittleO (dim - 1)
      (fun k => s_ext k - (c_W * powF k dim + c_B * powF k (dim - 1))))
    (hlow : IsLowerAsymp (dim - 1) I_low
      (fun k => coeff * (c_B * powF k (dim - 1)))) :
    ∀ eps : R, (0 : R) < eps →
      ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
        N_D k ≤ c_W * powF k dim
          - (coeff - 1) * (c_B * powF k (dim - 1))
          + eps * powF k (dim - 1) := by
  intro eps heps
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have h2ne : ofNatF (R := R) 2 ≠ 0 := ne_zero_of_pos h2pos
  let halfEps : R := eps / ofNatF 2
  have hhalf_pos : (0 : R) < halfEps := div_pos heps h2pos
  obtain ⟨K1, hK1_pos, hph⟩ := hphase halfEps hhalf_pos
  obtain ⟨K2, _, hbm⟩ := hlow halfEps hhalf_pos
  let K : R := maxF K1 K2
  have hK_pos : (0 : R) < K := lt_of_lt_of_le hK1_pos (le_maxF_left K1 K2)
  refine ⟨K, hK_pos, ?_⟩
  intro k hk
  have hk_pos : (0 : R) < k := lt_of_lt_of_le hK_pos hk
  have hk1 : K1 ≤ k := OrderedField.le_trans (le_maxF_left K1 K2) hk
  have hk2 : K2 ≤ k := OrderedField.le_trans (le_maxF_right K1 K2) hk
  have hs_up : s_ext k ≤ c_W * powF k dim + c_B * powF k (dim - 1) + halfEps * powF k (dim - 1) := by
    have h1 := (hph k hk1).2
    have h2 := OrderedField.add_le_add_left _ _ (c_W * powF k dim + c_B * powF k (dim - 1)) h1
    have hlhs : (c_W * powF k dim + c_B * powF k (dim - 1))
        + (s_ext k - (c_W * powF k dim + c_B * powF k (dim - 1))) = s_ext k := by
      rw [OrderedField.add_comm]; exact sub_add_cancel _ _
    rwa [hlhs] at h2
  have hbm_k := hbm k hk2
  have hcomb := sub_le_sub hs_up hbm_k
  have heps_sum : halfEps * powF k (dim - 1) + halfEps * powF k (dim - 1)
      = eps * powF k (dim - 1) := by
    rw [← right_distrib]
    unfold halfEps
    rw [← add_div]
    have h2 : ofNatF (R := R) 2 = 1 + 1 := rfl
    have hsum : eps + eps = eps * ofNatF 2 := by rw [h2, OrderedField.left_distrib, mul_one]
    rw [hsum, mul_div_cancel eps (ofNatF 2) h2ne]
  have hsimp :
      (c_W * powF k dim + c_B * powF k (dim - 1) + halfEps * powF k (dim - 1))
        - (coeff * (c_B * powF k (dim - 1)) - halfEps * powF k (dim - 1))
      = c_W * powF k dim - (coeff - 1) * (c_B * powF k (dim - 1)) + eps * powF k (dim - 1) := by
    rw [right_distrib_sub, OrderedField.one_mul, ← heps_sum]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hrearr : ∀ w b e c : R,
        (w + b + e) + (-(c) + e) = (w + (-c + b)) + (e + e) := by
      intro w b e c
      rw [OrderedField.add_assoc (w + b) e (-c + e),
          add_left_comm e (-c) e,
          ← OrderedField.add_assoc (w + b) (-c) (e + e),
          OrderedField.add_assoc w b (-c),
          OrderedField.add_comm b (-c)]
    exact hrearr (c_W * powF k dim) (c_B * powF k (dim - 1))
      (halfEps * powF k (dim - 1)) (coeff * (c_B * powF k (dim - 1)))
  rw [hsimp] at hcomb
  exact OrderedField.le_trans (hbound_all k hk_pos) hcomb

end CoreLemmas

section Theorem1Nonconvex

variable {R : Type} [OrderedField R]

/-- Bundled UNFORMALIZED analytic hypotheses of Theorem 1(a) in any dimension `d >= 2`
    for a smooth exterior-nontrapping domain with single-bounce shadow ratio `rho1 in [0, 1]`. -/
structure NonconvexP2PlusInputs (R : Type) [OrderedField R] where
  dim : Nat
  hdim : 2 ≤ dim
  c_W : R
  c_B : R
  rho1 : R
  hc_W_pos : (0 : R) < c_W
  hc_B_pos : (0 : R) < c_B
  hrho1_nonneg : (0 : R) ≤ rho1
  hrho1_le_one : rho1 ≤ 1
  N_D : R → R
  s_ext : R → R
  trQ2p : R → R
  /-- Compact-exhaustion coherent-state lower bound on `K subset G_2`. -/
  I_K : R → R
  /-- Non-negative complement integral over `T^* S^{d-1} \ K` (dropped via `Q_2^+ >= 0`). -/
  I_comp : R → R
  /-- Prop 2.1 + Lemma 1: inside-outside duality + `P_2^+ <= {x}` gives `N_D <= s_ext - Tr(Q_2^+)`. -/
  duality_p2p_bound : ∀ k : R, (0 : R) < k → N_D k ≤ s_ext k - trQ2p k
  /-- Lemma 2: exact coherent-state trace decomposition `Tr(Q_2^+) = I_K + I_comp` with `I_comp >= 0`. -/
  trace_split : ∀ k : R, (0 : R) < k → trQ2p k = I_K k + I_comp k
  comp_nonneg : ∀ k : R, (0 : R) < k → (0 : R) ≤ I_comp k
  /-- Prop 4.1: classical two-term exterior scattering-phase asymptotic `s_ext = W_d + B_d + o(k^{d-1})`. -/
  phase_asymptotic : IsLittleO (dim - 1)
    (fun k => s_ext k - (c_W * powF k dim + c_B * powF k (dim - 1)))
  /-- Lemma 3 + Lemma 4: 1-bounce Gaussian beam lower asymptotic on `G_2`:
      `I_K(k) >= 4 * p2pMean * rho1 * B_d(k) - o(k^{d-1})`. -/
  beam_lower_asymptotic : IsLowerAsymp (dim - 1) I_K
    (fun k => (ofNatF 4 * p2pMean * rho1) * (c_B * powF k (dim - 1)))

def W_d_nc (inp : NonconvexP2PlusInputs R) (k : R) : R :=
  inp.c_W * powF k inp.dim

def B_d_nc (inp : NonconvexP2PlusInputs R) (k : R) : R :=
  inp.c_B * powF k (inp.dim - 1)

/-- **Theorem 1(a) (Part 1: Conditional Master Assembly for Non-Convex & Weakly Convex Domains):**
    For every `d >= 2` and every `eps > 0`, there exists `K > 0` such that for all `k >= K`,
      `N_D(k) <= W_d(k) - ((119/100) * rho1 - 1) * B_d(k) + eps * k^{d-1}`. -/
theorem theorem_1a_nonconvex_one_sided_weyl (inp : NonconvexP2PlusInputs R) :
    ∀ eps : R, (0 : R) < eps →
      ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
        inp.N_D k ≤ W_d_nc inp k
          - ((ofNatF 119 / ofNatF 100) * inp.rho1 - 1) * B_d_nc inp k
          + eps * powF k (inp.dim - 1) := by
  have hdrop : ∀ k : R, (0 : R) < k → inp.N_D k ≤ inp.s_ext k - inp.I_K k := fun k hk =>
    positive_operator_trace_drop
      (inp.duality_p2p_bound k hk) (inp.trace_split k hk) (inp.comp_nonneg k hk)
  have hlow : IsLowerAsymp (inp.dim - 1) inp.I_K
      (fun k => ((ofNatF 119 / ofNatF 100) * inp.rho1) * (inp.c_B * powF k (inp.dim - 1))) := by
    have h := inp.beam_lower_asymptotic
    rwa [p2p_four_mean] at h
  exact combine_phase_and_lower_trace hdrop inp.phase_asymptotic hlow

/-- **Theorem 1(a) (Part 2: Strict Asymptotic Dirichlet Polya for `rho1 > 100/119`):**
    Whenever `rho1 > 100/119`, there exists a finite (non-effective) threshold `K_0 > 0`
    such that `N_D(k) < W_d(k)` for all `k >= K_0`. -/
theorem theorem_1a_nonconvex_strict_polya (inp : NonconvexP2PlusInputs R)
    (hrho : p2pRho1Threshold < inp.rho1) :
    ∃ K0 : R, (0 : R) < K0 ∧ ∀ k : R, K0 ≤ k → inp.N_D k < W_d_nc inp k := by
  have hdef_pos : (0 : R) < (ofNatF 119 / ofNatF 100) * inp.rho1 - 1 :=
    (p2p_rho1_deficit_pos_iff inp.rho1).mpr hrho
  exact strict_polya_from_negative_deficit inp.hc_B_pos hdef_pos
    (theorem_1a_nonconvex_one_sided_weyl inp)

/-- Bundled UNFORMALIZED analytic hypotheses of Theorem 1(b) (floor-controlled Vaaler `P_2`)
    in any dimension `d >= 2`, encoding `0 <= rho1 <= rho <= 1`, `0 <= m2 <= 1/14`,
    and the explicit SOS floor link `∀ c s, c^2 + s^2 = 1 → -m2 <= vaalerP2Rat c s`
    (certified at `m2 = 1/14` by `vaalerP2Rat_lower_bound` and for exact `vaalerP2` by
    `vaalerP2_ge_neg_one_fourteenth`). -/
structure NonconvexVaalerP2FloorInputs (R : Type) [OrderedField R] where
  dim : Nat
  hdim : 2 ≤ dim
  c_W : R
  c_B : R
  rho : R
  rho1 : R
  m2 : R
  hc_W_pos : (0 : R) < c_W
  hc_B_pos : (0 : R) < c_B
  hrho1_nonneg : (0 : R) ≤ rho1
  hrho1_le_rho : rho1 ≤ rho
  hrho_le_one : rho ≤ 1
  hm2_nonneg : (0 : R) ≤ m2
  hm2_le_one_fourteenth : m2 ≤ ofNatF 1 / ofNatF 14
  /-- Explicit link between the floor parameter `m2` and the rationalized Vaaler `P_2` minorant. -/
  hm2_bounds_vaalerP2Rat : ∀ c s : R, c * c + s * s = 1 → -m2 ≤ vaalerP2Rat c s
  N_D : R → R
  s_ext : R → R
  trQ2 : R → R
  /-- Prop 2.1 + Vaaler [Vaa85, Thm 18] `P_2 <= {x}`: `N_D <= s_ext - Tr(Q_2)`. -/
  duality_p2_bound : ∀ k : R, (0 : R) < k → N_D k ≤ s_ext k - trQ2 k
  /-- Prop 4.1: `s_ext = W_d + B_d + o(k^{d-1})`. -/
  phase_asymptotic : IsLittleO (dim - 1)
    (fun k => s_ext k - (c_W * powF k dim + c_B * powF k (dim - 1)))
  /-- Lemma 3 + BSW16 deep-exterior decay + `Q_2 >= -m_2 I` cavity floor:
      `Tr(Q_2) >= ((4/3)*rho1 - 4*m2*(rho - rho1)) * B_d - o(k^{d-1})`. -/
  floor_trace_lower_asymptotic : IsLowerAsymp (dim - 1) trQ2
    (fun k => ((ofNatF 4 / ofNatF 3) * rho1 - ofNatF 4 * m2 * (rho - rho1))
      * (c_B * powF k (dim - 1)))

def W_d_fl (inp : NonconvexVaalerP2FloorInputs R) (k : R) : R :=
  inp.c_W * powF k inp.dim

def B_d_fl (inp : NonconvexVaalerP2FloorInputs R) (k : R) : R :=
  inp.c_B * powF k (inp.dim - 1)

/-- **Theorem 1(b) (Part 1: Floor-Controlled Vaaler `P_2` One-Sided Weyl Bound):**
    For every `d >= 2` and `eps > 0`, there exists `K > 0` such that for all `k >= K`,
      `N_D(k) <= W_d(k) - ((4/3)*rho1 - 4*m2*(rho - rho1) - 1) * B_d(k) + eps * k^{d-1}`. -/
theorem theorem_1b_nonconvex_floor_weyl (inp : NonconvexVaalerP2FloorInputs R) :
    ∀ eps : R, (0 : R) < eps →
      ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
        inp.N_D k ≤ W_d_fl inp k
          - ((ofNatF 4 / ofNatF 3) * inp.rho1 - ofNatF 4 * inp.m2 * (inp.rho - inp.rho1) - 1)
            * B_d_fl inp k
          + eps * powF k (inp.dim - 1) :=
  combine_phase_and_lower_trace inp.duality_p2_bound inp.phase_asymptotic
    inp.floor_trace_lower_asymptotic

/-- **Theorem 1(b) (Part 2: Strict Asymptotic Dirichlet Polya for `rho1 > 27/34`):**
    Whenever `rho1 > 27/34` (using `rho <= 1` and the algebraically certified floor
    `m_2 <= 1/14`), there exists a finite threshold `K_0 > 0` such that
    `N_D(k) < W_d(k)` for all `k >= K_0`. -/
theorem theorem_1b_nonconvex_floor_strict_polya (inp : NonconvexVaalerP2FloorInputs R)
    (hrho : ofNatF 27 / ofNatF 34 < inp.rho1) :
    ∃ K0 : R, (0 : R) < K0 ∧ ∀ k : R, K0 ≤ k → inp.N_D k < W_d_fl inp k := by
  have hdef_pos : (0 : R) < (ofNatF 4 / ofNatF 3) * inp.rho1
      - ofNatF 4 * inp.m2 * (inp.rho - inp.rho1) - 1 :=
    p2_floor_general_deficit_pos inp.hm2_nonneg inp.hm2_le_one_fourteenth
      inp.hrho1_le_rho inp.hrho_le_one hrho
  exact strict_polya_from_negative_deficit inp.hc_B_pos hdef_pos
    (theorem_1b_nonconvex_floor_weyl inp)

/-- **Theorem 1(b) (Certified Exact `vaalerP2` Floor Link):**
    Explicitly combines the machine-checked 3-square SOS + perturbation lower bound
    `vaalerP2_ge_neg_one_fourteenth` (`-1/14 <= vaalerP2 pi s3 c s` for all `(c, s)` on the
    unit circle) with `theorem_1b_nonconvex_floor_strict_polya`, certifying both the exact
    trigonometric floor and strict asymptotic Dirichlet Polya for `rho1 > 27/34`. -/
theorem theorem_1b_certified_vaalerP2_floor
    (inp : NonconvexVaalerP2FloorInputs R)
    (pi s3 : R)
    (hpi_lo : ofNatF 31415 / ofNatF 10000 ≤ pi)
    (hpi_hi : pi ≤ ofNatF 31416 / ofNatF 10000)
    (hs3_pos : (0 : R) < s3)
    (hs3_sq : s3 * s3 = ofNatF 3)
    (hrho : ofNatF 27 / ofNatF 34 < inp.rho1) :
    (∀ c s : R, c * c + s * s = 1 → -(ofNatF 1 / ofNatF 14) ≤ vaalerP2 pi s3 c s) ∧
    (∃ K0 : R, (0 : R) < K0 ∧ ∀ k : R, K0 ≤ k → inp.N_D k < W_d_fl inp k) :=
  ⟨fun c s hcs => vaalerP2_ge_neg_one_fourteenth hpi_lo hpi_hi hs3_pos hs3_sq c s hcs,
   theorem_1b_nonconvex_floor_strict_polya inp hrho⟩

/-- **Corollary 1.1 (All Smooth Weakly Convex Domains, `rho1 = 1`):**
    When `rho1 = 1`, Theorem 1(a) yields the explicit `-19/100` boundary deficit
      `N_D(k) <= W_d(k) - (19/100) * B_d(k) + o(k^{d-1})`
    and strict asymptotic Dirichlet Polya `N_D(k) < W_d(k)` for `k >= K_0`. -/
theorem corollary_weakly_convex_p2plus (inp : NonconvexP2PlusInputs R) (hrho1 : inp.rho1 = 1) :
    (∀ eps : R, (0 : R) < eps →
      ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
        inp.N_D k ≤ W_d_nc inp k - (ofNatF 19 / ofNatF 100) * B_d_nc inp k
          + eps * powF k (inp.dim - 1)) ∧
    (∃ K0 : R, (0 : R) < K0 ∧ ∀ k : R, K0 ≤ k → inp.N_D k < W_d_nc inp k) := by
  have hcoeff : (ofNatF 119 / ofNatF 100 : R) * 1 - 1 = ofNatF 19 / ofNatF 100 := by
    rw [mul_one]
    have h1 : (1 : R) = ofNatF 100 / ofNatF 100 :=
      (div_self (ofNatF 100) (ofNatF_ne_zero (by decide))).symm
    have h119 : ofNatF (R := R) 119 = ofNatF 19 + ofNatF 100 := by rw [← ofNatF_add]
    rw [h1, h119, add_div, add_sub_cancel]
  constructor
  · intro eps heps
    obtain ⟨K, hK_pos, hb⟩ := theorem_1a_nonconvex_one_sided_weyl inp eps heps
    refine ⟨K, hK_pos, fun k hk => ?_⟩
    have h := hb k hk
    rw [hrho1, hcoeff] at h
    exact h
  · apply theorem_1a_nonconvex_strict_polya inp
    rw [hrho1]
    unfold p2pRho1Threshold
    have h1 : (1 : R) = ofNatF 1 / ofNatF 1 :=
      (div_self (ofNatF 1) (ofNatF_ne_zero (by decide))).symm
    rw [h1]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)

end Theorem1Nonconvex

section Theorem2ConvexHierarchy

variable {R : Type} [OrderedField R]

/-- Conditional assembly inputs for Theorem 2(b) (`N = 3`, all `d >= 2`):
    fixes the exact Vaaler `N = 3` mean `3/8` (via `vaalerN3_mean_eq`) and
    explicitly records the Vorobets [Vor94] period-3 measure-zero geometric input. -/
structure ConvexVaalerN3Inputs (R : Type) [OrderedField R] where
  dim : Nat
  hdim : 2 ≤ dim
  c_W : R
  c_B : R
  hc_W_pos : (0 : R) < c_W
  hc_B_pos : (0 : R) < c_B
  /-- Named geometric hypothesis: Vorobets [Vor94] `mu_Liouville(Fix(beta^3)) = 0`
      in arbitrary dimension `d >= 2`, transferred via Theorem 2(a) to `Vol(P'_3) = 0`. -/
  vorobets_period3_null : Prop
  hvorobets : vorobets_period3_null
  N_D : R → R
  s_ext : R → R
  trQ3 : R → R
  /-- Prop 2.1 + Vaaler [Vaa85, Thm 18] `P_3 <= {x}`: `N_D <= s_ext - Tr(Q_3)`. -/
  duality_bound : ∀ k : R, (0 : R) < k → N_D k ≤ s_ext k - trQ3 k
  /-- Prop 4.1: `s_ext = W_d + B_d + o(k^{d-1})`. -/
  phase_asymptotic : IsLittleO (dim - 1)
    (fun k => s_ext k - (c_W * powF k dim + c_B * powF k (dim - 1)))
  /-- Lemma 3(4) + Theorem 2(a) + `vorobets_period3_null`:
      `Tr(Q_3) = 4 * (3/8) * B_d + o(k^{d-1})`. -/
  trace_asymptotic : vorobets_period3_null → IsLittleO (dim - 1)
    (fun k => trQ3 k - (ofNatF 4 * (vaalerN3A1 + vaalerN3A2 + vaalerN3A3)) * (c_B * powF k (dim - 1)))

/-- Conditional assembly inputs for Theorem 2(b) (`N = 4`, planar `d = 2` enforced):
    constrains `dim = 2`, fixes the exact Vaaler `N = 4` mean `2/5` (via
    `vaalerN4_mean_eq`), and explicitly records the Glutsyuk-Kudryashov [GK12]
    period-4 measure-zero geometric input. -/
structure ConvexVaalerN4Dim2Inputs (R : Type) [OrderedField R] where
  dim : Nat
  hdim_eq_two : dim = 2
  c_W : R
  c_B : R
  hc_W_pos : (0 : R) < c_W
  hc_B_pos : (0 : R) < c_B
  /-- Named geometric hypothesis: Glutsyuk-Kudryashov [GK12] `mu_Liouville(Fix(beta^4)) = 0`
      in `d = 2`, transferred via Theorem 2(a) to `Vol(P'_4) = 0`. -/
  gk_period4_null : Prop
  hgk : gk_period4_null
  N_D : R → R
  s_ext : R → R
  trQ4 : R → R
  /-- Prop 2.1 + Vaaler [Vaa85, Thm 18] `P_4 <= {x}`: `N_D <= s_ext - Tr(Q_4)`. -/
  duality_bound : ∀ k : R, (0 : R) < k → N_D k ≤ s_ext k - trQ4 k
  /-- Prop 4.1: `s_ext = W_2 + B_2 + o(k)`. -/
  phase_asymptotic : IsLittleO (dim - 1)
    (fun k => s_ext k - (c_W * powF k dim + c_B * powF k (dim - 1)))
  /-- Lemma 3(4) + Theorem 2(a) + `gk_period4_null`:
      `Tr(Q_4) = 4 * (2/5) * B_2 + o(k)`. -/
  trace_asymptotic : gk_period4_null → IsLittleO (dim - 1)
    (fun k => trQ4 k - (ofNatF 4 * (vaalerN4A1 + vaalerN4A2 + vaalerN4A3 + vaalerN4A4))
      * (c_B * powF k (dim - 1)))

private theorem isLowerAsymp_of_isLittleO_sub {m : Nat} {f L : R → R}
    (h : IsLittleO m (fun k => f k - L k)) : IsLowerAsymp m f L := by
  intro eps heps
  obtain ⟨K, hK_pos, hb⟩ := h eps heps
  refine ⟨K, hK_pos, fun k hk => ?_⟩
  have h1 := (hb k hk).1
  have h2 := OrderedField.add_le_add_left _ _ (L k) h1
  have hrhs : L k + (f k - L k) = f k := by
    rw [OrderedField.add_comm]; exact sub_add_cancel _ _
  rwa [hrhs] at h2

/-- **Theorem 2(b) (`N = 3`, all `d >= 2`, using Vorobets [Vor94]):**
    Yields `N_D <= W_d - (1/2) B_d + o(k^{d-1})` and strict asymptotic Polya
    (unconditional on higher periodic-orbit hypotheses, assuming the imported
    analytic inputs). -/
theorem theorem_2b_convex_N3_all_dim (inp : ConvexVaalerN3Inputs R) :
    (∀ eps : R, (0 : R) < eps →
      ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
        inp.N_D k ≤ inp.c_W * powF k inp.dim
          - (ofNatF 1 / ofNatF 2) * (inp.c_B * powF k (inp.dim - 1))
          + eps * powF k (inp.dim - 1)) ∧
    (∃ K0 : R, (0 : R) < K0 ∧ ∀ k : R, K0 ≤ k → inp.N_D k < inp.c_W * powF k inp.dim) := by
  have htr : IsLowerAsymp (inp.dim - 1) inp.trQ3
      (fun k => (ofNatF 4 * (ofNatF 3 / ofNatF 8)) * (inp.c_B * powF k (inp.dim - 1))) := by
    have h := isLowerAsymp_of_isLittleO_sub (inp.trace_asymptotic inp.hvorobets)
    rwa [vaalerN3_mean_eq] at h
  have hcoeff : ofNatF 4 * (ofNatF 3 / ofNatF 8 : R) - 1 = ofNatF 1 / ofNatF 2 := by
    have h := congrArg Neg.neg (vaalerN3_boundary_deficit (R := R))
    rwa [neg_sub, neg_neg] at h
  have hweyl : ∀ eps : R, (0 : R) < eps →
      ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
        inp.N_D k ≤ inp.c_W * powF k inp.dim
          - (ofNatF 1 / ofNatF 2) * (inp.c_B * powF k (inp.dim - 1))
          + eps * powF k (inp.dim - 1) := by
    have h := combine_phase_and_lower_trace inp.duality_bound inp.phase_asymptotic htr
    rwa [hcoeff] at h
  exact ⟨hweyl, strict_polya_from_negative_deficit inp.hc_B_pos
    (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))) hweyl⟩

/-- **Theorem 2(b) (`N = 4`, `d = 2`, using Glutsyuk-Kudryashov [GK12]):**
    Enforces `dim = 2` and yields `N_D <= W_2 - (3/5) B_2 + o(k)` and strict
    asymptotic Polya (unconditional on higher periodic-orbit hypotheses,
    assuming the imported analytic inputs). -/
theorem theorem_2b_convex_N4_dim2 (inp : ConvexVaalerN4Dim2Inputs R) :
    (∀ eps : R, (0 : R) < eps →
      ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
        inp.N_D k ≤ inp.c_W * powF k 2
          - (ofNatF 3 / ofNatF 5) * (inp.c_B * powF k 1)
          + eps * powF k 1) ∧
    (∃ K0 : R, (0 : R) < K0 ∧ ∀ k : R, K0 ≤ k → inp.N_D k < inp.c_W * powF k 2) := by
  have htr : IsLowerAsymp (inp.dim - 1) inp.trQ4
      (fun k => (ofNatF 4 * (ofNatF 2 / ofNatF 5)) * (inp.c_B * powF k (inp.dim - 1))) := by
    have h := isLowerAsymp_of_isLittleO_sub (inp.trace_asymptotic inp.hgk)
    rwa [vaalerN4_mean_eq] at h
  have hcoeff : ofNatF 4 * (ofNatF 2 / ofNatF 5 : R) - 1 = ofNatF 3 / ofNatF 5 := by
    have h := congrArg Neg.neg (vaalerN4_boundary_deficit (R := R))
    rwa [neg_sub, neg_neg] at h
  have hweyl_dim : ∀ eps : R, (0 : R) < eps →
      ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
        inp.N_D k ≤ inp.c_W * powF k inp.dim
          - (ofNatF 3 / ofNatF 5) * (inp.c_B * powF k (inp.dim - 1))
          + eps * powF k (inp.dim - 1) := by
    have h := combine_phase_and_lower_trace inp.duality_bound inp.phase_asymptotic htr
    rwa [hcoeff] at h
  have hweyl : ∀ eps : R, (0 : R) < eps →
      ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
        inp.N_D k ≤ inp.c_W * powF k 2
          - (ofNatF 3 / ofNatF 5) * (inp.c_B * powF k 1)
          + eps * powF k 1 := by
    intro eps heps
    obtain ⟨K, hK_pos, hb⟩ := hweyl_dim eps heps
    refine ⟨K, hK_pos, fun k hk => ?_⟩
    have h := hb k hk
    rw [inp.hdim_eq_two] at h
    exact h
  exact ⟨hweyl, strict_polya_from_negative_deficit inp.hc_B_pos
    (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))) hweyl⟩

end Theorem2ConvexHierarchy

/-! ### Non-degenerate constructive `ExactRat.Q` satisfiability witnesses for EVERY structure -/

section NonDegenerateWitnesses

private theorem self_sub_isLittleO {R : Type} [OrderedField R] (m : Nat) (f : R → R) :
    IsLittleO (R := R) m (fun k => f k - f k) := fun eps heps =>
  ⟨ofNatF 1, ofNatF_pos (by decide), fun k hk => by
    have hk_pos : (0 : R) < k := lt_of_lt_of_le (ofNatF_pos (by decide)) hk
    have hnn : (0 : R) ≤ eps * powF k m :=
      OrderedField.mul_nonneg (le_of_lt heps) (powF_nonneg (le_of_lt hk_pos) m)
    dsimp only
    rw [sub_self]
    exact ⟨by have h := neg_le_neg hnn; rwa [neg_zero] at h, hnn⟩⟩

private theorem refl_isLowerAsymp {R : Type} [OrderedField R] (m : Nat) (L : R → R) :
    IsLowerAsymp (R := R) m L L := fun eps heps =>
  ⟨ofNatF 1, ofNatF_pos (by decide), fun k hk => by
    have hk_pos : (0 : R) < k := lt_of_lt_of_le (ofNatF_pos (by decide)) hk
    have hnn : (0 : R) ≤ eps * powF k m :=
      OrderedField.mul_nonneg (le_of_lt heps) (powF_nonneg (le_of_lt hk_pos) m)
    have hle := sub_le_sub (OrderedField.le_refl (L k)) hnn
    have h0 : L k - (0 : R) = L k := by simp only [sub_eq_add_neg, neg_zero, add_zero]
    rwa [h0] at hle⟩

/-- 1. Non-degenerate polymorphic satisfiability witness for `NonconvexP2PlusInputs R`
       with `c_W = 3/4`, `c_B = 2/5`, `rho1 = 9/10`, and STRICTLY POSITIVE dropped
       complement `I_comp(k) = (1/20) * k^{d-1} > 0` in every dimension `d >= 2`. -/
def witnessNonconvex1aPoly {R : Type} [OrderedField R] (d : Nat) (hd : 2 ≤ d) :
    NonconvexP2PlusInputs R where
  dim := d
  hdim := hd
  c_W := ofNatF 3 / ofNatF 4
  c_B := ofNatF 2 / ofNatF 5
  rho1 := ofNatF 9 / ofNatF 10
  hc_W_pos := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  hc_B_pos := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  hrho1_nonneg := div_nonneg (ofNatF_nonneg 9) (ofNatF_pos (by decide))
  hrho1_le_one := by
    have h1 : (1 : R) = ofNatF 1 / ofNatF 1 :=
      (div_self (ofNatF 1) (ofNatF_ne_zero (by decide))).symm
    rw [h1]; exact ofNatF_div_le (by decide) (by decide) (by decide)
  N_D := fun k =>
    ((ofNatF 3 / ofNatF 4) * powF k d + (ofNatF 2 / ofNatF 5) * powF k (d - 1))
      - ((ofNatF 4 * p2pMean * (ofNatF 9 / ofNatF 10)) * ((ofNatF 2 / ofNatF 5) * powF k (d - 1))
         + (ofNatF 1 / ofNatF 20) * powF k (d - 1))
  s_ext := fun k => (ofNatF 3 / ofNatF 4) * powF k d + (ofNatF 2 / ofNatF 5) * powF k (d - 1)
  trQ2p := fun k =>
    (ofNatF 4 * p2pMean * (ofNatF 9 / ofNatF 10)) * ((ofNatF 2 / ofNatF 5) * powF k (d - 1))
      + (ofNatF 1 / ofNatF 20) * powF k (d - 1)
  I_K := fun k =>
    (ofNatF 4 * p2pMean * (ofNatF 9 / ofNatF 10)) * ((ofNatF 2 / ofNatF 5) * powF k (d - 1))
  I_comp := fun k => (ofNatF 1 / ofNatF 20) * powF k (d - 1)
  duality_p2p_bound := fun _ _ => OrderedField.le_refl _
  trace_split := fun _ _ => rfl
  comp_nonneg := fun k hk =>
    OrderedField.mul_nonneg (div_nonneg (ofNatF_nonneg 1) (ofNatF_pos (by decide)))
      (powF_nonneg (le_of_lt hk) (d - 1))
  phase_asymptotic := self_sub_isLittleO (d - 1) _
  beam_lower_asymptotic := refl_isLowerAsymp (d - 1) _

theorem witnessNonconvex1aPoly_satisfies_theorem_1a {R : Type} [OrderedField R]
    (d : Nat) (hd : 2 ≤ d) :
    ∃ K0 : R, (0 : R) < K0 ∧
      ∀ k : R, K0 ≤ k →
        (witnessNonconvex1aPoly (R := R) d hd).N_D k < W_d_nc (witnessNonconvex1aPoly (R := R) d hd) k := by
  apply theorem_1a_nonconvex_strict_polya (witnessNonconvex1aPoly (R := R) d hd)
  change (ofNatF 100 / ofNatF 119 : R) < ofNatF 9 / ofNatF 10
  exact ofNatF_div_lt (by decide) (by decide) (by decide)

def witnessNonconvex1a (d : Nat) (hd : 2 ≤ d) : NonconvexP2PlusInputs ExactRat.Q :=
  witnessNonconvex1aPoly d hd

theorem witnessNonconvex1a_satisfies_theorem_1a (d : Nat) (hd : 2 ≤ d) :
    ∃ K0 : ExactRat.Q, (0 : ExactRat.Q) < K0 ∧
      ∀ k : ExactRat.Q, K0 ≤ k →
        (witnessNonconvex1a d hd).N_D k < W_d_nc (witnessNonconvex1a d hd) k :=
  witnessNonconvex1aPoly_satisfies_theorem_1a (R := ExactRat.Q) d hd

/-- 2. Non-degenerate polymorphic satisfiability witness for `NonconvexVaalerP2FloorInputs R`
       with `c_W = 5/7`, `c_B = 3/8`, `rho = 19/20`, `rho1 = 4/5 > 27/34`, and `m2 = 1/14`
       linked directly to `vaalerP2Rat` via `vaalerP2Rat_lower_bound`. -/
def witnessNonconvex1bPoly {R : Type} [OrderedField R] (d : Nat) (hd : 2 ≤ d) :
    NonconvexVaalerP2FloorInputs R where
  dim := d
  hdim := hd
  c_W := ofNatF 5 / ofNatF 7
  c_B := ofNatF 3 / ofNatF 8
  rho := ofNatF 19 / ofNatF 20
  rho1 := ofNatF 4 / ofNatF 5
  m2 := ofNatF 1 / ofNatF 14
  hc_W_pos := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  hc_B_pos := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  hrho1_nonneg := div_nonneg (ofNatF_nonneg 4) (ofNatF_pos (by decide))
  hrho1_le_rho := ofNatF_div_le (by decide) (by decide) (by decide)
  hrho_le_one := by
    have h1 : (1 : R) = ofNatF 1 / ofNatF 1 :=
      (div_self (ofNatF 1) (ofNatF_ne_zero (by decide))).symm
    rw [h1]; exact ofNatF_div_le (by decide) (by decide) (by decide)
  hm2_nonneg := div_nonneg (ofNatF_nonneg 1) (ofNatF_pos (by decide))
  hm2_le_one_fourteenth := OrderedField.le_refl _
  hm2_bounds_vaalerP2Rat := fun c s hcs => by
    have h1 := vaalerP2Rat_lower_bound c s hcs
    have hpos : (0 : R) ≤ ofNatF 1 / ofNatF 5000 :=
      div_nonneg (ofNatF_nonneg 1) (ofNatF_pos (by decide))
    have hle : -(ofNatF 1 / ofNatF 14 : R) ≤ -(ofNatF 1 / ofNatF 14) + ofNatF 1 / ofNatF 5000 := by
      have h := OrderedField.add_le_add_left (0 : R) (ofNatF 1 / ofNatF 5000) (-(ofNatF 1 / ofNatF 14)) hpos
      rwa [add_zero] at h
    exact OrderedField.le_trans hle h1
  N_D := fun k =>
    ((ofNatF 5 / ofNatF 7) * powF k d + (ofNatF 3 / ofNatF 8) * powF k (d - 1))
      - ((ofNatF 4 / ofNatF 3) * (ofNatF 4 / ofNatF 5)
          - ofNatF 4 * (ofNatF 1 / ofNatF 14) * (ofNatF 19 / ofNatF 20 - ofNatF 4 / ofNatF 5))
        * ((ofNatF 3 / ofNatF 8) * powF k (d - 1))
  s_ext := fun k => (ofNatF 5 / ofNatF 7) * powF k d + (ofNatF 3 / ofNatF 8) * powF k (d - 1)
  trQ2 := fun k =>
    ((ofNatF 4 / ofNatF 3) * (ofNatF 4 / ofNatF 5)
      - ofNatF 4 * (ofNatF 1 / ofNatF 14) * (ofNatF 19 / ofNatF 20 - ofNatF 4 / ofNatF 5))
    * ((ofNatF 3 / ofNatF 8) * powF k (d - 1))
  duality_p2_bound := fun _ _ => OrderedField.le_refl _
  phase_asymptotic := self_sub_isLittleO (d - 1) _
  floor_trace_lower_asymptotic := refl_isLowerAsymp (d - 1) _

theorem witnessNonconvex1bPoly_satisfies_theorem_1b {R : Type} [OrderedField R]
    (d : Nat) (hd : 2 ≤ d) :
    ∃ K0 : R, (0 : R) < K0 ∧
      ∀ k : R, K0 ≤ k →
        (witnessNonconvex1bPoly (R := R) d hd).N_D k < W_d_fl (witnessNonconvex1bPoly (R := R) d hd) k := by
  apply theorem_1b_nonconvex_floor_strict_polya (witnessNonconvex1bPoly (R := R) d hd)
  change (ofNatF 27 / ofNatF 34 : R) < ofNatF 4 / ofNatF 5
  exact ofNatF_div_lt (by decide) (by decide) (by decide)

def witnessNonconvex1b (d : Nat) (hd : 2 ≤ d) : NonconvexVaalerP2FloorInputs ExactRat.Q :=
  witnessNonconvex1bPoly d hd

theorem witnessNonconvex1b_satisfies_theorem_1b (d : Nat) (hd : 2 ≤ d) :
    ∃ K0 : ExactRat.Q, (0 : ExactRat.Q) < K0 ∧
      ∀ k : ExactRat.Q, K0 ≤ k →
        (witnessNonconvex1b d hd).N_D k < W_d_fl (witnessNonconvex1b d hd) k :=
  witnessNonconvex1bPoly_satisfies_theorem_1b (R := ExactRat.Q) d hd

/-- 3. Non-degenerate polymorphic satisfiability witness for `ConvexVaalerN3Inputs R`
       with `c_W = 2/3`, `c_B = 5/11` in every dimension `d >= 2`. -/
def witnessConvexN3Poly {R : Type} [OrderedField R] (d : Nat) (hd : 2 ≤ d) :
    ConvexVaalerN3Inputs R where
  dim := d
  hdim := hd
  c_W := ofNatF 2 / ofNatF 3
  c_B := ofNatF 5 / ofNatF 11
  hc_W_pos := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  hc_B_pos := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  vorobets_period3_null := True
  hvorobets := trivial
  N_D := fun k =>
    ((ofNatF 2 / ofNatF 3) * powF k d + (ofNatF 5 / ofNatF 11) * powF k (d - 1))
      - (ofNatF 4 * (vaalerN3A1 + vaalerN3A2 + vaalerN3A3)) * ((ofNatF 5 / ofNatF 11) * powF k (d - 1))
  s_ext := fun k => (ofNatF 2 / ofNatF 3) * powF k d + (ofNatF 5 / ofNatF 11) * powF k (d - 1)
  trQ3 := fun k =>
    (ofNatF 4 * (vaalerN3A1 + vaalerN3A2 + vaalerN3A3)) * ((ofNatF 5 / ofNatF 11) * powF k (d - 1))
  duality_bound := fun _ _ => OrderedField.le_refl _
  phase_asymptotic := self_sub_isLittleO (d - 1) _
  trace_asymptotic := fun _ => self_sub_isLittleO (d - 1) _

def witnessConvexN3 (d : Nat) (hd : 2 ≤ d) : ConvexVaalerN3Inputs ExactRat.Q :=
  witnessConvexN3Poly d hd

theorem witnessConvexN3_satisfies_theorem_2b (d : Nat) (hd : 2 ≤ d) :
    ∃ K0 : ExactRat.Q, (0 : ExactRat.Q) < K0 ∧
      ∀ k : ExactRat.Q, K0 ≤ k →
        (witnessConvexN3 d hd).N_D k < (witnessConvexN3 d hd).c_W * powF k d :=
  (theorem_2b_convex_N3_all_dim (witnessConvexN3Poly (R := ExactRat.Q) d hd)).2

/-- 4. Non-degenerate polymorphic satisfiability witness for `ConvexVaalerN4Dim2Inputs R`
       with `dim = 2`, `c_W = 7/9`, `c_B = 4/9`. -/
def witnessConvexN4Dim2Poly {R : Type} [OrderedField R] : ConvexVaalerN4Dim2Inputs R where
  dim := 2
  hdim_eq_two := rfl
  c_W := ofNatF 7 / ofNatF 9
  c_B := ofNatF 4 / ofNatF 9
  hc_W_pos := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  hc_B_pos := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  gk_period4_null := True
  hgk := trivial
  N_D := fun k =>
    ((ofNatF 7 / ofNatF 9) * powF k 2 + (ofNatF 4 / ofNatF 9) * powF k 1)
      - (ofNatF 4 * (vaalerN4A1 + vaalerN4A2 + vaalerN4A3 + vaalerN4A4))
        * ((ofNatF 4 / ofNatF 9) * powF k 1)
  s_ext := fun k => (ofNatF 7 / ofNatF 9) * powF k 2 + (ofNatF 4 / ofNatF 9) * powF k 1
  trQ4 := fun k =>
    (ofNatF 4 * (vaalerN4A1 + vaalerN4A2 + vaalerN4A3 + vaalerN4A4))
      * ((ofNatF 4 / ofNatF 9) * powF k 1)
  duality_bound := fun _ _ => OrderedField.le_refl _
  phase_asymptotic := self_sub_isLittleO 1 _
  trace_asymptotic := fun _ => self_sub_isLittleO 1 _

def witnessConvexN4Dim2 : ConvexVaalerN4Dim2Inputs ExactRat.Q :=
  witnessConvexN4Dim2Poly

theorem witnessConvexN4Dim2_satisfies_theorem_2b :
    ∃ K0 : ExactRat.Q, (0 : ExactRat.Q) < K0 ∧
      ∀ k : ExactRat.Q, K0 ≤ k →
        witnessConvexN4Dim2.N_D k < witnessConvexN4Dim2.c_W * powF k 2 :=
  (theorem_2b_convex_N4_dim2 (witnessConvexN4Dim2Poly (R := ExactRat.Q))).2

end NonDegenerateWitnesses

end PolyaNonconvex
