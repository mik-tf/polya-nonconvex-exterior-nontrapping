import PolyaNonconvex.OrderedField

/-!
# PolyaNonconvex.PositiveMinorant

Exact rational polynomial identities and algebraic non-negativity for the
positive degree-2 trigonometric minorant

  `P_2^+(x) = (1 - cos(2*pi*x)) * (9/25 + (1/8)*cos(2*pi*x) - (3/25)*sin(2*pi*x))`,

together with the exact Vaaler degree-3 and degree-4 rational identities used
in Theorem 2 and the floor-controlled `P_2` threshold for Theorem 1(b).

All theorems hold over an arbitrary `OrderedField R` with zero external library
dependencies, zero `sorry`, and zero `native_decide`.
-/

namespace PolyaNonconvex

section RationalHelpers

variable {R : Type} [OrderedField R]

/-- Rational fraction equality via cross-multiplication in any `OrderedField R`. -/
theorem ofNatF_div_eq {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d = c * b) :
    (ofNatF a : R) / ofNatF b = ofNatF c / ofNatF d := by
  have hbne : ofNatF (R := R) b ≠ 0 := ofNatF_ne_zero hb
  have hdne : ofNatF (R := R) d ≠ 0 := ofNatF_ne_zero hd
  have h1 : (ofNatF a : R) * ofNatF d = ofNatF c * ofNatF b := by
    rw [← ofNatF_mul, ← ofNatF_mul, h]
  have h2 := congrArg (fun x => x / (ofNatF (R := R) b * ofNatF d)) h1
  have hl : ((ofNatF a : R) * ofNatF d) / (ofNatF b * ofNatF d) = ofNatF a / ofNatF b := by
    rw [← div_mul_div (ofNatF a) (ofNatF b) (ofNatF d) (ofNatF d) hbne hdne,
        div_self (ofNatF d) hdne, mul_one]
  have hr : ((ofNatF c : R) * ofNatF b) / (ofNatF b * ofNatF d) = ofNatF c / ofNatF d := by
    rw [OrderedField.mul_comm (ofNatF c) (ofNatF b),
        ← div_mul_div (ofNatF b) (ofNatF b) (ofNatF c) (ofNatF d) hbne hdne,
        div_self (ofNatF b) hbne, OrderedField.one_mul]
  rw [hl, hr] at h2
  exact h2

/-- Rational fraction addition in any `OrderedField R`. -/
theorem ofNatF_div_add {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    (ofNatF a : R) / ofNatF b + ofNatF c / ofNatF d
      = ofNatF (a * d + c * b) / ofNatF (b * d) := by
  have hbne : ofNatF (R := R) b ≠ 0 := ofNatF_ne_zero hb
  have hdne : ofNatF (R := R) d ≠ 0 := ofNatF_ne_zero hd
  have h1 : (ofNatF a : R) / ofNatF b = ofNatF (a * d) / ofNatF (b * d) :=
    ofNatF_div_eq hb (Nat.mul_pos hb hd) (by
      have : a * (b * d) = (a * d) * b := by
        rw [Nat.mul_comm b d, ← Nat.mul_assoc]
      exact this)
  have h2 : (ofNatF c : R) / ofNatF d = ofNatF (c * b) / ofNatF (b * d) :=
    ofNatF_div_eq hd (Nat.mul_pos hb hd) (by
      have : c * (b * d) = (c * b) * d := by
        rw [Nat.mul_assoc]
      exact this)
  rw [h1, h2, ← add_div, ← ofNatF_add]

/-- Rational fraction multiplication in any `OrderedField R`. -/
theorem ofNatF_div_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    ((ofNatF a : R) / ofNatF b) * (ofNatF c / ofNatF d)
      = ofNatF (a * c) / ofNatF (b * d) := by
  have hbne : ofNatF (R := R) b ≠ 0 := ofNatF_ne_zero hb
  have hdne : ofNatF (R := R) d ≠ 0 := ofNatF_ne_zero hd
  rw [div_mul_div (ofNatF a) (ofNatF b) (ofNatF c) (ofNatF d) hbne hdne,
      ← ofNatF_mul, ← ofNatF_mul]

/-- Strict inequality of positive fractions via cross-multiplication. -/
theorem ofNatF_div_lt {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (ofNatF a : R) / ofNatF b < ofNatF c / ofNatF d := by
  have hbpos : (0 : R) < ofNatF b := ofNatF_pos hb
  have hdpos : (0 : R) < ofNatF d := ofNatF_pos hd
  have hbdpos : (0 : R) < ofNatF b * ofNatF d := mul_pos hbpos hdpos
  have hlt_nat : (ofNatF (a * d) : R) < ofNatF (c * b) := by
    have hsucc : a * d + 1 ≤ c * b := h
    have hle : (ofNatF (a * d + 1) : R) ≤ ofNatF (c * b) := ofNatF_le_ofNatF hsucc
    rw [ofNatF_succ] at hle
    have hlt1 : (ofNatF (a * d) : R) < ofNatF (a * d) + 1 := by
      have h0 := add_lt_add_left (R := R) zero_lt_one (ofNatF (a * d))
      rwa [add_zero] at h0
    exact lt_of_lt_of_le hlt1 hle
  rw [ofNatF_mul, ofNatF_mul] at hlt_nat
  have hdiv := mul_lt_mul_of_pos_right hlt_nat (inv_pos hbdpos)
  change ((ofNatF a : R) * ofNatF d) / (ofNatF b * ofNatF d)
    < ((ofNatF c : R) * ofNatF b) / (ofNatF b * ofNatF d) at hdiv
  have hbne : ofNatF (R := R) b ≠ 0 := ne_zero_of_pos hbpos
  have hdne : ofNatF (R := R) d ≠ 0 := ne_zero_of_pos hdpos
  rw [← div_mul_div (ofNatF a) (ofNatF b) (ofNatF d) (ofNatF d) hbne hdne,
      div_self (ofNatF d) hdne, mul_one] at hdiv
  rw [OrderedField.mul_comm (ofNatF c) (ofNatF b),
      ← div_mul_div (ofNatF b) (ofNatF b) (ofNatF c) (ofNatF d) hbne hdne,
      div_self (ofNatF b) hbne, OrderedField.one_mul] at hdiv
  exact hdiv

/-- Non-strict inequality of fractions via cross-multiplication. -/
theorem ofNatF_div_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (ofNatF a : R) / ofNatF b ≤ ofNatF c / ofNatF d := by
  rcases Nat.eq_or_lt_of_le h with heq | hlt
  · rw [ofNatF_div_eq hb hd heq]
    exact OrderedField.le_refl _
  · exact le_of_lt (ofNatF_div_lt hb hd hlt)

/-- If `x * x ≤ b * b` and `0 ≤ b`, then `-b ≤ x` and `x ≤ b`. -/
theorem bounds_of_sq_le_sq {x b : R} (hb : (0 : R) ≤ b) (h : x * x ≤ b * b) :
    -b ≤ x ∧ x ≤ b := by
  constructor
  · rcases OrderedField.le_total 0 x with hx | hx
    · exact OrderedField.le_trans (by
        have h0 := neg_le_neg hb; rwa [neg_zero] at h0) hx
    · have hnx : (0 : R) ≤ -x := neg_nonneg_of_nonpos hx
      have hsq : (-x) * (-x) ≤ b * b := by rwa [neg_mul_neg]
      have hle : -x ≤ b := le_of_sq_le_sq hnx hb hsq
      have hneg := neg_le_neg hle
      rwa [neg_neg] at hneg
  · rcases OrderedField.le_total 0 x with hx | hx
    · exact le_of_sq_le_sq hx hb h
    · exact OrderedField.le_trans hx hb

end RationalHelpers

section PositiveMinorantP2Plus

variable {R : Type} [OrderedField R]

/-! ### Exact rational coefficients of `P_2^+(x)` -/

def p2pAlpha : R := ofNatF 9 / ofNatF 25
def p2pBeta : R := ofNatF 1 / ofNatF 8
def p2pGamma : R := -(ofNatF 3 / ofNatF 25)

def p2pA1 : R := ofNatF 47 / ofNatF 200
def p2pA2 : R := ofNatF 1 / ofNatF 16
def p2pB1 : R := ofNatF 3 / ofNatF 25
def p2pB2 : R := -(ofNatF 3 / ofNatF 50)

def p2pMean : R := ofNatF 119 / ofNatF 400
def p2pDeficit : R := -(ofNatF 19 / ofNatF 100)
def p2pRho1Threshold : R := ofNatF 100 / ofNatF 119

/-- Factored form of `P_2^+(x)` evaluated at `c = cos(2*pi*x)`, `s = sin(2*pi*x)`. -/
def p2pFactored (c s : R) : R :=
  (1 - c) * (p2pAlpha + p2pBeta * c + p2pGamma * s)

/-- Fourier form of `P_2^+(x)` evaluated at `c, s, c2 = cos(4*pi*x), s2 = sin(4*pi*x)`. -/
def p2pFourier (c s c2 s2 : R) : R :=
  p2pA1 * (1 - c) + p2pA2 * (1 - c2) - p2pB1 * s - p2pB2 * s2

/-- Exact coefficient relation `a_1^+ + a_2^+ = 119/400`. -/
theorem p2p_mean_eq : (p2pA1 : R) + p2pA2 = p2pMean := by
  unfold p2pA1 p2pA2 p2pMean
  rw [ofNatF_div_add (by decide) (by decide)]
  exact ofNatF_div_eq (by decide) (by decide) (by decide)

/-- Exact relation `alpha - beta = a_1^+`. -/
theorem p2p_alpha_sub_beta : (p2pAlpha : R) - p2pBeta = p2pA1 := by
  unfold p2pAlpha p2pBeta p2pA1
  have hadd : (ofNatF 47 : R) / ofNatF 200 + ofNatF 1 / ofNatF 8 = ofNatF 9 / ofNatF 25 := by
    rw [ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  rw [← hadd, add_sub_cancel]

/-- Exact relation `beta / 2 = a_2^+`. -/
theorem p2p_beta_half : (p2pBeta : R) / ofNatF 2 = p2pA2 := by
  unfold p2pBeta p2pA2
  rw [div_div (ofNatF 1) (ofNatF 8) (ofNatF 2) (ofNatF_ne_zero (by decide)) (ofNatF_ne_zero (by decide)),
      ← ofNatF_mul]

/-- Exact relation `2 * a_2^+ = beta`. -/
theorem p2p_two_a2 : ofNatF 2 * (p2pA2 : R) = p2pBeta := by
  rw [← p2p_beta_half, OrderedField.mul_comm, div_mul_cancel _ _ (ofNatF_ne_zero (by decide))]

/-- Exact relation `2 * b_2^+ = gamma` (`-3/25`). -/
theorem p2p_two_b2 : ofNatF 2 * (p2pB2 : R) = p2pGamma := by
  unfold p2pB2 p2pGamma
  rw [mul_neg]
  apply congrArg Neg.neg
  have h1 : (ofNatF 2 : R) * (ofNatF 3 / ofNatF 50)
      = (ofNatF 2 / ofNatF 1) * (ofNatF 3 / ofNatF 50) := by
    have hone : (ofNatF 2 : R) / ofNatF 1 = ofNatF 2 := by
      rw [ofNatF_one, div_eq_mul_inv]
      have hinv1 : OrderedField.inv (1 : R) = 1 := by
        have h := OrderedField.mul_inv_cancel (1 : R) (fun h0 => OrderedField.zero_ne_one h0.symm)
        rwa [OrderedField.one_mul] at h
      rw [hinv1, mul_one]
    rw [hone]
  rw [h1, ofNatF_div_mul (by decide) (by decide)]
  exact ofNatF_div_eq (by decide) (by decide) (by decide)

/-- Exact relation `alpha - beta / 2 = 119/400`. -/
theorem p2p_alpha_sub_half_beta : (p2pAlpha : R) - p2pBeta / ofNatF 2 = p2pMean := by
  rw [p2p_beta_half, ← p2p_mean_eq, ← p2p_alpha_sub_beta]
  -- (alpha - beta) + a2 = alpha - a2 since beta = 2 * a2
  have hb : (p2pBeta : R) = p2pA2 + p2pA2 := by
    rw [← p2p_two_a2]
    have h2 : ofNatF (R := R) 2 = 1 + 1 := rfl
    rw [h2, right_distrib, OrderedField.one_mul]
  rw [hb]
  simp only [sub_eq_add_neg, neg_add]
  rw [OrderedField.add_assoc, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]

/-- Exact algebraic equivalence between the factored form and the Fourier expansion of `P_2^+`. -/
theorem p2p_trig_fourier_eq (c s c2 s2 : R)
    (hc2 : c2 = ofNatF 2 * (c * c) - 1)
    (hs2 : s2 = ofNatF 2 * (s * c)) :
    p2pFactored c s = p2pFourier c s c2 s2 := by
  unfold p2pFactored p2pFourier
  have h1c2 : (1 : R) - c2 = ofNatF 2 * (1 - c * c) := by
    rw [hc2]
    have h2 : ofNatF (R := R) 2 = 1 + 1 := rfl
    rw [left_distrib_sub, mul_one]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    rw [h2]
    ac_rfl
  have h1cc : (1 : R) - c * c = (1 - c) * (1 + c) := by
    rw [OrderedField.left_distrib, right_distrib_sub, right_distrib_sub,
        OrderedField.one_mul, OrderedField.one_mul, mul_one]
    simp only [sub_eq_add_neg]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (-c) c (-(c * c)),
        OrderedField.add_left_neg, OrderedField.zero_add]
  -- Simplify RHS into (1 - c) * (a1 + beta*(1 + c) + gamma*s)
  have ha2term : p2pA2 * (1 - c2) = (1 - c) * (p2pBeta * (1 + c)) := by
    rw [h1c2, h1cc, ← OrderedField.mul_assoc, OrderedField.mul_comm p2pA2 (ofNatF 2),
        p2p_two_a2, OrderedField.mul_comm p2pBeta ((1 - c) * (1 + c)),
        OrderedField.mul_assoc, OrderedField.mul_comm (1 + c) p2pBeta]
  have hb1 : (p2pB1 : R) = -p2pGamma := by
    unfold p2pB1 p2pGamma
    rw [neg_neg]
  have hsterm : -(p2pB1 * s) - p2pB2 * s2 = (1 - c) * (p2pGamma * s) := by
    rw [hb1, hs2, neg_mul, neg_neg]
    have hsub : p2pB2 * (ofNatF 2 * (s * c)) = (p2pGamma * s) * c := by
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm p2pB2 (ofNatF 2),
          p2p_two_b2, OrderedField.mul_assoc]
    rw [hsub, right_distrib_sub, OrderedField.one_mul,
        OrderedField.mul_comm c (p2pGamma * s)]
  have hrhs_reorg :
      p2pA1 * (1 - c) + p2pA2 * (1 - c2) - p2pB1 * s - p2pB2 * s2
      = (p2pA1 * (1 - c) + p2pA2 * (1 - c2)) + (-(p2pB1 * s) - p2pB2 * s2) := by
    simp only [sub_eq_add_neg, OrderedField.add_assoc]
  rw [hrhs_reorg, ha2term, hsterm, OrderedField.mul_comm p2pA1 (1 - c),
      ← OrderedField.left_distrib, ← OrderedField.left_distrib]
  apply congrArg ((1 - c) * ·)
  have halph : p2pA1 + p2pBeta * (1 + c) = p2pAlpha + p2pBeta * c := by
    rw [OrderedField.left_distrib, mul_one, ← OrderedField.add_assoc]
    have hsum : (p2pA1 : R) + p2pBeta = p2pAlpha := by
      rw [← p2p_alpha_sub_beta, sub_add_cancel]
    rw [hsum]
  rw [halph]

/-- Exact vanishing `P_2^+(0) = 0` (`c = 1, s = 0`). -/
theorem p2p_zero_at_zero : p2pFactored (R := R) 1 0 = 0 := by
  unfold p2pFactored
  rw [sub_self, zero_mul]

/-- Exact rational boundary deficit `1 - 4 * (119/400) = -19/100`. -/
theorem p2p_boundary_deficit : (1 : R) - ofNatF 4 * p2pMean = p2pDeficit := by
  unfold p2pMean p2pDeficit
  have h4 : (ofNatF 4 : R) * (ofNatF 119 / ofNatF 400) = ofNatF 119 / ofNatF 100 := by
    have h41 : (ofNatF 4 : R) = ofNatF 4 / ofNatF 1 := by
      rw [ofNatF_one, div_eq_mul_inv]
      have hinv1 : OrderedField.inv (1 : R) = 1 := by
        have h := OrderedField.mul_inv_cancel (1 : R) (fun h0 => OrderedField.zero_ne_one h0.symm)
        rwa [OrderedField.one_mul] at h
      rw [hinv1, mul_one]
    rw [h41, ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  rw [h4]
  have h1 : (1 : R) = ofNatF 100 / ofNatF 100 :=
    (div_self (ofNatF 100) (ofNatF_ne_zero (by decide))).symm
  have h119 : ofNatF (R := R) 119 = ofNatF 100 + ofNatF 19 := by
    rw [← ofNatF_add]
  rw [h1, h119, add_div]
  simp only [sub_eq_add_neg, neg_add]
  rw [← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]

/-- Exact coefficient identity `4 * p2pMean = 119 / 100`. -/
theorem p2p_four_mean : ofNatF 4 * (p2pMean : R) = ofNatF 119 / ofNatF 100 := by
  unfold p2pMean
  have h41 : (ofNatF 4 : R) = ofNatF 4 / ofNatF 1 := by
    rw [ofNatF_one, div_eq_mul_inv]
    have hinv1 : OrderedField.inv (1 : R) = 1 := by
      have h := OrderedField.mul_inv_cancel (1 : R) (fun h0 => OrderedField.zero_ne_one h0.symm)
      rwa [OrderedField.one_mul] at h
    rw [hinv1, mul_one]
  rw [h41, ofNatF_div_mul (by decide) (by decide)]
  exact ofNatF_div_eq (by decide) (by decide) (by decide)

/-- Strict positivity of the non-convex Polya deficit `(119/100) * rho1 - 1 > 0 ↔ rho1 > 100/119`. -/
theorem p2p_rho1_deficit_pos_iff (rho1 : R) :
    (0 : R) < (ofNatF 119 / ofNatF 100) * rho1 - 1 ↔ p2pRho1Threshold < rho1 := by
  unfold p2pRho1Threshold
  have h100pos : (0 : R) < ofNatF 100 := ofNatF_pos (by decide)
  have h119pos : (0 : R) < ofNatF 119 := ofNatF_pos (by decide)
  have h100ne : ofNatF (R := R) 100 ≠ 0 := ne_zero_of_pos h100pos
  have h119ne : ofNatF (R := R) 119 ≠ 0 := ne_zero_of_pos h119pos
  have hratio_pos : (0 : R) < ofNatF 119 / ofNatF 100 := div_pos h119pos h100pos
  have hprod : (ofNatF 119 / ofNatF 100 : R) * (ofNatF 100 / ofNatF 119) = 1 := by
    rw [ofNatF_div_mul (by decide) (by decide)]
    have hcomm : 119 * 100 = 100 * 119 := Nat.mul_comm 119 100
    rw [hcomm]
    exact div_self _ (ofNatF_ne_zero (by decide))
  constructor
  · intro h
    have h1 : (1 : R) < (ofNatF 119 / ofNatF 100) * rho1 := lt_of_sub_pos h
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos h100pos h119pos)
    rw [mul_one, ← OrderedField.mul_assoc,
        OrderedField.mul_comm (ofNatF 100 / ofNatF 119) (ofNatF 119 / ofNatF 100),
        hprod, OrderedField.one_mul] at h2
    exact h2
  · intro h
    have h1 := mul_lt_mul_of_pos_left h hratio_pos
    rw [hprod] at h1
    exact sub_pos_of_lt h1

/-- Exact rational sum-of-squares certificate:
    `(1/8)^2 + (-3/25)^2 = 1201/40000 ≤ (7/40)^2 = 1225/40000 < (9/25)^2 = 5184/40000`. -/
theorem p2p_coeff_sq_le_seven_fortieths :
    (p2pBeta : R) * p2pBeta + p2pGamma * p2pGamma
      ≤ (ofNatF 7 / ofNatF 40) * (ofNatF 7 / ofNatF 40) := by
  unfold p2pBeta p2pGamma
  rw [neg_mul_neg, ofNatF_div_mul (by decide) (by decide),
      ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
      ofNatF_div_add (by decide) (by decide)]
  exact ofNatF_div_le (by decide) (by decide) (by decide)

theorem p2p_nonneg_margin_sq :
    (p2pBeta : R) * p2pBeta + p2pGamma * p2pGamma < p2pAlpha * p2pAlpha := by
  unfold p2pAlpha p2pBeta p2pGamma
  rw [neg_mul_neg, ofNatF_div_mul (by decide) (by decide),
      ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
      ofNatF_div_add (by decide) (by decide)]
  exact ofNatF_div_lt (by decide) (by decide) (by decide)

/-- Lagrange / Cauchy-Schwarz algebraic identity in any `OrderedField R`. -/
theorem lagrange_two_sq (a b c s : R) :
    (a * c + b * s) * (a * c + b * s) + (b * c - a * s) * (b * c - a * s)
      = (a * a + b * b) * (c * c + s * s) := by
  have h1 : (a * c + b * s) * (a * c + b * s)
      = (a * a) * (c * c) + ((a * b) * (c * s) + (a * b) * (c * s)) + (b * b) * (s * s) := by
    rw [OrderedField.left_distrib, right_distrib, right_distrib]
    have ha : (a * c) * (a * c) = (a * a) * (c * c) := by
      rw [OrderedField.mul_assoc, mul_left_comm c a c, ← OrderedField.mul_assoc]
    have hb : (b * s) * (b * s) = (b * b) * (s * s) := by
      rw [OrderedField.mul_assoc, mul_left_comm s b s, ← OrderedField.mul_assoc]
    have hab1 : (a * c) * (b * s) = (a * b) * (c * s) := by
      rw [OrderedField.mul_assoc, mul_left_comm c b s, ← OrderedField.mul_assoc]
    have hab2 : (b * s) * (a * c) = (a * b) * (c * s) := by
      rw [OrderedField.mul_comm (b * s) (a * c), hab1]
    rw [ha, hb, hab1, hab2, OrderedField.add_assoc, ← OrderedField.add_assoc ((a * b) * (c * s)),
        ← OrderedField.add_assoc]
  have h2 : (b * c - a * s) * (b * c - a * s)
      = (b * b) * (c * c) - ((a * b) * (c * s) + (a * b) * (c * s)) + (a * a) * (s * s) := by
    rw [left_distrib_sub, right_distrib_sub, right_distrib_sub]
    have ha : (a * s) * (a * s) = (a * a) * (s * s) := by
      rw [OrderedField.mul_assoc, mul_left_comm s a s, ← OrderedField.mul_assoc]
    have hb : (b * c) * (b * c) = (b * b) * (c * c) := by
      rw [OrderedField.mul_assoc, mul_left_comm c b c, ← OrderedField.mul_assoc]
    have hab1 : (b * c) * (a * s) = (a * b) * (c * s) := by
      rw [OrderedField.mul_assoc, mul_left_comm c a s, ← OrderedField.mul_assoc,
          OrderedField.mul_comm b a]
    have hab2 : (a * s) * (b * c) = (a * b) * (c * s) := by
      rw [OrderedField.mul_comm (a * s) (b * c), hab1]
    rw [ha, hb, hab1, hab2]
    simp only [sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_assoc]
  rw [h1, h2]
  have hcross : ∀ u v w x y : R, (u + v + w) + (x + (-v) + y) = (u + x) + (w + y) := by
    intro u v w x y
    have hre : (u + v + w) + (x + (-v) + y) = (u + x) + (w + y) + (v + (-v)) := by ac_rfl
    rw [hre, add_right_neg, add_zero]
  have h2' : (b * b) * (c * c) - ((a * b) * (c * s) + (a * b) * (c * s)) + (a * a) * (s * s)
      = (b * b) * (c * c) + (-((a * b) * (c * s) + (a * b) * (c * s))) + (a * a) * (s * s) := rfl
  rw [h2', hcross, OrderedField.left_distrib, right_distrib, right_distrib]
  ac_rfl

/-- Strict uniform lower bound `37/200 ≤ 9/25 + (1/8)c - (3/25)s` for any `(c, s)` on the unit circle. -/
theorem p2p_second_factor_ge (c s : R) (hcs : c * c + s * s = 1) :
    (ofNatF 37 / ofNatF 200 : R) ≤ p2pAlpha + p2pBeta * c + p2pGamma * s := by
  have hlag := lagrange_two_sq p2pBeta p2pGamma c s
  rw [hcs, mul_one] at hlag
  have hsq_le : (p2pBeta * c + p2pGamma * s) * (p2pBeta * c + p2pGamma * s)
      ≤ (ofNatF 7 / ofNatF 40) * (ofNatF 7 / ofNatF 40) := by
    have h1 : (p2pBeta * c + p2pGamma * s) * (p2pBeta * c + p2pGamma * s)
        ≤ (p2pBeta * c + p2pGamma * s) * (p2pBeta * c + p2pGamma * s)
          + (p2pGamma * c - p2pBeta * s) * (p2pGamma * c - p2pBeta * s) := by
      have h0 := OrderedField.add_le_add_left 0
        ((p2pGamma * c - p2pBeta * s) * (p2pGamma * c - p2pBeta * s))
        ((p2pBeta * c + p2pGamma * s) * (p2pBeta * c + p2pGamma * s))
        (sq_nonneg (p2pGamma * c - p2pBeta * s))
      rwa [add_zero] at h0
    rw [hlag] at h1
    exact OrderedField.le_trans h1 p2p_coeff_sq_le_seven_fortieths
  have h740_nonneg : (0 : R) ≤ ofNatF 7 / ofNatF 40 :=
    div_nonneg (ofNatF_nonneg 7) (ofNatF_pos (by decide))
  have hlb : -(ofNatF 7 / ofNatF 40 : R) ≤ p2pBeta * c + p2pGamma * s :=
    (bounds_of_sq_le_sq h740_nonneg hsq_le).1
  have hadd := OrderedField.add_le_add_left _ _ p2pAlpha hlb
  have hconst : (p2pAlpha : R) + -(ofNatF 7 / ofNatF 40) = ofNatF 37 / ofNatF 200 := by
    unfold p2pAlpha
    have hsum : (ofNatF 37 / ofNatF 200 : R) + ofNatF 7 / ofNatF 40 = ofNatF 9 / ofNatF 25 := by
      rw [ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← hsum]
    change ((ofNatF 37 / ofNatF 200 : R) + ofNatF 7 / ofNatF 40) - ofNatF 7 / ofNatF 40 = _
    exact add_sub_cancel _ _
  rw [hconst, ← OrderedField.add_assoc] at hadd
  exact hadd

/-- **Algebraic Non-Negativity of `P_2^+(x)` (Lemma 1, Part 1):**
    For EVERY `(c, s)` on the unit circle (`c^2 + s^2 = 1`) in ANY `OrderedField R`,
      `0 ≤ (1 - c) * (9/25 + (1/8)*c - (3/25)*s)`. -/
theorem p2p_nonneg (c s : R) (hcs : c * c + s * s = 1) :
    (0 : R) ≤ p2pFactored c s := by
  unfold p2pFactored
  have hc_sq : c * c ≤ (1 : R) * 1 := by
    rw [mul_one, ← hcs]
    have h0 := OrderedField.add_le_add_left 0 (s * s) (c * c) (sq_nonneg s)
    rwa [add_zero] at h0
  have hc_le_one : c ≤ 1 := (bounds_of_sq_le_sq (le_of_lt zero_lt_one) hc_sq).2
  have h1mc : (0 : R) ≤ 1 - c := sub_nonneg_of_le hc_le_one
  have hfac : (0 : R) ≤ p2pAlpha + p2pBeta * c + p2pGamma * s :=
    OrderedField.le_trans (div_nonneg (ofNatF_nonneg 37) (ofNatF_pos (by decide)))
      (p2p_second_factor_ge c s hcs)
  exact OrderedField.mul_nonneg h1mc hfac

end PositiveMinorantP2Plus

section HigherDegreeVaalerAndFloor

variable {R : Type} [OrderedField R]

/-! ### Exact rational Vaaler `N = 3` and `N = 4` identities (Theorem 2) -/

def vaalerN3A1 : R := ofNatF 3 / ofNatF 16
def vaalerN3A2 : R := ofNatF 2 / ofNatF 16
def vaalerN3A3 : R := ofNatF 1 / ofNatF 16

theorem vaalerN3_mean_eq :
    (vaalerN3A1 : R) + vaalerN3A2 + vaalerN3A3 = ofNatF 3 / ofNatF 8 := by
  unfold vaalerN3A1 vaalerN3A2 vaalerN3A3
  rw [← add_div, ← add_div, ← ofNatF_add, ← ofNatF_add]
  exact ofNatF_div_eq (by decide) (by decide) (by decide)

theorem vaalerN3_boundary_deficit :
    (1 : R) - ofNatF 4 * (ofNatF 3 / ofNatF 8) = -(ofNatF 1 / ofNatF 2) := by
  have h4 : (ofNatF 4 : R) * (ofNatF 3 / ofNatF 8) = ofNatF 3 / ofNatF 2 := by
    have h41 : (ofNatF 4 : R) = ofNatF 4 / ofNatF 1 := by
      rw [ofNatF_one, div_eq_mul_inv]
      have hinv1 : OrderedField.inv (1 : R) = 1 := by
        have h := OrderedField.mul_inv_cancel (1 : R) (fun h0 => OrderedField.zero_ne_one h0.symm)
        rwa [OrderedField.one_mul] at h
      rw [hinv1, mul_one]
    rw [h41, ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  rw [h4]
  have h1 : (1 : R) = ofNatF 2 / ofNatF 2 :=
    (div_self (ofNatF 2) (ofNatF_ne_zero (by decide))).symm
  have h3 : ofNatF (R := R) 3 = ofNatF 2 + ofNatF 1 := by rw [← ofNatF_add]
  rw [h1, h3, add_div]
  simp only [sub_eq_add_neg, neg_add]
  rw [← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]

def vaalerN4A1 : R := ofNatF 4 / ofNatF 25
def vaalerN4A2 : R := ofNatF 3 / ofNatF 25
def vaalerN4A3 : R := ofNatF 2 / ofNatF 25
def vaalerN4A4 : R := ofNatF 1 / ofNatF 25

theorem vaalerN4_mean_eq :
    (vaalerN4A1 : R) + vaalerN4A2 + vaalerN4A3 + vaalerN4A4 = ofNatF 2 / ofNatF 5 := by
  unfold vaalerN4A1 vaalerN4A2 vaalerN4A3 vaalerN4A4
  rw [← add_div, ← add_div, ← add_div, ← ofNatF_add, ← ofNatF_add, ← ofNatF_add]
  exact ofNatF_div_eq (by decide) (by decide) (by decide)

theorem vaalerN4_boundary_deficit :
    (1 : R) - ofNatF 4 * (ofNatF 2 / ofNatF 5) = -(ofNatF 3 / ofNatF 5) := by
  have h4 : (ofNatF 4 : R) * (ofNatF 2 / ofNatF 5) = ofNatF 8 / ofNatF 5 := by
    have h41 : (ofNatF 4 : R) = ofNatF 4 / ofNatF 1 := by
      rw [ofNatF_one, div_eq_mul_inv]
      have hinv1 : OrderedField.inv (1 : R) = 1 := by
        have h := OrderedField.mul_inv_cancel (1 : R) (fun h0 => OrderedField.zero_ne_one h0.symm)
        rwa [OrderedField.one_mul] at h
      rw [hinv1, mul_one]
    rw [h41, ofNatF_div_mul (by decide) (by decide)]
  rw [h4]
  have h1 : (1 : R) = ofNatF 5 / ofNatF 5 :=
    (div_self (ofNatF 5) (ofNatF_ne_zero (by decide))).symm
  have h8 : ofNatF (R := R) 8 = ofNatF 5 + ofNatF 3 := by rw [← ofNatF_add]
  rw [h1, h8, add_div]
  simp only [sub_eq_add_neg, neg_add]
  rw [← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]

/-! ### Exact rational threshold for floor-controlled Vaaler `P_2` (`m_2 = 1/14`, Theorem 1(b)) -/

/-- For `m_2 = 1/14` and `rho ≤ 1`, the floor-controlled `P_2` deficit
    `(4/3) * rho1 - 4 * (1/14) * (1 - rho1) - 1 = (34/21) * rho1 - 27/21`
    is strictly positive iff `rho1 > 27/34 ≈ 0.79412`. -/
theorem p2_floor_deficit_rewrite (rho1 : R) :
    (ofNatF 4 / ofNatF 3) * rho1 - ofNatF 4 * (ofNatF 1 / ofNatF 14) * (1 - rho1) - 1
      = (ofNatF 34 / ofNatF 21) * rho1 - ofNatF 27 / ofNatF 21 := by
  have h414 : (ofNatF 4 : R) * (ofNatF 1 / ofNatF 14) = ofNatF 2 / ofNatF 7 := by
    have h41 : (ofNatF 4 : R) = ofNatF 4 / ofNatF 1 := by
      rw [ofNatF_one, div_eq_mul_inv]
      have hinv1 : OrderedField.inv (1 : R) = 1 := by
        have h := OrderedField.mul_inv_cancel (1 : R) (fun h0 => OrderedField.zero_ne_one h0.symm)
        rwa [OrderedField.one_mul] at h
      rw [hinv1, mul_one]
    rw [h41, ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  rw [h414, left_distrib_sub, mul_one]
  have hsum_coeff : (ofNatF 4 / ofNatF 3 : R) + ofNatF 2 / ofNatF 7 = ofNatF 34 / ofNatF 21 := by
    rw [ofNatF_div_add (by decide) (by decide)]
  have hsum_const : (ofNatF 2 / ofNatF 7 : R) + 1 = ofNatF 27 / ofNatF 21 := by
    have h1 : (1 : R) = ofNatF 1 / ofNatF 1 :=
      (div_self (ofNatF 1) (ofNatF_ne_zero (by decide))).symm
    rw [h1, ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  -- Reorder: (4/3)*rho1 - ((2/7) - (2/7)*rho1) - 1 = ((4/3) + (2/7))*rho1 - ((2/7) + 1)
  rw [← hsum_coeff, ← hsum_const, right_distrib]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  ac_rfl

theorem p2_floor_threshold_pos_iff (rho1 : R) :
    (0 : R) < (ofNatF 34 / ofNatF 21) * rho1 - ofNatF 27 / ofNatF 21
      ↔ ofNatF 27 / ofNatF 34 < rho1 := by
  have h21pos : (0 : R) < ofNatF 21 := ofNatF_pos (by decide)
  have h34pos : (0 : R) < ofNatF 34 := ofNatF_pos (by decide)
  have hratio : (0 : R) < ofNatF 34 / ofNatF 21 := div_pos h34pos h21pos
  have hprod : (ofNatF 34 / ofNatF 21 : R) * (ofNatF 27 / ofNatF 34) = ofNatF 27 / ofNatF 21 := by
    rw [ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  constructor
  · intro h
    have h1 : (ofNatF 27 / ofNatF 21 : R) < (ofNatF 34 / ofNatF 21) * rho1 := lt_of_sub_pos h
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos h21pos h34pos)
    have hinv_prod : (ofNatF 21 / ofNatF 34 : R) * (ofNatF 34 / ofNatF 21) = 1 := by
      rw [ofNatF_div_mul (by decide) (by decide)]
      have hc : 21 * 34 = 34 * 21 := Nat.mul_comm 21 34
      rw [hc]
      exact div_self _ (ofNatF_ne_zero (by decide))
    have hlhs : (ofNatF 21 / ofNatF 34 : R) * (ofNatF 27 / ofNatF 21) = ofNatF 27 / ofNatF 34 := by
      rw [ofNatF_div_mul (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [hlhs, ← OrderedField.mul_assoc, hinv_prod, OrderedField.one_mul] at h2
    exact h2
  · intro h
    have h1 := mul_lt_mul_of_pos_left h hratio
    rw [hprod] at h1
    exact sub_pos_of_lt h1

/-- Monotonicity of the floor-controlled Vaaler `P_2` deficit: for any `0 ≤ m2 ≤ 1/14`
    and `rho1 ≤ rho ≤ 1`, `(4/3) * rho1 - 4 * m2 * (rho - rho1) - 1` is strictly
    positive whenever `rho1 > 27/34`. -/
theorem p2_floor_general_deficit_pos {m2 rho rho1 : R}
    (hm2_nonneg : (0 : R) ≤ m2) (hm2_le : m2 ≤ ofNatF 1 / ofNatF 14)
    (hrho1_le_rho : rho1 ≤ rho) (hrho_le_one : rho ≤ 1)
    (hrho1_gt : ofNatF 27 / ofNatF 34 < rho1) :
    (0 : R) < (ofNatF 4 / ofNatF 3) * rho1 - ofNatF 4 * m2 * (rho - rho1) - 1 := by
  have h4pos : (0 : R) < ofNatF 4 := ofNatF_pos (by decide)
  have hdiff_nonneg : (0 : R) ≤ rho - rho1 := sub_nonneg_of_le hrho1_le_rho
  have hdiff_le : rho - rho1 ≤ 1 - rho1 := sub_le_sub hrho_le_one (OrderedField.le_refl rho1)
  have h1 : ofNatF 4 * m2 * (rho - rho1) ≤ ofNatF 4 * (ofNatF 1 / ofNatF 14) * (1 - rho1) := by
    have h4m_le : ofNatF 4 * m2 ≤ ofNatF 4 * (ofNatF 1 / ofNatF 14) :=
      mul_le_mul_of_nonneg_left hm2_le (le_of_lt h4pos)
    have h4m_nonneg : (0 : R) ≤ ofNatF 4 * m2 :=
      OrderedField.mul_nonneg (le_of_lt h4pos) hm2_nonneg
    have hstep1 : ofNatF 4 * m2 * (rho - rho1) ≤ ofNatF 4 * m2 * (1 - rho1) :=
      mul_le_mul_of_nonneg_left hdiff_le h4m_nonneg
    have h1m_nonneg : (0 : R) ≤ 1 - rho1 :=
      OrderedField.le_trans hdiff_nonneg hdiff_le
    have hstep2 : ofNatF 4 * m2 * (1 - rho1) ≤ ofNatF 4 * (ofNatF 1 / ofNatF 14) * (1 - rho1) :=
      mul_le_mul_of_nonneg_right h4m_le h1m_nonneg
    exact OrderedField.le_trans hstep1 hstep2
  have hge :
      (ofNatF 4 / ofNatF 3) * rho1 - ofNatF 4 * (ofNatF 1 / ofNatF 14) * (1 - rho1) - 1
      ≤ (ofNatF 4 / ofNatF 3) * rho1 - ofNatF 4 * m2 * (rho - rho1) - 1 := by
    apply sub_le_sub _ (OrderedField.le_refl 1)
    exact sub_le_sub (OrderedField.le_refl _) h1
  have hpos : (0 : R) < (ofNatF 4 / ofNatF 3) * rho1 - ofNatF 4 * (ofNatF 1 / ofNatF 14) * (1 - rho1) - 1 := by
    rw [p2_floor_deficit_rewrite]
    exact (p2_floor_threshold_pos_iff rho1).mpr hrho1_gt
  exact lt_of_lt_of_le hpos hge

end HigherDegreeVaalerAndFloor

section RigorousFloorAndSpecialAngles

variable {R : Type} [OrderedField R]

/-! ### Exact algebraic proof of `P_2(x) ≥ -1/14` (`m_2 < 1/14`) via 3-square SOS certificate -/

/-- Rational approximation to the Vaaler degree-2 minorant `P_2(c, s)` with
    `b10 = 293/1250` and `b20 = 21/500` (so `2 * b20 = 21/250`). -/
def vaalerP2Rat (c s : R) : R :=
  (ofNatF 2 / ofNatF 9) * (1 - c) + (ofNatF 2 / ofNatF 9) * (1 - c * c)
    - (ofNatF 293 / ofNatF 1250 + ofNatF 21 / ofNatF 250 * c) * s

/-- Exact Vaaler degree-2 minorant `P_2(x)` at `c = cos(2*pi*x), s = sin(2*pi*x)`,
    parameterized by `pi` and `s3 = sqrt(3)`. -/
def vaalerP2 (pi s3 c s : R) : R :=
  (ofNatF 2 / ofNatF 9) * (1 - c) + (ofNatF 2 / ofNatF 9) * (1 - c * c)
    - ((1 / (ofNatF 3 * pi) + ofNatF 2 / (ofNatF 9 * s3))
        + ofNatF 2 * (1 / (ofNatF 3 * pi) - 1 / (ofNatF 9 * s3)) * c) * s

/-- General 3-square sum-of-squares non-negativity certificate for a quadratic
    polynomial on the unit circle `c^2 + s^2 = 1` in any `OrderedField R`. -/
theorem circle_quad_sos_nonneg
    {q0 qc qs qcc qcs qss lam w1 a1 b1 w2 b2 w3 c s : R}
    (hcs : c * c + s * s = 1)
    (hw1 : (0 : R) ≤ w1) (hw2 : (0 : R) ≤ w2) (hw3 : (0 : R) ≤ w3)
    (h0 : q0 - lam = w1 * (b1 * b1) + w2 * (b2 * b2) + w3)
    (hc : qc = ofNatF 2 * w1 * a1 * b1 + ofNatF 2 * w2 * b2)
    (hs : qs = ofNatF 2 * w1 * b1)
    (hcc : qcc + lam = w1 * (a1 * a1) + w2)
    (hcs_c : qcs = ofNatF 2 * w1 * a1)
    (hss : qss + lam = w1) :
    (0 : R) ≤ q0 + qc * c + qs * s + qcc * (c * c) + qcs * (c * s) + qss * (s * s) := by
  have h2 : ofNatF (R := R) 2 = 1 + 1 := rfl
  have hsq1 : (s + a1 * c + b1) * (s + a1 * c + b1)
      = (s * s) + (ofNatF 2 * a1) * (c * s) + (ofNatF 2 * b1) * s
        + (a1 * a1) * (c * c) + (ofNatF 2 * a1 * b1) * c + (b1 * b1) := by
    rw [OrderedField.left_distrib, OrderedField.left_distrib, right_distrib, right_distrib,
        right_distrib, right_distrib, right_distrib, right_distrib, h2]
    simp only [right_distrib, OrderedField.one_mul]
    ac_rfl
  have hsq2 : (c + b2) * (c + b2)
      = (c * c) + (ofNatF 2 * b2) * c + (b2 * b2) := by
    rw [OrderedField.left_distrib, right_distrib, right_distrib, h2]
    simp only [right_distrib, OrderedField.one_mul]
    ac_rfl
  have hrhs_nonneg :
      (0 : R) ≤ w1 * ((s + a1 * c + b1) * (s + a1 * c + b1))
        + w2 * ((c + b2) * (c + b2)) + w3 :=
    add_nonneg
      (add_nonneg
        (OrderedField.mul_nonneg hw1 (sq_nonneg _))
        (OrderedField.mul_nonneg hw2 (sq_nonneg _)))
      hw3
  have hident :
      q0 + qc * c + qs * s + qcc * (c * c) + qcs * (c * s) + qss * (s * s)
      = w1 * ((s + a1 * c + b1) * (s + a1 * c + b1))
        + w2 * ((c + b2) * (c + b2)) + w3 := by
    have hlam0 : q0 = (q0 - lam) + lam := (sub_add_cancel q0 lam).symm
    have hlam1 : lam = lam * (c * c) + lam * (s * s) := by
      rw [← OrderedField.left_distrib, hcs, mul_one]
    have hlhs_shift :
        q0 + qc * c + qs * s + qcc * (c * c) + qcs * (c * s) + qss * (s * s)
        = (q0 - lam) + qc * c + qs * s + (qcc + lam) * (c * c)
          + qcs * (c * s) + (qss + lam) * (s * s) := by
      calc q0 + qc * c + qs * s + qcc * (c * c) + qcs * (c * s) + qss * (s * s)
        _ = ((q0 - lam) + (lam * (c * c) + lam * (s * s))) + qc * c + qs * s
            + qcc * (c * c) + qcs * (c * s) + qss * (s * s) := by rw [← hlam1, ← hlam0]
        _ = (q0 - lam) + qc * c + qs * s + (qcc + lam) * (c * c)
            + qcs * (c * s) + (qss + lam) * (s * s) := by
          rw [right_distrib qcc lam (c * c), right_distrib qss lam (s * s)]
          ac_rfl
    rw [hlhs_shift, h0, hc, hs, hcc, hcs_c, hss, hsq1, hsq2]
    simp only [OrderedField.left_distrib, right_distrib]
    ac_rfl
  rw [hident]
  exact hrhs_nonneg

private theorem ofNatF_one_div_eq (a : Nat) : (ofNatF a : R) = ofNatF a / ofNatF 1 := by
  rw [ofNatF_one, div_eq_mul_inv]
  have hinv1 : OrderedField.inv (1 : R) = 1 := by
    have h := OrderedField.mul_inv_cancel (1 : R) (fun h0 => OrderedField.zero_ne_one h0.symm)
    rwa [OrderedField.one_mul] at h
  rw [hinv1, mul_one]

/-- Exact rational 3-square SOS lower bound:
    for all `(c, s)` with `c^2 + s^2 = 1`, `vaalerP2Rat c s ≥ -1/14 + 1/5000`. -/
theorem vaalerP2Rat_lower_bound (c s : R) (hcs : c * c + s * s = 1) :
    -(ofNatF 1 / ofNatF 14) + ofNatF 1 / ofNatF 5000 ≤ vaalerP2Rat c s := by
  apply le_of_sub_nonneg
  have hrew :
      vaalerP2Rat c s - (-(ofNatF 1 / ofNatF 14) + ofNatF 1 / ofNatF 5000)
      = (ofNatF 162437 / ofNatF 315000)
        + (-(ofNatF 2 / ofNatF 9)) * c
        + (-(ofNatF 293 / ofNatF 1250)) * s
        + (-(ofNatF 2 / ofNatF 9)) * (c * c)
        + (-(ofNatF 21 / ofNatF 250)) * (c * s)
        + (0 : R) * (s * s) := by
    unfold vaalerP2Rat
    have hq0 : (ofNatF 2 / ofNatF 9 : R) + ofNatF 2 / ofNatF 9
        + ofNatF 1 / ofNatF 14 - ofNatF 1 / ofNatF 5000
        = ofNatF 162437 / ofNatF 315000 := by
      have hsum1 : (ofNatF 2 / ofNatF 9 : R) + ofNatF 2 / ofNatF 9 = ofNatF 4 / ofNatF 9 := by
        rw [← add_div, ← ofNatF_add]
      have hsum2 : (ofNatF 4 / ofNatF 9 : R) + ofNatF 1 / ofNatF 14 = ofNatF 65 / ofNatF 126 := by
        rw [ofNatF_div_add (by decide) (by decide)]
      have hdiff : (ofNatF 162437 / ofNatF 315000 : R) + ofNatF 1 / ofNatF 5000 = ofNatF 65 / ofNatF 126 := by
        rw [ofNatF_div_add (by decide) (by decide)]
        exact ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [hsum1, hsum2, ← hdiff, add_sub_cancel]
    rw [left_distrib_sub, left_distrib_sub, right_distrib, zero_mul, add_zero]
    simp only [mul_one]
    rw [← hq0]
    simp only [sub_eq_add_neg, neg_add, neg_neg, neg_mul, OrderedField.mul_assoc]
    ac_rfl
  rw [hrew]
  refine circle_quad_sos_nonneg (lam := ofNatF 9 / ofNatF 25)
    (w1 := ofNatF 9 / ofNatF 25)
    (a1 := -(ofNatF 7 / ofNatF 60))
    (b1 := -(ofNatF 293 / ofNatF 900))
    (w2 := ofNatF 11959 / ofNatF 90000)
    (b2 := -(ofNatF 56153 / ofNatF 59795))
    (w3 := ofNatF 1257619 / ofNatF 3767085000)
    hcs
    (div_nonneg (ofNatF_nonneg 9) (ofNatF_pos (by decide)))
    (div_nonneg (ofNatF_nonneg 11959) (ofNatF_pos (by decide)))
    (div_nonneg (ofNatF_nonneg 1257619) (ofNatF_pos (by decide)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · -- q0 - lam = w1*b1^2 + w2*b2^2 + w3
    have ht1 : (ofNatF 9 / ofNatF 25 : R) * (-(ofNatF 293 / ofNatF 900) * -(ofNatF 293 / ofNatF 900))
        = ofNatF 85849 / ofNatF 2250000 := by
      rw [neg_mul_neg, ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have ht2 : (ofNatF 11959 / ofNatF 90000 : R) * (-(ofNatF 56153 / ofNatF 59795) * -(ofNatF 56153 / ofNatF 59795))
        = ofNatF 3153159409 / ofNatF 26907750000 := by
      rw [neg_mul_neg, ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have ht23 : (ofNatF 3153159409 / ofNatF 26907750000 : R) + ofNatF 1257619 / ofNatF 3767085000
        = ofNatF 616969 / ofNatF 5250000 := by
      rw [ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have ht123 : (ofNatF 85849 / ofNatF 2250000 : R) + ofNatF 616969 / ofNatF 5250000
        = ofNatF 49037 / ofNatF 315000 := by
      rw [ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [ht1, ht2, OrderedField.add_assoc, ht23, ht123]
    have hadd : (ofNatF 49037 / ofNatF 315000 : R) + ofNatF 9 / ofNatF 25
        = ofNatF 162437 / ofNatF 315000 := by
      rw [ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← hadd, add_sub_cancel]
  · -- qc = 2*w1*a1*b1 + 2*w2*b2
    have ht1 : (ofNatF 2 : R) * (ofNatF 9 / ofNatF 25) * -(ofNatF 7 / ofNatF 60) * -(ofNatF 293 / ofNatF 900)
        = ofNatF (2 * 9 * 7 * 293) / ofNatF (1 * 25 * 60 * 900) := by
      rw [mul_neg, mul_neg, neg_mul, neg_neg, ofNatF_one_div_eq 2,
          ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
          ofNatF_div_mul (by decide) (by decide)]
    have ht2 : (ofNatF 2 : R) * (ofNatF 11959 / ofNatF 90000) * -(ofNatF 56153 / ofNatF 59795)
        = -(ofNatF (2 * 11959 * 56153) / ofNatF (1 * 90000 * 59795)) := by
      rw [mul_neg, ofNatF_one_div_eq 2,
          ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
    rw [ht1, ht2]
    have hpos : (ofNatF 2 / ofNatF 9 : R) + ofNatF (2 * 9 * 7 * 293) / ofNatF (1 * 25 * 60 * 900)
        = ofNatF (2 * 11959 * 56153) / ofNatF (1 * 90000 * 59795) := by
      rw [ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← hpos, neg_add, OrderedField.add_comm (-(ofNatF 2 / ofNatF 9)),
        ← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
  · -- qs = 2*w1*b1
    rw [ofNatF_one_div_eq 2, mul_neg, ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_mul (by decide) (by decide)]
    apply congrArg Neg.neg
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  · -- qcc + lam = w1*a1^2 + w2
    rw [neg_mul_neg, ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_mul (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    have hsum : (ofNatF 2 / ofNatF 9 : R) + ofNatF (9 * (7 * 7) * 90000 + 11959 * (25 * (60 * 60)))
        / ofNatF (25 * (60 * 60) * 90000) = ofNatF 9 / ofNatF 25 := by
      rw [ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← hsum, ← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add]
  · -- qcs = 2*w1*a1
    rw [ofNatF_one_div_eq 2, mul_neg, ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_mul (by decide) (by decide)]
    apply congrArg Neg.neg
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  · -- qss + lam = w1
    exact OrderedField.zero_add _

/-- **Rigorous Proof of `m_2 < 1/14` (`P_2(x) ≥ -1/14` for all `x`, Lemma 1b / Theorem 1(b)):**
    For any `pi ∈ [31415/10000, 31416/10000]`, `s3 > 0` with `s3^2 = 3`, and any
    `(c, s)` on the unit circle `c^2 + s^2 = 1` in any `OrderedField R`,
      `-(1/14) ≤ vaalerP2 pi s3 c s`. -/
theorem vaalerP2_ge_neg_one_fourteenth {pi s3 : R}
    (hpi_lo : ofNatF 31415 / ofNatF 10000 ≤ pi)
    (hpi_hi : pi ≤ ofNatF 31416 / ofNatF 10000)
    (hs3_pos : (0 : R) < s3) (hs3_sq : s3 * s3 = ofNatF 3)
    (c s : R) (hcs : c * c + s * s = 1) :
    -(ofNatF 1 / ofNatF 14) ≤ vaalerP2 pi s3 c s := by
  have h10000 : (0 : R) < ofNatF 10000 := ofNatF_pos (by decide)
  have h100000 : (0 : R) < ofNatF 100000 := ofNatF_pos (by decide)
  have h3pos : (0 : R) < ofNatF 3 := ofNatF_pos (by decide)
  have h9pos : (0 : R) < ofNatF 9 := ofNatF_pos (by decide)
  have hpi_pos : (0 : R) < pi :=
    lt_of_lt_of_le (div_pos (ofNatF_pos (by decide)) h10000) hpi_lo
  -- 1. Enclosure 17320/10000 <= s3 <= 17321/10000 from s3^2 = 3
  have hs3_lo : ofNatF 17320 / ofNatF 10000 ≤ s3 := by
    apply le_of_sq_le_sq (div_nonneg (ofNatF_nonneg 17320) h10000) (le_of_lt hs3_pos)
    rw [hs3_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 3]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hs3_hi : s3 ≤ ofNatF 17321 / ofNatF 10000 := by
    apply le_of_sq_le_sq (le_of_lt hs3_pos) (div_nonneg (ofNatF_nonneg 17321) h10000)
    rw [hs3_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 3]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  -- 2. Enclosures on 1/(3*pi) and 1/(9*s3)
  have h3pi_lo : ofNatF 94245 / ofNatF 10000 ≤ ofNatF 3 * pi := by
    have hm := mul_le_mul_of_nonneg_left hpi_lo (le_of_lt h3pos)
    have hval : (ofNatF 3 : R) * (ofNatF 31415 / ofNatF 10000) = ofNatF 94245 / ofNatF 10000 := by
      rw [ofNatF_one_div_eq 3, ofNatF_div_mul (by decide) (by decide)]
    rwa [hval] at hm
  have h3pi_hi : ofNatF 3 * pi ≤ ofNatF 94248 / ofNatF 10000 := by
    have hm := mul_le_mul_of_nonneg_left hpi_hi (le_of_lt h3pos)
    have hval : (ofNatF 3 : R) * (ofNatF 31416 / ofNatF 10000) = ofNatF 94248 / ofNatF 10000 := by
      rw [ofNatF_one_div_eq 3, ofNatF_div_mul (by decide) (by decide)]
    rwa [hval] at hm
  have h1eq : (1 : R) = ofNatF 1 / ofNatF 1 := by
    rw [← ofNatF_one (R := R)]; exact ofNatF_one_div_eq 1
  have hinv3pi_lo : ofNatF 10610 / ofNatF 100000 ≤ 1 / (ofNatF 3 * pi) := by
    rw [le_div_iff (mul_pos h3pos hpi_pos)]
    have h1 := mul_le_mul_of_nonneg_left h3pi_hi (div_nonneg (ofNatF_nonneg 10610) h100000)
    rw [ofNatF_div_mul (by decide) (by decide)] at h1
    apply OrderedField.le_trans h1; rw [h1eq]; exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hinv3pi_hi : 1 / (ofNatF 3 * pi) ≤ ofNatF 10611 / ofNatF 100000 := by
    rw [div_le_iff (mul_pos h3pos hpi_pos)]
    have h1 := mul_le_mul_of_nonneg_left h3pi_lo (div_nonneg (ofNatF_nonneg 10611) h100000)
    rw [ofNatF_div_mul (by decide) (by decide)] at h1
    apply OrderedField.le_trans _ h1; rw [h1eq]; exact ofNatF_div_le (by decide) (by decide) (by decide)
  have h9s3_lo : ofNatF 155880 / ofNatF 10000 ≤ ofNatF 9 * s3 := by
    have hm := mul_le_mul_of_nonneg_left hs3_lo (le_of_lt h9pos)
    have hval : (ofNatF 9 : R) * (ofNatF 17320 / ofNatF 10000) = ofNatF 155880 / ofNatF 10000 := by
      rw [ofNatF_one_div_eq 9, ofNatF_div_mul (by decide) (by decide)]
    rwa [hval] at hm
  have h9s3_hi : ofNatF 9 * s3 ≤ ofNatF 155889 / ofNatF 10000 := by
    have hm := mul_le_mul_of_nonneg_left hs3_hi (le_of_lt h9pos)
    have hval : (ofNatF 9 : R) * (ofNatF 17321 / ofNatF 10000) = ofNatF 155889 / ofNatF 10000 := by
      rw [ofNatF_one_div_eq 9, ofNatF_div_mul (by decide) (by decide)]
    rwa [hval] at hm
  have hinv9s3_lo : ofNatF 6414 / ofNatF 100000 ≤ 1 / (ofNatF 9 * s3) := by
    rw [le_div_iff (mul_pos h9pos hs3_pos)]
    have h1 := mul_le_mul_of_nonneg_left h9s3_hi (div_nonneg (ofNatF_nonneg 6414) h100000)
    rw [ofNatF_div_mul (by decide) (by decide)] at h1
    apply OrderedField.le_trans h1; rw [h1eq]; exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hinv9s3_hi : 1 / (ofNatF 9 * s3) ≤ ofNatF 6416 / ofNatF 100000 := by
    rw [div_le_iff (mul_pos h9pos hs3_pos)]
    have h1 := mul_le_mul_of_nonneg_left h9s3_lo (div_nonneg (ofNatF_nonneg 6416) h100000)
    rw [ofNatF_div_mul (by decide) (by decide)] at h1
    apply OrderedField.le_trans _ h1; rw [h1eq]; exact ofNatF_div_le (by decide) (by decide) (by decide)
  -- 3. Coefficient perturbation bounds: |b1 - 293/1250| <= 3/100000 and |b2 - 21/500| <= 6/100000
  let b1 : R := 1 / (ofNatF 3 * pi) + ofNatF 2 / (ofNatF 9 * s3)
  let b2 : R := 1 / (ofNatF 3 * pi) - 1 / (ofNatF 9 * s3)
  have h2div : ofNatF 2 / (ofNatF 9 * s3) = ofNatF 2 * (1 / (ofNatF 9 * s3)) := by
    rw [← mul_div_assoc, mul_one]
  have hb1_lo : ofNatF 23438 / ofNatF 100000 ≤ b1 := by
    show _ ≤ 1 / (ofNatF 3 * pi) + ofNatF 2 / (ofNatF 9 * s3)
    rw [h2div]
    have h2m := mul_le_mul_of_nonneg_left hinv9s3_lo (ofNatF_nonneg 2)
    have hsum := add_le_add hinv3pi_lo h2m
    have hval : (ofNatF 10610 / ofNatF 100000 : R) + ofNatF 2 * (ofNatF 6414 / ofNatF 100000)
        = ofNatF 23438 / ofNatF 100000 := by
      rw [ofNatF_one_div_eq 2, ofNatF_div_mul (by decide) (by decide),
          ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rwa [hval] at hsum
  have hb1_hi : b1 ≤ ofNatF 23443 / ofNatF 100000 := by
    show 1 / (ofNatF 3 * pi) + ofNatF 2 / (ofNatF 9 * s3) ≤ _
    rw [h2div]
    have h2m := mul_le_mul_of_nonneg_left hinv9s3_hi (ofNatF_nonneg 2)
    have hsum := add_le_add hinv3pi_hi h2m
    have hval : (ofNatF 10611 / ofNatF 100000 : R) + ofNatF 2 * (ofNatF 6416 / ofNatF 100000)
        = ofNatF 23443 / ofNatF 100000 := by
      rw [ofNatF_one_div_eq 2, ofNatF_div_mul (by decide) (by decide),
          ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rwa [hval] at hsum
  have hb2_lo : ofNatF 4194 / ofNatF 100000 ≤ b2 := by
    have hsub := sub_le_sub hinv3pi_lo hinv9s3_hi
    have hval : (ofNatF 10610 / ofNatF 100000 : R) - ofNatF 6416 / ofNatF 100000
        = ofNatF 4194 / ofNatF 100000 := by
      have ha : (ofNatF 4194 / ofNatF 100000 : R) + ofNatF 6416 / ofNatF 100000 = ofNatF 10610 / ofNatF 100000 := by
        rw [← add_div, ← ofNatF_add]
      rw [← ha, add_sub_cancel]
    rwa [hval] at hsub
  have hb2_hi : b2 ≤ ofNatF 4197 / ofNatF 100000 := by
    have hsub := sub_le_sub hinv3pi_hi hinv9s3_lo
    have hval : (ofNatF 10611 / ofNatF 100000 : R) - ofNatF 6414 / ofNatF 100000
        = ofNatF 4197 / ofNatF 100000 := by
      have ha : (ofNatF 4197 / ofNatF 100000 : R) + ofNatF 6414 / ofNatF 100000 = ofNatF 10611 / ofNatF 100000 := by
        rw [← add_div, ← ofNatF_add]
      rw [← ha, add_sub_cancel]
    rwa [hval] at hsub
  -- Bound |b1 - 293/1250| <= 3/100000 and |2*(b2 - 21/500)| <= 12/100000
  have hb10_eq : (ofNatF 293 / ofNatF 1250 : R) = ofNatF 23440 / ofNatF 100000 :=
    ofNatF_div_eq (by decide) (by decide) (by decide)
  have hb20_eq : (ofNatF 21 / ofNatF 500 : R) = ofNatF 4200 / ofNatF 100000 :=
    ofNatF_div_eq (by decide) (by decide) (by decide)
  have hdb1_lo : -(ofNatF 3 / ofNatF 100000) ≤ b1 - ofNatF 293 / ofNatF 1250 := by
    rw [hb10_eq]
    have h1 := sub_le_sub hb1_lo (OrderedField.le_refl (ofNatF 23440 / ofNatF 100000 : R))
    have h2 : -(ofNatF 3 / ofNatF 100000 : R) ≤ ofNatF 23438 / ofNatF 100000 - ofNatF 23440 / ofNatF 100000 := by
      have hadd : (ofNatF 23438 / ofNatF 100000 : R) + ofNatF 3 / ofNatF 100000
          = ofNatF 23441 / ofNatF 100000 := by rw [← add_div, ← ofNatF_add]
      apply le_of_sub_nonneg
      have hrew : (ofNatF 23438 / ofNatF 100000 : R) - ofNatF 23440 / ofNatF 100000 - -(ofNatF 3 / ofNatF 100000)
          = ofNatF 23441 / ofNatF 100000 - ofNatF 23440 / ofNatF 100000 := by
        rw [← hadd]; simp only [sub_eq_add_neg, neg_neg]; ac_rfl
      rw [hrew]
      exact sub_nonneg_of_le (ofNatF_div_le (by decide) (by decide) (by decide))
    exact OrderedField.le_trans h2 h1
  have hdb1_hi : b1 - ofNatF 293 / ofNatF 1250 ≤ ofNatF 3 / ofNatF 100000 := by
    rw [hb10_eq]
    have h1 := sub_le_sub hb1_hi (OrderedField.le_refl (ofNatF 23440 / ofNatF 100000 : R))
    have hval : (ofNatF 23443 / ofNatF 100000 : R) - ofNatF 23440 / ofNatF 100000 = ofNatF 3 / ofNatF 100000 := by
      have ha : (ofNatF 3 / ofNatF 100000 : R) + ofNatF 23440 / ofNatF 100000 = ofNatF 23443 / ofNatF 100000 := by
        rw [← add_div, ← ofNatF_add]
      rw [← ha, add_sub_cancel]
    rwa [hval] at h1
  have hdb2_lo : -(ofNatF 6 / ofNatF 100000) ≤ b2 - ofNatF 21 / ofNatF 500 := by
    rw [hb20_eq]
    have h1 := sub_le_sub hb2_lo (OrderedField.le_refl (ofNatF 4200 / ofNatF 100000 : R))
    have hval : (ofNatF 4194 / ofNatF 100000 : R) - ofNatF 4200 / ofNatF 100000 = -(ofNatF 6 / ofNatF 100000) := by
      have ha : (ofNatF 4194 / ofNatF 100000 : R) + ofNatF 6 / ofNatF 100000 = ofNatF 4200 / ofNatF 100000 := by
        rw [← add_div, ← ofNatF_add]
      rw [← ha]; simp only [sub_eq_add_neg, neg_add]; rw [← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
    rwa [hval] at h1
  have hdb2_hi : b2 - ofNatF 21 / ofNatF 500 ≤ ofNatF 6 / ofNatF 100000 := by
    rw [hb20_eq]
    have h1 := sub_le_sub hb2_hi (OrderedField.le_refl (ofNatF 4200 / ofNatF 100000 : R))
    have h2 : (ofNatF 4197 / ofNatF 100000 : R) - ofNatF 4200 / ofNatF 100000 ≤ ofNatF 6 / ofNatF 100000 := by
      have hneg : (ofNatF 4197 / ofNatF 100000 : R) - ofNatF 4200 / ofNatF 100000 ≤ 0 := by
        have hlt := sub_nonneg_of_le (ofNatF_div_le (R := R) (a := 4197) (b := 100000) (c := 4200) (d := 100000) (by decide) (by decide) (by decide))
        have hneg2 := neg_le_neg hlt
        rwa [neg_sub, neg_zero] at hneg2
      exact OrderedField.le_trans hneg (div_nonneg (ofNatF_nonneg 6) (ofNatF_pos (by decide)))
    exact OrderedField.le_trans h1 h2
  -- |s| <= 1 and |c*s| <= 1 from c^2 + s^2 = 1
  have hs_bnd : -(1 : R) ≤ s ∧ s ≤ 1 := by
    apply bounds_of_sq_le_sq (le_of_lt zero_lt_one)
    rw [mul_one, ← hcs]
    have h0 := OrderedField.add_le_add_left 0 (c * c) (s * s) (sq_nonneg c)
    rw [add_zero, OrderedField.add_comm] at h0
    exact h0
  have hc_bnd : -(1 : R) ≤ c ∧ c ≤ 1 := by
    apply bounds_of_sq_le_sq (le_of_lt zero_lt_one)
    rw [mul_one, ← hcs]
    have h0 := OrderedField.add_le_add_left 0 (s * s) (c * c) (sq_nonneg s)
    rwa [add_zero] at h0
  have hcs_bnd : -(1 : R) ≤ c * s ∧ c * s ≤ 1 := by
    apply bounds_of_sq_le_sq (le_of_lt zero_lt_one)
    have hcc : c * c ≤ 1 := by
      rw [← hcs]
      have h0 := OrderedField.add_le_add_left 0 (s * s) (c * c) (sq_nonneg s)
      rwa [add_zero] at h0
    have hss : s * s ≤ 1 := by
      rw [← hcs]
      have h0 := OrderedField.add_le_add_left 0 (c * c) (s * s) (sq_nonneg c)
      rw [add_zero, OrderedField.add_comm] at h0
      exact h0
    have hmul : (c * c) * (s * s) ≤ 1 * 1 :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right hcc (sq_nonneg s))
        (mul_le_mul_of_nonneg_left hss (le_of_lt zero_lt_one))
    have hre : (c * s) * (c * s) = (c * c) * (s * s) := by ac_rfl
    rwa [hre]
  -- Helper: if -B <= u <= B and -1 <= v <= 1 then u * v <= B
  have hprod_le : ∀ {u v B : R}, -B ≤ u → u ≤ B → -(1 : R) ≤ v → v ≤ 1 → u * v ≤ B := by
    intro u v B hu1 hu2 hv1 hv2
    have hB : (0 : R) ≤ B := by
      have hnegB : -B ≤ B := OrderedField.le_trans hu1 hu2
      have hsum := add_le_add_right hnegB B
      rw [OrderedField.add_left_neg] at hsum
      have h2B : B + B = ofNatF 2 * B := by
        have h2' : ofNatF (R := R) 2 = 1 + 1 := rfl
        rw [h2', right_distrib, OrderedField.one_mul]
      rw [h2B] at hsum
      have hm := mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos (ofNatF_pos (R := R) (n := 2) (by decide))))
      rw [mul_zero, ← OrderedField.mul_assoc, inv_mul_cancel _ (ofNatF_ne_zero (by decide)), OrderedField.one_mul] at hm
      exact hm
    rcases OrderedField.le_total 0 v with hv | hv
    · exact OrderedField.le_trans (mul_le_mul_of_nonneg_right hu2 hv)
        (by have h := mul_le_mul_of_nonneg_left hv2 hB; rwa [mul_one] at h)
    · have hnv : (0 : R) ≤ -v := neg_nonneg_of_nonpos hv
      have hnv1 : -v ≤ 1 := by have h := neg_le_neg hv1; rwa [neg_neg] at h
      have hnu : -u ≤ B := by have h := neg_le_neg hu1; rwa [neg_neg] at h
      have h1 : (-u) * (-v) ≤ B * (-v) := mul_le_mul_of_nonneg_right hnu hnv
      rw [neg_mul_neg] at h1
      exact OrderedField.le_trans h1 (by have h := mul_le_mul_of_nonneg_left hnv1 hB; rwa [mul_one] at h)
  have ht1 : (b1 - ofNatF 293 / ofNatF 1250) * s ≤ ofNatF 3 / ofNatF 100000 :=
    hprod_le hdb1_lo hdb1_hi hs_bnd.1 hs_bnd.2
  have ht2 : (b2 - ofNatF 21 / ofNatF 500) * (c * s) ≤ ofNatF 6 / ofNatF 100000 :=
    hprod_le hdb2_lo hdb2_hi hcs_bnd.1 hcs_bnd.2
  have ht2_2 : ofNatF 2 * ((b2 - ofNatF 21 / ofNatF 500) * (c * s)) ≤ ofNatF 12 / ofNatF 100000 := by
    have hm := mul_le_mul_of_nonneg_left ht2 (ofNatF_nonneg 2)
    have hval : (ofNatF 2 : R) * (ofNatF 6 / ofNatF 100000) = ofNatF 12 / ofNatF 100000 := by
      rw [ofNatF_one_div_eq 2, ofNatF_div_mul (by decide) (by decide)]
    rwa [hval] at hm
  have hpert_le :
      (b1 - ofNatF 293 / ofNatF 1250) * s + ofNatF 2 * ((b2 - ofNatF 21 / ofNatF 500) * (c * s))
      ≤ ofNatF 1 / ofNatF 5000 := by
    have hsum := add_le_add ht1 ht2_2
    rw [← add_div, ← ofNatF_add] at hsum
    exact OrderedField.le_trans hsum (ofNatF_div_le (by decide) (by decide) (by decide))
  -- Connect vaalerP2Rat - vaalerP2 = perturbation <= 1/5000
  have hdiff_eq :
      vaalerP2Rat c s - vaalerP2 pi s3 c s
      = (b1 - ofNatF 293 / ofNatF 1250) * s + ofNatF 2 * ((b2 - ofNatF 21 / ofNatF 500) * (c * s)) := by
    unfold vaalerP2Rat vaalerP2
    have h2b20 : ofNatF 2 * (ofNatF 21 / ofNatF 500 : R) = ofNatF 21 / ofNatF 250 := by
      rw [ofNatF_one_div_eq 2, ofNatF_div_mul (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← h2b20]
    let A : R := (ofNatF 2 / ofNatF 9) * (1 - c) + (ofNatF 2 / ofNatF 9) * (1 - c * c)
    let x1 : R := ofNatF 293 / ofNatF 1250
    let x2 : R := ofNatF 21 / ofNatF 500
    change (A - (x1 + ofNatF 2 * x2 * c) * s) - (A - (b1 + ofNatF 2 * b2 * c) * s)
      = (b1 - x1) * s + ofNatF 2 * ((b2 - x2) * (c * s))
    have hsubA : ∀ u v : R, (A - u) - (A - v) = v - u := by
      intro u v
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have h : (A + -u) + (-A + v) = (A + (-A)) + (v + -u) := by ac_rfl
      rw [h, add_right_neg, OrderedField.zero_add]
    rw [hsubA]
    simp only [sub_eq_add_neg, neg_add, right_distrib, OrderedField.left_distrib, neg_mul, mul_neg, OrderedField.mul_assoc]
    ac_rfl
  have hvp2_ge : vaalerP2Rat c s - ofNatF 1 / ofNatF 5000 ≤ vaalerP2 pi s3 c s := by
    apply le_of_sub_nonneg
    have hrew : vaalerP2 pi s3 c s - (vaalerP2Rat c s - ofNatF 1 / ofNatF 5000)
        = ofNatF 1 / ofNatF 5000 - (vaalerP2Rat c s - vaalerP2 pi s3 c s) := by
      simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [hrew, hdiff_eq]
    exact sub_nonneg_of_le hpert_le
  have hsos := vaalerP2Rat_lower_bound c s hcs
  have hcomb := sub_le_sub hsos (OrderedField.le_refl (ofNatF 1 / ofNatF 5000 : R))
  rw [add_sub_cancel] at hcomb
  exact OrderedField.le_trans hcomb hvp2_ge

/-! ### Exact algebraic special-angle sign & endpoint inequalities for Lemma 1 (`P_2^+ <= {x}`) -/

/-- Bundles the exact algebraic surds and `pi` enclosure used at the 8 special angles of Lemma 1. -/
structure Lemma1Surds (R : Type) [OrderedField R] where
  pi : R
  s2 : R
  s3 : R
  s5 : R
  s6 : R
  s10p : R
  s10m : R
  hpi_lo : ofNatF 314159 / ofNatF 100000 ≤ pi
  hpi_hi : pi ≤ ofNatF 314160 / ofNatF 100000
  hs2_pos : (0 : R) < s2
  hs2_sq : s2 * s2 = ofNatF 2
  hs3_pos : (0 : R) < s3
  hs3_sq : s3 * s3 = ofNatF 3
  hs5_pos : (0 : R) < s5
  hs5_sq : s5 * s5 = ofNatF 5
  hs6_pos : (0 : R) < s6
  hs6_sq : s6 * s6 = ofNatF 6
  hs10p_pos : (0 : R) < s10p
  hs10p_sq : s10p * s10p = ofNatF 10 + ofNatF 2 * s5
  hs10m_pos : (0 : R) < s10m
  hs10m_sq : s10m * s10m = ofNatF 10 - ofNatF 2 * s5

/-- Symbolic evaluators for `g(t) = t/(2pi) - P_2^+(t/(2pi))`, `g'(t)`, `g''(t)`
    given `(x = t/(2pi), c = cos t, s = sin t, c2 = cos 2t, s2 = sin 2t)`. -/
def lemma1G (x c s c2 s2v : R) : R :=
  x - p2pMean + p2pA1 * c + p2pA2 * c2 + p2pB1 * s + p2pB2 * s2v

def lemma1Gp (pi c s c2 s2v : R) : R :=
  1 / (ofNatF 2 * pi) - p2pA1 * s - (ofNatF 2 * p2pA2) * s2v + p2pB1 * c + (ofNatF 2 * p2pB2) * c2

def lemma1Gpp (c s c2 s2v : R) : R :=
  -(p2pA1 * c) - (ofNatF 4 * p2pA2) * c2 - p2pB1 * s - (ofNatF 4 * p2pB2) * s2v

/-- **Certified Special-Angle Inequalities for Lemma 1:**
    Over ANY `OrderedField R` with `Lemma1Surds R`, proves rigorously all 8 exact
    special-angle sign/derivative inequalities and the algebraic endpoint inequalities
    feeding both MVT critical-point estimates (the IVT/MVT calculus assembly itself is
    analytic in Lemma 1):
    1. `g'(0) > 0`, `g'(pi/3) < 0`, `g'(2pi/3) > 0`, `g'(pi) < 0`, `g'(4pi/3) > 0`
       (exact sign alternation locating all 4 simple zeros `c_1 < c_2 < c_3 < c_4`);
    2. `g'(2pi/5) < 0`, `0 < g'(5pi/12) <= 47/10000`, `g''(5pi/12) - (3/2)*(pi/60) > 0`,
       and `g(5pi/12) - g'(5pi/12)*(pi/60) > 0` (feeding the MVT bound `g(c_2) > 0`);
    3. `0 < g'(7pi/6) <= 46/10000`, `g''(7pi/6) - (3/2)*(1/40) > 3/10`,
       `g'(7pi/6) - (3/10)*(1/40) < 0`, and `g(7pi/6) - g'(7pi/6)*(1/40) > 0`
       (feeding the MVT bound `g(c_4) > 0`). -/
theorem lemma1_special_angles_certified (S : Lemma1Surds R) :
    let inv2pi := 1 / (ofNatF 2 * S.pi)
    let gp0 := lemma1Gp S.pi 1 0 1 0
    let gp_pi3 := lemma1Gp S.pi (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2) (-(ofNatF 1 / ofNatF 2)) (S.s3 / ofNatF 2)
    let gp_2pi3 := lemma1Gp S.pi (-(ofNatF 1 / ofNatF 2)) (S.s3 / ofNatF 2) (-(ofNatF 1 / ofNatF 2)) (-(S.s3 / ofNatF 2))
    let gp_pi := lemma1Gp S.pi (-1) 0 1 0
    let gp_4pi3 := lemma1Gp S.pi (-(ofNatF 1 / ofNatF 2)) (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (S.s3 / ofNatF 2)
    let gp_2pi5 := lemma1Gp S.pi ((S.s5 - 1) / ofNatF 4) (S.s10p / ofNatF 4)
                                 ((-S.s5 - 1) / ofNatF 4) (S.s10m / ofNatF 4)
    let g_5pi12 := lemma1G (ofNatF 5 / ofNatF 24) ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
                                                  (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2)
    let gp_5pi12 := lemma1Gp S.pi ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
                                  (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2)
    let gpp_5pi12 := lemma1Gpp ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
                               (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2)
    let g_7pi6 := lemma1G (ofNatF 7 / ofNatF 12) (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2))
                                                 (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2)
    let gp_7pi6 := lemma1Gp S.pi (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2))
                                 (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2)
    let gpp_7pi6 := lemma1Gpp (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2))
                              (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2)
    ((0 : R) < gp0 ∧ gp_pi3 < 0 ∧ (0 : R) < gp_2pi3 ∧ gp_pi < 0 ∧ (0 : R) < gp_4pi3)
    ∧ (gp_2pi5 < 0 ∧ (0 : R) < gp_5pi12 ∧ gp_5pi12 ≤ ofNatF 47 / ofNatF 10000
       ∧ (0 : R) < gpp_5pi12 - (ofNatF 3 / ofNatF 2) * (S.pi / ofNatF 60)
       ∧ (0 : R) < g_5pi12 - gp_5pi12 * (S.pi / ofNatF 60))
    ∧ ((0 : R) < gp_7pi6 ∧ gp_7pi6 ≤ ofNatF 46 / ofNatF 10000
       ∧ ofNatF 3 / ofNatF 10 < gpp_7pi6 - (ofNatF 3 / ofNatF 2) * (ofNatF 1 / ofNatF 40)
       ∧ gp_7pi6 - (ofNatF 3 / ofNatF 10) * (ofNatF 1 / ofNatF 40) < 0
       ∧ (0 : R) < g_7pi6 - gp_7pi6 * (ofNatF 1 / ofNatF 40))
    ∧ ((0 : R) < inv2pi) := by
  have h10000 : (0 : R) < ofNatF 10000 := ofNatF_pos (by decide)
  have h100000 : (0 : R) < ofNatF 100000 := ofNatF_pos (by decide)
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have h4pos : (0 : R) < ofNatF 4 := ofNatF_pos (by decide)
  have hpi_pos : (0 : R) < S.pi :=
    lt_of_lt_of_le (div_pos (ofNatF_pos (by decide)) h100000) S.hpi_lo
  -- Rational enclosures for 1/(2*pi) and all 6 surds
  have h1eq : (1 : R) = ofNatF 1 / ofNatF 1 := by
    rw [← ofNatF_one (R := R)]; exact ofNatF_one_div_eq 1
  have h2pi_lo : ofNatF 628318 / ofNatF 100000 ≤ ofNatF 2 * S.pi := by
    have hm := mul_le_mul_of_nonneg_left S.hpi_lo (le_of_lt h2pos)
    have hval : (ofNatF 2 : R) * (ofNatF 314159 / ofNatF 100000) = ofNatF 628318 / ofNatF 100000 := by
      rw [ofNatF_one_div_eq 2, ofNatF_div_mul (by decide) (by decide)]
    rwa [hval] at hm
  have h2pi_hi : ofNatF 2 * S.pi ≤ ofNatF 628320 / ofNatF 100000 := by
    have hm := mul_le_mul_of_nonneg_left S.hpi_hi (le_of_lt h2pos)
    have hval : (ofNatF 2 : R) * (ofNatF 314160 / ofNatF 100000) = ofNatF 628320 / ofNatF 100000 := by
      rw [ofNatF_one_div_eq 2, ofNatF_div_mul (by decide) (by decide)]
    rwa [hval] at hm
  have hinv_lo : ofNatF 15915 / ofNatF 100000 ≤ 1 / (ofNatF 2 * S.pi) := by
    rw [le_div_iff (mul_pos h2pos hpi_pos)]
    have h1 := mul_le_mul_of_nonneg_left h2pi_hi (div_nonneg (ofNatF_nonneg 15915) h100000)
    rw [ofNatF_div_mul (by decide) (by decide)] at h1
    apply OrderedField.le_trans h1; rw [h1eq]; exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hinv_hi : 1 / (ofNatF 2 * S.pi) ≤ ofNatF 15916 / ofNatF 100000 := by
    rw [div_le_iff (mul_pos h2pos hpi_pos)]
    have h1 := mul_le_mul_of_nonneg_left h2pi_lo (div_nonneg (ofNatF_nonneg 15916) h100000)
    rw [ofNatF_div_mul (by decide) (by decide)] at h1
    apply OrderedField.le_trans _ h1; rw [h1eq]; exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hs2_lo : ofNatF 14142 / ofNatF 10000 ≤ S.s2 := by
    apply le_of_sq_le_sq (div_nonneg (ofNatF_nonneg 14142) h10000) (le_of_lt S.hs2_pos)
    rw [S.hs2_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 2]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hs2_hi : S.s2 ≤ ofNatF 14143 / ofNatF 10000 := by
    apply le_of_sq_le_sq (le_of_lt S.hs2_pos) (div_nonneg (ofNatF_nonneg 14143) h10000)
    rw [S.hs2_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 2]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hs3_lo : ofNatF 17320 / ofNatF 10000 ≤ S.s3 := by
    apply le_of_sq_le_sq (div_nonneg (ofNatF_nonneg 17320) h10000) (le_of_lt S.hs3_pos)
    rw [S.hs3_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 3]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hs3_hi : S.s3 ≤ ofNatF 17321 / ofNatF 10000 := by
    apply le_of_sq_le_sq (le_of_lt S.hs3_pos) (div_nonneg (ofNatF_nonneg 17321) h10000)
    rw [S.hs3_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 3]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hs5_lo : ofNatF 22360 / ofNatF 10000 ≤ S.s5 := by
    apply le_of_sq_le_sq (div_nonneg (ofNatF_nonneg 22360) h10000) (le_of_lt S.hs5_pos)
    rw [S.hs5_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 5]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hs5_hi : S.s5 ≤ ofNatF 22361 / ofNatF 10000 := by
    apply le_of_sq_le_sq (le_of_lt S.hs5_pos) (div_nonneg (ofNatF_nonneg 22361) h10000)
    rw [S.hs5_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 5]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hs6_lo : ofNatF 24494 / ofNatF 10000 ≤ S.s6 := by
    apply le_of_sq_le_sq (div_nonneg (ofNatF_nonneg 24494) h10000) (le_of_lt S.hs6_pos)
    rw [S.hs6_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 6]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hs6_hi : S.s6 ≤ ofNatF 24495 / ofNatF 10000 := by
    apply le_of_sq_le_sq (le_of_lt S.hs6_pos) (div_nonneg (ofNatF_nonneg 24495) h10000)
    rw [S.hs6_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 6]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hs10p_lo : ofNatF 38042 / ofNatF 10000 ≤ S.s10p := by
    apply le_of_sq_le_sq (div_nonneg (ofNatF_nonneg 38042) h10000) (le_of_lt S.hs10p_pos)
    rw [S.hs10p_sq, ofNatF_div_mul (by decide) (by decide)]
    have h1 := OrderedField.add_le_add_left _ _ (ofNatF 10) (mul_le_mul_of_nonneg_left hs5_lo (le_of_lt h2pos))
    have hval : (ofNatF 10 : R) + ofNatF 2 * (ofNatF 22360 / ofNatF 10000) = ofNatF 144720 / ofNatF 10000 := by
      rw [ofNatF_one_div_eq 10, ofNatF_one_div_eq 2, ofNatF_div_mul (by decide) (by decide),
          ofNatF_div_add (by decide) (by decide)]
    rw [hval] at h1
    exact OrderedField.le_trans (ofNatF_div_le (by decide) (by decide) (by decide)) h1
  have hs10m_lo : ofNatF 23511 / ofNatF 10000 ≤ S.s10m := by
    apply le_of_sq_le_sq (div_nonneg (ofNatF_nonneg 23511) h10000) (le_of_lt S.hs10m_pos)
    rw [S.hs10m_sq, ofNatF_div_mul (by decide) (by decide)]
    have h1 := sub_le_sub (OrderedField.le_refl (ofNatF 10 : R)) (mul_le_mul_of_nonneg_left hs5_hi (le_of_lt h2pos))
    have hval : (ofNatF 10 : R) - ofNatF 2 * (ofNatF 22361 / ofNatF 10000) = ofNatF 55278 / ofNatF 10000 := by
      have ha : (ofNatF 55278 / ofNatF 10000 : R) + ofNatF 2 * (ofNatF 22361 / ofNatF 10000) = ofNatF 10 := by
        rw [ofNatF_one_div_eq 2, ofNatF_div_mul (by decide) (by decide),
            ofNatF_div_add (by decide) (by decide), ofNatF_one_div_eq 10]
        exact ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [← ha, add_sub_cancel]
    rw [hval] at h1
    exact OrderedField.le_trans (ofNatF_div_le (by decide) (by decide) (by decide)) h1
  -- Reusable rational simplifications of 2*a2, 2*b2, 4*a2, 4*b2
  have h2a2 : ofNatF 2 * (p2pA2 : R) = ofNatF 1 / ofNatF 8 := p2p_two_a2
  have h2b2 : ofNatF 2 * (p2pB2 : R) = -(ofNatF 3 / ofNatF 25) := p2p_two_b2
  have h4a2 : ofNatF 4 * (p2pA2 : R) = ofNatF 1 / ofNatF 4 := by
    unfold p2pA2
    have hmul : (ofNatF 4 : R) * (ofNatF 1 / ofNatF 16) = ofNatF 4 / ofNatF 16 := by
      rw [← mul_div_assoc, ofNatF_one, mul_one]
    rw [hmul]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
  have h4b2 : ofNatF 4 * (p2pB2 : R) = -(ofNatF 6 / ofNatF 25) := by
    unfold p2pB2; rw [mul_neg, ofNatF_one_div_eq 4, ofNatF_div_mul (by decide) (by decide)]
    apply congrArg Neg.neg; exact ofNatF_div_eq (by decide) (by decide) (by decide)
  have hinv_pos : (0 : R) < 1 / (ofNatF 2 * S.pi) := div_pos zero_lt_one (mul_pos h2pos hpi_pos)
  -- Helper: x / n = (1/n) * x
  have hdiv_mul : ∀ (x : R) (n : Nat), x / ofNatF n = (ofNatF 1 / ofNatF n) * x := by
    intro x n; rw [div_eq_mul_inv, div_eq_mul_inv, ofNatF_one, OrderedField.one_mul, OrderedField.mul_comm]
  -- 1. Five sign-alternation angles: 0, pi/3, 2pi/3, pi, 4pi/3
  have hgp0 : (0 : R) < lemma1Gp S.pi 1 0 1 0 := by
    unfold lemma1Gp; rw [h2a2, h2b2]; unfold p2pB1
    simp only [mul_zero, mul_one, sub_eq_add_neg, neg_zero, add_zero, OrderedField.add_assoc, add_right_neg]
    exact hinv_pos
  have hgp_pi3 : lemma1Gp S.pi (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2) (-(ofNatF 1 / ofNatF 2)) (S.s3 / ofNatF 2) < 0 := by
    unfold lemma1Gp; rw [h2a2, h2b2]; unfold p2pA1 p2pB1
    have hs3_comb :
        (1 : R) / (ofNatF 2 * S.pi) - ofNatF 47 / ofNatF 200 * (S.s3 / ofNatF 2)
        - ofNatF 1 / ofNatF 8 * (S.s3 / ofNatF 2)
        + ofNatF 3 / ofNatF 25 * (ofNatF 1 / ofNatF 2) + -(ofNatF 3 / ofNatF 25) * -(ofNatF 1 / ofNatF 2)
        = (1 / (ofNatF 2 * S.pi) + ofNatF 3 / ofNatF 25) - (ofNatF 9 / ofNatF 50) * S.s3 := by
      rw [neg_mul_neg, hdiv_mul S.s3 2, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc]
      have h1 : (ofNatF 3 / ofNatF 25 : R) * (ofNatF 1 / ofNatF 2) + ofNatF 3 / ofNatF 25 * (ofNatF 1 / ofNatF 2)
          = ofNatF 3 / ofNatF 25 := by
        rw [← OrderedField.left_distrib, ← add_div]
        rw [← ofNatF_add, div_self _ (ofNatF_ne_zero (by decide)), mul_one]
      have h2' : (ofNatF 47 / ofNatF 200 : R) * (ofNatF 1 / ofNatF 2)
          + ofNatF 1 / ofNatF 8 * (ofNatF 1 / ofNatF 2) = ofNatF 9 / ofNatF 50 := by
        rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
            ofNatF_div_add (by decide) (by decide)]
        exact ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [← h2', right_distrib]
      have h3 : ∀ a b c d e : R, a - b - c + d + e = (a + (d + e)) - (b + c) := by
        intro a b c d e; simp only [sub_eq_add_neg, neg_add]; ac_rfl
      rw [h3, h1]
    rw [hs3_comb]
    have hup := sub_le_sub (add_le_add hinv_hi (OrderedField.le_refl (ofNatF 3 / ofNatF 25 : R)))
      (mul_le_mul_of_nonneg_left hs3_lo (div_nonneg (ofNatF_nonneg 9) (ofNatF_pos (n := 50) (by decide))))
    have hlt : (ofNatF 15916 / ofNatF 100000 : R) + ofNatF 3 / ofNatF 25
        - ofNatF 9 / ofNatF 50 * (ofNatF 17320 / ofNatF 10000) < 0 := by
      apply lt_of_sub_pos
      have h0 : (0 : R) - ((ofNatF 15916 / ofNatF 100000 : R) + ofNatF 3 / ofNatF 25
          - ofNatF 9 / ofNatF 50 * (ofNatF 17320 / ofNatF 10000))
          = ofNatF 9 / ofNatF 50 * (ofNatF 17320 / ofNatF 10000)
            - (ofNatF 15916 / ofNatF 100000 + ofNatF 3 / ofNatF 25) := by
        simp only [sub_eq_add_neg, neg_add, neg_neg, OrderedField.zero_add]; ac_rfl
      rw [h0]
      apply sub_pos_of_lt
      rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
      exact ofNatF_div_lt (by decide) (by decide) (by decide)
    exact lt_of_le_of_lt hup hlt
  have hgp_2pi3 : (0 : R) < lemma1Gp S.pi (-(ofNatF 1 / ofNatF 2)) (S.s3 / ofNatF 2) (-(ofNatF 1 / ofNatF 2)) (-(S.s3 / ofNatF 2)) := by
    unfold lemma1Gp; rw [h2a2, h2b2]; unfold p2pA1 p2pB1
    have hcomb :
        (1 : R) / (ofNatF 2 * S.pi) - ofNatF 47 / ofNatF 200 * (S.s3 / ofNatF 2)
        - ofNatF 1 / ofNatF 8 * -(S.s3 / ofNatF 2)
        + ofNatF 3 / ofNatF 25 * -(ofNatF 1 / ofNatF 2) + -(ofNatF 3 / ofNatF 25) * -(ofNatF 1 / ofNatF 2)
        = 1 / (ofNatF 2 * S.pi) - (ofNatF 11 / ofNatF 200) * S.s3 := by
      rw [mul_neg, mul_neg, neg_mul_neg, hdiv_mul S.s3 2, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc]
      have hdiff : (ofNatF 47 / ofNatF 200 : R) * (ofNatF 1 / ofNatF 2)
          - ofNatF 1 / ofNatF 8 * (ofNatF 1 / ofNatF 2) = ofNatF 11 / ofNatF 200 := by
        rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
        have ha : (ofNatF 11 / ofNatF 200 : R) + ofNatF (1 * 1) / ofNatF (8 * 2) = ofNatF (47 * 1) / ofNatF (200 * 2) := by
          rw [ofNatF_div_add (by decide) (by decide)]
          exact ofNatF_div_eq (by decide) (by decide) (by decide)
        rw [← ha, add_sub_cancel]
      rw [← hdiff, right_distrib_sub]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hcan : ∀ a b c d : R, a + -b + c + -d + d = a + (-b + c) := by
        intro a b c d; rw [OrderedField.add_assoc (a + -b + c), OrderedField.add_left_neg, add_zero, OrderedField.add_assoc]
      exact hcan _ _ _ _
    rw [hcomb]
    apply sub_pos_of_lt
    have hm := mul_le_mul_of_nonneg_left hs3_hi (div_nonneg (ofNatF_nonneg 11) (ofNatF_pos (n := 200) (by decide)))
    rw [ofNatF_div_mul (by decide) (by decide)] at hm
    exact lt_of_le_of_lt hm (lt_of_lt_of_le (ofNatF_div_lt (by decide) (by decide) (by decide)) hinv_lo)
  have hgp_pi : lemma1Gp S.pi (-1) 0 1 0 < 0 := by
    unfold lemma1Gp; rw [h2a2, h2b2]; unfold p2pB1
    have hcomb :
        (1 : R) / (ofNatF 2 * S.pi) - p2pA1 * 0 - ofNatF 1 / ofNatF 8 * 0
        + ofNatF 3 / ofNatF 25 * (-1) + -(ofNatF 3 / ofNatF 25) * 1
        = 1 / (ofNatF 2 * S.pi) - ofNatF 6 / ofNatF 25 := by
      simp only [mul_zero, mul_one, mul_neg, sub_eq_add_neg, neg_zero, add_zero]
      have h6 : (ofNatF 3 / ofNatF 25 : R) + ofNatF 3 / ofNatF 25 = ofNatF 6 / ofNatF 25 := by
        rw [← add_div, ← ofNatF_add]
      rw [← h6, neg_add, OrderedField.add_assoc]
    rw [hcomb]
    apply lt_of_sub_pos
    have h0 : (0 : R) - (1 / (ofNatF 2 * S.pi) - ofNatF 6 / ofNatF 25) = ofNatF 6 / ofNatF 25 - 1 / (ofNatF 2 * S.pi) := by
      simp only [sub_eq_add_neg, neg_add, neg_neg, OrderedField.zero_add]; rw [OrderedField.add_comm]
    rw [h0]
    exact sub_pos_of_lt (lt_of_le_of_lt hinv_hi (ofNatF_div_lt (by decide) (by decide) (by decide)))
  have hgp_4pi3 : (0 : R) < lemma1Gp S.pi (-(ofNatF 1 / ofNatF 2)) (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (S.s3 / ofNatF 2) := by
    unfold lemma1Gp; rw [h2a2, h2b2]; unfold p2pA1 p2pB1
    have hcomb :
        (1 : R) / (ofNatF 2 * S.pi) - ofNatF 47 / ofNatF 200 * -(S.s3 / ofNatF 2)
        - ofNatF 1 / ofNatF 8 * (S.s3 / ofNatF 2)
        + ofNatF 3 / ofNatF 25 * -(ofNatF 1 / ofNatF 2) + -(ofNatF 3 / ofNatF 25) * -(ofNatF 1 / ofNatF 2)
        = 1 / (ofNatF 2 * S.pi) + (ofNatF 11 / ofNatF 200) * S.s3 := by
      rw [mul_neg, mul_neg, neg_mul_neg, hdiv_mul S.s3 2, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc]
      have hdiff : (ofNatF 47 / ofNatF 200 : R) * (ofNatF 1 / ofNatF 2)
          - ofNatF 1 / ofNatF 8 * (ofNatF 1 / ofNatF 2) = ofNatF 11 / ofNatF 200 := by
        rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
        have ha : (ofNatF 11 / ofNatF 200 : R) + ofNatF (1 * 1) / ofNatF (8 * 2) = ofNatF (47 * 1) / ofNatF (200 * 2) := by
          rw [ofNatF_div_add (by decide) (by decide)]
          exact ofNatF_div_eq (by decide) (by decide) (by decide)
        rw [← ha, add_sub_cancel]
      rw [← hdiff, right_distrib_sub]
      simp only [sub_eq_add_neg, neg_neg]
      have hcan : ∀ a b c d : R, a + b + -c + -d + d = a + (b + -c) := by
        intro a b c d; rw [OrderedField.add_assoc (a + b + -c), OrderedField.add_left_neg, add_zero, OrderedField.add_assoc]
      exact hcan _ _ _ _
    rw [hcomb]
    exact add_pos hinv_pos (mul_pos (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))) S.hs3_pos)
  -- 2. Critical point c_2 in (2pi/5, 5pi/12)
  have hgp_2pi5 : lemma1Gp S.pi ((S.s5 - 1) / ofNatF 4) (S.s10p / ofNatF 4)
      ((-S.s5 - 1) / ofNatF 4) (S.s10m / ofNatF 4) < 0 := by
    unfold lemma1Gp; rw [h2a2, h2b2]; unfold p2pA1 p2pB1
    have hcomb :
        (1 : R) / (ofNatF 2 * S.pi)
        - ofNatF 47 / ofNatF 200 * (S.s10p / ofNatF 4)
        - ofNatF 1 / ofNatF 8 * (S.s10m / ofNatF 4)
        + ofNatF 3 / ofNatF 25 * ((S.s5 - 1) / ofNatF 4)
        + -(ofNatF 3 / ofNatF 25) * ((-S.s5 - 1) / ofNatF 4)
        = (1 / (ofNatF 2 * S.pi) + (ofNatF 3 / ofNatF 50) * S.s5)
          - ((ofNatF 47 / ofNatF 800) * S.s10p + (ofNatF 1 / ofNatF 32) * S.s10m) := by
      rw [hdiv_mul S.s10p 4, hdiv_mul S.s10m 4, hdiv_mul (S.s5 - 1) 4, hdiv_mul (-S.s5 - 1) 4,
          ← OrderedField.mul_assoc, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
          ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
          neg_mul, ofNatF_div_mul (by decide) (by decide)]
      have h47 : ofNatF (47 * 1) / ofNatF (200 * 4) = (ofNatF 47 / ofNatF 800 : R) := rfl
      have h32 : ofNatF (1 * 1) / ofNatF (8 * 4) = (ofNatF 1 / ofNatF 32 : R) := rfl
      have h300 : (ofNatF (3 * 1) / ofNatF (25 * 4) : R) * (S.s5 - 1)
          + -(ofNatF (3 * 1) / ofNatF (25 * 4)) * (-S.s5 - 1)
          = (ofNatF 3 / ofNatF 50) * S.s5 := by
        rw [left_distrib_sub, neg_mul, left_distrib_sub, mul_neg]; simp only [mul_one]
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        have h2c : (ofNatF (3 * 1) / ofNatF (25 * 4) : R) + ofNatF (3 * 1) / ofNatF (25 * 4)
            = ofNatF 3 / ofNatF 50 := by
          rw [← add_div, ← ofNatF_add]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
        rw [← h2c, right_distrib]
        have hcan : ∀ a b : R, (a + -b) + (a + b) = a + a := by
          intro a b; have h : (a + -b) + (a + b) = (a + a) + ((-b) + b) := by ac_rfl
          rw [h, OrderedField.add_left_neg, add_zero]
        exact hcan _ _
      rw [h47, h32]
      have hre : ∀ a b c d e : R, a - b - c + d + e = (a + (d + e)) - (b + c) := by
        intro a b c d e; simp only [sub_eq_add_neg, neg_add]; ac_rfl
      rw [hre, h300]
    rw [hcomb]
    apply lt_of_sub_pos
    have h0 : (0 : R) - ((1 / (ofNatF 2 * S.pi) + ofNatF 3 / ofNatF 50 * S.s5)
        - (ofNatF 47 / ofNatF 800 * S.s10p + ofNatF 1 / ofNatF 32 * S.s10m))
        = (ofNatF 47 / ofNatF 800 * S.s10p + ofNatF 1 / ofNatF 32 * S.s10m)
          - (1 / (ofNatF 2 * S.pi) + ofNatF 3 / ofNatF 50 * S.s5) := by
      simp only [sub_eq_add_neg, neg_add, neg_neg, OrderedField.zero_add]; ac_rfl
    rw [h0]
    apply sub_pos_of_lt
    have hpos_ub := add_le_add hinv_hi
      (mul_le_mul_of_nonneg_left hs5_hi (div_nonneg (ofNatF_nonneg 3) (ofNatF_pos (n := 50) (by decide))))
    have hneg_lb := add_le_add
      (mul_le_mul_of_nonneg_left hs10p_lo (div_nonneg (ofNatF_nonneg 47) (ofNatF_pos (n := 800) (by decide))))
      (mul_le_mul_of_nonneg_left hs10m_lo (div_nonneg (ofNatF_nonneg 1) (ofNatF_pos (n := 32) (by decide))))
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_add (by decide) (by decide)] at hpos_ub
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide)] at hneg_lb
    exact lt_of_le_of_lt hpos_ub (lt_of_lt_of_le (ofNatF_div_lt (by decide) (by decide) (by decide)) hneg_lb)
  -- Exact surd reductions at t1 = 5pi/12:
  have hg_5pi12_eq :
      lemma1G (ofNatF 5 / ofNatF 24) ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
              (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2)
      = (ofNatF 71 / ofNatF 800) * S.s6
        - (ofNatF 143 / ofNatF 1200 + (ofNatF 23 / ofNatF 800) * S.s2 + (ofNatF 1 / ofNatF 32) * S.s3) := by
    unfold lemma1G p2pMean p2pA1 p2pA2 p2pB1 p2pB2
    rw [hdiv_mul (S.s6 - S.s2) 4, hdiv_mul (S.s6 + S.s2) 4, mul_neg, hdiv_mul S.s3 2,
        ← OrderedField.mul_assoc, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
        left_distrib_sub, OrderedField.left_distrib,
        ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_mul (by decide) (by decide), neg_mul, ofNatF_div_mul (by decide) (by decide)]
    have hc6 : (ofNatF (47 * 1) / ofNatF (200 * 4) : R) + ofNatF (3 * 1) / ofNatF (25 * 4)
        = ofNatF 71 / ofNatF 800 := by
      rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have hc2 : (ofNatF (47 * 1) / ofNatF (200 * 4) : R) - ofNatF (3 * 1) / ofNatF (25 * 4)
        = ofNatF 23 / ofNatF 800 := by
      have ha : (ofNatF 23 / ofNatF 800 : R) + ofNatF (3 * 1) / ofNatF (25 * 4)
          = ofNatF (47 * 1) / ofNatF (200 * 4) := by
        rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [← ha, add_sub_cancel]
    have hconst : (ofNatF 119 / ofNatF 400 : R) + ofNatF (3 * 1) / ofNatF (50 * 2) - ofNatF 5 / ofNatF 24
        = ofNatF 143 / ofNatF 1200 := by
      have ha : (ofNatF 143 / ofNatF 1200 : R) + ofNatF 5 / ofNatF 24
          = ofNatF 119 / ofNatF 400 + ofNatF (3 * 1) / ofNatF (50 * 2) := by
        rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
        exact ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [← ha, add_sub_cancel]
    have h32 : ofNatF (1 * 1) / ofNatF (16 * 2) = (ofNatF 1 / ofNatF 32 : R) := rfl
    rw [h32, ← hc6, ← hc2, ← hconst, right_distrib, right_distrib_sub]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hg_5pi12_lb : ofNatF 342 / ofNatF 100000 ≤
      lemma1G (ofNatF 5 / ofNatF 24) ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
              (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2) := by
    rw [hg_5pi12_eq]
    have hpos_lb := mul_le_mul_of_nonneg_left hs6_lo (div_nonneg (ofNatF_nonneg 71) (ofNatF_pos (n := 800) (by decide)))
    have hneg_ub := add_le_add
      (add_le_add (OrderedField.le_refl (ofNatF 143 / ofNatF 1200 : R))
        (mul_le_mul_of_nonneg_left hs2_hi (div_nonneg (ofNatF_nonneg 23) (ofNatF_pos (n := 800) (by decide)))))
      (mul_le_mul_of_nonneg_left hs3_hi (div_nonneg (ofNatF_nonneg 1) (ofNatF_pos (n := 32) (by decide))))
    have hsub := sub_le_sub hpos_lb hneg_ub
    apply OrderedField.le_trans _ hsub
    apply le_of_sub_nonneg
    have hrew : ∀ a b c : R, (a - b) - c = a - (b + c) := by
      intro a b c; simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rw [hrew]
    apply sub_nonneg_of_le
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_mul (by decide) (by decide), ofNatF_div_add (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hgp_5pi12_eq :
      lemma1Gp S.pi ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
               (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2)
      = (1 / (ofNatF 2 * S.pi) + (ofNatF 3 / ofNatF 50) * S.s3)
        - (ofNatF 1 / ofNatF 16 + (ofNatF 23 / ofNatF 800) * S.s6 + (ofNatF 71 / ofNatF 800) * S.s2) := by
    unfold lemma1Gp; rw [h2a2, h2b2]; unfold p2pA1 p2pB1
    rw [hdiv_mul (S.s6 + S.s2) 4, hdiv_mul (S.s6 - S.s2) 4, neg_mul_neg, hdiv_mul S.s3 2,
        ← OrderedField.mul_assoc, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
        OrderedField.left_distrib, left_distrib_sub,
        ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
    have hc6 : (ofNatF (47 * 1) / ofNatF (200 * 4) : R) - ofNatF (3 * 1) / ofNatF (25 * 4)
        = ofNatF 23 / ofNatF 800 := by
      have ha : (ofNatF 23 / ofNatF 800 : R) + ofNatF (3 * 1) / ofNatF (25 * 4)
          = ofNatF (47 * 1) / ofNatF (200 * 4) := by
        rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [← ha, add_sub_cancel]
    have hc2 : (ofNatF (47 * 1) / ofNatF (200 * 4) : R) + ofNatF (3 * 1) / ofNatF (25 * 4)
        = ofNatF 71 / ofNatF 800 := by
      rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have h16 : (ofNatF (1 * 1) / ofNatF (8 * 2) : R) = ofNatF 1 / ofNatF 16 := rfl
    have h50 : (ofNatF (3 * 1) / ofNatF (25 * 2) : R) = ofNatF 3 / ofNatF 50 := rfl
    rw [h16, h50, ← hc6, ← hc2, right_distrib_sub, right_distrib]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hgp_5pi12_pos : (0 : R) <
      lemma1Gp S.pi ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
               (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2) := by
    rw [hgp_5pi12_eq]
    apply sub_pos_of_lt
    have hpos_lb := add_le_add hinv_lo
      (mul_le_mul_of_nonneg_left hs3_lo (div_nonneg (ofNatF_nonneg 3) (ofNatF_pos (n := 50) (by decide))))
    have hneg_ub := add_le_add
      (add_le_add (OrderedField.le_refl (ofNatF 1 / ofNatF 16 : R))
        (mul_le_mul_of_nonneg_left hs6_hi (div_nonneg (ofNatF_nonneg 23) (ofNatF_pos (n := 800) (by decide)))))
      (mul_le_mul_of_nonneg_left hs2_hi (div_nonneg (ofNatF_nonneg 71) (ofNatF_pos (n := 800) (by decide))))
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_add (by decide) (by decide)] at hpos_lb
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)] at hneg_ub
    exact lt_of_le_of_lt hneg_ub (lt_of_lt_of_le (ofNatF_div_lt (by decide) (by decide) (by decide)) hpos_lb)
  have hgp_5pi12_ub :
      lemma1Gp S.pi ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
               (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2) ≤ ofNatF 47 / ofNatF 10000 := by
    rw [hgp_5pi12_eq]
    have hpos_ub := add_le_add hinv_hi
      (mul_le_mul_of_nonneg_left hs3_hi (div_nonneg (ofNatF_nonneg 3) (ofNatF_pos (n := 50) (by decide))))
    have hneg_lb := add_le_add
      (add_le_add (OrderedField.le_refl (ofNatF 1 / ofNatF 16 : R))
        (mul_le_mul_of_nonneg_left hs6_lo (div_nonneg (ofNatF_nonneg 23) (ofNatF_pos (n := 800) (by decide)))))
      (mul_le_mul_of_nonneg_left hs2_lo (div_nonneg (ofNatF_nonneg 71) (ofNatF_pos (n := 800) (by decide))))
    have hsub := sub_le_sub hpos_ub hneg_lb
    apply OrderedField.le_trans hsub
    apply le_of_sub_nonneg
    have hrew : ∀ a b c : R, c - (a - b) = (b + c) - a := by
      intro a b c; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [hrew]
    apply sub_nonneg_of_le
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_mul (by decide) (by decide), ofNatF_div_add (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hgpp_5pi12_lb : ofNatF 1597 / ofNatF 10000 ≤
      lemma1Gpp ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
                (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2) := by
    unfold lemma1Gpp; rw [h4a2, h4b2]; unfold p2pA1 p2pB1
    have hcomb :
        -(ofNatF 47 / ofNatF 200 * ((S.s6 - S.s2) / ofNatF 4))
        - ofNatF 1 / ofNatF 4 * -(S.s3 / ofNatF 2)
        - ofNatF 3 / ofNatF 25 * ((S.s6 + S.s2) / ofNatF 4)
        - -(ofNatF 6 / ofNatF 25) * (ofNatF 1 / ofNatF 2)
        = (ofNatF 3 / ofNatF 25 + (ofNatF 23 / ofNatF 800) * S.s2 + (ofNatF 1 / ofNatF 8) * S.s3)
          - (ofNatF 71 / ofNatF 800) * S.s6 := by
      rw [hdiv_mul (S.s6 - S.s2) 4, hdiv_mul (S.s6 + S.s2) 4, mul_neg, neg_mul, hdiv_mul S.s3 2,
          ← OrderedField.mul_assoc, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
          left_distrib_sub, OrderedField.left_distrib,
          ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
          ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
      have hc6 : (ofNatF (47 * 1) / ofNatF (200 * 4) : R) + ofNatF (3 * 1) / ofNatF (25 * 4)
          = ofNatF 71 / ofNatF 800 := by
        rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
      have hc2 : (ofNatF (47 * 1) / ofNatF (200 * 4) : R) - ofNatF (3 * 1) / ofNatF (25 * 4)
          = ofNatF 23 / ofNatF 800 := by
        have ha : (ofNatF 23 / ofNatF 800 : R) + ofNatF (3 * 1) / ofNatF (25 * 4)
            = ofNatF (47 * 1) / ofNatF (200 * 4) := by
          rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
        rw [← ha, add_sub_cancel]
      have h8 : (ofNatF (1 * 1) / ofNatF (4 * 2) : R) = ofNatF 1 / ofNatF 8 := rfl
      have h325 : (ofNatF (6 * 1) / ofNatF (25 * 2) : R) = ofNatF 3 / ofNatF 25 :=
        ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [h8, h325, ← hc6, ← hc2, right_distrib, right_distrib_sub]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      ac_rfl
    rw [hcomb]
    have hpos_lb := add_le_add
      (add_le_add (OrderedField.le_refl (ofNatF 3 / ofNatF 25 : R))
        (mul_le_mul_of_nonneg_left hs2_lo (div_nonneg (ofNatF_nonneg 23) (ofNatF_pos (n := 800) (by decide)))))
      (mul_le_mul_of_nonneg_left hs3_lo (div_nonneg (ofNatF_nonneg 1) (ofNatF_pos (n := 8) (by decide))))
    have hneg_ub := mul_le_mul_of_nonneg_left hs6_hi (div_nonneg (ofNatF_nonneg 71) (ofNatF_pos (n := 800) (by decide)))
    have hsub := sub_le_sub hpos_lb hneg_ub
    apply OrderedField.le_trans _ hsub
    apply le_of_sub_nonneg
    have hrew : ∀ a b c : R, (a - b) - c = a - (b + c) := by
      intro a b c; simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rw [hrew]
    apply sub_nonneg_of_le
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_mul (by decide) (by decide), ofNatF_div_add (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hpi60_ub : S.pi / ofNatF 60 ≤ ofNatF 524 / ofNatF 10000 := by
    have h1 := div_le_div_of_nonneg_right S.hpi_hi (ofNatF_pos (n := 60) (by decide))
    rw [div_div _ _ _ (ofNatF_ne_zero (by decide)) (ofNatF_ne_zero (by decide)), ← ofNatF_mul] at h1
    exact OrderedField.le_trans h1 (ofNatF_div_le (by decide) (by decide) (by decide))
  have hpi60_nonneg : (0 : R) ≤ S.pi / ofNatF 60 := div_nonneg (le_of_lt hpi_pos) (ofNatF_pos (by decide))
  have hc2_gpp_pos : (0 : R) <
      lemma1Gpp ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4) (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2)
      - (ofNatF 3 / ofNatF 2) * (S.pi / ofNatF 60) := by
    have h1 := sub_le_sub hgpp_5pi12_lb
      (mul_le_mul_of_nonneg_left hpi60_ub (div_nonneg (ofNatF_nonneg 3) h2pos))
    apply lt_of_lt_of_le _ h1
    apply sub_pos_of_lt
    rw [ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  have hc2_g_pos : (0 : R) <
      lemma1G (ofNatF 5 / ofNatF 24) ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
              (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2)
      - lemma1Gp S.pi ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
                 (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2) * (S.pi / ofNatF 60) := by
    have hprod_ub :
        lemma1Gp S.pi ((S.s6 - S.s2) / ofNatF 4) ((S.s6 + S.s2) / ofNatF 4)
                 (-(S.s3 / ofNatF 2)) (ofNatF 1 / ofNatF 2) * (S.pi / ofNatF 60)
        ≤ (ofNatF 47 / ofNatF 10000) * (ofNatF 524 / ofNatF 10000) :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right hgp_5pi12_ub hpi60_nonneg)
        (mul_le_mul_of_nonneg_left hpi60_ub (div_nonneg (ofNatF_nonneg 47) h10000))
    have h1 := sub_le_sub hg_5pi12_lb hprod_ub
    apply lt_of_lt_of_le _ h1
    apply sub_pos_of_lt
    rw [ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  -- 3. Critical point c_4 in (7pi/6 - 1/40, 7pi/6)
  have hg_7pi6_lb : ofNatF 16 / ofNatF 10000 ≤
      lemma1G (ofNatF 7 / ofNatF 12) (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2) := by
    unfold lemma1G p2pMean p2pA1 p2pA2 p2pB1 p2pB2
    have hcomb :
        ofNatF 7 / ofNatF 12 - ofNatF 119 / ofNatF 400
        + ofNatF 47 / ofNatF 200 * -(S.s3 / ofNatF 2)
        + ofNatF 1 / ofNatF 16 * (ofNatF 1 / ofNatF 2)
        + ofNatF 3 / ofNatF 25 * -(ofNatF 1 / ofNatF 2)
        + -(ofNatF 3 / ofNatF 50) * (S.s3 / ofNatF 2)
        = ofNatF 617 / ofNatF 2400 - (ofNatF 59 / ofNatF 400) * S.s3 := by
      rw [mul_neg, mul_neg, neg_mul, hdiv_mul S.s3 2, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
          ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
          ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
      have hs3c : (ofNatF (47 * 1) / ofNatF (200 * 2) : R) + ofNatF (3 * 1) / ofNatF (50 * 2)
          = ofNatF 59 / ofNatF 400 := by
        rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
      have hcon : (ofNatF 7 / ofNatF 12 : R) + ofNatF (1 * 1) / ofNatF (16 * 2)
          - (ofNatF 119 / ofNatF 400 + ofNatF (3 * 1) / ofNatF (25 * 2))
          = ofNatF 617 / ofNatF 2400 := by
        have ha : (ofNatF 617 / ofNatF 2400 : R) + (ofNatF 119 / ofNatF 400 + ofNatF (3 * 1) / ofNatF (25 * 2))
            = ofNatF 7 / ofNatF 12 + ofNatF (1 * 1) / ofNatF (16 * 2) := by
          rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide),
              ofNatF_div_add (by decide) (by decide)]
          exact ofNatF_div_eq (by decide) (by decide) (by decide)
        rw [← ha, add_sub_cancel]
      rw [← hs3c, ← hcon, right_distrib]
      simp only [sub_eq_add_neg, neg_add]
      ac_rfl
    rw [hcomb]
    have hs3_hi5 : S.s3 ≤ ofNatF 173206 / ofNatF 100000 := by
      apply le_of_sq_le_sq (le_of_lt S.hs3_pos) (div_nonneg (ofNatF_nonneg 173206) h100000)
      rw [S.hs3_sq, ofNatF_div_mul (by decide) (by decide), ofNatF_one_div_eq 3]
      exact ofNatF_div_le (by decide) (by decide) (by decide)
    have hsub := sub_le_sub (OrderedField.le_refl (ofNatF 617 / ofNatF 2400 : R))
      (mul_le_mul_of_nonneg_left hs3_hi5 (div_nonneg (ofNatF_nonneg 59) (ofNatF_pos (n := 400) (by decide))))
    apply OrderedField.le_trans _ hsub
    apply le_of_sub_nonneg
    have hrew : ∀ a b c : R, (a - b) - c = a - (b + c) := by
      intro a b c; simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rw [hrew]
    apply sub_nonneg_of_le
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hgp_7pi6_eq :
      lemma1Gp S.pi (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2)
      = (1 / (ofNatF 2 * S.pi) + ofNatF 23 / ofNatF 400) - (ofNatF 49 / ofNatF 400) * S.s3 := by
    unfold lemma1Gp; rw [h2a2, h2b2]; unfold p2pA1 p2pB1
    rw [mul_neg, mul_neg, neg_mul, hdiv_mul S.s3 2, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
        ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_mul (by decide) (by decide)]
    have hcon : (ofNatF (47 * 1) / ofNatF (200 * 2) : R) - ofNatF (3 * 1) / ofNatF (25 * 2)
        = ofNatF 23 / ofNatF 400 := by
      have ha : (ofNatF 23 / ofNatF 400 : R) + ofNatF (3 * 1) / ofNatF (25 * 2)
          = ofNatF (47 * 1) / ofNatF (200 * 2) := by
        rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [← ha, add_sub_cancel]
    have hs3c : (ofNatF (1 * 1) / ofNatF (8 * 2) : R) + ofNatF (3 * 1) / ofNatF (25 * 2)
        = ofNatF 49 / ofNatF 400 := by
      rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← hcon, ← hs3c, right_distrib]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hgp_7pi6_pos : (0 : R) <
      lemma1Gp S.pi (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2) := by
    rw [hgp_7pi6_eq]
    apply sub_pos_of_lt
    have hlhs := mul_le_mul_of_nonneg_left hs3_hi (div_nonneg (ofNatF_nonneg 49) (ofNatF_pos (n := 400) (by decide)))
    have hrhs := add_le_add hinv_lo (OrderedField.le_refl (ofNatF 23 / ofNatF 400 : R))
    rw [ofNatF_div_mul (by decide) (by decide)] at hlhs
    rw [ofNatF_div_add (by decide) (by decide)] at hrhs
    exact lt_of_le_of_lt hlhs (lt_of_lt_of_le (ofNatF_div_lt (by decide) (by decide) (by decide)) hrhs)
  have hgp_7pi6_ub :
      lemma1Gp S.pi (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2)
      ≤ ofNatF 46 / ofNatF 10000 := by
    rw [hgp_7pi6_eq]
    have hsub := sub_le_sub (add_le_add hinv_hi (OrderedField.le_refl (ofNatF 23 / ofNatF 400 : R)))
      (mul_le_mul_of_nonneg_left hs3_lo (div_nonneg (ofNatF_nonneg 49) (ofNatF_pos (n := 400) (by decide))))
    apply OrderedField.le_trans hsub
    apply le_of_sub_nonneg
    have hrew : ∀ a b c : R, c - (a - b) = (b + c) - a := by
      intro a b c; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [hrew]
    apply sub_nonneg_of_le
    rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hgpp_7pi6_lb : ofNatF 346 / ofNatF 1000 ≤
      lemma1Gpp (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2) := by
    unfold lemma1Gpp; rw [h4a2, h4b2]; unfold p2pA1 p2pB1
    have hcomb :
        -(ofNatF 47 / ofNatF 200 * -(S.s3 / ofNatF 2))
        - ofNatF 1 / ofNatF 4 * (ofNatF 1 / ofNatF 2)
        - ofNatF 3 / ofNatF 25 * -(ofNatF 1 / ofNatF 2)
        - -(ofNatF 6 / ofNatF 25) * (S.s3 / ofNatF 2)
        = (ofNatF 19 / ofNatF 80) * S.s3 - ofNatF 13 / ofNatF 200 := by
      rw [mul_neg, mul_neg, neg_mul, neg_neg, hdiv_mul S.s3 2, ← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
          ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
          ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
      have hs3c : (ofNatF (47 * 1) / ofNatF (200 * 2) : R) + ofNatF (6 * 1) / ofNatF (25 * 2)
          = ofNatF 19 / ofNatF 80 := by
        rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
      have hcon : (ofNatF (1 * 1) / ofNatF (4 * 2) : R) - ofNatF (3 * 1) / ofNatF (25 * 2)
          = ofNatF 13 / ofNatF 200 := by
        have ha : (ofNatF 13 / ofNatF 200 : R) + ofNatF (3 * 1) / ofNatF (25 * 2)
            = ofNatF (1 * 1) / ofNatF (4 * 2) := by
          rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
        rw [← ha, add_sub_cancel]
      rw [← hs3c, ← hcon, right_distrib]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      ac_rfl
    rw [hcomb]
    have hsub := sub_le_sub
      (mul_le_mul_of_nonneg_left hs3_lo (div_nonneg (ofNatF_nonneg 19) (ofNatF_pos (n := 80) (by decide))))
      (OrderedField.le_refl (ofNatF 13 / ofNatF 200 : R))
    apply OrderedField.le_trans _ hsub
    apply le_of_sub_nonneg
    have hrew : ∀ a b c : R, (a - b) - c = a - (b + c) := by
      intro a b c; simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rw [hrew]
    apply sub_nonneg_of_le
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hc4_gpp : ofNatF 3 / ofNatF 10 <
      lemma1Gpp (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2)
      - (ofNatF 3 / ofNatF 2) * (ofNatF 1 / ofNatF 40) := by
    have h1 := sub_le_sub hgpp_7pi6_lb (OrderedField.le_refl ((ofNatF 3 / ofNatF 2 : R) * (ofNatF 1 / ofNatF 40)))
    apply lt_of_lt_of_le _ h1
    apply lt_of_sub_pos
    have hrew : ∀ a b c : R, (a - b) - c = a - (b + c) := by
      intro a b c; simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rw [hrew]
    apply sub_pos_of_lt
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  have hc4_gp_left :
      lemma1Gp S.pi (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2)
      - (ofNatF 3 / ofNatF 10) * (ofNatF 1 / ofNatF 40) < 0 := by
    have h1 := sub_le_sub hgp_7pi6_ub (OrderedField.le_refl ((ofNatF 3 / ofNatF 10 : R) * (ofNatF 1 / ofNatF 40)))
    apply lt_of_le_of_lt h1
    apply lt_of_sub_pos
    have h0 : (0 : R) - (ofNatF 46 / ofNatF 10000 - (ofNatF 3 / ofNatF 10) * (ofNatF 1 / ofNatF 40))
        = (ofNatF 3 / ofNatF 10) * (ofNatF 1 / ofNatF 40) - ofNatF 46 / ofNatF 10000 := by
      simp only [sub_eq_add_neg, neg_add, neg_neg, OrderedField.zero_add]; rw [OrderedField.add_comm]
    rw [h0]
    apply sub_pos_of_lt
    rw [ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  have hc4_g_pos : (0 : R) <
      lemma1G (ofNatF 7 / ofNatF 12) (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2)
      - lemma1Gp S.pi (-(S.s3 / ofNatF 2)) (-(ofNatF 1 / ofNatF 2)) (ofNatF 1 / ofNatF 2) (S.s3 / ofNatF 2) * (ofNatF 1 / ofNatF 40) := by
    have h1 := sub_le_sub hg_7pi6_lb
      (mul_le_mul_of_nonneg_right hgp_7pi6_ub (div_nonneg (ofNatF_nonneg 1) (ofNatF_pos (n := 40) (by decide))))
    apply lt_of_lt_of_le _ h1
    apply sub_pos_of_lt
    rw [ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  exact ⟨⟨hgp0, hgp_pi3, hgp_2pi3, hgp_pi, hgp_4pi3⟩,
         ⟨hgp_2pi5, hgp_5pi12_pos, hgp_5pi12_ub, hc2_gpp_pos, hc2_g_pos⟩,
         ⟨hgp_7pi6_pos, hgp_7pi6_ub, hc4_gpp, hc4_gp_left, hc4_g_pos⟩,
         hinv_pos⟩

end RigorousFloorAndSpecialAngles

end PolyaNonconvex
