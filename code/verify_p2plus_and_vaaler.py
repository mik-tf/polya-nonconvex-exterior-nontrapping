#!/usr/bin/env python3
"""
Exact rational and interval-arithmetic verification of:
  1. Lemma 1: Positive degree-2 rational minorant P_2^+(x) satisfying
     0 <= P_2^+(x) <= {x} for all x in [0, 1), P_2^+(0) = 0, mean 119/400.
     ALL 8 special-angle inequalities and both MVT critical-point lower bounds
     are certified strictly via exact fractions.Fraction interval arithmetic
     (zero floating-point reliance in any asserted theorem step).
  2. Remark 3.1 / Theorem 1(b): Rigorous algebraic SOS + perturbation proof
     that min P_2(x) > -1/14 (m_2 < 1/14) for the standard degree-2 Vaaler
     minorant P_2(x), certified strictly in exact fractions.Fraction arithmetic.
  3. Supplementary numerical grid sanity checks for P_2^+ and Vaaler P_N
     (N = 1, 2, 3, 4, 5, 10).
"""
from dataclasses import dataclass
from fractions import Fraction
import math


@dataclass(frozen=True)
class QInterval:
    """Closed exact rational interval [lo, hi] with lo <= hi."""
    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        assert isinstance(self.lo, Fraction) and isinstance(self.hi, Fraction)
        assert self.lo <= self.hi, f"Invalid interval [{self.lo}, {self.hi}]"

    @staticmethod
    def point(q: Fraction) -> "QInterval":
        return QInterval(q, q)

    def __add__(self, other: "QInterval") -> "QInterval":
        return QInterval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "QInterval") -> "QInterval":
        return QInterval(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self) -> "QInterval":
        return QInterval(-self.hi, -self.lo)

    def __mul__(self, other: "QInterval") -> "QInterval":
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return QInterval(min(prods), max(prods))

    def inv(self) -> "QInterval":
        assert self.lo > 0 or self.hi < 0, f"Interval contains zero: {self}"
        return QInterval(Fraction(1, 1) / self.hi, Fraction(1, 1) / self.lo)

    def scale(self, q: Fraction) -> "QInterval":
        if q >= 0:
            return QInterval(q * self.lo, q * self.hi)
        return QInterval(q * self.hi, q * self.lo)


def sqrt_interval(x_iv: QInterval, scale_den: int = 10**12) -> QInterval:
    """Certified exact rational enclosure [lo, hi] for sqrt(x) when x in x_iv > 0."""
    assert x_iv.lo > 0
    # Compute integer square roots via math.isqrt (exact arbitrary-precision integer arithmetic)
    # lo^2 <= x_iv.lo  <=>  (lo_num / scale_den)^2 <= x_iv.lo.numerator / x_iv.lo.denominator
    lo_num = math.isqrt((x_iv.lo.numerator * scale_den * scale_den) // x_iv.lo.denominator)
    hi_num = math.isqrt((x_iv.hi.numerator * scale_den * scale_den) // x_iv.hi.denominator) + 1
    lo = Fraction(lo_num, scale_den)
    hi = Fraction(hi_num, scale_den)
    assert lo * lo <= x_iv.lo and x_iv.hi <= hi * hi
    return QInterval(lo, hi)


def main() -> None:
    print("=== Verification 1: Exact Rational Interval Certificates for P_2^+ and Vaaler P_N ===\n")

    # ------------------------------------------------------------------
    # 1. Exact rational algebra for P_2^+(x)
    # ------------------------------------------------------------------
    alpha = Fraction(9, 25)
    beta = Fraction(1, 8)
    gamma = Fraction(-3, 25)

    a1 = alpha - beta
    a2 = beta / 2
    b1 = -gamma
    b2 = gamma / 2
    mean = a1 + a2
    deficit = 1 - 4 * mean
    rho1_thresh = Fraction(1, 4 * mean)

    assert a1 == Fraction(47, 200)
    assert a2 == Fraction(1, 16)
    assert b1 == Fraction(3, 25)
    assert b2 == Fraction(-3, 50)
    assert mean == Fraction(119, 400)
    assert deficit == Fraction(-19, 100)
    assert rho1_thresh == Fraction(100, 119)

    margin_sq = alpha**2 - (beta**2 + gamma**2)
    assert margin_sq == Fraction(3983, 40000) and margin_sq > 0
    assert beta**2 + gamma**2 == Fraction(1201, 40000) < Fraction(1225, 40000)  # (7/40)^2
    min_factor_lb = alpha - Fraction(7, 40)
    assert min_factor_lb == Fraction(37, 200)

    print(f"alpha = {alpha}, beta = {beta}, gamma = {gamma}")
    print(f"Fourier coefficients: a1+ = {a1}, a2+ = {a2}, b1+ = {b1}, b2+ = {b2}")
    print(f"Exact mean P_2^+ = {mean} = {float(mean):.6f}")
    print(f"Boundary coefficient 1 - 4*mean = {deficit} = {float(deficit):.6f}")
    print(f"Threshold rho_1 > {rho1_thresh} = {float(rho1_thresh):.6f}")
    print(f"Non-negativity check: alpha^2 - (beta^2 + gamma^2) = {margin_sq} > 0")
    print(f"Lower bound on second factor: >= {min_factor_lb} = {float(min_factor_lb):.6f} > 0")

    # ------------------------------------------------------------------
    # 2. Exact rational interval enclosures for pi and elementary surds
    # ------------------------------------------------------------------
    # Classical Machin/Archimedes enclosure 3.14159265 < pi < 3.14159266
    pi_iv = QInterval(Fraction(314159265, 10**8), Fraction(314159266, 10**8))
    inv_2pi = (pi_iv.scale(Fraction(2, 1))).inv()
    s2 = sqrt_interval(QInterval.point(Fraction(2, 1)))
    s3 = sqrt_interval(QInterval.point(Fraction(3, 1)))
    s5 = sqrt_interval(QInterval.point(Fraction(5, 1)))
    s6 = sqrt_interval(QInterval.point(Fraction(6, 1)))
    s10p = sqrt_interval(QInterval.point(Fraction(10, 1)) + s5.scale(Fraction(2, 1)))
    s10m = sqrt_interval(QInterval.point(Fraction(10, 1)) - s5.scale(Fraction(2, 1)))

    # Helper evaluators for g(t), g'(t), g''(t) given exact rational/surd trig intervals
    def eval_g(x_frac: Fraction, c: QInterval, s: QInterval, c2: QInterval, s2v: QInterval) -> QInterval:
        return (
            QInterval.point(x_frac - mean)
            + c.scale(a1)
            + c2.scale(a2)
            + s.scale(b1)
            + s2v.scale(b2)
        )

    def eval_gp(c: QInterval, s: QInterval, c2: QInterval, s2v: QInterval) -> QInterval:
        return (
            inv_2pi
            - s.scale(a1)
            - s2v.scale(2 * a2)
            + c.scale(b1)
            + c2.scale(2 * b2)
        )

    def eval_gpp(c: QInterval, s: QInterval, c2: QInterval, s2v: QInterval) -> QInterval:
        return (
            -c.scale(a1)
            - c2.scale(4 * a2)
            - s.scale(b1)
            - s2v.scale(4 * b2)
        )

    # Exact trig tables for all 8 special angles in Lemma 1
    P = QInterval.point
    special = [
        ("0",      Fraction(0, 1),  P(Fraction(1, 1)),              P(Fraction(0, 1)),              P(Fraction(1, 1)),               P(Fraction(0, 1))),
        ("pi/3",   Fraction(1, 6),  P(Fraction(1, 2)),              s3.scale(Fraction(1, 2)),       P(Fraction(-1, 2)),              s3.scale(Fraction(1, 2))),
        ("2pi/5",  Fraction(1, 5),  (s5 - P(Fraction(1, 1))).scale(Fraction(1, 4)), s10p.scale(Fraction(1, 4)),
                                    (-s5 - P(Fraction(1, 1))).scale(Fraction(1, 4)), s10m.scale(Fraction(1, 4))),
        ("5pi/12", Fraction(5, 24), (s6 - s2).scale(Fraction(1, 4)), (s6 + s2).scale(Fraction(1, 4)), -s3.scale(Fraction(1, 2)),      P(Fraction(1, 2))),
        ("2pi/3",  Fraction(1, 3),  P(Fraction(-1, 2)),             s3.scale(Fraction(1, 2)),       P(Fraction(-1, 2)),              -s3.scale(Fraction(1, 2))),
        ("pi",     Fraction(1, 2),  P(Fraction(-1, 1)),             P(Fraction(0, 1)),              P(Fraction(1, 1)),               P(Fraction(0, 1))),
        ("7pi/6",  Fraction(7, 12), -s3.scale(Fraction(1, 2)),      P(Fraction(-1, 2)),             P(Fraction(1, 2)),               s3.scale(Fraction(1, 2))),
        ("4pi/3",  Fraction(2, 3),  P(Fraction(-1, 2)),             -s3.scale(Fraction(1, 2)),      P(Fraction(-1, 2)),              s3.scale(Fraction(1, 2))),
    ]

    print("\nLemma 1 EXACT RATIONAL INTERVAL certification of all 8 special angles:")
    iv_map = {}
    for name, x_frac, c, s, c2, s2v in special:
        # Sanity-check c^2 + s^2 contains 1 and double-angle identities hold
        cs_sq = c * c + s * s
        assert cs_sq.lo <= Fraction(1, 1) <= cs_sq.hi
        c2_chk = (c * c).scale(Fraction(2, 1)) - P(Fraction(1, 1))
        assert not (c2_chk.hi < c2.lo or c2.hi < c2_chk.lo)
        s2_chk = (s * c).scale(Fraction(2, 1))
        assert not (s2_chk.hi < s2v.lo or s2v.hi < s2_chk.lo)

        gv = eval_g(x_frac, c, s, c2, s2v)
        gpv = eval_gp(c, s, c2, s2v)
        gppv = eval_gpp(c, s, c2, s2v)
        iv_map[name] = (gv, gpv, gppv)
        print(
            f"  t = {name:6s}: "
            f"g in [{float(gv.lo):+.10f}, {float(gv.hi):+.10f}], "
            f"g' in [{float(gpv.lo):+.10f}, {float(gpv.hi):+.10f}], "
            f"g'' in [{float(gppv.lo):+.10f}, {float(gppv.hi):+.10f}]"
        )

    # STRICT ASSERTIONS matching every step of Lemma 1 (zero floating-point reliance)
    # 1. Sign alternation of g' at 0, pi/3, 2pi/3, pi, 4pi/3 -> locates all 4 simple roots c1, c2, c3, c4
    assert iv_map["0"][1].lo > 0
    assert iv_map["pi/3"][1].hi < 0
    assert iv_map["2pi/3"][1].lo > 0
    assert iv_map["pi"][1].hi < 0
    assert iv_map["4pi/3"][1].lo > 0

    # 2. Exact third-derivative bound |g'''(t)| <= 267/200 < 3/2
    gppp_bound = a1 + 8 * a2 + b1 + abs(8 * b2)
    assert gppp_bound == Fraction(267, 200) and gppp_bound < Fraction(3, 2)

    # 3. Bracketing c_2 in (2pi/5, 5pi/12) and strict positivity g(c_2) > 0
    assert iv_map["2pi/5"][1].hi < 0
    assert iv_map["5pi/12"][1].lo > Fraction(45, 10000) and iv_map["5pi/12"][1].hi < Fraction(47, 10000)
    assert iv_map["5pi/12"][0].lo > Fraction(342, 100000)
    assert iv_map["5pi/12"][2].lo > Fraction(1597, 10000)
    width_c2 = pi_iv.scale(Fraction(1, 60))  # 5pi/12 - 2pi/5 = pi/60
    assert width_c2.hi < Fraction(524, 10000)
    gpp_min_c2 = iv_map["5pi/12"][2].lo - Fraction(3, 2) * width_c2.hi
    assert gpp_min_c2 > Fraction(81, 1000) > 0
    g_c2_lb = iv_map["5pi/12"][0].lo - iv_map["5pi/12"][1].hi * width_c2.hi
    assert g_c2_lb > Fraction(317, 100000) > 0

    # 4. Bracketing c_4 in (7pi/6 - 1/40, 7pi/6) and strict positivity g(c_4) > 0
    assert iv_map["7pi/6"][0].lo > Fraction(16, 10000)
    assert iv_map["7pi/6"][1].lo > Fraction(44, 10000) and iv_map["7pi/6"][1].hi < Fraction(46, 10000)
    assert iv_map["7pi/6"][2].lo > Fraction(346, 1000)
    step_c4 = Fraction(1, 40)
    gpp_min_c4 = iv_map["7pi/6"][2].lo - Fraction(3, 2) * step_c4
    assert gpp_min_c4 > Fraction(3, 10)
    gp_left_ub = iv_map["7pi/6"][1].hi - Fraction(3, 10) * step_c4
    assert gp_left_ub < Fraction(-29, 10000) < 0
    g_c4_lb = iv_map["7pi/6"][0].lo - iv_map["7pi/6"][1].hi * step_c4
    assert g_c4_lb > Fraction(1485, 1000000) > 0

    print(f"CERTIFIED (exact Fraction intervals): |g'''| <= {gppp_bound} < 3/2")
    print(f"CERTIFIED (exact Fraction intervals): g(c_2) >= {float(g_c2_lb):.6f} > 0 (min g'' >= {float(gpp_min_c2):.6f})")
    print(f"CERTIFIED (exact Fraction intervals): g(c_4) >= {float(g_c4_lb):.6f} > 0 (min g'' >= {float(gpp_min_c4):.6f})")

    # ------------------------------------------------------------------
    # 3. Rigorous exact rational SOS + perturbation proof of m_2 < 1/14
    # ------------------------------------------------------------------
    print("\nRemark 3.1 / Theorem 1(b) EXACT RATIONAL SOS certification of P_2(x) > -1/14 (m_2 < 1/14):")
    # Exact Vaaler P_2 coefficients b1 = 1/(3*pi) + 2/(9*sqrt(3)), b2 = 1/(3*pi) - 1/(9*sqrt(3))
    inv_3pi = (pi_iv.scale(Fraction(3, 1))).inv()
    inv_9s3 = (s3.scale(Fraction(9, 1))).inv()
    b1_v2 = inv_3pi + inv_9s3.scale(Fraction(2, 1))
    b2_v2 = inv_3pi - inv_9s3

    b10 = Fraction(293, 1250)
    b20 = Fraction(21, 500)
    eps_sos = Fraction(1, 5000)

    # Certify |b1 - b10| + 2|b2 - b20| < eps_sos = 1/5000
    err_b1 = max(abs(b1_v2.lo - b10), abs(b1_v2.hi - b10))
    err_b2 = max(abs(b2_v2.lo - b20), abs(b2_v2.hi - b20))
    total_pert = err_b1 + 2 * err_b2
    assert total_pert < eps_sos, f"Perturbation {total_pert} >= {eps_sos}"

    # Verify exact 3-square polynomial identity for P_2^{rat}(c, s) + 1/14 - 1/5000 on c^2 + s^2 = 1:
    # Let c0 = 1/14 - 1/5000 = 2493/35000, lam = 9/25.
    # Polynomial in (1, c, s):
    #   LHS = (4/9 + c0 - lam) - (2/9) c + (lam - 2/9) c^2 - b10 s - 2*b20 c s + lam s^2
    #   RHS = w1*(s + a1_s*c + b1_s)^2 + w2*(c + b2_s)^2 + w3
    c0 = Fraction(1, 14) - eps_sos
    lam = Fraction(9, 25)
    w1 = Fraction(9, 25)
    a1_s = Fraction(-7, 60)
    b1_s = Fraction(-293, 900)
    w2 = Fraction(11959, 90000)
    b2_s = Fraction(-56153, 59795)
    w3 = Fraction(1257619, 3767085000)

    assert w1 > 0 and w2 > 0 and w3 > 0
    # Match all 6 monomial coefficients of (1, c, s, c^2, c*s, s^2) identically!
    assert w1 == lam                                                    # s^2
    assert 2 * w1 * a1_s == -2 * b20                                    # c*s
    assert 2 * w1 * b1_s == -b10                                        # s
    assert w1 * a1_s * a1_s + w2 == lam - Fraction(2, 9)                # c^2
    assert 2 * w1 * a1_s * b1_s + 2 * w2 * b2_s == Fraction(-2, 9)      # c
    assert w1 * b1_s * b1_s + w2 * b2_s * b2_s + w3 == Fraction(4, 9) + c0 - lam  # 1

    print(f"  Exact SOS weights: w1 = {w1}, w2 = {w2}, w3 = {w3} > 0")
    print(f"  Perturbation bound: |b1 - {b10}| + 2|b2 - {b20}| <= {float(total_pert):.6e} < {float(eps_sos):.6e}")
    print(f"  CERTIFIED: P_2(x) >= -1/14 + {float(eps_sos - total_pert + w3):.6e} > -1/14 for ALL x in R (m_2 < 1/14).")

    # ------------------------------------------------------------------
    # 4. Supplementary grid sanity check (not relied upon for proof)
    # ------------------------------------------------------------------
    def p2_factored(t: float) -> float:
        return (1.0 - math.cos(t)) * (float(alpha) + float(beta) * math.cos(t) + float(gamma) * math.sin(t))

    def p2_fourier(t: float) -> float:
        return (
            float(a1) * (1.0 - math.cos(t))
            + float(a2) * (1.0 - math.cos(2.0 * t))
            - float(b1) * math.sin(t)
            - float(b2) * math.sin(2.0 * t)
        )

    N_grid = 1_000_000
    max_diff = 0.0
    min_p2 = 1e9
    max_violation = -1e9
    for i in range(N_grid):
        x = i / N_grid
        t = 2.0 * math.pi * x
        pf = p2_factored(t)
        pe = p2_fourier(t)
        d = abs(pf - pe)
        if d > max_diff:
            max_diff = d
        if pf < min_p2:
            min_p2 = pf
        v = pf - x
        if v > max_violation:
            max_violation = v

    assert max_diff < 1e-14
    assert min_p2 >= 0.0
    assert max_violation <= 1e-15
    print(f"\nSupplementary grid sanity check (N = {N_grid:,}):")
    print(f"  max |factored - fourier| = {max_diff:.3e}")
    print(f"  min P_2^+(x)             = {min_p2:.3e} (>= 0)")
    print(f"  max (P_2^+(x) - {{x}})     = {max_violation:.3e} (<= 0)")

    print("\nVaaler degree-N minorants (exact means + grid floor summary):")
    print(f"{'N':>3s}  {'mean':>10s}  {'1-4*mean':>10s}  {'min P_N':>12s}  {'max(P_N-{x})':>14s}")
    for N in [1, 2, 3, 4, 5, 10]:
        a_list = [Fraction(N + 1 - p, (N + 1) ** 2) for p in range(1, N + 1)]
        b_list = [
            1.0 / (math.pi * (N + 1)) + float(a_list[p - 1]) / math.tan(math.pi * p / (N + 1))
            for p in range(1, N + 1)
        ]
        m_exact = sum(a_list)
        assert m_exact == Fraction(N, 2 * (N + 1))
        coeff = 1 - 4 * m_exact
        assert coeff == Fraction(-(N - 1), N + 1)

        min_pn = 1e9
        max_viol_pn = -1e9
        M_check = 200_000
        for i in range(M_check):
            x = i / M_check
            t = 2.0 * math.pi * x
            val = 0.0
            for p in range(1, N + 1):
                val += float(a_list[p - 1]) * (1.0 - math.cos(p * t)) - b_list[p - 1] * math.sin(p * t)
            if val < min_pn:
                min_pn = val
            if val - x > max_viol_pn:
                max_viol_pn = val - x
        assert max_viol_pn <= 1e-13
        if N == 2:
            assert -min_pn < 1.0 / 14.0
        print(f"{N:3d}  {str(m_exact):>10s}  {str(coeff):>10s}  {min_pn:+12.6f}  {max_viol_pn:14.3e}")

    print("\nALL EXACT RATIONAL INTERVAL CERTIFICATES AND VAALER CHECKS PASSED.")


if __name__ == "__main__":
    main()
