#!/usr/bin/env python3
"""Deterministic algebraic and digest crosscheck for all shipped results."""
from fractions import Fraction
import hashlib
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
RES = ROOT / "results"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    # 1. Exact rational algebra for P_2^+ and Vaaler P_N
    alpha = Fraction(9, 25)
    beta = Fraction(1, 8)
    gamma = Fraction(-3, 25)
    a1 = alpha - beta
    a2 = beta / 2
    b1 = -gamma
    b2 = gamma / 2
    mean_p2p = a1 + a2
    assert a1 == Fraction(47, 200)
    assert a2 == Fraction(1, 16)
    assert b1 == Fraction(3, 25)
    assert b2 == Fraction(-3, 50)
    assert mean_p2p == Fraction(119, 400)
    assert 1 - 4 * mean_p2p == Fraction(-19, 100)
    assert Fraction(1, 4 * mean_p2p) == Fraction(100, 119)
    assert beta * beta + gamma * gamma == Fraction(1201, 40000) < Fraction(7, 40) ** 2 < alpha ** 2

    # Floor-controlled Vaaler P_2 threshold at m_2 = 1/14
    m2_bound = Fraction(1, 14)
    rho1_thr_p2 = (1 + 4 * m2_bound) / (Fraction(4, 3) + 4 * m2_bound)
    assert rho1_thr_p2 == Fraction(27, 34)
    assert 1 - 4 * Fraction(3, 8) == Fraction(-1, 2)
    assert 1 - 4 * Fraction(2, 5) == Fraction(-3, 5)

    # 2. Verify all SHA-256 digests in results/SHA256SUMS.txt
    sums_path = RES / "SHA256SUMS.txt"
    checked_files = 0
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        expected, rel = line.split(None, 1)
        target = (RES / rel).resolve()
        actual = sha256_file(target)
        if actual != expected:
            print(f"DIGEST MISMATCH for {rel}: expected {expected}, got {actual}", file=sys.stderr)
            return 1
        checked_files += 1
    assert checked_files == 15

    # 3. Verify pass markers in archived logs
    p2_txt = (RES / "verify_p2plus_and_vaaler.txt").read_text(encoding="utf-8")
    bem_txt = (RES / "verify_bem_nonconvex.txt").read_text(encoding="utf-8")
    rays_txt = (RES / "verify_rays_and_conjugacy.txt").read_text(encoding="utf-8")
    build_txt = (RES / "build_and_parity.log").read_text(encoding="utf-8")
    axioms_txt = (ROOT / "lean" / "axioms_check.txt").read_text(encoding="utf-8")
    lc_txt = (ROOT / "lean" / "leanchecker.txt").read_text(encoding="utf-8")

    assert "ALL EXACT RATIONAL INTERVAL CERTIFICATES AND VAALER CHECKS PASSED." in p2_txt
    assert "ALL 2D NYSTROM BEM NON-CONVEX, BENCHMARK, EIGENSPECTRUM, HIGH-K, AND REFINEMENT CHECKS PASSED." in bem_txt
    assert "ALL 3D INDEPENDENT CONJUGACY & ANTI-SYMPLECTIC JACOBIAN CHECKS PASSED." in rays_txt
    assert "fma_count verify_rays_O0: 0" in build_txt
    assert "fma_count verify_rays_O2: 0" in build_txt
    assert "fma_count verify_bem_O0: 0" in build_txt
    assert "fma_count verify_bem_O2: 0" in build_txt
    assert "cmp_parity verify_rays_and_conjugacy (-O0 vs -O2): IDENTICAL (exit 0)" in build_txt
    assert "cmp_parity verify_bem_nonconvex (-O0 vs -O2): IDENTICAL (exit 0)" in build_txt
    assert "exit_code: 0" in lc_txt
    assert "sorryAx" not in axioms_txt
    axiom_lines = [l for l in axioms_txt.splitlines() if l.startswith("'PolyaNonconvex.")]
    assert len(axiom_lines) == 33

    print("Exact rational algebra (P_2^+, Vaaler P_2/P_3/P_4, thresholds 100/119 & 27/34): PASS")
    print(f"SHA-256 digest verification ({checked_files}/15 files in results/SHA256SUMS.txt): PASS")
    print("Archived C++17 (-O0 == -O2, 0 FMA), Python, BEM refinement, and Lean 4 (33 theorems, leanchecker exit 0) logs: PASS")
    print("ALL CROSSCHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
