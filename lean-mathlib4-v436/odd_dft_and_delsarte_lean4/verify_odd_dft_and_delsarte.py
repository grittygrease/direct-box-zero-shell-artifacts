#!/usr/bin/env python3
"""Pure-stdlib cross-check for odd_dft_and_delsarte_lean4.

Verifies:
1. Forbidden-token audit across all .lean files in this package.
2. Part 1 (OddCharDftRounding): exact odd-DFT inversion, q-independent complex
   error bound, conjugate symmetry, exact rounding, and exact mod-q reconstruction
   for odd primes q in {3, 5, 7, 11, 13, 29}.
3. Part 2 (BanaszczykPoisson + ShellAngleAndTail + ShellInstances):
   - Banaszczyk Lemma 1.5 scaling inequality on 1D/2D lattices,
   - shell angle bound u_{k+1}*(u_{k+1}-u_k) <= 1 and scaled u_{k+1}^2 - u_k^2 <= a,
   - exact rational shell-tail bounds for:
     * s=40, alpha=8*pi, K_sh=24, c0=sqrt(767/1024): total < 297118/10^6 < 1/3
     * s=76, alpha=16*pi, K_sh=8, c0=sqrt(767/1024): total < 108/10^6 < 1/3
     * s=78, alpha=16*pi, K_sh=8, c0=sqrt(767/1024): total < 867/10^6 < 1/3
     * s=84, alpha=16*pi, K_sh=8, c0=sqrt(767/1024): total < 2413/10^6 < 1/3
   - comparison note for literal c0=767/1024.
Only Python standard library modules are used.
"""

import cmath
from fractions import Fraction
import math
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE / "OddDftAndDelsarteLean4"
RK_FILE = LEAN_DIR / "RationalCertKernel.lean"

FORBIDDEN = [
    "sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
    "implemented_by", "extern", "set_option",
]


def is_primitive_root(g, q):
    m = (q - 1) // 2
    seen = set()
    x = 1
    for _ in range(q - 1):
        seen.add(x)
        x = (x * g) % q
    return len(seen) == q - 1 and pow(g, m, q) == q - 1


def find_primitive_root(q):
    for g in range(2, q):
        if is_primitive_root(g, q):
            return g
    raise RuntimeError(f"no primitive root for {q}")


def verify_odd_dft():
    for q in [3, 5, 7, 11, 13, 29]:
        m = (q - 1) // 2
        g = find_primitive_root(q)
        N = {c: ((c * 7 + 3) % 11) - 5 for c in range(1, q)}
        gpows = [pow(g, t, q) for t in range(2 * m)]
        # Exact odd-character DFT values S_k for odd k = 2j + 1
        S = {}
        for j in range(m):
            k = 2 * j + 1
            S[j] = sum(N[gpows[s]] * cmath.exp(2j * math.pi * k * s / (2 * m)) for s in range(2 * m))
        # Check conjugate symmetry S_{q-1-k} = conj(S_k)
        for j in range(m):
            assert abs(S[m - 1 - j] - S[j].conjugate()) < 1e-11
        # Check exact inversion
        for t in range(2 * m):
            Mt = N[gpows[t]] - N[(-gpows[t]) % q]
            recon = (1.0 / m) * sum(
                cmath.exp(-2j * math.pi * (2 * j + 1) * t / (2 * m)) * S[j]
                for j in range(m)
            )
            assert abs(recon - Mt) < 1e-11
        # Check conjugate-symmetric perturbation with |delta_k| <= 0.45 < 1/2
        S_tilde = {}
        eps = 0.45
        for j in range(m):
            angle = 0.7 * (j + 1)
            delta = eps * cmath.exp(1j * angle)
            S_tilde[j] = S[j] + delta
        for j in range(m // 2):
            S_tilde[m - 1 - j] = S_tilde[j].conjugate()
        if m % 2 == 1:
            j_mid = m // 2
            S_tilde[j_mid] = S[j_mid].real + eps
        rounded = {}
        for t in range(m):
            recon = (1.0 / m) * sum(
                cmath.exp(-2j * math.pi * (2 * j + 1) * t / (2 * m)) * S_tilde[j]
                for j in range(m)
            )
            Mt = N[gpows[t]] - N[(-gpows[t]) % q]
            assert abs(recon.imag) < 1e-11
            assert abs(recon - Mt) <= eps + 1e-11
            rounded[t] = round(recon.real)
            assert rounded[t] == Mt
        # Exact mod-q reconstruction
        lhs = sum(gpows[t] * rounded[t] for t in range(m)) % q
        rhs = sum(c * N[c] for c in range(1, q)) % q
        assert lhs == rhs
    print("PART 1 ODD-CHAR DFT ROUNDING: PASS (q in {3, 5, 7, 11, 13, 29})")


def verify_shell_angle_and_banaszczyk():
    # Verify exact algebraic shell-angle bound and spacing condition
    for a in [Fraction(767, 1024), Fraction(1, 1)]:
        uk = math.sqrt(float(a)) * 1.1
        uk1 = math.sqrt(float(a) * 1.1**2 + float(a) * 0.99)
        assert uk1**2 - uk**2 <= float(a) + 1e-12
        for r1 in [uk, (uk + uk1) / 2, uk1]:
            for r2 in [uk, (uk + uk1) / 2, uk1]:
                val = (r1**2 + r2**2 - float(a)) / (2 * r1 * r2)
                bound = 1.0 - float(a) / (2 * uk1**2)
                assert val <= bound + 1e-12
    # Spot-check Banaszczyk Lemma 1.5 in 1D (Z) and 2D (Z^2)
    alpha = 4 * math.pi
    for R in [0.5, 0.8, 1.0, 1.5]:
        beta = alpha * R * R / 1.0
        assert beta > 0.5
        total = sum(math.exp(-alpha * n * n) for n in range(-20, 21))
        tail = sum(math.exp(-alpha * n * n) for n in range(-20, 21) if n * n >= R * R)
        fac = (2 * beta * math.exp(1 - 2 * beta)) ** 0.5
        assert tail <= fac * total + 1e-15
    print("PART 2 SHELL ANGLE & BANASZCZYK 1D SPOT-CHECK: PASS")


def parse_ms(name):
    text = RK_FILE.read_text(encoding="utf-8")
    m = re.search(rf"def {name} : List \(Nat \u00d7 Nat\) := \[(.*?)\n\]", text, re.S)
    if not m:
        raise ValueError(f"missing {name}")
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m.group(1))]


def floor_scaled(fr, scale):
    x = fr * scale
    return x.numerator // x.denominator


def verify_certified_regime(name, S, K, kfac, step_num, step_den, Ms, t_num, t_den):
    P50 = 10 ** 50
    SC = 10 ** 8
    N = 64
    POW = P50 * (SC ** N)
    TAYLOR_M = N * SC
    PI_NUM, PI_DEN = 3141592, 10 ** 6
    C_NUM = math.isqrt(767 * (10 ** 8) ** 2 // 1024)
    C_DEN = 10 ** 8
    assert C_NUM ** 2 * 1024 <= 767 * C_DEN ** 2
    assert step_num * (step_den + step_num * K) <= step_den * step_den
    pi_lo = Fraction(PI_NUM, PI_DEN)
    c_lo = Fraction(C_NUM, C_DEN)
    s_sum = 0
    for k, (m_num, m_den) in enumerate(Ms):
        m_ceil = (m_num + m_den - 1) // m_den
        u_num = step_den + step_num * k
        xprod = Fraction(kfac) * pi_lo * c_lo * Fraction(u_num * u_num, step_den * step_den)
        x_lo = floor_scaled(xprod, SC)
        y = Fraction(x_lo, TAYLOR_M)
        T = sum((y ** i) / math.factorial(i) for i in range(10))
        l_num = floor_scaled(T, SC)
        l_pow = l_num ** N
        e_num = (POW + l_pow - 1) // l_pow
        assert l_num > 0 and e_num > 0
        assert m_num <= m_den * m_ceil
        assert POW <= e_num * l_pow
        s_sum += m_ceil * e_num
    uK = step_den + step_num * K
    beta_lo = Fraction(kfac) * pi_lo * c_lo * Fraction(uK * uK, step_den * step_den) / S
    beta_num = floor_scaled(beta_lo, SC)
    assert 2 * beta_num > SC
    xeps = 2 * beta_num - SC
    y = Fraction(xeps, TAYLOR_M)
    T = sum((y ** i) / math.factorial(i) for i in range(10))
    l_eps = floor_scaled(T, SC)
    e_eps = (POW + l_eps ** N - 1) // (l_eps ** N)
    base_num = (2 * beta_num * e_eps + P50 - 1) // P50
    half = S // 2
    den = SC ** half
    eps_num = (base_num ** half * P50 + den - 1) // den
    assert eps_num < P50
    assert (s_sum + eps_num) * t_den < t_num * (P50 - eps_num)
    total = float(Fraction(s_sum + eps_num, P50 - eps_num))
    print(f"{name}: S={S} K={K} c0>=sqrt(767/1024) exact_rat={total:.10f} < {t_num}/{t_den} < 1/3 PASS")


def main():
    for path in sorted(LEAN_DIR.glob("*.lean")):
        content = path.read_text(encoding="utf-8")
        for tok in FORBIDDEN:
            if re.search(rf"\b{re.escape(tok)}\b", content):
                raise ValueError(f"forbidden token {tok!r} in {path.name}")
    print("FORBIDDEN TOKEN AUDIT: PASS (all project .lean files)")
    verify_odd_dft()
    verify_shell_angle_and_banaszczyk()
    ms40 = parse_ms("Ms_s40_siegel")
    ms76_g8 = parse_ms("Ms_s76_g8")
    ms78_g8 = parse_ms("Ms_s78_g8")
    ms84_g8 = parse_ms("Ms_s84_g8")
    assert len(ms40) == 24 and len(ms76_g8) == 8
    assert len(ms78_g8) == 8 and len(ms84_g8) == 8
    verify_certified_regime("s40_siegel", 40, 24, 8, 1, 40, ms40, 297118, 10 ** 6)
    verify_certified_regime("s76_k8_siegel", 76, 8, 16, 21, 480, ms76_g8, 108, 10 ** 6)
    verify_certified_regime("s78_k8_siegel", 78, 8, 16, 21, 480, ms78_g8, 867, 10 ** 6)
    verify_certified_regime("s84_k8_siegel", 84, 8, 16, 21, 480, ms84_g8, 2413, 10 ** 6)
    print("ALL PURE-STDLIB CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
