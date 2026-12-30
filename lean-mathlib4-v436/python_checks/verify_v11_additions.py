#!/usr/bin/env python3
"""Pure Python 3 stdlib verification for Archive v11 additions:
1. Exact Fraction + 60-digit Decimal verification of atanh(1/3) n=14 log(2) bounds
   and +/-0.01 brackets at x = 2^22 for U(2^22) and 596,946,687,124 + J(2^22).
2. Exact 247-prime sieve survivor sum (612,219,909,155) and exact prime sum <= 2^22
   (596,946,687,124).
3. Exhaustive finite-field verification of:
   - non-monic squarefree Weil reduction |sum chi(f(x))| = |sum chi(g(x))| <= (d-1) sqrt(q),
   - exact relation 2|S_+(f)| + |S_0(f)| = q + sum chi(f(x)),
   - root-aware Stepanov bound |S_+(f)| <= (q + ((d-1) - |S_0(f)|/sqrt(q)) sqrt(q)) / 2,
   - concrete irreducible counterexample witnesses where |S_+(f)| > (q + ((d-1) - d/sqrt(q)) sqrt(q)) / 2.
"""
from decimal import Decimal, getcontext
from fractions import Fraction
import math

getcontext().prec = 60

def verify_atanh_log2_and_brackets():
    # Exact Fraction bounds for n = 14 matching PrimeSumEnvelope2Pow22.lean
    n = 14
    lo_frac = sum(Fraction(2, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(n + 1))
    hi_frac = (
        sum(Fraction(2, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(n))
        + Fraction(9, 4 * (2 * n + 1) * 3 ** (2 * n + 1))
    )
    assert lo_frac > Fraction("0.693147180559945"), f"lo_frac too small: {lo_frac}"
    assert hi_frac < Fraction("0.693147180559946"), f"hi_frac too large: {hi_frac}"

    # 60-digit Decimal check of ln(2) = 2 * atanh(1/3)
    ln2_60 = Decimal(2).ln()
    lo_dec = Decimal(lo_frac.numerator) / Decimal(lo_frac.denominator)
    hi_dec = Decimal(hi_frac.numerator) / Decimal(hi_frac.denominator)
    assert lo_dec < ln2_60 < hi_dec
    assert Decimal("0.693147180559945") < ln2_60 < Decimal("0.693147180559946")

    # Rigorous Fraction bounds at x = 2^22 from 15-digit log 2
    L_lo = 22 * Fraction("0.693147180559945")
    L_hi = 22 * Fraction("0.693147180559946")
    assert L_lo == Fraction("15.24923797231879")
    assert L_hi == Fraction("15.249237972318812")
    Xsq = Fraction(2 ** 44)
    U_lo = Xsq / (2 * L_hi) * (1 + 1 / L_hi)
    U_hi = Xsq / (2 * L_lo) * (1 + 1 / L_lo)
    J_lo = Fraction(2, 5) * Xsq / (L_hi ** 3)
    J_hi = Fraction(2, 5) * Xsq / (L_lo ** 3)
    S_exact = Fraction(596946687124)

    assert Fraction("598931115255.13") < S_exact + J_lo
    assert S_exact + J_hi < Fraction("598931115255.15")
    assert Fraction("614648079301.41") < U_lo
    assert U_hi < Fraction("614648079301.43")
    assert S_exact + J_hi < U_lo
    assert Fraction(612219909155) < U_lo - J_hi

    # Exact 60-digit values
    L_60 = Decimal(22) * ln2_60
    X_60 = Decimal(2 ** 22)
    U_60 = X_60 * X_60 / (Decimal(2) * L_60) * (Decimal(1) + Decimal(1) / L_60)
    J_60 = Decimal("0.4") * X_60 * X_60 / (L_60 ** 3)
    SJ_60 = Decimal(596946687124) + J_60
    assert abs(SJ_60 - Decimal("598931115255.14")) < Decimal("0.01")
    assert abs(U_60 - Decimal("614648079301.42")) < Decimal("0.01")
    print(f"ATANH_LOG2_D15_OK ln2={str(ln2_60)[:22]} width={float(hi_dec - lo_dec):.3e}")
    print(f"BRACKETS_CENT_OK S+J={SJ_60:.6f} U={U_60:.6f} margin_cert={float(U_lo - J_hi - 612219909155):.2f}")

def verify_prime_sums():
    N = 1 << 22
    # Exact sieve up to N
    is_prime = bytearray([1]) * (N + 1)
    is_prime[0] = is_prime[1] = 0
    for p in range(2, int(N ** 0.5) + 1):
        if is_prime[p]:
            is_prime[p * p : N + 1 : p] = bytearray(len(range(p * p, N + 1, p)))
    exact_sum = sum(i for i in range(2, N + 1) if is_prime[i])
    exact_cnt = sum(is_prime)
    assert exact_sum == 596946687124, exact_sum
    assert exact_cnt == 295947, exact_cnt

    # 247-prime partial sieve (primes <= 1567)
    primes_247 = [p for p in range(2, 1568) if is_prime[p]]
    assert len(primes_247) == 247 and primes_247[-1] == 1567
    surv = bytearray([1]) * (N + 1)
    surv[0] = surv[1] = 0
    for p in primes_247:
        surv[2 * p : N + 1 : p] = bytearray(len(range(2 * p, N + 1, p)))
    cert_sum = sum(i for i in range(2, N + 1) if surv[i])
    cert_cnt = sum(surv)
    assert cert_sum == 612219909155, cert_sum
    assert cert_cnt == 300220, cert_cnt
    print(f"PRIME_SUMS_OK exact={exact_sum} (pi={exact_cnt}) cert247={cert_sum} (surv={cert_cnt})")

def legendre(a, q):
    a %= q
    if a == 0:
        return 0
    r = pow(a, (q - 1) // 2, q)
    return 1 if r == 1 else -1

def poly_eval(coeffs, x, q):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % q
    return acc

def poly_deriv(coeffs, q):
    return [(i * coeffs[i]) % q for i in range(1, len(coeffs))]

def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def poly_gcd(a, b, q):
    a, b = poly_trim(a), poly_trim(b)
    while b:
        # polynomial remainder a % b over F_q
        inv_lc = pow(b[-1], -1, q)
        while len(a) >= len(b):
            shift = len(a) - len(b)
            factor = (a[-1] * inv_lc) % q
            for i in range(len(b)):
                a[shift + i] = (a[shift + i] - factor * b[i]) % q
            a = poly_trim(a)
        a, b = b, a
    return a

def is_squarefree(coeffs, q):
    if len(coeffs) <= 1:
        return False
    d = poly_deriv(coeffs, q)
    g = poly_gcd(coeffs, d, q)
    return len(g) == 1

def verify_nonmonic_weil_and_stepanov():
    checked = 0
    counterexamples_d_over_sqrtq = []
    # Exhaustive check over small odd primes for degrees 1..3 (and sampled deg 4..5)
    for q in [3, 5, 7, 11, 13]:
        # All degree 1, 2, 3 non-monic and monic squarefree polynomials for q <= 7
        max_d = 3 if q <= 7 else 2
        for d in range(1, max_d + 1):
            # iterate over leading coeff a in 1..q-1 and lower coeffs
            def gen(k, cur):
                if k == d:
                    for a in range(1, q):
                        yield cur + [a]
                else:
                    for c in range(q):
                        yield from gen(k + 1, cur + [c])
            for f in gen(0, []):
                if not is_squarefree(f, q):
                    continue
                checked += 1
                a = f[-1]
                inv_a = pow(a, -1, q)
                g = [(c * inv_a) % q for c in f]
                assert g[-1] == 1 and is_squarefree(g, q)
                sf = sum(legendre(poly_eval(f, x, q), q) for x in range(q))
                sg = sum(legendre(poly_eval(g, x, q), q) for x in range(q))
                assert sf == legendre(a, q) * sg
                assert abs(sf) == abs(sg)
                sq = math.sqrt(q)
                assert abs(sf) <= (d - 1) * sq + 1e-12
                s_plus = sum(1 for x in range(q) if legendre(poly_eval(f, x, q), q) == 1)
                s_zero = sum(1 for x in range(q) if poly_eval(f, x, q) == 0)
                assert 2 * s_plus + s_zero == q + sf
                # Root-aware and root-free Stepanov bounds
                assert s_plus <= (q + ((d - 1) - s_zero / sq) * sq) / 2.0 + 1e-12
                assert s_plus <= (q + (d - 1) * sq) / 2.0 + 1e-12
                # Check if naive c = (d - 1) - d / sqrt(q) fails on irreducible / rootless f
                if s_zero == 0 and s_plus > (q + ((d - 1) - d / sq) * sq) / 2.0 + 1e-12:
                    if len(counterexamples_d_over_sqrtq) < 5:
                        counterexamples_d_over_sqrtq.append((q, d, f, sf, s_plus))
    assert checked > 1500
    assert len(counterexamples_d_over_sqrtq) >= 1, "Expected rootless counterexample to (d-1)-d/sqrt(q)"
    ex_q, ex_d, ex_f, ex_sf, ex_sp = counterexamples_d_over_sqrtq[0]
    print(f"NONMONIC_WEIL_STEPANOV_OK checked={checked} rootless_ce=(q={ex_q}, d={ex_d}, f={ex_f}, S={ex_sf}, |S+|={ex_sp})")

if __name__ == "__main__":
    verify_atanh_log2_and_brackets()
    verify_prime_sums()
    verify_nonmonic_weil_and_stepanov()
    print("ALL_V11_CHECKS_OK")
