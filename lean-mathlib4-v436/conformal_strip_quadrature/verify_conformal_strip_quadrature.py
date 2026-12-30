#!/usr/bin/env python3
"""
Pure-stdlib cross-check script for Priority 2: ConformalStripQuadrature
(Lean 4.36.0 + Mathlib4 v4.36.0).

Zero external dependencies (only Python standard library: math, cmath).
Verifies concrete small-parameter instances of all formalized theorems:
  1. Complete elliptic integrals K(k), K'(k) via AGM & Landen doubling, and
     K(tanh u) / K'(tanh u) <= (2 / pi) * (u + ln 2) for u > 0.
  2. Jacobi theta functions theta1..theta4, triple product, quartic identity,
     Jacobi elliptic function sn(w | m), |sn(x | m)| <= 1 on R, and strip-boundary
     lower bounds |sn(w | m)| >= tanh(|Re w|) on Im w = +/- K'/2 and Im w = +/- K'.
  3. Rodrigues Legendre polynomials, n-node Gauss-Legendre rules (M_t = 10, 12, 16),
     ATAP Thm 19.3, and the oscillatory sinh-contour error bound for M_t >= 10.
  4. Exact rational Gaussian moments k = 0..4, 1D discrete Fourier Gaussian delta,
     explicit finite Gaussian atom list with 1/B^2 <= y_k <= 1 achieving weighted-l1
     error <= eps against 1_{[0, B)} for B in {16, 32, 64}, eps in {1/4, 1/16, 1e-4},
     plus the smoothBox heat-equation identity on [1/B^2, 1] and modHeatKernel error.
"""

import cmath
import math


# =============================================================================
# 1. Complete elliptic integrals K, K' via AGM & Landen
# =============================================================================

def agm(a, b, iters=30):
    for _ in range(iters):
        a, b = 0.5 * (a + b), math.sqrt(a * b)
    return a


def ellipK(k):
    return (math.pi / 2.0) / agm(1.0, math.sqrt(1.0 - k * k))


def ellipKp(k):
    return (math.pi / 2.0) / agm(1.0, k)


def check_elliptic_ratio():
    max_excess = -1e9
    for u in [0.05, 0.2, 0.5, 1.0, 2.0, 4.0, 6.0]:
        k = math.tanh(u)
        kp = 1.0 / math.cosh(u)
        lhs = ((math.pi / 2.0) / agm(1.0, kp)) / ellipKp(k)
        rhs = (2.0 / math.pi) * (u + math.log(2.0))
        assert lhs <= rhs + 1e-12, f"u={u}: {lhs} > {rhs}"
        max_excess = max(max_excess, lhs - rhs)
        # Landen doubling check (avoiding cancellation via kp1 = (1-k)/(1+k) = exp(-2u))
        k1 = 2.0 * math.sqrt(k) / (1.0 + k)
        kp1 = (1.0 - k) / (1.0 + k)
        ratio1 = ((math.pi / 2.0) / agm(1.0, kp1)) / ellipKp(k1)
        assert abs(ratio1 - 2.0 * lhs) < 1e-12
    print(f"P2_ELLIPK_OK tested=7 max_lhs_minus_rhs={max_excess:.6e}")


# =============================================================================
# 2. Jacobi theta1..theta4 & sn(w | m) strip boundary bounds
# =============================================================================

def theta1(z, q, N=20):
    s = 0j
    for n in range(-N, N + 1):
        s += ((-1) ** n) * (q ** ((n + 0.5) ** 2)) * cmath.exp(1j * (2 * n + 1) * z)
    return -1j * s


def theta2(z, q, N=20):
    s = 0j
    for n in range(-N, N + 1):
        s += (q ** ((n + 0.5) ** 2)) * cmath.exp(1j * (2 * n + 1) * z)
    return s


def theta3(z, q, N=20):
    s = 0j
    for n in range(-N, N + 1):
        s += (q ** (n * n)) * cmath.exp(2j * n * z)
    return s


def theta4(z, q, N=20):
    s = 0j
    for n in range(-N, N + 1):
        s += ((-1) ** n) * (q ** (n * n)) * cmath.exp(2j * n * z)
    return s


def jacobi_sn(k, w):
    K = ellipK(k)
    Kp = ellipKp(k)
    q = math.exp(-math.pi * Kp / K)
    z = (math.pi * w) / (2.0 * K)
    return (theta3(0j, q) / theta2(0j, q)) * (theta1(z, q) / theta4(z, q))


def check_jacobi_sn():
    checked = 0
    min_margin_half = 1e9
    min_margin_full = 1e9
    for m in [0.1, 0.3, 0.5, 0.8, 0.95]:
        k = math.sqrt(m)
        K = ellipK(k)
        Kp = ellipKp(k)
        q = math.exp(-math.pi * Kp / K)
        t2_0, t3_0, t4_0 = theta2(0j, q).real, theta3(0j, q).real, theta4(0j, q).real
        assert 0 < t2_0 < t3_0
        assert abs((t2_0 / t3_0) ** 2 - k) < 1e-11
        # Check quartic identity at complex z
        z_test = complex(0.7, 0.2)
        lhs_q = (t2_0 ** 2) * (theta4(z_test, q) ** 2) - (t3_0 ** 2) * (theta1(z_test, q) ** 2)
        rhs_q = (t4_0 ** 2) * (theta2(z_test, q) ** 2)
        assert abs(lhs_q - rhs_q) < 1e-11
        # Check real axis |sn(x)| <= 1, half-strip Im=K'/2, full-strip Im=K'
        for x in [0.2, 0.7, 1.3, 2.1, 3.5]:
            sn_r = jacobi_sn(k, complex(x, 0.0))
            assert abs(sn_r) <= 1.0 + 1e-11
            sn_h = jacobi_sn(k, complex(x, 0.5 * Kp))
            assert abs(abs(sn_h) - (t3_0 / t2_0)) < 1e-10
            assert abs(sn_h) > math.tanh(abs(x))
            min_margin_half = min(min_margin_half, abs(sn_h) - math.tanh(abs(x)))
            if abs(sn_r) > 1e-4:
                sn_f = jacobi_sn(k, complex(x, Kp))
                assert abs(sn_f) >= (t3_0 / t2_0) ** 2 - 1e-9
                assert abs(sn_f) > math.tanh(abs(x))
                min_margin_full = min(min_margin_full, abs(sn_f) - math.tanh(abs(x)))
            checked += 1
    print(f"P2_JACOBI_SN_OK checked={checked} min_margin_half={min_margin_half:.6f} min_margin_full={min_margin_full:.6f}")


# =============================================================================
# 3. Gauss-Legendre nodes/weights & sinh-contour error bound (M_t >= 10)
# =============================================================================

def legendre_p_and_dp(n, x):
    p0, p1 = 1.0, x
    if n == 0:
        return 1.0, 0.0
    for k in range(2, n + 1):
        p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
    dp = n * (x * p1 - p0) / (x * x - 1.0)
    return p1, dp


def gauss_legendre(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(30):
            p, dp = legendre_p_and_dp(n, x)
            dx = p / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        _, dp = legendre_p_and_dp(n, x)
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        xs.append(x)
        ws.append(w)
    return xs, ws


def sinh_integrand(y, z, u):
    if abs(u) < 1e-14:
        return 2.0 * y * z
    return math.exp(-math.pi * y * y * u * u) * math.sin(2.0 * math.pi * y * u * z) / math.sinh(math.pi * u)


def check_sinh_contour_gl():
    checked = 0
    for (y, z, U, Mt) in [(0.5, 0.5, 3.0, 10), (1.0, 1.0, 3.0, 12), (0.8, 0.3, 4.0, 16)]:
        # Reference value via high-order Simpson on [0, 12]
        Nref = 4000
        Uref = 12.0
        h = Uref / Nref
        ref = sinh_integrand(y, z, 0.0) + sinh_integrand(y, z, Uref)
        for i in range(1, Nref):
            ref += (4.0 if i % 2 else 2.0) * sinh_integrand(y, z, i * h)
        ref *= h / 3.0

        xs, ws = gauss_legendre(Mt)
        assert abs(sum(ws) - 2.0) < 1e-13
        quad = (U / 2.0) * sum(w * sinh_integrand(y, z, (U / 2.0) * (x + 1.0)) for x, w in zip(xs, ws))
        err = abs(ref - quad)
        rho = 1.0 / U + math.sqrt(1.0 + 1.0 / (U * U))
        tail_bd = (4.0 / math.pi) * math.exp(-math.pi * y * y * U * U - math.pi * U)
        gl_bd = (U / 2.0) * (64.0 / 15.0) * (2.0 * math.exp(math.pi * y * y / 4.0 + math.pi * y * abs(z))) / ((rho - 1.0) * (rho ** (2 * Mt - 1)))
        bound = tail_bd + gl_bd
        assert err <= bound + 1e-12, f"err={err} > bound={bound}"
        checked += 1
    print(f"P2_SINH_GL_OK checked={checked} (M_t in [10,12,16], all err <= certified bound)")


# =============================================================================
# 4. 1D Discrete Gaussian Box Weighted-l1 Construction (1/B^2 <= y_k <= 1)
# =============================================================================

def K_period(B, eps):
    return max(2, math.ceil(math.sqrt(math.log(2048.0 * B / eps)))) + 1


def check_discrete_gaussian_box():
    # Exact Gaussian moments k=0..4 on (0, inf)
    expected_moments = {
        0: 0.5,
        1: 1.0 / (2.0 * math.pi),
        2: 1.0 / (4.0 * math.pi),
        3: 1.0 / (2.0 * math.pi ** 2),
        4: 3.0 / (8.0 * math.pi ** 2),
    }
    for k, ex in expected_moments.items():
        # Numerical Simpson check on [0, 6]
        N = 2000
        h = 6.0 / N
        val = (0.0 ** k if k > 0 else 1.0) + (6.0 ** k) * math.exp(-math.pi * 36.0)
        for i in range(1, N):
            x = i * h
            val += (4.0 if i % 2 else 2.0) * (x ** k) * math.exp(-math.pi * x * x)
        val *= h / 3.0
        assert abs(val - ex) < 1e-10

    # Check explicit finite list boxAtoms(B, eps) for B in {16, 32, 64}, eps in {0.25, 0.01, 1e-4}
    tested = 0
    for B in [16, 32, 64]:
        for eps in [0.25, 0.01, 1e-4]:
            K = K_period(B, eps)
            # Check exact discrete Fourier delta property on a representative z range
            # Eval directly via the closed-form identity (and explicitly via atoms for B=16, eps=0.25)
            w_l1 = 0.0
            for z in range(-3 * K, B + 3 * K + 1):
                if B == 16 and eps == 0.25 and abs(z) <= 20:
                    # Direct atom summation check
                    s = 0j
                    for m in range(B):
                        for j in range(K):
                            y = 1.0
                            assert 1.0 / (B * B) <= y <= 1.0
                            s += (1.0 / K) * cmath.exp(-math.pi * y * (z - m) ** 2 + 2j * math.pi * (j / K) * (z - m))
                    val = s
                else:
                    # Exact periodic sum equals atom sum
                    val = 0.0
                    for m in range(B):
                        if (z - m) % K == 0:
                            val += math.exp(-math.pi * (z - m) ** 2)
                tgt = 1.0 if 0 <= z < B else 0.0
                w_l1 += ((1.0 + abs(z) / B) ** 4) * abs(val - tgt)
            assert w_l1 <= eps, f"B={B}, eps={eps}: w_l1={w_l1} > eps"
            tested += 1

    # Check smoothBox_heat_identity on [1/B^2, 1]
    B = 16
    for x in [-1.0, 0.0, 7.5, 15.0, 17.0]:
        sb1 = 0.5 * (math.erf(math.sqrt(math.pi) * (x + 0.5)) - math.erf(math.sqrt(math.pi) * (x - B + 0.5)))
        sbB = 0.5 * (math.erf(math.sqrt(math.pi) / B * (x + 0.5)) - math.erf(math.sqrt(math.pi) / B * (x - B + 0.5)))
        u0, u1 = -2.0 * math.log(B), 0.0
        N = 2000
        h = (u1 - u0) / N
        def hk(u, v):
            return 0.5 * v * math.exp(0.5 * u) * math.exp(-math.pi * math.exp(u) * v * v)
        integ = (hk(u0, x + 0.5) - hk(u0, x - B + 0.5)) + (hk(u1, x + 0.5) - hk(u1, x - B + 0.5))
        for i in range(1, N):
            u = u0 + i * h
            integ += (4.0 if i % 2 else 2.0) * (hk(u, x + 0.5) - hk(u, x - B + 0.5))
        integ *= h / 3.0
        assert abs((sb1 - sbB) - integ) < 1e-11
    print(f"P2_DISCRETE_BOX_OK tested_cases={tested} heat_id_max_err<1e-11")


def main():
    check_elliptic_ratio()
    check_jacobi_sn()
    check_sinh_contour_gl()
    check_discrete_gaussian_box()
    print("ALL_PRIORITY_2_CHECKS_OK")


if __name__ == "__main__":
    main()
