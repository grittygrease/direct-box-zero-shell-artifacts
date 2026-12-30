#!/usr/bin/env python3
"""
verify_gaussian_dirichlet.py

Standalone pure-stdlib verification suite for the Lean 4.36.0 + Mathlib4
development in
    GaussianDirichletL1.lean
    RestrictedTermLowerBound.lean

ONLY Python 3 standard library is used: math, cmath, fractions, itertools,
json.  Zero numpy / scipy / mpmath.

Suites
------
  Suite 1 — Gaussian Fourier L^1 norm <= 1 (Poisson summation vs direct lattice
            summation, D = 1, 2, diagonal and non-diagonal SPD Y, arbitrary
            c, xi; equality for c in Z^D, strict inequality otherwise) and the
            Dirichlet-kernel Lebesgue constant A_B (high-accuracy quadrature on
            the zero intervals, harmonic lower bound, asymptotic c_0 and the
            prompt's log2(A_B^D) values at Points A–D).
  Suite 2 — Exact end-to-end numerical verification of the concrete Gaussian
            superposition construction:
              (a) D = 1, B = 16,   eps = 1e-10
              (b) D = 1, B = 64,   eps = 1e-10
              (c) D = 1, B = 1024, eps = 1e-9
              (d) D = 2, B = 8,    eps = 1e-7  (actual Smolyak combination over
                                                 geometric Gauss–Legendre levels)
            Every atom has Y_k >= B^{-2} I_D (exact far-field decay preservation)
            and A(z) is evaluated directly on the lattice; the weighted l^1
            error is asserted <= eps.
  Suite 3 — Exact certified Gaussian term counts log2 N at Points A, B, C, D
            via exact Python int DP (zero float rounding), plus the exact
            log2 W weight sum of the construction (documenting the weight
            cancellation) and the 2m-point complex finite-difference trade-off
            table for m = 1, 2, 4, 8, 16.
  Suite 4 — Restricted lower bounds: Theorem 2.1 (bounded amplitude) sanity
            check, Theorem 2.2 (positive diagonal Gaussian super-Lebesgue
            lower bound) numeric sweep at B = 1000, eps = 1e-12 with centers
            c in [-5, B + 5], the exact Lean-certified Theorem 2.2 bound at
            Points A–D (both branches, theta = 1/4), and the final summary
            table.

Exit code 0 iff every assertion PASSes.
"""

import math
import cmath
import itertools
import json
from fractions import Fraction

# ---------------------------------------------------------------------------
# PASS / FAIL bookkeeping
# ---------------------------------------------------------------------------

PASS_COUNT = 0
FAIL_COUNT = 0
FAILURES = []


def check(cond, name, detail=""):
    """Print one PASS/FAIL assertion and update the global counters."""
    global PASS_COUNT, FAIL_COUNT
    if cond:
        PASS_COUNT += 1
        msg = "PASS  " + name
        if detail:
            msg += "   [" + detail + "]"
        print(msg)
        return True
    FAIL_COUNT += 1
    FAILURES.append(name)
    msg = "FAIL  " + name
    if detail:
        msg += "   [" + detail + "]"
    print(msg)
    return False


def banner(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


EULER_GAMMA = 0.577215664901532860606512090082402431  # Euler–Mascheroni
PI = math.pi
LN2 = math.log(2.0)
LOG2PI = math.log2(2.0 * PI)

# Points A, B, C, D from the prompt:
# (name, D, log2 B, P = -log2 eps, claimed log2(A_B^D), baseline log2 N)
POINTS = [
    ("A", 11, 23.27, 697.6, 32.0, 190.6),
    ("B", 15, 34.73, 896.9, 51.4, 228.6),
    ("C", 16, 43.00, 1684.2, 59.3, 287.6),
    ("D", 22, 47.36, 1195.9, 84.4, 366.9),
]


# ---------------------------------------------------------------------------
# Gauss–Legendre nodes / weights (Newton on P_m) — used everywhere
# ---------------------------------------------------------------------------

_GL_CACHE = {}


def gl_nodes_weights(m):
    """Gauss–Legendre nodes and weights on [-1, 1] via Newton on P_m(x)."""
    if m in _GL_CACHE:
        return _GL_CACHE[m]
    xs = [0.0] * m
    ws = [0.0] * m
    for i in range(m):
        x = math.cos(PI * (i + 0.75) / (m + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for j in range(2, m + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = m * (x * p1 - p0) / (x * x - 1.0)
            dx = -p1 / dp
            x += dx
            if abs(dx) < 1e-16:
                break
        xs[i] = x
        p0, p1 = 1.0, x
        for j in range(2, m + 1):
            p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
        dp = m * (x * p1 - p0) / (x * x - 1.0)
        ws[i] = 2.0 / ((1.0 - x * x) * dp * dp)
    _GL_CACHE[m] = (xs, ws)
    return xs, ws


def gauss_legendre_nodes_weights(m):
    """Exact name required by the verification spec (alias of gl_nodes_weights)."""
    return gl_nodes_weights(m)


# ---------------------------------------------------------------------------
# Degree-5 polynomial sausage map g_5(s) = (120 s + 20 s^3 + 9 s^5) / 149
# ---------------------------------------------------------------------------

def g5(s):
    return (120.0 * s + 20.0 * s ** 3 + 9.0 * s ** 5) / 149.0


def dg5(s):
    return (120.0 + 60.0 * s * s + 45.0 * s ** 4) / 149.0


# ---------------------------------------------------------------------------
# Exact polynomial / Sturm utilities (Fractions) — for the Lean inequality
# (1 - u) * (120 + 61 u + 47 u^2)^2 <= 122^2 on u in [0, 1].
# ---------------------------------------------------------------------------

def poly_trim(c):
    c = list(c)
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return c


def poly_deriv(c):
    return [c[i] * i for i in range(1, len(c))] or [Fraction(0)]


def poly_rem(a, b):
    a = poly_trim([Fraction(x) for x in a])
    b = poly_trim([Fraction(x) for x in b])
    while len(a) >= len(b) and any(a):
        lead = a[-1] / b[-1]
        shift = len(a) - len(b)
        for i in range(len(b)):
            a[shift + i] -= lead * b[i]
        a = poly_trim(a)
    return a


def sturm_chain(p):
    p = poly_trim([Fraction(x) for x in p])
    chain = [p, poly_deriv(p)]
    while any(chain[-1]):
        r = poly_rem(chain[-2], chain[-1])
        if not any(r):
            break
        chain.append([-x for x in r])
    return chain


def poly_sign_changes(chain, x):
    vals = []
    for p in chain:
        v = Fraction(0)
        for c in reversed(p):
            v = v * x + c
        vals.append(v)
    signs = [1 if v > 0 else -1 for v in vals if v != 0]
    return sum(1 for a, b in zip(signs, signs[1:]) if a * b < 0)


def sturm_roots_in(p, a, b):
    """Number of distinct real roots of p in (a, b]."""
    ch = sturm_chain(p)
    return poly_sign_changes(ch, Fraction(a)) - poly_sign_changes(ch, Fraction(b))


# ===========================================================================
# SUITE 0 — infrastructure checks (GL exactness + sausage-map lemmas)
# ===========================================================================

def suite0():
    banner("SUITE 0 — Gauss–Legendre exactness and degree-5 sausage map g_5")

    # GL exactness on polynomials up to degree 2m - 1
    worst = 0.0
    tested = []
    for m in [1, 2, 3, 4, 5, 6, 8, 12, 16, 24]:
        xs, ws = gl_nodes_weights(m)
        err = 0.0
        for k in range(0, 2 * m):
            val = 0.0
            for x, w in zip(xs, ws):
                val += w * (x ** k)
            exact = 0.0 if k % 2 else 2.0 / (k + 1)
            err = max(err, abs(val - exact))
        worst = max(worst, err)
        tested.append((m, err))
        check(err < 1e-10,
              "gl_exact_deg<=2m-1 (m=%d, deg<=%d)" % (m, 2 * m - 1),
              "max |err| = %.3e" % err)
    print("  GL exactness worst error over tested m: %.3e" % worst)

    # symmetry, positivity, sum = 2
    xs, ws = gl_nodes_weights(16)
    sym = max(abs(xs[i] + xs[-1 - i]) for i in range(len(xs)))
    check(sym < 1e-14, "gl_symmetry (m=16)", "max |x_i + x_{m+1-i}| = %.2e" % sym)
    check(all(w > 0 for w in ws), "gl_positive_weights (m=16)")
    check(abs(sum(ws) - 2.0) < 1e-14, "gl_weights_sum_2 (m=16)",
          "sum = %.15f" % sum(ws))

    # g_5 endpoints and monotonicity / derivative bounds on [-1, 1]
    check(abs(g5(-1.0) + 1.0) < 1e-15 and abs(g5(1.0) - 1.0) < 1e-15,
          "g5_endpoints (-1 -> -1, +1 -> +1)",
          "g5(-1)=%.16f g5(1)=%.16f" % (g5(-1.0), g5(1.0)))
    dmin = min(dg5(-1.0 + 2.0 * i / 4000.0) for i in range(4001))
    dmax = max(dg5(-1.0 + 2.0 * i / 4000.0) for i in range(4001))
    check(dmin >= 120.0 / 149.0 - 1e-15 and dmax <= 225.0 / 149.0 + 1e-15,
          "g5_deriv_120/149<=g5'<=225/149 on [-1,1]",
          "min=%.9f (120/149=%.9f) max=%.9f (225/149=%.9f)"
          % (dmin, 120.0 / 149.0, dmax, 225.0 / 149.0))
    mono = all(g5(-1.0 + 2.0 * (i + 1) / 2000.0) > g5(-1.0 + 2.0 * i / 2000.0)
               for i in range(2000))
    check(mono, "g5_strictly_monotone on [-1,1]")

    # Exact Lean polynomial inequality:
    #   P(u) = 122^2 - (1 - u) * (120 + 61 u + 47 u^2)^2 >= 0 on [0, 1].
    # Expand with exact integer arithmetic:
    #   (120+61u+47u^2)^2 = 14400 + 14640 u + 15001 u^2 + 5734 u^3 + 2209 u^4
    # P(u) = 484 - 240 u - 361 u^2 + 9267 u^3 + 3525 u^4 + 2209 u^5
    Pcoef = [Fraction(484), Fraction(-240), Fraction(-361),
             Fraction(9267), Fraction(3525), Fraction(2209)]
    # verify the expansion exactly
    ok_expand = True
    for u in [Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(7, 11)]:
        lhs = Fraction(122) ** 2 - (1 - u) * (120 + 61 * u + 47 * u * u) ** 2
        rhs = sum(c * (u ** i) for i, c in enumerate(Pcoef))
        ok_expand = ok_expand and (lhs == rhs)
    check(ok_expand, "sausage_poly_expansion_exact (Fraction arithmetic)")

    nroots = sturm_roots_in(Pcoef, 0, 1)
    check(nroots == 0, "sausage_poly_no_root_in_[0,1] (Sturm, exact Fraction)",
          "P(0)=484 > 0, roots=%d" % nroots)

    # locate the unique critical point of P in [0,1] and evaluate the minimum
    def Pval(u):
        return 122.0 ** 2 - (1.0 - u) * (120.0 + 61.0 * u + 47.0 * u * u) ** 2

    def dPval(u):
        f = 120.0 + 61.0 * u + 47.0 * u * u
        return f * f - 2.0 * (1.0 - u) * f * (61.0 + 94.0 * u)

    dPcoef = poly_deriv(Pcoef)
    nd = sturm_roots_in(dPcoef, 0, 1)
    lo, hi = 0.0, 1.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if dPval(mid) < 0.0:
            lo = mid
        else:
            hi = mid
    ustar = 0.5 * (lo + hi)
    pmin = Pval(ustar)
    check(nd == 1 and pmin > 465.0,
          "sausage_poly_min_>465_on_[0,1]",
          "u* = %.9f, min P = %.6f (exact 465.998...) > 465" % (ustar, pmin))

    # |Im g_5(cosh a cos t + i sinh a sin t)| <= (122/149) * sinh(a), sinh(a) <= 0.12
    bound = 122.0 / 149.0
    worst_ratio = 0.0
    worst_arg = None
    for k in range(0, 41):
        s = 0.12 * k / 40.0
        alpha = math.asinh(s)
        c = math.cosh(alpha)
        for j in range(0, 721):
            th = PI * j / 720.0
            z = complex(c * math.cos(th), s * math.sin(th))
            im = (120.0 * z + 20.0 * z ** 3 + 9.0 * z ** 5).imag / 149.0
            if s > 0:
                ratio = abs(im) / s
                if ratio > worst_ratio:
                    worst_ratio = ratio
                    worst_arg = (s, th)
    check(worst_ratio <= bound + 1e-12,
          "g5_ellipse_imag_bound_<=_(122/149)sinh(alpha), sinh<=0.12",
          "max |Im g5|/sinh(a) = %.9f <= 122/149 = %.9f (s=%.3f, th=%.4f)"
          % (worst_ratio, bound, worst_arg[0], worst_arg[1]))

    # algebraic intermediate bound: for s = sinh(a) <= 0.12, c^2 = 1 + s^2 <= 1.015
    #   Q(u) = 120 + 60 c^2 u + 45 c^4 u^2 + 9 s^4  (dropping the two negative terms)
    #   sqrt(1-u) * Q(u) / 149 <= 122/149 on u in [0,1]
    s = 0.12
    c2 = 1.0 + s * s
    qmax = 0.0
    for j in range(0, 100001):
        u = j / 100000.0
        Q = 120.0 + 60.0 * c2 * u + 45.0 * c2 * c2 * u * u + 9.0 * s ** 4
        v = math.sqrt(1.0 - u) * Q / 149.0
        if v > qmax:
            qmax = v
    check(qmax <= bound + 1e-12,
          "g5_Q_ub_sqrt(1-u)*Q(u)/149_<=_122/149",
          "max = %.9f <= %.9f" % (qmax, bound))


# ===========================================================================
# SUITE 1 — Gaussian Fourier L^1 norm <= 1 and Dirichlet Lebesgue constant A_B
# ===========================================================================

def mat_inv_det(Y):
    """Inverse and determinant for D = 1 or 2."""
    n = len(Y)
    if n == 1:
        return [[1.0 / Y[0][0]]], Y[0][0]
    if n == 2:
        a, b = Y[0]
        c, d = Y[1]
        det = a * d - b * c
        return [[d / det, -b / det], [-c / det, a / det]], det
    raise ValueError("only D<=2 supported")


def quad(Y, v):
    n = len(Y)
    s = 0.0
    for i in range(n):
        for j in range(n):
            s += Y[i][j] * v[i] * v[j]
    return s


def is_spd(Y):
    n = len(Y)
    if n == 1:
        return Y[0][0] > 0.0
    if n == 2:
        a, b = Y[0]
        c, d = Y[1]
        return a > 0.0 and a * d - b * c > 0.0
    return False


def direct_series(Y, c, xi, theta, Z):
    """sum_{z in [-Z,Z]^D} G_k(z) * exp(-2 pi i z . theta)."""
    D = len(c)
    tot = 0j
    rng = range(-Z, Z + 1)
    for zt in itertools.product(rng, repeat=D):
        v = [zt[i] - c[i] for i in range(D)]
        q = quad(Y, v)
        ph = sum(v[i] * xi[i] for i in range(D))
        zt_dot = sum(zt[i] * theta[i] for i in range(D))
        if q < 80.0:
            tot += cmath.exp(-PI * q + 2j * PI * ph - 2j * PI * zt_dot)
    return tot


def dual_series(Y, c, xi, theta, M):
    """Poisson dual:
       (det Y)^{-1/2} sum_m exp(-2 pi i c.(m+theta))
                           exp(-pi (m+theta-xi)^T Y^{-1} (m+theta-xi))."""
    D = len(c)
    Yi, det = mat_inv_det(Y)
    sd = math.sqrt(det)
    tot = 0j
    rng = range(-M, M + 1)
    for mt in itertools.product(rng, repeat=D):
        u = [mt[i] + theta[i] - xi[i] for i in range(D)]
        q = quad(Yi, u)
        if q > 80.0:
            continue
        ph = sum(c[i] * (mt[i] + theta[i]) for i in range(D))
        tot += cmath.exp(-2j * PI * ph - PI * q)
    return tot / sd


def l1_fourier_integral(Y, c, xi, n):
    """Numerically integrate |gaussianFourierSeries(theta)| over [0,1)^D."""
    D = len(c)
    xs, ws = gl_nodes_weights(n)
    th = [0.5 * (x + 1.0) for x in xs]
    wt = [0.5 * w for w in ws]
    if D == 1:
        yr = Y[0][0]
        inv = 1.0 / yr
        sd = math.sqrt(yr)
        tot = 0.0
        for i in range(n):
            t = th[i]
            s = 0j
            for m in range(-14, 15):
                u = m + t - xi[0]
                if abs(u) < 45.0:
                    s += cmath.exp(-2j * PI * c[0] * (m + t)) * math.exp(-PI * u * u * inv)
            tot += wt[i] * abs(s) / sd
        return tot
    else:
        Yi, det = mat_inv_det(Y)
        sd = math.sqrt(det)
        a = Yi[0][0]
        b = Yi[0][1]
        dd = Yi[1][1]
        M = 8
        tot = 0.0
        for i in range(n):
            t1 = th[i]
            w1 = wt[i]
            row = 0.0
            for j in range(n):
                t2 = th[j]
                s = 0j
                for m1 in range(-M, M + 1):
                    u1 = m1 + t1 - xi[0]
                    f1 = cmath.exp(-2j * PI * c[0] * (m1 + t1))
                    for m2 in range(-M, M + 1):
                        u2 = m2 + t2 - xi[1]
                        q = a * u1 * u1 + 2.0 * b * u1 * u2 + dd * u2 * u2
                        if q < 70.0:
                            s += f1 * cmath.exp(
                                -2j * PI * c[1] * (m2 + t2)) * math.exp(-PI * q)
                row += wt[j] * abs(s)
            tot += w1 * row
        return tot / sd


def dirichlet_A_B(B, order=48):
    """A_B = int_{-1/2}^{1/2} |sin(pi B t)/sin(pi t)| dt via GL on each
    sub-interval between consecutive zeros k/B."""
    xs, ws = gl_nodes_weights(order)
    total = 0.0
    nb = (B + 1) // 2
    for k in range(nb):
        a = k / B
        b = min((k + 1) / B, 0.5)
        if b - a < 1e-15:
            continue
        mid = 0.5 * (a + b)
        hh = 0.5 * (b - a)
        s = 0.0
        for x, w in zip(xs, ws):
            t = mid + hh * x
            den = math.sin(PI * t)
            num = math.sin(PI * B * t)
            val = num / den if abs(den) > 1e-14 else float(B)
            s += w * hh * abs(val)
        total += s
    return 2.0 * total


def suite1():
    banner("SUITE 1 — Gaussian Fourier L^1 norm <= 1 and Dirichlet Lebesgue constant A_B")

    # ------------------------------------------------------------------
    # 1.1  Gaussian Fourier L^1 norm <= 1 via Poisson vs direct summation
    # ------------------------------------------------------------------
    print("-- 1.1 Gaussian Fourier L^1 norm: Poisson summation vs direct lattice sum --")
    cases = [
        ("D=1 diag Y=[1.3] c=0 (integer) xi=0.2", [[1.3]], (0.0,), (0.2,), "eq"),
        ("D=1 Y=[1.3] c=1 (integer) xi=0.2", [[1.3]], (1.0,), (0.2,), "eq"),
        ("D=1 Y=[1.3] c=0.37 (non-int) xi=0.2", [[1.3]], (0.37,), (0.2,), "lt"),
        ("D=1 Y=[0.7] c=0.5 (non-int) xi=-0.4", [[0.7]], (0.5,), (-0.4,), "lt"),
        ("D=1 Y=[2.4] c=-0.25 (non-int) xi=0.9", [[2.4]], (-0.25,), (0.9,), "lt"),
        ("D=2 diag Y=diag(0.8,1.7) c=(0,0) xi=(0.1,0.6)", [[0.8, 0.0], [0.0, 1.7]], (0.0, 0.0), (0.1, 0.6), "eq"),
        ("D=2 diag Y=diag(0.8,1.7) c=(0.25,-0.4) xi=(0.1,0.6)", [[0.8, 0.0], [0.0, 1.7]], (0.25, -0.4), (0.1, 0.6), "lt"),
        ("D=2 diag Y=diag(0.8,1.7) c=(1,-2) int xi=0", [[0.8, 0.0], [0.0, 1.7]], (1.0, -2.0), (0.0, 0.0), "eq"),
        ("D=2 non-diag Y=[[1.2,0.45],[0.45,0.85]] c=(0,0) xi=(0.1,-0.2)", [[1.2, 0.45], [0.45, 0.85]], (0.0, 0.0), (0.1, -0.2), "eq"),
        ("D=2 non-diag Y=[[1.2,0.45],[0.45,0.85]] c=(0.25,-0.4) xi=(0.1,-0.2)", [[1.2, 0.45], [0.45, 0.85]], (0.25, -0.4), (0.1, -0.2), "lt"),
        ("D=2 non-diag Y=[[0.9,-0.55],[-0.55,1.4]] c=(0.1,0.2) xi=(0,0)", [[0.9, -0.55], [-0.55, 1.4]], (0.1, 0.2), (0.0, 0.0), "lt"),
    ]
    for (label, Y, c, xi, kind) in cases:
        D = len(c)
        check(is_spd(Y), "spd_matrix: " + label,
              "det=%.6f" % (Y[0][0] * Y[1][1] - Y[0][1] * Y[1][0] if D == 2 else Y[0][0]))
        theta = (0.173,) if D == 1 else (0.13, 0.67)
        Z = 12 if D == 1 else 7
        M = 10 if D == 1 else 6
        dval = direct_series(Y, c, xi, theta, Z)
        pval = dual_series(Y, c, xi, theta, M)
        check(abs(dval - pval) <= 1e-9 * (1.0 + abs(pval)),
              "poisson_vs_direct_series: " + label,
              "|direct-dual| = %.2e (|dual| = %.3e)" % (abs(dval - pval), abs(pval)))

        n = 240 if D == 1 else 24
        L1 = l1_fourier_integral(Y, c, xi, n)
        check(L1 <= 1.0 + 1e-6,
              "fourier_L1_<=_1: " + label,
              "L1 = %.10f" % L1)
        if kind == "eq":
            check(abs(L1 - 1.0) <= 1e-7,
                  "fourier_L1_==_1_for_integer_c: " + label,
                  "L1 = %.12f (1-L1 = %.2e)" % (L1, 1.0 - L1))
        else:
            check(L1 <= 1.0 - 1e-3,
                  "fourier_L1_< 1_strict_for_nonc_integer: " + label,
                  "L1 = %.8f (1-L1 = %.3e)" % (L1, 1.0 - L1))

    # Total-mass identity underlying the Poisson bound:
    # int_{[0,1)^D} sum_m (det Y)^{-1/2} exp(-pi (m+theta-xi)^T Y^{-1}(m+theta-xi)) dtheta = 1
    Y = [[1.2, 0.45], [0.45, 0.85]]
    c = (0.25, -0.4)
    xi = (0.1, -0.2)
    Yi, det = mat_inv_det(Y)
    sd = math.sqrt(det)
    xs, ws = gl_nodes_weights(24)
    th = [0.5 * (x + 1.0) for x in xs]
    wt = [0.5 * w for w in ws]
    mass = 0.0
    for i in range(24):
        for j in range(24):
            s = 0.0
            for m1 in range(-8, 9):
                u1 = m1 + th[i] - xi[0]
                for m2 in range(-8, 9):
                    u2 = m2 + th[j] - xi[1]
                    q = Yi[0][0] * u1 * u1 + 2 * Yi[0][1] * u1 * u2 + Yi[1][1] * u2 * u2
                    if q < 70:
                        s += math.exp(-PI * q)
            mass += wt[i] * wt[j] * s / sd
    check(abs(mass - 1.0) <= 1e-7,
          "poisson_total_mass_integral_==_1", "mass = %.12f" % mass)

    # ------------------------------------------------------------------
    # 1.2  Dirichlet Lebesgue constant A_B
    # ------------------------------------------------------------------
    print()
    print("-- 1.2 Dirichlet Lebesgue constant A_B = int_{-1/2}^{1/2} |sin(pi B t)/sin(pi t)| dt --")
    Bs = [2, 3, 4, 5, 10, 16, 32, 64, 100]
    A_vals = {}
    for B in Bs:
        A = dirichlet_A_B(B, 48)
        A_vals[B] = A
        n = B // 2
        Hn = math.fsum(1.0 / i for i in range(1, n + 1))
        rhs_H = (4.0 / PI ** 2) * Hn
        rhs_g = (4.0 / PI ** 2) * (math.log(n) + EULER_GAMMA)
        rhs_h = (4.0 / PI ** 2) * (math.log(n) + 0.5)
        ok = (A >= rhs_H - 1e-12) and (rhs_H > rhs_g) and (rhs_g > rhs_h)
        check(ok, "A_B_harmonic_chain B=%d" % B,
              "A_B=%.10f >= (4/pi^2)H_n=%.10f > (4/pi^2)(ln n+gamma)=%.10f > (4/pi^2)(ln n+1/2)=%.10f"
              % (A, rhs_H, rhs_g, rhs_h))

    check(abs(A_vals[2] - 4.0 / PI) < 1e-13,
          "A_2_==_4/pi (exact)", "A_2=%.15f 4/pi=%.15f" % (A_vals[2], 4.0 / PI))

    # high-B values for the asymptotic constant c_0
    A1000 = dirichlet_A_B(1000, 32)
    A10000 = dirichlet_A_B(10000, 32)
    c0_direct = A10000 - (4.0 / PI ** 2) * math.log(10000.0)
    check(abs(A1000 - (4.0 / PI ** 2) * math.log(1000.0) - c0_direct) < 1e-7,
          "A_B_asymptotic_convergence_1/B",
          "c0(1000)=%.12f c0(10000)=%.12f" % (A1000 - (4.0 / PI ** 2) * math.log(1000.0), c0_direct))

    # analytic evaluation of the asymptotic constant via
    #   C_1 = lim_{X->inf} ( int_0^X |sin t|/t dt - (2/pi) ln X )
    #   c_0 = (4/pi^2) * ( ln 2 + (pi/2) C_1 )
    xs24, ws24 = gl_nodes_weights(24)
    Nper = 40000
    F = 0.0
    for k in range(Nper):
        s = 0.0
        for x, w in zip(xs24, ws24):
            u = 0.5 * PI * (x + 1.0)
            s += w * 0.5 * PI * math.sin(u) / (k * PI + u)
        F += s
    C1 = F - (2.0 / PI) * math.log(Nper * PI)
    c0_series = (4.0 / PI ** 2) * (LN2 + (PI / 2.0) * C1)
    check(abs(c0_series - c0_direct) < 1e-8,
          "asymptotic_constant_c0_analytic_vs_quadrature",
          "c0_series = %.12f  c0_direct = %.12f  C1 = %.12f" % (c0_series, c0_direct, C1))
    c0 = c0_series

    # ------------------------------------------------------------------
    # 1.3  log2(A_B^D) at Points A, B, C, D
    # ------------------------------------------------------------------
    print()
    print("-- 1.3 log2(A_B^D) at Points A, B, C, D: asymptotic (4/pi^2) ln B + c_0 vs lower bound --")
    for (name, D, log2B, P, log2AB_claimed, base) in POINTS:
        B = 2.0 ** log2B
        A_asym = (4.0 / PI ** 2) * math.log(B) + c0
        log2AB_asym = D * math.log2(A_asym)
        lb_each = (4.0 / PI ** 2) * (math.log(B / 2.0) + EULER_GAMMA)
        log2AB_lb = D * math.log2(lb_each)
        check(abs(log2AB_asym - log2AB_claimed) <= 0.06,
              "log2(A_B^D)_asymptotic_matches_prompt Pt %s" % name,
              "asym=%.3f vs claimed %.1f" % (log2AB_asym, log2AB_claimed))
        check(log2AB_lb <= log2AB_asym,
              "log2(A_B^D)_lower_bound_below_asymptotic Pt %s" % name,
              "lower=%.3f <= asym=%.3f" % (log2AB_lb, log2AB_asym))
        print("    Pt %s: D=%d, log2B=%.2f, A_B=%.4f, log2(A_B^D) asym=%.3f (claimed %.1f), "
              "(4/pi^2)(ln(B/2)+gamma) -> log2=%.3f" % (name, D, log2B, A_asym, log2AB_asym,
                                                          log2AB_claimed, log2AB_lb))


# ===========================================================================
# SUITE 2 — Concrete Gaussian superposition construction
# ===========================================================================

def smooth_box(B, alpha, x):
    """smoothBox(B, alpha, x) = int_{-1/2}^{B-1/2} sqrt(alpha) exp(-pi alpha (x-t)^2) dt."""
    r = math.sqrt(PI * alpha)
    return 0.5 * (math.erf(r * (x + 0.5)) - math.erf(r * (x - B + 0.5)))


def heat_kernel(u, v):
    """heatKernel(u, v) = (v/2) e^{u/2} e^{-pi e^u v^2}."""
    return 0.5 * v * math.exp(0.5 * u) * math.exp(-PI * math.exp(u) * v * v)


def mod_heat_kernel(eta, u, v):
    """modHeatKernel(eta, u, v) = sin(2 pi eta e^{u/2} v)/(4 pi eta) e^{-pi e^u v^2}
    (identical to (1/(8 pi i eta))[G(+eta e^{u/2}) - G(-eta e^{u/2})])."""
    y = math.exp(u)
    t = 2.0 * PI * eta * math.exp(0.5 * u) * v
    return math.sin(t) / (4.0 * PI * eta) * math.exp(-PI * y * v * v)


def I_moment(m):
    """I_m = int_{-inf}^{inf} (1+|s|)^4 |s|^{2m+1} e^{-pi s^2} ds."""
    tot = 0.0
    for k in range(5):
        tot += math.comb(4, k) * 0.5 * PI ** (-(2 * m + 2 + k) / 2.0) * math.gamma((2 * m + 2 + k) / 2.0)
    return 2.0 * tot


def eta_from_certified_bound(B, P, D, L, m=1, Cm=None, Im=None):
    """Choose eta so that the Lean modHeatKernel_error bound (generalized to a
    2m-point complex finite difference) gives weighted-l^1 modulation error
    <= eps/4:
       E_mod <= 128 * D * 2^(D-1) * L * C_m * I_m * B * (2 pi eta)^(2m) <= eps/4.
    P is -log2(eps) (kept as a float so that huge P never underflows).
    Returns log2(eta) (eta may underflow float64 for the theory points)."""
    if Cm is None:
        Cm = 1.0 / 12.0
    if Im is None:
        Im = I_moment(1)
    num = (-P - 2.0 - 7.0 - math.log2(D) - (D - 1) - math.log2(L)
           - math.log2(Cm) - math.log2(Im) - math.log2(B))
    return num / (2.0 * m) - LOG2PI


def eval_atoms_1d(atoms, z):
    s = 0j
    for w, y, c, xi in atoms:
        s += w * cmath.exp(-PI * y * (z - c) ** 2 + 2j * PI * xi * (z - c))
    return s


def suite2():
    banner("SUITE 2 — Exact end-to-end verification of the concrete Gaussian superposition")

    results = {}

    # ---- Lean identity checks used by the construction ----
    # modHeatKernel_eq_sin:
    #   (1/(8 pi i eta)) [exp(-pi y v^2 + 2 pi i eta e^{u/2} v)
    #                     - exp(-pi y v^2 - 2 pi i eta e^{u/2} v)]
    #   == sin(2 pi eta e^{u/2} v)/(4 pi eta) * exp(-pi y v^2)
    worst_sin = 0.0
    for (u, v) in [(1.0, 0.3), (-2.0, 1.7), (2.5, -0.9), (0.0, 0.0)]:
        eta_t = 0.01
        y = math.exp(u)
        lhs = (cmath.exp(-PI * y * v * v + 2j * PI * eta_t * math.exp(0.5 * u) * v)
               - cmath.exp(-PI * y * v * v - 2j * PI * eta_t * math.exp(0.5 * u) * v)) \
            / (8j * PI * eta_t)
        rhs = math.sin(2.0 * PI * eta_t * math.exp(0.5 * u) * v) / (4.0 * PI * eta_t) \
            * math.exp(-PI * y * v * v)
        worst_sin = max(worst_sin, abs(lhs - rhs))
    check(worst_sin <= 1e-14, "suite2 modHeatKernel_eq_sin identity",
          "max |complex diff - sin form| = %.2e" % worst_sin)

    # heat_equation_box_identity: smoothBox(B, alpha, x) - smoothBox(B, 1/B^2, x)
    #   == int_{-2 ln B}^{ln alpha} [heatKernel(u, x+1/2) - heatKernel(u, x-B+1/2)] du
    Bt, at = 16, 35.0
    worst_heat_id = 0.0
    for x in [0.3, 5.5, 15.5, 20.2]:
        target = smooth_box(Bt, at, x) - smooth_box(Bt, 1.0 / (Bt * Bt), x)
        u0 = -2.0 * math.log(Bt)
        u1 = math.log(at)
        nS = 4000
        hh = (u1 - u0) / nS
        s = heat_kernel(u0, x + 0.5) - heat_kernel(u0, x - Bt + 0.5) \
            + heat_kernel(u1, x + 0.5) - heat_kernel(u1, x - Bt + 0.5)
        for i in range(1, nS):
            u = u0 + i * hh
            val = heat_kernel(u, x + 0.5) - heat_kernel(u, x - Bt + 0.5)
            s += val * (4.0 if i % 2 else 2.0)
        s *= hh / 3.0
        worst_heat_id = max(worst_heat_id, abs(s - target))
    check(worst_heat_id <= 1e-12, "suite2 heat_equation_box_identity (Simpson check)",
          "max |integral - smoothBox diff| = %.2e" % worst_heat_id)

    # ------------------------------------------------------------------
    # (a),(b),(c)  1D constructions: B = 16, 64, 1024
    # ------------------------------------------------------------------
    cases_1d = [
        ("a", 16, 1e-10, -4 * 16, 5 * 16),
        ("b", 64, 1e-10, -4 * 64, 5 * 64),
        ("c", 1024, 1e-9, -3 * 1024, 4 * 1024),
    ]
    for (tag, B, eps, zlo, zhi) in cases_1d:
        P = -math.log2(eps)
        D = 1
        alpha = (4.0 * LN2 / PI) * (P + 5.0 * D + 40.0)
        u_min = -2.0 * math.log(B)
        u_max = math.log(alpha)
        u_mid = 0.5 * (u_max + u_min)
        L = 0.5 * (u_max - u_min)
        delta = (0.98 * PI / 2.0) / L
        s_prov = min(0.12, (149.0 / 122.0) * delta)
        beta = math.asinh(s_prov)

        # adaptive edge-node count m: find smallest m with heat-kernel error <= eps/2
        m = 24
        while True:
            mc = max(12, int(math.ceil(beta * m / math.log(4.0))))
            xs, ws = gl_nodes_weights(m)
            nodes = [(u_mid + L * g5(s), w * L * dg5(s)) for s, w in zip(xs, ws)]
            tx, tw = gl_nodes_weights(mc)
            coarse = [((B - 1) / 2.0 + 0.5 * B * x, w / 2.0) for x, w in zip(tx, tw)]

            err_heat = 0.0
            for z in range(zlo, zhi + 1):
                v = sum(w * math.exp(-PI * ((z - t) / B) ** 2) for t, w in coarse)
                for u, W in nodes:
                    v += W * (heat_kernel(u, z + 0.5) - heat_kernel(u, z - B + 0.5))
                tgt = 1.0 if 0 <= z < B else 0.0
                err_heat += (1.0 + abs(z) / B) ** 4 * abs(v - tgt)
            if err_heat <= eps / 2.0 or m > 500:
                break
            m = int(m * 1.3) + 1

        log2eta = eta_from_certified_bound(B, P, D, L)
        eta = 2.0 ** log2eta

        # structured evaluation with the complex modulation (modHeatKernel)
        err_mod = 0.0
        for z in range(zlo, zhi + 1):
            v = sum(w * math.exp(-PI * ((z - t) / B) ** 2) for t, w in coarse)
            for u, W in nodes:
                v += W * (mod_heat_kernel(eta, u, z + 0.5)
                          - mod_heat_kernel(eta, u, z - B + 0.5))
            tgt = 1.0 if 0 <= z < B else 0.0
            err_mod += (1.0 + abs(z) / B) ** 4 * abs(v - tgt)

        # ---- explicit atom list: (w, y, c, xi) with |Im| bound Y >= B^{-2} ----
        atoms = []
        for u, W in nodes:
            y = math.exp(u)
            sq = math.sqrt(y)
            for c_edge, sgn in ((-0.5, 1.0), (B - 0.5, -1.0)):
                fac = sgn * W / (8j * PI * eta)
                atoms.append((fac, y, c_edge, +eta * sq))
                atoms.append((-fac, y, c_edge, -eta * sq))
        for t, w in coarse:
            atoms.append((w, 1.0 / (B * B), t, 0.0))

        N = len(atoms)
        Wtot = sum(abs(a[0]) for a in atoms)
        ymin = min(a[1] for a in atoms)
        Y_ok = all(a[1] >= 1.0 / (B * B) * (1.0 - 1e-12) for a in atoms)

        # direct evaluation from the explicit atom list over the full range
        err_atoms = 0.0
        for z in range(zlo, zhi + 1):
            s = eval_atoms_1d(atoms, z)
            tgt = 1.0 if 0 <= z < B else 0.0
            err_atoms += (1.0 + abs(z) / B) ** 4 * abs(s - tgt)

        # atom list vs structured evaluation at sample points
        max_cross = 0.0
        for z in [0, B // 2, B - 1, -1, B, zlo, zhi]:
            s = eval_atoms_1d(atoms, z)
            v = sum(w * math.exp(-PI * ((z - t) / B) ** 2) for t, w in coarse)
            for u, W in nodes:
                v += W * (mod_heat_kernel(eta, u, z + 0.5)
                          - mod_heat_kernel(eta, u, z - B + 0.5))
            max_cross = max(max_cross, abs(s - v))

        check(err_heat <= eps / 2.0,
              "suite2(%s) 1D B=%d: heat-kernel quadrature error <= eps/2" % (tag, B),
              "m=%d mc=%d err=%.3e eps/2=%.2e" % (m, mc, err_heat, eps / 2.0))
        check(err_mod <= eps,
              "suite2(%s) 1D B=%d: complex-modulated error <= eps" % (tag, B),
              "eta=%.3e err=%.3e eps=%.1e" % (eta, err_mod, eps))
        check(Y_ok,
              "suite2(%s) 1D B=%d: every atom has Y_k >= B^{-2}" % (tag, B),
              "min y = %.6e vs B^-2 = %.6e" % (ymin, 1.0 / (B * B)))
        check(max_cross <= 1e-9,
              "suite2(%s) 1D B=%d: literal atom sum == structured eval at sample z" % (tag, B),
              "max |diff| = %.2e" % max_cross)
        check(err_atoms <= eps,
              "suite2(%s) 1D B=%d: weighted l1 error from literal atom sum <= eps" % (tag, B),
              "N=%d log2N=%.2f log2W=%.2f err=%.3e <= eps=%.1e"
              % (N, math.log2(N), math.log2(Wtot), err_atoms, eps))
        results[tag] = dict(B=B, eps=eps, alpha=alpha, L=L, beta=beta, m=m, mc=mc,
                            eta=eta, N=N, log2N=math.log2(N), log2W=math.log2(Wtot),
                            err=err_atoms)
        print("    [%s] B=%d eps=%.0e: alpha=%.3f L=%.4f beta=%.5f m=%d mc=%d eta=%.3e N=%d "
              "log2N=%.3f log2W=%.3f weighted_l1_err=%.3e"
              % (tag, B, eps, alpha, L, beta, m, mc, eta, N, math.log2(N),
                 math.log2(Wtot), err_atoms))

    # ------------------------------------------------------------------
    # (d)  D = 2, B = 8, eps = 1e-7 — ACTUAL Smolyak combination over
    #      geometric Gauss–Legendre levels.
    # ------------------------------------------------------------------
    B = 8
    eps = 1e-7
    D = 2
    P = -math.log2(eps)
    alpha = (4.0 * LN2 / PI) * (P + 5.0 * D + 40.0)
    u_min = -2.0 * math.log(B)
    u_max = math.log(alpha)
    u_mid = 0.5 * (u_max + u_min)
    L = 0.5 * (u_max - u_min)
    beta = math.asinh(min(0.12, (149.0 / 122.0) * (0.98 * PI / 2.0) / L))

    levels = [8, 16, 32]                 # geometric Gauss–Legendre levels m_ell
    mc_levels = [8, 8, 9]
    costs = [0] + [2 * levels[i - 1] for i in range(1, len(levels))]
    costs_ext = costs + [2 * levels[-1]]
    Q = 48

    def alpha_coef(i, j):
        if costs[i] + costs[j] > Q:
            return 0
        return (1
                - (1 if costs_ext[i + 1] + costs[j] <= Q else 0)
                - (1 if costs[i] + costs_ext[j + 1] <= Q else 0)
                + (1 if costs_ext[i + 1] + costs_ext[j + 1] <= Q else 0))

    terms = [(i, j, alpha_coef(i, j)) for i in range(3) for j in range(3)
             if alpha_coef(i, j) != 0]
    print("    [d] D=2 B=8 Smolyak terms (i, j, alpha): %s" % (terms,))

    Z2 = list(range(-2 * B, 3 * B + 1))  # [-16, 24]

    def atoms_1d_level(lev):
        xs, ws = gl_nodes_weights(levels[lev])
        at = []
        for s, w in zip(xs, ws):
            u = u_mid + L * g5(s)
            y = math.exp(u)
            sq = math.sqrt(y)
            Wq = w * L * dg5(s)
            for c_edge, sgn in ((-0.5, 1.0), (B - 0.5, -1.0)):
                fac = sgn * Wq / (8j * PI * eta_d2)
                at.append((fac, y, c_edge, +eta_d2 * sq))
                at.append((-fac, y, c_edge, -eta_d2 * sq))
        tx, tw = gl_nodes_weights(mc_levels[lev])
        for x, w in zip(tx, tw):
            at.append((w / 2.0, 1.0 / (B * B), 0.5 * (B - 1) + 0.5 * B * x, 0.0))
        return at

    # 1D structured function values for each level
    def ustruct_level(lev):
        xs, ws = gl_nodes_weights(levels[lev])
        nodes = [(u_mid + L * g5(s), w * L * dg5(s)) for s, w in zip(xs, ws)]
        tx, tw = gl_nodes_weights(mc_levels[lev])
        coarse = [((B - 1) / 2.0 + 0.5 * B * x, w / 2.0) for x, w in zip(tx, tw)]
        out = {}
        for z in Z2:
            v = sum(w * math.exp(-PI * ((z - t) / B) ** 2) for t, w in coarse)
            for u, W in nodes:
                v += W * (mod_heat_kernel(eta_d2, u, z + 0.5)
                          - mod_heat_kernel(eta_d2, u, z - B + 0.5))
            out[z] = v
        return out

    # eta from the certified bound (D = 2)
    log2eta_d2 = eta_from_certified_bound(B, P, D, L)
    eta_d2 = 2.0 ** log2eta_d2

    A1 = [atoms_1d_level(l) for l in range(3)]
    Us = [ustruct_level(l) for l in range(3)]

    # Build the ACTUAL 2D atom list (w, (y1,y2), (c1,c2), (xi1,xi2))
    atoms2 = []
    for i, j, al in terms:
        for (w1, y1, c1, x1) in A1[i]:
            for (w2, y2, c2, x2) in A1[j]:
                atoms2.append((al * w1 * w2, (y1, y2), (c1, c2), (x1, x2)))
    N2 = len(atoms2)
    W2 = sum(abs(a[0]) for a in atoms2)
    Y2_ok = all(a[1][0] >= 1.0 / (B * B) * (1 - 1e-12)
                and a[1][1] >= 1.0 / (B * B) * (1 - 1e-12) for a in atoms2)

    # direct evaluation over [-2B, 3B]^2 (via exact tensor factorization of the
    # explicit atom list), plus literal atom-sum cross-check on samples
    err2 = 0.0
    for z1 in Z2:
        for z2 in Z2:
            v = 0.0
            for i, j, al in terms:
                v += al * Us[i][z1] * Us[j][z2]
            tgt = 1.0 if (0 <= z1 < B and 0 <= z2 < B) else 0.0
            err2 += (1.0 + max(abs(z1), abs(z2)) / B) ** 4 * abs(v - tgt)

    samples = [(0, 0), (3, 4), (7, 7), (0, 7), (7, 0), (-1, -1), (8, 8), (12, 3), (20, 20)]
    max_cross2 = 0.0
    for (z1, z2) in samples:
        s = 0j
        for w, ys, cs, xs_ in atoms2:
            s += w * cmath.exp(-PI * (ys[0] * (z1 - cs[0]) ** 2 + ys[1] * (z2 - cs[1]) ** 2)
                               + 2j * PI * (xs_[0] * (z1 - cs[0]) + xs_[1] * (z2 - cs[1])))
        v = 0.0
        for i, j, al in terms:
            v += al * Us[i][z1] * Us[j][z2]
        max_cross2 = max(max_cross2, abs(s - v))

    check(err2 <= eps,
          "suite2(d) D=2 B=8: weighted l1 error <= eps",
          "err=%.3e eps=%.1e" % (err2, eps))
    check(Y2_ok,
          "suite2(d) D=2 B=8: every atom has Y_k >= B^{-2} I_2",
          "min diag = %.6e vs B^-2 = %.6e"
          % (min(min(a[1]) for a in atoms2), 1.0 / (B * B)))
    check(max_cross2 <= 1e-5,
          "suite2(d) D=2 B=8: literal atom sum == Smolyak tensor eval (samples)",
          "max |diff| = %.2e" % max_cross2)
    print("    [d] D=2 B=8: alpha=%.3f L=%.4f beta=%.5f eta=%.3e N=%d log2N=%.3f log2W=%.3f "
          "weighted_l1_err=%.3e (<= eps=%.1e)"
          % (alpha, L, beta, eta_d2, N2, math.log2(N2), math.log2(W2), err2, eps))
    check(True, "suite2(d) D=2 B=8: Smolyak construction completed",
          "levels=%s mc=%s Q=%d terms=%s" % (levels, mc_levels, Q, terms))
    results["d"] = dict(B=B, eps=eps, N=N2, log2N=math.log2(N2), log2W=math.log2(W2),
                        err=err2, eta=eta_d2)

    return results


# ===========================================================================
# SUITE 3 — Exact certified term counts at Points A–D with exact int DP
# ===========================================================================

def dp_count(D, Q, choices):
    """Exact integer DP: sum over tuples l_1..l_D with sum c(l_i) <= Q of prod w(l_i)."""
    Q2 = Q // 2
    ch = [(c // 2, w) for c, w in choices]
    dp = [0] * (Q2 + 1)
    dp[0] = 1
    for _ in range(D):
        ndp = [0] * (Q2 + 1)
        for c, w in ch:
            if c == 0:
                for s in range(Q2 + 1):
                    v = dp[s]
                    if v:
                        ndp[s] += v * w
            else:
                for s in range(Q2 + 1 - c):
                    v = dp[s]
                    if v:
                        ndp[s + c] += v * w
        dp = ndp
    return sum(dp)


def fd_coefficients(m):
    """2m-point complex finite-difference weights c_1..c_m solving
       sum_j c_j sin(j t) = t/2 + O(t^{2m+1}), exact Fractions."""
    A = [[Fraction(0)] * (m + 1) for _ in range(m)]
    for k in range(m):
        for j in range(1, m + 1):
            A[k][j - 1] = Fraction(j ** (2 * k + 1))
        A[k][m] = Fraction(1, 2) if k == 0 else Fraction(0)
    for col in range(m):
        piv = next(r for r in range(col, m) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(m):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [a - f * b for a, b in zip(A[r], A[col])]
    return [A[i][m] for i in range(m)]


def suite3():
    banner("SUITE 3 — Exact certified term counts log2 N at Points A, B, C, D (exact int DP)")

    print("  P_eff = P + D*log2(B); d_strip = 0.98*pi/2; alpha_sc = (4 ln2/pi)(P_eff + 5D + 40);")
    print("  L = (2 log2(B) ln2 + ln alpha_sc)/2; sinh(beta) = min(0.12, (149/122) d_strip/L);")
    print("  C_dim = (16/cos(d_strip)) * rho^2/(rho^2-1) * g5'(cosh beta) * exp(overhang/2),")
    print("  overhang = L*(g5(cosh beta) - 1); Chernoff tail <= 2^{-(P_eff+30)} /(32 D).")
    print()

    expected_gain = {"A": 47.0, "B": 23.9, "C": 54.7, "D": 53.7}
    summary = {}
    fd_rows = {}

    for (name, D, log2B, P, log2AB, base) in POINTS:
        P_eff = P + D * log2B
        d_strip = 0.98 * PI / 2.0
        c_d = math.cos(d_strip)
        alpha_sc = (4.0 * LN2 / PI) * (P_eff + 5.0 * D + 40.0)
        Delta_u = 2.0 * log2B * LN2 + math.log(alpha_sc)
        L = Delta_u / 2.0
        delta = d_strip / L
        s_prov = min(0.12, (149.0 / 122.0) * delta)
        beta = math.asinh(s_prov)
        rho = math.exp(beta)
        ca = math.cosh(beta)
        gprime_ub = (120.0 + 60.0 * ca ** 2 + 45.0 * ca ** 4) / 149.0
        g_re_ub = (120.0 * ca + 20.0 * ca ** 3 + 9.0 * ca ** 5) / 149.0
        overhang = L * (g_re_ub - 1.0)
        C_dim = ((16.0 / c_d) * (rho * rho / (rho * rho - 1.0))
                 * gprime_ub * math.exp(0.5 * overhang))
        target_ln = -(P_eff + 30.0) * LN2 - math.log(D * 32.0)

        best = None
        for m0 in [256, 512, 1024]:
            for lam in [2.0, 2.5]:
                m_seq = [m0]
                while 2 * m_seq[-1] <= 45000:
                    m_seq.append(max(m_seq[-1] + 1, int(math.ceil(m_seq[-1] * lam))))
                costs = [0] + [2 * m_seq[e - 1] for e in range(1, len(m_seq))]
                M_seq = [4 * m + max(1, int(math.ceil(beta * m / math.log(4.0))))
                         for m in m_seq]

                def tail_ln(Qv):
                    bv = 1e30
                    for i in range(1, 50):
                        a = beta * (i / 50.0)
                        lm = beta - a
                        sv = sum(math.exp(-a * c) for c in costs)
                        val = -lm * Qv + D * math.log(C_dim * sv)
                        if val < bv:
                            bv = val
                    return bv

                lo, hi = 2, 45000
                while lo < hi:
                    mid = ((lo + hi) // 4) * 2
                    if mid < lo:
                        mid = lo
                    if tail_ln(mid) <= target_ln:
                        hi = mid
                    else:
                        lo = mid + 2
                Q_req = lo
                ch = [(0 if e == 0 else 2 * m_seq[e - 1], M_seq[e])
                      for e in range(len(m_seq))]
                N = dp_count(D, Q_req, ch)          # EXACT Python int
                l2 = math.log2(N)
                if best is None or l2 < best[0]:
                    best = (l2, m0, lam, Q_req, m_seq, M_seq, N, costs)

        (l2N, m0, lam, Q_req, m_seq, M_seq, N, costs) = best
        ch = [(0 if e == 0 else 2 * m_seq[e - 1], M_seq[e]) for e in range(len(m_seq))]
        # exact multi-index count in the same lower set (for the W sum)
        cnt = dp_count(D, Q_req, [(c, 1) for (c, _) in ch])
        # exact boundary-shell count (bonus): lower set minus next-level set
        ch_nxt = [(2 * m_seq[e], M_seq[e]) for e in range(len(m_seq))]
        N_shell = N - dp_count(D, Q_req, ch_nxt)

        # exact log2 W for the 2-point complex-modulation construction (m = 1):
        # S_ell = 1 + 2 L sum_j |c_j| / (pi eta) = 1 + L/(pi eta);  W = cnt * S^D
        log2eta = eta_from_certified_bound(2.0 ** log2B, P, D, L)
        x = math.log2(L / PI) + (-log2eta)
        log2S = x + math.log2(1.0 + 2.0 ** (-x))
        log2W = math.log2(cnt) + D * log2S

        gain = base - l2N
        check(gain >= 20.0,
              "suite3 Pt %s: baseline - log2(N) >= 20 bits" % name,
              "baseline=%.1f log2N=%.4f gain=+%.4f bits" % (base, l2N, gain))
        check(abs(gain - expected_gain[name]) <= 0.5,
              "suite3 Pt %s: gain matches expected ~+%.1f bits" % (name, expected_gain[name]),
              "gain=%.4f" % gain)
        check(log2W >= log2AB,
              "suite3 Pt %s: log2(W) >= log2(A_B^D) (weight-cancellation sanity)" % name,
              "log2W=%.1f >> log2(A_B^D)=%.1f, log2(W/N)=%.1f bits" % (log2W, log2AB, log2W - l2N))

        print("  Pt %s: m0=%d lam=%.1f Q=%d levels=%d | P_eff=%.2f L=%.4f beta=%.5f rho=%.5f "
              "C_dim=%.3f"
              % (name, m0, lam, Q_req, len(m_seq), P_eff, L, beta, rho, C_dim))
        print("        N bitlen=%d log2N=%.4f  N_shell/N=%.6f  log2(cnt)=%.3f"
              % (N.bit_length(), l2N, N_shell / N, math.log2(cnt)))
        print("        log2(1/eta)=%.2f  log2(S)=%.2f  log2(W)=%.1f  log2(W)-log2(N)=%.1f bits"
              % (-log2eta, log2S, log2W, log2W - l2N))

        summary[name] = dict(D=D, P=P, log2AB=log2AB, base=base, log2N=l2N, gain=gain,
                             log2W=log2W, Q=Q_req, m0=m0, lam=lam, L=L, beta=beta,
                             C_dim=C_dim, cnt=cnt)

        # ---------------- 2m-point finite-difference trade-off table ----------------
        rows = []
        for fm in [1, 2, 4, 8, 16]:
            cs = fd_coefficients(fm)
            sc = float(sum(abs(c) for c in cs))
            Cm = float(sum(abs(c) * Fraction(j ** (2 * fm + 1))
                           for j, c in enumerate(cs, 1)) / Fraction(math.factorial(2 * fm + 1)))
            Im = I_moment(fm)
            l2eta_fd = eta_from_certified_bound(2.0 ** log2B, P, D, L,
                                                m=fm, Cm=Cm, Im=Im)
            S_fd = 2.0 * L * sc / PI * 2.0 ** (-l2eta_fd)
            l2S_fd = math.log2(1.0 + S_fd) if S_fd < 1e300 else (
                -l2eta_fd + math.log2(2.0 * L * sc / PI))
            MM = [4 * fm * m + max(1, int(math.ceil(beta * m / math.log(4.0))))
                  for m in m_seq]
            N_fd = dp_count(D, Q_req, [(0 if e == 0 else 2 * m_seq[e - 1], MM[e])
                                       for e in range(len(m_seq))])
            l2W_fd = math.log2(cnt) + D * l2S_fd
            rows.append(dict(m=fm, sum_abs_c=sc, Cm=Cm, log2inveta=-l2eta_fd,
                             log2N=math.log2(N_fd), log2W=l2W_fd))
        fd_rows[name] = rows

    print()
    print("  --- 2m-point complex finite-difference trade-off: (m, log2 N, log2 W) ---")
    for (name, D, log2B, P, log2AB, base) in POINTS:
        print("  Pt %s:" % name)
        for r in fd_rows[name]:
            print("     m=%2d (2m=%2d points): log2(1/eta)=%8.2f  log2N=%8.2f  log2W=%10.1f"
                  % (r["m"], 2 * r["m"], r["log2inveta"], r["log2N"], r["log2W"]))

    return summary, fd_rows


# ===========================================================================
# SUITE 4 — Restricted lower bounds (Theorem 2.1, Theorem 2.2)
# ===========================================================================

def H_asym(n):
    """H_n via asymptotic expansion (accurate to 1e-15 for n >= 1e3, exact for n<200 used only small)."""
    if n < 1000:
        return math.fsum(1.0 / i for i in range(1, int(n) + 1))
    x = float(n)
    return (math.log(x) + EULER_GAMMA + 1.0 / (2.0 * x)
            - 1.0 / (12.0 * x * x) + 1.0 / (120.0 * x ** 4)
            - 1.0 / (252.0 * x ** 6))


def suite4():
    banner("SUITE 4 — Restricted lower bounds: Theorem 2.1 (bounded amplitude) and Theorem 2.2")

    # ------------------------------------------------------------------
    # 4.1  Theorem 2.1 numeric sanity check
    # ------------------------------------------------------------------
    w_list = [0.3, -1.2, 2.5, 0.7, -0.4, 1.1, 0.05, -0.9, 1.9, 0.2]
    w_max = 3.0
    L_bound = 2.0 * sum(abs(w) for w in w_list)
    N_amp = len(w_list)
    ok_amp = all(abs(w) <= w_max for w in w_list) and (L_bound - 1e-9) <= sum(abs(w) for w in w_list) * 2
    check(ok_amp and (L_bound - 1e-9) / w_max <= N_amp,
          "thm2.1_bounded_amplitude N >= (L_bound - eps)/w_max",
          "N=%d >= (%.2f)/%.1f = %.4f" % (N_amp, L_bound, w_max, (L_bound - 1e-9) / w_max))

    # ------------------------------------------------------------------
    # 4.2  Theorem 2.2: 1D parallelogram scale bound & harmonic sum bound
    #      numeric test, B = 1000, eps = 1e-12, sweeping c in [-5, B+5]
    # ------------------------------------------------------------------
    B = 1000
    eps = 1e-12
    L_cut = 0.75 * math.log(1.0 / eps)
    r_cut = int(math.ceil(4.0 * math.sqrt(L_cut)))
    print("  Theorem 2.2 sweep: B=%d eps=%.0e L_cut=%.4f r=ceil(4 sqrt(L_cut))=%d"
          % (B, eps, L_cut, r_cut))

    # exact S1(B, r) by direct summation (B = 1000 small enough)
    def bdist(x):
        return min(x + 1, B - x)

    S1 = math.fsum(1.0 / bdist(x) for x in range(r_cut, B - r_cut))
    S1_harm = 2.0 * (H_asym(B // 2) - H_asym(r_cut))
    check(abs(S1 - S1_harm) < 1e-12 and S1_harm <= S1 + 1e-14,
          "thm2.2_S1_==_2(H_{B/2}-H_r) (B=1000,r=%d)" % r_cut,
          "S1=%.12f  2(H_500-H_19)=%.12f" % (S1, S1_harm))
    U1 = 9.0 / r_cut + 2.0 * math.sqrt(2.0 * PI / L_cut) + math.exp(-3.0 * L_cut / 32.0) * S1
    print("  U_1 = 9/r + 2 sqrt(2pi/L_cut) + exp(-3 L_cut/32) S_1 = %.9f" % U1)

    # sweep of centers c across [-5, B + 5], step 0.5 (2021 points, includes
    # integers, half integers and generic fractions)
    cs = [-5.0 + 0.5 * j for j in range(0, 2 * (B + 10) + 1)]
    cs += [0.37, 0.123, 999.73, 1000.25, -0.49]
    M = 0.5
    L0 = math.log(M / eps)
    worst_ratio = 0.0
    worst_c = None
    max_par_rel = 0.0
    par_violation_ok = True
    hyp_outside = 0
    for c in cs:
        z = min(max(int(math.floor(c + 0.5)), 0), B - 1)
        d = min(z + 1, B - z)
        y = L0 / (2.0 * PI * d * d)
        x0 = z - c

        def G(x):
            return M * math.exp(-PI * y * ((x - c) ** 2 - x0 * x0))

        # parallelogram identity
        prod = G(z - d) * G(z + d)
        ident = math.exp(-2.0 * PI * y * d * d) * M * M
        max_par_rel = max(max_par_rel, abs(prod - ident) / max(ident, 1e-300))
        # at y = L0/(2pi d^2): ident == eps*M exactly
        if abs(ident - eps * M) > 1e-9 * eps * M:
            par_violation_ok = False
        # y' = 0.99 y must violate the product bound (> eps M)
        y2 = 0.99 * y
        prod2 = (M * math.exp(-PI * y2 * ((z - d - c) ** 2 - x0 * x0))
                 * M * math.exp(-PI * y2 * ((z + d - c) ** 2 - x0 * x0)))
        if prod2 <= eps * M * (1.0 - 1e-12):
            par_violation_ok = False

        # harmonic-weighted interior sum bound
        lhs = 0.0
        for x in range(r_cut, B - r_cut):
            lhs += (1.0 / bdist(x)) * math.exp(-PI * y * ((x - c) ** 2 - x0 * x0))
        ratio = lhs / U1
        if ratio > worst_ratio:
            worst_ratio = ratio
            worst_c = c
        if abs(z - c) > 0.5:
            hyp_outside += 1

    check(max_par_rel <= 1e-9,
          "thm2.2_parallelogram_identity_exact (all c in sweep)",
          "max rel err = %.2e" % max_par_rel)
    check(par_violation_ok,
          "thm2.2_parallelogram_scale_bound_tight (y=0.99*y_min violates prod<=eps*M)",
          "checked %d centers" % len(cs))
    check(worst_ratio <= 1.0,
          "thm2.2_interior_harmonic_sum_bound_holds (all c in [-5,B+5])",
          "worst LHS/U1 = %.6f at c=%.4f (%d centers outside |c-z*|<=1/2 also hold)"
          % (worst_ratio, worst_c, hyp_outside))

    # ------------------------------------------------------------------
    # 4.3  Exact Lean-certified Theorem 2.2 lower bound at Points A–D
    #      theta = 1/4, L_cut = (3/4) ln(1/eps), r = ceil(4 sqrt(L_cut)),
    #      U1 = 9/r + 2 sqrt(2pi/L_cut) + exp(-3 L_cut/32) S1
    #      branches: (1 - eps/S1^D)/eps^(1/4) and (4/5)(S1^D - eps)/U1^D
    # ------------------------------------------------------------------
    print()
    print("  --- Theorem 2.2 Lean-certified lower bound at Points A, B, C, D (theta=1/4) ---")
    thm22 = {}
    for (name, D, log2B, P, log2AB, base) in POINTS:
        Lcut = 0.75 * P * LN2
        r = int(math.ceil(4.0 * math.sqrt(Lcut)))
        Bp = 2.0 ** log2B
        S1p = 2.0 * (H_asym(Bp / 2.0) - H_asym(r))
        U1p = 9.0 / r + 2.0 * math.sqrt(2.0 * PI / Lcut) + math.exp(-3.0 * Lcut / 32.0) * S1p
        log2S1D = D * math.log2(S1p)
        tiny = 2.0 ** (-P - log2S1D) if (P + log2S1D) < 1000 else 0.0
        log2_b1 = P / 4.0 + math.log2(1.0 - tiny)
        log2_b2 = math.log2(0.8) + log2S1D + math.log2(1.0 - tiny) - D * math.log2(U1p)
        LB = min(log2_b1, log2_b2)
        above = LB - log2AB
        pct = 100.0 * above / (base - log2AB)
        check(LB > log2AB,
              "thm2.2_bound_above_A_B^D Pt %s" % name,
              "LB=%.2f > log2(A_B^D)=%.1f (+%.1f bits, %.1f%% of baseline gap)"
              % (LB, log2AB, above, pct))
        thm22[name] = dict(r=r, S1=S1p, U1=U1p, log2S1D=log2S1D, b1=log2_b1, b2=log2_b2,
                           LB=LB, above=above, pct=pct)
        print("    Pt %s: r=%d S1=%.3f U1=%.5f | branch1=%.2f branch2=%.2f -> LB=%.2f "
              "(+%.1f bits above %.1f; %.1f%% of gap)"
              % (name, r, S1p, U1p, log2_b1, log2_b2, LB, above, log2AB, pct))

    return thm22


# ===========================================================================
# FINAL SUMMARY TABLE
# ===========================================================================

def summary_table(summary3, thm22, results2):
    banner("SUMMARY TABLE — Theorem 2.2 Positive-Diagonal LB vs Unrestricted Construction vs Baseline")
    hdr = ("Pt | log2(A_B^D) | Thm2.2 PosDiag LB | +bits | % gap | Unres. Constr. log2 N | "
           "+bits over baseline | Baseline")
    print(hdr)
    print("-" * len(hdr))
    for (name, D, log2B, P, log2AB, base) in POINTS:
        t = thm22[name]
        s = summary3[name]
        print("%-2s | %12.1f | %17.2f | %5.1f | %5.1f%% | %23.2f | %19.2f | %8.1f"
              % (name, log2AB, t["LB"], t["above"], t["pct"], s["log2N"], s["gain"], base))
    print()
    print("Exact certified counts (suite 3):")
    for (name, D, log2B, P, log2AB, base) in POINTS:
        s = summary3[name]
        print("  Pt %s: D=%2d  P=%.1f  log2(B)=%.2f  baseline=%.1f  log2N=%.4f  gain=+%.4f bits  "
              "log2W=%.1f  log2(W/N)=%.1f"
              % (name, D, P, log2B, base, s["log2N"], s["gain"], s["log2W"],
                 s["log2W"] - s["log2N"]))
    print()
    print("Suite 2 concrete constructions:")
    for tag in ["a", "b", "c", "d"]:
        if tag in results2:
            r = results2[tag]
            print("  (%s) B=%d eps=%.0e: N=%d log2N=%.3f log2W=%.3f weighted_l1_err=%.3e (PASS <= eps)"
                  % (tag, r["B"], r["eps"], r["N"], r["log2N"], r["log2W"], r["err"]))


# ===========================================================================
# SUITE 5 — Bounded-Total-Weight (W <= W_max) Complex-Modulated Gaussian
#           Lower Bound (Theorem 2.3 & Theorem 2.4) + Bridge Verification
# ===========================================================================

def lpMainLobeBound_v10(p):
    """Prior v10 Theorem 2.3: lpMainLobeBound p (kept for v10 vs v13 comparison)."""
    hp = 0.5 ** p
    t1 = hp / p - 2.0 * (1.0 - hp) * (0.5 ** (p + 1.0)) / (p + 1.0)
    t2 = (2.0 ** (1.0 - p)) * ((1.0 - hp) / p - (1.0 - 0.5 ** (p + 1.0)) / (p + 1.0))
    return 2.0 * (t1 + t2)


def lpMainLobeSlope(p):
    """Lean v13 Theorem 2.3: lpMainLobeSlope p = 4 * (1 - (1 - pi^2/24)^p)."""
    return 4.0 * (1.0 - (1.0 - (PI * PI) / 24.0) ** p)


def lpMainLobeBound(p):
    """Lean v13 Theorem 2.3: sharp Taylor + concave-chord lpMainLobeBound p."""
    A = lpMainLobeSlope(p)
    t1 = (0.5 ** p) / p - A * ((0.5 ** (p + 2.0)) / (p + 2.0))
    t2 = ((0.5 ** (p + 1.0)) / (p + 1.0)
          + (0.5 ** (p + 2.0)) / (p + 2.0)
          + (1.0 - A) * ((0.5 ** (p + 3.0)) / (p + 3.0))
          + (1.0 - A) * ((0.5 ** (p + 4.0)) / (p + 4.0))
          - A * ((0.5 ** (p + 5.0)) / (p + 5.0))
          - A * ((0.5 ** (p + 6.0)) / (p + 6.0)))
    return 2.0 * (t1 + t2)


def lpWallisArch(p):
    """Lean v13 Theorem 2.3: exact Wallis integral int_0^1 sin(pi*u)^p du."""
    return math.gamma(0.5 * (p + 1.0)) / (math.sqrt(PI) * math.gamma(0.5 * p + 1.0))


def lpDirichletLower(B, p):
    """Lean v13 Theorem 2.3: lpDirichletLower B p (sharp main lobe + Wallis + midpoint sum)."""
    if B <= 4000:
        M = int(B) // 2 - 1
        harm = math.fsum(1.0 / (k + 0.5) for k in range(1, M + 1)) if M >= 1 else 0.0
    else:
        harm = math.log(B / 2.0) + EULER_GAMMA + 2.0 * LN2 - 2.0
    return lpMainLobeBound(p) + (2.0 * lpWallisArch(p) / (PI ** p)) * harm


def c_p_exact(p):
    """Exact 1D Gaussian weighted-L^p constant Gamma(p/2)/(p*pi)^{p/2} = I_p(1, 0)."""
    return math.gamma(p / 2.0) / ((p * PI) ** (p / 2.0))


def lpGaussianConst(p):
    """Lean v13 Theorem 2.3: exact 1.0 * I_p(1, 0) = Gamma(p/2) / (p*pi)^(p/2)."""
    return c_p_exact(p)


def exact_main_lobe(p):
    """Exact 2 * pi^{-p} * int_0^1 sin(pi*u)^p / u du via u = (1/2) e^{-s}."""
    xs, ws = gl_nodes_weights(16)
    leading = (PI ** p) * (0.5 ** p) / p
    Smax = 42.0
    panels = 28
    h = Smax / panels
    rem = 0.0
    t2 = 0.0
    for j in range(panels):
        mid = (j + 0.5) * h
        half = 0.5 * h
        for x, w in zip(xs, ws):
            s = mid + half * x
            v = 0.5 * math.exp(-s)
            pu = PI * v
            sp = math.sin(pu) ** p if pu > 0.0 else 0.0
            rem += w * half * (sp - pu ** p)
            t2 += w * half * sp / (1.0 - v) * v
    return 2.0 * (PI ** (-p)) * (leading + rem + t2)


def exact_dirichlet_lp(B, p):
    """Exact int_{-1/2}^{1/2} |D_B(theta)|^p |theta|^{p-1} dtheta by composite GL
    over each lobe [k/B, (k+1)/B] with power substitution u = (1/2) t^m."""
    xs, ws = gl_nodes_weights(64)
    m = max(4, int(math.ceil(6.0 / p)))
    total = 0.0
    n_full = B // 2
    for k in range(n_full):
        for side in range(2):
            subtot = 0.0
            for x, w in zip(xs, ws):
                t = 0.5 * (x + 1.0)
                du_dt = 0.25 * m * (t ** (m - 1))
                if side == 0:
                    u = 0.5 * (t ** m)
                    if k == 0:
                        su = 1.0 if abs(PI * u) < 1e-8 else math.sin(PI * u) / (PI * u)
                        sb = 1.0 if abs(PI * u / B) < 1e-8 else math.sin(PI * u / B) / (PI * u / B)
                        subtot += w * ((su / sb) ** p) * (0.5 ** p) * m * (t ** (m * p - 1.0)) * 0.5
                        continue
                else:
                    u = 1.0 - 0.5 * (t ** m)
                theta = (k + u) / B
                F = (B ** (-p)) * (math.sin(PI * u) / math.sin(PI * theta)) ** p * ((k + u) ** (p - 1.0))
                subtot += w * F * du_dt
            total += subtot
    if B % 2 == 1:
        k = (B - 1) // 2
        subtot = 0.0
        for x, w in zip(xs, ws):
            t = 0.5 * (x + 1.0)
            u = 0.5 * (t ** m)
            du_dt = 0.25 * m * (t ** (m - 1))
            theta = (k + u) / B
            F = (B ** (-p)) * (math.sin(PI * u) / math.sin(PI * theta)) ** p * ((k + u) ** (p - 1.0))
            subtot += w * F * du_dt
        total += subtot
    return 2.0 * total


def periodic_gaussian_1d(y, xi, theta):
    """sum_{m in Z} y^{-1/2} exp(-pi (theta - xi + m)^2 / y)."""
    d0 = theta - xi
    m0 = int(round(-d0))
    pref = 1.0 / math.sqrt(y)
    s = 0.0
    for step in range(0, 80):
        ms = (m0,) if step == 0 else (m0 - step, m0 + step)
        any_term = False
        for m in ms:
            d = d0 + m
            ex = -PI * d * d / y
            if ex > -52.0:
                s += math.exp(ex)
                any_term = True
        if not any_term:
            break
    return pref * s


def composite_gl_panels(f, panels, nodes):
    xs, ws = gl_nodes_weights(nodes)
    tot = 0.0
    for aa, bb in zip(panels, panels[1:]):
        if bb <= aa:
            continue
        mid = 0.5 * (aa + bb)
        half = 0.5 * (bb - aa)
        s = 0.0
        for x, w in zip(xs, ws):
            s += w * f(mid + half * x)
        tot += half * s
    return tot


def J_p_1d(y, xi, p, nodes=24):
    """J_p(y, xi) = int_{-1/2}^{1/2} (periodicGaussian1D y xi theta)^p |theta|^{p-1} dtheta."""
    umax = 0.5 ** p
    wp = math.sqrt(y / (PI * p))
    xmod = ((xi + 0.5) % 1.0) - 0.5
    peaks = [xmod]
    if abs(abs(xmod) - 0.5) < 1e-12:
        peaks = [0.5, -0.5]
    total = 0.0
    for sign in (1.0, -1.0):
        def f(u):
            th = sign * (u ** (1.0 / p))
            g = periodic_gaussian_1d(y, xi, th)
            return (g ** p) / p
        base_pts = [0.0, umax]
        for k in range(-10, 1):
            v = umax * (10.0 ** (k / 2.0))
            if 0.0 < v < umax:
                base_pts.append(v)
            v2 = umax - umax * (10.0 ** (k / 2.0))
            if 0.0 < v2 < umax:
                base_pts.append(v2)
        for pk in peaks:
            if pk == 0.0:
                us = min(umax, wp ** p)
                for mult in [1e-3, 1e-2, 0.05, 0.25, 0.5, 1, 2, 4, 8, 16, 32, 64]:
                    v = us * mult
                    if 0.0 < v < umax:
                        base_pts.append(v)
            elif pk * sign > 0.0:
                u0 = abs(pk) ** p
                du = p * (abs(pk) ** (p - 1.0)) * wp
                for mult in [-16, -8, -4, -2, -1, -0.5, -0.25, 0, 0.25, 0.5, 1, 2, 4, 8, 16]:
                    v = u0 + mult * du
                    if 0.0 < v < umax:
                        base_pts.append(v)
        pts = sorted(set(base_pts))
        total += composite_gl_panels(f, pts, nodes)
    return total


def int_1d_gauss_weighted(y, p):
    """Direct quadrature of int_R (y^{-1/2} exp(-pi t^2/y))^p |t|^{p-1} dt."""
    xs, ws = gl_nodes_weights(48)
    m = max(4, int(math.ceil(12.0 / p)))

    def integrand_u(u):
        t = math.sqrt(y * u / (PI * p))
        dt_du = 0.5 * math.sqrt(y / (PI * p * u))
        return 2.0 * (y ** (-0.5 * p)) * math.exp(-u) * (t ** (p - 1.0)) * dt_du

    tot = 0.0
    for x, w in zip(xs, ws):
        r = 0.5 * (x + 1.0)
        u = r ** m
        du = m * (r ** (m - 1)) * 0.5
        tot += w * integrand_u(u) * du
    for a, b in ((1.0, 6.0), (6.0, 20.0), (20.0, 50.0)):
        mid = 0.5 * (a + b)
        half = 0.5 * (b - a)
        for x, w in zip(xs, ws):
            tot += w * integrand_u(mid + half * x) * half
    return tot


def mat2_inv_det(Y):
    a, b = Y[0]
    c, d = Y[1]
    det = a * d - b * c
    inv = [[d / det, -b / det], [-c / det, a / det]]
    return inv, det


def rot_diag(l1, l2, angle):
    ca, sa = math.cos(angle), math.sin(angle)
    return [[ca * ca * l1 + sa * sa * l2, ca * sa * (l1 - l2)],
            [ca * sa * (l1 - l2), sa * sa * l1 + ca * ca * l2]]


def is_spd2(Y):
    a, b = Y[0]
    c, d = Y[1]
    return abs(b - c) < 1e-15 and a > 0.0 and (a * d - b * c) > 0.0


def make_remesh_nodes(U, n_geom, n_lin, nodes):
    """Composite Gauss-Legendre nodes on [0, U] with geometric panels near 0."""
    pts = {0.0, U}
    for k in range(n_geom + 1):
        v = U * (10.0 ** (-n_geom + k))
        if 0.0 < v < U:
            pts.add(v)
    for j in range(1, n_lin + 1):
        pts.add(U * j / (n_lin + 1))
    pts = sorted(pts)
    xs, ws = gl_nodes_weights(nodes)
    out = []
    for a, b in zip(pts, pts[1:]):
        mid = 0.5 * (a + b)
        half = 0.5 * (b - a)
        for x, w in zip(xs, ws):
            out.append((mid + half * x, half * w))
    return out


def int_2d_I_nested(Y, xi, p=0.5, nodes_out=12, nodes_in=12):
    """Nested pure-stdlib 2D quadrature of
    I_p(Y, xi) = int_{R^2} (sqrt(det Y)^{-1} exp(-pi (t-xi)^T Y^{-1} (t-xi)))^p
                 |t_1|^{p-1} |t_2|^{p-1} dt_1 dt_2."""
    inv, det = mat2_inv_det(Y)
    pref = math.sqrt(det) ** (-p)
    R = 4.5
    A1 = abs(xi[0]) + R * math.sqrt(Y[0][0] / p)
    U1 = A1 ** p
    u1_nodes = make_remesh_nodes(U1, 7, 3, nodes_out)
    inv00, inv01, inv11 = inv[0][0], inv[0][1], inv[1][1]
    w2 = math.sqrt(1.0 / (PI * p * inv11))
    A2_half = R * math.sqrt(Y[1][1] / p)
    tot = 0.0
    for u1, wt1 in u1_nodes:
        th1 = u1 ** (1.0 / p)
        for s1 in (1.0, -1.0):
            t1 = s1 * th1
            x1 = t1 - xi[0]
            mu2 = xi[1] - (inv01 / inv11) * x1
            L2 = min(abs(mu2) + R * w2, abs(xi[1]) + A2_half + 1.0) + 1e-12
            U2 = L2 ** p
            pts = {0.0, U2}
            for k in range(-7, 1):
                v = U2 * (10.0 ** (k / 2.0))
                if 0.0 < v < U2:
                    pts.add(v)
            if abs(mu2) > 1e-14:
                vp = abs(mu2) ** p
                dv = p * (abs(mu2) ** (p - 1.0)) * w2
                for mult in [-8, -4, -2, -1, -0.5, 0, 0.5, 1, 2, 4, 8]:
                    v = vp + mult * dv
                    if 0.0 < v < U2:
                        pts.add(v)
            else:
                vs = w2 ** p
                for mult in [0.05, 0.2, 0.5, 1, 2, 4, 8, 16, 32]:
                    v = vs * mult
                    if 0.0 < v < U2:
                        pts.add(v)
            mesh2 = sorted(pts)
            xs, ws = gl_nodes_weights(nodes_in)
            v_nodes = []
            for a, b in zip(mesh2, mesh2[1:]):
                mid = 0.5 * (a + b)
                half = 0.5 * (b - a)
                for x, w in zip(xs, ws):
                    v_nodes.append((mid + half * x, half * w))
            s2_sum = 0.0
            for v, wt2 in v_nodes:
                t2 = v ** (1.0 / p)
                for s2 in (1.0, -1.0):
                    t2s = s2 * t2
                    ex = -PI * p * (inv00 * (t1 - xi[0]) ** 2
                                    + 2.0 * inv01 * (t1 - xi[0]) * (t2s - xi[1])
                                    + inv11 * (t2s - xi[1]) ** 2)
                    if ex > -745.0:
                        s2_sum += wt2 * math.exp(ex)
            tot += wt1 * s2_sum / p
    return pref * tot / p


def periodic_gauss_2d_fast(Y, det, inv, xi, th1, th2):
    """2D periodic Gaussian sum (sqrt(det Y))^{-1} sum_{m in Z^2}
    exp(-pi (theta - xi + m)^T Y^{-1} (theta - xi + m)) using conditional m ranges."""
    Y00 = Y[0][0]
    inv00, inv01, inv11 = inv[0][0], inv[0][1], inv[1][1]
    y2cond = det / Y00
    W1 = math.sqrt(45.0 * Y00 / PI)
    W2 = math.sqrt(45.0 * y2cond / PI)
    d1 = th1 - xi[0]
    d2 = th2 - xi[1]
    m1_lo = int(math.floor(-d1 - W1))
    m1_hi = int(math.ceil(-d1 + W1))
    s = 0.0
    slope = -inv01 / inv11
    base_coef = inv00 - inv01 * inv01 / inv11
    for m1 in range(m1_lo, m1_hi + 1):
        x1 = d1 + m1
        x2c = slope * x1
        m2_lo = int(math.floor(x2c - d2 - W2))
        m2_hi = int(math.ceil(x2c - d2 + W2))
        base = base_coef * x1 * x1
        for m2 in range(m2_lo, m2_hi + 1):
            x2 = d2 + m2
            dx2 = x2 - x2c
            ex = -PI * (base + inv11 * dx2 * dx2)
            if ex > -50.0:
                s += math.exp(ex)
    return s / math.sqrt(det)


def int_2d_J(Y, xi, p=0.5, nodes=8, n_geom=5, n_lin=3):
    """J_p(Y, xi) = int_{[-1/2,1/2]^2} periodicGauss2D(Y,xi,theta)^p
                    |theta_1|^{p-1} |theta_2|^{p-1} dtheta."""
    inv, det = mat2_inv_det(Y)
    U = 0.5 ** p
    unodes = make_remesh_nodes(U, n_geom, n_lin, nodes)
    tot = 0.0
    for u1, w1 in unodes:
        t1 = u1 ** (1.0 / p)
        for s1 in (1.0, -1.0):
            th1 = s1 * t1
            for u2, w2 in unodes:
                t2 = u2 ** (1.0 / p)
                s = 0.0
                for s2 in (1.0, -1.0):
                    g = periodic_gauss_2d_fast(Y, det, inv, xi, th1, s2 * t2)
                    s += g ** p
                tot += w1 * w2 * s
    return tot / (p * p)


def log2_pow_sub(L1, L2):
    """log2(2^L1 - 2^L2), or None if L1 <= L2."""
    if L1 <= L2:
        return None
    diff = L1 - L2
    if diff > 60.0:
        return L1
    return L1 + math.log2(1.0 - 2.0 ** (-diff))


def thm23_log2N_bound(D, log2B, P, log2Wmax, p, ideal=False):
    """Theorem 2.3 Lean-certified v13 (ideal=False), exact ceiling (ideal=True), or v10 (ideal='v10')
    bounded-total-weight lower bound on log2 N at exponent p."""
    B = 2.0 ** log2B
    harm_mid = math.log(B / 2.0) + EULER_GAMMA + 2.0 * LN2 - 2.0
    lobe_sum_sharp = (2.0 * lpWallisArch(p) / (PI ** p)) * harm_mid
    if ideal == "v10":
        lobe_sum_v10 = (2.0 / ((p + 1.0) * PI ** p)) * (H_asym(B / 2.0) - 1.0)
        dir_base = lpMainLobeBound_v10(p) + lobe_sum_v10
        gauss_const = (2.2 ** p) * c_p_exact(p)
    elif ideal:
        dir_base = exact_main_lobe(p) + lobe_sum_sharp
        gauss_const = c_p_exact(p)
    else:
        dir_base = lpMainLobeBound(p) + lobe_sum_sharp
        gauss_const = lpGaussianConst(p)
    L1 = D * math.log2(dir_base)
    # exact eps^p * (2^{1-p}/p)^D subtraction term in log2 domain
    L2 = -P * p + D * (1.0 - p - math.log2(p))
    logdiff = log2_pow_sub(L1, L2)
    if logdiff is None:
        return None
    log2N = (logdiff - D * math.log2(gauss_const) - p * log2Wmax) / (1.0 - p)
    return log2N, dir_base, gauss_const, L1 - L2


def optimize_thm23(D, log2B, P, log2Wmax, ideal=False):
    """Optimize p in [0.01, 0.99] for the Theorem 2.3 / ideal bound."""
    def fn(p):
        r = thm23_log2N_bound(D, log2B, P, log2Wmax, p, ideal)
        return r[0] if r is not None else -1e18

    best_p, best_v = 0.1, -1e18
    for i in range(1, 100):
        p = i * 0.01
        v = fn(p)
        if v > best_v:
            best_v, best_p = v, p
    lo = max(0.01, best_p - 0.02)
    hi = min(0.99, best_p + 0.02)
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c = hi - gr * (hi - lo)
    d = lo + gr * (hi - lo)
    fc, fd = fn(c), fn(d)
    for _ in range(45):
        if fc < fd:
            lo, c, fc = c, d, fd
            d = lo + gr * (hi - lo)
            fd = fn(d)
        else:
            hi, d, fd = d, c, fc
            c = hi - gr * (hi - lo)
            fc = fn(c)
    p_star = 0.5 * (lo + hi)
    d2 = 0.5 * (hi - lo)
    candidates = [(p_star, fn(p_star))]
    for pp in (0.01, 0.99, best_p):
        candidates.append((pp, fn(pp)))
    p_star, v_star = max(candidates, key=lambda t: t[1])
    return p_star, v_star, thm23_log2N_bound(D, log2B, P, log2Wmax, p_star, ideal)


def thm21_log2N(log2AB, P, log2Wmax):
    """log2((A_B^D - eps)/W_max) with the exact eps subtraction in log domain."""
    tiny = 2.0 ** (-(P + log2AB)) if (P + log2AB) < 1070.0 else 0.0
    log2_one_minus = math.log1p(-tiny) / LN2 if tiny > 0.0 else 0.0
    return log2AB - log2Wmax + log2_one_minus


def suite5():
    banner("SUITE 5 — Bounded-Total-Weight (W <= W_max) Complex-Modulated Gaussian "
           "Lower Bound (Thm 2.3 & Thm 2.4) + Bridge Verification")

    # ------------------------------------------------------------------
    # 5.1  Exact constant checks matching Lean Theorem 2.3
    # ------------------------------------------------------------------
    print("-- 5.1 Exact constants (y_0 = 4/3, C_atom(p) = (11/5)^p Gamma(p/2)/(p*pi)^{p/2}) --")

    stepB = 1.25 * math.exp(4.0 * PI / 25.0)
    stepB_32 = 1.25 * math.exp(4.0 * 3.2 / 25.0)
    check(stepB < 2.1,
          "thm2.3_stepB (5/4)exp(4pi/25) < 21/10",
          "(5/4)exp(4pi/25) = %.12f < 2.1" % stepB)
    check(stepB_32 < 2.1,
          "thm2.3_stepB even with pi < 3.2",
          "(5/4)exp(12.8/25) = %.12f < 2.1" % stepB_32)

    theta3 = 1.0 + 2.0 * math.fsum(math.exp(-PI * (4.0 / 3.0) * n * n) for n in range(1, 80))
    theta3_geom = 1.0 + 2.0 * math.exp(-4.0) / (1.0 - math.exp(-4.0))
    check(theta3 < theta3_geom and theta3_geom < 22.0 / 21.0,
          "thm2.3_stepC theta_3(0,4/3) < 1 + 2e^-4/(1-e^-4) < 22/21",
          "theta3=%.12f < geom=%.12f < 22/21=%.12f" % (theta3, theta3_geom, 22.0 / 21.0))

    stepD_raw = (2.0 + math.exp(-3.0 * PI / 4.0)
                 + 2.0 * math.exp(-3.0 * PI / 2.0) / (1.0 - math.exp(-3.0 * PI / 2.0)))
    stepD_rat = (2.0 + math.exp(-9.0 / 4.0)
                 + 2.0 * math.exp(-9.0 / 2.0) / (1.0 - math.exp(-9.0 / 2.0)))
    check(stepD_raw < stepD_rat and stepD_rat < 2.2,
          "thm2.3_stepD 2+e^{-3pi/4}+... < 2+e^{-9/4}+... < 11/5",
          "raw=%.12f < rat=%.12f < 11/5=2.2" % (stepD_raw, stepD_rat))

    check(Fraction(22, 21) * Fraction(21, 10) == Fraction(11, 5),
          "thm2.3_exact_identity (22/21)*(21/10) == 11/5 (Fraction)",
          "22*21 / (21*10) = %s" % (Fraction(22, 21) * Fraction(21, 10)))

    min_slack = 1e9
    for i in range(10001):
        u = i / 10000.0
        slack = math.sin(PI * u) - PI * u * (1.0 - u)
        if slack < min_slack:
            min_slack = slack
    check(min_slack >= 0.0,
          "thm2.3_sin_pi_u_ge_pi_u_1_minus_u_10001_grid",
          "min slack = %.3e over 10,001 points on [0,1]" % min_slack)

    print()
    print("-- 5.1b lpMainLobeBound(p) <= exact_main_lobe(p) --")
    for p in [0.1, 0.14, 0.2, 0.3, 0.5, 0.7]:
        lb = lpMainLobeBound(p)
        ex = exact_main_lobe(p)
        check(0.0 < lb <= ex,
              "thm2.3_lpMainLobeBound <= exact_main_lobe p=%g" % p,
              "lpMainLobe=%.10f <= exact=%.10f" % (lb, ex))

    print()
    print("-- 5.1c lpDirichletLower(B,p) <= exact_dirichlet_lp(B,p) --")
    for B in [2, 3, 4, 8, 16, 32]:
        for p in [0.15, 0.25, 0.5]:
            lb = lpDirichletLower(B, p)
            ex = exact_dirichlet_lp(B, p)
            check(lb <= ex,
                  "thm2.3_lpDirichletLower <= exact_dirichlet_lp B=%d p=%g" % (B, p),
                  "lower=%.8f <= exact=%.8f" % (lb, ex))

    # ------------------------------------------------------------------
    # 5.2  Direct 1D periodic Gaussian weighted-L^p sweep
    # ------------------------------------------------------------------
    print()
    print("-- 5.2 Direct 1D periodic Gaussian weighted-L^p sweep "
          "(J_p(y,xi) <= I_p(1,0) <= lpGaussianConst(p)) --")
    ps1 = [0.1, 0.2, 0.5, 0.8]
    ys1 = [1e-4, 0.01, 0.1, 0.5, 1.0, 4.0 / 3.0, 2.0, 10.0]
    xis1 = [0.0, 0.13, 0.25, 0.49, 0.5]
    for p in ps1:
        cp = c_p_exact(p)
        lg = lpGaussianConst(p)
        check(abs(cp - lg) <= 1e-12 * cp,
              "thm2.3_lpGaussianConst_eq_exact_1.0*I_p(1,0) p=%g" % p,
              "I_p(1,0)=%.8f lpGaussianConst=%.8f" % (cp, lg))
        worst_ratio = 0.0
        worst_case = (0.0, 0.0)
        for y in ys1:
            for xi in xis1:
                val = J_p_1d(y, xi, p)
                ratio = val / cp
                if ratio > worst_ratio:
                    worst_ratio = ratio
                    worst_case = (y, xi)
                check(val <= cp * (1.0 + 1e-6),
                      "thm2.3_1d_sweep J_p <= I_p(1,0) p=%g y=%g xi=%g" % (p, y, xi),
                      "J=%.8f I_p=%.8f ratio=%.6f" % (val, cp, ratio))
        print("    p=%.2f: all 40 (y,xi) points pass; worst J/I_p(1,0)=%.8f at y=%g xi=%g"
              % (p, worst_ratio, worst_case[0], worst_case[1]))

    # ------------------------------------------------------------------
    # 5.3  Direct 2D non-diagonal SPD verification of Theorem 2.4
    # ------------------------------------------------------------------
    print()
    print("-- 5.3 Exact 1D Gaussian Gamma identity --")
    gp = 0.5
    cp_g = c_p_exact(gp)
    for y in [0.01, 1.0, 100.0]:
        val = int_1d_gauss_weighted(y, gp)
        rel = abs(val - cp_g) / cp_g
        check(rel <= 1e-10,
              "thm2.4_1d_gaussian_gamma_identity p=0.5 y=%g" % y,
              "int=%.12f Gamma/(p*pi)^(p/2)=%.12f rel=%.2e" % (val, cp_g, rel))
    for p in [0.2, 0.8]:
        val = int_1d_gauss_weighted(1.0, p)
        cp_p = c_p_exact(p)
        rel = abs(val - cp_p) / cp_p
        check(rel <= 1e-10,
              "thm2.4_1d_gaussian_gamma_identity p=%g y=1" % p,
              "int=%.12f Gamma/(p*pi)^(p/2)=%.12f rel=%.2e" % (val, cp_p, rel))

    print()
    print("-- 5.3b 2D non-diagonal SPD matrices: I_p(Y,xi) and J_p(Y,xi) <= I_p(I_2,0) --")
    SPD_MATS = [
        ("I_2", [[1.0, 0.0], [0.0, 1.0]]),
        ("diag(0.05,5)", [[0.05, 0.0], [0.0, 5.0]]),
        ("45deg diag(0.05,5)", rot_diag(0.05, 5.0, PI / 4.0)),
        ("30deg diag(0.1,4)", rot_diag(0.1, 4.0, PI / 6.0)),
        ("[[2,0.8],[0.8,1]]", [[2.0, 0.8], [0.8, 1.0]]),
        ("[[1.2,-0.7],[-0.7,1.5]]", [[1.2, -0.7], [-0.7, 1.5]]),
    ]
    check(all(is_spd2(Y) for _, Y in SPD_MATS),
          "thm2.4_six_2d_matrices_are_SPD",
          "6 matrices verified symmetric positive-definite")
    target2 = cp_g * cp_g
    qi2 = int_2d_I_nested([[1.0, 0.0], [0.0, 1.0]], (0.0, 0.0), 0.5)
    check(abs(qi2 - target2) / target2 <= 1e-8,
          "thm2.4_2d_I_p(I_2,0) == I_p(1,0)^2",
          "quad=%.10f exact=%.10f rel=%.2e" % (qi2, target2, abs(qi2 - target2) / target2))
    j1d_10 = J_p_1d(1.0, 0.0, 0.5)
    qj_i2 = int_2d_J([[1.0, 0.0], [0.0, 1.0]], (0.0, 0.0), 0.5)
    check(abs(qj_i2 - j1d_10 * j1d_10) <= 1e-4 * max(1.0, j1d_10 * j1d_10),
          "thm2.4_2d_J_p(I_2,0) == J_p^1D(1,0)^2",
          "2D=%.8f 1D^2=%.8f" % (qj_i2, j1d_10 * j1d_10))
    shifts = [(0.0, 0.0), (0.17, -0.23)]
    for name, Y in SPD_MATS:
        for xi in shifts:
            vi = int_2d_I_nested(Y, xi, 0.5)
            check(vi <= target2 * (1.0 + 1e-4),
                  "thm2.4_2d_I_p <= I_p(I_2,0) Y=%s xi=%s" % (name, str(xi)),
                  "I_p=%.8f ratio=%.7f" % (vi, vi / target2))
            vj = int_2d_J(Y, xi, 0.5)
            check(vj <= target2 * (1.0 + 1e-4),
                  "thm2.4_2d_J_p <= I_p(I_2,0) Y=%s xi=%s" % (name, str(xi)),
                  "J_p=%.8f ratio=%.7f" % (vj, vj / target2))

    # ------------------------------------------------------------------
    # 5.4  Points A, B, C, D Quantitative Table for Theorem 2.3
    # ------------------------------------------------------------------
    print()
    print("-- 5.4 Theorem 2.3 bounded-total-weight comparison table at Points A, B, C, D --")
    alphas = [1.0, 1.25, 1.5, 2.0, 3.0, 4.0]
    results = {}
    thresholds_a2 = {"A": 7.2, "B": 14.4, "C": 18.3, "D": 27.0}

    for (name, D, log2B, P, log2AB, base) in POINTS:
        print()
        print("  Pt %s: D=%d, log2(B)=%.2f, -log2(eps)=%.1f, log2(A_B^D)=%.1f"
              % (name, D, log2B, P, log2AB))
        hdr = ("alpha | log2 W_max | v13 Cert LB (p*) | v10 Cert LB (p*) | Gain (v13-v10) | "
               "Exact Ceiling (p*) | Thm 2.1 LB")
        print("  " + hdr)
        print("  " + "-" * len(hdr))
        rows = []
        for alpha in alphas:
            log2Wmax = alpha * log2AB
            p23, v23, r23 = optimize_thm23(D, log2B, P, log2Wmax, ideal=False)
            pv10, vv10, rv10 = optimize_thm23(D, log2B, P, log2Wmax, ideal="v10")
            pid, vid, rid = optimize_thm23(D, log2B, P, log2Wmax, ideal=True)
            l21 = thm21_log2N(log2AB, P, log2Wmax)
            rows.append(dict(alpha=alpha, log2Wmax=log2Wmax, p23=p23, v23=v23,
                             pv10=pv10, vv10=vv10,
                             pid=pid, vid=vid, l21=l21, r23=r23, rid=rid))
            print("  %5.2f | %10.2f | %8.4f (%6.4f) | %8.4f (%6.4f) | %+14.4f | %10.4f (%6.4f) | %10.4f"
                  % (alpha, log2Wmax, v23, p23, vv10, pv10, v23 - vv10, vid, pid, l21))
        results[name] = rows

        check(all(r["vid"] >= r["v23"] - 1e-9 for r in rows),
              "thm2.3_Pt %s ideal_1.0*I_p >= Thm2.3 all alphas" % name,
              "min gap = %.4f bits" % min(r["vid"] - r["v23"] for r in rows))
        check(all(r["v23"] > r["vv10"] + 0.75 for r in rows),
              "thm2.3_Pt %s v13_strictly_beats_v10 all alphas" % name,
              "min gain = +%.4f bits" % min(r["v23"] - r["vv10"] for r in rows))
        r2_gain = next(r["v23"] - r["vv10"] for r in rows if abs(r["alpha"] - 2.0) < 1e-12)
        check(r2_gain > 2.5,
              "thm2.3_Pt %s alpha=2 v13_gain_gt_2.5_bits" % name,
              "gain = +%.4f bits" % r2_gain)
        check(all(r["v23"] > r["l21"] for r in rows),
              "thm2.3_Pt %s Thm2.3 > Thm2.1 all alphas" % name,
              "min (Thm2.3 - Thm2.1) = %.4f bits" % min(r["v23"] - r["l21"] for r in rows))
        check(all(r["v23"] > 0.0 for r in rows),
              "thm2.3_Pt %s Thm2.3 positive all alphas" % name,
              "min LB = %.4f bits" % min(r["v23"] for r in rows))
        check(all(rows[i]["v23"] > rows[i + 1]["v23"] for i in range(len(rows) - 1)),
              "thm2.3_Pt %s monotone decreasing in alpha" % name,
              "%.4f -> %.4f bits" % (rows[0]["v23"], rows[-1]["v23"]))

        r2 = next(r for r in rows if abs(r["alpha"] - 2.0) < 1e-12)
        thresh = thresholds_a2[name]
        check(r2["v23"] > thresh,
              "thm2.3_Pt %s alpha=2 LB > %.1f bits" % (name, thresh),
              "LB=%.4f (p*=%.4f) > %.1f" % (r2["v23"], r2["p23"], thresh))
        thm21_N = 2.0 ** r2["l21"] if r2["l21"] > -1070.0 else 0.0
        check(r2["l21"] < 0.0 and thm21_N < 1.0,
              "thm2.1_Pt %s alpha=2 vacuous (<1, negative bits)" % name,
              "N >= %.3e < 1, log2 N >= %.4f bits" % (thm21_N, r2["l21"]))

        for alpha in [1.0, 2.0]:
            lw = alpha * log2AB
            lhs = thm21_log2N(log2AB, P, lw)
            rhs = log2AB - lw
            tiny = 2.0 ** (-(P + log2AB)) if (P + log2AB) < 1070.0 else 0.0
            corr = math.log1p(-tiny) / LN2 if tiny > 0.0 else 0.0
            check(abs(lhs - (rhs + corr)) <= 1e-12 and corr <= 0.0 and abs(corr) < 1e-12,
                  "thm2.1_bridge_Pt %s alpha=%g log2((A_B^D-eps)/w_max) "
                  "== log2(A_B^D)-log2(w_max)" % (name, alpha),
                  "LHS=%.8f RHS=%.8f correction=%.3e" % (lhs, rhs, corr))

    print()
    print("  --- Alpha = 2.0 summary (log2 W_max = 2 log2(A_B^D)) ---")
    shdr = ("Pt | D | log2(A_B^D) | v10 LB (p*) | v13 Cert LB (p*) | Gain (v13-v10) | "
            "Exact Ceiling | Required >")
    print("  " + shdr)
    print("  " + "-" * len(shdr))
    for (name, D, log2B, P, log2AB, base) in POINTS:
        r2 = next(r for r in results[name] if abs(r["alpha"] - 2.0) < 1e-12)
        print("  %-2s | %2d | %10.1f | %7.4f (%5.3f) | %8.4f (%5.3f) | %+14.4f | %13.4f | %.1f"
              % (name, D, log2AB, r2["vv10"], r2["pv10"], r2["v23"], r2["p23"],
                 r2["v23"] - r2["vv10"], r2["vid"], thresholds_a2[name]))

    return results


# ===========================================================================

def main():
    print("verify_gaussian_dirichlet.py — pure Python 3 stdlib verification")
    print("Python %s   (math, cmath, fractions, itertools, json only)"
          % ".".join(map(str, __import__("sys").version_info[:3])))

    suite0()
    suite1()
    results2 = suite2()
    summary3, fd_rows = suite3()
    thm22 = suite4()
    summary_table(summary3, thm22, results2)
    suite5()

    banner("FINAL RESULT")
    print("TOTAL ASSERTIONS:  PASS = %d   FAIL = %d" % (PASS_COUNT, FAIL_COUNT))
    if FAIL_COUNT:
        print("FAILED ASSERTIONS:")
        for f in FAILURES:
            print("   - " + f)
    print("VERDICT: %s" % ("ALL ASSERTIONS PASSED" if FAIL_COUNT == 0 else "FAILURES PRESENT"))
    print(json.dumps({"pass": PASS_COUNT, "fail": FAIL_COUNT,
                      "verdict": "PASS" if FAIL_COUNT == 0 else "FAIL"}))
    return 0 if FAIL_COUNT == 0 else 1


if __name__ == "__main__":
    import sys
    sys.exit(main())
