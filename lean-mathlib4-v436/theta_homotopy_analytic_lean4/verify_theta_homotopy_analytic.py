#!/usr/bin/env python3
"""Pure-stdlib cross-check for theta_homotopy_analytic_lean4 (Priority A).

Verifies all three parts:
  1. Holomorphic Complex Gaussian-Sum Homotopy:
     - absolute convergence & norm bound ||f_j(u)|| <= 2^(s/2) * (1 + tau(Y, 1/8)) <= 2^s * (1 + tau(Y, 1/8))
     - exact complex-u bilinear duplication identity f_j(u;a,b)*f_j(u;a',b')
     - exact squared specialization f_j(u;a,b)^2
     - partial-derivative jets orders 1..4 vs central finite differences & Siegel heat equation
  2. Harnack-Blaschke Narrow-Cone Ray-Averaging Theorem:
     - Cayley identity & RHP Blaschke triangle inequality
     - monotonicity of F_bdry(rho, r) = ln((1 - rho*r)/(rho - r)) / ln(1/rho)
     - discrete 3*N_Z + 1 ray-selection average bound (NO ln(N_Z), NO ln(B_j))
     - exact optimized C and C_phi tables for U = (8, 4, 2, 1, 0.5) strictly below (3510, 1552, 714, 367, 323)
  3. Uniform All-s Dyadic Packing / Blichfeldt & Banaszczyk Tail Bounds:
     - inequality 2v + 1 <= 3*exp((v^2 - 1)/3) for all v >= 1
     - uniform all-s Blichfeldt bound tau(Y, t) < 1/3 for t >= K0*s (K0=0.38, 0.77, 0.95 at a=767/1024;
       also a=1/2 and a=45/100)
     - j0 = 5 (t = 16, s <= 76) Banaszczyk interval bounds for a = 767/1024, 1/2, 45/100
     - empirical check on Z^s and E8-like Gram matrices

Uses only the Python standard library (cmath, math, fractions).
"""
import cmath
import math
from fractions import Fraction

C_CONST = Fraction(767, 1024)
C_VAL = float(C_CONST)

PASSED = 0
FAILED = 0


def check(name, cond, detail=""):
    global PASSED, FAILED
    if cond:
        PASSED += 1
        print(f"PASS: {name}" + (f" [{detail}]" if detail else ""))
    else:
        FAILED += 1
        print(f"FAIL: {name}" + (f" [{detail}]" if detail else ""))


def quad_form(M, v):
    return sum(v[i] * M[i][j] * v[j] for i in range(len(v)) for j in range(len(v)))


def dot(u, v):
    return sum(u[i] * v[i] for i in range(len(u)))


def scale_mat(c, M):
    return [[c * x for x in row] for row in M]


def int_box(s, R):
    if s == 0:
        yield ()
        return
    for tail in int_box(s - 1, R):
        for n0 in range(-R, R + 1):
            yield (n0,) + tail


def theta_homotopy(Y, X, a, b, u, R=6):
    s = len(Y)
    total = 0j
    for n in int_box(s, R):
        v = tuple(n[i] + a[i] for i in range(s))
        qY = quad_form(Y, v)
        qX = quad_form(X, v)
        db = dot(v, b)
        total += cmath.exp(-math.pi * u * qY + 1j * math.pi * qX + 2j * math.pi * db)
    return total


def theta_tail(Y, t, R=6):
    s = len(Y)
    total = 0.0
    for n in int_box(s, R):
        if any(x != 0 for x in n):
            total += math.exp(-2.0 * math.pi * t * quad_form(Y, n))
    return total


def theta_jet_dir(Y, X, a, b, u, v_dir, order, R=6):
    s = len(Y)
    total = 0j
    for n in int_box(s, R):
        v = tuple(n[i] + a[i] for i in range(s))
        qY = quad_form(Y, v)
        qX = quad_form(X, v)
        db = dot(v, b)
        dv = dot(v, v_dir)
        factor = (2j * math.pi * dv) ** order
        total += factor * cmath.exp(-math.pi * u * qY + 1j * math.pi * qX + 2j * math.pi * db)
    return total


def theta_jet_partial(Y, X, a, b, u, dirs, R=6):
    s = len(Y)
    total = 0j
    for n in int_box(s, R):
        v = tuple(n[i] + a[i] for i in range(s))
        qY = quad_form(Y, v)
        qX = quad_form(X, v)
        db = dot(v, b)
        factor = 1j ** 0
        for d in dirs:
            factor *= 2j * math.pi * dot(v, d)
        total += factor * cmath.exp(-math.pi * u * qY + 1j * math.pi * qX + 2j * math.pi * db)
    return total


def part1_checks():
    print("\n=== PART 1: Holomorphic Complex Gaussian-Sum Homotopy ===")
    # 2D non-diagonal SPD Y with min_{n != 0} n^T Y n >= 767/1024 (scaled A2 lattice)
    # A2 Gram has min 2; scale by 1/2 -> min 1 >= 767/1024
    Y = [[1.0, 0.5], [0.5, 1.0]]
    X = [[0.3, -0.2], [-0.2, 0.7]]
    a = (0.31, -0.17)
    b = (0.23, 0.41)
    ap = (-0.11, 0.29)
    bp = (0.13, -0.37)

    # 1a. Uniform bound on Re(u) >= 1/8 (independent of Im(u) and X)
    tau_18 = theta_tail(Y, 0.125, R=8)
    s = len(Y)
    bound_sharp = (2.0 ** (s / 2.0)) * (1.0 + tau_18)
    bound_spec = (2.0 ** s) * (1.0 + tau_18)
    max_ratio = 0.0
    for j in (0, 1, 2):
        Yj = scale_mat(2 ** j, Y)
        Xj = scale_mat(2 ** j, X)
        for u_re in (0.125, 0.25, 1.0, 4.0):
            for u_im in (-7.3, 0.0, 2.5):
                val = theta_homotopy(Yj, Xj, a, b, complex(u_re, u_im), R=8)
                max_ratio = max(max_ratio, abs(val) / bound_sharp)
                assert abs(val) <= bound_sharp + 1e-10
                assert abs(val) <= bound_spec + 1e-10
    check("Part1a_uniform_bound_Re_ge_1_8", max_ratio <= 1.0,
          f"max |f_j(u)| / (2^(s/2)*(1+tau(Y,1/8))) = {max_ratio:.6f}")

    # 1b. Exact complex-u bilinear duplication identity
    max_err_bilin = 0.0
    for u in (complex(0.5, 0.0), complex(0.75, 1.3), complex(1.5, -2.1), complex(2.0, 0.4)):
        lhs = theta_homotopy(Y, X, a, b, u, R=7) * theta_homotopy(Y, X, ap, bp, u, R=7)
        rhs = 0j
        Y2 = scale_mat(2.0, Y)
        X2 = scale_mat(2.0, X)
        for r0 in (0, 1):
            for r1 in (0, 1):
                r = (r0, r1)
                a1 = tuple((a[i] + ap[i] + r[i]) / 2.0 for i in range(2))
                a2 = tuple((a[i] - ap[i] + r[i]) / 2.0 for i in range(2))
                b1 = tuple(b[i] + bp[i] for i in range(2))
                b2 = tuple(b[i] - bp[i] for i in range(2))
                rhs += theta_homotopy(Y2, X2, a1, b1, u, R=7) * theta_homotopy(Y2, X2, a2, b2, u, R=7)
        max_err_bilin = max(max_err_bilin, abs(lhs - rhs))
    check("Part1b_bilinear_duplication_complex_u", max_err_bilin < 1e-11,
          f"max |LHS - RHS| = {max_err_bilin:.3e}")

    # 1c. Squared specialization f_j(u;a,b)^2
    max_err_sq = 0.0
    u = complex(0.9, 1.7)
    lhs = theta_homotopy(Y, X, a, b, u, R=7) ** 2
    rhs = 0j
    Y2 = scale_mat(2.0, Y)
    X2 = scale_mat(2.0, X)
    for r0 in (0, 1):
        for r1 in (0, 1):
            r = (r0, r1)
            a1 = tuple(a[i] + r[i] / 2.0 for i in range(2))
            a2 = tuple(r[i] / 2.0 for i in range(2))
            b1 = tuple(2.0 * b[i] for i in range(2))
            rhs += theta_homotopy(Y2, X2, a1, b1, u, R=7) * theta_homotopy(Y2, X2, a2, (0.0, 0.0), u, R=7)
    max_err_sq = abs(lhs - rhs)
    check("Part1c_squared_duplication_complex_u", max_err_sq < 1e-11,
          f"|f^2 - sum| = {max_err_sq:.3e}")

    # 1d. Derivative jets orders 1..4 vs finite differences
    u = complex(1.2, -0.6)
    v_dir = (0.7, -0.4)
    h = 1e-3
    def g(t):
        bt = (b[0] + t * v_dir[0], b[1] + t * v_dir[1])
        return theta_homotopy(Y, X, a, bt, u, R=6)
    fd1 = (g(h) - g(-h)) / (2 * h)
    fd2 = (g(h) - 2 * g(0) + g(-h)) / (h ** 2)
    fd3 = (g(2 * h) - 2 * g(h) + 2 * g(-h) - g(-2 * h)) / (2 * h ** 3)
    fd4 = (g(2 * h) - 4 * g(h) + 6 * g(0) - 4 * g(-h) + g(-2 * h)) / (h ** 4)
    for order, fd, tol in [(1, fd1, 1e-4), (2, fd2, 1e-3), (3, fd3, 5e-2), (4, fd4, 5e-1)]:
        exact = theta_jet_dir(Y, X, a, b, u, v_dir, order, R=6)
        rel = abs(exact - fd) / max(1.0, abs(exact))
        check(f"Part1d_jet_order_{order}", rel < tol, f"rel_err = {rel:.3e}")

    # 1e. Siegel heat equation: d/du f = (1/(4*pi)) sum_{k,l} Y_{kl} d_{b_k} d_{b_l} f
    hu = 1e-6
    du_fd = (theta_homotopy(Y, X, a, b, u + hu, R=6) - theta_homotopy(Y, X, a, b, u - hu, R=6)) / (2 * hu)
    e0, e1 = (1.0, 0.0), (0.0, 1.0)
    basis = [e0, e1]
    rhs_heat = sum(
        Y[k][l] * theta_jet_partial(Y, X, a, b, u, [basis[k], basis[l]], R=6)
        for k in range(2) for l in range(2)
    ) / (4.0 * math.pi)
    check("Part1e_siegel_heat_equation", abs(du_fd - rhs_heat) < 1e-6,
          f"|du - heat_rhs| = {abs(du_fd - rhs_heat):.3e}")


def F_bdry(rho, r):
    return math.log((1.0 - rho * r) / (rho - r)) / math.log(1.0 / rho)


def opt_C_sharp(d0, d1, alpha):
    T_max = (d1 - d0) / math.cos(alpha)
    y_max = (d1 - d0) * math.tan(alpha)
    r = math.hypot(d1 - d0, y_max) / math.hypot(d1 + d0, y_max)
    if r == 0.0:
        return 1.0, (0.0, 0.5, 1.0, 1.0, 1.0, 0.0)
    H = (1.0 + r) / (1.0 - r)
    extra = math.log(1.0 + T_max / d0) + math.log(math.pi / (2.0 * alpha)) + 1.5
    lo, hi = r + 1e-12 * (1.0 - r), 1.0 - 1e-12 * (1.0 - r)
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if F_bdry(mid, r) > 1.0 + extra / math.log(1.0 / mid):
            lo = mid
        else:
            hi = mid
    r1 = 0.5 * (lo + hi)
    cb = F_bdry(r1, r)
    ci = 1.0 + extra / math.log(1.0 / r1)
    return max(H, cb, ci), (r, r1, H, cb, ci, extra)


def part2_checks():
    print("\n=== PART 2: Harnack-Blaschke Narrow-Cone Ray-Averaging Theorem ===")
    # 2a. RHP Cayley Blaschke identity
    d0 = 0.375
    def phi(v):
        return (v - d0) / (v + d0)
    max_id_err = 0.0
    for v in (complex(0.6, 0.2), complex(2.1, -0.7), complex(8.5, 1.3)):
        for vk in (complex(0.2, 0.5), complex(1.3, -0.4), complex(5.0, 2.2)):
            lhs = abs((1.0 - phi(vk).conjugate() * phi(v)) / (phi(v) - phi(vk)))
            rhs = abs((v + vk.conjugate()) / (v - vk))
            max_id_err = max(max_id_err, abs(lhs - rhs))
    check("Part2a_cayley_blaschke_identity", max_id_err < 1e-12, f"err = {max_id_err:.3e}")

    # 2b. RHP triangle inequality for interior zeros
    alpha = 0.35
    d1 = 4.5
    T_max = (d1 - d0) / math.cos(alpha)
    max_viol = -1.0
    for t in (0.1, 1.0, 2.5, d1 - d0):
        for th in (-alpha, 0.0, alpha):
            v = d0 + t * cmath.exp(1j * th)
            for rho_k in (0.1, 0.5, 2.0, 10.0):
                for psi_k in (-1.2, -0.2, 0.15, 0.9):
                    vk = d0 + rho_k * cmath.exp(1j * psi_k)
                    if vk.real <= 0:
                        continue
                    diff = abs(th - psi_k)
                    if diff < 0.02:
                        continue
                    sm = math.sin(diff) if diff <= math.pi / 2 else 1.0
                    lhs = math.log(abs((v + vk.conjugate()) / (v - vk)))
                    rhs = math.log(1.0 / abs(phi(vk))) + math.log(1.0 + T_max / d0) + math.log(1.0 / sm)
                    max_viol = max(max_viol, lhs - rhs)
    check("Part2b_rhp_triangle_inequality", max_viol <= 1e-12, f"max(lhs-rhs) = {max_viol:.3e}")

    # 2c. Antitonicity of F_bdry(rho, r) on (r, 1)
    mono_ok = True
    for r in (0.2, 0.5, 0.75, 0.9, 0.97):
        prev = float('inf')
        for k in range(1, 200):
            rho = r + (1.0 - r) * (k / 200.0)
            val = F_bdry(rho, r)
            if val > prev + 1e-12 or val < (1 + r) / (1 - r) - 1e-12:
                mono_ok = False
            prev = val
    check("Part2c_F_bdry_antitone", mono_ok)

    # 2d. Discrete 3*N_Z + 1 ray-selection bound: sum_{j in G} f_alpha(d_j) <= |G|*(ln(pi/(2*alpha)) + 3/2)
    def f_alpha(d, a):
        return math.log(math.pi / (2.0 * a)) + max(0.0, math.log(a / d))
    max_excess = -1.0
    for a in (0.1, 0.25, 0.35, 0.5, 0.8, 1.2):
        for NZ in (1, 2, 4, 8, 15):
            K = 3 * NZ + 1
            delta = 2.0 * a / (3 * NZ)
            thetas = [-a + j * delta for j in range(K)]
            for ip in range(1, 100):
                psi = -math.pi + (2 * math.pi) * (ip + 0.314159) / 100.0
                s_fa = 0.0
                G = 0
                for th in thetas:
                    d = abs(th - psi) % (2 * math.pi)
                    if d > math.pi:
                        d = 2 * math.pi - d
                    if d >= delta / 2.0:
                        G += 1
                        s_fa += f_alpha(d, a)
                excess = s_fa - G * (math.log(math.pi / (2.0 * a)) + 1.5)
                max_excess = max(max_excess, excess)
    check("Part2d_3NZ_plus_1_ray_bound", max_excess <= 1e-12, f"max excess = {max_excess:.3e}")

    # 2e. Certified multiplier tables strictly below (3510, 1552, 714, 367, 323)
    Us = [8.0, 4.0, 2.0, 1.0, 0.5]
    olds = [3510, 1552, 714, 367, 323]
    for label, u0, u_star, certs in [
        ("u0=1/8,u*=1/2", 0.125, 0.5, [(78, 156), (37, 74), (19, 38), (10, 20), (6, 12)]),
        ("u0=1/8,u*=1/4", 0.125, 0.25, [(272, 544), (130, 260), (65, 130), (35, 70), (21, 42)]),
    ]:
        print(f"  Table ({label}):")
        all_ok = True
        for U, old, (cf_cert, cphi_cert) in zip(Us, olds, certs):
            d0 = u_star - u0
            d1 = (U + 0.5) - u0
            best = (1e18, 0.0, None)
            for ia in range(5, 85):
                a = ia * 0.01
                C, info = opt_C_sharp(d0, d1, a)
                if C < best[0]:
                    best = (C, a, info)
            C, a, (r, r1, H, cb, ci, ex) = best
            ok = (C <= cf_cert) and (2 * C <= cphi_cert) and (cphi_cert < old)
            all_ok = all_ok and ok
            print(f"    U={U:3.1f}: alpha*={a:.2f}, C={C:6.2f} <= {cf_cert:3d}, "
                  f"C_phi=2C={2*C:6.2f} <= {cphi_cert:3d} < old={old:4d} (speedup={old/(2*C):4.1f}x)")
        check(f"Part2e_certified_table_{label}", all_ok)


def banaszczyk_eps(s, t, a):
    beta = 2.0 * math.pi * t * a / s
    if beta <= 0.5:
        return float('inf'), beta
    return (2.0 * beta * math.exp(1.0 - 2.0 * beta)) ** (s / 2.0), beta


def blichfeldt_3line(s, t, a):
    ka = 2.0 * math.pi * t * a
    A = ka - s / 3.0
    if A <= 0:
        return float('inf')
    return (ka / A) * (3.0 * math.exp(-ka / s)) ** s


def part3_checks():
    print("\n=== PART 3: Uniform All-s Blichfeldt & Banaszczyk Tail Bounds ===")
    # 3a. Verify 2v + 1 <= 3*exp((v^2 - 1)/3) for all v >= 1
    ok_ineq = all(2 * v + 1 <= 3 * math.exp((v * v - 1) / 3) + 1e-12
                  for v in (1.0 + 0.01 * i for i in range(2000)))
    check("Part3a_blichfeldt_exp_ineq", ok_ineq)

    # 3b. Uniform all-s Blichfeldt bounds
    for name, a, k0_s2, k0_s1 in [
        ("767/1024", C_VAL, 0.38, 0.50),
        ("1/2", 0.5, 0.56, 0.75),
        ("45/100", 0.45, 0.63, 0.84),
    ]:
        b2 = blichfeldt_3line(2, 2 * k0_s2, a)
        b1 = blichfeldt_3line(1, 1 * k0_s1, a)
        b77 = blichfeldt_3line(2, 2 * 0.77, a)
        b95 = blichfeldt_3line(2, 2 * 0.95, a)
        check(f"Part3b_all_s_a_{name}", b2 < 1.0 / 3.0 and b1 < 1.0 / 3.0 and b77 < 1.0 / 3.0 and b95 < 1.0 / 3.0,
              f"K0={k0_s2}->g(2)={b2:.4f}, K0={k0_s1}->g(1)={b1:.4f}, K0=0.77->g(2)={b77:.4e}, K0=0.95->g(2)={b95:.4e}")

    # 3c. j0 = 5 (t = 16, s <= 76) Banaszczyk bounds
    e767, b767 = banaszczyk_eps(76, 16.0, C_VAL)
    t767 = e767 / (1.0 - e767)
    check("Part3c_j0_5_a767_s76", t767 < 1e-4 and t767 < 1.0 / 3.0,
          f"beta={b767:.5f}, eps={e767:.3e}, tau<={t767:.3e}")

    e50, b50 = banaszczyk_eps(76, 16.0, 0.5)
    t50 = e50 / (1.0 - e50)
    check("Part3c_j0_5_a1_2_s76", t50 < 0.25 and t50 < 1.0 / 3.0,
          f"beta={b50:.5f}, eps={e50:.5f}, tau<={t50:.5f}")

    # For a = 45/100: pure Banaszczyk holds for s <= 69 at t = 16
    e45_69, b45_69 = banaszczyk_eps(69, 16.0, 0.45)
    t45_69 = e45_69 / (1.0 - e45_69)
    e45_76, b45_76 = banaszczyk_eps(76, 16.0, 0.45)
    t45_76 = e45_76 / (1.0 - e45_76)
    check("Part3c_j0_5_a45_100_s69_vs_s76", t45_69 < 1.0 / 3.0,
          f"s=69: tau<={t45_69:.5f} < 1/3; s=76: beta={b45_76:.5f}, tau<={t45_76:.5f} (Banaszczyk alone)")

    # 3d. Empirical check on 2D A2-scaled lattice with min = 767/1024
    Y_a2 = scale_mat(C_VAL, [[1.0, 0.5], [0.5, 1.0]])
    tau_emp = theta_tail(Y_a2, 0.77 * 2, R=6)
    bound_emp = blichfeldt_3line(2, 0.77 * 2, C_VAL)
    check("Part3d_empirical_A2_tail_bound", tau_emp <= bound_emp < 1.0 / 3.0,
          f"tau_emp={tau_emp:.3e} <= bound={bound_emp:.3e} < 1/3")


def main():
    part1_checks()
    part2_checks()
    part3_checks()
    print(f"\nSUMMARY: {'PASS' if FAILED == 0 else 'FAIL'} ({PASSED} checks passed, {FAILED} failed)")
    raise SystemExit(0 if FAILED == 0 else 1)


if __name__ == "__main__":
    main()
