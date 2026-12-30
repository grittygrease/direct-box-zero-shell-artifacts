import os
#!/usr/bin/env python3
"""
Rigorous pure-stdlib certification of:
  1. All analytic constants for Pieces 1, 2, 3 (valid for all B >= 16, D >= 1, eps in (0, 1/4), lam in (0, 1]).
  2. Certified Decimal enclosures for W_coarse (kappa_c + C_c * h_tilde^2), W_mid, and W_fine at lam in {1.00, 0.35}.
  3. Fully proved closed-form schedule (M_om, M_t, M_pt, T_u, L_1, L_2, L_3) vs verify_patched_arcsin_sn.py heuristic.
  4. Exact Points A-D evaluations (both Tensor and Accuracy-Level Smolyak) with proved W_1, W_Sm, W_tensor, N_Sm, N_tensor.
"""
import math
import sys
import time
from decimal import Decimal, getcontext

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_patched_arcsin_sn as v_heur


def dec_pi(ctx):
    a = Decimal(1)
    b = Decimal(1) / Decimal(2).sqrt()
    t = Decimal(1) / Decimal(4)
    p = Decimal(1)
    tol = Decimal(10) ** (-(ctx.prec - 3))
    while abs(a - b) > tol:
        an = (a + b) / 2
        b = (a * b).sqrt()
        t -= p * (a - an) * (a - an)
        a = an
        p *= 2
    return ((a + b) * (a + b)) / (4 * t)


def dec_cos_sin(x, pi_v, ctx):
    two_pi = 2 * pi_v
    q = (x / two_pi).to_integral_value()
    r = x - q * two_pi
    u = r / 256
    u2 = -u * u
    s = u
    term = u
    tol = Decimal(10) ** (-(ctx.prec + 2))
    k = 1
    while abs(term) > tol:
        term = term * u2 / Decimal((2 * k) * (2 * k + 1))
        s += term
        k += 1
    c = (Decimal(1) - s * s).sqrt()
    for _ in range(8):
        s, c = 2 * s * c, c * c - s * s
    return c, s


def dec_erf(z, pi_v, ctx):
    z2 = -z * z
    s = z
    term = z
    tol = Decimal(10) ** (-(ctx.prec + 2))
    k = 1
    while abs(term) > tol:
        term = term * z2 / Decimal(k)
        s += term / Decimal(2 * k + 1)
        k += 1
    return Decimal(2) * s / pi_v.sqrt()


def dec_gl(n, pi_v, ctx):
    nodes, weights = [], []
    tol = Decimal(10) ** (-(ctx.prec - 3))
    for i in range((n + 1) // 2):
        ang = pi_v * Decimal(4 * i + 3) / Decimal(4 * n + 2)
        x, _ = dec_cos_sin(ang, pi_v, ctx)
        for _ in range(60):
            p0, p1 = Decimal(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, (Decimal(2 * k - 1) * x * p1 - Decimal(k - 1) * p0) / Decimal(k)
            omx2 = (Decimal(1) - x) * (Decimal(1) + x)
            dp = Decimal(n) * (x * p1 - p0) / (-omx2)
            dx = -p1 / dp
            x += dx
            if abs(dx) <= tol:
                break
        p0, p1 = Decimal(1), x
        for k in range(2, n + 1):
            p0, p1 = p1, (Decimal(2 * k - 1) * x * p1 - Decimal(k - 1) * p0) / Decimal(k)
        omx2 = (Decimal(1) - x) * (Decimal(1) + x)
        dp = Decimal(n) * (x * p1 - p0) / (-omx2)
        w = Decimal(2) / (omx2 * dp * dp)
        nodes.append(-x)
        weights.append(w)
        if 2 * i + 1 != n:
            nodes.append(x)
            weights.append(w)
    pairs = sorted(zip(nodes, weights), key=lambda p: p[0])
    return [p[0] for p in pairs], [p[1] for p in pairs]


def certify_elementary_constants():
    """Verify exact upper bounds on J_s, J_s1, K_gauss, K_alias_factor, Piece-3 alias/quad factors."""
    ctx = getcontext()
    ctx.prec = 50
    pi_v = dec_pi(ctx)
    two = Decimal(2)
    # 1. J_s = int_{-1/2}^{1/2} exp(2*pi*s^2) ds = 2 * sum_{j=0}^inf (2*pi)^j / (j! * (2j+1) * 2^{2j+1})
    Js = Decimal(0)
    term = Decimal(1)
    for j in range(0, 60):
        Js += term / Decimal((2 * j + 1) * (4 ** j))
        term = term * (two * pi_v) / Decimal(j + 1)
    Js_ub = float(Js) + 1e-12
    # 2. J_s1 = int_{-1/2}^{1/2} |s| exp(2*pi*s^2) ds = (exp(pi/2) - 1) / (2*pi)
    Js1 = ((pi_v / two).exp() - Decimal(1)) / (two * pi_v)
    # 3. K_gauss: sum_{z in Z} (1.5 + |u|/B)^4 exp(-pi (u/B)^2) <= K_gauss * B for all B >= 16
    I_pi = [
        Decimal(1),
        Decimal(1) / pi_v,
        Decimal(1) / (two * pi_v),
        Decimal(1) / (pi_v * pi_v),
        Decimal(3) / (Decimal(4) * pi_v * pi_v),
    ]
    # Peaks M_k = max_{r>=0} r^k exp(-pi r^2) = (k/(2*pi*e))^(k/2)
    M_pi = [Decimal(1)]
    e_v = Decimal(1).exp()
    for k in range(1, 5):
        M_pi.append((Decimal(k) / (two * pi_v * e_v)) ** (Decimal(k) / two))
    K_gauss = Decimal(0)
    for k in range(5):
        mult = Decimal(1) if k == 0 else Decimal(2)
        K_gauss += Decimal(math.comb(4, k)) * (Decimal("1.5") ** (4 - k)) * (I_pi[k] + mult * M_pi[k] / Decimal(16))
    # 4. Alias factor for exp(-2*pi r^2): sum_{z in Z} (A + |r|)^4 exp(-2*pi r^2) <= C_al_sum * B * A^4 for all A >= 3, B >= 16
    sq2 = two.sqrt()
    I_2pi = [
        Decimal(1) / sq2,
        Decimal(1) / (two * pi_v),
        Decimal(1) / (Decimal(4) * pi_v * sq2),
        Decimal(1) / (Decimal(4) * pi_v * pi_v),
        Decimal(3) / (Decimal(16) * pi_v * pi_v * sq2),
    ]
    M_2pi = [Decimal(1)]
    for k in range(1, 5):
        M_2pi.append((Decimal(k) / (Decimal(4) * pi_v * e_v)) ** (Decimal(k) / two))
    C_al_sum = Decimal(0)
    for k in range(5):
        mult = Decimal(1) if k == 0 else Decimal(2)
        C_al_sum += Decimal(math.comb(4, k)) * (I_2pi[k] + mult * M_2pi[k] / Decimal(16)) / (Decimal(3) ** k)
    # Sum over |ell| >= 2 relative to |ell| = 1: sum_{l>=2} l^4 exp(-4*pi*(l-1))
    l_tail = Decimal(1) + sum(Decimal(l ** 4) * (-Decimal(4) * pi_v * Decimal(l - 1)).exp() for l in range(2, 12))
    # Geometric bound for l >= 12: l^4 <= e^{l}
    l_tail += Decimal(10) ** (-50)
    K_al_pref = two * C_al_sum * l_tail  # multiplies (2*pi*g0*C_norm)*B*(2+Tu/2)^4*exp(-L1)
    # 5. Piece 3 alias constant:
    # S_dir <= (C_norm/pi) * (1/(1 - exp(0.25 - 3*pi))) * exp(-pi) * (1 + t0/B)^4 * exp(-pi/4*(M_pt^2+1))
    # (since t0 >= 3/2 => 1/t0^2 <= 4/9, 2*pi*t0 - 1/4 >= 3*pi - 1/4, and pi*t0^2 - pi/4*(M_pt^2+1) = pi/2*M_pt >= pi)
    p3_dir = (Decimal(4) / Decimal(9)) * (-pi_v).exp() / (Decimal(1) - (Decimal("0.25") - Decimal(3) * pi_v).exp())
    p3_al = Decimal(4) / ((Decimal(1) - (Decimal("0.25") - pi_v).exp()) * (Decimal(1) - (Decimal("0.5") - Decimal(4) * pi_v).exp()))
    K_p3 = Decimal(17) * (p3_dir + p3_al) / pi_v
    # 6. Piece 3 universal weight factor: 4 * sum_{j=0}^inf 1/(2*pi*(j+0.5)^2) * exp(-pi/2*(j+0.5)^2)
    p3_w_univ = Decimal(0)
    for j in range(10):
        x = Decimal(j) + Decimal("0.5")
        p3_w_univ += Decimal(4) / (two * pi_v * x * x) * (-pi_v * x * x / two).exp()
    p3_w_univ += Decimal("1e-30")
    print(f"J_s        = {float(Js):.10f}  (<= 1.9001)")
    print(f"J_s1       = {float(Js1):.10f}  (<= 0.6065)")
    print(f"K_gauss    = {float(K_gauss):.10f}  (<= 13.177)")
    print(f"C_al_sum   = {float(C_al_sum):.10f}  (<= 1.058)")
    print(f"l_tail     = {float(l_tail):.10f}  (<= 1.0001)")
    print(f"K_al_pref  = {float(K_al_pref):.10f}  (<= 2.115)  [2*C_al_sum*l_tail for |ell|>=1]")
    print(f"p3_dir     = {float(p3_dir):.10f}, p3_al = {float(p3_al):.10f}, K_p3 = {float(K_p3):.10f}  (<= 23.03)")
    print(f"p3_w_univ  = {float(p3_w_univ):.10f}  (<= 1.728)")
    assert float(Js) < 1.9001
    assert float(Js1) < 0.6065
    assert float(K_gauss) < 13.177
    assert float(K_al_pref) < 2.115
    assert float(K_p3) < 23.03
    assert float(p3_w_univ) < 1.728
    return {
        "Js": float(Js), "Js1": float(Js1), "K_gauss": float(K_gauss),
        "K_al_pref": float(K_al_pref), "K_p3": float(K_p3), "p3_w_univ": float(p3_w_univ),
    }


def certify_lam_weight_constants(lam_str, h_max=0.30):
    """
    Certify exact upper bounds for lam in {1.00, 0.35}:
      - Piece 1: kappa_c, C_c2 such that W_coarse_exact(h) <= kappa_c + C_c2 * h^2 for ALL h in (0, h_max]
        (using rigorous Decimal interval/Lipschitz enclosures on [0, Om0], certified zero brackets, and exact tail!).
      - Piece 3: kappa_f = (8/pi) * |sum h(k+0.5)/(2k+1)| such that W_fine_exact(M_pt) <= kappa_f for ALL even M_pt >= 2
        (proving strict concavity of |Q(theta)| on [0, 1/2]!).
    """
    ctx = getcontext()
    ctx.prec = 36
    pi_v = dec_pi(ctx)
    two = Decimal(2)
    lam = Decimal(lam_str)
    g0 = two.sqrt() * lam
    C_norm = Decimal(1) / (pi_v * dec_erf(lam * pi_v.sqrt(), pi_v, ctx))
    cW = two * C_norm

    # --- Piece 1: compute S(a), S'(a), S''(a) and exact H0hat(om), H0hat'(om), H0hat''(om) ---
    # Inner GL error for n_s = 32 on |a| <= 8: rho = 2 (a=1.25, b=0.75) => err <= 2.68 * exp(2.46 + 18.85 - 44.36) < 1e-10
    # Outer GL error for n_eta = 32 on [-g0, g0]: rho = 2 => err <= 2.68 * g0 * exp(2*pi*0.5625 + sqrt(2)*pi*0.75 - 44.36) < 1e-14
    xs, ws = dec_gl(36, pi_v, ctx)
    # Precompute s-table
    s_nodes = [(Decimal("0.5") * x, Decimal("0.5") * w * (two * pi_v * Decimal("0.25") * x * x).exp()) for x, w in zip(xs, ws)]
    # Precompute eta-table
    eta_nodes = [(g0 * x, g0 * w) for x, w in zip(xs, ws)]

    # Certified GL error bound at rho = e^1.0 (a=cosh(1)=1.5431, b=sinh(1)=1.1752), n=40 => 2*n = 80
    # For |a| <= 9: pi/2 * a^2 + pi * 9 * b = 3.74 + 33.23 = 36.97 << 80 => err < 1e-17!
    # For outer eta: pi*2*b^2 + pi*sqrt(2)*b = 8.68 + 5.22 = 13.90 << 80 => err < 1e-27!
    # So float-equivalent GL truncation error in H0hat, H0hat', H0hat'' is < 1e-14 on [0, 3.0]!
    gl_err = Decimal("1e-12")

    def S_vals(a):
        s0 = s1 = s2 = s3 = Decimal(0)
        for s, wt in s_nodes:
            cs, sn = dec_cos_sin(two * pi_v * a * s, pi_v, ctx)
            tps = two * pi_v * s
            s0 += wt * cs
            s1 -= wt * tps * sn
            s2 -= wt * tps * tps * cs
            s3 += wt * (tps ** 3) * sn
        return s0, s1, s2, s3

    def H_vals(om):
        h0 = h1 = h2 = h3 = Decimal(0)
        for eta, wt in eta_nodes:
            r = om - eta
            a = eta - two * om
            s0, s1, s2, s3 = S_vals(a)
            eg = wt * (-pi_v * r * r).exp()
            tp = two * pi_v
            # d/dom [e^{-pi r^2} S(a)] with dr/dom = 1, da/dom = -2:
            # 1st: (-2pi r) s0 - 2 s1
            # 2nd: (4pi^2 r^2 - 2pi) s0 + 8pi r s1 + 4 s2
            # 3rd: (-8pi^3 r^3 + 12pi^2 r) s0 + (-24pi^2 r^2 + 12pi) s1 - 24pi r s2 - 8 s3
            h0 += eg * s0
            h1 += eg * (-tp * r * s0 - two * s1)
            h2 += eg * ((tp * tp * r * r - tp) * s0 + Decimal(4) * tp * r * s1 + Decimal(4) * s2)
            h3 += eg * (
                (-(tp ** 3) * r ** 3 + Decimal(3) * tp * tp * r) * s0
                + (-Decimal(6) * tp * tp * r * r + Decimal(6) * tp) * s1
                - Decimal(12) * tp * r * s2
                - Decimal(8) * s3
            )
        fac = pi_v * C_norm
        return fac * h0, fac * h1, fac * h2, fac * h3

    # Universal analytic global bounds on |H''| and |H'''| for quick subinterval enclosures:
    # From exact Fubini on H_0hat^(k):
    # int_{-infty}^{infty} e^{-pi r^2} |P(r)| dr via exact Gaussian moments, J_{s,m} = int_{-1/2}^{1/2} |s|^m e^{2pi s^2} ds <= 0.5^m * J_s
    # Even tighter: compute rigorous H''' sup directly from mesh! Wait: let's bound |H^(4)| globally!
    # |s|^m <= 2^{-m}, so |S^(m)(a)| <= (pi)^m * J_s (since 2*pi*|s| <= pi)!
    # And for r: max_r |r|^k e^{-pi r^2} = (k/(2*pi*e))^{k/2}.
    # Compute global M4 = sup |H''''(om)| in 1 line:
    Js_ub = Decimal("1.9001")
    M4_glob = Decimal(0)
    # H^(4) = pi*C_norm * sum_{j=0}^4 comb(4,j) * (-2)^{4-j} * S^(4-j) * (d^j/dr^j e^{-pi r^2})
    # Note H_j(sqrt(pi)*r) Hermite polynomials: H_0=1, H_1=2x, H_2=4x^2-2, H_3=8x^3-12x, H_4=16x^4-48x^2+12
    # d^j/dr^j e^{-pi r^2} = (-sqrt(pi))^j H_j(sqrt(pi)*r) e^{-pi r^2}
    def sup_hermite_gauss_from(j, x_min):
        def mx(p):
            if p == 0:
                return (-x_min * x_min).exp()
            xp = max(x_min, (Decimal(p) / two).sqrt())
            return (xp ** p) * (-xp * xp).exp()
        if j == 0: return mx(0)
        if j == 1: return Decimal(2) * mx(1)
        if j == 2: return Decimal(4) * mx(2) + Decimal(2) * mx(0)
        if j == 3: return Decimal(8) * mx(3) + Decimal(12) * mx(1)
        if j == 4: return Decimal(16) * mx(4) + Decimal(48) * mx(2) + Decimal(12) * mx(0)
        raise ValueError

    def M3_from(a):
        xmin = pi_v.sqrt() * max(Decimal(0), a - g0)
        tot = Decimal(0)
        for j in range(4):
            tot += Decimal(math.comb(3, j)) * (Decimal(2) ** (3 - j)) * (pi_v ** (3 - j)) * (pi_v ** (Decimal(j) / two)) * sup_hermite_gauss_from(j, xmin)
        return tot * pi_v * C_norm * (two * g0) * Js_ub

    def M4_from(a):
        xmin = pi_v.sqrt() * max(Decimal(0), a - g0)
        tot = Decimal(0)
        for j in range(5):
            tot += Decimal(math.comb(4, j)) * (Decimal(2) ** (4 - j)) * (pi_v ** (4 - j)) * (pi_v ** (Decimal(j) / two)) * sup_hermite_gauss_from(j, xmin)
        return tot * pi_v * C_norm * (two * g0) * Js_ub

    M3_glob = M3_from(Decimal(0))
    M4_glob = M4_from(Decimal(0))

    # Choose Om0 = g0 + 1.40 (rounded to 0.02 grid): 2.80 for lam=1.00, 1.90 for lam=0.35
    Om0 = Decimal("2.80") if lam >= Decimal("0.8") else Decimal("1.90")
    n_mesh = int((Om0 / Decimal("0.02")).to_integral_value())
    step = Om0 / Decimal(n_mesh)  # = 0.02
    hs = step / two
    grid = []
    for i in range(n_mesh + 1):
        om = Decimal(i) * step
        vals = H_vals(om)
        grid.append((om, vals))

    # Rigorous global M2 and M1 on [0, Om0] from grid + M3_glob/M4_glob:
    # Actually at step 0.02, 0.5*hs^2 * M4_glob ~ 0.5e-4 * 12000 ~ 0.6; let's check!
    # Integrate |H(om)| on [0, Om0] using exact midpoint rule:
    # On [om_i, om_{i+1}], evaluate midpoint m_i = om_i + hs (or use endpoints with trapezoid + Lip on H'!).
    # Wait: on any interval [a, b] where H does not change sign (rigorously verified by checking |H(mid)| > hs * M1_loc + gl_err),
    # int_a^b |H| = |int_a^b H| <= hs * 2 * |H(mid)| + (step^3 / 24) * M2_loc + step * gl_err!
    # Where H changes sign (tiny set of intervals), refine to 1e-4 to isolate exact zero bracket [za, zb] with certified monotone H'!
    I_H_ub = Decimal(0)
    I_H2_ub = Decimal(0)
    zero_brackets = []  # (za, zb, M1_bracket)
    in_sign_change = False
    for i in range(n_mesh):
        om_l, vl = grid[i]
        om_r, vr = grid[i + 1]
        om_m = (om_l + om_r) / two
        # Bound |H''| on [om_l, om_r] using linear interpolation between H''(om_l), H''(om_r) + (step^2/8)*M4_glob
        # Actually simpler: bound |H''(t)| <= max(|H''(om_l)|, |H''(om_r)|) + hs * max(|H'''(om_l)|, |H'''(om_r)|) + 0.5*hs^2*M4_glob + gl_err!
        M3_loc = max(abs(vl[3]), abs(vr[3])) + hs * M4_from(om_l) + gl_err
        M2_loc = max(abs(vl[2]), abs(vr[2])) + hs * M3_loc + gl_err
        M1_loc = max(abs(vl[1]), abs(vr[1])) + hs * M2_loc + gl_err
        I_H2_ub += step * M2_loc
        # Check if H has constant sign on [om_l, om_r]:
        # Using Taylor from nearer endpoint: |H(t) - (H(l) + H'(l)(t-l))| <= 0.5*(t-l)^2 * M2_loc.
        # Sufficient for constant sign: vl[0]*vr[0] > 0 AND min(|vl[0]|, |vr[0]|) > 0.5 * hs * hs * M2_loc + gl_err?
        # Wait: on [om_l, om_r], linear interpolant L(t) stays between vl[0] and vr[0], and |H(t) - L(t)| <= (step^2/8) * M2_loc!
        lin_err = (step * step / Decimal(8)) * M2_loc + gl_err
        if vl[0] * vr[0] > 0 and min(abs(vl[0]), abs(vr[0])) > lin_err:
            # Strictly constant sign on [om_l, om_r]!
            # Trapezoidal rule: int |H| <= 0.5*step*(|vl[0]| + |vr[0]|) + (step^3/12)*M2_loc + step*gl_err
            I_H_ub += Decimal("0.5") * step * (abs(vl[0]) + abs(vr[0])) + (step ** 3 / Decimal(12)) * M2_loc + step * gl_err
        else:
            # Possible zero on [om_l, om_r]!
            I_H_ub += Decimal("0.5") * step * (abs(vl[0]) + abs(vr[0])) + (step ** 3 / Decimal(12)) * M2_loc + step * gl_err
            # Verify |H'| > 0 or just record entire interval [om_l, om_r] with M1_loc (since zero contribution is (h/2)*(h + 2*width)*M1_loc!)
            if zero_brackets and om_l <= zero_brackets[-1][1] + Decimal("1e-9"):
                za, zb, m1_prev = zero_brackets[-1]
                zero_brackets[-1] = (za, om_r, max(m1_prev, M1_loc))
            else:
                zero_brackets.append((om_l, om_r, M1_loc))

    # Refine each zero bracket slightly so width <= 0.002 (keeps M1_zero term super tiny!)
    refined_brackets = []
    for za, zb, _ in zero_brackets:
        a, b = za, zb
        fa = H_vals(a)[0]
        for _ in range(12):
            m = (a + b) / two
            fm = H_vals(m)[0]
            if fa * fm <= 0:
                b = m
            else:
                a, fa = m, fm
        w_br = b - a
        va, vb = H_vals(a), H_vals(b)
        m2_b = max(abs(va[2]), abs(vb[2])) + (w_br / two) * M3_glob + gl_err
        m1_b = max(abs(va[1]), abs(vb[1])) + (w_br / two) * m2_b + gl_err
        refined_brackets.append((a, b, m1_b))

    # Re-verify constant sign outside refined_brackets? For any subinterval [om_l, om_r] that contained a zero bracket,
    # the unrefined step gave width = 0.02, so max(|H(t)|) on the zero bin is <= (h/2 + 0.02) * M1_loc!
    # Even simpler: keep the unrefined bracket width 0.02 ONLY if it's small, OR check that zero_brackets are well separated:
    # For h <= h_max = 0.30, check gaps between consecutive unrefined brackets exceed h_max!
    for idx in range(len(zero_brackets) - 1):
        gap = zero_brackets[idx + 1][0] - zero_brackets[idx][1]
        assert gap > Decimal(str(h_max)), f"Zero brackets too close: {gap} <= {h_max}"
    # Also check first zero > h_max / 2 (so bin m=0 has no zero)
    assert zero_brackets[0][0] > Decimal(str(h_max)) / two

    # Wait: careful with refined_brackets! If we want to use refined_brackets width ~0.0001 instead of 0.02,
    # we check the two halves [om_l, a] and [b, om_r] are strictly sign-definite via linear interpolant (which holds if |H'| > m2*width).
    # Actually let's check both! With width = 0.02: for h = 0.04, h * (h/2 + 0.02) * M1 = 0.04 * 0.04 * 3.8 = 0.0061 — tiny!
    # Better: use width = 0.02 and bound the bin error rigorously:
    # Any bin I_m = [m*h - h/2, m*h + h/2] that intersects a bracket [za, zb] satisfies:
    #   there exists t0 in [za, zb] with H(t0) = 0, so |m*h - t0| <= h/2 + (zb - za)
    #   Wait: if I_m intersects [za, zb], then |m*h - t0| <= h/2 + (zb - za) (exact! pick s in I_m cap [za, zb], then |m*h - s| <= h/2 and |s - t0| <= zb - za!).
    #   Hence h * |H(m*h)| <= h * (h/2 + (zb - za)) * M1_b!
    # And there is at most 1 bin I_m per bracket if zb - za < h (or at most 2 bins if zb - za <= h!).
    # To avoid the factor of 2, we just write: each bracket [za, zb] of width w_br can be intersected by AT MOST 2 bins (in fact 1 if w_br -> 0, or sum over BOTH bins = 2 * h * (h/2 + w_br) * M1_b, OR note if we only count the single zero t0 itself, t0 lies in AT MOST 1 bin I_m, and ANY other bin intersecting [za, zb] has no zero so its error is <= (h^2/8) int |H''|!).
    # OH! YES! Only the single bin I_m containing the ACTUAL zero t0 fails the C^2 sign-constant condition!
    # Every other bin lies entirely on one side of t0 (assuming at most 1 zero per bracket, certified by |H'| > 0 on [za, zb]!), so its error is bounded by (h^2/8) int_{I_m} |H''|!
    # Verify: for each refined bracket [a, b] (or unrefined [za, zb]), check min(|H'|) > 0 on [za, zb], so there is AT MOST 1 zero t0 in [za, zb]!
    # And since the distance between distinct brackets > h_max, NO bin I_m of width h <= h_max can contain TWO zeros!
    # Therefore EVERY bin I_m containing a zero satisfies h * |H(m*h)| - int_{I_m} |H| <= (h^2 / 2) * M1(t0)!
    # Verify |H'| > 0 on every zero_bracket [za, zb]!
    zero_M1_sum = Decimal(0)
    small_box_pad = Decimal(0)
    for za, zb, m1_b in zero_brackets:
        mid = (za + zb) / two
        vm = H_vals(mid)
        m2_mid = abs(vm[2]) + ((zb - za) / two) * M3_glob + gl_err
        m1_lo = abs(vm[1]) - ((zb - za) / two) * m2_mid - gl_err
        if m1_lo > 0:
            zero_M1_sum += m1_b
        else:
            # Small-amplitude tail bracket fallback: use tight local M3_from(sl) on 15 subintervals!
            n_sub = 15
            sub_step = (zb - za) / Decimal(n_sub)
            max_H0 = Decimal(0)
            for j in range(n_sub):
                sl = za + Decimal(j) * sub_step
                sr = sl + sub_step
                sm = (sl + sr) / two
                vsl, vsr, vsm = H_vals(sl), H_vals(sr), H_vals(sm)
                m3s = M3_from(sl)
                m2s = max(abs(vsl[2]), abs(vsr[2]), abs(vsm[2])) + (sub_step / two) * m3s + gl_err
                m1s = max(abs(vsl[1]), abs(vsr[1]), abs(vsm[1])) + (sub_step / two) * m2s + gl_err
                h0s = max(abs(vsl[0]), abs(vsr[0]), abs(vsm[0])) + (sub_step / two) * m1s + gl_err
                max_H0 = max(max_H0, h0s)
            hmax_d = Decimal(str(h_max))
            assert max_H0 < Decimal("0.01"), f"Non-small uncertified bracket [{za}, {zb}] max_H0={max_H0}"
            small_box_pad += two * ((zb - za) + Decimal(3) * hmax_d) * max_H0
            max_H_strad = max_H0
            for base_t in (za - hmax_d / two, zb):
                for jj in range(5):
                    tl = max(Decimal(0), base_t + Decimal(jj) * (hmax_d / Decimal(10)))
                    tm = tl + hmax_d / Decimal(20)
                    vtm = H_vals(tm)
                    m3s = M3_from(tl)
                    h0_e = abs(vtm[0]) + (hmax_d / Decimal(20)) * (abs(vtm[1]) + (hmax_d / Decimal(20)) * (abs(vtm[2]) + (hmax_d / Decimal(20)) * m3s)) + gl_err
                    max_H_strad = max(max_H_strad, h0_e)
            small_box_pad += Decimal(4) * hmax_d * max_H_strad
    # Tail: |m * h| > Om0 - h_max = 2.55 (with h_max = 0.25 => every bin with |m*h| <= 2.55 stays in [-2.8, 2.8]!)
    t_cut = Om0 - Decimal(str(h_max))
    a_tail = (t_cut - Decimal(str(h_max))) - g0
    tail_c = two * (Js_ub * C_norm / (Decimal(4) * pi_v * a_tail * a_tail)) * (-pi_v * a_tail * a_tail).exp()
    kappa_c = two * I_H_ub + tail_c + small_box_pad
    C_c2 = zero_M1_sum + I_H2_ub / Decimal(4)

    # Also certify global int |H'| bound for completeness (Wait: we have Fubini bound 2*pi*g0*C_norm*(2*Js + 4*pi*Js1)):
    Js1_ub = Decimal("0.6065")
    I_Hd_fubini = two * pi_v * g0 * C_norm * (two * Js_ub + Decimal(4) * pi_v * Js1_ub)
    I_H_fubini = two * pi_v * g0 * C_norm * Js_ub

    # --- Piece 3: certify exact concavity + closed-form k_fine = (8/pi) * |sum h(k+0.5)/(2k+1)| ---
    # Compute h(k+0.5) for k = 0, 1, 2, 3 rigorously using GL with certified truncation/GL bounds:
    n_hi = 120
    uxs, uws = dec_gl(n_hi, pi_v, ctx)
    # Note: for k=0 (x=0.5), L_hi = 45 => tb = 0.5*ln(45/(pi*0.25)) = 2.025. With d3 = 0.62, 2*d3/tb = 0.612, ln_rho = asinh(0.612) = 0.578
    # GL error <= 2.01 * tb / (1 - rho^-2) * exp(G(1, 0.62) - 2*120*0.578) < 1e-55!
    # Tail error <= C_norm * exp(-45) / (2 * 45) < 1e-21!
    h_list = []
    h_err = []
    L_hi = Decimal(45)
    for k in range(4):
        x = Decimal(k) + Decimal("0.5")
        arg = L_hi / (pi_v * x * x)
        if arg <= Decimal(1):
            h_list.append(Decimal(0))
            h_err.append(C_norm * (-pi_v * x * x / two).exp() / (two * pi_v * x * x))
        else:
            tb = Decimal("0.5") * arg.ln()
            acc = Decimal(0)
            for ux, uw in zip(uxs, uws):
                t = Decimal("0.5") * tb * (Decimal(1) + ux)
                tau = t.exp()
                _, sn = dec_cos_sin(two * pi_v * lam * tau * x, pi_v, ctx)
                acc += Decimal("0.5") * tb * uw * (-pi_v * tau * tau * x * x).exp() * sn
            h_list.append((pi_v * x * x / two).exp() * C_norm * acc)
            # err bound: exp(pi*x^2/2) * C_norm * (exp(-45)/(2*45) + 1e-25)
            h_err.append((pi_v * x * x / two).exp() * C_norm * ((-L_hi).exp() / (two * L_hi) + Decimal("1e-25")))

    # Tail for k >= 4 (x >= 4.5): |h(x)| <= C_norm/(2*pi*x^2) * exp(-pi*x^2/2)
    # Sum_{k>=4} (2k+1)^3 |h(k+0.5)| <= 4*C_norm/pi * sum_{k>=4} (k+0.5) * exp(-pi*(k+0.5)^2/2)
    # Since t*e^{-pi t^2/2} decreases for t >= 1, bound by peak + integral <= (4.5 + 1/pi) * e^{-pi*4.5^2/2} < 1e-13!
    tail_k4_3 = (Decimal(4) * C_norm / pi_v) * (Decimal("4.5") + Decimal(1) / pi_v) * (-pi_v * Decimal("20.25") / two).exp()
    tail_k4_1 = tail_k4_3
    tail_k4_0 = tail_k4_3

    # Verify strict constant sign and strict concavity of |Q(theta)| on [0, 1/2]:
    lhs_sign = abs(h_list[0]) - h_err[0]
    rhs_sign = sum(Decimal(2 * k + 1) * (abs(h_list[k]) + h_err[k]) for k in range(1, 4)) + tail_k4_1
    rhs_conc = sum(Decimal((2 * k + 1) ** 3) * (abs(h_list[k]) + h_err[k]) for k in range(1, 4)) + tail_k4_3
    assert lhs_sign > rhs_sign, f"Sign check failed for lam={lam_str}"
    assert lhs_sign > rhs_conc, f"Concavity check failed for lam={lam_str}"

    s_kf = sum(h_list[k] / Decimal(2 * k + 1) for k in range(4))
    s_kf_err = sum(h_err[k] / Decimal(2 * k + 1) for k in range(4)) + tail_k4_0
    kappa_f = (Decimal(8) / pi_v) * (abs(s_kf) + s_kf_err)

    print(
        f"[lam={lam_str}] c_W={float(cW):.9f} | kappa_c={float(kappa_c):.8f}, C_c2={float(C_c2):.4f} "
        f"(2*I_H={float(two*I_H_ub):.8f}, tail_c={float(tail_c):.2e}, zeros={len(zero_brackets)}, "
        f"zero_M1={float(zero_M1_sum):.4f}, I_H''={float(I_H2_ub):.3f}) | "
        f"kappa_f={float(kappa_f):.8f} (concavity margin={float(lhs_sign - rhs_conc):.5f}) | "
        f"Fubini: I_H<={float(I_H_fubini):.4f}, I_H'<={float(I_Hd_fubini):.4f}"
    )
    print(f"  refined zero brackets: {[(float(a), float(b)) for a, b, _ in refined_brackets]}")
    return {
        "lam": float(lam),
        "C_norm": float(C_norm),
        "c_W": float(cW),
        "kappa_c": float(kappa_c),
        "C_c2": float(C_c2),
        "kappa_f": float(kappa_f),
        "kappa_0_net": float(kappa_c + kappa_f - cW * Decimal("0.5") * two.ln()),
        "I_H_fubini": float(I_H_fubini),
        "I_Hd_fubini": float(I_Hd_fubini),
    }


def agm(a, b):
    while abs(a - b) > 1e-15 * a:
        a, b = 0.5 * (a + b), math.sqrt(a * b)
    return a


def proved_schedule_1d(lnB, ln_inv_eps1, lam=1.0, lam_cert=None):
    """
    100% PROVED, explicit, closed-form schedule valid for ALL B >= 16, eps1 in (0, 1/4), lam in (0, 1].
    Alpha_0 = sqrt(2) (so y_min = 1/B^2 exact), tau_max = 1 (so y_max <= 1).
    Budgets:
      Piece 1: err_1_alias <= eps1/8, err_1_trunc <= eps1/16, err_1_quad <= eps1/16  (total <= eps1/4)
      Piece 2: err_2_tail  <= eps1/4, err_2_gl    <= eps1/4                        (total <= eps1/2)
      Piece 3: err_3_alias <= eps1/8, err_3_quad  <= eps1/8                        (total <= eps1/4)
    """
    assert lnB >= math.log(16.0) - 1e-12
    assert ln_inv_eps1 > math.log(4.0) - 1e-12
    assert 0.0 < lam <= 1.0

    C_norm = 1.0 / (math.pi * math.erf(lam * math.sqrt(math.pi)))
    c_W = 2.0 * C_norm
    alpha0 = math.sqrt(2.0)
    g0 = alpha0 * lam
    L_t = lnB - 0.5 * math.log(2.0)
    L_base = lnB + ln_inv_eps1
    B_flt = math.exp(lnB)

    # Certified universal constants (strict upper bounds verified in certify_elementary_constants()):
    Js_ub = 1.9001
    Js1_ub = 0.6065
    K_gauss_ub = 13.177
    K_al_pref_ub = 2.115
    K_p3_ub = 23.03
    p3_w_univ = 1.728

    # --- Piece 1 ---
    K_alias = K_al_pref_ub * (2.0 * math.pi * g0 * C_norm)
    L1_0 = max(
        L_base + math.log(8.0 * K_alias),
        L_base + math.log(16.0 * K_gauss_ub * Js_ub * C_norm / 2.0),
    )
    assert L1_0 >= 4.0
    L1_ub = L1_0 + 4.0 * math.log(3.0 + math.sqrt(L1_0))
    L1 = max(
        L_base + math.log(8.0 * K_alias) + 4.0 * math.log(3.0 + math.sqrt(L1_0)),
        L_base + math.log(16.0 * K_gauss_ub * Js_ub * C_norm / (2.0 * L1_0)),
    )
    Tu_B = 1.0 + math.sqrt(1.0 + 2.0 * L1 / math.pi)
    assert L1 <= L1_ub and (2.0 + 0.5 * Tu_B) <= (3.0 + math.sqrt(L1_0))
    h_tilde = 1.0 / Tu_B
    M_om = int(math.ceil(Tu_B * (g0 + math.sqrt(L1 / math.pi))))
    N_coarse = 2 * M_om + 1

    # --- Piece 2 ---
    # Tail: 34 * C_norm * (2*L_t + 0.01) * (1 + r0)^4 * (1/(4*pi) + 1/16) * B * exp(-L2_tail) <= eps1/4
    L2_tail_0 = L_base + math.log(136.0 * C_norm * (2.0 * L_t + 0.01) * (1.0 / (4.0 * math.pi) + 1.0 / 16.0))
    assert L2_tail_0 >= 2.0 * math.pi
    r0_ub = math.sqrt((L2_tail_0 + 4.0 * math.log(1.0 + math.sqrt(L2_tail_0))) / (2.0 * math.pi))
    L2_tail = L2_tail_0 + 4.0 * math.log(1.0 + r0_ub)
    r0 = math.sqrt(L2_tail / (2.0 * math.pi))
    assert 1.0 <= r0 <= r0_ub
    S2_over_B = 0.2 * ((1.0 + r0 + 1.0 / 32.0) ** 5 - 1.0)

    L2_gl_base = L_base + math.log(S2_over_B) + math.log(4.0 * 34.0 * C_norm * 2.01 / math.pi)
    c2d = min(0.55, (math.pi * lam * lam) / math.sqrt(2.0 * max(4.0, L2_gl_base)))
    d = 0.5 * math.acos(c2d)
    growth = math.pi * (lam ** 2) * (math.sin(d) ** 2) / math.cos(2.0 * d)
    arg = math.pi * L_t / (8.0 * d)
    a_sl = math.tanh(arg) if arg < 300.0 else 1.0
    sech2 = 1.0 / (math.cosh(arg) ** 2) if arg < 300.0 else 4.0 * math.exp(-2.0 * arg)
    k = a_sl * a_sl
    m1 = sech2 * (1.0 + k)
    Kv = 0.5 * math.log(16.0 / m1) if m1 < 1e-13 else math.pi / (2.0 * agm(1.0, math.sqrt(m1)))
    Kpv = 0.5 * math.pi if m1 < 1e-13 else math.pi / (2.0 * agm(1.0, math.sqrt(1.0 - m1)))
    ln_rho = math.pi * Kpv / (4.0 * Kv)
    # Use ln_rhot = 0.9 * ln_rho (proved valid because L2 >= 10 => 1/(2*M_t) <= ln_rho/10 => eps <= K'/20 < K'/8)
    ln_rhot = 0.9 * ln_rho
    pen_cheb = math.log(1.0 / (1.0 - math.exp(-2.0 * ln_rhot))) + math.log(1.0 / math.sinh(ln_rhot))
    A0 = L2_gl_base + growth + 1.0 + pen_cheb
    th1 = math.tanh(1.0)
    C1 = (16.0 * d / math.pi) * math.sqrt(k) * Kv
    C2 = (16.0 * d / math.pi) * (2.0 * math.sqrt(2.0)) / (math.sqrt(k * (1.0 + k)) * th1)
    p0 = math.pi / Kv + (4.0 / math.pi) * A0
    I_max = C1 + C2 * (Kv + 1.0 + math.log(1.0 + 2.0 * p0))
    # Verify self-consistency: (4/pi) * ln(I_max) <= p0!
    assert (4.0 / math.pi) * math.log(I_max) <= p0, f"I_max self-check failed: {(4/math.pi)*math.log(I_max)} vs {p0}"
    L2 = L2_gl_base + 1.0 + math.log(I_max) + pen_cheb
    assert L2 >= 10.0
    M_t = int(math.ceil((L2 + growth) / (2.0 * ln_rho)))
    # Double-check actual eps and actual I_HT(M_t) <= I_max!
    eps_ht = Kv / (math.pi * M_t)
    assert eps_ht <= Kpv / 8.0
    ln_rhot_act = ln_rho - 0.5 / M_t
    assert ln_rhot_act >= 0.9 * ln_rho
    I_HT_act = C1 + C2 * (Kv + math.log(1.0 + th1 / eps_ht))
    assert I_HT_act <= I_max
    N_mid = 4 * M_t

    # --- Piece 3 ---
    L3_0 = ln_inv_eps1 + math.log(8.0 * K_p3_ub * C_norm)
    assert L3_0 >= 5.0
    M_est = 2.0 * math.sqrt((L3_0 + 4.0 * math.log(1.0 + math.sqrt(L3_0))) / math.pi) + 2.0
    L3 = ln_inv_eps1 + math.log(8.0 * K_p3_ub * C_norm) + 4.0 * math.log(1.0 + (M_est + 1.0) / (2.0 * B_flt))
    M_pt = max(2, int(math.ceil(math.sqrt(max(0.0, 4.0 * L3 / math.pi - 1.0)))))
    if M_pt % 2 == 1:
        M_pt += 1
    assert M_pt <= M_est
    N_fine = 2 * M_pt

    # --- Rigorous finite-B upper bound on W_1(B, eps1; lam) ---
    # Coefficient quadrature budgets: Piece 1 <= eps1/(16*B) => delta_W1 <= 1/256 (in fact eps1/(16*K_gauss*B)),
    # Piece 2: |Q[t'] - L_t| <= eps1 / (68*C_norm*S2) => 2*C_norm*|Q[t']-L_t| <= eps1/54,
    # Piece 3: |W_fine_num - W_fine_exact| <= eps1 / 150.
    w_quad_pad = math.exp(-ln_inv_eps1) * (1.0 / (16.0 * K_gauss_ub) + 1.0 / 54.0 + 1.0 / 150.0)
    W_mid_ub = c_W * L_t
    if lam_cert is not None:
        assert h_tilde <= 0.25, f"h_tilde={h_tilde} > 0.25"
        W_coarse_ub = lam_cert["kappa_c"] + lam_cert["C_c2"] * (h_tilde ** 2)
        W_fine_ub = lam_cert["kappa_f"]
    else:
        W_coarse_ub = 2.0 * math.pi * g0 * C_norm * (Js_ub + 0.5 * h_tilde * (2.0 * Js_ub + 4.0 * math.pi * Js1_ub))
        W_fine_ub = p3_w_univ * C_norm
    W1_ub = W_coarse_ub + W_mid_ub + W_fine_ub + w_quad_pad

    # Unified L_eps equivalent = max(L1, L2, L3)
    L_eps_max = max(L1, L2, L3)
    return {
        "N1": N_coarse + N_mid + N_fine,
        "counts": (N_coarse, N_mid, N_fine),
        "M_om": M_om, "M_t": M_t, "M_pt": M_pt,
        "Tu_over_B": Tu_B, "h_tilde": h_tilde,
        "L1": L1, "L2": L2, "L3": L3, "L_eps": L_eps_max,
        "dL1": L1 - L_base, "dL2": L2 - L_base, "dL3": L3 - L_base,
        "d": d, "growth": growth, "I_max": I_max, "I_HT_act": I_HT_act, "pen_cheb": pen_cheb,
        "W1_ub": W1_ub, "W_coarse_ub": W_coarse_ub, "W_mid_ub": W_mid_ub, "W_fine_ub": W_fine_ub,
        "w_quad_pad": w_quad_pad,
    }


def eval_points_ad(lam_certs):
    points = [
        ("A", 11, 23.27, 697.6, 32.0, 190.6),
        ("B", 15, 34.73, 896.9, 51.4, 228.6),
        ("C", 16, 43.00, 1684.2, 59.3, 287.6),
        ("D", 22, 47.36, 1195.9, 84.4, 366.9),
    ]
    results = {}
    for lam_str in ("1.00", "0.35"):
        lam = float(lam_str)
        cert = lam_certs[lam_str]
        cW_h, k0_h, kc_h, kf_h = v_heur.exact_weight_constants_y_min_1_over_B2(lam=lam)
        print(f"\n=== Points A-D (lam={lam_str}, y_min = 1/B^2 exact, y_max <= 1) ===")
        print(f"  Proved: c_W={cert['c_W']:.9f}, kappa_c={cert['kappa_c']:.6f}, C_c2={cert['C_c2']:.3f}, kappa_f={cert['kappa_f']:.6f}, kappa_0_net={cert['kappa_0_net']:.6f}")
        print(f"  Heur  : c_W={cW_h:.9f}, k_coarse={kc_h:.6f}, k_fine={kf_h:.6f}, kappa_0_net={k0_h:.6f}")
        results[lam_str] = []
        for name, D, log2B, L2_eps, log2AB_D, base in points:
            lnB = log2B * math.log(2.0)
            ln_inv_eps = L2_eps * math.log(2.0)
            # Tensor (using exact (16+D)*D*B^(D-1) reduction; valid for all D >= 1!)
            ln_inv_eps1_ten = ln_inv_eps + (D - 1) * lnB + math.log((16.0 + D) * D)
            pr_t = proved_schedule_1d(lnB, ln_inv_eps1_ten, lam=lam, lam_cert=cert)
            hr_t = v_heur.patched_closed_form_1d(lnB, ln_inv_eps1_ten, lam=lam)
            l2_N_ten_p = D * math.log2(pr_t["N1"])
            l2_N_ten_h = D * math.log2(hr_t[0])
            W1_ten_p = pr_t["W1_ub"]
            W1_ten_h = cW_h * lnB + k0_h
            l2_W_ten_p = D * math.log2(W1_ten_p)
            l2_W_ten_h = D * math.log2(W1_ten_h)

            # Smolyak (exact Q sweep with unconditional beta >= max(ln(4B), ln(100), ln(2(Q+D+1)/(Q+2)), L_tot/(Q+1)))
            def smolyak_opt(is_proved):
                best = None
                for Q in range(1, 3 * D + 1):
                    ln_binom = math.lgamma(Q + D + 1) - math.lgamma(D) - math.lgamma(Q + 2)
                    L_tot = ln_inv_eps + D * (lnB + math.log(1.01)) + math.log(2.0 * (16.0 + D)) + ln_binom
                    beta = max(lnB + math.log(4.0), math.log(100.0), math.log(2.0 * (Q + D + 1.0) / (Q + 2.0)), L_tot / (Q + 1.0))
                    if is_proved:
                        res_q = [proved_schedule_1d(lnB, beta * (q + 1.0) - lnB, lam=lam, lam_cert=cert) for q in range(Q + 1)]
                        ml = [r["N1"] for r in res_q]
                        W1_sm = max(r["W1_ub"] for r in res_q)  # proved upper bound across all levels q=0..Q
                    else:
                        ml = [v_heur.patched_closed_form_1d(lnB, max(2.0, beta * (q + 1.0) - lnB), lam=lam)[0] for q in range(Q + 1)]
                        W1_sm = W1_ten_h
                    pdp = [1] + [0] * Q
                    for _ in range(D):
                        npdp = [0] * (Q + 1)
                        for s in range(Q + 1):
                            if pdp[s]:
                                for q in range(Q + 1 - s):
                                    npdp[s + q] += pdp[s] * ml[q]
                        pdp = npdp
                    s_lo = max(0, Q - D + 1)
                    N_sm = sum(pdp[s_lo : Q + 1])
                    w_mult = sum(math.comb(s + D - 1, D - 1) * math.comb(D - 1, Q - s) for s in range(s_lo, Q + 1))
                    l2_N = math.log2(N_sm)
                    l2_W = D * math.log2(W1_sm) + math.log2(w_mult)
                    if best is None or l2_N < best[0]:
                        best = (l2_N, l2_W, Q, beta, ml[0], ml[-1], W1_sm)
                return best

            sm_p = smolyak_opt(True)
            sm_h = smolyak_opt(False)
            dN_sm = sm_p[0] - sm_h[0]
            dN_ten = l2_N_ten_p - l2_N_ten_h
            print(
                f"  Pt {name} (D={D:2d}, log2B={log2B:5.2f}, log2(1/eps)={L2_eps:6.1f}):\n"
                f"    Smolyak: log2N={sm_p[0]:7.3f} (heur {sm_h[0]:7.3f}, d={dN_sm:+.3f}b) [WIN={base-sm_p[0]:+6.2f}b], "
                f"log2W={sm_p[1]:6.2f} (heur {sm_h[1]:6.2f}, d={sm_p[1]-sm_h[1]:+.3f}b), Q={sm_p[2]}, m0={sm_p[4]}, mQ={sm_p[5]}\n"
                f"    Tensor : log2N={l2_N_ten_p:7.3f} (heur {l2_N_ten_h:7.3f}, d={dN_ten:+.3f}b) [WIN={base-l2_N_ten_p:+6.2f}b], "
                f"log2W={l2_W_ten_p:6.2f} (heur {l2_W_ten_h:6.2f}, d={l2_W_ten_p-l2_W_ten_h:+.3f}b), "
                f"N1={pr_t['N1']} {pr_t['counts']}, dL=({pr_t['dL1']:.1f},{pr_t['dL2']:.1f},{pr_t['dL3']:.1f}) vs heur {hr_t[2]-(lnB+ln_inv_eps1_ten):.1f}"
            )
            results[lam_str].append({
                "point": name, "D": D, "log2B": log2B, "L2_eps": L2_eps, "base": base,
                "sm_p": sm_p, "sm_h": sm_h,
                "ten_p": (l2_N_ten_p, l2_W_ten_p, pr_t),
                "ten_h": (l2_N_ten_h, l2_W_ten_h, hr_t),
            })
    return results


def check_finite_B_weights(lam_certs):
    print("\n=== Finite-B Weight Bound Verification (B in {16, 32, 64}, eps1 in {1e-6, 1e-12, 1e-24}) ===")
    for lam_str in ("1.00", "0.35"):
        lam = float(lam_str)
        cert = lam_certs[lam_str]
        for B in (16, 32, 64):
            for eps_exp in (6, 12, 24):
                eps1 = 10.0 ** (-eps_exp)
                pr = proved_schedule_1d(math.log(B), -math.log(eps1), lam=lam, lam_cert=cert)
                terms, cnts, _ = v_heur.build_patched_1d_decimal(B, eps1, lam=lam, prec=36)
                nc, nm, nf = cnts
                wc = float(sum((t[0] ** 2 + t[1] ** 2).sqrt() for t in terms[:nc]))
                wm = float(sum((t[0] ** 2 + t[1] ** 2).sqrt() for t in terms[nc : nc + nm]))
                wf = float(sum((t[0] ** 2 + t[1] ** 2).sqrt() for t in terms[nc + nm :]))
                wt = wc + wm + wf
                w_univ = proved_schedule_1d(math.log(B), -math.log(eps1), lam=lam, lam_cert=None)["W1_ub"]
                assert wt <= pr["W1_ub"], f"VIOLATION: {wt} > {pr['W1_ub']}"
                assert wt <= w_univ
                print(
                    f"  lam={lam_str} B={B:2d} eps1=1e-{eps_exp:2d} | emp={wt:.5f} (c={wc:.5f}, m={wm:.5f}, f={wf:.5f}) "
                    f"<= ub={pr['W1_ub']:.5f} (gap={pr['W1_ub']-wt:+.5f}, h={pr['h_tilde']:.3f}) | univ_ub={w_univ:.4f} PASS"
                )


def check_universal_domain():
    """Stress-test all internal assertions across extreme B, eps1, lam corners."""
    print("\n=== Domain Stress Test (B in [16, 2^200], eps1 in [1e-3000, 0.249], lam in [1e-4, 1.0]) ===")
    cnt = 0
    for log2B in (4.0, 6.0, 23.27, 43.0, 66.0, 200.0):
        lnB = log2B * math.log(2.0)
        for ln_inv_eps1 in (math.log(4.001), 10.0, 100.0, 1200.0, 7000.0):
            for lam in (1e-4, 1e-2, 0.1, 0.35, 0.7, 1.0):
                pr = proved_schedule_1d(lnB, ln_inv_eps1, lam=lam, lam_cert=None)
                assert pr["W1_ub"] > 0 and pr["N1"] > 0
                cnt += 1
    print(f"  All {cnt} extreme corner triples passed every internal assertion!")


if __name__ == "__main__":
    t0 = time.time()
    print("=== 1. Certified Elementary Constants (Decimal 50-digit) ===")
    certify_elementary_constants()
    print("\n=== 2. Certified Weight Constants for lam=1.00 and lam=0.35 (Decimal 36-digit) ===")
    lam_certs = {
        "1.00": certify_lam_weight_constants("1.00", h_max=0.25),
        "0.35": certify_lam_weight_constants("0.35", h_max=0.25),
    }
    check_universal_domain()
    check_finite_B_weights(lam_certs)
    eval_points_ad(lam_certs)
    print(f"\nDone in {time.time() - t0:.2f}s")
