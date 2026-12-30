#!/usr/bin/env python3
"""
Self-contained pure-stdlib Python 3 arbitrary-precision Decimal verifier for the
PATCHED 3-Piece Modulated-Frullani + Hale-Trefethen arcsin-sn + Half-Integer Periodic DFT
construction + Accuracy-Level Smolyak sparse grid, with:
  - Exact coarse Gaussian decay y_min = 1 / B^2 (tau_min = sqrt(2) / B), y_max = 1 (tau_max = 1).
  - Patch #1 (Smolyak weighted-l^1 norm): exact factor (16 + D) replacing invalid 16.
  - Patch #2 (Piece-1 Poisson aliasing): exact period T_u = B * (1 + sqrt(1 + 4*L_eps/(pi*alpha0^2)))
    eliminating the sqrt(pi * L_eps) (~36-67 bit) aliasing deficit at large L_eps.
Verifies all 27 cases D in {1, 2, 3}, B in {16, 32, 64}, eps in {10^-6, 10^-12, 10^-24}
plus exact evaluations at Points A, B, C, D.
"""
import math
import time
from decimal import Decimal, getcontext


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


def dec_cos_sin(x, pi_val, ctx):
    two_pi = 2 * pi_val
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


def dec_asin(v, pi_val, ctx):
    fv = max(-1.0, min(1.0, float(v)))
    if abs(fv) > 0.999999:
        sign = Decimal(1) if v >= 0 else Decimal(-1)
        t = ((Decimal(1) - abs(v)) / Decimal(2)).sqrt()
        return sign * (pi_val / Decimal(2) - Decimal(2) * dec_asin(t, pi_val, ctx))
    y = Decimal(str(math.asin(fv)))
    tol = Decimal(10) ** (-(ctx.prec - 3))
    for _ in range(10):
        cy, sy = dec_cos_sin(y, pi_val, ctx)
        dy = (v - sy) / cy
        y += dy
        if abs(dy) <= tol:
            break
    return y


def dec_gauss_legendre(n, pi_val, ctx):
    nodes, weights = [], []
    tol = Decimal(10) ** (-(ctx.prec - 3))
    for i in range((n + 1) // 2):
        ang = pi_val * Decimal(4 * i + 3) / Decimal(4 * n + 2)
        x, _ = dec_cos_sin(ang, pi_val, ctx)
        for _ in range(60):
            p0, p1 = Decimal(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, (Decimal(2 * k - 1) * x * p1 - Decimal(k - 1) * p0) / Decimal(k)
            one_minus_x2 = (Decimal(1) - x) * (Decimal(1) + x)
            dp = Decimal(n) * (x * p1 - p0) / (-one_minus_x2)
            dx = -p1 / dp
            x += dx
            if abs(dx) <= tol:
                break
        p0, p1 = Decimal(1), x
        for k in range(2, n + 1):
            p0, p1 = p1, (Decimal(2 * k - 1) * x * p1 - Decimal(k - 1) * p0) / Decimal(k)
        one_minus_x2 = (Decimal(1) - x) * (Decimal(1) + x)
        dp = Decimal(n) * (x * p1 - p0) / (-one_minus_x2)
        w = Decimal(2) / (one_minus_x2 * dp * dp)
        nodes.append(-x)
        weights.append(w)
        if 2 * i + 1 != n:
            nodes.append(x)
            weights.append(w)
    pairs = sorted(zip(nodes, weights), key=lambda p: p[0])
    return [p[0] for p in pairs], [p[1] for p in pairs]


def dec_elliptic_K_from_m1(m1, pi_val, ctx):
    a, b = Decimal(1), m1.sqrt()
    tol = Decimal(10) ** (-(ctx.prec - 3))
    while abs(a - b) > tol * a:
        a, b = (a + b) / 2, (a * b).sqrt()
    return pi_val / (2 * a)


def dec_jacobi_sncndn(u, k, m1, pi_val, ctx):
    m = Decimal(1) - m1
    tol = Decimal(10) ** (-(ctx.prec - 3))
    a_list, b_list, c_list = [Decimal(1)], [m1.sqrt()], [k]
    while abs(c_list[-1]) > tol * a_list[-1]:
        a, b = a_list[-1], b_list[-1]
        a_list.append((a + b) / 2)
        b_list.append((a * b).sqrt())
        c_list.append((a - b) / 2)
    n = len(a_list) - 1
    phi = (Decimal(2) ** n) * a_list[n] * u
    for i in range(n, 0, -1):
        _, sp = dec_cos_sin(phi, pi_val, ctx)
        ratio = max(Decimal(-1), min(Decimal(1), (c_list[i] / a_list[i]) * sp))
        phi = (phi + dec_asin(ratio, pi_val, ctx)) / 2
    cn, sn = dec_cos_sin(phi, pi_val, ctx)
    dn = (m1 + m * cn * cn).sqrt()
    return sn, cn, dn


def dec_erf(z, pi_val, ctx):
    z2 = -z * z
    s = z
    term = z
    tol = Decimal(10) ** (-(ctx.prec + 2))
    k = 1
    while abs(term) > tol:
        term = term * z2 / Decimal(k)
        s += term / Decimal(2 * k + 1)
        k += 1
    return Decimal(2) * s / pi_val.sqrt()


def patched_closed_form_1d(lnB, ln_inv_eps1, lam=1.0, alpha0=math.sqrt(2.0)):
    """
    Patched closed-form 1D counts with tau_min = alpha0 / B (alpha0 = sqrt(2) => y_min = 1/B^2)
    and tau_max = 1 (y_max = 1).
    """
    L_base = lnB + ln_inv_eps1
    L_eps = L_base + 2.5 * math.log(max(4.0, L_base)) + 9.0

    # Patched Piece 1 (exact alias shift B + ...):
    Tu_over_B = 1.0 + math.sqrt(1.0 + 4.0 * L_eps / (math.pi * alpha0 * alpha0))
    # Frequency decay of G0_hat(omega): y0 = alpha0^2 / B^2, lifted by 0.5 * y0:
    # Fourier Gaussian exponent is -(pi / (0.5 * y0)) * ... wait:
    # Let's check exact Fourier transform exponent when y0 = alpha0^2 / B^2 and lift is +0.5 * pi * y0 * u^2!
    # Complete square: -pi*y0*(u - s)^2 + 0.5*pi*y0*u^2 = -0.5*pi*y0*(u - 2s)^2 + pi*y0*s^2!
    # Fourier transform of exp(-0.5 * pi * y0 * (u - 2s)^2) * sin(2*pi*lam*tau_min*(u - s))/(u - s)
    # has Gaussian decay exp(-(pi / (0.5 * y0)) * (|omega| - lam * tau_min)_+^2) = exp(-(2*pi / y0) * (|omega| - lam*tau_min)_+^2)!
    # Wait: check that factor 2!
    # int exp(-a * x^2 - 2*pi*i*om*x) dx = sqrt(pi/a) * exp(-pi^2 * om^2 / a).
    # With a = 0.5 * pi * y0: pi^2 * om^2 / (0.5 * pi * y0) = (2 * pi / y0) * om^2!!
    # YES!! So (2 * pi / y0) * (M_om * h_om - lam * tau_min)^2 >= L_eps
    # <=> B * M_om * h_om >= alpha0 * (lam + sqrt(L_eps / (2 * pi)))!!
    om_max_B = alpha0 * (lam + math.sqrt(L_eps / (2.0 * math.pi)))
    M_om = int(math.ceil(Tu_over_B * om_max_B))
    N_coarse = 2 * M_om + 1

    # Piece 2: conformal arcsin-sn GL on [ln(alpha0 / B), 0], length L_t = ln(B / alpha0)
    L_t = lnB - math.log(alpha0)
    c2d = min(0.55, (math.pi * lam * lam) / math.sqrt(2.0 * L_eps))
    d = 0.5 * math.acos(c2d)
    growth = math.pi * (lam ** 2) * (math.sin(d) ** 2) / math.cos(2.0 * d)
    arg = math.pi * L_t / (8.0 * d)
    sech2 = 1.0 / (math.cosh(arg) ** 2) if arg < 350.0 else 4.0 * math.exp(-2.0 * arg)
    a_sl = math.tanh(arg) if arg < 350.0 else 1.0
    m1 = sech2 * (1.0 + a_sl * a_sl)
    if m1 < 1e-14:
        Kv = 0.5 * math.log(16.0 / m1)
        Kpv = 0.5 * math.pi
    else:
        a, b = 1.0, math.sqrt(m1)
        while abs(a - b) > 1e-15 * a:
            a, b = 0.5 * (a + b), math.sqrt(a * b)
        Kv = math.pi / (2.0 * a)
        a2, b2 = 1.0, math.sqrt(1.0 - m1)
        while abs(a2 - b2) > 1e-15 * a2:
            a2, b2 = 0.5 * (a2 + b2), math.sqrt(a2 * b2)
        Kpv = math.pi / (2.0 * a2)
    rate = 0.5 * math.pi * Kpv / Kv
    M_t = int(math.ceil((L_eps + growth) / rate))
    N_mid = 4 * M_t

    # Piece 3: Half-integer periodic DFT at y_fine = 0.5
    M_pt = int(math.ceil(2.0 * math.sqrt(L_eps / math.pi)))
    if M_pt % 2 == 1:
        M_pt += 1
    N_fine = 2 * M_pt

    return (N_coarse + N_mid + N_fine), (N_coarse, N_mid, N_fine), L_eps, d, M_om, M_t, M_pt, Tu_over_B


def build_patched_1d_decimal(B, eps1, lam=1.0, prec=46):
    ctx = getcontext()
    ctx.prec = prec
    pi_v = dec_pi(ctx)

    alpha0_flt = math.sqrt(2.0)
    N1, counts, L_eps, d_flt, M_om, M_t, M_pt, Tu_over_B = patched_closed_form_1d(
        math.log(float(B)), -math.log(eps1), lam=lam, alpha0=alpha0_flt
    )
    B_dec = Decimal(B)
    alpha0_dec = Decimal(2).sqrt()
    gamma = Decimal(str(lam))
    C_norm = Decimal(1) / (pi_v * dec_erf(gamma * pi_v.sqrt(), pi_v, ctx))
    tau_min = alpha0_dec / B_dec
    y0 = tau_min * tau_min # = 2 / B^2 -> y_coarse = y0 / 2 = 1 / B^2!
    L_eps_dec = Decimal(str(L_eps))

    terms = []

    # Piece 1 (with patched h_om = 1 / (B * (1 + sqrt(1 + 4*L_eps/(pi*alpha0^2))))):
    Tu_dec = B_dec * (Decimal(1) + (Decimal(1) + Decimal(4) * L_eps_dec / (pi_v * Decimal(2))).sqrt())
    h_om = Decimal(1) / Tu_dec
    g = gamma * tau_min
    c_mid = (B_dec - Decimal(1)) / Decimal(2)

    N_u_grid = 4 * M_om + 8
    du = Decimal(1) / (Decimal(N_u_grid) * h_om)
    n_s = max(36, int(math.ceil(1.5 * L_eps)))
    sx_gl, sw_gl = dec_gauss_legendre(n_s, pi_v, ctx)

    s_nodes = []
    for sx, sw in zip(sx_gl, sw_gl):
        s = Decimal('0.5') * B_dec * sx
        cgs, sgs = dec_cos_sin(Decimal(2) * pi_v * g * s, pi_v, ctx)
        s_nodes.append((s, Decimal('0.5') * B_dec * sw, cgs, sgs))

    u_pos, Hw_pos = [], []
    # Note: H(u) = exp(+0.5*pi*y0*u^2) * int_{-B/2}^{B/2} exp(-pi*y0*(u-s)^2)... decays as exp(-0.5*pi*y0*(|u| - B)^2)!
    u_trunc = B_dec * (Decimal(1) + (Decimal(2) * (L_eps_dec + Decimal(16)) / (pi_v * Decimal(2))).sqrt())
    j_max = int(math.ceil(float(u_trunc / du)))
    two_pi_g = Decimal(2) * pi_v * g
    for j in range(0, j_max + 1):
        u = Decimal(j) * du
        cgu, sgu = dec_cos_sin(two_pi_g * u, pi_v, ctx)
        s_acc = Decimal(0)
        for s, dsw, cgs, sgs in s_nodes:
            v = u - s
            sinc_v = two_pi_g if abs(v) < Decimal('1e-18') else (sgu * cgs - cgu * sgs) / v
            s_acc += dsw * (-pi_v * y0 * v * v).exp() * sinc_v
        H_val = (Decimal('0.5') * pi_v * y0 * u * u).exp() * (C_norm * s_acc)
        factor = Decimal(1) if j == 0 else Decimal(2)
        u_pos.append(u)
        Hw_pos.append(factor * du * H_val)

    cos_step, sin_step = [], []
    for u in u_pos:
        cs, sn_v = dec_cos_sin(Decimal(2) * pi_v * h_om * u, pi_v, ctx)
        cos_step.append(cs)
        sin_step.append(sn_v)
    cur_cos = [Decimal(1)] * len(u_pos)
    cur_sin = [Decimal(0)] * len(u_pos)
    w_coarse_pos = []
    for _ in range(0, M_om + 1):
        hat_val = Decimal(0)
        for idx_u, hw in enumerate(Hw_pos):
            hat_val += hw * cur_cos[idx_u]
        w_coarse_pos.append(h_om * hat_val)
        for idx_u in range(len(u_pos)):
            cc, ss = cur_cos[idx_u], cur_sin[idx_u]
            dc, ds = cos_step[idx_u], sin_step[idx_u]
            cur_cos[idx_u] = cc * dc - ss * ds
            cur_sin[idx_u] = ss * dc + cc * ds

    y_coarse = Decimal('0.5') * y0 # = 1 / B^2 EXACT!
    for m in range(-M_om, M_om + 1):
        terms.append((w_coarse_pos[abs(m)], Decimal(0), y_coarse, c_mid, Decimal(m) * h_om))

    # Piece 2: Middle conformal arcsin-sn GL on [ln(sqrt(2)/B), 0]
    t_min = tau_min.ln()
    t0 = Decimal('0.5') * t_min
    L_dec = -t_min
    d_dec = Decimal(str(d_flt))
    arg = pi_v * L_dec / (Decimal(8) * d_dec)
    e_m2arg = (-Decimal(2) * arg).exp()
    a_slit = (Decimal(1) - e_m2arg) / (Decimal(1) + e_m2arg)
    sech2 = Decimal(4) * e_m2arg / ((Decimal(1) + e_m2arg) ** 2)
    k_mod = a_slit * a_slit
    m1 = sech2 * (Decimal(1) + k_mod)
    K_val = dec_elliptic_K_from_m1(m1, pi_v, ctx)
    vx_gl, vw_gl = dec_gauss_legendre(M_t, pi_v, ctx)

    c_left = Decimal('-0.5')
    c_right = B_dec - Decimal('0.5')
    for v, wv in zip(vx_gl, vw_gl):
        u_ell = (Decimal(2) * K_val / pi_v) * dec_asin(v, pi_v, ctx)
        sn, cn, dn = dec_jacobi_sncndn(u_ell, k_mod, m1, pi_v, ctx)
        w_disk = a_slit * sn
        one_minus_w2 = sech2 + k_mod * cn * cn
        one_minus_v2 = (Decimal(1) - v) * (Decimal(1) + v)
        dw_dv = a_slit * cn * dn * (Decimal(2) * K_val / pi_v) / one_minus_v2.sqrt()
        ln_arg = (((Decimal(1) + abs(w_disk)) ** 2) / one_minus_w2).ln()
        artanh_w = Decimal('0.5') * (ln_arg if w_disk >= 0 else -ln_arg)
        t = t0 + (Decimal(4) * d_dec / pi_v) * artanh_w
        dt_dv = (Decimal(4) * d_dec / pi_v) / one_minus_w2 * dw_dv
        wt = wv * dt_dv
        tau = t.exp()
        y = tau * tau # >= 2 / B^2 > 1 / B^2, and <= 1!
        xi = gamma * tau
        coeff = C_norm * wt / Decimal(2)
        terms.append((Decimal(0), -coeff, y, c_left, xi))
        terms.append((Decimal(0), +coeff, y, c_left, -xi))
        terms.append((Decimal(0), +coeff, y, c_right, xi))
        terms.append((Decimal(0), -coeff, y, c_right, -xi))

    # Piece 3: Fine half-integer periodic DFT at y_fine = 0.5
    y_fine = Decimal('0.5')
    n_hi = max(36, int(math.ceil(1.8 * L_eps)))
    hx_gl, hw_gl = dec_gauss_legendre(n_hi, pi_v, ctx)
    h_vals = []
    for k in range(-M_pt // 2, M_pt // 2):
        x = Decimal(k) + Decimal('0.5')
        tau_hi = ((L_eps_dec + Decimal(14)) / (pi_v * x * x)).sqrt()
        if tau_hi <= Decimal(1):
            r_val = Decimal(0)
        else:
            t_b = tau_hi.ln()
            s_hi = Decimal(0)
            for ux, uw in zip(hx_gl, hw_gl):
                t = Decimal('0.5') * t_b * (Decimal(1) + ux)
                tau = t.exp()
                _, sin_hi = dec_cos_sin(Decimal(2) * pi_v * gamma * tau * x, pi_v, ctx)
                s_hi += Decimal('0.5') * t_b * uw * (-pi_v * ((tau * x) ** 2)).exp() * sin_hi
            r_val = C_norm * s_hi
        h_vals.append((x, (pi_v * y_fine * x * x).exp() * r_val))

    for m in range(-M_pt // 2, M_pt // 2):
        xi = Decimal(m) / Decimal(M_pt)
        re_acc, im_acc = Decimal(0), Decimal(0)
        for x, hv in h_vals:
            cs, sn_v = dec_cos_sin(Decimal(2) * pi_v * xi * x, pi_v, ctx)
            re_acc += hv * cs
            im_acc -= hv * sn_v
        re_acc /= Decimal(M_pt)
        im_acc /= Decimal(M_pt)
        terms.append((re_acc, im_acc, y_fine, c_left, xi))
        terms.append((-re_acc, -im_acc, y_fine, c_right, xi))

    return terms, counts, pi_v


def eval_1d_grid(terms, R_eval, pi_v, ctx, L_cut):
    n_len = 2 * R_eval + 1
    re_arr = [Decimal(0)] * n_len
    im_arr = [Decimal(0)] * n_len
    for wr, wi, y, c, xi in terms:
        rad = int(math.ceil(float(((L_cut + Decimal(8)) / (pi_v * y)).sqrt()))) + 1
        c_int = int(round(float(c)))
        n_lo = max(-R_eval, c_int - rad)
        n_hi = min(R_eval, c_int + rad)
        if n_lo > n_hi:
            continue
        d0 = Decimal(n_lo) - c
        cs0, sn0 = dec_cos_sin(Decimal(2) * pi_v * xi * d0, pi_v, ctx)
        dcs, dsn = dec_cos_sin(Decimal(2) * pi_v * xi, pi_v, ctx)
        g_cur = (-pi_v * y * d0 * d0).exp()
        g_step = (-pi_v * y * (Decimal(2) * d0 + Decimal(1))).exp()
        g_step2 = (-Decimal(2) * pi_v * y).exp()
        p_re, p_im = cs0, sn0
        for n in range(n_lo, n_hi + 1):
            idx = n + R_eval
            re_arr[idx] += g_cur * (wr * p_re - wi * p_im)
            im_arr[idx] += g_cur * (wr * p_im + wi * p_re)
            np_re = p_re * dcs - p_im * dsn
            p_im = p_re * dsn + p_im * dcs
            p_re = np_re
            g_cur *= g_step
            g_step *= g_step2
    return re_arr, im_arr


def verify_case(D, B, eps_exp, lam=1.0):
    prec = max(34, eps_exp + 20)
    ctx = getcontext()
    ctx.prec = prec
    eps_flt = 10.0 ** (-eps_exp)
    eps_dec = Decimal(10) ** (-eps_exp)
    eps1_flt = eps_flt if D == 1 else eps_flt / ((16.0 + D) * D * (B ** (D - 1)))

    terms, counts, pi_v = build_patched_1d_decimal(B, eps1_flt, lam=lam, prec=prec)
    N1 = len(terms)
    W1 = sum((wr * wr + wi * wi).sqrt() for wr, wi, _, _, _ in terms)
    ymin = min(y for _, _, y, _, _ in terms)
    ymax = max(y for _, _, y, _, _ in terms)
    B_dec = Decimal(B)
    assert abs(ymin * B_dec * B_dec - Decimal(1)) < Decimal('1e-30'), f"ymin*B^2 != 1: {ymin*B_dec*B_dec}"
    assert ymax <= Decimal(1), f"ymax > 1: {ymax}"

    L_cut = Decimal(eps_exp + 14) * Decimal(10).ln() + Decimal(D) * B_dec.ln()
    R_eval = int(math.ceil(float((L_cut / (pi_v * ymin)).sqrt()))) + B
    re_arr, im_arr = eval_1d_grid(terms, R_eval, pi_v, ctx, L_cut)
    abs_arr = [(re_arr[i] * re_arr[i] + im_arr[i] * im_arr[i]).sqrt() for i in range(2 * R_eval + 1)]
    w1_fac = [(Decimal(1) + Decimal(m) / B_dec) ** 4 for m in range(R_eval + 1)]

    in_err = Decimal(0)
    in_re = [re_arr[n + R_eval] for n in range(B)]
    in_im = [im_arr[n + R_eval] for n in range(B)]
    if D == 1:
        for n1 in range(B):
            dr, di = in_re[n1] - Decimal(1), in_im[n1]
            in_err += w1_fac[n1] * (dr * dr + di * di).sqrt()
    elif D == 2:
        for n1 in range(B):
            r1, i1 = in_re[n1], in_im[n1]
            pr, pi_p = r1 * r1 - i1 * i1 - Decimal(1), Decimal(2) * r1 * i1
            in_err += w1_fac[n1] * (pr * pr + pi_p * pi_p).sqrt()
            for n2 in range(n1 + 1, B):
                r2, i2 = in_re[n2], in_im[n2]
                pr, pi_p = r1 * r2 - i1 * i2 - Decimal(1), r1 * i2 + i1 * r2
                in_err += Decimal(2) * w1_fac[n2] * (pr * pr + pi_p * pi_p).sqrt()
    elif D == 3:
        for n1 in range(B):
            r1, i1 = in_re[n1], in_im[n1]
            for n2 in range(n1, B):
                r2, i2 = in_re[n2], in_im[n2]
                r12, i12 = r1 * r2 - i1 * i2, r1 * i2 + i1 * r2
                for n3 in range(n2, B):
                    r3, i3 = in_re[n3], in_im[n3]
                    pr, pi_p = r12 * r3 - i12 * i3 - Decimal(1), r12 * i3 + i12 * r3
                    mult = Decimal(1) if n1 == n3 else (Decimal(3) if (n1 == n2 or n2 == n3) else Decimal(6))
                    in_err += mult * w1_fac[n3] * (pr * pr + pi_p * pi_p).sqrt()

    out_err, S_prev, Sin_prev = Decimal(0), Decimal(0), Decimal(0)
    for M in range(R_eval + 1):
        S_cur = abs_arr[R_eval] if M == 0 else (S_prev + abs_arr[R_eval + M] + abs_arr[R_eval - M])
        Sin_cur = (Sin_prev + abs_arr[R_eval + M]) if M < B else Sin_prev
        out_err += w1_fac[M] * ((S_cur ** D - S_prev ** D) - (Sin_cur ** D - Sin_prev ** D))
        S_prev, Sin_prev = S_cur, Sin_cur

    l1_1d_bound = S_prev + Decimal(2) * W1 * (-pi_v * ymin * Decimal((R_eval - B) ** 2)).exp()
    tail_1d = Decimal(0)
    for M in range(R_eval + 1, R_eval + 4 * B + 1):
        wm = (Decimal(1) + Decimal(M) / B_dec) ** 4
        tail_1d += Decimal(2) * wm * W1 * (-pi_v * ymin * Decimal((M - B) ** 2)).exp()
    out_total = out_err + Decimal(D) * (l1_1d_bound ** (D - 1)) * tail_1d
    tot_err = in_err + out_total
    assert tot_err <= eps_dec, f"Error {tot_err} > {eps_dec} at D={D}, B={B}, eps=1e-{eps_exp}"
    return N1 ** D, N1, counts, float(W1 ** D), float(W1), float(ymin * B_dec * B_dec), float(ymax), float(tot_err)


def exact_weight_constants_y_min_1_over_B2(lam=1.0):
    """Exact universal weight constants (c_W, kappa_0) when tau_min = sqrt(2)/B (y_min = 1/B^2) and tau_max = 1."""
    C_norm = 1.0 / (math.pi * math.erf(lam * math.sqrt(math.pi)))
    # Rescaled Piece 1 with y0*B^2 = 2, g*B = sqrt(2)*lam:
    # H0(u) = exp(+pi * u^2) * C_norm * int_{-1/2}^{1/2} exp(-2*pi*(u - s)^2) * sin(2*pi*sqrt(2)*lam*(u - s))/(u - s) ds
    n_gl = 64
    xs, ws = [], []
    for i in range(1, n_gl + 1):
        x = math.cos(math.pi * (i - 0.25) / (n_gl + 0.5))
        for _ in range(60):
            p0, p1 = 1.0, x
            for k in range(2, n_gl + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n_gl * (x * p1 - p0) / (x * x - 1.0)
            dx = -p1 / dp
            x += dx
            if abs(dx) < 1e-16:
                break
        xs.append(x)
        ws.append(2.0 / ((1.0 - x * x) * dp * dp))

    du = 0.02
    u_vals = []
    g0 = math.sqrt(2.0) * lam
    for j in range(0, 360):
        u = j * du
        acc = 0.0
        for x, w in zip(xs, ws):
            v = u - 0.5 * x
            sinc_v = 2.0 * math.pi * g0 if abs(v) < 1e-14 else math.sin(2.0 * math.pi * g0 * v) / v
            acc += 0.5 * w * math.exp(-2.0 * math.pi * v * v) * sinc_v
        H0 = math.exp(math.pi * u * u) * C_norm * acc
        u_vals.append((u, (1.0 if j == 0 else 2.0) * du * H0))
    dom = 0.0025
    k_coarse = sum(
        (1.0 if m == 0 else 2.0) * dom * abs(sum(hw * math.cos(2.0 * math.pi * (m * dom) * u) for u, hw in u_vals))
        for m in range(0, 2400)
    )
    # Piece 3 is identical (tau_max = 1, y_fine = 0.5)
    h_seq = []
    for k in range(-12, 12):
        x = k + 0.5
        t_b = math.log(max(1.0 + 1e-12, math.sqrt(45.0 / (math.pi * x * x))))
        acc = 0.0
        if t_b > 1e-11:
            for ux, uw in zip(xs, ws):
                t = 0.5 * t_b * (1.0 + ux)
                tau = math.exp(t)
                acc += 0.5 * t_b * uw * math.exp(-math.pi * (tau * x) ** 2) * math.sin(2.0 * math.pi * lam * tau * x)
        h_seq.append((x, math.exp(0.5 * math.pi * x * x) * C_norm * acc))
    Nth = 2000
    k_fine = 0.0
    for m in range(Nth):
        th = -0.5 + (m + 0.5) / Nth
        re = sum(hv * math.cos(2.0 * math.pi * th * x) for x, hv in h_seq)
        im = sum(-hv * math.sin(2.0 * math.pi * th * x) for x, hv in h_seq)
        k_fine += 2.0 * math.hypot(re, im) / Nth
    # Note Piece 2 integrates over [ln(sqrt(2)/B), 0] of length ln(B) - 0.5*ln(2), so W_mid = 2*C_norm*(ln(B) - 0.5*ln(2))!
    cW = 2.0 * C_norm
    kappa0_net = k_coarse + k_fine - cW * 0.5 * math.log(2.0)
    return cW, kappa0_net, k_coarse, k_fine


if __name__ == "__main__":
    t0 = time.time()
    print("=== 1. 46-Digit Decimal Verification: D in {1,2,3}, B in {16,32,64}, eps in {1e-6,1e-12,1e-24} (y_min = 1/B^2 EXACT) ===")
    for D in (1, 2, 3):
        for B in (16, 32, 64):
            for eps_exp in (6, 12, 24):
                N, N1, cnts, W, W1, ym_B2, ymax, etot = verify_case(D, B, eps_exp, lam=1.0)
                print(
                    f"D={D} B={B:2d} eps=1e-{eps_exp:2d} | N={N:10d} (N1={N1:3d} {cnts}) | "
                    f"W1={W1:.5f} | ymin*B^2={ym_B2:.4f} ymax={ymax:.3f} | err={etot:.3e} PASS"
                )

    print("\n=== 2. Exact Weight Constants & Patched Points A-D Evaluation (y_min = 1/B^2, y_max <= 1) ===")
    for lam in (1.0, 0.35):
        cW, k0, kc, kf = exact_weight_constants_y_min_1_over_B2(lam=lam)
        print(f"[lam={lam:.2f}] c_W = {cW:.9f}, kappa_0 = {k0:.9f} (k_coarse={kc:.6f}, k_fine={kf:.6f})")
        points = [
            ("A", 11, 23.27, 697.6, 32.0, 190.6),
            ("B", 15, 34.73, 896.9, 51.4, 228.6),
            ("C", 16, 43.00, 1684.2, 59.3, 287.6),
            ("D", 22, 47.36, 1195.9, 84.4, 366.9),
        ]
        for name, D, log2B, L2_eps, log2AB_D, base in points:
            lnB = log2B * math.log(2.0)
            ln_inv_eps = L2_eps * math.log(2.0)
            W1 = cW * lnB + k0
            l2_W_ten = D * math.log2(W1)
            ln_inv_eps1 = ln_inv_eps + (D - 1) * lnB + math.log((16.0 + D) * D)
            N1_ten, c_ten, *_ = patched_closed_form_1d(lnB, ln_inv_eps1, lam=lam)
            l2_N_ten = D * math.log2(N1_ten)

            best = None
            for Q in range(1, 3 * D + 1):
                ln_binom = math.lgamma(Q + D + 1) - math.lgamma(D) - math.lgamma(Q + 2)
                L_tot = ln_inv_eps + D * (lnB + math.log(1.01)) + math.log(2.0 * (16.0 + D)) + ln_binom
                beta = max(math.log(100.0), L_tot / (Q + 1.0))
                if math.exp(-beta) * (Q + D + 1.0) / (Q + 2.0) > 0.5:
                    beta = max(beta, math.log(2.0 * (Q + D + 1.0) / (Q + 2.0)))
                m_list = [patched_closed_form_1d(lnB, max(2.0, beta * (q + 1.0) - lnB), lam=lam)[0] for q in range(Q + 1)]
                pdp = [1] + [0] * Q
                for _ in range(D):
                    npdp = [0] * (Q + 1)
                    for s in range(Q + 1):
                        if pdp[s]:
                            for q in range(Q + 1 - s):
                                npdp[s + q] += pdp[s] * m_list[q]
                    pdp = npdp
                s_lo = max(0, Q - D + 1)
                N_sm = sum(pdp[s_lo : Q + 1])
                w_mult = sum(math.comb(s + D - 1, D - 1) * math.comb(D - 1, Q - s) for s in range(s_lo, Q + 1))
                l2_N = math.log2(N_sm)
                l2_W = l2_W_ten + math.log2(w_mult)
                if best is None or l2_N < best[0]:
                    best = (l2_N, l2_W, Q, m_list[0], m_list[-1], beta)
            l2_N, l2_W, Q, m0, mQ, beta = best
            print(
                f"  Point {name} (D={D:2d}): Smolyak log2(N)={l2_N:7.3f} [WIN={base - l2_N:+6.2f} b], log2(W)={l2_W:6.2f} (Q={Q:2d}, m0={m0}, mQ={mQ}) | "
                f"Tensor log2(N)={l2_N_ten:7.3f} [WIN={base - l2_N_ten:+6.2f} b], log2(W)={l2_W_ten:6.2f}"
            )
    print(f"Done in {time.time() - t0:.2f}s")
