#!/usr/bin/env python3
"""
Hostile audited outward-rounded FP48 complexity & peak-RAM sweep comparing:
  - Baseline v2_WC_P0two (exact reproduction of legacy float-mul v2_WC_P0two baseline)
  - balanced_base_b (Part 1, with FIXED Gen E^4 E_off = 3*s*(s-1) and E_conv = 8*s^2!)
  - balanced_base_b + cubic_pencil_8pt (Part 2, k_mult = 2x and 4x, reported separately!)
  - Both tight_l1 and lam0_base, WC and TYP, P_0 = 2, plus P-256 (aarch64_p256).

All outputs go strictly into <this-dir>/. Read-only imports only.
"""
import json
import math
import os
import sys
import time
from typing import Any, Callable, Dict, List, Optional, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


import run_hkz_fp48_sweep as rh
import sweep_cr0_v2 as base

p25 = rh.p25
S48 = rh.S48
LN2 = rh.LN2

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def eval_cr0_v2_bal_fp48(
    n: int,
    a: int,
    family: str = "gen_e4",
    regime: str = "WC",                 # "WC" | "TYP"
    eps_mode: str = "tight_l1",         # "tight_l1" | "lam0_base"
    use_p0_two: bool = True,
    balanced_mode: bool = False,        # True = balanced base-B u'_m in [-h, h], odd B_bal = 2h+1
    bal_fix_eoff_econv: bool = True,    # True = audited fix (Gen E^4: E_off=3s(s-1), E_conv=8s^2)
    cubic_pencil_kmult: int = 0,        # 0 = off; 2 or 4 = cubic_pencil_8pt
    theta_flip_det: float = 0.861,
    a_name: str = "767/1024",
    R_eff_sq: float = 1.0 / 0.73,
    cost_model: str = "bit_ops",
    p256_mode: bool = False,
    use_cached_q: bool = False,
    use_cert_tbb: bool = True,
    fix_guard: bool = True,
    fix_dtaylor: bool = True,
    cvp_q_mode: str = "B",
    mul_mode: str = "exact",
) -> Optional[Tuple[Tuple[int, int], Dict[str, Any]]]:
    if not balanced_mode:
        # Exact delegation to read-only baseline!
        return base.eval_cr0_v2_fp48(
            n, a, family=family, regime=regime, eps_mode=eps_mode,
            use_p0_two=use_p0_two, theta_flip_det=theta_flip_det, a_name=a_name,
            R_eff_sq=R_eff_sq, cost_model=cost_model, p256_mode=p256_mode,
            use_cached_q=use_cached_q, cubic_pencil_kmult=cubic_pencil_kmult,
            use_cert_tbb=use_cert_tbb, fix_guard=fix_guard, fix_dtaylor=fix_dtaylor,
            cvp_q_mode=cvp_q_mode, mul_mode=mul_mode,
        )

    if a < 2:
        return None
    if p256_mode:
        assert n == 256 and family == "gen_e4" and cost_model == "aarch64_p256"
        B = p25._j_ceil_kth_root(p25._P256_R, a)
    else:
        B = p25._j_ceil_kth_root(1 << n, a)
    if B < 3:
        return None

    # Balanced symmetric base-B: round even B up by +1 so B_bal = 2h + 1, digits u'_m in [-h, h]
    B_bal = B if (B % 2 == 1) else (B + 1)
    h = (B_bal - 1) // 2
    assert B_bal == 2 * h + 1 and h >= 1

    if family == "cm_e2":
        s_cols, m_net, m_marks, n_theta_vars, net_mult, boxes_max, deg_m = a, a, 2 * a, 2, 2, a, 2
    elif family == "gen_e4":
        s_cols, m_net, m_marks, n_theta_vars, net_mult, boxes_max, deg_m = 2 * a, 2 * a, 4 * a, 4, 4, a * a, 4
    else:
        raise ValueError(family)

    if cubic_pencil_kmult > 0:
        if m_marks <= 8:
            return None
        m_marks = m_marks - 8

    s_lat = s_cols + n_theta_vars
    D_tot = s_lat
    M_inf = h + 2
    S_2 = s_cols * M_inf * M_inf + 2
    H_r = s_cols * M_inf + 2
    deg_wt_D_net = 4 * m_net + (m_net * (m_net - 1)) // 2
    deg_wt_1net = 16 * H_r * H_r + S_2 + (M_inf * M_inf) * deg_wt_D_net
    if cubic_pencil_kmult > 0:
        deg_wt_1net = cubic_pencil_kmult * deg_wt_1net + 144 * M_inf * M_inf
        # Hard-assert exact algebraic S-degree bound covers balanced 8pt h_I(S)!
        if family == "gen_e4":
            assert (18 * a * a - 8 * a) * M_inf * M_inf + 12 * a + 16 <= 4 * deg_wt_1net
        else:
            assert (3 * a * a) * M_inf * M_inf + 6 * a + 8 <= 2 * deg_wt_1net
    K = 2 * net_mult * deg_wt_1net + 4 * m_marks
    L_max = (math.isqrt(1 + 8 * K) - 1) // 2 + 1
    assert (L_max * (L_max + 1)) // 2 > K and ((L_max + 1) * (L_max + 2)) // 2 > K

    # E_* = 16*net_mult*K when cubic_pencil_kmult > 0 (since deg_S A_W = 4, deg_S x_W^2 = 4 vs 2 in db0)
    E_star = (16 if cubic_pencil_kmult > 0 else 8) * net_mult * K
    E_q = (n_theta_vars // 2) * (L_max + 1) * (L_max + 2)
    E_kv = 8 * s_cols * L_max * M_inf
    E_diag = 4 * s_cols * s_cols * M_inf * M_inf
    if family == "gen_e4" and bal_fix_eoff_econv:
        # Audited balanced D_{net,sym} fix:
        #   diag_D = 2a, cross p_max = 2 -> net Theta <= 28a^2 - 28a (a>=3) or 64 (a=2)
        #   E_diag + E_off = 16a^2 + 3*(2a)*(2a-1) = 28a^2 - 6a
        E_off = 3 * s_cols * (s_cols - 1) * M_inf * M_inf
        bal_net_th = (24 * a * a - 16 * a + max(0, 4 * a * a - 12 * a)) * M_inf * M_inf
        assert bal_net_th <= E_diag + E_off
        E_conv = 8 * s_cols * s_cols * M_inf * M_inf  # 32a^2 >= 32a^2 - 28a
        assert (32 * a * a - 28 * a) * M_inf * M_inf <= E_conv
    else:
        E_off = 2 * s_cols * (s_cols - 1) * M_inf * M_inf
        if family == "cm_e2":
            bal_net_th = (4 * a * a - 2 * a + max(0, a * a - 3 * a)) * M_inf * M_inf
            assert bal_net_th <= E_diag + E_off
        E_conv = 6 * s_cols * s_cols * M_inf * M_inf
        if family == "cm_e2":
            assert (6 * a * a - 6 * a) * M_inf * M_inf <= E_conv

    E_xi = s_cols * M_inf * M_inf + s_cols * (s_cols - 1) * M_inf * M_inf
    E_U = 10 * s_cols * s_cols * M_inf * M_inf
    E_tp = 6 * s_cols * s_cols * M_inf * M_inf
    E_lin = 4 * s_cols * M_inf + 4 * net_mult * L_max + 32
    W_nonlam_max = E_kv + E_diag + E_off + E_xi + E_U + E_tp + E_lin
    N_0 = 1 + E_star + K * (E_q + W_nonlam_max)
    n_bases = 4 * s_cols * s_cols + 24 * s_cols + 48

    max_coord = max(h, 2 * L_max + 1) + 2
    L_box_bits = max_coord.bit_length()
    thue_bits = p25.ceil_div(n, 2) + 2
    LamZ_bits = (E_q + W_nonlam_max + E_conv) * thue_bits + (s_cols + 2 * n_theta_vars) * L_box_bits + 32
    E_excl = (4 * n_bases + 16) * (n + 4)
    l2_Xcrt, sum_p_l2 = p25._j_certified_crt_dusart_fp48((LamZ_bits << 48, LamZ_bits << 48), E_excl)
    Pi_crt_iv = (sum_p_l2[0] - (2 << 48), sum_p_l2[1] - ((199 * S48) // 100))
    l2_Xcrt_bits = p25.ceil_div(l2_Xcrt[1], S48)

    # l2_Bstar uses |u'_m| <= h (so +2 => h + 2), while W_u = B_bal = 2h + 1 (exact integer span!)
    l2_Bstar = p25.fp48_add(
        p25.fp48_add(
            p25.fp48_scale_int(p25.log2_pos_int_fp48(h + 2), s_cols),
            p25.fp48_scale_int(p25.log2_pos_int_fp48(2 * L_max + 3), n_theta_vars),
        ),
        p25.fp48_scale_int(p25.log2_pos_int_fp48(max_coord), n_theta_vars),
    )
    l2_Bstar_bits = p25.ceil_div(l2_Bstar[1], S48)

    if use_p0_two:
        P_0 = 2
        P_fft = l2_Bstar_bits + l2_Xcrt_bits + 16
    else:
        P_0 = 8 + 2 * l2_Xcrt_bits
        P_fft = 0

    Lam0_base = p25.ceil_div(l2_Bstar[1] + ((P_0 + 24) << 48), S48)
    Lam0_ind_tight = P_0 + 24 + deg_m * L_box_bits

    # Exact integer axis count W_u = B_bal = 2h + 1 (NOT h!)
    W_u, W_k = B_bal, 2 * L_max + 1
    if W_u < 16 or W_k < 16:
        return None
    lnWu, lnWk = math.log(W_u), math.log(W_k)
    M_req_equiv = (Lam0_base + 32) if eps_mode == "lam0_base" else Lam0_ind_tight
    ln_e = M_req_equiv * LN2
    if use_cached_q:
        l2_N_flt, l2_W_flt, best_Q, mQ_u, mQ_k = rh._aniso_proved_cached_fine(
            s_cols, int(round(lnWu * 1000)), n_theta_vars, int(round(lnWk * 1000)),
            int(round(ln_e * 1000)), 35, True,
        )
    else:
        wr = rh.aniso_proved_win_log2(s_cols, lnWu, n_theta_vars, lnWk, ln_e, lam=0.35, use_cert=True)
        l2_N_flt, l2_W_flt, best_Q, mQ_u, mQ_k = wr["log2_N"], wr["log2_W"], wr["Q"], wr["m_Q_u"], wr["m_Q_k"]

    Lam0 = max(Lam0_base + D_tot * 8 + 64, Lam0_base + int(math.ceil(l2_W_flt)) + 48)
    if use_p0_two:
        Lam0 = max(Lam0, P_fft)
    l2_Ngrid = base._flt_to_fp48_ub(l2_N_flt, pad=1e-3 if use_cached_q else 1e-5)
    m_y_bits = 2 * L_box_bits
    M_y_bits = m_y_bits
    n_1d_precomp = max(1, max(1, best_Q + 1) * (mQ_u + mQ_k))

    poly_dim = math.comb(s_lat + deg_m, deg_m)
    det_ratio_bits = s_lat * (M_y_bits + m_y_bits)
    T_max = rh.proved_T_max(s_lat, m_y_bits, M_y_bits, theta_flip_det=theta_flip_det)
    lam_max_H0_bits = M_y_bits + 2 * (s_lat + 2).bit_length()
    lam_max_Yfin_bits = 2 * s_lat.bit_length() + M_y_bits
    a_lo, _ = base.dec_a(a_name)
    y1_lb = float(a_lo)
    y1_inv_bits = math.log2(1.0 / y1_lb)
    beta_red = s_lat

    ll_inv_bits = (s_lat - 1) * math.log2(9.0 / 4.0)
    y_min_inv_bits = y1_inv_bits + min(
        rh.ln_alpha_lls90(s_lat) / LN2,
        (s_lat - 1) * math.log2(4.0 / 3.0),
        s_lat * rh.ln_gamma_ub(s_lat) / LN2,
    )
    lam_min_Yfin_inv_bits = math.ceil(y_min_inv_bits + ll_inv_bits) + 1
    log2_kappa_G = float(lam_max_Yfin_bits + lam_min_Yfin_inv_bits)

    l2_C_ub = p25.ceil_div(s_lat.bit_length() + lam_max_H0_bits + lam_min_Yfin_inv_bits + 1, 2)
    l2_K_ub = p25.ceil_div(lam_max_Yfin_bits + m_y_bits + 1, 2)
    l2_Q_ub = l2_C_ub + l2_K_ub
    l2_Cfac_ub = p25.ceil_div(det_ratio_bits, 4)

    P_sum = Lam0 + l2_Cfac_ub + max(deg_m * l2_K_ub, (deg_m // 2) * l2_Q_ub) + 512
    R_cut_ceil = 1
    e_l2_flt = 0.0
    for _ in range(20):
        tail_l2 = rh.hkz_tail_sum_log2(s_lat, y1_lb, tau_tail=0.05, eps_hkz=0.0)
        need_tail_bits = P_sum + tail_l2 + 0.5 * deg_m * lam_min_Yfin_inv_bits + deg_m * s_lat.bit_length() + 64.0
        R_cut_ceil = int(math.ceil(math.sqrt(need_tail_bits * LN2 / (0.9 * math.pi)))) + 2
        _, _, e_l2_flt = rh.slide_ellipsoid_bounds_log2(s_lat, s_lat, float(R_cut_ceil), y1_lb=y1_lb, eps_hkz=0.0)
        l2_vmax = p25.ceil_div(lam_min_Yfin_inv_bits + 2 * R_cut_ceil.bit_length() + 1, 2)
        need_P_sum = (
            Lam0 + l2_Cfac_ub + max(deg_m * l2_K_ub, (deg_m // 2) * l2_Q_ub)
            + deg_m * s_lat.bit_length() + deg_m * l2_vmax + poly_dim.bit_length() + int(math.ceil(e_l2_flt)) + 64
        )
        if P_sum >= need_P_sum:
            break
        P_sum = need_P_sum + 32
    else:
        raise RuntimeError("P_sum loop did not converge")

    if use_p0_two:
        assert P_sum >= P_fft

    prec_info = rh.sp2s_precisions_and_gamma(s_lat, m_y_bits, M_y_bits, P_sum)
    P_eval = prec_info["P_eval"]
    P_Babai = prec_info["P_Babai"]
    B_Gamma = prec_info["B_Gamma"]
    M_Gamma_bytes = (2 * s_lat) * (2 * s_lat) * p25.ceil_div(B_Gamma, 8)
    M_KHS_bytes = 16 * s_lat * s_lat * p25.ceil_div(max(P_eval, P_Babai), 8)

    tot_swaps_ub = p25.ceil_div(((s_lat * (s_lat - 1)) // 2 + s_lat * (s_lat - 1)) * (M_y_bits + m_y_bits) * 1000, 29)
    l2_m_eval = rh.log2_mul_cost(P_eval, cost_model=cost_model, schoolbook=True)
    l2_m_babai = rh.log2_mul_cost(P_Babai, cost_model=cost_model, schoolbook=True)
    d_mult_l2 = 0.0 if cost_model == "aarch64_p256" else 3.0
    l2_md_eval = l2_m_eval + math.log2(1.0 + 2.0 ** d_mult_l2)
    l2_md_babai = l2_m_babai + math.log2(1.0 + 2.0 ** d_mult_l2)

    t_prep_info = rh.compute_T_prep_log2(
        s_lat, beta_red, T_max, P_eval, P_Babai,
        svp_oracle="khs_theta", R_eff_sq=R_eff_sq, eps_hkz=0.0,
        c_mv10=1.0, schoolbook=True, cost_model=cost_model,
        length_eps=True, use_s_peval_loop=True, mul_override_mult=1.0,
    )
    l2_red_ins = base._fp48_log2_sum_list([
        t_prep_info["t_prep_log2"],
        math.log2(tot_swaps_ub * max(1, t_prep_info["N_slide"])) + 2 * math.log2(s_lat) + 4.0 + l2_md_babai,
        math.log2(T_max + 1) + 3 * math.log2(s_lat) + 4.0 + l2_md_eval,
    ])

    sched_mode = "compact" if regime == "TYP" else "min_B"
    sched = base.run_schedule_v2(
        s_lat, P_sum, a_name, mode=sched_mode,
        use_cert_tbb=use_cert_tbb, fix_guard=fix_guard, fix_dtaylor=fix_dtaylor,
        cost_model=cost_model, mul_mode=mul_mode,
    )
    if regime == "TYP":
        theta_scalar_l2 = sched["log2_ops_typ_scalar"]
        B_eff = sched["B_typ"]
        B_hr_eff = sched["B_hr_max_typ"]
        D_eff = sched["D_typ_max"]
    else:
        theta_scalar_l2 = sched["log2_ops_wc_scalar"]
        B_eff = sched["B_j0"]
        B_hr_eff = sched["B_hr_max_wc"]
        D_eff = sched["D_wc_max"]

    l2_pdim = p25.log2_pos_int_fp48(poly_dim)
    theta_ops_l2 = theta_scalar_l2 + math.log2(poly_dim)
    log_q_cvp = float(P_sum) if cvp_q_mode == "P" else B_eff
    cvp_info = base.shift_universal_6s_cost(
        s_lat, log_q_cvp, log2_kappa_G, M_y_bits,
        include_d2_alltie=False, cost_model=cost_model, mul_mode=mul_mode,
    )

    l2_post_map_flt = 2 * math.log2(poly_dim) + 4.0 + rh.log2_mul_cost(P_sum, cost_model=cost_model, schoolbook=False)
    l2_per_node = p25.fp48_add(
        (S48, S48),
        p25.fp48_add_l2(
            p25.fp48_add_l2(
                p25.fp48_add_l2(l2_red_ins, base._flt_to_fp48_ub(theta_ops_l2)),
                base._flt_to_fp48_ub(cvp_info["l2_total"]),
            ),
            base._flt_to_fp48_ub(l2_post_map_flt),
        ),
    )

    l2_boxes = p25.log2_pos_int_fp48(boxes_max)
    l2_N0 = p25.log2_pos_int_fp48(N_0)
    l2_marks = (m_marks << 48, m_marks << 48)
    l2_main_ins = p25.fp48_add(
        p25.fp48_add(l2_boxes, p25.fp48_add(l2_N0, Pi_crt_iv)),
        p25.fp48_add(l2_marks, p25.fp48_add(l2_Ngrid, l2_per_node)),
    )

    m_sum_int = p25.a64_mul_insns(P_sum) if cost_model == "aarch64_p256" else p25.mul_bit_cost_int(P_sum)
    m_base_int = p25.a64_mul_insns(n) if cost_model == "aarch64_p256" else p25.mul_bit_cost_int(max(16, n))
    l2_K = p25.log2_pos_int_fp48(K)
    Xcrt_ceil = 1 << l2_Xcrt_bits
    l2_setup = p25.log2_pos_int_fp48(1 << 40)
    l2_series = p25.fp48_add(p25.log2_pos_int_fp48(n_bases * m_base_int), p25.fp48_scale_int(l2_K, 3))
    l2_fib_eval = p25.fp48_add(p25.fp48_add(l2_N0, p25.log2_pos_int_fp48(n_bases * 2 * m_base_int)), l2_K)
    l2_dlog_tab = p25.fp48_add(
        p25.fp48_add(p25.fp48_add(l2_boxes, l2_N0), l2_marks),
        p25.fp48_add(sum_p_l2, p25.log2_pos_int_fp48(128 * l2_Xcrt_bits)),
    )
    l2_M_poly = p25.fp48_add(p25.fp48_add(p25.log2_pos_int_fp48(N_0 + n_bases * K), l2_K), p25.log2_pos_int_fp48(n_bases * m_base_int))
    l2_quad_1d = p25.log2_pos_int_fp48(n_1d_precomp * 2 * P_sum * 1024 * m_sum_int)
    l2_interp_wht = p25.fp48_add(
        p25.fp48_add(p25.fp48_add(l2_pdim, l2_boxes), p25.fp48_add(l2_marks, l2_N0)),
        p25.fp48_add(p25.fp48_scale_int(l2_K, 2), p25.log2_pos_int_fp48(128 * m_base_int)),
    )
    l2_crt_combine = p25.fp48_add(
        p25.fp48_add(p25.fp48_add(l2_pdim, l2_boxes), p25.fp48_add(l2_marks, l2_N0)),
        p25.fp48_add(Pi_crt_iv, p25.log2_pos_int_fp48(Xcrt_ceil * 64 * m_sum_int)),
    )
    if use_p0_two:
        M_blu = Xcrt_ceil
        m_fft_int = p25.a64_mul_insns(P_fft) if cost_model == "aarch64_p256" else p25.mul_bit_cost_int(P_fft)
        l2_odd_fft = p25.fp48_add(
            p25.fp48_add(p25.fp48_add(l2_pdim, l2_boxes), p25.fp48_add(l2_marks, l2_N0)),
            p25.fp48_add(
                p25.log2_pos_int_fp48(Xcrt_ceil),
                p25.log2_pos_int_fp48(16 * M_blu * max(1, l2_Xcrt_bits) * m_fft_int),
            ),
        )
        bluestein_3arr_l2B = math.log2(3.0 * 2.0) + l2_Xcrt_bits + math.log2(p25.ceil_div(P_fft, 8))
    else:
        l2_odd_fft = None
        bluestein_3arr_l2B = 0.0

    l2_crt_recon = p25.fp48_add_l2(
        l2_crt_combine,
        p25.fp48_add(p25.fp48_add(p25.fp48_add(l2_pdim, l2_boxes), p25.fp48_add(l2_marks, l2_N0)), p25.log2_pos_int_fp48(32 * LamZ_bits * LamZ_bits)),
    )
    l2_post = p25.log2_pos_int_fp48(1 << 50)
    l2_total_ins = l2_main_ins
    extra_terms = [l2_setup, l2_series, l2_fib_eval, l2_dlog_tab, l2_M_poly, l2_quad_1d, l2_interp_wht, l2_crt_recon, l2_post]
    if l2_odd_fft is not None:
        extra_terms.append(l2_odd_fft)
    for term in extra_terms:
        l2_total_ins = p25.fp48_add_l2(l2_total_ins, term)
    l2_total_padded = p25.fp48_add(l2_total_ins, (S48, S48))
    out_iv = p25.fp48_sub(l2_total_padded, p25.log2_pos_int_fp48(p25._REF_UNIT_C)) if cost_model == "aarch64_p256" else l2_total_padded

    # RAM decomposition (matching sweep_cr0_v2.py lines 959-1002 identically!)
    ram_theta_str_l2B = 1.0 + 2.0 * s_lat + math.log2(B_hr_eff)
    ram_sturm_l2B = 2.0 * math.log2(max(1.0, float(D_eff))) + math.log2(max(1.0, B_eff)) - 3.0
    ram_u3_l2B = cvp_info["ram_u3_l2B"]
    ram_u4_qB_l2B = cvp_info["ram_u4_l2B"]
    ram_geps_l2B = cvp_info["ram_geps_l2B"]
    elem_bytes = p25.ceil_div(n, 8)
    bytes_sum = p25.ceil_div(P_sum, 8)
    ram_gamma_khs_l2B = math.log2(M_Gamma_bytes + M_KHS_bytes + s_lat * 1024 + 2 * poly_dim * bytes_sum)
    ram_series_l2B = math.log2(n_bases * (K + 1) * elem_bytes)
    ram_dlog_l2B = math.log2(Xcrt_ceil * p25.ceil_div(l2_Xcrt_bits, 8) * 2)
    ram_mpoly_l2B = math.log2((K + 1) * elem_bytes * 4)
    ram_quad1d_l2B = math.log2(n_1d_precomp * bytes_sum * 4)
    ram_accum2b_l2B = math.log2(poly_dim * (1 << m_marks) * elem_bytes + (m_marks + 2) * (K + 1) * elem_bytes + (1 << m_marks) * elem_bytes)
    ram_crt_buf_l2B = math.log2(poly_dim * p25.ceil_div(LamZ_bits, 8) * 4)
    ram_bluestein_l2B = bluestein_3arr_l2B

    inner_comps = [
        ("theta_str", ram_theta_str_l2B),
        ("U3_work", ram_u3_l2B),
        ("U4_out", ram_u4_qB_l2B),
        ("Sturm_PRS", ram_sturm_l2B),
        ("Gamma_KHS", ram_gamma_khs_l2B),
        ("G_eps", ram_geps_l2B),
    ]
    inner_dom, ram_inner_max_l2B = base._fp48_log2_max_iv(inner_comps)
    full_comps = list(inner_comps) + [
        ("crt_buf", ram_crt_buf_l2B),
        ("dlog_tab", ram_dlog_l2B),
        ("accum_2b", ram_accum2b_l2B),
        ("series", ram_series_l2B),
        ("M_poly", ram_mpoly_l2B),
        ("quad_1d", ram_quad1d_l2B),
    ]
    if use_p0_two:
        full_comps.append(("Bluestein_3arr", ram_bluestein_l2B))
    full_dom, ram_full_max_l2B = base._fp48_log2_max_iv(full_comps)

    if (N_0 + m_marks * K).bit_length() >= n:
        return None
    assert sched["min_guard_margin"] >= 0.0

    return out_iv, {
        "n": n, "family": family, "regime": regime, "eps_mode": eps_mode,
        "use_p0_two": use_p0_two, "balanced_mode": balanced_mode,
        "bal_fix_eoff_econv": bal_fix_eoff_econv, "cubic_pencil_kmult": cubic_pencil_kmult,
        "a": a, "s_lat": s_lat, "mk": m_marks, "pdim": poly_dim,
        "P_0": P_0, "P_fft": P_fft, "l2_Xcrt": l2_Xcrt_bits, "l2_Bstar": l2_Bstar_bits,
        "P_sum": P_sum, "m_y": m_y_bits, "M_inf": M_inf,
        "j0": sched["j0"], "B_eff": B_eff,
        "min_guard_margin": round(sched["min_guard_margin"], 2),
        "N0_flt": round(l2_N0[1] / S48, 3),
        "CRT_flt": round(Pi_crt_iv[1] / S48, 3),
        "win_flt": round(l2_Ngrid[1] / S48, 3),
        "N0_ub": p25.fp48_ub_dec(l2_N0, 1),
        "CRT_ub": p25.fp48_ub_dec(Pi_crt_iv, 1),
        "tot_ub": p25.fp48_ub_dec(out_iv, 1),
        "tot_hi_fp48": out_iv[1],
        "tot_flt": out_iv[1] / S48,
        "ram_inner_max_l2B": round(ram_inner_max_l2B, 2),
        "ram_inner_ceil_1dp": f"{math.ceil(ram_inner_max_l2B * 10.0 - 1e-12) / 10.0:.1f}",
        "ram_inner_dom": inner_dom,
        "ram_full_max_l2B": round(ram_full_max_l2B, 2),
        "ram_full_ceil_1dp": f"{math.ceil(ram_full_max_l2B * 10.0 - 1e-12) / 10.0:.1f}",
        "ram_full_dom": full_dom,
        "theta_ops_l2": round(theta_ops_l2, 3),
        "cvp_l2": round(cvp_info["l2_total"], 3),
        "l2_per_node": round(l2_per_node[1] / S48, 3),
        "N0_plus_mK_lt_p": (N_0 + m_marks * K).bit_length() < n,
    }


def opt_bal(n: int, family: str, a_min: int = 3, a_max: int = 60, use_cached_q: bool = True, verify_exact: bool = False, **kw):
    est = max(4, round((1.4 if family == "cm_e2" else 1.0) * math.sqrt(n / max(4.0, math.log2(n)))))
    lo = max(a_min, min(a_max - 4, int(est * 0.55)))
    hi = min(a_max, max(lo + 16, int(est * 1.55) + 8))
    if kw.get("cubic_pencil_kmult", 0) > 0:
        lo = max(lo, 5 if family == "cm_e2" else 3)
    best = None; best_a = lo; seen = set()
    def _eval(aa):
        seen.add(aa)
        return eval_cr0_v2_bal_fp48(n, aa, family=family, use_cached_q=use_cached_q, **kw)
    span = hi - lo
    step = 4 if span > 28 else (2 if span > 12 else 1)
    for aa in range(lo, hi + 1, step):
        r = _eval(aa)
        if r is not None and (best is None or r[0][1] < best[0][1]):
            best, best_a = r, aa
    while True:
        expanded = False
        if best_a == hi and hi < 120:
            new_hi = min(120, hi + 12)
            for aa in range(hi + 1, new_hi + 1, 2):
                r = _eval(aa)
                if r is not None and (best is None or r[0][1] < best[0][1]):
                    best, best_a = r, aa
            hi = new_hi; expanded = True
        if best_a == lo and lo > a_min and (kw.get("cubic_pencil_kmult", 0) == 0 or lo > (5 if family == "cm_e2" else 3)):
            min_al = max(a_min, 5 if (family == "cm_e2" and kw.get("cubic_pencil_kmult", 0) > 0) else 3)
            new_lo = max(min_al, lo - 8)
            for aa in range(new_lo, lo, 2):
                r = _eval(aa)
                if r is not None and (best is None or r[0][1] < best[0][1]):
                    best, best_a = r, aa
            lo = new_lo; expanded = True
        if not expanded:
            break
    for aa in range(max(a_min, best_a - step - 2), min(120, best_a + step + 2) + 1):
        if aa in seen: continue
        r = _eval(aa)
        if r is not None and (best is None or r[0][1] < best[0][1]):
            best, best_a = r, aa
    assert best is not None
    if not verify_exact:
        return best
    best_ex = None
    for aa in (max(a_min, best_a - 1), best_a, best_a + 1):
        r = eval_cr0_v2_bal_fp48(n, aa, family=family, use_cached_q=False, **kw)
        if r is not None and (best_ex is None or r[0][1] < best_ex[0][1]):
            best_ex = r
    assert best_ex is not None
    return best_ex


def xover_bal(family: str, target_fn: Callable[[int], Tuple[int, int]], **kw):
    lo_n, hi_n = (1024, 4096) if family == "cm_e2" else (3072, 8192)
    while opt_bal(hi_n, family, use_cached_q=True, **kw)[0][1] >= target_fn(hi_n)[0]:
        hi_n += 1024
        assert hi_n <= 16384
    while lo_n > 512 and opt_bal(lo_n, family, use_cached_q=True, **kw)[0][1] < target_fn(lo_n)[0]:
        lo_n = max(512, lo_n - 1024)
    while hi_n - lo_n > 8:
        mid = ((lo_n + hi_n) // 2) & ~7
        if mid <= lo_n: mid = lo_n + 8
        if opt_bal(mid, family, use_cached_q=True, **kw)[0][1] < target_fn(mid)[0]:
            hi_n = mid
        else:
            lo_n = mid
    bstar = None; bstar_m = None
    for cand in range(max(256, hi_n - 16), hi_n + 25, 8):
        iv_c, _ = opt_bal(cand, family, use_cached_q=True, verify_exact=False, **kw)
        if iv_c[1] < target_fn(cand)[0]:
            iv_ex, m_ex = opt_bal(cand, family, use_cached_q=True, verify_exact=True, **kw)
            if iv_ex[1] < target_fn(cand)[0]:
                bstar, bstar_m = cand, m_ex
                break
    assert bstar is not None
    iv_prev, m_prev = opt_bal(bstar - 8, family, use_cached_q=True, verify_exact=True, **kw)
    assert iv_prev[1] >= target_fn(bstar - 8)[0], f"b*={bstar} not minimal: {bstar-8} gave {iv_prev[1]/S48:.3f} < {target_fn(bstar-8)[0]/S48:.3f}"
    assert bstar_m["tot_hi_fp48"] < target_fn(bstar)[0], f"b*={bstar} fails: {bstar_m['tot_hi_fp48']/S48:.3f} >= {target_fn(bstar)[0]/S48:.3f}"
    bstar_m["rho_target_lo_flt"] = round(target_fn(bstar)[0] / S48, 3)
    bstar_m["prev_n_tot_flt"] = round(m_prev["tot_flt"], 3)
    bstar_m["prev_n_rho_lo_flt"] = round(target_fn(bstar - 8)[0] / S48, 3)
    return bstar, bstar_m


def main():
    t0 = time.time()
    os.makedirs(OUT_DIR, exist_ok=True)
    res: Dict[str, Any] = {"repro": {}, "sweeps": {}, "p256": {}, "fixed_a_n0_crt_deltas": {}, "tbb_cert72": {}}

    # 1. Exact reproduction of legacy float-mul v2_WC_P0two headlines
    print("=== [1] EXACT REPRODUCTION OF legacy float-mul v2_WC_P0two HEADLINES ===", flush=True)
    refs = {
        "cm_e2": {"256": "520.5", "384": "616.0", "521": "701.7", "bstar": 3192},
        "gen_e4": {"256": "742.0", "384": "880.4", "521": "1003.4", "bstar": 6568},
    }
    for fam in ("cm_e2", "gen_e4"):
        kw = dict(regime="WC", eps_mode="tight_l1", use_p0_two=True, balanced_mode=False, mul_mode="legacy_flt")
        pts = {}
        for nv in (256, 384, 521, 3608, 7752):
            _, m = opt_bal(nv, fam, use_cached_q=True, verify_exact=True, **kw)
            pts[str(nv)] = m
            if str(nv) in refs[fam]:
                assert m["tot_ub"] == refs[fam][str(nv)], f"Repro mismatch {fam} {nv}: {m['tot_ub']} != {refs[fam][str(nv)]}"
        bs, bm = xover_bal(fam, p25.pollard_rho_bit_fp48, **kw)
        assert bs == refs[fam]["bstar"], f"Repro b* mismatch {fam}: {bs} != {refs[fam]['bstar']}"
        res["repro"][fam] = {"pts": pts, "bstar": bs, "bm": bm}
        print(f"  PASS {fam:6s}: 256={pts['256']['tot_ub']} 384={pts['384']['tot_ub']} 521={pts['521']['tot_ub']} "
              f"3608={pts['3608']['tot_ub']} 7752={pts['7752']['tot_ub']} b*={bs}", flush=True)

    p256_repro = min(
        (eval_cr0_v2_bal_fp48(256, aa, family="gen_e4", regime="WC", eps_mode="tight_l1",
                               use_p0_two=True, balanced_mode=False, cost_model="aarch64_p256", p256_mode=True, mul_mode="legacy_flt")
         for aa in range(5, 14)),
        key=lambda x: x[0][1],
    )[1]
    assert p256_repro["tot_ub"] == "732.0", f"P-256 repro mismatch: {p256_repro['tot_ub']} != 732.0"
    res["repro"]["p256"] = p256_repro
    print(f"  PASS P-256 : tot={p256_repro['tot_ub']} (a={p256_repro['a']})", flush=True)

    # 2. Fixed-a exact N_0 + CRT delta check (unshifted vs balanced_fixed vs balanced_unfixed!)
    print("\n=== [2] FIXED-a EXACT N_0 + CRT DELTA (UNSHIFTED vs BAL_FIXED vs BAL_NAIVE) ===", flush=True)
    for fam, nv, aa in [("cm_e2", 256, 12), ("cm_e2", 521, 16), ("cm_e2", 3608, 41),
                        ("gen_e4", 256, 8), ("gen_e4", 521, 11), ("gen_e4", 7752, 40)]:
        # Compute exact unshifted N0/CRT/m_y without 0.1-bit rounding!
        Bu = p25._j_ceil_kth_root(1 << nv, aa)
        sc_u, mn_u, mm_u, nt_u, nm_u, _, _ = (aa, aa, 2*aa, 2, 2, 0, 0) if fam == "cm_e2" else (2*aa, 2*aa, 4*aa, 4, 4, 0, 0)
        Mu_inf = Bu + 2
        S2u, Hru = sc_u * Mu_inf * Mu_inf + 2, sc_u * Mu_inf + 2
        dwu = 16 * Hru * Hru + S2u + Mu_inf * Mu_inf * (4 * mn_u + (mn_u * (mn_u - 1)) // 2)
        Ku = 2 * nm_u * dwu + 4 * mm_u
        Lu = (math.isqrt(1 + 8 * Ku) - 1) // 2 + 1
        E_q_u = (nt_u // 2) * (Lu + 1) * (Lu + 2)
        W_u_val = (8 * sc_u * Lu * Mu_inf + 4 * sc_u * sc_u * Mu_inf * Mu_inf + 2 * sc_u * (sc_u - 1) * Mu_inf * Mu_inf
                   + sc_u * Mu_inf * Mu_inf + sc_u * (sc_u - 1) * Mu_inf * Mu_inf + 10 * sc_u * sc_u * Mu_inf * Mu_inf
                   + 6 * sc_u * sc_u * Mu_inf * Mu_inf + 4 * sc_u * Mu_inf + 4 * nm_u * Lu + 32)
        N0_u = 1 + 8 * nm_u * Ku + Ku * (E_q_u + W_u_val)
        my_u = 2 * (max(Bu, 2 * Lu + 1) + 2).bit_length()
        LZ_u = (E_q_u + W_u_val + 6 * sc_u * sc_u * Mu_inf * Mu_inf) * (p25.ceil_div(nv, 2) + 2) + (sc_u + 2 * nt_u) * (my_u // 2) + 32
        _, sp_u = p25._j_certified_crt_dusart_fp48((LZ_u << 48, LZ_u << 48), (4 * (4*sc_u*sc_u + 24*sc_u + 48) + 16) * (nv + 4))
        mu_n0 = p25.log2_pos_int_fp48(N0_u)[1] / S48
        mu_crt = (sp_u[1] - ((199 * S48) // 100)) / S48

        _, mf = eval_cr0_v2_bal_fp48(nv, aa, family=fam, balanced_mode=True, bal_fix_eoff_econv=True, use_cached_q=True)
        _, mn = eval_cr0_v2_bal_fp48(nv, aa, family=fam, balanced_mode=True, bal_fix_eoff_econv=False, use_cached_q=True)
        dn0_f = mf["N0_flt"] - mu_n0; dcrt_f = mf["CRT_flt"] - mu_crt
        dn0_n = mn["N0_flt"] - mu_n0; dcrt_n = mn["CRT_flt"] - mu_crt
        key = f"{fam}_{nv}_a{aa}"
        res["fixed_a_n0_crt_deltas"][key] = {
            "dN0_fix": round(dn0_f, 3), "dCRT_fix": round(dcrt_f, 3), "dSum_fix": round(dn0_f + dcrt_f, 3),
            "dN0_naive": round(dn0_n, 3), "dCRT_naive": round(dcrt_n, 3), "dSum_naive": round(dn0_n + dcrt_n, 3),
            "dm_y": mf["m_y"] - my_u,
            "my_unsh": my_u, "my_bal": mf["m_y"],
        }
        print(f"  {key:16s}: FIXED dN0={dn0_f:+.3f} dCRT={dcrt_f:+.3f} sum={dn0_f+dcrt_f:+.3f}b | "
              f"NAIVE dN0={dn0_n:+.3f} dCRT={dcrt_n:+.3f} sum={dn0_n+dcrt_n:+.3f}b | dm_y={mf['m_y']-my_u:+d}b ({my_u}->{mf['m_y']})", flush=True)

    # 3. Full balanced sweeps (+ 8pt k=2x and k=4x)
    print("\n=== [3] OUTWARD-ROUNDED FP48 SWEEPS: BAL (+ 8pt k=2x, k=4x) ===", flush=True)
    n_grid = [256, 384, 521, 3608, 7752]
    configs = [
        ("tight_l1", "v2_WC_P0two_bal",         dict(eps_mode="tight_l1", regime="WC",  use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=0)),
        ("tight_l1", "v2_WC_P0two_bal_8pt_k1",  dict(eps_mode="tight_l1", regime="WC",  use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=1)),
        ("tight_l1", "v2_WC_P0two_bal_8pt_k2",  dict(eps_mode="tight_l1", regime="WC",  use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=2)),
        ("tight_l1", "v2_WC_P0two_bal_8pt_k4",  dict(eps_mode="tight_l1", regime="WC",  use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=4)),
        ("tight_l1", "v2_TYP_P0two_bal",        dict(eps_mode="tight_l1", regime="TYP", use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=0)),
        ("tight_l1", "v2_TYP_P0two_bal_8pt_k2", dict(eps_mode="tight_l1", regime="TYP", use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=2)),
        ("tight_l1", "v2_TYP_P0two_bal_8pt_k4", dict(eps_mode="tight_l1", regime="TYP", use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=4)),
        ("lam0_base", "v2_WC_P0two_bal",        dict(eps_mode="lam0_base", regime="WC", use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=0)),
        ("lam0_base", "v2_WC_P0two_bal_8pt_k2", dict(eps_mode="lam0_base", regime="WC", use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=2)),
        ("lam0_base", "v2_WC_P0two_bal_8pt_k4", dict(eps_mode="lam0_base", regime="WC", use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=4)),
        ("tight_l1",  "v2_WC_P0two_unsh",       dict(eps_mode="tight_l1", regime="WC",  use_p0_two=True, balanced_mode=False, cubic_pencil_kmult=0)),
    ]
    final_s_set = set()
    for eps_mode, cname, ckw in configs:
        res["sweeps"].setdefault(eps_mode, {})[cname] = {}
        for fam in ("cm_e2", "gen_e4"):
            pts = {}
            for nv in n_grid:
                _, m = opt_bal(nv, fam, use_cached_q=True, verify_exact=True, **ckw)
                pts[str(nv)] = m
                final_s_set.add(m["s_lat"])
            bs, bm = xover_bal(fam, p25.pollard_rho_bit_fp48, **ckw)
            final_s_set.add(bm["s_lat"])
            bs_glv = bm_glv = None
            if fam == "cm_e2":
                bs_glv, bm_glv = xover_bal(fam, p25.pollard_rho_glv_bit_fp48, **ckw)
                final_s_set.add(bm_glv["s_lat"])
            res["sweeps"][eps_mode][cname][fam] = {"pts": pts, "bstar": bs, "bm": bm, "bstar_glv": bs_glv, "bm_glv": bm_glv}
            print(
                f"  {eps_mode:9s} {cname:24s} {fam:6s} | "
                f"256={pts['256']['tot_ub']:>6s} 384={pts['384']['tot_ub']:>6s} 521={pts['521']['tot_ub']:>6s} "
                f"3608={pts['3608']['tot_ub']:>6s} 7752={pts['7752']['tot_ub']:>6s} | "
                f"b*={bs:4d}(GLV={str(bs_glv):>4s},a={bm['a']:2d},j0={bm['j0']},"
                f"tot={bm['tot_ub']}<{bm['rho_target_lo_flt']:.1f},prev={bm['prev_n_tot_flt']:.1f}>={bm['prev_n_rho_lo_flt']:.1f},"
                f"RAM_in={bm['ram_inner_max_l2B']:.1f}[{bm['ram_inner_dom']}],RAM_full={bm['ram_full_max_l2B']:.1f}[{bm['ram_full_dom']}])",
                flush=True,
            )

    # 4. P-256 Yukon model (aarch64_p256)
    print("\n=== [4] P-256 YUKON MODEL (aarch64_p256) ===", flush=True)
    for eps_mode, cname, ckw in configs:
        best = None
        for aa in range(4, 18):
            r = eval_cr0_v2_bal_fp48(256, aa, family="gen_e4", cost_model="aarch64_p256", p256_mode=True, **ckw)
            if r is not None and (best is None or r[0][1] < best[0][1]):
                best = r
        m = best[1]
        final_s_set.add(m["s_lat"])
        res["p256"].setdefault(eps_mode, {})[cname] = m
        print(f"  P-256 {eps_mode:9s} {cname:24s}: a={m['a']:2d} s={m['s_lat']:2d} j0={m['j0']} P={m['P_sum']} "
              f"tot={m['tot_ub']} RAM_in={m['ram_inner_max_l2B']:.1f}[{m['ram_inner_dom']}] "
              f"RAM_full={m['ram_full_max_l2B']:.1f}[{m['ram_full_dom']}]", flush=True)

    # 5. 72-digit directed-rounding t_BB certification on all final s values
    print("\n=== [5] 72-DIGIT t_BB CERTIFICATION OF ALL FINAL s VALUES ===", flush=True)
    for sv in sorted(final_s_set):
        tf, tc, ub = base.get_t_bb_certified(sv, "767/1024", verify_dec72=True)
        assert ub < 1.0 / 3.0
        res["tbb_cert72"][str(sv)] = {"mid": round(tf, 4), "cert": tc, "tau_ub": round(ub, 4)}
        print(f"  CERT72 s={sv:3d}: mid={tf:.4f} cert={tc:.4f} tau_ub={ub:.4f} < 1/3", flush=True)

    res["elapsed_sec"] = round(time.time() - t0, 2)
    out_json = os.path.join(OUT_DIR, "results_bal.json")
    with open(out_json, "w") as f:
        json.dump(res, f, indent=2)
    print(f"\nALL ASSERTIONS PASSED. Saved {out_json} in {res['elapsed_sec']}s", flush=True)



def run_core_check():
    t0 = time.time()
    print("=== DB-Sp2s-HKZ BALANCED CORE VERIFICATION (exact mul_bit_cost_int / a64_mul_insns) ===", flush=True)
    kw = dict(eps_mode="tight_l1", regime="WC", use_p0_two=True, balanced_mode=True, cubic_pencil_kmult=0)
    expected = {
        "cm_e2": ({"256": "515.4", "384": "611.0", "521": "696.8"}, 3168, 3176),
        "gen_e4": ({"256": "736.9", "384": "875.3", "521": "998.4"}, 6552, None),
    }
    s_set = set()
    for fam, (exp_pts, exp_bs, exp_glv) in expected.items():
        for nv_s, exp_ub in exp_pts.items():
            _, m = opt_bal(int(nv_s), fam, use_cached_q=True, verify_exact=True, **kw)
            assert m["tot_ub"] == exp_ub, f"{fam} {nv_s}: {m['tot_ub']} != {exp_ub}"
            s_set.add(m["s_lat"])
        bs, bm = xover_bal(fam, p25.pollard_rho_bit_fp48, **kw)
        assert bs == exp_bs, f"{fam} b*: {bs} != {exp_bs}"
        s_set.add(bm["s_lat"])
        if exp_glv is not None:
            bs_g, bm_g = xover_bal(fam, p25.pollard_rho_glv_bit_fp48, **kw)
            assert bs_g == exp_glv, f"{fam} b*_glv: {bs_g} != {exp_glv}"
            s_set.add(bm_g["s_lat"])
        print(f"  PASS {fam:6s}: 256={exp_pts['256']} 384={exp_pts['384']} 521={exp_pts['521']} b*={bs} (GLV={exp_glv})", flush=True)
    p256_m = min(
        (eval_cr0_v2_bal_fp48(256, aa, family="gen_e4", cost_model="aarch64_p256", p256_mode=True, **kw) for aa in range(4, 18)),
        key=lambda x: x[0][1] if x is not None else 1 << 100,
    )[1]
    assert p256_m["tot_ub"] == "727.1", f"P-256: {p256_m['tot_ub']} != 727.1"
    s_set.add(p256_m["s_lat"])
    print(f"  PASS P-256 : tot={p256_m['tot_ub']} (a={p256_m['a']}, s={p256_m['s_lat']})", flush=True)
    for sv in sorted(s_set):
        _, _, ub = base.get_t_bb_certified(sv, "767/1024", verify_dec72=True)
        assert ub < 1.0 / 3.0
    print(f"  PASS 72-digit t_BB certification across {sorted(s_set)} in {time.time() - t0:.2f}s", flush=True)

if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=("core", "full"), default="full")
    args = ap.parse_args()
    if args.mode == "core":
        run_core_check()
    else:
        main()

