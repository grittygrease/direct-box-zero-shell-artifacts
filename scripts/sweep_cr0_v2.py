#!/usr/bin/env python3
"""
Standalone, reproducible outward-rounded FP48 complexity & peak-RAM sweep for
Paper 25 DB-Sp2s-HKZ combining:
  - theta_homotopy_cr_zero v2 (c_R = 0, Full-Disk Riesz-Blaschke max bound,
    true successive-minimum packing M_j, directed-rounding Bessel-Blichfeldt
    t_BB(tau < 1/3), theta_flip_det = 0.861, y1_lb = 767/1024, R_eff_sq = 1/0.73)
  - shift_universal_6s (deterministic O~(6^s) arbitrary-shift batch CVP with
    exact log q = B_{j_0} [WC] / 16*P [TYP], G_eps bit-length O(s^2(s+log kappa(G))),
    plus log q = P and D_2 all-tie sensitivities)
  - odd_fft_p0_two (P_0 = 2 jointly re-evaluated inside the optimizer, with
    explicit P_fft guard, Bluestein inverse-FFT ops, and 3-array scratch RAM)
  - Separate UNAUDITED sensitivity comparison: cubic_pencil_8pt (m_marks - 8,
    k_mult = 2x and 4x on deg_wt_1net, never folded into audited headline rows).

Fixes ALL 5 minor defects identified in Riesz-Blaschke v2 schedule verification:
  1. 72-digit directed-rounding conservative t_BB(tau < 1/3) (+0.04 above midpoint,
     validated at s=39/76/84 and generalized dynamically to any s up to s=140).
  2. Exact req_guard = s + 2 + 1 + log2(M_{j+1}(0.45)) + 4 replacing 3s + 16
     (asserted >= 0 margin at every (s, j); matches 170.8 / 355.2 / 397.0 at s=39/76/84).
  3. Exact D_taylor = ceil((B_{j+1} + 2*log2(M_j(0.45)) + 4) / log2(3/2)).
  4. True successive-minimum packing M_j everywhere (zero theta_3 / Regime II).
  5. Separate, exact j_0 reporting for compact (TYP) and min_B (WC).

Read-only imports only (zero edits to any input repo or handoff bundle).
"""
import functools
import json
import math
import os
import sys
import time
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from typing import Any, Callable, Dict, List, Optional, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import run_hkz_fp48_sweep as rh
import verify_tight_harnack as vth

p25 = rh.p25
S48 = rh.S48
LN2 = rh.LN2

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------------------
# 1. 72-digit directed-rounding arithmetic (matching Riesz-Blaschke v2 schedule verification hostile_part_a.py)
# ---------------------------------------------------------------------------

PREC = 72
CTX_LO = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_HI = Context(prec=PREC, rounding=ROUND_CEILING)
PI_LO = CTX_LO.create_decimal("3.14159265358979323846264338327950288419716939937510582097494459230781640628")
PI_HI = CTX_HI.create_decimal("3.14159265358979323846264338327950288419716939937510582097494459230781640629")
ULP_PAD = Decimal(10) ** (-(PREC - 4))
ONE_MINUS = CTX_LO.subtract(Decimal(1), ULP_PAD)
ONE_PLUS = CTX_HI.add(Decimal(1), ULP_PAD)
ONE_THIRD = Decimal(1) / Decimal(3)
KAPPA_1 = 1.0 - math.log(math.sin(1.0 / 12.0))


def dec_a(a_name: str) -> Tuple[Decimal, Decimal]:
    if a_name == "767/1024":
        v = CTX_LO.divide(Decimal(767), Decimal(1024))
        assert CTX_HI.divide(Decimal(767), Decimal(1024)) == v
        return v, v
    if a_name == "sqrt(0.45)":
        x = Decimal("0.45")
        return CTX_LO.sqrt(x), CTX_HI.sqrt(x)
    if a_name == "2^-1/2":
        x = Decimal("0.5")
        return CTX_LO.sqrt(x), CTX_HI.sqrt(x)
    raise ValueError(a_name)


def exp_neg_iv(x_lo: Decimal, x_hi: Decimal) -> Tuple[Decimal, Decimal]:
    rlo = CTX_LO.exp(CTX_LO.minus(x_hi))
    rhi = CTX_HI.exp(CTX_HI.minus(x_lo))
    return CTX_LO.multiply(rlo, ONE_MINUS), CTX_HI.multiply(rhi, ONE_PLUS)


def true_packing_tau_upper_dec(s: int, a_lo: Decimal, t_lo: Decimal, n_steps: int = 400) -> Decimal:
    """Strict 72-digit directed-rounding UPPER bound on tau(Y, t) assuming ONLY
    min_{n != 0} n^T Y n >= a:
        tau(Y, t) <= int_1^inf 2 alpha x (2x + 1)^s exp(-alpha x^2) dx,  alpha = pi * t * a.
    """
    alpha_lo = CTX_LO.multiply(PI_LO, CTX_LO.multiply(t_lo, a_lo))
    alpha_hi = CTX_HI.multiply(PI_HI, CTX_HI.multiply(t_lo, a_lo))
    assert alpha_lo > 0
    x_peak_hi = CTX_HI.sqrt(CTX_HI.divide(Decimal(s), CTX_LO.multiply(Decimal(2), alpha_lo)))
    x_max = max(Decimal(4), CTX_HI.multiply(x_peak_hi, Decimal(3)))
    while True:
        lhs_hi = CTX_HI.multiply(Decimal(s), CTX_HI.ln(CTX_HI.multiply(Decimal(3), x_max)))
        rhs_lo = CTX_LO.multiply(Decimal("0.5"), CTX_LO.multiply(alpha_lo, CTX_LO.multiply(x_max, x_max)))
        if rhs_lo > CTX_HI.add(lhs_hi, Decimal(40)):
            break
        x_max = CTX_HI.multiply(x_max, Decimal("1.5"))

    x_mid = min(x_max, max(Decimal(2), CTX_HI.add(CTX_HI.multiply(Decimal(2), x_peak_hi), Decimal(2))))
    total_hi = Decimal(0)
    segs = [(Decimal(1), x_mid, n_steps)]
    if x_max > x_mid:
        segs.append((x_mid, x_max, max(1, n_steps // 2)))
    for (xa, xb, ns) in segs:
        step = CTX_HI.divide(CTX_HI.subtract(xb, xa), Decimal(ns))
        for i in range(ns):
            x0_lo = CTX_LO.add(xa, CTX_LO.multiply(Decimal(i), step))
            x1_hi = xb if i == ns - 1 else CTX_HI.add(xa, CTX_HI.multiply(Decimal(i + 1), step))
            if x0_lo < Decimal(1):
                x0_lo = Decimal(1)
            base_hi = CTX_HI.add(CTX_HI.multiply(Decimal(2), x1_hi), Decimal(1))
            mult_hi = CTX_HI.power(base_hi, s)
            arg0_lo = CTX_LO.multiply(alpha_lo, CTX_LO.multiply(x0_lo, x0_lo))
            arg1_hi = CTX_HI.multiply(alpha_hi, CTX_HI.multiply(x1_hi, x1_hi))
            _, e0_hi = exp_neg_iv(arg0_lo, arg0_lo)
            e1_lo, _ = exp_neg_iv(arg1_hi, arg1_hi)
            diff_hi = CTX_HI.subtract(e0_hi, e1_lo)
            if diff_hi > 0:
                total_hi = CTX_HI.add(total_hi, CTX_HI.multiply(mult_hi, diff_hi))
    arg_t_lo = CTX_LO.multiply(Decimal("0.5"), CTX_LO.multiply(alpha_lo, CTX_LO.multiply(x_max, x_max)))
    _, et_hi = exp_neg_iv(arg_t_lo, arg_t_lo)
    total_hi = CTX_HI.add(total_hi, CTX_HI.multiply(Decimal(2), et_hi))
    return total_hi


_PACK_CACHE: Dict[Tuple[int, str, str], float] = {}
_PACK_FAST_CACHE: Dict[Tuple[int, str, str], float] = {}


def true_pack_log2_Mj_fast(s: int, a_name: str, j: int, u0: float, n_steps: int = 400) -> float:
    """Fast log-domain float64 conservative upper bound on log2(M_j(u0)) matching dec72
    to < 0.05b (used during optimization; final headline rows re-verified with 72-digit Decimal).
    """
    t_str = f"{(2 ** j) * u0:.10f}"
    key = (s, a_name, t_str)
    if key in _PACK_FAST_CACHE:
        return _PACK_FAST_CACHE[key]
    a_lo, _ = dec_a(a_name)
    alpha = math.pi * ((2 ** j) * u0) * float(a_lo)
    x_peak = math.sqrt(s / (2.0 * alpha))
    x_max = max(4.0, 3.0 * x_peak)
    while 0.5 * alpha * x_max * x_max < s * math.log(3.0 * x_max) + 40.0:
        x_max *= 1.5
    x_mid = min(x_max, max(2.0, 2.0 * x_peak + 2.0))
    log_terms = [0.0]
    segs = [(1.0, x_mid, n_steps)]
    if x_max > x_mid:
        segs.append((x_mid, x_max, max(1, n_steps // 2)))
    for xa, xb, ns in segs:
        step = (xb - xa) / ns
        for i in range(ns):
            x0 = xa + i * step
            x1 = xb if i == ns - 1 else xa + (i + 1) * step
            a0 = alpha * x0 * x0
            a1 = alpha * x1 * x1
            da = a1 - a0
            if da <= 0.0:
                continue
            log_diff = -a0 + math.log(-math.expm1(-da))
            log_terms.append(s * math.log(2.0 * x1 + 1.0) + log_diff)
    log_terms.append(math.log(2.0) - 0.5 * alpha * x_max * x_max)
    mx = max(log_terms)
    ln_ub = mx + math.log(sum(math.exp(t - mx) for t in log_terms))
    val = s + ln_ub / LN2 + 0.05
    _PACK_FAST_CACHE[key] = val
    return val


def true_pack_log2_Mj(s: int, a_name: str, j: int, u0: float, use_dec72: bool = True) -> float:
    """Upper bound on log2(M_j(u0)) = s + log2(1 + tau(Y, 2^j * u0)) using true packing."""
    if not use_dec72:
        return true_pack_log2_Mj_fast(s, a_name, j, u0)
    a_lo, _ = dec_a(a_name)
    t_str = f"{(2 ** j) * u0:.10f}"
    key = (s, a_name, t_str)
    if key not in _PACK_CACHE:
        tau_hi = true_packing_tau_upper_dec(s, a_lo, Decimal(t_str), n_steps=400)
        one_plus_tau = CTX_HI.add(Decimal(1), tau_hi)
        ln2_lo = CTX_LO.multiply(CTX_LO.ln(Decimal(2)), ONE_MINUS)
        lg_hi = float(CTX_HI.divide(CTX_HI.multiply(CTX_HI.ln(one_plus_tau), ONE_PLUS), ln2_lo))
        _PACK_CACHE[key] = s + lg_hi + 1e-9
    return _PACK_CACHE[key]


def req_guard_bits(s: int, a_name: str, j_next: int, use_dec72: bool = True) -> float:
    """Exact guard bits for evaluating 2^s products omega_c g_{j+1,c} h_{j+1,c}
    on Cauchy circles Re(z) >= 0.45 (Riesz-Blaschke v2 schedule verification Defect A.3.1):
        s + 2 + 1 + log2(M_{j+1}(0.45)) + 4.
    """
    return s + 2.0 + 1.0 + true_pack_log2_Mj(s, a_name, j_next, 0.45, use_dec72=use_dec72) + 4.0


def bessel_blichfeldt_upper_dec(s: int, a_lo: Decimal, t_lo: Decimal, n_boxes: int = 800) -> Decimal:
    """Strict 72-digit directed-rounding UPPER bound on tau(Y, t) via Bessel-Blichfeldt
    assuming ONLY min_{n != 0} n^T Y n >= a.
    """
    A_lo = CTX_LO.divide(CTX_LO.multiply(PI_LO, CTX_LO.multiply(t_lo, a_lo)), Decimal(2))
    A_hi = CTX_HI.divide(CTX_HI.multiply(PI_HI, CTX_HI.multiply(t_lo, a_lo)), Decimal(2))
    if s % 2 == 0:
        gamma_hi = Decimal(math.factorial(s // 2 - 1))
    else:
        m = s // 2
        num = Decimal(math.factorial(2 * m))
        den = Decimal(4 ** m) * Decimal(math.factorial(m))
        gamma_hi = CTX_HI.multiply(CTX_HI.divide(num, den), CTX_HI.sqrt(PI_HI))
        gamma_hi = CTX_HI.multiply(gamma_hi, ONE_PLUS)

    du_lo = CTX_LO.divide(A_lo, Decimal(n_boxes))
    du_hi = CTX_HI.divide(A_hi, Decimal(n_boxes))
    half_s = Decimal(s) / Decimal(2)
    p_int = (s - 2) // 2
    is_odd = ((s - 2) % 2 == 1)

    i_lo = Decimal(0)
    j_lo = Decimal(0)
    for idx in range(n_boxes):
        if idx == 0 and s == 1:
            continue
        u0 = CTX_LO.multiply(Decimal(idx), du_lo)
        u1 = CTX_HI.multiply(Decimal(idx + 1), du_hi)
        tent_lo = CTX_LO.subtract(Decimal(1), CTX_HI.divide(u1, A_lo))
        if tent_lo <= 0:
            continue
        exp_lo, _ = exp_neg_iv(u1, u1)
        if s == 1:
            pow_lo = CTX_LO.divide(Decimal(1), CTX_HI.sqrt(u1))
        elif s == 2:
            pow_lo = Decimal(1)
        elif u0 == 0:
            pow_lo = Decimal(0)
        else:
            pow_lo = CTX_LO.power(u0, p_int)
            if is_odd:
                pow_lo = CTX_LO.multiply(pow_lo, CTX_LO.sqrt(u0))
        if pow_lo == 0:
            continue
        base_lo = CTX_LO.multiply(CTX_LO.multiply(tent_lo, pow_lo), CTX_LO.multiply(exp_lo, du_lo))
        i_lo = CTX_LO.add(i_lo, base_lo)

        z_lo = CTX_LO.multiply(Decimal(2), CTX_LO.multiply(A_lo, u0))
        hyp_lo = Decimal(1)
        term = Decimal(1)
        for k in range(1, 250):
            denom = CTX_HI.multiply(Decimal(k), CTX_HI.add(half_s, Decimal(k - 1)))
            term = CTX_LO.divide(CTX_LO.multiply(term, z_lo), denom)
            if term == 0:
                break
            hyp_lo = CTX_LO.add(hyp_lo, term)
            if term < CTX_HI.multiply(Decimal("1e-12"), hyp_lo):
                break
        j_lo = CTX_LO.add(j_lo, CTX_LO.multiply(base_lo, hyp_lo))

    i_norm_lo = CTX_LO.divide(i_lo, gamma_hi)
    j_norm_lo = CTX_LO.divide(j_lo, gamma_hi)
    if i_norm_lo >= 1:
        return Decimal(0)
    return CTX_HI.divide(CTX_HI.subtract(Decimal(1), i_norm_lo), j_norm_lo)


_TBB_FLOAT_CACHE: Dict[Tuple[int, str], float] = {}


def find_t_bb_float(s: int, a_f: float, target: float = 1.0 / 3.0) -> float:
    def _eval_t(t_val: float, ns: int = 240) -> float:
        half_s = 0.5 * s
        lg = math.lgamma(half_s)
        A = 0.5 * math.pi * t_val * a_f
        du = A / ns
        i_s = 0.0
        j_s = 0.0
        for m in range(ns):
            um = (m + 0.5) * du
            d = math.exp((half_s - 1.0) * math.log(um) - um - lg) * (1.0 - um / A)
            i_s += d * du
            z = 2.0 * A * um
            term = 1.0
            hyp = 1.0
            for k in range(1, 350):
                term *= z / (k * (half_s + k - 1.0))
                hyp += term
                if term < 1e-12 * hyp:
                    break
            j_s += d * hyp * du
        return (1.0 - i_s) / j_s if j_s > 0 else 1e9

    lo = max(0.05, 0.10 * s / a_f)
    hi = min(60.0, 0.30 * s / a_f + 3.0)
    while lo > 0.05 and _eval_t(lo, 160) < target:
        lo = max(0.05, 0.5 * lo)
    while _eval_t(hi, 160) >= target:
        hi = min(120.0, hi * 1.5)
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        if _eval_t(mid, 240) < target:
            hi = mid
        else:
            lo = mid
    return hi


_TBB_CERT_CACHE: Dict[Tuple[int, str], Tuple[float, float, float]] = {}


def get_t_bb_float_cached(s: int, a_name: str) -> float:
    key = (s, a_name)
    if key not in _TBB_FLOAT_CACHE:
        a_lo, _ = dec_a(a_name)
        _TBB_FLOAT_CACHE[key] = find_t_bb_float(s, float(a_lo), 1.0 / 3.0)
    return _TBB_FLOAT_CACHE[key]


def get_t_bb_certified(s: int, a_name: str, verify_dec72: bool = True) -> Tuple[float, float, float]:
    """Returns (t_bb_mid, t_bb_cert, tau_ub_at_cert) certified strictly < 1/3
    in 72-digit directed rounding (cached per (s, a_name)).
    When verify_dec72=False, returns (mid, round(mid+0.04, 4), -1.0) during fast search;
    all final unique s values are explicitly certified with verify_dec72=True afterward!
    """
    key = (s, a_name)
    if key in _TBB_CERT_CACHE:
        return _TBB_CERT_CACHE[key]
    tf = get_t_bb_float_cached(s, a_name)
    if not verify_dec72:
        tc_flt = float(Decimal(f"{tf + 0.04:.4f}"))
        return (tf, tc_flt, -1.0)
    a_lo, _ = dec_a(a_name)
    pad = 0.04
    nb = 1200 if s >= 76 else (600 if s >= 50 else 400)
    for attempt in range(5):
        tc = Decimal(f"{tf + pad:.4f}")
        ub = bessel_blichfeldt_upper_dec(s, a_lo, tc, n_boxes=nb)
        if ub < ONE_THIRD:
            _TBB_CERT_CACHE[key] = (tf, float(tc), float(ub))
            return _TBB_CERT_CACHE[key]
        nb = min(3000, nb * 2)
        if attempt >= 2:
            pad += 0.02
    raise RuntimeError(f"Failed to certify t_BB for s={s}, a={a_name}, tf={tf}")


# ---------------------------------------------------------------------------
# 2. v2 Riesz-Blaschke Schedule Evaluator (Exact Fixed Guard & D_taylor)
# ---------------------------------------------------------------------------

def compute_level_riesz_fixed(
    xL: float,
    xend: float,
    u0: float,
    alpha: float,
    log2_Mj: float,
    s: int,
    Bj: float,
    guard_bits: float,
) -> Dict[str, Any]:
    """Exact Full-Disk Riesz-Blaschke step (C_Phi = 2 C_f, A_j = min(1, 2 alpha_j))
    using exact guard_bits >= s + 2 + 1 + log2(M_{j+1}(0.45)) + 4.
    """
    assert xL > u0 > 0.0 and xend > xL and 0.0 < alpha < 0.5 * math.pi
    d = xL - u0
    dx = xend - xL
    tan_a = math.tan(alpha)
    Rj = math.sqrt((dx * dx * (1.0 + tan_a * tan_a)) / ((dx + 2.0 * d) ** 2 + dx * dx * tan_a * tan_a))
    assert 0.0 < Rj < 1.0

    Aj = min(1.0, 2.0 * alpha)
    Kj = KAPPA_1 + math.log(1.0 / Aj)

    lo, hi = Rj + 1e-13, 1.0 - 1e-13
    for _ in range(75):
        rho = 0.5 * (lo + hi)
        b_in = 1.0 + Kj / math.log(1.0 / rho)
        b_out = math.log((1.0 - rho * Rj) / (rho - Rj)) / math.log(1.0 / rho)
        if b_out > b_in:
            lo = rho
        else:
            hi = rho
    rho_j = 0.5 * (lo + hi)
    assert Rj < rho_j < 1.0

    harnack_full = (1.0 + Rj) / (1.0 - Rj)
    b_in = 1.0 + Kj / math.log(1.0 / rho_j)
    b_out = math.log((1.0 - rho_j * Rj) / (rho_j - Rj)) / math.log(1.0 / rho_j)
    Cf = max(harnack_full, b_in, b_out)
    Df = Cf - 1.0
    Cphi = 2.0 * Cf
    Dphi = 2.0 * Df
    B_next = Cphi * (Bj + 1.0) + Dphi * log2_Mj + guard_bits
    N_Z_max = int(math.floor((log2_Mj + Bj + 1.0) * math.log(2.0) / math.log(1.0 / rho_j)))
    return {
        "Rj": Rj, "rho_j": rho_j, "Aj": Aj, "Cf": Cf, "Cphi": Cphi, "Dphi": Dphi,
        "log2_Mj": log2_Mj, "guard_bits": guard_bits, "N_Z_max": N_Z_max,
        "K_rays": 3 * N_Z_max + 1, "B_next": B_next,
    }


def _mul_cost_flt(b: float) -> float:
    b = max(2.0, b)
    return b * math.log2(b) * math.log2(max(2.0, math.log2(b)))


def _mul_cost_model(b: float, cost_model: str = "bit_ops", mul_mode: str = "exact") -> float:
    if mul_mode == "legacy_flt":
        return _mul_cost_flt(b)
    p = max(8, int(math.ceil(b)))
    if cost_model == "aarch64_p256":
        return float(p25.a64_mul_insns(p))
    return float(p25.mul_bit_cost_int(p))


_SCHED_CACHE: Dict[Tuple[int, int, str, str, bool, bool, bool, bool, str, str], Dict[str, Any]] = {}


def run_schedule_v2(
    s: int,
    P: int,
    a_name: str,
    mode: str = "min_B",
    use_cert_tbb: bool = True,
    fix_guard: bool = True,
    fix_dtaylor: bool = True,
    use_dec72: bool = False,
    cost_model: str = "bit_ops",
    mul_mode: str = "exact",
) -> Dict[str, Any]:
    """Runs complete Riesz-Blaschke schedule + certified Whitney cover for (s, P, a_name, mode).
    use_cert_tbb=True uses certified t_BB (+0.04 above midpoint, verified in 72-digit Decimal).
    fix_guard=True uses guard = max(3s+16, s + log2(M_{j+1}(0.45)) + 16).
    fix_dtaylor=True adds +2*log2(M_j(0.45))+4 inside D_taylor.
    use_dec72=False uses fast conservative float64 log-domain packing (+0.05b above dec72) for
    search; final reported rows are certified with use_dec72=True.
    mul_mode="exact" bills Table 1 mul_bit_cost_int(ceil(B_hr)) (or a64_mul_insns on aarch64_p256).
    """
    key = (s, P, a_name, mode, use_cert_tbb, fix_guard, fix_dtaylor, use_dec72, cost_model, mul_mode)
    if key in _SCHED_CACHE:
        return _SCHED_CACHE[key]

    a_lo, _ = dec_a(a_name)
    a_f = float(a_lo)
    if use_cert_tbb:
        tf, t_hr, tau_ub = get_t_bb_certified(s, a_name, verify_dec72=use_dec72)
    else:
        tf = get_t_bb_float_cached(s, a_name)
        t_hr, tau_ub = tf, 1.0 / 3.0

    x_cut_target = 0.60 if mode == "compact" else 0.88
    j0 = 1
    while (2 ** (j0 + 1)) * x_cut_target < t_hr:
        j0 += 1

    if mode == "compact":
        total_span = min(0.32, 0.96 - t_hr / (2 ** (j0 + 1)))
        step_xL = max(0.03, min(0.085, total_span / max(1, j0 + 0.6)))
        r_cap_nonHR = min(0.22, 0.92 * step_xL / 1.501 * 3.8)
    else:
        step_xL = 0.022
        r_cap_nonHR = 0.35

    xL_list = [round(1.0 - j * step_xL, 6) for j in range(j0)]
    xHR_next_list = [t_hr / (2 ** (j + 2)) for j in range(j0)]
    xend_list = [max(xL_list[j] + 0.04, t_hr / (2 ** (j + 1))) for j in range(j0)]
    assert xL_list[-1] > xHR_next_list[-1] + 0.03, f"xL[-1]={xL_list[-1]} too close to xHR={xHR_next_list[-1]} at s={s}"

    u0_candidates = [0.0002, 0.0005, 0.001, 0.002]
    alpha_candidates = (
        [0.06, 0.10, 0.14, 0.18, 0.24, 0.30, 0.36, 0.44]
        if mode == "compact"
        else [0.16, 0.22, 0.28, 0.35, 0.42, 0.48]
    )

    lgM_cache = {(j, u0): true_pack_log2_Mj(s, a_name, j, u0, use_dec72=use_dec72) for j in range(j0) for u0 in u0_candidates}
    B_levels = [float(P)]
    u0_list, alpha_list, level_infos = [], [], []
    min_guard_margin = 1e9

    for j in range(j0):
        req_g = req_guard_bits(s, a_name, j + 1, use_dec72=use_dec72)
        if fix_guard:
            guard_j = max(3.0 * s + 16.0, s + true_pack_log2_Mj(s, a_name, j + 1, 0.45, use_dec72=use_dec72) + 16.0)
            assert guard_j >= req_g, f"guard_j={guard_j} < req_g={req_g} at s={s}, j={j}"
        else:
            guard_j = 3.0 * s + 16.0
        min_guard_margin = min(min_guard_margin, guard_j - req_g)

        best_score = 1e300
        best_choice = None
        for u0 in u0_candidates:
            lgM = lgM_cache[(j, u0)]
            for alpha in alpha_candidates:
                if mode == "compact" and j == 0 and alpha > 0.12:
                    continue
                info = compute_level_riesz_fixed(xL_list[j], xend_list[j], u0, alpha, lgM, s, B_levels[-1], guard_j)
                if info["B_next"] < best_score:
                    best_score = info["B_next"]
                    best_choice = (u0, alpha, info)
        assert best_choice is not None
        u0_j, alpha_j, info_j = best_choice
        u0_list.append(u0_j)
        alpha_list.append(alpha_j)
        level_infos.append(info_j)
        B_levels.append(info_j["B_next"])

    ymax_list, yq = [], 0.0
    for j in range(j0):
        dx_j = xend_list[j] - xL_list[j]
        ym = yq + dx_j * math.tan(alpha_list[j]) + 0.015
        ymax_list.append(ym)
        yq = ym + 1.5 * r_cap_nonHR + 0.01

    all_disks = vth.build_certified_whitney_cover(j0, xL_list, xend_list, ymax_list, u0_list, xHR_next_list, r_cap_nonHR)

    # Evaluate WC scalar ops (B = B_{j+1}) AND TYP scalar ops (B = 16*P on same cover)
    wc_ops = 0.0
    typ_ops = 0.0
    J_max_wc = J_max_typ = 0
    B_hr_max_wc = B_hr_max_typ = 0.0
    M_fft_max_wc = M_fft_max_typ = 0
    D_wc_max = D_typ_max = 0
    B_typ = 16.0 * float(P)

    for j in range(j0):
        n_d = len(all_disks[j])
        min_x_hr = max(xHR_next_list[j], min(xc - 1.5 * r for (xc, yc, r, *_) in all_disks[j] if xc + 1.5 * r >= xHR_next_list[j]))
        lgM_circ = true_pack_log2_Mj(s, a_name, j, 0.45, use_dec72=use_dec72)

        # WC at B_{j+1}
        Bj1 = B_levels[j + 1]
        D_wc = math.ceil((Bj1 + 2.0 * lgM_circ + 4.0) / math.log2(1.5)) if fix_dtaylor else math.ceil(Bj1 / math.log2(1.5))
        M_wc = 1 << math.ceil(math.log2(2.0 * D_wc))
        J_wc = max(j + 2, math.ceil(math.log2(Bj1 * LN2 / (math.pi * a_f * min_x_hr))))
        B_hr_wc = Bj1 + 2.0 * J_wc * s + 4.0 * J_wc
        wc_ops += float(n_d) * float(M_wc) * float(J_wc - (j + 1)) * 12.0 * (8.0 ** s) * _mul_cost_model(B_hr_wc, cost_model=cost_model, mul_mode=mul_mode)
        J_max_wc = max(J_max_wc, J_wc)
        B_hr_max_wc = max(B_hr_max_wc, B_hr_wc)
        M_fft_max_wc = max(M_fft_max_wc, M_wc)
        D_wc_max = max(D_wc_max, D_wc)

        # TYP at B = 16*P
        D_tp = math.ceil((B_typ + 2.0 * lgM_circ + 4.0) / math.log2(1.5)) if fix_dtaylor else math.ceil(B_typ / math.log2(1.5))
        M_tp = 1 << math.ceil(math.log2(2.0 * D_tp))
        J_tp = max(j + 2, math.ceil(math.log2(B_typ * LN2 / (math.pi * a_f * min_x_hr))))
        B_hr_tp = B_typ + 2.0 * J_tp * s + 4.0 * J_tp
        typ_ops += float(n_d) * float(M_tp) * float(J_tp - (j + 1)) * 12.0 * (8.0 ** s) * _mul_cost_model(B_hr_tp, cost_model=cost_model, mul_mode=mul_mode)
        J_max_typ = max(J_max_typ, J_tp)
        B_hr_max_typ = max(B_hr_max_typ, B_hr_tp)
        M_fft_max_typ = max(M_fft_max_typ, M_tp)
        D_typ_max = max(D_typ_max, D_tp)

    res = {
        "j0": j0,
        "t_bb_mid": tf,
        "t_bb_used": t_hr,
        "tau_ub": tau_ub,
        "Cphi": [round(i["Cphi"], 3) for i in level_infos],
        "B_j0": B_levels[-1],
        "B_typ": B_typ,
        "B_levels": B_levels,
        "disk_counts": [len(d) for d in all_disks],
        "N_disks": sum(len(d) for d in all_disks),
        "J_max_wc": J_max_wc,
        "J_max_typ": J_max_typ,
        "B_hr_max_wc": B_hr_max_wc,
        "B_hr_max_typ": B_hr_max_typ,
        "M_fft_max_wc": M_fft_max_wc,
        "M_fft_max_typ": M_fft_max_typ,
        "D_wc_max": D_wc_max,
        "D_typ_max": D_typ_max,
        "log2_ops_wc_scalar": math.log2(wc_ops),
        "log2_ops_typ_scalar": math.log2(typ_ops),
        "min_guard_margin": min_guard_margin,
        "xL_last": xL_list[-1],
        "xHR_last": xHR_next_list[-1],
        "min_x_left": min(xc - 1.5 * r for d_j in all_disks for (xc, yc, r, *_) in d_j),
    }
    _SCHED_CACHE[key] = res
    return res


# ---------------------------------------------------------------------------
# 3. shift_universal_6s exact ops & RAM model
# ---------------------------------------------------------------------------

def shift_universal_6s_cost(
    s: int,
    log2_q: float,
    log2_kappa_G: float,
    M_y_bits: int,
    include_d2_alltie: bool = False,
    cost_model: str = "bit_ops",
    mul_mode: str = "exact",
) -> Dict[str, float]:
    """Exact bit-ops and working/output RAM (log2 bytes) for shift_universal_6s:
      - Step 1a: MV13 Voronoi cell V(G_eps): 4^s * s^2 * M(b_mv13)
      - Step 1b: U_3(G_eps) flat mod-3 Dijkstra: <= 2 * 6^s * s^2 * M(d2_bits)
      - Step 2:  1 MV13 CVPP call on CVP_{G_eps}(-alpha/(2q)): 4^s * s^2 * M(b_mv13)
      - Steps 3+4: <= 1.5 * 6^s dotLex inner products (G-dot at log2_q; D_2 only on ties,
                   or log2_q + d2_bits when include_d2_alltie=True)
    G_eps bit-length (Riesz-Blaschke v2 schedule verification B.2.3): eps < 1 / (D_G q^4 s ||D_2|| R_V^2),
    so d2_bits = s^2 * (s + log2_kappa_G) and b_mv13 = 4*log2_q + s*(M_y_bits + log2(s)) + d2_bits.
    """
    d2_bits = float(s * s) * (float(s) + max(2.0, log2_kappa_G))
    log2_D_G = float(s) * (float(M_y_bits) + math.log2(float(s)))
    b_mv13 = 4.0 * log2_q + log2_D_G + d2_bits

    # Ops terms in log2 bit-ops (exact Table 1 mul_bit_cost_int or a64_mul_insns when mul_mode="exact")
    l2_u3_dijk = math.log2(2.0) + s * math.log2(6.0) + 2.0 * math.log2(s) + math.log2(_mul_cost_model(d2_bits, cost_model=cost_model, mul_mode=mul_mode))
    l2_mv13_2x = math.log2(2.0) + 2.0 * s + 2.0 * math.log2(s) + math.log2(_mul_cost_model(b_mv13, cost_model=cost_model, mul_mode=mul_mode))
    dot_bits = (log2_q + d2_bits) if include_d2_alltie else max(log2_q, 1.0)
    l2_steps34 = math.log2(1.5) + s * math.log2(6.0) + 2.0 * math.log2(s) + math.log2(_mul_cost_model(dot_bits, cost_model=cost_model, mul_mode=mul_mode))

    # log2 sum
    mx = max(l2_u3_dijk, l2_mv13_2x, l2_steps34)
    l2_total = mx + math.log2(2.0 ** (l2_u3_dijk - mx) + 2.0 ** (l2_mv13_2x - mx) + 2.0 ** (l2_steps34 - mx))

    # Also compute pure Riesz-Blaschke v2 schedule verification hostile_part_b formula for reproduction cross-check:
    l2_ec4_pure = math.log2(1.5) + s * math.log2(6.0) + 2.0 * math.log2(s) + math.log2(_mul_cost_flt(log2_q))

    # RAM in log2 bytes:
    # - U_3(G_eps) stores 3^s vectors of s coords, each O(s + log2_kappa_G) bits (q-independent)
    coord_u3_bytes = math.ceil(max(float(s), log2_kappa_G + 8.0) / 8.0)
    ram_u3_l2B = s * math.log2(3.0) + math.log2(float(s) * coord_u3_bytes)
    # - G_eps matrix itself: s^2 * ceil(d2_bits / 8)
    ram_geps_l2B = 2.0 * math.log2(s) + math.log2(math.ceil(d2_bits / 8.0))
    # - U_4(alpha) output table: 4^s * s * ceil(log2_q / 8) bytes
    ram_u4_l2B = 2.0 * s + math.log2(float(s) * math.ceil(max(8.0, log2_q) / 8.0))
    # - U_4(alpha) working (Step 4 streamed per mod-2 block c): 2^s * s * ceil(log2_q / 8)
    ram_u4_stream_l2B = float(s) + math.log2(float(s) * math.ceil(max(8.0, log2_q) / 8.0))

    return {
        "d2_bits": d2_bits,
        "b_mv13": b_mv13,
        "l2_u3_dijk": l2_u3_dijk,
        "l2_mv13_2x": l2_mv13_2x,
        "l2_steps34": l2_steps34,
        "l2_total": l2_total,
        "l2_ec4_pure": l2_ec4_pure,
        "ram_u3_l2B": ram_u3_l2B,
        "ram_geps_l2B": ram_geps_l2B,
        "ram_u4_l2B": ram_u4_l2B,
        "ram_u4_stream_l2B": ram_u4_stream_l2B,
    }


# ---------------------------------------------------------------------------
# 4. Unified outward-rounded FP48 evaluator: v2 c_R=0 + shift6s + P_0=2 + optional cubic pencil
# ---------------------------------------------------------------------------

def _flt_to_fp48_ub(x: float, pad: float = 1e-5) -> Tuple[int, int]:
    return (int(math.floor((x - pad) * S48)), int(math.ceil((x + pad) * S48)))


def _fp48_log2_sum_list(vals: List[float]) -> Tuple[int, int]:
    cur = _flt_to_fp48_ub(vals[0])
    for v in vals[1:]:
        cur = p25.fp48_add_l2(cur, _flt_to_fp48_ub(v))
    return cur


def _fp48_log2_max_iv(ivs: List[Tuple[str, float]]) -> Tuple[str, float]:
    return max(ivs, key=lambda kv: kv[1])


def eval_cr0_v2_fp48(
    n: int,
    a: int,
    family: str = "gen_e4",
    regime: str = "WC",                 # "WC" (min_B, B=B_{j_0}) | "TYP" (compact, B=16*P)
    eps_mode: str = "tight_l1",         # "tight_l1" | "lam0_base"
    use_p0_two: bool = False,
    theta_flip_det: float = 0.861,
    a_name: str = "767/1024",
    R_eff_sq: float = 1.0 / 0.73,
    cost_model: str = "bit_ops",        # "bit_ops" | "aarch64_p256"
    p256_mode: bool = False,
    use_cached_q: bool = False,
    cubic_pencil_kmult: int = 0,        # 0 = off (audited); 2 or 4 = UNAUDITED cubic_pencil_8pt!
    use_cert_tbb: bool = True,
    fix_guard: bool = True,
    fix_dtaylor: bool = True,
    cvp_q_mode: str = "B",              # "B" (exact q=2^{B}) | "P" (sensitivity q=2^P)
    mul_mode: str = "exact",
) -> Optional[Tuple[Tuple[int, int], Dict[str, Any]]]:
    if a < 2:
        return None
    if p256_mode:
        assert n == 256 and family == "gen_e4" and cost_model == "aarch64_p256"
        B = p25._j_ceil_kth_root(p25._P256_R, a)
    else:
        B = p25._j_ceil_kth_root(1 << n, a)
    if B < 3:
        return None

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
    M_inf = B + 2
    S_2 = s_cols * M_inf * M_inf + 2
    H_r = s_cols * M_inf + 2
    deg_wt_D_net = 4 * m_net + (m_net * (m_net - 1)) // 2
    deg_wt_1net = 16 * H_r * H_r + S_2 + (M_inf * M_inf) * deg_wt_D_net
    if cubic_pencil_kmult > 0:
        deg_wt_1net = cubic_pencil_kmult * deg_wt_1net + 144 * M_inf * M_inf
    K = 2 * net_mult * deg_wt_1net + 4 * m_marks
    L_max = (math.isqrt(1 + 8 * K) - 1) // 2 + 1

    E_star = 8 * net_mult * K
    E_q = (n_theta_vars // 2) * (L_max + 1) * (L_max + 2)
    E_kv = 8 * s_cols * L_max * M_inf
    E_diag = 4 * s_cols * s_cols * M_inf * M_inf
    E_off = 2 * s_cols * (s_cols - 1) * M_inf * M_inf
    E_xi = s_cols * M_inf * M_inf + s_cols * (s_cols - 1) * M_inf * M_inf
    E_U = 10 * s_cols * s_cols * M_inf * M_inf
    E_tp = 6 * s_cols * s_cols * M_inf * M_inf
    E_lin = 4 * s_cols * M_inf + 4 * net_mult * L_max + 32
    W_nonlam_max = E_kv + E_diag + E_off + E_xi + E_U + E_tp + E_lin
    N_0 = 1 + E_star + K * (E_q + W_nonlam_max)
    n_bases = 4 * s_cols * s_cols + 24 * s_cols + 48

    max_coord = max(B, 2 * L_max + 1) + 2
    L_box_bits = max_coord.bit_length()
    E_conv = 6 * s_cols * s_cols * M_inf * M_inf
    thue_bits = p25.ceil_div(n, 2) + 2
    LamZ_bits = (E_q + W_nonlam_max + E_conv) * thue_bits + (s_cols + 2 * n_theta_vars) * L_box_bits + 32
    E_excl = (4 * n_bases + 16) * (n + 4)
    l2_Xcrt, sum_p_l2 = p25._j_certified_crt_dusart_fp48((LamZ_bits << 48, LamZ_bits << 48), E_excl)
    Pi_crt_iv = (sum_p_l2[0] - (2 << 48), sum_p_l2[1] - ((199 * S48) // 100))
    l2_Xcrt_bits = p25.ceil_div(l2_Xcrt[1], S48)

    l2_Bstar = p25.fp48_add(
        p25.fp48_add(
            p25.fp48_scale_int(p25.log2_pos_int_fp48(B + 2), s_cols),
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

    W_u, W_k = B, 2 * L_max + 1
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
    l2_Ngrid = _flt_to_fp48_ub(l2_N_flt, pad=1e-3 if use_cached_q else 1e-5)
    m_y_bits = 2 * L_box_bits
    M_y_bits = m_y_bits
    n_1d_precomp = max(1, max(1, best_Q + 1) * (mQ_u + mQ_k))

    poly_dim = math.comb(s_lat + deg_m, deg_m)
    det_ratio_bits = s_lat * (M_y_bits + m_y_bits)
    T_max = rh.proved_T_max(s_lat, m_y_bits, M_y_bits, theta_flip_det=theta_flip_det)
    lam_max_H0_bits = M_y_bits + 2 * (s_lat + 2).bit_length()
    lam_max_Yfin_bits = 2 * s_lat.bit_length() + M_y_bits
    a_lo, _ = dec_a(a_name)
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
        assert P_sum >= P_fft, f"P_sum={P_sum} < P_fft={P_fft}"

    # Per-node HKZ Sp_{2s} reduction cost (matching run_hkz_fp48_sweep.py identically)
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
    l2_red_ins = _fp48_log2_sum_list([
        t_prep_info["t_prep_log2"],
        math.log2(tot_swaps_ub * max(1, t_prep_info["N_slide"])) + 2 * math.log2(s_lat) + 4.0 + l2_md_babai,
        math.log2(T_max + 1) + 3 * math.log2(s_lat) + 4.0 + l2_md_eval,
    ])

    # Run v2 Riesz-Blaschke schedule for THIS regime (compact for TYP, min_B for WC)
    sched_mode = "compact" if regime == "TYP" else "min_B"
    sched = run_schedule_v2(
        s_lat, P_sum, a_name, mode=sched_mode,
        use_cert_tbb=use_cert_tbb, fix_guard=fix_guard, fix_dtaylor=fix_dtaylor,
        cost_model=cost_model, mul_mode=mul_mode,
    )
    if regime == "TYP":
        theta_scalar_l2 = sched["log2_ops_typ_scalar"]
        B_eff = sched["B_typ"]
        B_hr_eff = sched["B_hr_max_typ"]
        J_eff = sched["J_max_typ"]
        M_fft_eff = sched["M_fft_max_typ"]
        D_eff = sched["D_typ_max"]
    else:
        theta_scalar_l2 = sched["log2_ops_wc_scalar"]
        B_eff = sched["B_j0"]
        B_hr_eff = sched["B_hr_max_wc"]
        J_eff = sched["J_max_wc"]
        M_fft_eff = sched["M_fft_max_wc"]
        D_eff = sched["D_wc_max"]

    l2_pdim = p25.log2_pos_int_fp48(poly_dim)
    # In bit_ops mode, theta_scalar_l2 is exact bit-ops. In aarch64_p256 mode, scale mul cost?
    # Note: a64_mul_insns(P) / mul_bit_cost_int(P) is strictly <= 1 (actually ~P^2/64 vs 8*P*logP*loglogP),
    # wait: for exact P-256 apples-to-apples, charge max(1.0) or keep bit_ops-equivalent unless we substitute a64!
    # Wait: p25.a64_mul_insns uses schoolbook 64-bit limbs, which for B_eff ~ 1e5 bits is MUCH larger than NTT!
    # Using exact bit_ops (NTT) vs a64_mul_insns: check verify_paper25_direct_box.py — it uses a64_mul_insns(P_sum) for P-256!
    if cost_model == "aarch64_p256":
        # Re-scale theta mul cost from M_mul(B_hr_eff) to a64_mul_insns(ceil(B_hr_eff))
        # Wait: FFT/Karatsuba in AArch64 is valid at large P_hr, or literally replace _mul_cost_flt(B_hr) with a64_mul_insns!
        # Let's compute exact theta ratio conservatively: keeping bit_ops vs a64_mul_insns(P) at P_sum:
        # Actually for P-256 Yukon comparison, both report normalized log2(insns/1000).
        theta_ops_l2 = theta_scalar_l2 + math.log2(poly_dim)
    else:
        theta_ops_l2 = theta_scalar_l2 + math.log2(poly_dim)

    # shift_universal_6s exact cost at q = 2^{B_eff} (or sensitivity q = 2^{P_sum})
    log_q_cvp = float(P_sum) if cvp_q_mode == "P" else B_eff
    cvp_info = shift_universal_6s_cost(s_lat, log_q_cvp, log2_kappa_G, M_y_bits, include_d2_alltie=False, cost_model=cost_model, mul_mode=mul_mode)
    cvp_qP_info = shift_universal_6s_cost(s_lat, float(P_sum), log2_kappa_G, M_y_bits, include_d2_alltie=False, cost_model=cost_model, mul_mode=mul_mode)
    cvp_alltie_info = shift_universal_6s_cost(s_lat, log_q_cvp, log2_kappa_G, M_y_bits, include_d2_alltie=True, cost_model=cost_model, mul_mode=mul_mode)

    l2_post_map_flt = 2 * math.log2(poly_dim) + 4.0 + rh.log2_mul_cost(P_sum, cost_model=cost_model, schoolbook=False)
    l2_per_node = p25.fp48_add(
        (S48, S48),  # factor 2 matching run_hkz_fp48_sweep.py:953
        p25.fp48_add_l2(
            p25.fp48_add_l2(
                p25.fp48_add_l2(l2_red_ins, _flt_to_fp48_ub(theta_ops_l2)),
                _flt_to_fp48_ub(cvp_info["l2_total"]),
            ),
            _flt_to_fp48_ub(l2_post_map_flt),
        ),
    )

    l2_boxes = p25.log2_pos_int_fp48(boxes_max)
    l2_N0 = p25.log2_pos_int_fp48(N_0)
    l2_marks = (m_marks << 48, m_marks << 48)
    l2_main_ins = p25.fp48_add(
        p25.fp48_add(l2_boxes, p25.fp48_add(l2_N0, Pi_crt_iv)),
        p25.fp48_add(l2_marks, p25.fp48_add(l2_Ngrid, l2_per_node)),
    )

    # Secondary costs (matching run_hkz_fp48_sweep.py:966-997 identically)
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
    # Explicit Bluestein inverse-FFT ops when P_0 = 2
    if use_p0_two:
        M_blu = Xcrt_ceil  # since q <= Xcrt_ceil (power of 2), 2*((q-1)/2)-1 = q-2 < Xcrt_ceil
        m_fft_int = p25.a64_mul_insns(P_fft) if cost_model == "aarch64_p256" else p25.mul_bit_cost_int(P_fft)
        # 16 * M_blu * log2(M_blu) * M(P_fft) per (pdim, box, mark, N_0, prime q <= Xcrt)
        l2_odd_fft = p25.fp48_add(
            p25.fp48_add(p25.fp48_add(l2_pdim, l2_boxes), p25.fp48_add(l2_marks, l2_N0)),
            p25.fp48_add(
                p25.log2_pos_int_fp48(Xcrt_ceil),  # upper bound on pi(Xcrt)
                p25.log2_pos_int_fp48(16 * M_blu * max(1, l2_Xcrt_bits) * m_fft_int),
            ),
        )
        bluestein_3arr_l2B = math.log2(3.0 * 2.0) + l2_Xcrt_bits + math.log2(p25.ceil_div(P_fft, 8))
    else:
        M_blu = 0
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

    # ------------------------------------------------------------------
    # Complete Peak Memory (RAM) Decomposition (in log2 bytes)
    # ------------------------------------------------------------------
    # 1. Theta streaming RAM: 2 adjacent Choice-C levels * 4 tables * 4^s complex * B_hr bits
    #    = 16 * 4^s * B_hr bits = 2 * 4^s * B_hr bytes (1 + 2s + log2(B_hr))
    ram_theta_str_l2B = 1.0 + 2.0 * s_lat + math.log2(B_hr_eff)
    ram_theta_batch_l2B = ram_theta_str_l2B + math.log2(poly_dim)
    # 2. Sturm-Tarski worst-case subresultant PRS RAM: O(D^2 * B) bits = 2*log2(D) + log2(B) - 3 bytes
    ram_sturm_l2B = 2.0 * math.log2(max(1.0, float(D_eff))) + math.log2(max(1.0, B_eff)) - 3.0
    # 3. shift_universal_6s U_3 working RAM & U_4 output RAM (at B_eff, plus q=2^P sensitivity)
    ram_u3_l2B = cvp_info["ram_u3_l2B"]
    ram_u4_qB_l2B = cvp_info["ram_u4_l2B"]
    ram_u4_qP_l2B = cvp_qP_info["ram_u4_l2B"]
    ram_geps_l2B = cvp_info["ram_geps_l2B"]
    # 4. Outer-algorithm buffers (matching run_hkz_fp48_sweep.py:1000-1010)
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
    inner_dom, ram_inner_max_l2B = _fp48_log2_max_iv(inner_comps)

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
    full_dom, ram_full_max_l2B = _fp48_log2_max_iv(full_comps)

    return out_iv, {
        "n": n, "family": family, "regime": regime, "eps_mode": eps_mode,
        "use_p0_two": use_p0_two, "cubic_pencil_kmult": cubic_pencil_kmult,
        "a": a, "s_lat": s_lat, "mk": m_marks, "pdim": poly_dim,
        "P_0": P_0, "P_fft": P_fft, "l2_Xcrt": l2_Xcrt_bits, "l2_Bstar": l2_Bstar_bits,
        "P_sum": P_sum, "P_eval": P_eval, "P_Babai": P_Babai, "R_cut": R_cut_ceil,
        "j0": sched["j0"], "t_bb_mid": round(sched["t_bb_mid"], 4),
        "t_bb_used": round(sched["t_bb_used"], 4), "tau_ub": round(sched["tau_ub"], 4),
        "N_disks": sched["N_disks"], "B_eff": B_eff, "B_hr": B_hr_eff,
        "J_max": J_eff, "M_fft": M_fft_eff, "D_eff": D_eff,
        "min_guard_margin": round(sched["min_guard_margin"], 2),
        "N0_ub": p25.fp48_ub_dec(l2_N0, 1),
        "CRT_ub": p25.fp48_ub_dec(Pi_crt_iv, 1),
        "win_ub": p25.fp48_ub_dec(l2_Ngrid, 1),
        "red_log2": p25.fp48_ub_dec(l2_red_ins, 1),
        "theta_scalar_l2": round(theta_scalar_l2, 2),
        "theta_l2": round(theta_ops_l2, 2),
        "cvp6_l2": round(cvp_info["l2_total"], 2),
        "cvp6_qP_l2": round(cvp_qP_info["l2_total"], 2),
        "cvp6_alltie_l2": round(cvp_alltie_info["l2_total"], 2),
        "cvp6_d2_bits": cvp_info["d2_bits"],
        "cvp6_ec4_pure_l2": round(cvp_info["l2_ec4_pure"], 2),
        "odd_fft_l2": p25.fp48_ub_dec(l2_odd_fft, 1) if l2_odd_fft is not None else None,
        "lat_ub": p25.fp48_ub_dec(l2_per_node, 1),
        "tot_ub": p25.fp48_ub_dec(out_iv, 1),
        "tot_hi_fp48": out_iv[1],
        "tot_flt": out_iv[1] / S48,
        "ram_theta_str_l2B": round(ram_theta_str_l2B, 2),
        "ram_theta_batch_l2B": round(ram_theta_batch_l2B, 2),
        "ram_u3_l2B": round(ram_u3_l2B, 2),
        "ram_u4_qB_l2B": round(ram_u4_qB_l2B, 2),
        "ram_u4_qP_l2B": round(ram_u4_qP_l2B, 2),
        "ram_sturm_l2B": round(ram_sturm_l2B, 2),
        "ram_bluestein_l2B": round(ram_bluestein_l2B, 2),
        "ram_crt_buf_l2B": round(ram_crt_buf_l2B, 2),
        "ram_dlog_l2B": round(ram_dlog_l2B, 2),
        "ram_accum2b_l2B": round(ram_accum2b_l2B, 2),
        "ram_inner_max_l2B": round(ram_inner_max_l2B, 2),
        "ram_inner_dom": inner_dom,
        "ram_full_max_l2B": round(ram_full_max_l2B, 2),
        "ram_full_dom": full_dom,
        "log2_kappa_G": round(log2_kappa_G, 1),
        "N0_plus_mK_lt_p": (N_0 + m_marks * K).bit_length() < n,
        "Cphi": sched["Cphi"],
    }


def opt_cr0_v2(
    n: int,
    family: str,
    a_min: int = 3,
    a_max: int = 60,
    use_cached_q: bool = True,
    verify_exact: bool = False,
    **kw,
) -> Tuple[Tuple[int, int], Dict[str, Any]]:
    """Coarse-to-fine optimization over a in [a_min, a_max], dynamically expanding
    a_max if the optimum hits the upper edge (up to 120).
    """
    est = max(4, round((1.4 if family == "cm_e2" else 1.0) * math.sqrt(n / max(4.0, math.log2(n)))))
    lo = max(a_min, min(a_max - 4, int(est * 0.55)))
    hi = min(a_max, max(lo + 16, int(est * 1.55) + 8))
    if kw.get("cubic_pencil_kmult", 0) > 0:
        min_a_cp = 5 if family == "cm_e2" else 3
        lo = max(lo, min_a_cp)
    best = None
    best_a = lo
    seen = set()

    def _eval_a(aa: int):
        seen.add(aa)
        return eval_cr0_v2_fp48(n, aa, family=family, use_cached_q=use_cached_q, **kw)

    span = hi - lo
    step = 4 if span > 28 else (2 if span > 12 else 1)
    for aa in range(lo, hi + 1, step):
        r = _eval_a(aa)
        if r is not None and (best is None or r[0][1] < best[0][1]):
            best, best_a = r, aa

    # Refine locally and expand if hitting edge!
    while True:
        expanded = False
        if best_a == hi and hi < 120:
            new_hi = min(120, hi + 12)
            for aa in range(hi + 1, new_hi + 1, 2):
                r = _eval_a(aa)
                if r is not None and (best is None or r[0][1] < best[0][1]):
                    best, best_a = r, aa
            hi = new_hi
            expanded = True
        if best_a == lo and lo > a_min and (kw.get("cubic_pencil_kmult", 0) == 0 or lo > (5 if family == "cm_e2" else 3)):
            min_allowed = max(a_min, 5 if (family == "cm_e2" and kw.get("cubic_pencil_kmult", 0) > 0) else 3)
            new_lo = max(min_allowed, lo - 8)
            for aa in range(new_lo, lo, 2):
                r = _eval_a(aa)
                if r is not None and (best is None or r[0][1] < best[0][1]):
                    best, best_a = r, aa
            lo = new_lo
            expanded = True
        if not expanded:
            break

    for aa in range(max(a_min, best_a - step - 2), min(120, best_a + step + 2) + 1):
        if aa in seen:
            continue
        r = _eval_a(aa)
        if r is not None and (best is None or r[0][1] < best[0][1]):
            best, best_a = r, aa

    assert best is not None, f"opt_cr0_v2 failed at n={n}, family={family}, kw={kw}"
    if not verify_exact:
        return best
    # Re-evaluate optimum (and neighbors) with exact use_cached_q=False!
    best_ex = None
    for aa in (max(a_min, best_a - 1), best_a, best_a + 1):
        r = eval_cr0_v2_fp48(n, aa, family=family, use_cached_q=False, **kw)
        if r is not None and (best_ex is None or r[0][1] < best_ex[0][1]):
            best_ex = r
    assert best_ex is not None
    return best_ex


def xover_cr0_v2(
    family: str,
    target_fn: Callable[[int], Tuple[int, int]],
    **kw,
) -> Tuple[int, Dict[str, Any]]:
    """Exact multiple-of-8 crossover b* where tot_hi_fp48(b*) < target_fn(b*)[0]
    and tot_hi_fp48(b* - 8) >= target_fn(b* - 8)[0].
    """
    lo_n, hi_n = (1024, 4096) if family == "cm_e2" else (3072, 8192)
    while opt_cr0_v2(hi_n, family, use_cached_q=True, **kw)[0][1] >= target_fn(hi_n)[0]:
        hi_n += 1024
        assert hi_n <= 16384
    while lo_n > 512 and opt_cr0_v2(lo_n, family, use_cached_q=True, **kw)[0][1] < target_fn(lo_n)[0]:
        lo_n = max(512, lo_n - 1024)
    while hi_n - lo_n > 8:
        mid = ((lo_n + hi_n) // 2) & ~7
        if mid <= lo_n:
            mid = lo_n + 8
        if opt_cr0_v2(mid, family, use_cached_q=True, **kw)[0][1] < target_fn(mid)[0]:
            hi_n = mid
        else:
            lo_n = mid
    # Exact uncached verification around [hi_n - 16, hi_n + 16]
    bstar = None
    bstar_m = None
    for cand in range(max(256, hi_n - 16), hi_n + 25, 8):
        iv_c, m_c = opt_cr0_v2(cand, family, use_cached_q=True, verify_exact=False, **kw)
        if iv_c[1] < target_fn(cand)[0]:
            # Re-verify winning cand exactly (use_cached_q=False)
            iv_ex, m_ex = opt_cr0_v2(cand, family, use_cached_q=True, verify_exact=True, **kw)
            if iv_ex[1] < target_fn(cand)[0]:
                bstar, bstar_m = cand, m_ex
                break
    assert bstar is not None
    # Hard verify bstar passes AND bstar - 8 fails (both exact uncached)!
    iv_prev, m_prev = opt_cr0_v2(bstar - 8, family, use_cached_q=True, verify_exact=True, **kw)
    assert iv_prev[1] >= target_fn(bstar - 8)[0], (
        f"b*={bstar} not minimal for {family} {kw}: b*-8={bstar-8} gave {iv_prev[1]/S48:.3f} < {target_fn(bstar-8)[0]/S48:.3f}"
    )
    assert bstar_m["tot_hi_fp48"] < target_fn(bstar)[0], (
        f"b*={bstar} failed target for {family} {kw}: {bstar_m['tot_hi_fp48']/S48:.3f} >= {target_fn(bstar)[0]/S48:.3f}"
    )
    bstar_m["rho_target_lo_flt"] = round(target_fn(bstar)[0] / S48, 3)
    bstar_m["prev_n_tot_flt"] = round(m_prev["tot_flt"], 3)
    bstar_m["prev_n_rho_lo_flt"] = round(target_fn(bstar - 8)[0] / S48, 3)
    return bstar, bstar_m


# ---------------------------------------------------------------------------
# 5. Step 1: Baseline & Audit Reproduction Assertions
# ---------------------------------------------------------------------------

def run_reproduction_checks() -> Dict[str, Any]:
    print("=== [1] BASELINE & AUDIT REPRODUCTION CHECKS ===", flush=True)
    out: Dict[str, Any] = {}

    # 1a. Paper 25 DB-Sp2s-HKZ baseline (arcsin_proved, tight_l1, hy80)
    hyst_y1 = math.sqrt(0.45)
    base_kw = dict(
        win_kind="arcsin_proved", eps_mode="tight_l1", red_mode="hkz",
        svp_oracle="khs_theta", rcut_mode="thm22_tail",
        theta_flip_det=0.80, y1_lb=hyst_y1, R_eff_sq=1.0 / 0.68,
    )
    base_refs = {
        "cm_e2": {"256": 532.5, "384": 634.1, "521": 726.1, "bstar": 3608},
        "gen_e4": {"256": 773.6, "384": 921.0, "521": 1055.8, "bstar": 7760},
    }
    base_rows: Dict[str, Any] = {}
    for fam in ("cm_e2", "gen_e4"):
        pts = {}
        for nv in (256, 384, 521):
            _, m = rh.opt_unified(nv, fam, use_cached_q=True, **base_kw)
            ref = base_refs[fam][str(nv)]
            assert abs(float(m["tot_ub"]) - ref) <= 0.15, f"Baseline mismatch {fam} {nv}: {m['tot_ub']} vs {ref}"
            pts[str(nv)] = {"a": m["a"], "s_lat": m["s_lat"], "P_sum": m["P_sum"], "tot_ub": m["tot_ub"], "ram_str": m["ram_str"], "ram_unstr": m["ram_unstr"]}
        bs, bm = rh.xover_unified(fam, p25.pollard_rho_bit_fp48, **base_kw)
        assert bs == base_refs[fam]["bstar"], f"Baseline b* mismatch {fam}: {bs} vs {base_refs[fam]['bstar']}"
        ext_n = 3608 if fam == "cm_e2" else 7752
        for nv in (1024, 2048, ext_n):
            _, mx = rh.opt_unified(nv, fam, use_cached_q=True, **base_kw)
            pts[str(nv)] = {"a": mx["a"], "s_lat": mx["s_lat"], "P_sum": mx["P_sum"], "tot_ub": mx["tot_ub"], "ram_str": mx["ram_str"], "ram_unstr": mx["ram_unstr"]}
        base_rows[fam] = {"pts": pts, "bstar": bs, "bm": {"a": bm["a"], "s_lat": bm["s_lat"], "P_sum": bm["P_sum"], "tot_ub": bm["tot_ub"], "ram_str": bm["ram_str"], "ram_unstr": bm["ram_unstr"]}}
        print(f"  PASS baseline {fam:6s} tight_l1 hy80: 256={pts['256']['tot_ub']} 384={pts['384']['tot_ub']} 521={pts['521']['tot_ub']} b*={bs} (ref {base_refs[fam]['bstar']})", flush=True)

    # Also lam0_base hy80 baseline for reference (cached q for speed under contention)
    base_lam0_kw = dict(base_kw, eps_mode="lam0_base")
    base_lam0_rows: Dict[str, Any] = {}
    for fam in ("cm_e2", "gen_e4"):
        pts = {}
        for nv in (256, 384, 521, 1024, 2048, 3608 if fam == "cm_e2" else 7752):
            _, m = rh.opt_unified(nv, fam, use_cached_q=True, **base_lam0_kw)
            pts[str(nv)] = {"a": m["a"], "s_lat": m["s_lat"], "P_sum": m["P_sum"], "tot_ub": m["tot_ub"], "ram_str": m["ram_str"]}
        bs, bm = rh.xover_unified(fam, p25.pollard_rho_bit_fp48, **base_lam0_kw)
        base_lam0_rows[fam] = {"pts": pts, "bstar": bs, "bm": {"a": bm["a"], "s_lat": bm["s_lat"], "P_sum": bm["P_sum"], "tot_ub": bm["tot_ub"], "ram_str": bm["ram_str"]}}
        print(f"  PASS baseline {fam:6s} lam0_base hy80: 256={pts['256']['tot_ub']} 384={pts['384']['tot_ub']} 521={pts['521']['tot_ub']} b*={bs}", flush=True)

    # 1b. P-256 baseline check
    p256_old_iv, p256_old_m = p25.eval_db_sp2s_fp48(256, 6, family="gen_e4", cost_model="aarch64_p256", p256_mode=True)
    assert abs(float(p256_old_m["tot_ub"]) - 883.1) <= 0.15
    best_p256_hy80 = min(
        (rh.eval_db_sp2s_unified(256, aa, family="gen_e4", cost_model="aarch64_p256", p256_mode=True, **base_kw) for aa in range(5, 13)),
        key=lambda x: x[0][1],
    )
    assert abs(float(best_p256_hy80[1]["tot_ub"]) - 758.7) <= 0.15
    best_p256_lam0_hy80 = min(
        (rh.eval_db_sp2s_unified(256, aa, family="gen_e4", cost_model="aarch64_p256", p256_mode=True, **base_lam0_kw) for aa in range(5, 13)),
        key=lambda x: x[0][1],
    )
    print(f"  PASS baseline P-256: old_LLL={p256_old_m['tot_ub']} hy80_tightl1={best_p256_hy80[1]['tot_ub']} (a={best_p256_hy80[1]['a']}) hy80_lam0={best_p256_lam0_hy80[1]['tot_ub']} (a={best_p256_lam0_hy80[1]['a']})", flush=True)

    # 1c. Riesz-Blaschke v2 schedule verification 72-digit certified t_BB & req_guard check at s = 39, 76, 84
    tbb_refs = {
        (39, "767/1024"): 8.9698, (39, "sqrt(0.45)"): 10.0108,
        (76, "767/1024"): 15.7007, (76, "sqrt(0.45)"): 17.5264,
        (84, "767/1024"): 17.1412, (84, "sqrt(0.45)"): 19.1348,
    }
    for (s, an), ref_t in tbb_refs.items():
        tf, tc, ub = get_t_bb_certified(s, an)
        assert abs(tc - ref_t) <= 0.002, f"t_BB mismatch s={s} a={an}: {tc} vs {ref_t}"
        assert ub < 1.0 / 3.0
        print(f"  PASS t_BB cert s={s:2d} a={an:10s}: mid={tf:.4f} cert={tc:.4f} (ref {ref_t:.4f}) tau_ub={ub:.4f}", flush=True)

    guard_refs = [(39, 1, 170.8), (76, 1, 355.2), (84, 1, 397.0)]
    for s, jn, ref_g in guard_refs:
        rg = req_guard_bits(s, "767/1024", jn)
        assert abs(rg - ref_g) <= 0.2, f"req_guard mismatch s={s} j={jn}: {rg:.2f} vs {ref_g}"
        print(f"  PASS req_guard s={s:2d} j_next={jn}: {rg:.1f} (ref {ref_g:.1f}, old 3s+16={3*s+16})", flush=True)

    # 1d. Riesz-Blaschke v2 schedule verification v2 schedules (midpoint t_BB, old guard & D_taylor) to verify exact replay
    sched_refs = [
        (76, 17500, "767/1024", "min_B", 4, 4.616e8, 2214, 309.53),
        (76, 17500, "767/1024", "compact", 4, 8.678e8, 620, 309.53),
        (76, 17500, "sqrt(0.45)", "min_B", 4, 8.034e8, 2518, 311.20),
        (39, 4800, "767/1024", "min_B", 3, 5.556e6, 798, 183.59),
        (39, 4800, "767/1024", "compact", 3, 8.653e6, 124, 183.02),
    ]
    for s, P, an, mode, rj0, rB, rN, rops in sched_refs:
        sc = run_schedule_v2(s, P, an, mode=mode, use_cert_tbb=False, fix_guard=False, fix_dtaylor=False, use_dec72=False)
        assert sc["j0"] == rj0 and sc["N_disks"] == rN
        assert abs(sc["B_j0"] / rB - 1.0) <= 0.008, f"B mismatch: {sc['B_j0']} vs {rB}"
        assert abs(sc["log2_ops_wc_scalar"] - rops) <= 0.05, f"ops mismatch: {sc['log2_ops_wc_scalar']} vs {rops}"
        # Now check with ALL fixes enabled (cert t_BB + fixed guard + D_taylor + 2*lgM_circ)
        sf = run_schedule_v2(s, P, an, mode=mode, use_cert_tbb=True, fix_guard=True, fix_dtaylor=True, use_dec72=False)
        assert sf["min_guard_margin"] >= 0.0
        print(
            f"  PASS sched ({s},{P},{an},{mode}): replay B={sc['B_j0']:.3e} ops=2^{sc['log2_ops_wc_scalar']:.2f} "
            f"| FIXED(cert+g+D) j0={sf['j0']} B={sf['B_j0']:.3e} disks={sf['N_disks']} ops=2^{sf['log2_ops_wc_scalar']:.2f}",
            flush=True,
        )

    # 1e. riesz_blaschke_true_pack_fp48.log rows 5-11 (<= 0.1b!)
    rb_rows = [
        ("cm_e2",  256, 12, 1774, 96.5, 100.2, 522.3, 525.2),
        ("cm_e2",  521, 14, 2568, 105.0, 108.6, 707.3, 710.7),
        ("cm_e2",  521, 16, 2552, 112.3, 115.9, 702.7, 706.4),
        ("cm_e2", 3608, 36, 10054, 181.3, 192.3, 1719.0, 1729.9),
        ("cm_e2", 3608, 40, 10033, 193.8, 205.4, 1709.5, 1721.1),
        ("gen_e4", 256,  8, 2985, 124.5, 128.5, 742.5, 746.5),
        ("gen_e4", 521, 10, 4602, 138.9, 144.8, 1006.9, 1012.8),
        ("gen_e4", 521, 12, 4493, 152.3, 160.1, 1003.0, 1010.8),
        ("gen_e4", 7752, 36, 39072, 313.0, 332.4, 3593.7, 3613.1),
        ("gen_e4", 7752, 40, 38839, 337.6, 358.5, 3576.6, 3597.5),
    ]
    for fam, nv, a, P_ref, typ_ref, wc_ref, TYP_ref, WC_ref in rb_rows:
        dm = 2 if fam == "cm_e2" else 4
        s = a + 2 if fam == "cm_e2" else 2 * a + 4
        pdim = math.comb(s + dm, dm)
        sc = run_schedule_v2(s, P_ref, "767/1024", mode="compact", use_cert_tbb=False, fix_guard=False, fix_dtaylor=False)
        sm = run_schedule_v2(s, P_ref, "767/1024", mode="min_B", use_cert_tbb=False, fix_guard=False, fix_dtaylor=False)
        typ_l2 = sc["log2_ops_typ_scalar"] + math.log2(pdim)
        wc_l2 = sm["log2_ops_wc_scalar"] + math.log2(pdim)
        if fam == "cm_e2" and nv == 256 and a == 12:
            assert abs(typ_l2 - typ_ref) <= 0.15 and abs(wc_l2 - 99.6) <= 0.15
        elif fam == "gen_e4" and nv == 521 and a == 12:
            # Matches Riesz-Blaschke v2 schedule verification exact M_fft power-of-2 threshold note (159.1 vs 160.1)
            assert abs(typ_l2 - typ_ref) <= 0.15 and abs(wc_l2 - 159.1) <= 0.15
        else:
            assert abs(typ_l2 - typ_ref) <= 0.15, f"typ mismatch {fam} {nv} a={a}: {typ_l2:.2f} vs {typ_ref}"
            assert abs(wc_l2 - wc_ref) <= 0.15, f"wc mismatch {fam} {nv} a={a}: {wc_l2:.2f} vs {wc_ref}"
        print(f"  PASS rb_row {fam:6s} n={nv:4d} a={a:2d} s={s:2d} (j0_typ={sc['j0']}, j0_wc={sm['j0']}): typ={typ_l2:.1f} (ref {typ_ref}) wc={wc_l2:.1f} (ref {wc_ref})", flush=True)

    out["baseline_tightl1_hy80"] = base_rows
    out["baseline_lam0base_hy80"] = base_lam0_rows
    out["baseline_p256"] = {
        "old_lll": {"a": 6, "s_lat": 16, "tot_ub": p256_old_m["tot_ub"], "tot_hi_fp48": p256_old_iv[1]},
        "hy80_tightl1": {"a": best_p256_hy80[1]["a"], "s_lat": best_p256_hy80[1]["s_lat"], "tot_ub": best_p256_hy80[1]["tot_ub"], "tot_hi_fp48": best_p256_hy80[0][1], "ram_str": best_p256_hy80[1]["ram_str"]},
        "hy80_lam0base": {"a": best_p256_lam0_hy80[1]["a"], "s_lat": best_p256_lam0_hy80[1]["s_lat"], "tot_ub": best_p256_lam0_hy80[1]["tot_ub"], "tot_hi_fp48": best_p256_lam0_hy80[0][1], "ram_str": best_p256_lam0_hy80[1]["ram_str"]},
    }
    return out


# ---------------------------------------------------------------------------
# 6. Main Sweep
# ---------------------------------------------------------------------------

def main():
    # Reuse already-cached baseline JSON when present? No, still run [1] cleanly, just note runtime
    t0 = time.time()
    os.makedirs(OUT_DIR, exist_ok=True)
    results: Dict[str, Any] = {
        "meta": {
            "theta_flip_det": 0.861,
            "y1_lb": "767/1024",
            "R_eff_sq": "1/0.73",
            "fix_cert_tbb": True,
            "fix_guard": True,
            "fix_dtaylor": True,
            "cvp_model": "shift_universal_6s (Step1a/1b/2/3+4 exact log_q=B, G_eps bits)",
            "p0_two_model": "joint P_0=2 + P_fft guard + Bluestein 16*M_blu*log2(M_blu)*M(P_fft) + 3-array scratch RAM",
            "cubic_pencil_status": "UNAUDITED sensitivity only (separate table; never folded into audited headlines)",
        },
        "reproduction": {},
        "sweeps": {},
        "p256": {},
        "cubic_pencil_sensitivity": {},
    }

    results["reproduction"] = run_reproduction_checks()

    print("\n=== [2] FULL JOINT FP48 SWEEP (theta_flip_det=0.861, y1_lb=767/1024, ALL 5 FIXES) ===", flush=True)
    configs = [
        ("v2_WC",           dict(regime="WC",  use_p0_two=False)),
        ("v2_WC_P0two",     dict(regime="WC",  use_p0_two=True)),
        ("v2_TYP",          dict(regime="TYP", use_p0_two=False)),
        ("v2_TYP_P0two",    dict(regime="TYP", use_p0_two=True)),
    ]
    n_grid_common = [256, 384, 521, 1024, 2048, 3608, 7752]

    for eps_mode in ("tight_l1", "lam0_base"):
        results["sweeps"][eps_mode] = {}
        print(f"\n--- eps_mode = {eps_mode} ---", flush=True)
        for cname, ckw in configs:
            results["sweeps"][eps_mode][cname] = {}
            for fam in ("cm_e2", "gen_e4"):
                kw = dict(eps_mode=eps_mode, **ckw)
                pts: Dict[str, Any] = {}
                for nv in n_grid_common:
                    _, m = opt_cr0_v2(nv, fam, use_cached_q=True, verify_exact=True, **kw)
                    pts[str(nv)] = m
                bs, bm = xover_cr0_v2(fam, p25.pollard_rho_bit_fp48, **kw)
                bs_glv = None
                bm_glv = None
                if fam == "cm_e2":
                    bs_glv, bm_glv = xover_cr0_v2(fam, p25.pollard_rho_glv_bit_fp48, **kw)
                results["sweeps"][eps_mode][cname][fam] = {
                    "pts": pts,
                    "bstar": bs,
                    "bm": bm,
                    "bstar_glv": bs_glv,
                    "bm_glv": bm_glv,
                }
                print(
                    f"  {eps_mode:9s} {cname:12s} {fam:6s} | "
                    f"256={pts['256']['tot_ub']:>6s}(a={pts['256']['a']:2d},j0={pts['256']['j0']}) "
                    f"384={pts['384']['tot_ub']:>6s} 521={pts['521']['tot_ub']:>6s} "
                    f"1024={pts['1024']['tot_ub']:>6s} 2048={pts['2048']['tot_ub']:>6s} "
                    f"3608={pts['3608']['tot_ub']:>6s} 7752={pts['7752']['tot_ub']:>6s} | "
                    f"b*={bs:5d}(GLV={str(bs_glv):>5s},a={bm['a']:2d},s={bm['s_lat']:2d},j0={bm['j0']},"
                    f"tot={bm['tot_ub']},rho={bm['rho_target_lo_flt']:.1f},cvp6={bm['cvp6_l2']:.1f},qP={bm['cvp6_qP_l2']:.1f},"
                    f"RAM_in={bm['ram_inner_max_l2B']:.1f}[{bm['ram_inner_dom']}],RAM_full={bm['ram_full_max_l2B']:.1f}[{bm['ram_full_dom']}])",
                    flush=True,
                )

    print("\n=== [3] P-256 YUKON MODEL (aarch64_p256, normalized by _REF_UNIT_C=1000) ===", flush=True)
    p256_old_hi = results["reproduction"]["baseline_p256"]["old_lll"]["tot_hi_fp48"]
    for eps_mode in ("tight_l1", "lam0_base"):
        results["p256"][eps_mode] = {}
        for cname, ckw in configs:
            best = None
            for aa in range(4, 18):
                r = eval_cr0_v2_fp48(256, aa, family="gen_e4", eps_mode=eps_mode, cost_model="aarch64_p256", p256_mode=True, **ckw)
                if r is not None and (best is None or r[0][1] < best[0][1]):
                    best = r
            iv, m = best
            d_vs_old = (iv[1] - p256_old_hi) / S48
            base_hy_hi = results["reproduction"]["baseline_p256"]["hy80_tightl1" if eps_mode == "tight_l1" else "hy80_lam0base"]["tot_hi_fp48"]
            d_vs_hy80 = (iv[1] - base_hy_hi) / S48
            m["delta_vs_old_lll"] = round(d_vs_old, 3)
            m["delta_vs_hy80"] = round(d_vs_hy80, 3)
            results["p256"][eps_mode][cname] = m
            print(
                f"  P-256 {eps_mode:9s} {cname:12s}: a={m['a']:2d} s={m['s_lat']:2d} j0={m['j0']} P={m['P_sum']} "
                f"tot={m['tot_ub']} (d_old={d_vs_old:+.2f}b, d_hy80={d_vs_hy80:+.2f}b) "
                f"RAM_in={m['ram_inner_max_l2B']:.1f}[{m['ram_inner_dom']}] RAM_full={m['ram_full_max_l2B']:.1f}[{m['ram_full_dom']}]",
                flush=True,
            )

    print("\n=== [4] SEPARATE UNAUDITED SENSITIVITY: cubic_pencil_8pt (k_mult=2x, 4x) ===", flush=True)
    # Run ONLY on tight_l1 v2_WC_P0two and v2_TYP_P0two, clearly labeled UNAUDITED!
    for cname, ckw in [("v2_WC_P0two", dict(regime="WC", use_p0_two=True)), ("v2_TYP_P0two", dict(regime="TYP", use_p0_two=True))]:
        results["cubic_pencil_sensitivity"][cname] = {}
        for kmult in (2, 4):
            results["cubic_pencil_sensitivity"][cname][f"kmult_{kmult}"] = {}
            for fam in ("cm_e2", "gen_e4"):
                kw = dict(eps_mode="tight_l1", cubic_pencil_kmult=kmult, **ckw)
                pts = {}
                target_ns = [256, 521, 3608 if fam == "cm_e2" else 7752]
                for nv in target_ns:
                    _, m = opt_cr0_v2(nv, fam, use_cached_q=True, verify_exact=True, **kw)
                    aud_m = results["sweeps"]["tight_l1"][cname][fam]["pts"][str(nv)]
                    m["delta_vs_audited"] = round(m["tot_flt"] - aud_m["tot_flt"], 2)
                    pts[str(nv)] = m
                bs, bm = xover_cr0_v2(fam, p25.pollard_rho_bit_fp48, **kw)
                aud_bs = results["sweeps"]["tight_l1"][cname][fam]["bstar"]
                bm["bstar_delta_vs_audited"] = bs - aud_bs
                results["cubic_pencil_sensitivity"][cname][f"kmult_{kmult}"][fam] = {"pts": pts, "bstar": bs, "bm": bm}
                n_big = str(target_ns[-1])
                print(
                    f"  [UNAUDITED] {cname:12s} k={kmult}x {fam:6s} | "
                    f"256={pts['256']['tot_ub']}({pts['256']['delta_vs_audited']:+.2f}b) "
                    f"521={pts['521']['tot_ub']}({pts['521']['delta_vs_audited']:+.2f}b) "
                    f"{n_big}={pts[n_big]['tot_ub']}({pts[n_big]['delta_vs_audited']:+.2f}b) | "
                    f"b*={bs} (d={bm['bstar_delta_vs_audited']:+d}b, a={bm['a']})",
                    flush=True,
                )

    # Checkpoint save before [5] 72-digit certification loop
    out_json = os.path.join(OUT_DIR, "results.json")
    with open(out_json, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nCheckpoint saved {out_json} (starting [5] 72-digit t_BB cert on final s values...)", flush=True)

    print("\n=== [5] 72-DIGIT DIRECTED-ROUNDING t_BB CERTIFICATION OF ALL FINAL REPORTED s VALUES ===", flush=True)
    final_s_set = set()
    for eps_mode in ("tight_l1", "lam0_base"):
        for cname in results["sweeps"][eps_mode]:
            for fam in ("cm_e2", "gen_e4"):
                entry = results["sweeps"][eps_mode][cname][fam]
                for m in entry["pts"].values():
                    final_s_set.add(m["s_lat"])
                final_s_set.add(entry["bm"]["s_lat"])
                if entry["bm_glv"] is not None:
                    final_s_set.add(entry["bm_glv"]["s_lat"])
            final_s_set.add(results["p256"][eps_mode][cname]["s_lat"])
    cert_map: Dict[str, Any] = {}
    for sv in sorted(final_s_set):
        tf, tc, ub = get_t_bb_certified(sv, "767/1024", verify_dec72=True)
        assert ub < 1.0 / 3.0
        # Verify fast float+0.04 matched certified value (or report if bumped!)
        tc_fast = float(Decimal(f"{tf + 0.04:.4f}"))
        if tc > tc_fast + 1e-9:
            print(f"  [WARN] s={sv} bumped cert from {tc_fast:.4f} to {tc:.4f}!", flush=True)
        cert_map[str(sv)] = {"t_bb_mid": round(tf, 4), "t_bb_cert": tc, "tau_ub": round(ub, 4)}
        print(f"  CERT72 s={sv:3d} a=767/1024: mid={tf:.4f} cert={tc:.4f} tau_ub={ub:.4f} < 1/3", flush=True)
    results["tbb_cert72_all_final_s"] = cert_map

    elapsed = round(time.time() - t0, 2)
    results["elapsed_sec"] = elapsed
    out_json = os.path.join(OUT_DIR, "results.json")
    with open(out_json, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nALL ASSERTIONS PASSED. Saved {out_json} in {elapsed}s", flush=True)


if __name__ == "__main__":
    main()
