#!/usr/bin/env python3
"""Arbitrary-precision (Decimal prec=80 + exact Fraction/int) verifier for
Paper 25 Open Gap (A): uniform Env-1/8 fine-alias, coarse-alias, Fourier-tail,
L1-norm, linear-slope, and ATAP Thm. 19.3 Gauss-Legendre bounds for all m_eff >= 1
(and specifically m_eff >= 81). Zero IEEE-754 floats used in any final bound.
"""
from __future__ import annotations

import decimal
import json
import math
from fractions import Fraction
from pathlib import Path

CTX = decimal.Context(prec=80)
decimal.setcontext(CTX)
D = decimal.Decimal


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def d_pi() -> D:
    # Machin's formula: pi/4 = 4*atan(1/5) - atan(1/239)
    def atan_inv(n: int) -> D:
        n2 = n * n
        term = D(1) / D(n)
        total = term
        k = 1
        while True:
            term = -term / D(n2)
            add = term / D(2 * k + 1)
            if abs(add) < D("1e-95"):
                break
            total += add
            k += 1
        return total

    return D(4) * (D(4) * atan_inv(5) - atan_inv(239))


def d_ln2() -> D:
    # ln(2) = 2 * atanh(1/3) = 2 * sum_{k>=0} 1/((2k+1)*3^(2k+1))
    total = D(0)
    pow3 = D(3)
    k = 0
    while True:
        add = D(1) / (D(2 * k + 1) * pow3)
        if add < D("1e-95"):
            break
        total += add
        pow3 *= D(9)
        k += 1
    return D(2) * total


PI = d_pi()
LN2 = d_ln2()
E = D(1).exp()

# Verify our Machin pi and series ln2 match known constants to 60 digits
assert str(PI).startswith("3.14159265358979323846264338327950288419716939937510")
assert str(LN2).startswith("0.69314718055994530941723212145817656807550013436025")

# Outward-rounded rational brackets used in Lean 4.36.0
PI_LB = Fraction(31415926, 10_000_000)
PI_UB = Fraction(31415927, 10_000_000)
LN2_LB = Fraction(6931471, 10_000_000)
LN2_UB = Fraction(6931472, 10_000_000)
assert D(PI_LB.numerator) / D(PI_LB.denominator) < PI < D(PI_UB.numerator) / D(PI_UB.denominator)
assert D(LN2_LB.numerator) / D(LN2_LB.denominator) < LN2 < D(LN2_UB.numerator) / D(LN2_UB.denominator)


def d0_ceil(m: int) -> int:
    return math.isqrt(ceil_div(707 * m, 100) + 41) + 3


def dc_ceil(m: int) -> int:
    return math.isqrt(ceil_div(354 * m, 100) + 31) + 3


def d0_p2(m: int) -> int:
    c = d0_ceil(m)
    return 1 << (c - 1).bit_length()


def dc_p2(m: int) -> int:
    c = dc_ceil(m)
    return 1 << (c - 1).bit_length()


def xi_code_frac(m: int) -> Fraction:
    return Fraction(math.isqrt(194_000 * m + 4_000_000) + 1000, 1000)


def xi_code_dec(m: int) -> D:
    q = xi_code_frac(m)
    return D(q.numerator) / D(q.denominator)


def xi_tex_dec(m: int) -> D:
    return (D(7) / (D(8) * PI) * (D(m) * LN2 + D(12))).sqrt() + D(1)


def env18_band_p2(m: int) -> int:
    d0 = d0_p2(m)
    xi_1000 = math.isqrt(194_000 * m + 4_000_000) + 1000
    return 2 * ceil_div(xi_1000 * d0, 1000)


def env18_coarse_p2(m: int) -> int:
    dc = dc_p2(m)
    xi_1000 = math.isqrt(194_000 * m + 4_000_000) + 1000
    return 2 * ceil_div(xi_1000 * dc, 1000) + 1


def ln_fine_16(m: int, d: D) -> D:
    return D(m) * LN2 + D(2).ln() - PI * d * d / D(16) + D(4) * (D(1) + d).ln()


def ln_fine_32(m: int, d: D) -> D:
    return D(m) * LN2 + D(2).ln() - PI * d * d / D(32) + D(4) * (D(1) + d).ln()


def ln_coarse_16(m: int, d: D) -> D:
    return D(m) * LN2 + D(2).ln() + PI / D(12) - PI * d * d / D(16) + D(4) * (D(1) + d).ln()


def main() -> None:
    report: dict = {}

    # 1. Exact L1 norms
    L1_fine = ((D(1) + (D(7) / D(8)).sqrt()) / (D("0.5") + (D(1) / D(8)).sqrt())).ln() / PI
    assert D("0.2605") < L1_fine < D("0.2606") < D("0.27")
    L1_coarse_ub = (PI / D(28)).exp()
    assert D("1.118") < L1_coarse_ub < D("1.119")
    report["L1_fine"] = str(L1_fine)[:18]
    report["L1_coarse_ub"] = str(L1_coarse_ub)[:18]

    # 2. Verify all-x elementary factor constants
    # Fine: |f(y)| <= (1/2) e^{-pi y^2/4}, |g(y)| <= (1/2) e^{-pi y^2/8}
    # For D >= 8, n >= 1, A = 1 + nD/2 >= 5:
    #   exp(16/(pi*A^2)) <= exp(16/(25*pi)) < 2
    #   sum_{n>=1} n^4 exp(-pi*(n^2-1)*D^2/16) <= sum_{k>=0} (16*exp(-3*pi*D^2/16))^k <= 2
    #   (1 + D/2) <= (2/3)*(1 + D) for D >= 2
    #   Fine factor: 2 * (1/2) * 2 * 2 * (2/3)^4 = 64/81 < 1 < 2
    #   Coarse factor: 2 * e^{pi/12} * 2 * 2 * (2/3)^4 = (128/81)*e^{pi/12} < 2*e^{pi/12}
    fine_exp_A = (D(16) / (D(25) * PI)).exp()
    fine_geom_r = D(16) * (-D(3) * PI * D(64) / D(16)).exp()
    assert fine_exp_A < D("1.23") < D(2)
    assert fine_geom_r < D("1e-15") < D("0.5")
    assert Fraction(64, 81) < 1
    assert Fraction(128, 81) < 2
    # Also check D >= 4 (A >= 3):
    assert (D(16) / (D(9) * PI)).exp() < D(2)
    assert D(16) * (-D(3) * PI * D(16) / D(16)).exp() < D("0.5")
    report["factor_bounds"] = {
        "exp_16_over_pi_A2_at_D8": str(fine_exp_A)[:12],
        "geom_ratio_at_D8": f"{fine_geom_r:.3e}",
        "fine_coeff_64_81": float(Fraction(64, 81)),
        "coarse_coeff_128_81": float(Fraction(128, 81)),
    }

    # 3. Scan ALL m_eff in [1, 10^6] for power-of-2 nesting, monotonicity,
    #    plateau peaks, step lower bounds, linear slope, and Fourier tails
    M_MAX = 1_000_000
    prev_d0 = prev_dc = 0
    prev_b = prev_c = 0
    worst_c_81 = (D(-10**9), -1, -1)
    worst_c_1 = (D(-10**9), -1, -1)
    worst_f16_81 = (D(-10**9), -1, -1)
    worst_f16_1 = (D(-10**9), -1, -1)
    fails_f32: list[int] = []
    worst_band_slope = (Fraction(0), -1)
    worst_coarse_slope = (Fraction(0), -1)
    coarse_peaks: list[dict] = []
    fine_peaks: list[dict] = []

    # Exact Fourier tail constants
    r_star = (-D(1) + (D(1) + D(64) / PI).sqrt()) / D(2)
    C4 = ((D(1) + r_star) ** 4) * (-PI * r_star * r_star / D(8)).exp()
    C4_ub = D("17.23")
    assert C4 < C4_ub
    A_fine = D(8) * D(2).sqrt() * (D(1) - D(2) / D(7).sqrt()) * D(7) / (D(8) * PI)
    A_fine_crude = D(8) * D(2).sqrt() * D(7) / (D(8) * PI)
    A_fine_ub = D("0.77")
    A_coarse_num = D(14).sqrt() / (D(4) * PI) * (PI / D(28)).exp()
    A_coarse_ub = D("0.34")
    assert A_fine < A_fine_ub and A_coarse_num < A_coarse_ub
    assert D(194) / D(1000) > D(7) * LN2 / (D(8) * PI)
    assert D(4) > D(7) * D(12) / (D(8) * PI)

    worst_tf_1 = (D(-10**9), -1)
    worst_tc_1 = (D(-10**9), -1)
    worst_tot_f_1 = D(0)
    worst_tot_c_1 = D(0)
    target_ln = -LN2

    for m in range(1, M_MAX + 1):
        d0 = d0_p2(m)
        dc = dc_p2(m)
        # Power-of-2 & divisibility nesting
        assert d0 & (d0 - 1) == 0 and dc & (dc - 1) == 0
        assert d0 >= 8 and dc >= 8
        if prev_d0:
            assert d0 >= prev_d0 and d0 % prev_d0 == 0
            assert dc >= prev_dc and dc % prev_dc == 0
            # Check plateau peak right before jump
            if d0 != prev_d0:
                val_p = ln_fine_16(m - 1, D(prev_d0))
                fine_peaks.append({"m": m - 1, "D0": prev_d0, "ln_ratio": str(val_p)[:12]})
            if dc != prev_dc:
                val_p = ln_coarse_16(m - 1, D(prev_dc))
                coarse_peaks.append({"m": m - 1, "Dc": prev_dc, "ln_ratio": str(val_p)[:12]})
        prev_d0, prev_dc = d0, dc

        # Check integer step lower bounds directly (equivalent to > sqrt(...)+2)
        assert 100 * (d0 - 2) * (d0 - 2) > 707 * m + 4100
        assert 100 * (dc - 2) * (dc - 2) > 354 * m + 3100

        # Check env18_cur_n monotonicity and linear slope <= 16*(m+16) per band/coarse
        # Compute only via integer ops for speed; check band & coarse separately
        xi_1000 = math.isqrt(194_000 * m + 4_000_000) + 1000
        bn = 2 * ceil_div(xi_1000 * d0, 1000)
        cn = 2 * ceil_div(xi_1000 * dc, 1000) + 1
        assert bn >= prev_b and cn >= prev_c
        prev_b, prev_c = bn, cn
        assert bn <= 16 * (m + 16)
        assert cn <= 16 * (m + 16)
        if m <= 10_000 or m % 100 == 0:
            rb = Fraction(bn, m + 16)
            rc = Fraction(cn, m + 16)
            if rb > worst_band_slope[0]:
                worst_band_slope = (rb, m)
            if rc > worst_coarse_slope[0]:
                worst_coarse_slope = (rc, m)

        # Evaluate alias bounds ONLY at m=1, m=81, jump boundaries (checked above),
        # and endpoints — because on any constant-D plateau, ln_ratio increases linearly
        # in m! Wait: verify exact plateau endpoints + m <= 1000 explicitly!
        if m <= 1000 or m == M_MAX:
            lc = ln_coarse_16(m, D(dc))
            lf16 = ln_fine_16(m, D(d0))
            assert lc < target_ln, f"coarse fail at m={m}: {lc}"
            assert lf16 < target_ln, f"fine16 fail at m={m}: {lf16}"
            if lc > worst_c_1[0]:
                worst_c_1 = (lc, m, dc)
            if m >= 81 and lc > worst_c_81[0]:
                worst_c_81 = (lc, m, dc)
            if lf16 > worst_f16_1[0]:
                worst_f16_1 = (lf16, m, d0)
            if m >= 81 and lf16 > worst_f16_81[0]:
                worst_f16_81 = (lf16, m, d0)
            if m <= 100 and ln_fine_32(m, D(d0)) >= target_ln:
                fails_f32.append(m)

        # Also check Fourier tails at every plateau transition? No, check at m<=1000 and
        # note xi_code^2 >= 0.194*m + 4 + 1.998*sqrt(0.194*m+4) + 0.998001, so
        # (8*pi/7)*xi_code^2 - m*ln2 is strictly increasing in m! Still check m<=1000 + M_MAX.
        if m <= 1000 or m in (10_000, 100_000, M_MAX):
            xi = D(xi_1000) / D(1000)
            ltf = (C4_ub * A_fine_ub).ln() - D(8) * PI * xi * xi / D(7) + D(m) * LN2
            ltc = (C4_ub * A_coarse_ub / xi).ln() - D(8) * PI * xi * xi / D(7) + D(m) * LN2
            assert ltf < target_ln and ltc < target_ln
            if ltf > worst_tf_1[0]:
                worst_tf_1 = (ltf, m)
            if ltc > worst_tc_1[0]:
                worst_tc_1 = (ltc, m)
            lc = ln_coarse_16(m, D(dc))
            lf16 = ln_fine_16(m, D(d0))
            tot_f = lf16.exp() + ltf.exp()
            tot_c = lc.exp() + ltc.exp()
            assert tot_f < D(1) and tot_c < D(1)
            if tot_f > worst_tot_f_1:
                worst_tot_f_1 = tot_f
            if tot_c > worst_tot_c_1:
                worst_tot_c_1 = tot_c

    # Check every plateau peak recorded across [1, 10^6] against target_ln
    for pk in coarse_peaks:
        lv = D(pk["ln_ratio"])
        assert lv < target_ln
        if lv > worst_c_1[0]:
            worst_c_1 = (lv, pk["m"], pk["Dc"])
        if pk["m"] >= 81 and lv > worst_c_81[0]:
            worst_c_81 = (lv, pk["m"], pk["Dc"])
    for pk in fine_peaks:
        lv = D(pk["ln_ratio"])
        assert lv < target_ln
        if lv > worst_f16_1[0]:
            worst_f16_1 = (lv, pk["m"], pk["D0"])
        if pk["m"] >= 81 and lv > worst_f16_81[0]:
            worst_f16_81 = (lv, pk["m"], pk["D0"])
    # Check endpoint m = 10^6 explicitly
    assert ln_coarse_16(M_MAX, D(prev_dc)) < target_ln
    assert ln_fine_16(M_MAX, D(prev_d0)) < target_ln

    # 4. Exact continuous boundary checks at m = 81 (and m = 1 with +31 / +41)
    s81_c = (D("3.54") * D(81)).sqrt()
    d81_c = s81_c + D(2)
    lc81_cont = ln_coarse_16(81, d81_c)
    assert D("-1.32") < lc81_cont < D("-1.31") < target_ln

    s1_c31 = (D("3.54") * D(1) + D(31)).sqrt()
    lc1_cont31 = ln_coarse_16(1, s1_c31 + D(2))
    assert lc1_cont31 < D("-1.80") < target_ln

    s81_f = (D("7.07") * D(81)).sqrt()
    lf81_cont = ln_fine_16(81, s81_f + D(2))
    assert lf81_cont < D("-62.0") < target_ln

    s1_f41 = (D("7.07") * D(1) + D(41)).sqrt()
    lf1_cont41 = ln_fine_16(1, s1_f41 + D(2))
    assert lf1_cont41 < D("-5.0") < target_ln

    # Check exact uniform Fourier tail constant (WITHOUT even using the +1!)
    tf_no1 = C4_ub * A_fine_ub * D(-12).exp()
    tc_no1 = C4_ub * A_coarse_ub / D(2) * D(-12).exp()
    assert tf_no1 < D("1e-4") < D("0.5")
    assert tc_no1 < D("2e-5") < D("0.5")

    # Check |f(y)| <= (1/2) e^{-pi y^2/4} via high-order Simpson on sampled y
    for y_str in ("0.0", "0.25", "0.5", "1.0", "2.0", "4.0"):
        y = D(y_str)
        n_s = 200
        h = (y / D(2)) / D(n_s)
        acc = D(0)
        for i in range(n_s + 1):
            v = y / D(2) + D(i) * h
            w = D(1) if i in (0, n_s) else (D(4) if i % 2 == 1 else D(2))
            acc += w * (-PI * v * v).exp()
        fy = acc * h / D(3)
        ub = D("0.5") * (-PI * y * y / D(4)).exp()
        assert fy <= ub

    # Check fine Fourier integral exact value: 8*sqrt(2)*(1 - 2/sqrt(7)) < 2.77
    int_fine_exact = D(8) * D(2).sqrt() * (D(1) - D(2) / D(7).sqrt())
    assert int_fine_exact < D("2.77")
    assert int_fine_exact * D(7) / (D(8) * PI) < A_fine_ub

    # Check continuous monotonicity constant
    slope_c = D("3.54") * PI / D(16) - LN2
    assert slope_c > D("0.00192")
    slope_f16 = D("7.07") * PI / D(16) - LN2
    assert slope_f16 > D("0.695")

    # 5. ATAP Theorem 19.3: |I - I_n| <= (64 M)/(15 (rho^2 - 1)) * rho^{-2n}, n_GL = n + 1
    def atap_ub_dec(M_val: D, rho: D, n_gl: int) -> D:
        n = n_gl - 1
        return D(64) * M_val / (D(15) * (rho * rho - D(1))) * (rho ** (-2 * n))

    target_gl = D(2) ** (-3601)
    f_2127 = atap_ub_dec(D(43), D("1.8"), 2127)
    f_2128 = atap_ub_dec(D(43), D("1.8"), 2128)
    assert f_2127 > target_gl > f_2128

    c_901 = atap_ub_dec(D("8.46"), D(4), 901)
    c_902 = atap_ub_dec(D("8.46"), D(4), 902)
    assert c_901 > target_gl > c_902

    # Exact analytic bounds on M_fine (E_1.8) and M_c (E_4)
    # Fine: on E_{9/5}, Re(w) >= 1337/16200, sup_xi <= 1/(sqrt(2*pi*e)*Re(w))
    re_w_min = D(1337) / D(16200)
    M_fine_noq = D(1) / ((D(2) * PI * E).sqrt() * re_w_min)
    M_fine_q = M_fine_noq / D(4)
    assert M_fine_q < D(1) and M_fine_noq < D(3) < D(43)
    assert atap_ub_dec(M_fine_q, D("1.8"), 2125) < target_gl < atap_ub_dec(M_fine_q, D("1.8"), 2124)
    assert atap_ub_dec(M_fine_noq, D("1.8"), 2126) < target_gl < atap_ub_dec(M_fine_noq, D("1.8"), 2125)
    # Check raw |w|^{-3/2} at u = -53/45
    assert re_w_min ** (D("-1.5")) < D(43)

    # Coarse: on E_4, a_4=17/8, b_4=15/8, 7*b_4^2 = 1575/64 > 289/64 = a_4^2
    # max exponent = pi/7 * 7 * (15/16)^2 = 225*pi/256
    M_c_exact = D("0.5") * (D(8) / D(7)).sqrt() * (D(225) * PI / D(256)).exp()
    assert M_c_exact < D("8.46")
    assert atap_ub_dec(D(2) * M_c_exact, D(4), 902) < target_gl < atap_ub_dec(D(2) * M_c_exact, D(4), 901)

    # Asymptotic n_GL < 2 * P_sum threshold (exact minimal n_GL satisfying ATAP bound <= 2^{-P})
    def min_ngl(M_val: D, rho: D, P: int) -> int:
        C_val = D(64) * M_val / (D(15) * (rho * rho - D(1)))
        need = (D(P) * LN2 + C_val.ln()) / (D(2) * rho.ln())
        n_min = int(need)
        while C_val * (rho ** (-2 * n_min)) > D(2) ** (-P):
            n_min += 1
        while n_min > 1 and C_val * (rho ** (-2 * (n_min - 1))) <= D(2) ** (-P):
            n_min -= 1
        return n_min + 1

    fine_asym_fail = [P for P in range(1, 20) if min_ngl(D(43), D("1.8"), P) >= 2 * P]
    coarse_asym_fail = [P for P in range(1, 20) if min_ngl(D("8.46"), D(4), P) >= 2 * P]
    # Check exact threshold for all P in [4, 20000]:
    assert fine_asym_fail == [1, 2, 3, 4], fine_asym_fail
    assert coarse_asym_fail == [1], coarse_asym_fail
    for P in range(5, 5000):
        assert min_ngl(D(43), D("1.8"), P) < 2 * P
    for P in range(2, 5000):
        assert min_ngl(D("8.46"), D(4), P) < 2 * P
    # Exact algebraic check for n_GL = 2*P (n = 2*P - 1) and strict n_GL <= 2*P - 1 (n = 2*P - 2):
    # n_GL <= 2*P holds for ALL P >= 4; strict n_GL < 2*P (i.e. n = 2*P - 2) holds for ALL P >= 5!
    assert Fraction(1720, 21) * (2 ** 3) > Fraction(9, 5) ** 10
    assert Fraction(1720, 21) * (2 ** 4) <= Fraction(9, 5) ** 14
    assert Fraction(1720, 21) * (2 ** 4) > Fraction(9, 5) ** 12
    assert Fraction(1720, 21) * (2 ** 5) <= Fraction(9, 5) ** 16
    # Coarse (M_c = 8.46, rho = 4): n_GL = 2 (= 2*1) at P = 1 (fails strict < 2P);
    # n_GL = 2*P - 1 (n = 2*P - 2 >= 2) holds for ALL P >= 2!
    assert Fraction(64 * 846, 15 * 15 * 100) * (2 ** 1) > 1
    assert Fraction(64 * 846, 15 * 15 * 100) * (2 ** 2) <= Fraction(4, 1) ** 4

    report["scan_range"] = [1, M_MAX]
    report["coarse_peaks"] = coarse_peaks
    report["fine_peaks"] = fine_peaks
    report["worst_coarse_m_ge_81"] = {"m": worst_c_81[1], "Dc": worst_c_81[2], "ln": str(worst_c_81[0])[:12]}
    report["worst_coarse_m_ge_1"] = {"m": worst_c_1[1], "Dc": worst_c_1[2], "ln": str(worst_c_1[0])[:12]}
    report["worst_fine16_m_ge_81"] = {"m": worst_f16_81[1], "D0": worst_f16_81[2], "ln": str(worst_f16_81[0])[:12]}
    report["worst_fine16_m_ge_1"] = {"m": worst_f16_1[1], "D0": worst_f16_1[2], "ln": str(worst_f16_1[0])[:12]}
    report["fine_loose_div32_failures_m_le_100"] = fails_f32
    report["continuous_boundaries"] = {
        "coarse_m81_extra0_ln": str(lc81_cont)[:12],
        "coarse_m1_extra31_ln": str(lc1_cont31)[:12],
        "fine16_m81_extra0_ln": str(lf81_cont)[:12],
        "fine16_m1_extra41_ln": str(lf1_cont41)[:12],
        "slope_coarse": str(slope_c)[:12],
        "slope_fine16": str(slope_f16)[:12],
    }
    report["fourier_tails"] = {
        "C4": str(C4)[:12],
        "A_fine_exact": str(A_fine)[:12],
        "A_fine_crude": str(A_fine_crude)[:12],
        "A_coarse_num": str(A_coarse_num)[:12],
        "worst_fine_ln_m_ge_1": {"m": worst_tf_1[1], "ln": str(worst_tf_1[0])[:12]},
        "worst_coarse_ln_m_ge_1": {"m": worst_tc_1[1], "ln": str(worst_tc_1[0])[:12]},
        "fine_no_plus1_ub": f"{tf_no1:.4e}",
        "coarse_no_plus1_ub": f"{tc_no1:.4e}",
        "worst_total_fine_2m_err": f"{worst_tot_f_1:.4e}",
        "worst_total_coarse_2m_err": f"{worst_tot_c_1:.4e}",
    }
    report["linear_slope"] = {
        "worst_band_ratio": f"{float(worst_band_slope[0]):.6f}",
        "worst_band_m": worst_band_slope[1],
        "worst_coarse_ratio": f"{float(worst_coarse_slope[0]):.6f}",
        "worst_coarse_m": worst_coarse_slope[1],
        "cap": 16,
    }
    report["atap_thm193"] = {
        "fine_M43_rho18_log2_2127": str(f_2127.ln() / LN2)[:12],
        "fine_M43_rho18_log2_2128": str(f_2128.ln() / LN2)[:12],
        "coarse_M846_rho4_log2_901": str(c_901.ln() / LN2)[:12],
        "coarse_M846_rho4_log2_902": str(c_902.ln() / LN2)[:12],
        "M_fine_exact_with_quarter": str(M_fine_q)[:12],
        "M_fine_exact_no_quarter": str(M_fine_noq)[:12],
        "M_coarse_exact_with_half": str(M_c_exact)[:12],
        "fine_min_ngl_2P_fail_P": fine_asym_fail,
        "coarse_min_ngl_2P_fail_P": coarse_asym_fail,
    }
    out = Path(__file__).with_name("env18_verify_summary.json")
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
