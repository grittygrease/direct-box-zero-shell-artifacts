#!/usr/bin/env python3
"""Adversarial pure-stdlib verification of Paper 25 DB-Sp2s precision bounds.

Checks across s in {4, 8, 12, 16, 24, 32} (real exact-Fraction Siegel-LLL runs
plus adversarial post-S1 worst-case constructions, plus analytic table through s=256):
  1. Schur-complement preservation under S_1: (y'_1)^* = y_1^*/|w11|^2, (y'_j)^* = y_j^*,
     mu'_{ji} = mu_{ji} (i >= 2), |mu'_{j1}| <= 3/4.
  2. ||(U'_gs)^{-1}||_inf <= 1.5^s - 1/2, ||(U'_gs)^{-1}||_1 <= (7/9)*1.5^s,
     ||(U'_gs)^{-1}||_2 <= (sqrt(7)/3)*1.5^s (exact tightness at U_bad).
  3. ||U_t||_2^2 <= (7/72)*(s^2+7s)*1.5^{2s}*2^{M_y+m_y} (NO 1.75 factor!).
  4. ||U_t^{-1}||_2^2 <= ((2s^2+19s-5)/16)*1.5^{2(s-1)}*2^{M_y+m_y}.
  5. ||Re(Omega')||_2 <= ((s+3)/8)*2^{m_y} + (9/8)*s <= ((s+3)/8)*2^{m_y} + 1.5*s.
  6. ||S_{sh,t}||_2 <= ||U_t||_2^2 * B_Re(s, m_y) + s/2.
  7. Symplectic energy identity Y_t^{-1} = [C_t, -D_t] H(Omega_0) [C_t, -D_t]^T,
     ||C_t||_2, ||D_t||_2, ||J_{Omega,t}||_2, ||J_{Omega,t}^{-1}||_2, kappa_2(J_{Omega,t}).
  8. Exact S_1 finite-difference Lipschitz bound 4(s+3)*2^{2 m_y}.
  9. Adversarial 3-vector cancellation achieving ||U_t||_2 = Omega(2^{m_y}) = Omega(2^{(M_y+m_y)/2}).
 10. Crossing / comparison table of g_step vs tight bounds vs crude (1.5*1.75)^{2s} bound
     for s in {4, 8, 12, 16, 24, 32, 64, 128, 256}.
"""
from __future__ import annotations

import json
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
from typing import List, Tuple

getcontext().prec = 100

FracMat = List[List[Fraction]]
DecMat = List[List[Decimal]]


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def f_eye(s: int) -> FracMat:
    return [[Fraction(1 if i == j else 0) for j in range(s)] for i in range(s)]


def f_T(A: FracMat) -> FracMat:
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def f_mm(A: FracMat, B: FracMat) -> FracMat:
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][r] * B[r][j] for r in range(k)) for j in range(n)] for i in range(m)]


def f_sym_round(x: Fraction) -> int:
    """Nearest integer, ties away from zero or standard round."""
    # Python round(Fraction) is round-half-to-even; always |x - round(x)| <= 1/2.
    return round(x)


def f_inv(A: FracMat) -> FracMat:
    n = len(A)
    M = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A)]
    for i in range(n):
        piv = next(r for r in range(i, n) if M[r][i] != 0)
        M[i], M[piv] = M[piv], M[i]
        d = M[i][i]
        M[i] = [v / d for v in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                fac = M[r][i]
                M[r] = [M[r][c] - fac * M[i][c] for c in range(2 * n)]
    return [row[n:] for row in M]


def f_ut_inv(U: FracMat) -> FracMat:
    """Fast inverse of unit upper-triangular matrix over Fraction."""
    s = len(U)
    V = [[Fraction(0)] * s for _ in range(s)]
    for j in range(s):
        V[j][j] = Fraction(1)
        for i in range(j - 1, -1, -1):
            V[i][j] = -sum(U[i][k] * V[k][j] for k in range(i + 1, j + 1))
    return V


def f_ldlt_gram(Y: FracMat) -> Tuple[FracMat, List[Fraction]]:
    """Exact U^T D U factorization of symmetric PD matrix Y.

    U is unit upper triangular with U[i][j] = mu_{j,i} (i < j),
    D = diag(y_0^*, ..., y_{s-1}^*).
    """
    s = len(Y)
    U = f_eye(s)
    d = [Fraction(0)] * s
    for i in range(s):
        val = Y[i][i] - sum(U[k][i] * U[k][i] * d[k] for k in range(i))
        assert val > 0, f"Non-PD at i={i}: {val}"
        d[i] = val
        for j in range(i + 1, s):
            num = Y[i][j] - sum(U[k][i] * U[k][j] * d[k] for k in range(i))
            U[i][j] = num / val
    return U, d


def f_reconstruct_Y(U: FracMat, d: List[Fraction]) -> FracMat:
    s = len(d)
    Y = [[Fraction(0)] * s for _ in range(s)]
    for i in range(s):
        for j in range(i, s):
            val = sum(U[k][i] * d[k] * U[k][j] for k in range(min(i, j) + 1))
            Y[i][j] = Y[j][i] = val
    return Y


def f_lll_gram(Y: FracMat, delta: Fraction = Fraction(98, 100)) -> Tuple[FracMat, FracMat, int]:
    """Exact LLL on Gram matrix Y returning (U_int, Y_new = U^T Y U, swaps)."""
    s = len(Y)
    G = [row[:] for row in Y]
    U_acc = f_eye(s)
    U_gs, d = f_ldlt_gram(G)
    swaps = 0
    k = 1

    def size_reduce(col: int, j: int) -> None:
        mu = U_gs[j][col]
        if abs(mu) <= Fraction(1, 2):
            return
        q = f_sym_round(mu)
        if q == 0:
            return
        # col <- col - q * j in basis => U_acc[:, col] -= q * U_acc[:, j]
        for r in range(s):
            U_acc[r][col] -= q * U_acc[r][j]
        # Update U_gs[:, col]
        U_gs[j][col] -= q
        for r in range(j):
            U_gs[r][col] -= q * U_gs[r][j]
        # Update Gram matrix G directly (symmetric)
        for r in range(s):
            if r != col:
                G[r][col] -= q * G[r][j]
                G[col][r] = G[r][col]
        G[col][col] = G[col][col] - 2 * q * G[col][j] + q * q * G[j][j]
        # Fix G[col][j] after self-update
        G[col][j] = G[j][col] = sum(U_gs[r][col] * d[r] * U_gs[r][j] for r in range(j + 1))

    # Faster & bug-free: track exact G from col op
    def apply_sub(col: int, j: int, q: int) -> None:
        for r in range(s):
            U_acc[r][col] -= q * U_acc[r][j]
        # Update col in G: e_col <- e_col - q e_j
        new_col = [G[r][col] - q * G[r][j] for r in range(s)]
        new_diag = G[col][col] - 2 * q * G[j][col] + q * q * G[j][j]
        for r in range(s):
            G[r][col] = G[col][r] = new_col[r]
        G[col][col] = new_diag
        U_gs[j][col] -= q
        for r in range(j):
            U_gs[r][col] -= q * U_gs[r][j]

    def apply_swap(a: int, b: int) -> None:
        nonlocal swaps
        swaps += 1
        for r in range(s):
            U_acc[r][a], U_acc[r][b] = U_acc[r][b], U_acc[r][a]
        G[a], G[b] = G[b], G[a]
        for r in range(s):
            G[r][a], G[r][b] = G[r][b], G[r][a]
        # Update LDL^T locally for swap of (a, a+1) where b = a + 1
        mu = U_gs[a][b]
        d_a_new = d[b] + mu * mu * d[a]
        mu_new = mu * d[a] / d_a_new
        d_b_new = d[a] * d[b] / d_a_new
        for r in range(a):
            U_gs[r][a], U_gs[r][b] = U_gs[r][b], U_gs[r][a]
        for c in range(b + 1, s):
            t_a = U_gs[a][c]
            t_b = U_gs[b][c]
            U_gs[a][c] = t_b + mu_new * (t_a - mu * t_b)
            U_gs[b][c] = t_a - mu * t_b
        d[a], d[b] = d_a_new, d_b_new
        U_gs[a][b] = mu_new

    while k < s:
        q = f_sym_round(U_gs[k - 1][k])
        if q != 0:
            apply_sub(k, k - 1, q)
        mu = U_gs[k - 1][k]
        if d[k] < (delta - mu * mu) * d[k - 1]:
            apply_swap(k - 1, k)
            k = max(1, k - 1)
        else:
            for j in range(k - 2, -1, -1):
                q = f_sym_round(U_gs[j][k])
                if q != 0:
                    apply_sub(k, j, q)
            k += 1

    # Sanity check against direct LDL^T & U^T Y U
    Y_chk = f_mm(f_mm(f_T(U_acc), Y), U_acc)
    assert Y_chk == G, "Incremental Gram update mismatch"
    U_chk, d_chk = f_ldlt_gram(G)
    for i in range(s):
        assert d_chk[i] == d[i]
        for j in range(i + 1, s):
            assert abs(U_chk[i][j]) <= Fraction(1, 2)
    for k in range(1, s):
        assert d_chk[k] >= (delta - U_chk[k - 1][k] ** 2) * d_chk[k - 1]
    return U_acc, G, swaps


def f_s1_flip(X: FracMat, Y: FracMat) -> Tuple[FracMat, FracMat]:
    """Exact S_1 flip on Omega = X + i Y."""
    s = len(X)
    x0, y0 = X[0][0], Y[0][0]
    nrm2 = x0 * x0 + y0 * y0
    Xr = [[Fraction(0)] * s for _ in range(s)]
    Yr = [[Fraction(0)] * s for _ in range(s)]
    Xr[0][0] = -x0 / nrm2
    Yr[0][0] = y0 / nrm2
    for j in range(1, s):
        u, v = X[0][j], Y[0][j]
        Xr[0][j] = Xr[j][0] = (u * x0 + v * y0) / nrm2
        Yr[0][j] = Yr[j][0] = (v * x0 - u * y0) / nrm2
    for i in range(1, s):
        ui, vi = X[0][i], Y[0][i]
        for j in range(i, s):
            uj, vj = X[0][j], Y[0][j]
            pr = ui * uj - vi * vj
            pi = ui * vj + vi * uj
            Xr[i][j] = Xr[j][i] = X[i][j] - (pr * x0 + pi * y0) / nrm2
            Yr[i][j] = Yr[j][i] = Y[i][j] - (pi * x0 - pr * y0) / nrm2
    return Xr, Yr


def frac_to_dec(x: Fraction) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def mat_to_dec(A: FracMat) -> DecMat:
    return [[frac_to_dec(x) for x in row] for row in A]


def dec_frob_norm(A: DecMat) -> float:
    s2 = sum(x * x for row in A for x in row)
    return float(s2.sqrt()) if s2 > 0 else 0.0


def dec_inf_norm(A: DecMat) -> Decimal:
    return max(sum(abs(x) for x in row) for row in A)


def dec_one_norm(A: DecMat) -> Decimal:
    ncols = len(A[0])
    return max(sum(abs(A[i][j]) for i in range(len(A))) for j in range(ncols))


def dec_spectral_norm_lb(A: DecMat, iters: int = 80) -> float:
    """High-precision power iteration on A^T A (lower bound on ||A||_2, tight)."""
    m, n = len(A), len(A[0])
    # Multiple deterministic starts to avoid lucky orthogonality
    best = Decimal(0)
    rng = random.Random(12345 + m * 31 + n)
    starts = []
    # Standard basis vector of max-norm column
    col_norms = [sum(A[i][j] * A[i][j] for i in range(m)) for j in range(n)]
    best_col = max(range(n), key=lambda j: col_norms[j])
    e = [Decimal(1 if j == best_col else 0) for j in range(n)]
    starts.append(e)
    starts.append([Decimal(rng.uniform(-1.0, 1.0)) for _ in range(n)])
    for v0 in starts:
        v = v0[:]
        nrm = sum(x * x for x in v).sqrt()
        if nrm == 0:
            continue
        v = [x / nrm for x in v]
        val = Decimal(0)
        for _ in range(iters):
            Av = [sum(A[i][j] * v[j] for j in range(n)) for i in range(m)]
            val = sum(x * x for x in Av).sqrt()
            if val == 0:
                break
            AT_Av = [sum(A[i][j] * Av[i] for i in range(m)) for j in range(n)]
            vn = sum(x * x for x in AT_Av).sqrt()
            if vn == 0:
                break
            v = [x / vn for x in AT_Av]
        if val > best:
            best = val
    return float(best)


def dec_spectral_norm_exact_ub(A: DecMat) -> float:
    """Rigorous upper bound min(||A||_F, sqrt(||A||_1 * ||A||_inf))."""
    schur = (dec_one_norm(A) * dec_inf_norm(A)).sqrt()
    frob = sum(x * x for row in A for x in row).sqrt()
    return float(min(schur, frob))


def dec_log2_pos(x: Decimal) -> float:
    if x <= 0:
        return -math.inf
    return float(x.ln() / Decimal(2).ln())


def tight_U2_bound_log2(s: int, M_y: int, m_y: int) -> float:
    return math.log2(7 * (s * s + 7 * s) / 72.0) + 2.0 * s * math.log2(1.5) + M_y + m_y


def tight_Ui2_bound_log2(s: int, M_y: int, m_y: int) -> float:
    return math.log2((2 * s * s + 19 * s - 5) / 16.0) + 2.0 * (s - 1) * math.log2(1.5) + M_y + m_y


def tight_Re_bound_log2(s: int, m_y: int) -> float:
    return dec_log2_pos(Decimal(s + 3) / Decimal(8) * (Decimal(2) ** m_y) + Decimal(9 * s) / Decimal(8))


def tight_Ssh_bound_log2(s: int, M_y: int, m_y: int) -> float:
    u2_l2 = tight_U2_bound_log2(s, M_y, m_y)
    re_l2 = tight_Re_bound_log2(s, m_y)
    # log2(2^{u2_l2 + re_l2} + s/2)
    prod_l2 = u2_l2 + re_l2
    return prod_l2 + math.log2(1.0 + (s / 2.0) * (2.0 ** (-min(prod_l2, 200.0))))


def g_step_orig(s: int, M_y: int, m_y: int) -> int:
    return 4 * s.bit_length() + 4 * ceil_div(s * 585, 1000) + 3 * (M_y + m_y) + 3 * m_y + 64


def crude_U2_bound_log2(s: int, M_y: int, m_y: int) -> float:
    # Paper's stated O(s^2 (1.5 * 1.75)^{2s} 2^{M_y + m_y}) with unit leading constant
    return 2.0 * math.log2(s) + 2.0 * s * math.log2(1.5 * 1.75) + M_y + m_y


def verify_ubad_tightness() -> dict:
    out = {}
    for s in (2, 4, 8, 12, 16, 24, 32):
        U_bad = [[Fraction(1 if i == j else (Fraction(-3, 4) if i == 0 and j > 0 else (Fraction(-1, 2) if j > i else 0))) for j in range(s)] for i in range(s)]
        V = f_ut_inv(U_bad)
        Vd = mat_to_dec(V)
        inf_n = float(dec_inf_norm(Vd))
        one_n = float(dec_one_norm(Vd))
        spec_lb = dec_spectral_norm_lb(Vd, iters=60)
        inf_ub = 1.5 ** s - 0.5
        one_ub = (7.0 / 9.0) * (1.5 ** s)
        spec_ub = math.sqrt(inf_ub * one_ub)
        assert abs(inf_n - inf_ub) / inf_ub < 1e-12
        assert abs(one_n - one_ub) / one_ub < 1e-12
        assert spec_lb <= spec_ub * (1.0 + 1e-12)
        out[str(s)] = {
            "inf": round(inf_n, 4),
            "inf_ub": round(inf_ub, 4),
            "one": round(one_n, 4),
            "one_ub": round(one_ub, 4),
            "spec_lb": round(spec_lb, 4),
            "spec_ub": round(spec_ub, 4),
            "spec_ratio_to_ub": round(spec_lb / spec_ub, 5),
            "log2_spec_lb": round(math.log2(spec_lb), 4),
            "log2_spec_ub": round(math.log2(spec_ub), 4),
        }
    return out


def verify_sp2s_identity_and_energy(s: int, X0: FracMat, Y0: FracMat, moves: int, seed: int) -> dict:
    """Run exact Fraction DB-Sp2s loop and check all invariants & bounds at EVERY flip."""
    rng = random.Random(seed)
    X = [row[:] for row in X0]
    Y = [row[:] for row in Y0]
    # Track exact gamma = [[A, B], [C, D]] in Sp_{2s}(Z)
    A = f_eye(s)
    B = [[Fraction(0)] * s for _ in range(s)]
    C = [[Fraction(0)] * s for _ in range(s)]
    D = f_eye(s)
    # Initial m_y, M_y from Y0 diagonal
    y_vals = [Y0[i][i] for i in range(s)]
    m_y = max(1, math.ceil(-dec_log2_pos(frac_to_dec(min(y_vals)))))
    M_y = max(m_y, math.ceil(dec_log2_pos(frac_to_dec(max(y_vals)))))
    for i in range(s):
        assert Fraction(1, 1 << m_y) <= Y0[i][i] <= Fraction(1 << M_y)

    # Build H(Omega0)
    Y0inv = f_inv(Y0)
    XYi = f_mm(X0, Y0inv)
    YiX = f_mm(Y0inv, X0)
    XYiX = f_mm(XYi, X0)
    H0 = [
        [Y0[i][j] + XYiX[i][j] for j in range(s)] + [-XYi[i][j] for j in range(s)]
        for i in range(s)
    ] + [
        [-YiX[i][j] for j in range(s)] + [Y0inv[i][j] for j in range(s)]
        for i in range(s)
    ]

    # Step 0: LLL + round X
    U0, Y, _ = f_lll_gram(Y)
    U0i = f_inv(U0)
    X = f_mm(f_mm(f_T(U0), X), U0)
    A, B = f_mm(f_T(U0), A), f_mm(f_T(U0), B)
    C, D = f_mm(U0i, C), f_mm(U0i, D)
    S0 = [[Fraction(-f_sym_round(X[i][j])) for j in range(s)] for i in range(s)]
    for i in range(s):
        for j in range(s):
            X[i][j] += S0[i][j]
    A = [[A[i][j] + sum(S0[i][r] * C[r][j] for r in range(s)) for j in range(s)] for i in range(s)]
    B = [[B[i][j] + sum(S0[i][r] * D[r][j] for r in range(s)) for j in range(s)] for i in range(s)]

    max_u2_l2 = -1e9
    max_ui2_l2 = -1e9
    max_re_l2 = -1e9
    max_ssh_l2 = -1e9
    max_u2_slack = 1e9
    max_ssh_slack = 1e9
    max_c_l2 = -1e9
    max_j_l2 = -1e9
    max_kj_l2 = -1e9
    flips = 0
    for _ in range(moves):
        if X[0][0] * X[0][0] + Y[0][0] * Y[0][0] >= Fraction(3, 4):
            break
        flips += 1
        U_pre, d_pre = f_ldlt_gram(Y)
        Xr, Yr = f_s1_flip(X, Y)
        # Check Schur complement preservation & |mu'_{j1}| <= 3/4
        U_post, d_post = f_ldlt_gram(Yr)
        nrm2 = X[0][0] ** 2 + Y[0][0] ** 2
        assert d_post[0] == d_pre[0] / nrm2
        assert Fraction(4, 3) * d_pre[0] < d_post[0] <= Fraction(1) / d_pre[0]
        assert Fraction(1, 1 << m_y) <= d_post[0] <= Fraction(1 << M_y)
        for j in range(1, s):
            assert d_post[j] == d_pre[j]
            assert Fraction(1, 1 << m_y) <= d_post[j] <= Fraction(1 << M_y)
            assert abs(U_post[0][j]) <= Fraction(3, 4)
            assert U_post[0][j] == U_pre[0][j] * X[0][0] - X[0][j]
            for i in range(1, j):
                assert U_post[i][j] == U_pre[i][j]
        # Update gamma for S_1
        for j in range(s):
            A[0][j], C[0][j] = -C[0][j], A[0][j]
            B[0][j], D[0][j] = -D[0][j], B[0][j]
        # Check Re(Omega') bound
        re_lb = dec_spectral_norm_lb(mat_to_dec(Xr), iters=30)
        re_ub = (s + 3) / 8.0 * (2.0 ** m_y) + 1.125 * s
        assert re_lb <= re_ub * (1.0 + 1e-12), f"Re(Om') exceeded: {re_lb} > {re_ub}"
        max_re_l2 = max(max_re_l2, math.log2(max(re_lb, 1e-30)))

        # Step (i): LLL on Yr
        U_t, Y, _sw = f_lll_gram(Yr)
        U_ti = f_inv(U_t)
        U_td = mat_to_dec(U_t)
        U_tid = mat_to_dec(U_ti)
        u2_l2 = 2.0 * math.log2(max(dec_spectral_norm_lb(U_td, iters=30), 1e-30))
        ui2_l2 = 2.0 * math.log2(max(dec_spectral_norm_lb(U_tid, iters=30), 1e-30))
        u2_ub_l2 = tight_U2_bound_log2(s, M_y, m_y)
        ui2_ub_l2 = tight_Ui2_bound_log2(s, M_y, m_y)
        assert u2_l2 <= u2_ub_l2 + 1e-9, f"U_t^2 exceeded: {u2_l2} > {u2_ub_l2}"
        assert ui2_l2 <= ui2_ub_l2 + 1e-9, f"U_t^-2 exceeded: {ui2_l2} > {ui2_ub_l2}"
        max_u2_l2 = max(max_u2_l2, u2_l2)
        max_ui2_l2 = max(max_ui2_l2, ui2_l2)
        max_u2_slack = min(max_u2_slack, u2_ub_l2 - u2_l2)

        # Update X, gamma for U_t
        X_mid = f_mm(f_mm(f_T(U_t), Xr), U_t)
        A, B = f_mm(f_T(U_t), A), f_mm(f_T(U_t), B)
        C, D = f_mm(U_ti, C), f_mm(U_ti, D)
        S_sh = [[Fraction(-f_sym_round(X_mid[i][j])) for j in range(s)] for i in range(s)]
        ssh_lb = dec_spectral_norm_lb(mat_to_dec(S_sh), iters=30)
        ssh_l2 = math.log2(max(ssh_lb, 1e-30)) if ssh_lb > 0 else -999.0
        ssh_ub_l2 = tight_Ssh_bound_log2(s, M_y, m_y)
        assert ssh_l2 <= ssh_ub_l2 + 1e-9, f"S_sh exceeded: {ssh_l2} > {ssh_ub_l2}"
        assert ssh_l2 <= g_step_orig(s, M_y, m_y), f"g_step exceeded: {ssh_l2} > {g_step_orig(s, M_y, m_y)}"
        max_ssh_l2 = max(max_ssh_l2, ssh_l2)
        max_ssh_slack = min(max_ssh_slack, ssh_ub_l2 - ssh_l2)
        for i in range(s):
            for j in range(s):
                X[i][j] = X_mid[i][j] + S_sh[i][j]
        A = [[A[i][j] + sum(S_sh[i][r] * C[r][j] for r in range(s)) for j in range(s)] for i in range(s)]
        B = [[B[i][j] + sum(S_sh[i][r] * D[r][j] for r in range(s)) for j in range(s)] for i in range(s)]

        # Check exact symplectic energy identity Y^{-1} = [C, -D] H0 [C, -D]^T
        V_cd = [C[i] + [-D[i][j] for j in range(s)] for i in range(s)]
        VHVT = f_mm(f_mm(V_cd, H0), f_T(V_cd))
        Yinv = f_inv(Y)
        assert VHVT == Yinv, "Symplectic energy identity failed!"
        # Verify ||C||_2 <= 1.5^{s-1} * 2^{m_y} and ||J_Omega||_2, kappa_2(J_Omega)
        c_lb = dec_spectral_norm_lb(mat_to_dec(C), iters=30)
        c_ub = (1.5 ** (s - 1)) * (2.0 ** m_y)
        assert c_lb <= c_ub * (1.0 + 1e-12)
        max_c_l2 = max(max_c_l2, math.log2(max(c_lb, 1e-30)))
        # Exact J_Omega = (C Omega0 + D)^{-T} via real block inverse check
        # Compute J_Omega J_Omega^* = Y Y_0^{-1} ... actually check ||Y||_2, ||Y^{-1}||_2 bounds
        _, d_fin = f_ldlt_gram(Y)
        assert all(Fraction(1, 1 << m_y) <= di <= Fraction(1 << M_y) for di in d_fin)
        # Bound ||J_Om||_2 via sqrt(lam_max(Y) * 2^{m_y}) and ||J_Om^{-1}||_2 via sqrt(2^{M_y} * lam_max(Yinv))
        j_ub_l2 = 0.5 * (math.log2((s * s + 7 * s) / 8.0) + M_y + m_y)
        kj_ub_l2 = 0.5 * math.log2((s * s + 7 * s) / 8.0) + (s - 1) * math.log2(1.5) + M_y + m_y
        # Actually compute exact singular values of J_Om using Y = J Y0 J^*:
        # for Y0 diagonal, J Y0 J^* = Y => ||J||_2 <= sqrt(||Y||_2 / min(Y0)) and sigma_min(J) >= sqrt(lam_min(Y) / max(Y0))
        y_max_lb = dec_spectral_norm_lb(mat_to_dec(Y), iters=25)
        yinv_max_lb = dec_spectral_norm_lb(mat_to_dec(Yinv), iters=25)
        y0_min = float(frac_to_dec(min(y_vals)))
        y0_max = float(frac_to_dec(max(y_vals)))
        j_exact_ub = math.sqrt(y_max_lb / y0_min)
        ji_exact_ub = math.sqrt(y0_max / (1.0 / yinv_max_lb))
        assert math.log2(j_exact_ub) <= j_ub_l2 + 1e-6
        assert math.log2(j_exact_ub * ji_exact_ub) <= kj_ub_l2 + 1e-6
        max_j_l2 = max(max_j_l2, math.log2(j_exact_ub))
        max_kj_l2 = max(max_kj_l2, math.log2(j_exact_ub * ji_exact_ub))

    return {
        "s": s, "m_y": m_y, "M_y": M_y, "flips": flips,
        "max_u2_l2": round(max_u2_l2, 2), "u2_ub_l2": round(tight_U2_bound_log2(s, M_y, m_y), 2),
        "max_ui2_l2": round(max_ui2_l2, 2), "ui2_ub_l2": round(tight_Ui2_bound_log2(s, M_y, m_y), 2),
        "max_re_l2": round(max_re_l2, 2), "re_ub_l2": round(tight_Re_bound_log2(s, m_y), 2),
        "max_ssh_l2": round(max_ssh_l2, 2), "ssh_ub_l2": round(tight_Ssh_bound_log2(s, M_y, m_y), 2),
        "g_step": g_step_orig(s, M_y, m_y),
        "max_c_l2": round(max_c_l2, 2),
        "max_j_l2": round(max_j_l2, 2),
        "max_kj_l2": round(max_kj_l2, 2),
    }


def adversarial_post_s1_worst_case(s: int, m_y: int, M_y: int, mode: str) -> dict:
    """Construct exact valid pre-S1 delta=0.98 LLL-reduced (X, Y), apply S1, run LLL, measure."""
    if mode == "drop_073_mu34":
        # y_i^* = 0.73^{i-1} * y1 with y1 chosen so y_s^* >= 2^{-m_y} and y1 < 1/2
        # Actually set y1 = 2^{-m_y} * (100/73)^{s-1} if it stays < 1/2, else flat 2^{-m_y}
        y1 = Fraction(1, 1 << m_y) * (Fraction(100, 73) ** (s - 1))
        if y1 >= Fraction(1, 2):
            y1 = Fraction(1, 2) - Fraction(1, 1000)
        d = [max(Fraction(1, 1 << m_y), y1 * (Fraction(73, 100) ** i)) for i in range(s)]
        U_gs = f_eye(s)
        for i in range(s):
            for j in range(i + 1, s):
                U_gs[i][j] = Fraction(-1, 2)
        Y = f_reconstruct_Y(U_gs, d)
        X = [[Fraction(0)] * s for _ in range(s)]
        X[0][0] = Fraction(-1, 2)
        for j in range(1, s):
            X[0][j] = X[j][0] = Fraction(1, 2)
        # Ensure |w11|^2 < 3/4
        if X[0][0] ** 2 + Y[0][0] ** 2 >= Fraction(3, 4):
            X[0][0] = Fraction(-1, 4)
    elif mode == "tiny_y1_cancel":
        # Valid pre-S1: y_1^* = 2^{-m_y}, y_j^* = 2^{-m_y} (satisfies 0.73^1 <= 1!),
        # x_{11} = 0 => (y'_1)^* = 2^{m_y}!!
        # mu_{21} = -1/2, mu_{31} = -1/2, x_{12} = 1/2, x_{13} = 1/2 - 2^{-m_y} =>
        # mu'_{21} = -1/2, mu'_{31} = -1/2 + 2^{-m_y}, so b2 - b3 = 2^{-m_y} b1^* + b2^* - b3^*
        # has norm ~ sqrt(2)*2^{-m_y/2}, forcing ||U_t||_2 ~ 2^{m_y} (||U_t||_2^2 ~ 2^{2 m_y})!
        d = [Fraction(1, 1 << m_y)] * s
        U_gs = f_eye(s)
        for i in range(s):
            for j in range(i + 1, s):
                U_gs[i][j] = Fraction(-1, 2)
        Y = f_reconstruct_Y(U_gs, d)
        X = [[Fraction(0)] * s for _ in range(s)]
        X[0][0] = Fraction(0)
        for j in range(1, s):
            X[0][j] = X[j][0] = Fraction(1, 2)
        if s >= 3:
            X[0][2] = X[2][0] = Fraction(1, 2) - Fraction(1, 1 << m_y)
    elif mode == "tiny_y1_cancel_x12":
        # Same valid pre-S1 state as tiny_y1_cancel, plus X[1][2]=X[2][1]=1/2.
        # Forces ||S_{sh,t}||_2 ~ 2^{2 m_y} (212.58 bits at P-256 s=16, m_y=107, M_y=123),
        # directly refuting main.tex:666's claim log2(||S_{sh,t}||_2) <= 131.0!
        d = [Fraction(1, 1 << m_y)] * s
        U_gs = f_eye(s)
        for i in range(s):
            for j in range(i + 1, s):
                U_gs[i][j] = Fraction(-1, 2)
        Y = f_reconstruct_Y(U_gs, d)
        X = [[Fraction(0)] * s for _ in range(s)]
        X[0][0] = Fraction(0)
        for j in range(1, s):
            X[0][j] = X[j][0] = Fraction(1, 2)
        if s >= 3:
            X[0][2] = X[2][0] = Fraction(1, 2) - Fraction(1, 1 << m_y)
            X[1][2] = X[2][1] = Fraction(1, 2)
    elif mode == "extreme_aspect_mu34":
        # y_1^* = 2^{-m_y}, y_j^* = 2^{M_y} (huge aspect ratio), x_{11} = -1/2, mu'_{j1} = -3/4
        d = [Fraction(1, 1 << m_y)] + [Fraction(1 << M_y)] * (s - 1)
        U_gs = f_eye(s)
        for i in range(s):
            for j in range(i + 1, s):
                U_gs[i][j] = Fraction(1, 2)
        Y = f_reconstruct_Y(U_gs, d)
        X = [[Fraction(0)] * s for _ in range(s)]
        X[0][0] = Fraction(-1, 2)
        for j in range(1, s):
            X[0][j] = X[j][0] = Fraction(1, 2)
    else:
        raise ValueError(mode)

    # Verify pre-S1 LLL-reduced
    U_pre, d_pre = f_ldlt_gram(Y)
    for i in range(s):
        assert Fraction(1, 1 << m_y) <= d_pre[i] <= Fraction(1 << M_y)
        for j in range(i + 1, s):
            assert abs(U_pre[i][j]) <= Fraction(1, 2)
    for k in range(1, s):
        assert d_pre[k] >= (Fraction(98, 100) - U_pre[k - 1][k] ** 2) * d_pre[k - 1]
    assert X[0][0] ** 2 + Y[0][0] ** 2 < Fraction(3, 4)

    Xr, Yr = f_s1_flip(X, Y)
    U_post, d_post = f_ldlt_gram(Yr)
    assert max(abs(U_post[0][j]) for j in range(1, s)) <= Fraction(3, 4)
    U_t, Y_new, swaps = f_lll_gram(Yr)
    U_ti = f_inv(U_t)
    X_mid = f_mm(f_mm(f_T(U_t), Xr), U_t)
    S_sh = [[Fraction(-f_sym_round(X_mid[i][j])) for j in range(s)] for i in range(s)]

    u2_l2 = 2.0 * math.log2(max(dec_spectral_norm_lb(mat_to_dec(U_t), iters=30), 1e-30))
    ui2_l2 = 2.0 * math.log2(max(dec_spectral_norm_lb(mat_to_dec(U_ti), iters=30), 1e-30))
    re_l2 = math.log2(max(dec_spectral_norm_lb(mat_to_dec(Xr), iters=30), 1e-30))
    ssh_lb = dec_spectral_norm_lb(mat_to_dec(S_sh), iters=30)
    ssh_l2 = math.log2(max(ssh_lb, 1e-30)) if ssh_lb > 0 else -999.0
    u2_ub = tight_U2_bound_log2(s, M_y, m_y)
    ui2_ub = tight_Ui2_bound_log2(s, M_y, m_y)
    re_ub = tight_Re_bound_log2(s, m_y)
    ssh_ub = tight_Ssh_bound_log2(s, M_y, m_y)
    g = g_step_orig(s, M_y, m_y)
    assert u2_l2 <= u2_ub + 1e-9
    assert ui2_l2 <= ui2_ub + 1e-9
    assert re_l2 <= re_ub + 1e-9
    assert ssh_l2 <= ssh_ub + 1e-9
    assert ssh_l2 <= g
    return {
        "s": s, "m_y": m_y, "M_y": M_y, "mode": mode, "swaps": swaps,
        "max_abs_mu_post": float(max(abs(U_post[0][j]) for j in range(1, s))),
        "u2_l2": round(u2_l2, 2), "u2_ub_l2": round(u2_ub, 2),
        "ui2_l2": round(ui2_l2, 2), "ui2_ub_l2": round(ui2_ub, 2),
        "re_l2": round(re_l2, 2), "re_ub_l2": round(re_ub, 2),
        "ssh_l2": round(ssh_l2, 2), "ssh_ub_l2": round(ssh_ub, 2),
        "g_step": g,
        "ssh_over_gstep": round(ssh_l2 / g, 4) if ssh_l2 > 0 else 0.0,
    }


def analytic_asymptotic_table() -> List[dict]:
    """Compare g_step vs tight bounds vs crude (1.5*1.75)^{2s} bound across s = 4..256."""
    rows = []
    configs = [
        (4, 20, 20), (8, 40, 40), (12, 60, 60),
        (16, 123, 107),   # exact NIST P-256 DB-Sp2s params
        (24, 200, 180), (32, 300, 280),
        (64, 80, 80),     # adversarial small m_y relative to s
        (128, 80, 80),    # adversarial small m_y relative to s
        (256, 80, 80),    # adversarial small m_y relative to s
        (1080, 80, 80),   # crosses crude_ssh > g_step!
        (64, 640, 620),   # realistic DB-Sp2s scaling (M_y, m_y ~ s^2/6)
        (128, 2500, 2480),
        (256, 10000, 9980),
    ]
    for s, M_y, m_y in configs:
        g = g_step_orig(s, M_y, m_y)
        u2_t = tight_U2_bound_log2(s, M_y, m_y)
        u2_c = crude_U2_bound_log2(s, M_y, m_y)
        re_b = tight_Re_bound_log2(s, m_y)
        ssh_t = tight_Ssh_bound_log2(s, M_y, m_y)
        ssh_c = u2_c + re_b
        # Absolute fixed-point error amp: 4(s+3) * 2^{2 m_y} * B_U2
        abs_amp_t = math.log2(4 * (s + 3)) + 2 * m_y + u2_t
        # Relative float amp (with ||U_t||^2 ||U_t^-1||^2 * 4(s+3)*2^{2 m_y} * (s+3)*2^{m_y})
        rel_amp_t = u2_t + tight_Ui2_bound_log2(s, M_y, m_y) + math.log2(4 * (s + 3)) + 2 * m_y + re_b
        rel_amp_c = 2 * u2_c + math.log2(4 * (s + 3)) + 2 * m_y + re_b
        # s-linear term comparison
        g_sterm = 4 * ceil_div(s * 585, 1000)
        tight_sterm = 2.0 * s * math.log2(1.5)
        crude_sterm = 2.0 * s * math.log2(1.5 * 1.75)
        rows.append({
            "s": s, "M_y": M_y, "m_y": m_y, "g_step": g,
            "g_sterm": g_sterm,
            "tight_2s_log2_1p5": round(tight_sterm, 2),
            "crude_2s_log2_2p625": round(crude_sterm, 2),
            "tight_u2": round(u2_t, 2),
            "crude_u2": round(u2_c, 2),
            "tight_ssh": round(ssh_t, 2),
            "crude_ssh": round(ssh_c, 2),
            "abs_amp_tight": round(abs_amp_t, 2),
            "rel_amp_tight": round(rel_amp_t, 2),
            "rel_amp_crude": round(rel_amp_c, 2),
            "tight_ssh_ok": ssh_t <= g,
            "crude_ssh_ok": ssh_c <= g,
            "abs_amp_ok": abs_amp_t <= g,
            "rel_amp_tight_ok": rel_amp_t <= g,
            "rel_amp_crude_ok": rel_amp_c <= g,
            "slack_tight_ssh": round(g - ssh_t, 2),
            "slack_abs_amp": round(g - abs_amp_t, 2),
            "slack_rel_tight": round(g - rel_amp_t, 2),
        })
    return rows


def verify_s1_lipschitz() -> dict:
    """Test finite-difference S_1 Lipschitz bound 4(s+3)*2^{2 m_y}."""
    worst_ratio = 0.0
    for s in (4, 8, 16):
        m_y = 20
        y = Fraction(1, 1 << m_y)
        X = [[Fraction(0)] * s for _ in range(s)]
        Y = [[Fraction(0)] * s for _ in range(s)]
        Y[0][0] = y
        for j in range(1, s):
            X[0][j] = X[j][0] = Fraction(1, 2)
            Y[0][j] = Y[j][0] = y * Fraction(1, 2)
            Y[j][j] = y
        # Perturb w11 by -y/4 (within |w11|/2) and other entries slightly
        eps = y / 4
        dX = [[Fraction(0)] * s for _ in range(s)]
        dY = [[Fraction(0)] * s for _ in range(s)]
        dY[0][0] = -eps
        for j in range(1, s):
            dX[0][j] = dX[j][0] = eps / Fraction(s)
        X2 = [[X[i][j] + dX[i][j] for j in range(s)] for i in range(s)]
        Y2 = [[Y[i][j] + dY[i][j] for j in range(s)] for i in range(s)]
        Xr1, Yr1 = f_s1_flip(X, Y)
        Xr2, Yr2 = f_s1_flip(X2, Y2)
        dXr = mat_to_dec([[Xr2[i][j] - Xr1[i][j] for j in range(s)] for i in range(s)])
        dYr = mat_to_dec([[Yr2[i][j] - Yr1[i][j] for j in range(s)] for i in range(s)])
        # Complex Frobenius/spectral norm <= sqrt(||dXr||_2^2 + ||dYr||_2^2)
        in_norm = math.sqrt(dec_spectral_norm_exact_ub(mat_to_dec(dX)) ** 2 + dec_spectral_norm_exact_ub(mat_to_dec(dY)) ** 2)
        out_norm = math.sqrt(dec_spectral_norm_lb(dXr, iters=30) ** 2 + dec_spectral_norm_lb(dYr, iters=30) ** 2)
        lip_ub = 4.0 * (s + 3) * (2.0 ** (2 * m_y))
        ratio = (out_norm / in_norm) / lip_ub
        assert ratio <= 1.0 + 1e-9, f"S1 Lipschitz violated at s={s}: {ratio}"
        worst_ratio = max(worst_ratio, ratio)
    return {"max_observed_over_bound": round(worst_ratio, 6)}


def main() -> None:
    print("=== 1. U_bad^{-1} tightness (||(U'_gs)^{-1}||_inf, ||.||_1, ||.||_2) ===")
    ubad = verify_ubad_tightness()
    for s, r in ubad.items():
        print(f"  s={s:>2}: inf={r['inf']:>12} (ub {r['inf_ub']:>12}) one={r['one']:>12} (ub {r['one_ub']:>12}) spec_lb/ub={r['spec_ratio_to_ub']}")

    print("\n=== 2. Exact-Fraction full DB-Sp2s runs (all invariants + symplectic energy) ===")
    runs = []
    for s, m_y, M_y, moves, seed in [
        (4, 12, 12, 12, 101),
        (8, 12, 12, 10, 202),
        (12, 10, 10, 8, 303),
        (16, 8, 8, 6, 404),
    ]:
        rng = random.Random(seed)
        X0 = [[Fraction(0)] * s for _ in range(s)]
        Y0 = [[Fraction(0)] * s for _ in range(s)]
        for i in range(s):
            exp = rng.randint(-m_y, M_y)
            Y0[i][i] = Fraction(1, 1 << (-exp)) if exp < 0 else Fraction(1 << exp)
            X0[i][i] = Fraction(rng.randint(-1, 1), 4)
            for j in range(i + 1, s):
                X0[i][j] = X0[j][i] = Fraction(rng.randint(-2, 2), 4)
        # Ensure at least one small diagonal so flips happen
        Y0[0][0] = Fraction(1, 1 << m_y)
        Y0[1][1] = Fraction(1, 1 << m_y)
        res = verify_sp2s_identity_and_energy(s, X0, Y0, moves, seed)
        runs.append(res)
        print(f"  s={s:>2} flips={res['flips']:>2}: u2={res['max_u2_l2']:>5}/{res['u2_ub_l2']:>6}, ssh={res['max_ssh_l2']:>6}/{res['ssh_ub_l2']:>6}, g={res['g_step']:>4}, C={res['max_c_l2']:>5}, kJ={res['max_kj_l2']:>5}")

    print("\n=== 3. Adversarial single-flip post-S1 constructions ===")
    adv = []
    # Run tiny_y1_cancel up to s=32, and extreme_aspect_mu34 up to s=24, drop_073_mu34 up to s=24
    for s in (4, 8, 12, 16, 24, 32):
        r = adversarial_post_s1_worst_case(s, 16, 16, "tiny_y1_cancel")
        adv.append(r)
        print(f"  [tiny_y1_cancel]      s={s:>2} m=16 M=16: u2={r['u2_l2']:>5}/{r['u2_ub_l2']:>6}, ssh={r['ssh_l2']:>6}/{r['ssh_ub_l2']:>6}, g={r['g_step']:>4}, ratio={r['ssh_over_gstep']:.4f}")
    for s in (4, 8, 12, 16, 24):
        r = adversarial_post_s1_worst_case(s, 16, 16, "drop_073_mu34")
        adv.append(r)
        print(f"  [drop_073_mu34]       s={s:>2} m=16 M=16: u2={r['u2_l2']:>5}/{r['u2_ub_l2']:>6}, ssh={r['ssh_l2']:>6}/{r['ssh_ub_l2']:>6}, g={r['g_step']:>4}, mu'={r['max_abs_mu_post']}")
    for s in (4, 8, 12, 16, 24):
        r = adversarial_post_s1_worst_case(s, 16, 48, "extreme_aspect_mu34")
        adv.append(r)
        print(f"  [extreme_aspect_mu34] s={s:>2} m=16 M=48: u2={r['u2_l2']:>5}/{r['u2_ub_l2']:>6}, ssh={r['ssh_l2']:>6}/{r['ssh_ub_l2']:>6}, g={r['g_step']:>4}, mu'={r['max_abs_mu_post']}")
    # Exact P-256 scale m_y=107, M_y=123 at s=16!
    r_p256 = adversarial_post_s1_worst_case(16, 107, 123, "tiny_y1_cancel")
    adv.append(r_p256)
    print(f"  [P256 tiny_y1_cancel] s=16 m=107 M=123: u2={r_p256['u2_l2']:>6}/{r_p256['u2_ub_l2']:>6}, ssh={r_p256['ssh_l2']:>6}/{r_p256['ssh_ub_l2']:>6}, g={r_p256['g_step']:>4}, ratio={r_p256['ssh_over_gstep']:.4f}")
    r_p256_b = adversarial_post_s1_worst_case(16, 107, 123, "tiny_y1_cancel_x12")
    adv.append(r_p256_b)
    print(f"  [P256 x12=1/2 blast]  s=16 m=107 M=123: u2={r_p256_b['u2_l2']:>6}/{r_p256_b['u2_ub_l2']:>6}, ssh={r_p256_b['ssh_l2']:>6}/{r_p256_b['ssh_ub_l2']:>6}, g={r_p256_b['g_step']:>4}, ratio={r_p256_b['ssh_over_gstep']:.4f}")

    print("\n=== 4. S_1 finite-difference Lipschitz bound ===")
    lip = verify_s1_lipschitz()
    print(f"  max observed / 4(s+3)*2^(2 m_y) = {lip['max_observed_over_bound']}")

    print("\n=== 5. Analytic comparison: g_step vs tight vs crude (1.5*1.75)^{2s} ===")
    tab = analytic_asymptotic_table()
    print("   s   M_y   m_y  g_step  2s*l2(1.5)  2s*l2(2.625)  g_sterm  tight_ssh  crude_ssh  abs_amp  rel_tight  rel_crude  OK(tS/cS/abs/rT/rC)")
    for row in tab:
        flags = "/".join("Y" if row[k] else "N" for k in ("tight_ssh_ok", "crude_ssh_ok", "abs_amp_ok", "rel_amp_tight_ok", "rel_amp_crude_ok"))
        print(
            f"{row['s']:>4} {row['M_y']:>5} {row['m_y']:>5} {row['g_step']:>7} "
            f"{row['tight_2s_log2_1p5']:>11.2f} {row['crude_2s_log2_2p625']:>13.2f} {row['g_sterm']:>8} "
            f"{row['tight_ssh']:>10.1f} {row['crude_ssh']:>10.1f} {row['abs_amp_tight']:>8.1f} "
            f"{row['rel_amp_tight']:>10.1f} {row['rel_amp_crude']:>10.1f}  {flags}"
        )

    out_path = Path(__file__).with_name("sp2s_precision_results.json")
    out_path.write_text(json.dumps({
        "ubad_tightness": ubad,
        "full_runs": runs,
        "adversarial_single_flip": adv,
        "s1_lipschitz": lip,
        "analytic_table": tab,
    }, indent=2))
    print(f"\nWrote {out_path}")


if __name__ == "__main__":
    main()
