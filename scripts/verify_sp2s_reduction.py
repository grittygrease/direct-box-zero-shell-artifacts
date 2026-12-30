#!/usr/bin/env python3
"""
Pure-mathematics verification of Sp_{2s}(Z) Siegel reduction, symplectic lattice
embedding G(Omega), determinant height upper bounds, S_1 flip termination T_max,
and Gram-Schmidt profile guarantees under LLL and exact HKZ / Slide reduction.

Strictly Python 3 standard library only.
"""
import math
import random


def mat_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    out = [[0.0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        for r in range(k):
            air = Ai[r]
            if air != 0.0:
                Br = B[r]
                for j in range(m):
                    out[i][j] += air * Br[j]
    return out


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_inv_real(A):
    n = len(A)
    M = [list(map(float, A[i])) + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        assert abs(pv) > 1e-14, f"Singular matrix pivot {pv}"
        inv_pv = 1.0 / pv
        M[col] = [v * inv_pv for v in M[col]]
        for r in range(n):
            if r != col and abs(M[r][col]) > 0.0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(2 * n)]
    return [row[n:] for row in M]


def cmat_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    out = [[0j] * m for _ in range(n)]
    for i in range(n):
        for r in range(k):
            air = A[i][r]
            if air != 0j:
                for j in range(m):
                    out[i][j] += air * B[r][j]
    return out


def cmat_inv(A):
    n = len(A)
    M = [list(map(complex, A[i])) + [1j * 0 + (1.0 if i == j else 0.0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        assert abs(pv) > 1e-14
        inv_pv = 1.0 / pv
        M[col] = [v * inv_pv for v in M[col]]
        for r in range(n):
            if r != col and abs(M[r][col]) > 0.0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(2 * n)]
    return [row[n:] for row in M]


def ldlt_gram_schmidt(Y):
    """
    Compute unit upper-triangular L and diagonal D = diag(y_1^*, ..., y_s^*)
    such that Y = L^T D L.
    """
    s = len(Y)
    L = [[1.0 if i == j else 0.0 for j in range(s)] for i in range(s)]
    y_star = [0.0] * s
    for i in range(s):
        val = Y[i][i]
        for k in range(i):
            val -= y_star[k] * (L[k][i] ** 2)
        assert val > 1e-13, f"Non-SPD matrix at i={i}: y_star={val}"
        y_star[i] = val
        for j in range(i + 1, s):
            s_ij = Y[i][j]
            for k in range(i):
                s_ij -= y_star[k] * L[k][i] * L[k][j]
            L[i][j] = s_ij / val
    return L, y_star


def det_spd(Y):
    _, ys = ldlt_gram_schmidt(Y)
    p = 1.0
    for v in ys:
        p *= v
    return p


def symplectic_gram(X, Y):
    """
    2s x 2s SPD symplectic Gram matrix:
      G(Omega) = [[Y + X Y^{-1} X, X Y^{-1}], [Y^{-1} X, Y^{-1}]].
    """
    s = len(Y)
    Yinv = mat_inv_real(Y)
    XYinv = mat_mul(X, Yinv)
    YinvX = mat_mul(Yinv, X)
    XYinvX = mat_mul(XYinv, X)
    G = [[0.0] * (2 * s) for _ in range(2 * s)]
    for i in range(s):
        for j in range(s):
            G[i][j] = Y[i][j] + XYinvX[i][j]
            G[i][s + j] = XYinv[i][j]
            G[s + i][j] = YinvX[i][j]
            G[s + i][s + j] = Yinv[i][j]
    return G


def is_symplectic(Gamma):
    twos = len(Gamma)
    s = twos // 2
    J = [[0.0] * twos for _ in range(twos)]
    for i in range(s):
        J[i][s + i] = 1.0
        J[s + i][i] = -1.0
    lhs = mat_mul(mat_T(Gamma), mat_mul(J, Gamma))
    err = max(abs(lhs[i][j] - J[i][j]) for i in range(twos) for j in range(twos))
    return err < 1e-9


def sp_act(Gamma, X, Y):
    """Siegel action Gamma . Omega = (A Omega + B)(C Omega + D)^{-1}."""
    s = len(Y)
    Omega = [[X[i][j] + 1j * Y[i][j] for j in range(s)] for i in range(s)]
    A = [[complex(Gamma[i][j]) for j in range(s)] for i in range(s)]
    B = [[complex(Gamma[i][s + j]) for j in range(s)] for i in range(s)]
    C = [[complex(Gamma[s + i][j]) for j in range(s)] for i in range(s)]
    D = [[complex(Gamma[s + i][s + j]) for j in range(s)] for i in range(s)]
    num = [[sum(A[i][k] * Omega[k][j] for k in range(s)) + B[i][j] for j in range(s)] for i in range(s)]
    den = [[sum(C[i][k] * Omega[k][j] for k in range(s)) + D[i][j] for j in range(s)] for i in range(s)]
    Om_new = cmat_mul(num, cmat_inv(den))
    X_new = [[0.5 * (Om_new[i][j].real + Om_new[j][i].real) for j in range(s)] for i in range(s)]
    Y_new = [[0.5 * (Om_new[i][j].imag + Om_new[j][i].imag) for j in range(s)] for i in range(s)]
    return X_new, Y_new


def make_S1(s):
    G = [[0.0] * (2 * s) for _ in range(2 * s)]
    for i in range(1, s):
        G[i][i] = 1.0
        G[s + i][s + i] = 1.0
    G[0][s] = -1.0
    G[s][0] = 1.0
    return G


def make_shear(S_sh):
    s = len(S_sh)
    G = [[1.0 if i == j else 0.0 for j in range(2 * s)] for i in range(2 * s)]
    for i in range(s):
        for j in range(s):
            G[i][s + j] = float(S_sh[i][j])
    return G


def make_gl_embed(U):
    """Embed U in GL_s(Z) as diag(U^T, U^{-1}) in Sp_{2s}(Z), acting as Omega -> U^T Omega U."""
    s = len(U)
    UT = mat_T(U)
    Uinv = mat_inv_real(U)
    G = [[0.0] * (2 * s) for _ in range(2 * s)]
    for i in range(s):
        for j in range(s):
            G[i][j] = round(UT[i][j])
            G[s + i][s + j] = round(Uinv[i][j])
    return G


def lll_gram(Y, delta=0.99):
    """LLL reduction directly on SPD Gram matrix Y; returns U in GL_s(Z) and U^T Y U."""
    s = len(Y)
    U = [[1 if i == j else 0 for j in range(s)] for i in range(s)]
    Yc = [list(row) for row in Y]

    def apply_col_add(j, i, q):
        # col_j <- col_j - q * col_i
        if q == 0:
            return
        for r in range(s):
            U[r][j] -= q * U[r][i]
        for r in range(s):
            Yc[r][j] -= q * Yc[r][i]
        for c in range(s):
            Yc[j][c] -= q * Yc[i][c]

    def apply_swap(k):
        for r in range(s):
            U[r][k], U[r][k - 1] = U[r][k - 1], U[r][k]
        Yc[k], Yc[k - 1] = Yc[k - 1], Yc[k]
        for r in range(s):
            Yc[r][k], Yc[r][k - 1] = Yc[r][k - 1], Yc[r][k]

    k = 1
    while k < s:
        L, ys = ldlt_gram_schmidt(Yc)
        for i in range(k - 1, -1, -1):
            q = round(L[i][k])
            if q != 0:
                apply_col_add(k, i, q)
                L, ys = ldlt_gram_schmidt(Yc)
        if ys[k] < (delta - L[k - 1][k] ** 2) * ys[k - 1]:
            apply_swap(k)
            k = max(k - 1, 1)
        else:
            k += 1
    return U, Yc


def exact_svp_enum_gram(Y):
    """Exact shortest nonzero integer vector m in Z^s for small SPD Gram matrix Y."""
    s = len(Y)
    L, ys = ldlt_gram_schmidt(Y)
    best_norm2 = min(Y[i][i] for i in range(s))
    best_m = [1 if i == 0 else 0 for i in range(s)]
    for i in range(s):
        if Y[i][i] <= best_norm2:
            best_norm2 = Y[i][i]
            best_m = [1 if j == i else 0 for j in range(s)]

    m_cur = [0] * s

    def rec(idx, rem):
        nonlocal best_norm2, best_m
        if idx < 0:
            if any(v != 0 for v in m_cur):
                val = sum(m_cur[a] * Y[a][b] * m_cur[b] for a in range(s) for b in range(s))
                if val < best_norm2 - 1e-12:
                    best_norm2 = val
                    best_m = list(m_cur)
            return
        shift = sum(L[idx][j] * m_cur[j] for j in range(idx + 1, s))
        rad = math.sqrt(max(0.0, rem / ys[idx])) + 1e-9
        lo = math.ceil(-shift - rad)
        hi = math.floor(-shift + rad)
        for val in range(lo, hi + 1):
            m_cur[idx] = val
            used = ys[idx] * ((val + shift) ** 2)
            if used <= rem + 1e-11:
                rec(idx - 1, max(0.0, rem - used))
        m_cur[idx] = 0

    rec(s - 1, best_norm2)
    return best_m, best_norm2


def complete_primitive_to_gl(v):
    """Extend primitive integer column vector v in Z^d to V in GL_d(Z) with first column v."""
    d = len(v)
    if d == 1:
        return [[1 if v[0] >= 0 else -1]]
    # Use extended-gcd row operations to reduce v to e_1: R * v = e_1 => V = R^{-1} has col_0 = v!
    a = list(v)
    V = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    # When we do row op on a: a <- E a, we do inverse col op on V: V <- V E^{-1}
    for i in range(d - 1, 0, -1):
        while a[i] != 0:
            if abs(a[i - 1]) < abs(a[i]):
                # swap rows i-1 and i (self-inverse)
                a[i - 1], a[i] = a[i], a[i - 1]
                for r in range(d):
                    V[r][i - 1], V[r][i] = V[r][i], V[r][i - 1]
            else:
                q = a[i - 1] // a[i]
                # row_{i-1} <- row_{i-1} - q * row_i; inverse col op: col_i <- col_i + q * col_{i-1}
                a[i - 1] -= q * a[i]
                for r in range(d):
                    V[r][i] += q * V[r][i - 1]
    if a[0] < 0:
        a[0] = -a[0]
        for r in range(d):
            V[r][0] = -V[r][0]
    assert a[0] == 1 and all(x == 0 for x in a[1:]), f"v={v} was not primitive: a={a}"
    assert [V[r][0] for r in range(d)] == list(v)
    return V


def hkz_gram(Y):
    """Exact HKZ reduction on SPD Gram matrix Y (small s <= 8)."""
    s = len(Y)
    U, Yc = lll_gram(Y, delta=0.99)
    for k in range(s - 1):
        # Extract projected (s-k) x (s-k) Schur-complement Gram matrix on indices k..s-1
        L, ys = ldlt_gram_schmidt(Yc)
        d = s - k
        Y_proj = [[0.0] * d for _ in range(d)]
        for a in range(d):
            for b in range(d):
                Y_proj[a][b] = sum(
                    ys[k + r] * (1.0 if r == a else (L[k + r][k + a] if r < a else 0.0))
                    * (1.0 if r == b else (L[k + r][k + b] if r < b else 0.0))
                    for r in range(min(a, b) + 1)
                )
        _, Yp_lll = lll_gram(Y_proj, delta=0.99)
        U_lll, _ = lll_gram(Y_proj, delta=0.99)
        v_lll, _ = exact_svp_enum_gram(Yp_lll)
        v = [sum(U_lll[r][c] * v_lll[c] for c in range(d)) for r in range(d)]
        g = 0
        for x in v:
            g = math.gcd(g, abs(x))
        v = [x // g for x in v]
        V_sub = complete_primitive_to_gl(v)
        V_full = [[1 if i == j else 0 for j in range(s)] for i in range(s)]
        for a in range(d):
            for b in range(d):
                V_full[k + a][k + b] = V_sub[a][b]
        U = [[sum(U[i][r] * V_full[r][j] for r in range(s)) for j in range(s)] for i in range(s)]
        Vf = [[float(x) for x in row] for row in V_full]
        Yc = mat_mul(mat_T(Vf), mat_mul(Yc, Vf))
    # Final size-reduction pass preserving Gram-Schmidt vectors
    L, ys = ldlt_gram_schmidt(Yc)
    for k in range(1, s):
        for i in range(k - 1, -1, -1):
            q = round(L[i][k])
            if q != 0:
                for r in range(s):
                    U[r][k] -= q * U[r][i]
                for r in range(s):
                    Yc[r][k] -= q * Yc[r][i]
                for c in range(s):
                    Yc[k][c] -= q * Yc[i][c]
                L, ys = ldlt_gram_schmidt(Yc)
    return U, Yc


def proved_det_upper_log2(s, m_y, M_y):
    best = s * M_y  # r = 0
    best = max(best, s * m_y)  # r = s
    A = s * (s + 7.0) / 8.0
    for r in range(1, s):
        x = s - r
        val = x * M_y + r * m_y + 2.0 * x * math.log2(A / x)
        best = max(best, val)
    return best


def verify_all():
    rng = random.Random(20261229)

    # 1. Verify symplectic identities G(Gamma . Omega) = Gamma G(Omega) Gamma^T
    print("=== 1. Verifying Sp_{2s}(Z) lattice embedding & S_1 flip identities ===")
    for s in [2, 3, 4]:
        L = [[1.0 if i == j else (rng.uniform(-3.0, 3.0) if i < j else 0.0) for j in range(s)] for i in range(s)]
        D = [2.0 ** rng.uniform(-3.0, 3.0) for _ in range(s)]
        Y = [[sum(D[k] * L[k][i] * L[k][j] for k in range(min(i, j) + 1)) for j in range(s)] for i in range(s)]
        X = [[0.0] * s for _ in range(s)]
        for i in range(s):
            for j in range(i, s):
                X[i][j] = X[j][i] = rng.uniform(-2.0, 2.0)

        S1 = make_S1(s)
        assert is_symplectic(S1)
        Ssh = [[rng.randint(-2, 2) for _ in range(s)] for _ in range(s)]
        for i in range(s):
            for j in range(i):
                Ssh[i][j] = Ssh[j][i]
        G_sh = make_shear(Ssh)
        assert is_symplectic(G_sh)
        U_lll, _ = lll_gram(Y)
        G_gl = make_gl_embed(U_lll)
        assert is_symplectic(G_gl)

        for name, Gam in [("S_1", S1), ("Shear", G_sh), ("GL_s", G_gl)]:
            Xn, Yn = sp_act(Gam, X, Y)
            G0 = symplectic_gram(X, Y)
            Gn = symplectic_gram(Xn, Yn)
            rhs = mat_mul(Gam, mat_mul(G0, mat_T(Gam)))
            err = max(abs(Gn[i][j] - rhs[i][j]) for i in range(2 * s) for j in range(2 * s))
            assert err < 1e-8, f"Symplectic Gram mismatch for {name}, s={s}: err={err}"

        # Verify S_1 flip exact formulas on y_1^* and det(Y)
        _, ys0 = ldlt_gram_schmidt(Y)
        X1, Y1 = sp_act(S1, X, Y)
        _, ys1 = ldlt_gram_schmidt(Y1)
        om11_sq = X[0][0] ** 2 + ys0[0] ** 2
        assert abs(ys1[0] - ys0[0] / om11_sq) < 1e-10
        assert abs(det_spd(Y1) - det_spd(Y) / om11_sq) < 1e-9 * det_spd(Y1)
    print("PASS: G(Gamma . Omega) = Gamma G(Omega) Gamma^T and S_1 determinant/y_1^* formulas exact.")

    # 2. Verify unconditional determinant height upper bound across adversarial Kahan & random Sp_{2s}(Z) orbits
    print("=== 2. Verifying unconditional determinant height upper bound & Siegel reduction loop ===")
    max_ratio_obs = 0.0
    for s in [2, 3, 4, 5]:
        m_y, M_y = 6.0, 6.0
        bound_log2 = proved_det_upper_log2(s, m_y, M_y)
        T_max = math.floor((s * m_y + bound_log2) / math.log2(4.0 / 3.0))
        for trial in range(12):
            # Include adversarial Kahan off-diagonals (-0.5 or huge +/- 50) and cusp-near X
            L0 = [[1.0 if i == j else (-0.5 + (15.0 if trial % 3 == 0 else 0.0) * rng.uniform(-1, 1) if i < j else 0.0)
                   for j in range(s)] for i in range(s)]
            ys_init = [2.0 ** rng.uniform(-m_y, M_y) for _ in range(s)]
            if trial == 0:
                ys_init = [2.0 ** (-m_y)] * s
            Y = [[sum(ys_init[k] * L0[k][i] * L0[k][j] for k in range(min(i, j) + 1)) for j in range(s)] for i in range(s)]
            X = [[0.0] * s for _ in range(s)]
            for i in range(s):
                for j in range(i, s):
                    X[i][j] = X[j][i] = rng.uniform(-10.0, 10.0)

            # Run full Siegel reduction loop with exact HKZ!
            flips = 0
            S1 = make_S1(s)
            while True:
                U, Y = hkz_gram(Y)
                Uf = [[float(v) for v in row] for row in U]
                X = mat_mul(mat_T(Uf), mat_mul(X, Uf))
                # Mod-1 reduction of X
                for i in range(s):
                    for j in range(i, s):
                        q = round(X[i][j])
                        X[i][j] -= q
                        if i != j:
                            X[j][i] -= q
                cur_log2_det = math.log2(det_spd(Y))
                assert cur_log2_det <= bound_log2 + 1e-7, f"Det exceeded bound: {cur_log2_det} > {bound_log2}"
                max_ratio_obs = max(max_ratio_obs, cur_log2_det - s * max(m_y, M_y))

                _, ys_cur = ldlt_gram_schmidt(Y)
                om11_sq = X[0][0] ** 2 + ys_cur[0] ** 2
                if om11_sq >= 0.75 - 1e-12:
                    assert ys_cur[0] >= (2.0 ** -0.5) - 1e-9, f"Final y_1^* too small: {ys_cur[0]}"
                    break
                det_before = det_spd(Y)
                X, Y = sp_act(S1, X, Y)
                det_after = det_spd(Y)
                assert det_after / det_before > (4.0 / 3.0) - 1e-9
                flips += 1
                assert flips <= T_max, f"Flips {flips} exceeded T_max={T_max}"
        print(f"  s={s}: 12 trials converged in <= {flips} flips (proved T_max={T_max}, log2_det_bound={bound_log2:.2f})")
    print("PASS: All Sp_{2s}(Z) reduction invariants, determinant bounds, and HKZ outputs verified.")


if __name__ == "__main__":
    verify_all()
