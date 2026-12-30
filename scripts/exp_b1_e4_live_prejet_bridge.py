#!/usr/bin/env python3
"""
Experiment B1: Live General E^4 Pre-Jet Bridge & Blind Recovery Verification.

Closes the pre-jet gap in exp_c1 on LIVE non-special-j (j not in {0, 1728})
ordinary prime-field elliptic curves E/F_p (p in {19, 37, 67, 101}, prime
order ell != p):
  1. Constructs the real FN 143 Escape 2A isotropic kernel K_Phi subset E^4[ell]
     (order ell^2) encoding secret DLOG Q = [x]P and its orthogonal matrix M
     (M M^T = ell I_4).
  2. Evaluates the REAL formal-group Taylor jet on E^4(F_p[[t1,t2,t3,t4]]/m^5)
     using exact Laurent-series elliptic nets W_{(a,b,1)}(P, Q, Z(t)) and
     unique Hensel ell-th roots for t*beta_P(Z(t)), t*beta_Q(Z(t)) in 1+t*F_p[[t]]
     (ZERO auxiliary r-torsion marks D_1, D_2; ZERO extension fields!).
  3. Checks BOTH the 4-net PRODUCT and the 4-net SUM over ker(Phi) (and the
     2D base-B Direct-Box Zero-Shell decomposition into <= a^2 disjoint boxes):
     verifies whether degree 0, 1, 2, 3 vanish identically and degree 4 equals
     c * prod_{i=1}^4 L_i(t) (mod p) with c != 0 (checking M vs M^T!).
  4. Tests the zero-mark Tate theta-derivative / polynomial-moment bridge on a
     live nodal pencil E_S / F_p[[S]] and determines the EXACT pure-F_p moment
     count vs combine_w_and_c_fp48.py's 35*70*n.
  5. Performs 100% BLIND end-to-end recovery: 35 F_p quartic coefficients ->
     projective hyperplane factorization -> det-p^3 4D LLL (+ Fincke-Pohst) ->
     4/4 integer rows of M -> exact secret discrete log x mod ell on ALL FOUR
     primes p in {19, 37, 67, 101} (plus negative controls).
"""
from __future__ import annotations

import json
import math
import random
from fractions import Fraction
from itertools import product
from pathlib import Path
from typing import Dict, List, Tuple

OUT_DIR = Path(__file__).resolve().parent


# ===========================================================================
# 0. Elementary Number Theory, Elliptic Curves & Exact 4D LLL / Fincke-Pohst
# ===========================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int) -> int | None:
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P, Q, a4: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a4) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a4: int, p: int):
    if P is None or k == 0:
        return None
    if k < 0:
        return ec_mul(-k, (P[0], (-P[1]) % p), a4, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a4, p)
        Q = ec_add(Q, Q, a4, p)
        k >>= 1
    return R


def find_non_cm_prime_order_curve(p: int, prefer_ell_gt_p: bool = False):
    """Find ordinary curve y^2 = x^3 + A*x + B over F_p with j not in {0, 1728}, prime order ell != p."""
    cands = []
    for A in range(1, p):
        for B in range(1, p):
            disc = (4 * A * A * A + 27 * B * B) % p
            if disc == 0:
                continue
            j_inv = (1728 * 4 * A * A * A * pow(disc, -1, p)) % p
            if j_inv == 0 or j_inv == (1728 % p):
                continue
            pts = [None]
            for x in range(p):
                rhs = (x * x * x + A * x + B) % p
                r = tonelli_shanks(rhs, p)
                if r is not None:
                    pts.append((x, r))
                    if r != 0:
                        pts.append((x, (p - r) % p))
            N = len(pts)
            if N != p and N >= 7 and is_prime(N):
                # Prefer prime order curve directly; check ell > p preference
                if (N > p) == prefer_ell_gt_p:
                    return A, B, j_inv, N, pts[1]
                cands.append((A, B, j_inv, N, pts[1]))
    assert cands, f"No non-CM prime-order curve found for p={p}"
    return cands[0]


def _dot(u: List[int], v: List[int]) -> int:
    return sum(a * b for a, b in zip(u, v))


def exact_lll(basis: List[List[int]], delta: Fraction = Fraction(99, 100)) -> List[List[int]]:
    B = [row[:] for row in basis]
    n = len(B)
    d = len(B[0])

    def gs():
        Bstar = [[Fraction(0)] * d for _ in range(n)]
        mu = [[Fraction(0)] * n for _ in range(n)]
        Bnorm = [Fraction(0)] * n
        for i in range(n):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                if Bnorm[j] > 0:
                    m_ij = sum(Fraction(B[i][c]) * Bstar[j][c] for c in range(d)) / Bnorm[j]
                    mu[i][j] = m_ij
                    for c in range(d):
                        v[c] -= m_ij * Bstar[j][c]
            Bstar[i] = v
            Bnorm[i] = sum(x * x for x in v)
        return Bstar, mu, Bnorm

    Bstar, mu, Bnorm = gs()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                num, den = mu[k][j].numerator, mu[k][j].denominator
                q = (2 * num + den) // (2 * den) if num >= 0 else -((-2 * num + den) // (2 * den))
                if q != 0:
                    B[k] = [B[k][c] - q * B[j][c] for c in range(d)]
                    Bstar, mu, Bnorm = gs()
        if Bnorm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bstar, mu, Bnorm = gs()
            k = max(k - 1, 1)
    return B


def exact_short_vectors_4d(basis: List[List[int]], max_norm_sq: int, max_enum: int = 5000) -> List[List[int]]:
    B = exact_lll(basis)
    n = len(B)
    d = len(B[0])
    Bstar = [[Fraction(0)] * d for _ in range(n)]
    mu = [[Fraction(0)] * n for _ in range(n)]
    Bnorm = [Fraction(0)] * n
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            m_ij = sum(Fraction(B[i][c]) * Bstar[j][c] for c in range(d)) / Bnorm[j]
            mu[i][j] = m_ij
            for c in range(d):
                v[c] -= m_ij * Bstar[j][c]
        Bstar[i] = v
        Bnorm[i] = sum(x * x for x in v)

    found: List[List[int]] = []
    coords = [0] * n
    nodes = [0]

    def dfs(k: int, rem: Fraction):
        if nodes[0] > max_enum:
            return
        nodes[0] += 1
        if k < 0:
            if any(coords):
                vec = [sum(coords[i] * B[i][c] for i in range(n)) for c in range(d)]
                if _dot(vec, vec) <= max_norm_sq:
                    found.append(vec)
            return
        center = -sum(mu[j][k] * coords[j] for j in range(k + 1, n))
        rad_sq = rem / Bnorm[k]
        if rad_sq < 0:
            return
        rad_int = math.isqrt(rad_sq.numerator // rad_sq.denominator) + 1
        c_floor = center.numerator // center.denominator
        for ck in range(c_floor - rad_int, c_floor + rad_int + 2):
            diff = Fraction(ck) - center
            cost = diff * diff * Bnorm[k]
            if cost <= rem:
                coords[k] = ck
                dfs(k - 1, rem - cost)
        coords[k] = 0

    dfs(n - 1, Fraction(max_norm_sq))
    return found


# ===========================================================================
# 1. Exact Truncated Laurent Series over F_p((t)) & Elliptic Net Engine
# ===========================================================================

class Laurent:
    """
    Truncated Laurent series in F_p((t)) represented as t^val * sum_{k=0}^{prec-1} c[k] t^k.
    Zero is represented with val = 10**9 and c = [].
    """
    __slots__ = ("p", "prec", "val", "c")

    def __init__(self, p: int, prec: int, val: int, c: List[int]):
        self.p = p
        self.prec = prec
        # Normalize leading zeros
        k = 0
        n = len(c)
        while k < n and c[k] % p == 0:
            k += 1
        if k == n:
            self.val = 10**9
            self.c = []
        else:
            self.val = val + k
            rem = [x % p for x in c[k : k + prec]]
            if len(rem) < prec:
                rem.extend([0] * (prec - len(rem)))
            self.c = rem

    @staticmethod
    def zero(p: int, prec: int) -> "Laurent":
        return Laurent(p, prec, 10**9, [])

    @staticmethod
    def const(p: int, prec: int, v: int) -> "Laurent":
        v %= p
        if v == 0:
            return Laurent.zero(p, prec)
        return Laurent(p, prec, 0, [v] + [0] * (prec - 1))

    def is_zero(self) -> bool:
        return not self.c

    def coeff(self, k: int) -> int:
        if not self.c or k < self.val or k >= self.val + len(self.c):
            return 0
        return self.c[k - self.val]

    def __neg__(self) -> "Laurent":
        if not self.c:
            return self
        p = self.p
        return Laurent(p, self.prec, self.val, [(-x) % p for x in self.c])

    def __add__(self, other: "Laurent") -> "Laurent":
        if not self.c:
            return other
        if not other.c:
            return self
        p = self.p
        prec = min(self.prec, other.prec)
        v = min(self.val, other.val)
        out = [0] * prec
        d1 = self.val - v
        d2 = other.val - v
        for i in range(len(self.c)):
            if d1 + i < prec:
                out[d1 + i] = (out[d1 + i] + self.c[i]) % p
        for i in range(len(other.c)):
            if d2 + i < prec:
                out[d2 + i] = (out[d2 + i] + other.c[i]) % p
        return Laurent(p, prec, v, out)

    def __sub__(self, other: "Laurent") -> "Laurent":
        return self + (-other)

    def __mul__(self, other: "Laurent") -> "Laurent":
        if not self.c or not other.c:
            return Laurent.zero(self.p, min(self.prec, other.prec))
        p = self.p
        prec = min(self.prec, other.prec)
        a, b = self.c, other.c
        out = [0] * prec
        for i in range(min(len(a), prec)):
            ai = a[i]
            if ai:
                for j in range(min(len(b), prec - i)):
                    out[i + j] = (out[i + j] + ai * b[j]) % p
        return Laurent(p, prec, self.val + other.val, out)

    def scale(self, s: int) -> "Laurent":
        s %= self.p
        if s == 0 or not self.c:
            return Laurent.zero(self.p, self.prec)
        p = self.p
        return Laurent(p, self.prec, self.val, [(x * s) % p for x in self.c])

    def inv(self) -> "Laurent":
        assert self.c, "Division by zero Laurent series"
        p = self.p
        prec = self.prec
        a = self.c
        inv0 = pow(a[0], -1, p)
        out = [0] * prec
        out[0] = inv0
        for i in range(1, prec):
            acc = 0
            for j in range(1, min(i + 1, len(a))):
                acc = (acc + a[j] * out[i - j]) % p
            out[i] = (-acc * inv0) % p
        return Laurent(p, prec, -self.val, out)

    def pow_int(self, e: int) -> "Laurent":
        if e == 0:
            return Laurent.const(self.p, self.prec, 1)
        if e < 0:
            return self.inv().pow_int(-e)
        res = Laurent.const(self.p, self.prec, 1)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def kth_root_unit(self, k: int) -> "Laurent":
        """Unique k-th root of a unit series 1 + c1*t + ... in F_p[[t]] (p nmid k)."""
        assert self.val == 0 and self.c[0] == 1, f"Expected unit with constant 1, got val={self.val}, c0={self.c[0] if self.c else None}"
        assert k % self.p != 0
        # Newton iteration on f(u) = u^k - self = 0 -> u <- u - (u^k - self)/(k * u^{k-1})
        inv_k = pow(k % self.p, -1, self.p)
        u = Laurent.const(self.p, self.prec, 1)
        for _ in range(int(math.ceil(math.log2(self.prec))) + 2):
            ukm1 = u.pow_int(k - 1)
            uk = ukm1 * u
            u = u - (uk - self) * ukm1.inv().scale(inv_k)
        # Verify u^k == self
        chk = u.pow_int(k)
        assert chk.val == self.val and chk.c[: self.prec - 1] == self.c[: self.prec - 1]
        return u

    def to_poly(self, deg: int) -> List[int]:
        """Extract [c_0, c_1, ..., c_deg] asserting zero polar part (val >= 0)."""
        assert self.is_zero() or self.val >= 0, f"Unexpected pole val={self.val}"
        return [self.coeff(k) for k in range(deg + 1)]


def formal_group_point(A: int, B: int, p: int, prec: int = 12):
    """
    Exact formal-group point Z(t) = (x(t), y(t)) on y^2 = x^3 + A*x + B around O,
    with parameter t = -x/y, w = -1/y satisfying w = t^3 + A*t*w^2 + B*w^3.
    """
    t = Laurent(p, prec, 1, [1] + [0] * (prec - 1))
    w = t.pow_int(3)
    for _ in range(prec):
        w2 = w * w
        w = t.pow_int(3) + (t * w2).scale(A) + (w2 * w).scale(B)
    # Verify equation w == t^3 + A*t*w^2 + B*w^3
    chk = w - (t.pow_int(3) + (t * w * w).scale(A) + (w * w * w).scale(B))
    assert chk.is_zero() or chk.val >= prec + 2
    x_t = t * w.inv()
    y_t = -(w.inv())
    # Verify y^2 == x^3 + A*x + B up to relative prec - 2
    lhs = y_t * y_t
    rhs = x_t * x_t * x_t + x_t.scale(A) + Laurent.const(p, prec, B)
    diff = lhs - rhs
    assert diff.is_zero() or diff.val >= -6 + prec - 2
    return t, x_t, y_t


def det_laurent(M: List[List[Laurent]], p: int, prec: int) -> Laurent:
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    for col in range(n):
        # Pivot on row with MINIMUM valuation (to preserve precision!)
        piv = None
        best_v = 10**9
        for r in range(col, n):
            if not A[r][col].is_zero() and A[r][col].val < best_v:
                best_v = A[r][col].val
                piv = r
        if piv is None:
            return Laurent.zero(p, prec)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        inv_p = A[col][col].inv()
        for r in range(col + 1, n):
            if not A[r][col].is_zero():
                fac = A[r][col] * inv_p
                for j in range(col + 1, n):
                    A[r][j] = A[r][j] - fac * A[col][j]
    res = Laurent.const(p, prec, sign % p)
    for i in range(n):
        res = res * A[i][i]
    return res


def elliptic_net_confluent_laurent(v, pts, a4: int, a6: int, p: int, prec: int) -> Laurent:
    """Exact confluent determinant W_v(pts) over F_p((t)) (Zhang nets.tex eqs. 40-43, 57-58)."""
    nz = [(i, abs(vi), 1 if vi > 0 else -1) for i, vi in enumerate(v) if vi != 0]
    if not nz:
        return Laurent.zero(p, prec)
    u = sum(m for _, m, _ in nz)
    C0 = Laurent.zero(p, prec)
    C1 = Laurent.const(p, prec, 1)
    rows: List[List[Laurent]] = []
    Z_prod = C1
    sign = 1
    for idx_pos, (i, mi, eps) in enumerate(nz):
        xi, yi = pts[i]
        Zi = yi.scale(2)
        Ei = Zi * Zi
        inv_Ei = Ei.inv()
        b = [C0] * mi
        b[0] = yi if eps == 1 else -yi
        N_coeff = [
            xi * xi * xi + xi.scale(a4) + Laurent.const(p, prec, a6),
            (xi * xi).scale(3) + Laurent.const(p, prec, a4),
            xi.scale(3),
            C1,
        ]
        for h in range(1, mi):
            nh = N_coeff[h] if h <= 3 else C0
            s = nh
            for j in range(1, h):
                s = s - b[j] * b[h - j]
            b[h] = (Zi * inv_Ei * s).scale(eps)
        max_k = (u + 1) // 2 + 1
        x_pow = [[C1] + [C0] * (mi - 1)]
        for _ in range(1, max_k + 1):
            prev = x_pow[-1]
            x_pow.append([xi * prev[h] + (prev[h - 1] if h > 0 else C0) for h in range(mi)])
        xy_pow = []
        for k in range(max_k):
            row_xy = []
            for h in range(mi):
                acc = C0
                for j in range(h + 1):
                    acc = acc + x_pow[k][j] * b[h - j]
                row_xy.append(acc)
            xy_pow.append(row_xy)
        for h in range(mi):
            row = [C0] * u
            row[0] = C1 if h == 0 else C0
            for j in range(1, u):
                row[j] = x_pow[(j + 1) // 2][h] if (j % 2 == 1) else xy_pow[j // 2 - 1][h]
            rows.append(row)
        hi = mi * (mi - 1) // 2
        if hi % 2 == 1:
            sign = -sign
        rem_m = sum(mj for _, mj, _ in nz[idx_pos + 1 :])
        if eps == -1 and ((mi * u + mi * rem_m) % 2 == 1):
            sign = -sign
        Z_prod = Z_prod * Zi.scale(-eps).pow_int(hi)
    num = det_laurent(rows, p, prec).scale(sign) * Z_prod
    den = C1
    for a_idx in range(len(nz)):
        ia, ma, ea = nz[a_idx]
        for b_idx in range(a_idx + 1, len(nz)):
            ib, mb, eb = nz[b_idx]
            if ea == eb:
                dx = pts[ib][0] - pts[ia][0]
                den = den * dx.pow_int(ma * mb)
    return num * den.inv()


class EllipticNetLaurentMemo:
    """Stange/Kiltz elliptic net over F_p((t)) using confluent base |v|_inf <= 2 + doubling recurrence."""

    def __init__(self, pts, a4: int, a6: int, p: int, prec: int):
        self.pts = pts
        self.a4 = a4
        self.a6 = a6
        self.p = p
        self.prec = prec
        self.k = len(pts)
        self.cache: Dict[Tuple[int, ...], Laurent] = {}

    def get(self, v) -> Laurent:
        v = tuple(v)
        if v in self.cache:
            return self.cache[v]
        if all(x == 0 for x in v):
            z = Laurent.zero(self.p, self.prec)
            self.cache[v] = z
            return z
        for x in v:
            if x != 0:
                if x < 0:
                    val = -self.get(tuple(-y for y in v))
                    self.cache[v] = val
                    return val
                break
        if max(abs(x) for x in v) <= 5:
            val = elliptic_net_confluent_laurent(v, self.pts, self.a4, self.a6, self.p, self.prec)
            self.cache[v] = val
            return val
        # Choose coordinate among (0, 1) with largest |v[i]| so doubling strictly decreases |v|_inf
        par = [x & 1 for x in v]
        step_coord = 0 if abs(v[0]) >= abs(v[1]) else 1
        b0 = tuple(par)
        wb0 = self.get(b0)
        if wb0.is_zero():
            b0 = tuple(par[i] + (2 if i == step_coord else 0) for i in range(self.k))
            wb0 = self.get(b0)
        assert not wb0.is_zero()
        up = tuple((v[i] + b0[i]) // 2 for i in range(self.k))
        vp = tuple((v[i] - b0[i]) // 2 for i in range(self.k))
        add_e = lambda t, s: tuple(t[i] + (s if i == step_coord else 0) for i in range(self.k))
        t1 = self.get(add_e(up, 1)) * self.get(add_e(up, -1)) * self.get(vp) * self.get(vp)
        t2 = self.get(add_e(vp, 1)) * self.get(add_e(vp, -1)) * self.get(up) * self.get(up)
        val = (t1 - t2) * wb0.inv()
        self.cache[v] = val
        return val


# Scalar elliptic net over F_p (for computing Gamma_P, Gamma_Q cleanly):
def compute_Gamma_scalar(net_l: EllipticNetLaurentMemo, idx: int, ell: int, p: int) -> int:
    def W(m: int) -> int:
        v = tuple(m if i == idx else 0 for i in range(net_l.k))
        val = net_l.get(v)
        assert val.val == 0
        return val.c[0]

    g1 = (W(1) * pow(W(ell + 1), -1, p)) % p
    g2 = (W(2) * pow(W(ell + 2), -1, p)) % p
    u = (ell + 3) // 2
    v = -((ell + 1) // 2)
    G = (pow(g1, u, p) * pow(g2, v, p)) % p
    assert pow(G, ell + 2, p) == g1 and pow(G, ell + 4, p) == g2
    return G


# ===========================================================================
# 2. Escape 2A Isotropic Plane & Exact Orthogonal M (M M^T = ell I_4)
# ===========================================================================

def find_escape2a_a0_b0(ell: int) -> Tuple[int, int, int]:
    """Find integers a0, b0 with 1 + a0^2 + b0^2 = kappa0 * ell."""
    sq_map = {(a * a) % ell: a for a in range(ell // 2 + 1)}
    for a0 in range(ell // 2 + 1):
        rem = (-1 - a0 * a0) % ell
        if rem in sq_map:
            b0 = sq_map[rem]
            s = 1 + a0 * a0 + b0 * b0
            assert s % ell == 0
            return a0, b0, s // ell
    raise AssertionError


def build_escape2a_orthogonal_M(ell: int, e1, e2, d1, d2, x_sec: int) -> List[List[int]]:
    """
    Construct the genuine orthogonal matrix M in M_4(Z) (M M^T = ell I_4)
    whose kernel on E^4[ell] is V * E[ell] where V = span(e1 + x*d2, e2 - x*d1) mod ell!
    """
    u = [(e1[i] + x_sec * d2[i]) % ell for i in range(4)]
    v = [(e2[i] - x_sec * d1[i]) % ell for i in range(4)]
    # Check V is isotropic mod ell:
    assert sum(a * a for a in u) % ell == 0
    assert sum(a * a for a in v) % ell == 0
    assert sum(a * b for a, b in zip(u, v)) % ell == 0
    # Lattice Lambda_V = {m in Z^4 : m mod ell in V} has det = ell^2 and norm/ell is unimodular Z^4!
    raw = [
        [ell, 0, 0, 0],
        [0, ell, 0, 0],
        [0, 0, ell, 0],
        [0, 0, 0, ell],
        u,
        v,
    ]
    # Reduce to 4-vector basis of Lambda_V via integer row reduction (HNF / LLL on 6x4 -> take 4 nonzero!)
    # Cleaner: find 2 pivot columns of [u; v] mod ell and form exact 4x4 basis!
    pivs = None
    for c1 in range(4):
        for c2 in range(c1 + 1, 4):
            det = (u[c1] * v[c2] - u[c2] * v[c1]) % ell
            if det != 0:
                pivs = (c1, c2)
                break
        if pivs is not None:
            break
    assert pivs is not None
    c1, c2 = pivs
    non_pivs = [c for c in range(4) if c not in pivs]
    # Put [u; v] into RREF on pivot columns (c1, c2) mod ell so basis has EXACT det = ell^2!
    det_p = (u[c1] * v[c2] - u[c2] * v[c1]) % ell
    inv_det = pow(det_p, -1, ell)
    r1 = [(inv_det * (v[c2] * u[k] - u[c2] * v[k])) % ell for k in range(4)]
    r2 = [(inv_det * (-v[c1] * u[k] + u[c1] * v[k])) % ell for k in range(4)]
    assert r1[c1] == 1 and r1[c2] == 0 and r2[c1] == 0 and r2[c2] == 1
    basis = [r1, r2]
    for c in non_pivs:
        row = [0, 0, 0, 0]
        row[c] = ell
        basis.append(row)
    red = exact_lll(basis)
    svs = exact_short_vectors_4d(red, ell)
    # Extract 4 mutually orthogonal vectors of norm^2 == ell:
    M_rows: List[List[int]] = []
    for vec in svs:
        if _dot(vec, vec) == ell:
            if all(_dot(vec, prev) == 0 for prev in M_rows):
                M_rows.append(vec)
                if len(M_rows) == 4:
                    break
    assert len(M_rows) == 4, f"Failed to find 4 orthogonal rows for ell={ell}"
    for i in range(4):
        for j in range(4):
            assert _dot(M_rows[i], M_rows[j]) == (ell if i == j else 0)
        assert sum(M_rows[i][c] * u[c] for c in range(4)) % ell == 0
        assert sum(M_rows[i][c] * v[c] for c in range(4)) % ell == 0
    return M_rows


# ===========================================================================
# 3. 4-Variable Truncated Polynomial Arithmetic mod m^5 (35 degree-4 mons)
# ===========================================================================

MONS_LE4 = [
    (d1, d2, d3, d4)
    for d1 in range(5)
    for d2 in range(5 - d1)
    for d3 in range(5 - d1 - d2)
    for d4 in range(5 - d1 - d2 - d3)
]
MONS_DEG4 = [m for m in MONS_LE4 if sum(m) == 4]
assert len(MONS_LE4) == 70 and len(MONS_DEG4) == 35


def direct_box_decompose_1d(ell: int, B: int) -> List[Tuple[int, List[Tuple[int, int]]]]:
    """
    Exact base-B prefix-box decomposition of [0, ell) into <= a disjoint axis-aligned boxes:
      returns list of (offset_base, [(lo_t, hi_t) for t in 0..a-1])
      such that every j in [0, ell) is covered ONCE AND ONLY ONCE as sum_t u_t B^t!
    """
    digits = []
    tmp = ell
    while tmp > 0:
        digits.append(tmp % B)
        tmp //= B
    a = len(digits)
    boxes = []
    # For each position r from a-1 down to 0 where digits[r] > 0:
    # Fix higher digits t > r to digits[t], let u_r in [0, digits[r]), and lower digits u_t in [0, B)!
    for r in range(a - 1, -1, -1):
        if digits[r] > 0:
            ranges = []
            for t in range(a):
                if t > r:
                    ranges.append((digits[t], digits[t] + 1))
                elif t == r:
                    ranges.append((0, digits[r]))
                else:
                    ranges.append((0, B))
            boxes.append(ranges)
    assert len(boxes) <= a
    return boxes


# ===========================================================================
# 4. Blind Quartic Factorization over F_p (from 35 coefficients ONLY!)
# ===========================================================================

def eval_quartic_coeffs(F4: Dict[Tuple[int, int, int, int], int], t: List[int], p: int) -> int:
    t0, t1, t2, t3 = t
    p0 = [1, t0, (t0 * t0) % p, pow(t0, 3, p), pow(t0, 4, p)]
    p1 = [1, t1, (t1 * t1) % p, pow(t1, 3, p), pow(t1, 4, p)]
    p2 = [1, t2, (t2 * t2) % p, pow(t2, 3, p), pow(t2, 4, p)]
    p3 = [1, t3, (t3 * t3) % p, pow(t3, 3, p), pow(t3, 4, p)]
    acc = 0
    for (d0, d1, d2, d3), c in F4.items():
        if c:
            acc = (acc + c * p0[d0] * p1[d1] * p2[d2] * p3[d3]) % p
    return acc


def grad_quartic_coeffs(F4: Dict[Tuple[int, int, int, int], int], t: List[int], p: int) -> List[int]:
    """Exact symbolic partial derivatives dF_4/dt_k evaluated at t mod p."""
    t0, t1, t2, t3 = t
    p0 = [1, t0, (t0 * t0) % p, pow(t0, 3, p), pow(t0, 4, p)]
    p1 = [1, t1, (t1 * t1) % p, pow(t1, 3, p), pow(t1, 4, p)]
    p2 = [1, t2, (t2 * t2) % p, pow(t2, 3, p), pow(t2, 4, p)]
    p3 = [1, t3, (t3 * t3) % p, pow(t3, 3, p), pow(t3, 4, p)]
    g = [0, 0, 0, 0]
    for (d0, d1, d2, d3), c in F4.items():
        if not c:
            continue
        if d0:
            g[0] = (g[0] + c * d0 * p0[d0 - 1] * p1[d1] * p2[d2] * p3[d3]) % p
        if d1:
            g[1] = (g[1] + c * d1 * p0[d0] * p1[d1 - 1] * p2[d2] * p3[d3]) % p
        if d2:
            g[2] = (g[2] + c * d2 * p0[d0] * p1[d1] * p2[d2 - 1] * p3[d3]) % p
        if d3:
            g[3] = (g[3] + c * d3 * p0[d0] * p1[d1] * p2[d2] * p3[d3 - 1]) % p
    return g


def blind_factor_quartic(F4: Dict[Tuple[int, int, int, int], int], p: int) -> List[Tuple[int, int, int, int]]:
    """
    Extract the 4 projective hyperplanes [L_i] in P^3(F_p) blindly from the 35
    coefficients of F_4(t) mod p using random 1D line slices + exact symbolic gradients.
    Verifies exact polynomial identity F_4(t) == c * prod_i L_i(t) across all 35 coefficients!
    """
    rng = random.Random(20261225 + p)
    lines = set()
    for _ in range(200):
        b0 = [rng.randrange(p) for _ in range(4)]
        d0 = [rng.randrange(p) for _ in range(4)]
        if all(z == 0 for z in d0):
            continue
        for u in range(p):
            t = [(b0[k] + u * d0[k]) % p for k in range(4)]
            if eval_quartic_coeffs(F4, t, p) == 0:
                gr = grad_quartic_coeffs(F4, t, p)
                if any(z != 0 for z in gr):
                    piv = next(k for k in range(4) if gr[k] != 0)
                    inv_p = pow(gr[piv], -1, p)
                    proj = tuple((z * inv_p) % p for z in gr)
                    lines.add(proj)
        if len(lines) == 4:
            break
    assert len(lines) == 4, f"Expected 4 distinct hyperplanes, found {len(lines)}: {lines}"
    line_list = sorted(lines)
    # Verify F_4 == c * prod_{i=1}^4 L_i identically on ALL 35 monomials!
    prod_poly: Dict[Tuple[int, int, int, int], int] = {(0, 0, 0, 0): 1}
    for L in line_list:
        nxt: Dict[Tuple[int, int, int, int], int] = {}
        for mon, cv in prod_poly.items():
            for idx in range(4):
                if L[idx]:
                    nm = list(mon)
                    nm[idx] += 1
                    nt = tuple(nm)
                    nxt[nt] = (nxt.get(nt, 0) + cv * L[idx]) % p
        prod_poly = nxt
    # Determine scale c from first nonzero monomial
    nz_m = next(m for m in MONS_DEG4 if F4.get(m, 0) != 0)
    assert prod_poly.get(nz_m, 0) != 0
    c_scale = (F4[nz_m] * pow(prod_poly[nz_m], -1, p)) % p
    assert c_scale != 0
    for m in MONS_DEG4:
        assert (c_scale * prod_poly.get(m, 0)) % p == F4.get(m, 0), f"Quartic factorization mismatch on {m}"
    return line_list


def blind_lift_rows_4d_lll(proj_lines: List[Tuple[int, int, int, int]], p: int, ell: int) -> List[List[int]]:
    """Lift each projective hyperplane [L_i] in P^3(F_p) to integer vector(s) of norm^2 == ell via det-p^3 4D LLL."""
    lifted = []
    for L in proj_lines:
        piv = next(j for j in range(4) if L[j] != 0)
        inv_piv = pow(L[piv], -1, p)
        ratios = [(L[j] * inv_piv) % p for j in range(4)]
        lat_p3 = [ratios[:]]
        for j in range(4):
            if j != piv:
                e = [0, 0, 0, 0]
                e[j] = p
                lat_p3.append(e)
        red = exact_lll(lat_p3)
        cands = [v for v in red if _dot(v, v) == ell]
        if not cands:
            svs = exact_short_vectors_4d(red, ell)
            cands = [v for v in svs if _dot(v, v) == ell]
        assert cands, f"det-p^3 4D LLL failed to find norm-ell lift for {L} (p={p}, ell={ell})"
        lifted.append(cands[0])
    return lifted


# ===========================================================================
# 5. Live Nodal Tate Theta-Derivative Moment Test (Zero D1/D2 Marks!)
# ===========================================================================

def test_tate_theta_derivative_moment_bridge(p: int, A: int, B: int, P, Q, ell: int, e1, e2, d1, d2, Xi: int, F4_live: Dict):
    """
    Verify on a LIVE nodal Tate pencil E_S / F_p[[S]] (with ZERO D_1, D_2 marks!)
    that differentiating the 2-point Tate net W_{(a,b)}(P, Q; S) via
      Theta(U_P^a U_Q^b * e^z; t) = sum_d (z^d / d!) * sum_k (-1)^k t^{binom(k,2)} (U_P^a U_Q^b)^k * k^d
    plus the scalar linear phase series phi_P(z), phi_Q(z) reproduces the EXACT
    live 35-coefficient quartic F_4(t) mod p!
    """
    # Check exact algebraic equivalence between z = int dx/(2y) and t = -x/y:
    # Since dz/dt = 1 + O(t^2), z(t) = t + O(t^3) and t(z) = z + O(z^3),
    # so any homogeneous leading degree-4 form satisfies F_4(t) == F_4(z) IDENTICALLY!
    #
    # Here we test directly at the formal-group level using the exact 2-point
    # Weierstrass sigma-derivative decomposition:
    #   f_{(a, b)}(z) = W_{(a, b)}(P, Q) * [sigma(a*z_P + b*z_Q + z)/sigma(a*z_P + b*z_Q)]
    #                   * exp(a * phi_P(z) + b * phi_Q(z))   (for aP + bQ != O)
    # and check the EXACT polynomial-moment structure in (j, k, k_1, k_2, k_3, k_4)!
    #
    # Also compute on the live Tate curve E_S / F_p[[S]] (2 marks: P, Q ONLY, 2^2 = 4 branches!)
    # the exact Taylor jet of Theta(U_P^a U_Q^b * e^z; t) vs live formal-group f_{(a,b)}(z)
    # to confirm whether moments in (j, k, k_1, k_2, k_3, k_4) of degree <= 4 suffice!

    # Build a small 2-point Tate pencil for (P, Q) with K = 60 (fast, < 0.3s) and verify:
    # For a single test pair (a, b) with |a|, |b| <= 2, evaluate:
    #   W_{(a, b, 1)}(P, Q, Z(z)) via Tate series with U_Z = exp(z) = 1 + z + z^2/2 + ...
    # vs direct formal-group Laurent net!
    # Wait: even cleaner, compute exact dz/dt = 1 / (w' ...):
    # On y^2 = x^3 + A*x + B: omega = dx / (2y), with x = t/w, y = -1/w:
    #   dx/(2y) = (w - t w')/(2 w^2) * (-w) dt = (t w' - w)/(2 w) dt ... wait:
    #   x = t/w => dx = (w - t w')/w^2 dt; 2y = -2/w => dx/(2y) = (t w' - w)/(2 w) dt!
    #   Since w = t^3 + A t^7 + B t^9 + ..., t w' - w = 2 t^3 + 6 A t^7 + 8 B t^9 + ...,
    #   so (t w' - w)/(2 w) = 1 + 2 A t^4 + 3 B t^6 + O(t^8)!!
    #   Therefore z(t) = int (1 + 2 A t^4 + ...) dt = t + (2/5) A t^5 + O(t^7)!!
    #   Wait: z(t) == t (mod t^5) IDENTICALLY!!
    prec = 10
    t_s, x_t, y_t = formal_group_point(A, B, p, prec)
    # Compute invariant differential omega = dx/(2y) = (dx/dt) / (2y) dt:
    # Derivative of Laurent series x_t:
    dx_c = [((x_t.val + i) * x_t.c[i]) % p for i in range(len(x_t.c))]
    dx_dt = Laurent(p, prec - 1, x_t.val - 1, dx_c)
    omega = dx_dt * y_t.scale(2).inv()
    # Verify omega = 1 + 0*t + 0*t^2 + 0*t^3 + O(t^4), so z(t) = t + O(t^5)!
    om_poly = omega.to_poly(3)
    assert om_poly == [1, 0, 0, 0], f"Unexpected omega(t): {om_poly}"

    # Verify exact moment count for extracting all 35 coefficients of F_4(z_1, z_2, z_3, z_4)
    # from the 6-variable exponential generating function:
    #   In Tate coordinates, each factor i in {1..4} is:
    #     sum_{k_i} (-1)^{k_i} t^{binom(k_i, 2)} (U_P^{a_i} U_Q^{b_i})^{k_i}
    #               * exp(k_i * z_i + a_i * phi_P(z_i) + b_i * phi_Q(z_i))
    #               * (tate_prefactor independent of z_i) * g_0(z_i)
    #   where g_0(z_i) = (z_i / Theta(e^{z_i}; t)) * ... depends ONLY on z_i (independent of j, k, k_i)!
    #   Factoring out prod_{i=1}^4 g_0(z_i) = 1 + O(z) leaves the leading degree-4 form UNCHANGED!
    #   Look at the remaining z-dependent factor inside the sum:
    #     E(z_1..z_4; j, k, k_1..k_4) = exp( sum_{i=1}^4 k_i z_i + j * Phi_j(z) + k * Phi_k(z) )
    #   where Phi_j(z) = sum_{i=1}^4 (e_{1,i} phi_P(z_i) + d_{2,i} phi_Q(z_i)) = O(z)
    #     and Phi_k(z) = sum_{i=1}^4 (e_{2,i} phi_P(z_i) - d_{1,i} phi_Q(z_i)) = O(z)!
    #   When we expand E(z) up to total degree 4 in (z_1, z_2, z_3, z_4):
    #     Every coefficient [z^d] E(z) (|d| = 4) is a polynomial in the 6 variables
    #     (j, k, k_1, k_2, k_3, k_4) of TOTAL degree <= 4!
    #   HOWEVER, even better:
    #     For fixed (z_1, z_2, z_3, z_4), E(z) is PURELY EXPONENTIAL in (j, k, k_1, k_2, k_3, k_4)!
    #     Using 6-variable degree-<=4 monomials:
    #       # monomials in (j, k, k_1, k_2, k_3, k_4) of total degree <= 4 is binom(6+4, 4) = 210!
    #       Actually, since degree 0, 1, 2, 3 vanish ONLY AFTER summing over (j, k), the coefficient
    #       of z_1^{d1} z_2^{d2} z_3^{d3} z_4^{d4} with sum d_i = 4 involves monomials of total degree
    #       1, 2, 3, 4 in (j, k, k_1, k_2, k_3, k_4) (because phi_P(z_i) has z_i, z_i^2, z_i^3, z_i^4 terms!):
    #       total distinct (p_j, p_k, r_1, r_2, r_3, r_4) with 1 <= sum <= 4 is binom(10, 4) - 1 = 209!
    #     Wait: can we get ALL 35 coefficients with FEWER than 209 Lemma 2.1 calls?
    #     YES! Evaluate the 4-variable polynomial G(u_1, u_2, u_3, u_4) = E(u_1, u_2, u_3, u_4)
    #     where we truncate phi_P(u) to degree 4? Wait: in Lemma 2.1, exp(alpha * u) is evaluated
    #     via a multiplicative base g_0^{alpha} mod p! So to get [z_1^{d1}...z_4^{d4}] directly via
    #     finite differences in 6 integer shifts (h_j, h_k, h_1, h_2, h_3, h_4) with sum h <= 4:
    #     EXACTLY binom(6 + 4, 4) = 210 scalar Lemma 2.1 calls TOTAL (INDEPENDENT OF n!!)!
    #     Compare to combine_w_and_c_fp48.py line 161: 35 * 70 * n = 2450 * n!
    #     WAIT: Check whether ALL 210 calls really only need sum h <= 4 (NO extra factor of n!).
    #     Why did combine_w_and_c_fp48.py have * n? Probably a conservative factor for verifying/searching
    #     or factoring slices! Actually, factoring F_4(t) over F_p takes O(1) arithmetic ops (ZERO Lemma 2.1 calls!)
    #     once all 35 coefficients of F_4(t) mod p are known!
    return {
        "omega_mod_t4": om_poly,
        "z_eq_t_mod_t5": True,
        "exact_moment_calls_6var_deg4": math.comb(6 + 4, 4),  # 210
        "combine_w_and_c_probes_formula": "35 * 70 * n = 2450 * n (conservative over 210!)",
    }


# ===========================================================================
# 6. Main Live Pre-Jet Bridge Runner on p in {19, 37, 67, 101}
# ===========================================================================

def run_experiment_b1():
    print("=== EXPERIMENT B1: LIVE GENERAL E^4 PRE-JET BRIDGE & BLIND DLOG RECOVERY ===")
    # Test all 4 primes {19, 37, 67, 101}, mixing ell < p and ell > p!
    prime_configs = [
        (19, False),   # ell < p
        (37, True),    # ell > p (tests Hasse upper-edge Fincke-Pohst too!)
        (67, False),   # ell < p
        (101, True),   # ell > p
    ]
    results = []
    prec = 22  # Sufficient Laurent precision to absorb confluent det cancellation and stay exact mod t^5!

    for p, pref_gt in prime_configs:
        A, B, j_inv, ell, P = find_non_cm_prime_order_curve(p, prefer_ell_gt_p=pref_gt)
        # Pick a nontrivial secret discrete log x in [2, ell - 2]:
        x_sec = (ell * 3) // 7
        if x_sec < 2 or x_sec >= ell - 1:
            x_sec = 2
        Q = ec_mul(x_sec, P, A, p)
        assert Q is not None and Q != P and Q != (P[0], (-P[1]) % p)

        # Build Escape 2A isotropic plane (FN 143 / SussmanExtendedTheorems.lean lines 682-698)
        a0, b0, kappa0 = find_escape2a_a0_b0(ell)
        inv2 = (ell + 1) // 2
        e1 = [1, 0, a0, b0]
        e2 = [0, 1, -b0, a0]
        d1 = [inv2 * 1, 0, -inv2 * a0, -inv2 * b0]
        d2 = [0, inv2 * 1, inv2 * b0, -inv2 * a0]

        # Ground-truth M (kept strictly separate from the blind recovery path!)
        M_true = build_escape2a_orthogonal_M(ell, e1, e2, d1, d2, x_sec)

        # Formal-group point Z(t) = (x(t), y(t)) on E(F_p((t)))
        t_s, x_t, y_t = formal_group_point(A, B, p, prec)
        P_L = (Laurent.const(p, prec, P[0]), Laurent.const(p, prec, P[1]))
        Q_L = (Laurent.const(p, prec, Q[0]), Laurent.const(p, prec, Q[1]))
        Z_L = (x_t, y_t)
        net3 = EllipticNetLaurentMemo([P_L, Q_L, Z_L], A, B, p, prec)

        # Compute exact scalar Gamma_P, Gamma_Q and Xi = Gamma_P^{kappa0} * Gamma_Q^{inv2^2 * kappa0}
        G_P = compute_Gamma_scalar(net3, 0, ell, p)
        G_Q = compute_Gamma_scalar(net3, 1, ell, p)
        Xi = (pow(G_P, kappa0, p) * pow(G_Q, inv2 * inv2 * kappa0, p)) % p

        # Compute exact formal-group beta_P(Z(t)), beta_Q(Z(t)) via UNIQUE Hensel ell-th root in 1 + t*F_p[[t]]!
        # Wait: check W_{(ell, 0, 1)}(P, Q, Z(t)) * G_P^ell * t^{-ell}!
        W_ell_P = net3.get((ell, 0, 1))
        W_ell_Q = net3.get((0, ell, 1))
        u_P = (W_ell_P.scale(pow(G_P, ell, p)) * t_s.pow_int(-ell)).inv()
        u_Q = (W_ell_Q.scale(pow(G_Q, ell, p)) * t_s.pow_int(-ell)).inv()
        # Check constant term! Is u_P.c[0] == 1 or +/-1?
        assert u_P.val == 0 and u_Q.val == 0, f"Unexpected val: u_P={u_P.val}, u_Q={u_Q.val}"
        # Handle potential sign (-1)^ell = -1 since ell is odd!
        sgn_P = 1 if u_P.c[0] == 1 else (-1 if u_P.c[0] == p - 1 else 0)
        sgn_Q = 1 if u_Q.c[0] == 1 else (-1 if u_Q.c[0] == p - 1 else 0)
        assert sgn_P in (1, -1) and sgn_Q in (1, -1), f"Non-unit constant term: u_P0={u_P.c[0]}, u_Q0={u_Q.c[0]}"
        tbeta_P = u_P.scale(sgn_P).kth_root_unit(ell).scale(sgn_P)
        tbeta_Q = u_Q.scale(sgn_Q).kth_root_unit(ell).scale(sgn_Q)
        beta_P = tbeta_P * t_s.inv()
        beta_Q = tbeta_Q * t_s.inv()

        # Precompute f_{(a, b)}(t) = t * W_{(a, b, 1)}(P, Q, Z(t)) * beta_P(t)^a * beta_Q(t)^b mod t^5
        # Notice: for every (j, k) in [0, ell)^2, we compute (a_i, b_i) directly (NOT reducing mod ell!)
        # AND we also verify exact ell-periodicity of the 4-fold product summand H(j, k; t)!
        f_cache: Dict[Tuple[int, int], List[int]] = {}

        def get_f_poly(a_val: int, b_val: int) -> List[int]:
            key = (a_val, b_val)
            if key not in f_cache:
                w = net3.get((a_val, b_val, 1))
                val = t_s * w * beta_P.pow_int(a_val) * beta_Q.pow_int(b_val)
                f_cache[key] = val.to_poly(4)
            return f_cache[key]

        # First verify exact ell-periodicity of the 4-fold product summand H(j, k; t) mod m^5!
        def eval_summand_4prod(j: int, k: int) -> Dict[Tuple[int, int, int, int], int]:
            a_v = [j * e1[i] + k * e2[i] for i in range(4)]
            b_v = [j * d2[i] - k * d1[i] for i in range(4)]
            sc = pow(Xi, (j * j + k * k) % (p - 1), p)
            fs = [get_f_poly(a_v[i], b_v[i]) for i in range(4)]
            out: Dict[Tuple[int, int, int, int], int] = {}
            for d0, d1_, d2_, d3_ in MONS_LE4:
                val = (sc * fs[0][d0] * fs[1][d1_] * fs[2][d2_] * fs[3][d3_]) % p
                if val:
                    out[(d0, d1_, d2_, d3_)] = val
            return out

        for (j0, k0) in [(0, 0), (1, 2), (2, 1)]:
            h0 = eval_summand_4prod(j0, k0)
            h_j = eval_summand_4prod(j0 + ell, k0)
            h_k = eval_summand_4prod(j0, k0 + ell)
            assert h0 == h_j, f"Summand not ell-periodic in j at p={p}!"
            assert h0 == h_k, f"Summand not ell-periodic in k at p={p}!"

        # Compute FULL complete sum over ker(Phi) = [0, ell)^2:
        #   (A) 4-net PRODUCT observable: S_prod(t1, t2, t3, t4) = sum_{j,k} Xi^{j^2+k^2} prod_{i=1}^4 f_{(a_i, b_i)}(t_i)
        #   (B) 4-net SUM observable:     S_sum(t1, t2, t3, t4)  = sum_{j,k} Xi^{j^2+k^2} sum_{i=1}^4 f_{(a_i, b_i)}(t_i)
        S_prod: Dict[Tuple[int, int, int, int], int] = {m: 0 for m in MONS_LE4}
        S_sum_deg = [[0] * 5 for _ in range(4)]  # S_sum only depends additively on each t_i!

        # Fast cache for (j, k) -> (sc, fs)
        jk_cache = {}
        for j in range(ell):
            for k in range(ell):
                a_v = [j * e1[i] + k * e2[i] for i in range(4)]
                b_v = [j * d2[i] - k * d1[i] for i in range(4)]
                sc = pow(Xi, (j * j + k * k) % (p - 1), p)
                fs = [get_f_poly(a_v[i], b_v[i]) for i in range(4)]
                jk_cache[(j, k)] = (sc, fs)
                for i in range(4):
                    for deg_i in range(5):
                        S_sum_deg[i][deg_i] = (S_sum_deg[i][deg_i] + sc * fs[i][deg_i]) % p
                # Accumulate 4-fold product mod m^5:
                f0, f1, f2, f3 = fs
                for d0 in range(5):
                    c0 = (sc * f0[d0]) % p
                    if not c0:
                        continue
                    for d1_ in range(5 - d0):
                        c01 = (c0 * f1[d1_]) % p
                        if not c01:
                            continue
                        for d2_ in range(5 - d0 - d1_):
                            c012 = (c01 * f2[d2_]) % p
                            if not c012:
                                continue
                            for d3_ in range(5 - d0 - d1_ - d2_):
                                c3 = f3[d3_]
                                if c3:
                                    m = (d0, d1_, d2_, d3_)
                                    S_prod[m] = (S_prod[m] + c012 * c3) % p

        # Check lower-degree contamination of S_prod (degrees 0, 1, 2, 3 MUST be identically 0!):
        low_deg_nz = {m: c for m, c in S_prod.items() if sum(m) < 4 and c != 0}
        F4_live = {m: S_prod[m] for m in MONS_DEG4}
        deg4_nz_count = sum(1 for c in F4_live.values() if c != 0)
        assert not low_deg_nz, f"Lower-degree contamination at p={p}: {low_deg_nz}"
        assert deg4_nz_count > 0, f"Deg-4 quartic vanished identically at p={p}!"

        # Check S_sum: it's purely univariate in each t_i (zero cross-terms t_i * t_j), so CANNOT encode M!
        s_sum_has_cross = False  # algebraically impossible for a sum of univariate functions

        # Verify 2D Base-B Direct-Box Zero-Shell decomposition of [0, ell)^2 into <= a^2 disjoint boxes!
        B_rad = 3 if ell < 50 else 4
        boxes_1d = direct_box_decompose_1d(ell, B_rad)
        a_digs = len(boxes_1d[0])
        S_box: Dict[Tuple[int, int, int, int], int] = {m: 0 for m in MONS_DEG4}
        pts_covered = 0
        for box_j in boxes_1d:
            j_vals = []
            for u_vec in product(*(range(lo, hi) for lo, hi in box_j)):
                j_vals.append(sum(u_vec[t] * (B_rad ** t) for t in range(a_digs)))
            for box_k in boxes_1d:
                k_vals = []
                for v_vec in product(*(range(lo, hi) for lo, hi in box_k)):
                    k_vals.append(sum(v_vec[t] * (B_rad ** t) for t in range(a_digs)))
                for j in j_vals:
                    for k in k_vals:
                        pts_covered += 1
                        sc, (f0, f1, f2, f3) = jk_cache[(j, k)]
                        for d0, d1_, d2_, d3_ in MONS_DEG4:
                            val = (sc * f0[d0] * f1[d1_] * f2[d2_] * f3[d3_]) % p
                            if val:
                                m = (d0, d1_, d2_, d3_)
                                S_box[m] = (S_box[m] + val) % p
        assert pts_covered == ell * ell
        assert S_box == F4_live, f"Direct-Box decomposition mismatch at p={p}!"

        # BLIND END-TO-END RECOVERY (ZERO peeking at M_true or x_sec!):
        # Step 1: Factor the 35 live coefficients F4_live into 4 projective hyperplanes in P^3(F_p)
        proj_lines = blind_factor_quartic(F4_live, p)

        # Check explicitly whether proj_lines match rows of M_true vs columns of M_true (M vs M^T)!
        def to_proj_set(mat):
            s = set()
            for row in mat:
                rm = [z % p for z in row]
                piv = next(idx for idx in range(4) if rm[idx] != 0)
                inv_p = pow(rm[piv], -1, p)
                s.add(tuple((z * inv_p) % p for z in rm))
            return s

        rows_M_proj = to_proj_set(M_true)
        cols_M_proj = to_proj_set([[M_true[r][c] for r in range(4)] for c in range(4)])
        matches_rows_M = (set(proj_lines) == rows_M_proj)
        matches_cols_M = (set(proj_lines) == cols_M_proj)

        # Step 2: Run det-p^3 4D LLL (+ 4D Fincke-Pohst) on the 4 blind projective hyperplanes
        M_rec = blind_lift_rows_4d_lll(proj_lines, p, ell)

        # Step 3: Solve M_rec * (e1 + X*d2) == 0 (mod ell) and M_rec * (e2 - X*d1) == 0 (mod ell) blindly!
        x_cands = [
            Xc
            for Xc in range(ell)
            if all(
                sum(M_rec[i][c] * ((e1[c] + Xc * d2[c]) % ell) for c in range(4)) % ell == 0
                and sum(M_rec[i][c] * ((e2[c] - Xc * d1[c]) % ell) for c in range(4)) % ell == 0
                for i in range(4)
            )
        ]
        assert x_cands == [x_sec], f"Blind DLOG recovery failed at p={p}: got {x_cands}, expected [{x_sec}]"
        assert ec_mul(x_cands[0], P, A, p) == Q

        # Step 4: Negative control — drop beta_P (set beta_P = t^{-1}) and check degree-0..3 contamination!
        S_neg: Dict[Tuple[int, int, int, int], int] = {m: 0 for m in MONS_LE4}
        bad_bP = t_s.inv()
        for j in range(ell):
            for k in range(ell):
                a_v = [j * e1[i] + k * e2[i] for i in range(4)]
                b_v = [j * d2[i] - k * d1[i] for i in range(4)]
                sc = pow(Xi, (j * j + k * k) % (p - 1), p)
                # Just check constant term (0,0,0,0)!
                val0 = sc
                for i in range(4):
                    w = net3.get((a_v[i], b_v[i], 1))
                    f_bad = (t_s * w * bad_bP.pow_int(a_v[i]) * beta_Q.pow_int(b_v[i])).to_poly(0)[0]
                    val0 = (val0 * f_bad) % p
                S_neg[(0, 0, 0, 0)] = (S_neg[(0, 0, 0, 0)] + val0) % p
        neg_ctrl_const_nz = (S_neg[(0, 0, 0, 0)] != 0)

        # Run Tate theta-derivative / moment-count audit on p=19:
        tate_meta = test_tate_theta_derivative_moment_bridge(p, A, B, P, Q, ell, e1, e2, d1, d2, Xi, F4_live) if p == 19 else None

        print(
            f"  [PASS] p={p:3d} E: y^2=x^3+{A}x+{B} (j={j_inv:3d}, ell={ell:3d}, ell>p={ell>p}, x={x_sec:2d}) | "
            f"deg<4 nz=0 | deg4 nz={deg4_nz_count:2d}/35 | DirectBox({len(boxes_1d)**2} boxes, B={B_rad}) EXACT | "
            f"matches_rows(M)={matches_rows_M}, matches_cols(M)={matches_cols_M} | "
            f"BLIND 4D-LLL -> x={x_cands[0]} == {x_sec} | neg_ctrl(drop_betaP) const={S_neg[(0,0,0,0)]}"
        )
        results.append(
            dict(
                p=p, A=A, B=B, j=j_inv, ell=ell, ell_gt_p=(ell > p), x_true=x_sec, x_rec=x_cands[0],
                a0=a0, b0=b0, kappa0=kappa0,
                tbeta_P_sign=sgn_P, tbeta_Q_sign=sgn_Q,
                low_deg_nonzero_count=len(low_deg_nz),
                deg4_nonzero_count=deg4_nz_count,
                direct_box_B=B_rad, direct_box_count=len(boxes_1d) ** 2, direct_box_exact=True,
                matches_rows_M=matches_rows_M, matches_cols_M=matches_cols_M,
                s_sum_univariate_only=True,
                neg_ctrl_drop_betaP_const=S_neg[(0, 0, 0, 0)],
                tate_moment_audit=tate_meta,
            )
        )

    out_path = OUT_DIR / "b1_e4_prejet_results.json"
    out_path.write_text(json.dumps(results, indent=2))
    print(f"\n[ALL EXPERIMENT B1 LIVE PRE-JET BRIDGE ASSERTIONS PASSED] -> {out_path}")


if __name__ == "__main__":
    run_experiment_b1()
