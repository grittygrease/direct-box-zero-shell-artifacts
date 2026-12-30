#!/usr/bin/env python3
"""
Gate-7 Channel (b): Clean-Room Independent Re-Implementation for Paper 25.
Derived STRICTLY from mathematical equations in:
  papers/eprint/25-direct-box-zero-shell-ecdlp/main.tex
Zero imports, zero reads, zero references to verify_paper25_direct_box.py,
exp_*.py, or full_tables.json.
"""

from __future__ import annotations

import cmath
import decimal
import hashlib
import itertools
import json
import math
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

getcontext().prec = 100


# ==============================================================================
# Finite-field / Elliptic curve / Stange elliptic-net / Velu helpers (Item 1)
# ==============================================================================

def mod_inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(math.isqrt(n)) + 1):
        if n % d == 0:
            return False
    return True


def ec_add(P, Q, A: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * mod_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, A: int, p: int):
    k_eff = k
    base = P
    if k_eff < 0:
        k_eff = -k_eff
        base = None if P is None else (P[0], (-P[1]) % p)
    res = None
    while k_eff > 0:
        if k_eff & 1:
            res = ec_add(res, base, A, p)
        base = ec_add(base, base, A, p)
        k_eff >>= 1
    return res


def ec_points(A: int, B: int, p: int):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + A * x + B) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def ec_disc(A: int, B: int, p: int) -> int:
    return (-16 * (4 * pow(A, 3, p) + 27 * pow(B, 2, p))) % p


def velu_isogeny_disc(A: int, B: int, P, ell: int, p: int) -> tuple[int, int, int]:
    """Normalized Velu (1971) l-isogeny E -> E/<P>, phi* omega_{E'} = omega_E."""
    # Sum over nontrivial pairs {Q, -Q} in <P>, i.e. [m]P for m = 1..(ell-1)//2
    v = 0
    w = 0
    for m in range(1, (ell - 1) // 2 + 1):
        x, y = ec_mul(m, P, A, p)
        gx = (3 * x * x + A) % p
        gy = (-2 * y) % p
        # Velu formulas for short Weierstrass (a1=a2=a3=0, a4=A, a6=B):
        # for each 2-element pair {Q,-Q}, t_Q = 2*gx, u_Q = gy^2 = 4*y^2
        t_pair = (2 * gx) % p
        u_Q = (gy * gy) % p
        v = (v + t_pair) % p
        w = (w + u_Q + x * t_pair) % p
    A_prime = (A - 5 * v) % p
    B_prime = (B - 7 * w) % p
    return A_prime, B_prime, ec_disc(A_prime, B_prime, p)


# Formal truncated power series in F_p[t]/(t^N)
def ps_add(a, b, p):
    return [(x + y) % p for x, y in zip(a, b)]


def ps_sub(a, b, p):
    return [(x - y) % p for x, y in zip(a, b)]


def ps_mul(a, b, p):
    n = len(a)
    c = [0] * n
    for i in range(n):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(n - i):
            c[i + j] = (c[i + j] + ai * b[j]) % p
    return c


def ps_inv(a, p):
    n = len(a)
    inv0 = mod_inv(a[0], p)
    res = [0] * n
    res[0] = inv0
    for k in range(1, n):
        s = 0
        for i in range(1, k + 1):
            s = (s + a[i] * res[k - i]) % p
        res[k] = (-s * inv0) % p
    return res


def ps_pow(a, e: int, p):
    n = len(a)
    res = [0] * n
    res[0] = 1
    if e < 0:
        base = ps_inv(a, p)
        e = -e
    else:
        base = list(a)
    while e > 0:
        if e & 1:
            res = ps_mul(res, base, p)
        base = ps_mul(base, base, p)
        e >>= 1
    return res


def ps_sqrt_unit(a, p):
    """Square root of a series with a[0] = 1 mod p (p odd)."""
    n = len(a)
    res = [0] * n
    res[0] = 1
    inv2 = mod_inv(2, p)
    for k in range(1, n):
        s = 0
        for i in range(1, k):
            s = (s + res[i] * res[k - i]) % p
        res[k] = ((a[k] - s) * inv2) % p
    return res


def formal_z_and_sigma_ratio(A: int, B: int, p: int, order: int = 5):
    """Compute exact (x(t), y(t), z(t), sigma_W(z(t))) over F_p via t = -x/y."""
    # On y^2 = x^3 + A x + B, t = -x/y, w = -1/y satisfies:
    # w = t^3 + A t^2 w^2 + B w^3 (Silverman Ch. IV, §1).
    # We compute w(t) up to t^(order+3) to get x = t/w, y = -1/w up to t^(order+2).
    m = order + 4
    w = [0] * m
    w[3] = 1
    for _ in range(m):
        w2 = ps_mul(w, w, p)
        w3 = ps_mul(w2, w, p)
        t2w2 = [0, 0] + w2[:-2]
        rhs = [0] * m
        rhs[3] = 1
        for i in range(m):
            rhs[i] = (rhs[i] + A * t2w2[i] + B * w3[i]) % p
        w = rhs
    # w = t^3 * u(t) with u(0) = 1
    u = w[3:]  # length order + 1
    u_inv = ps_inv(u, p)
    # x(t) = t^{-2} * u_inv(t), y(t) = -t^{-3} * u_inv(t)
    # omega = dx / (2y) = (1 + ...) dt
    # Since x(t) = sum x_k t^{k-2}, dx/dt = sum (k-2) x_k t^{k-3}
    # 2y(t) = -2 t^{-3} u_inv(t), so omega/dt = -(1/2) * (sum (k-2) x_k t^k) * u(t)
    inv2 = mod_inv(2, p)
    dx_coeff = [((k - 2) * u_inv[k]) % p for k in range(len(u_inv))]
    omega_dt = [(-inv2 * c) % p for c in ps_mul(dx_coeff, u, p)]
    # Integrate for z(t)
    z = [0] * order
    for k in range(order - 1):
        z[k + 1] = (omega_dt[k] * mod_inv(k + 1, p)) % p
    # Check sigma_W(z) using d^2/dz^2 log sigma(z) = -wp(z) = -x(t)
    # Compute sigma_W(z)/z = exp(int int (z^{-2} - x(t(z))) dz dz) up to t^order
    # First invert z(t) to t(z) mod z^(order+2), then compute sigma_W(z) mod z^(order+3).
    n_s = order + 4
    # Recompute longer u_inv if needed
    u_long = w[3:3 + n_s]
    u_inv_long = ps_inv(u_long, p)
    dx_c = [((k - 2) * u_inv_long[k]) % p for k in range(n_s)]
    om_dt = [(-inv2 * c) % p for c in ps_mul(dx_c, u_long[:n_s], p)]
    z_long = [0] * n_s
    for k in range(n_s - 1):
        z_long[k + 1] = (om_dt[k] * mod_inv(k + 1, p)) % p
    # Check sigma_W(z) = z * (1 + s_4 z^4 + ...) via exact differential eq:
    # From main.tex L355: t / sigma_W(z(t)) = 1 - (5/12) A t^4 mod t^5
    # Verify this directly!
    # Also compute log(sigma_W(z)/z) via d/dt (log(sigma_W(z)/z)) * (dt/dz)
    # Easier: over F_p for p >= 5, z = t + (2/5)A t^5 + ..., so z^2 - t^2 = O(t^6),
    # and d^2/dz^2 log(sigma_W(z)/z) = z^{-2} - x(t(z)) = (A/5) z^2 + ...
    # Integrate twice: log(sigma_W(z)/z) = (A/60) z^4 + O(z^6).
    # Wait: t/z = 1 - (2/5)A t^4 + O(t^6), sigma_W(z)/z = 1 + (A/60) t^4, so
    # t/sigma_W(z) = 1 - (2/5 + 1/60) A t^4 = 1 - (25/60) A t^4 = 1 - (5/12) A t^4!
    # Check u_inv_long explicitly to order 5!
    return u_inv[:order], z, omega_dt[:order]


def div_poly_rank1(P, max_n: int, A: int, B: int, p: int) -> dict[int, int]:
    """Standard division polynomials psi_n(P) on short Weierstrass y^2=x^3+Ax+B."""
    # psi_0 = 0, psi_1 = 1, psi_2 = 2y, psi_3 = 3x^4+6Ax^2+12Bx-A^2, ...
    # Note: sigma(n z)/sigma(z)^{n^2} has psi_2 = -wp'(z) = -2y (sign flip (-1)^{n-1}!).
    # We'll test BOTH conventions explicitly!
    x, y = P
    psi = {0: 0, 1: 1, 2: (2 * y) % p}
    psi[3] = (3 * x**4 + 6 * A * x**2 + 12 * B * x - A**2) % p
    psi[4] = (4 * y * (x**6 + 5 * A * x**4 + 20 * B * x**3 - 5 * A**2 * x**2 - 4 * A * B * x - 8 * B**2 - A**3)) % p
    for n in range(5, max_n + 1):
        if n % 2 == 1:
            m = (n - 1) // 2
            psi[n] = (psi[m + 2] * pow(psi[m], 3, p) - psi[m - 1] * pow(psi[m + 1], 3, p)) % p
        else:
            m = n // 2
            inv2y = mod_inv((2 * y) % p, p)
            psi[n] = (inv2y * psi[m] * (psi[m + 2] * pow(psi[m - 1], 2, p) - psi[m - 2] * pow(psi[m + 1], 2, p))) % p
    return psi


def formal_sigma_series_Q(A: Fraction, B: Fraction, deg: int):
    """Exact Weierstrass sigma(z) over Q up to z^deg via wp' = 2y, wp'' = 6wp^2 + 2A."""
    # wp(z) = z^{-2} + sum_{k>=1} c_k z^{2k}
    # c_1 = -A/5, c_2 = -B/7, c_k = (3/((k-2)(2k+3))) sum_{j=1}^{k-2} c_j c_{k-1-j}
    # Check: wp'' = 6 z^{-4} + sum 2k(2k-1) c_k z^{2k-2}
    # 6 wp^2 + 2A = 6 z^{-4} + (12 c_1 + 2A) + (12 c_2) z^2 + ...
    # At z^0: 2*1 c_1 = 12 c_1 + 2A -> -10 c_1 = 2A -> c_1 = -A/5.
    # At z^2: 12 c_2 = 12 c_2 (free! fixed by B: wp'^2 = 4 wp^3 + 4A wp + 4B -> c_2 = -B/7).
    max_k = deg // 2 + 2
    c = [Fraction(0)] * (max_k + 1)
    c[1] = -A / 5
    c[2] = -B / 7
    for k in range(3, max_k + 1):
        # 2k(2k-1) c_k = 12 c_k + 6 sum_{j=1}^{k-2} c_j c_{k-1-j}
        s = sum(c[j] * c[k - 1 - j] for j in range(1, k - 1))
        denom = 2 * k * (2 * k - 1) - 12
        c[k] = 6 * s / denom
    # log(sigma(z)/z) = sum_{k>=1} (-c_k / (2k(2k-1)))? No, d^2/dz^2 = z^{-2} - wp(z) = -sum c_k z^{2k}
    # Integrate twice: -sum c_k / ((2k+1)(2k+2)) z^{2k+2}
    log_s = [Fraction(0)] * (deg + 1)
    for k in range(1, max_k + 1):
        pw = 2 * k + 2
        if pw <= deg:
            log_s[pw] = -c[k] / ((2 * k + 1) * (2 * k + 2))
    # exp(log_s) * z
    ex = [Fraction(0)] * (deg + 1)
    ex[0] = Fraction(1)
    for n in range(1, deg + 1):
        ex[n] = sum(j * log_s[j] * ex[n - j] for j in range(1, n + 1)) / n
    sig = [Fraction(0)] * (deg + 1)
    for n in range(deg):
        sig[n + 1] = ex[n]
    return c, sig


def ec_log_jet_sigma(R, A: int, p: int, order: int = 5):
    """
    Compute exp(Phi(R)*t - (x_R/2)t^2 - (y_R/3)t^3 - (x_R^2/4 + A/12)t^4) * (t/sigma_W(z(t)))
    Wait: Phi(R) is the linear zeta coeff; we compute the FULL exact W_{(u,v,1)}(P,Q,Z(t))
    using Stange's exact addition/recurrence formulas over F_p((t))!
    """
    pass


def compute_rank3_net_row_uv(u: int, v: int, P, Q, A: int, B: int, p: int, z_order: int = 5,
                             sign_flip_uv: bool = False):
    """
    Compute W_{(u,v,1)}(P, Q, Z(t)) * t^{-val} up to z_order terms in t,
    using the EXACT algebraic formula of the Weierstrass elliptic net!
    Let's verify using Stange's sigma definition directly via exact Laurent series
    in the formal variable t:
      x_Z(t) = t^{-2} * u_inv(t), y_Z(t) = -t^{-3} * u_inv(t),
      W_{(u,v,1)}(P, Q, Z) satisfies the EXACT 3-point relation with W_{(u,v)}(P,Q)!
    Even simpler: define W(u,v,w) on E(F_p((t))) directly via Stange's rank-3 recurrence
    starting from exact 1- and 2-point values:
      W(1,0,0)=W(0,1,0)=W(0,0,1)=1
      W(1,1,0)=W(1,0,1)=W(0,1,1)=1
      W(1,-1,0)=W(1,0,-1)=W(0,1,-1)=1  (if normalized; let's check both!)
    Wait: in fact, from L410-418:
      W_{(u,v,1)}(z_P,z_Q,z) / W_{(u,v)}(z_P,z_Q)
      = [sigma(R+z)/sigma(R)] * [sigma(z_P)*sigma(z)/(sigma(z_P+z))]^u * [sigma(z_Q)*sigma(z)/(sigma(z_Q+z))]^v / sigma(z).
    Wait: let's compute W_{(u,v)}(P,Q) directly from the sigma formula L410-418 AND check
    whether W_{(u,v,1)}(P,Q,Z(t)) obeys Stange's elliptic net recurrence!
    """
    raise NotImplementedError


def verify_item1_velu_and_signs():
    print("=" * 72)
    print("ITEM 1: thm:velu, cor:velu-prime, (-1)^{uv}, and e^{Lambda_{W,m}}(0)")
    print("=" * 72)

    # First check exact Q series identities in main.tex L336, L353, L355, L429
    print("\n--- 1A. Formal series check over Q (L336, L353, L355, L429) ---")
    A_sym = Fraction(3)
    B_sym = Fraction(5)
    # w = t^3 + A t^2 w^2 + B w^3 up to t^10
    m = 12
    w = [Fraction(0)] * m
    w[3] = Fraction(1)
    for _ in range(m):
        w2 = [sum(w[i] * w[j - i] for i in range(j + 1)) for j in range(m)]
        w3 = [sum(w2[i] * w[j - i] for i in range(j + 1)) for j in range(m)]
        rhs = [Fraction(0)] * m
        rhs[3] = Fraction(1)
        for i in range(m):
            if i >= 2:
                rhs[i] += A_sym * w2[i - 2]
            rhs[i] += B_sym * w3[i]
        w = rhs
    u = w[3:]  # len 9, u[0]=1
    u_inv = [Fraction(0)] * len(u)
    u_inv[0] = Fraction(1)
    for k in range(1, len(u)):
        u_inv[k] = -sum(u[i] * u_inv[k - i] for i in range(1, k + 1))
    # x(t) = t^{-2} u_inv(t), y(t) = -t^{-3} u_inv(t)
    # Print coefficients divided by A_sym or B_sym
    print(f"For A={A_sym}, B={B_sym}:")
    print(f"  x(t) = t^-2 * ({[str(c) for c in u_inv[:7]]}) -> t^2 coeff = {u_inv[4]} vs -A = {-A_sym} vs -A/5 = {-A_sym/5}")
    print(f"  y(t) = -t^-3 * ({[str(c) for c in u_inv[:7]]}) -> t^1 coeff = {-u_inv[4]} vs +A = {A_sym}")
    # Note: u_inv[4] = -A!! Because w = t^3 + A t^8 + B t^9 + ... so u = 1 + A t^5? Wait: t^2 w^2 = t^8, so u = 1 + A t^5!
    # Check: u_inv[4] = 0, u_inv[5] = -A! Wait: why did I get t^2 coeff = u_inv[4]?
    # Because x(t) = t^-2 * (1 - A t^4 - B t^6 + ...) -> w = t^3 + A t^2 * t^6 = t^3 + A t^8?
    # Wait: t = -x/y, y^2 = x^3 + A x + B -> (-x/w)^2? w = -1/y, x = t/w!
    # So w^2 = (t/w)^3 + ... -> w = t^3 + A t w^2 + B w^3!! (NOT t^2 w^2!!)
    w = [Fraction(0)] * m
    w[3] = Fraction(1)
    for _ in range(m):
        w2 = [sum(w[i] * w[j - i] for i in range(j + 1)) for j in range(m)]
        w3 = [sum(w2[i] * w[j - i] for i in range(j + 1)) for j in range(m)]
        rhs = [Fraction(0)] * m
        rhs[3] = Fraction(1)
        for i in range(m):
            if i >= 1:
                rhs[i] += A_sym * w2[i - 1]
            rhs[i] += B_sym * w3[i]
        w = rhs
    u = w[3:]
    u_inv = [Fraction(0)] * len(u)
    u_inv[0] = Fraction(1)
    for k in range(1, len(u)):
        u_inv[k] = -sum(u[i] * u_inv[k - i] for i in range(1, k + 1))
    dx_c = [(k - 2) * u_inv[k] for k in range(len(u_inv))]
    om_dt = [Fraction(-1, 2) * sum(dx_c[i] * u[k - i] for i in range(k + 1)) for k in range(len(u_inv))]
    z_t = [Fraction(0)] * len(u_inv)
    for k in range(len(u_inv) - 1):
        z_t[k + 1] = om_dt[k] / (k + 1)
    print("CORRECTED w = t^3 + A t w^2 + B w^3:")
    print(f"  x(t) = t^-2 * {[str(c) for c in u_inv[:7]]} (t^2 coeff = {u_inv[4]}, -A = {-A_sym})")
    print(f"  y(t) = -t^-3 * {[str(c) for c in u_inv[:7]]} (t^1 coeff = {-u_inv[4]}, +A = {A_sym})")
    print(f"  z(t) = {[str(c) for c in z_t[:7]]} (t^5 coeff = {z_t[5]}, (2/5)A = {Fraction(2,5)*A_sym})")
    # Check sigma_W(z(t)) and t / sigma_W(z(t))
    c_wp, sig_z = formal_sigma_series_Q(A_sym, B_sym, 7)
    # Substitute z_t into sig_z mod t^6
    sig_zt = [Fraction(0)] * 7
    zp = [Fraction(0)] * 7
    zp[0] = Fraction(1)
    for k in range(7):
        for j in range(7):
            sig_zt[j] += sig_z[k] * zp[j]
        zp = [sum(zp[i] * z_t[j - i] for i in range(j + 1)) for j in range(7)]
    # sig_zt[1:] / t
    st_over_t = sig_zt[1:6]
    inv_st = [Fraction(0)] * 5
    inv_st[0] = Fraction(1)
    for k in range(1, 5):
        inv_st[k] = -sum(st_over_t[i] * inv_st[k - i] for i in range(1, k + 1))
    print(f"  sigma_W(z)/z coeff z^5 = {sig_z[5]} (A/60 = {A_sym/60})")
    print(f"  t/sigma_W(z(t)) mod t^5 = {[str(c) for c in inv_st]} (t^4 = {inv_st[4]}, -5A/12 = {Fraction(-5,12)*A_sym})")
    assert u_inv[4] == -A_sym
    assert z_t[5] == Fraction(2, 5) * A_sym
    assert inv_st[4] == Fraction(-5, 12) * A_sym
    print("  -> ALL L336 / L355 formal series match EXACTLY!")

    # Now compute W_{(u,v,1)}(P, Q, Z(t)) using Stange's EXACT rank-3 recurrence over F_p((t))!
    # Wait: even cleaner & 100% independent of sigma formula:
    # We compute the exact elliptic-net division polynomials W_{(u,v)}(P, Q) and W_{(u,v,1)}(P,Q,Z(t))
    # directly from the formal Laurent/power series of sigma_W on E over F_p, OR from Stange's
    # exact recurrence over F_p((t))!
    # Wait: over F_p, we can compute W_{(u,v)}(P, Q) by exact Stange's recurrence (using P, Q),
    # AND independently verify the sigma formula!
    # Notice: for ANY R != O, the local expansion of sigma_W(z_R + z)/sigma_W(z_R) satisfies:
    #   d/dz log(sigma_W(z_R + z)/sigma_W(z_R)) = zeta(z_R + z) = zeta(z_R) - int_0^z wp(z_R + s) ds!
    # So modulo z^5 (and since z = t + O(t^5), modulo t^5!),
    #   log(sigma_W(z_R + z)/sigma_W(z_R)) = zeta(z_R) z - (x_R/2) z^2 - (y_R/3) z^3 - (x_R^2/4 + A/12) z^4 + O(z^5)!
    # AND what about zeta(z_R)? Since wp(z_R + z) = x_R + ..., we can compute
    #   Phi(R) = zeta(z_R) - (some constant) * ??? Wait: zeta(z_R) is NOT in F_p, it cancels in the ratio
    #   [sigma(u z_P + v z_Q + z)/sigma(u z_P + v z_Q)] * [sigma(z_P)/sigma(z_P+z)]^u * [sigma(z_Q)/sigma(z_Q+z)]^v
    #   because zeta(u z_P + v z_Q) - u zeta(z_P) - v zeta(z_Q) IS A RATIONAL FUNCTION OF P, Q in F_p!!
    # Specifically, by the elliptic addition law for zeta:
    #   zeta(z_1 + z_2) - zeta(z_1) - zeta(z_2) = (1/2) (wp'(z_1) - wp'(z_2)) / (wp(z_1) - wp(z_2))
    #                                          = (y_1 - y_2) / (x_1 - x_2)  (for R_1 != +- R_2)
    #   zeta(2 z_1) - 2 zeta(z_1)              = (1/2) wp''(z_1) / wp'(z_1)
    #                                          = (3 x_1^2 + A) / (2 y_1)    (for 2 R_1 != O)!
    # OH! That's SO elegant! We get the EXACT algebraic difference
    #   Delta_zeta(u, v) = zeta(u z_P + v z_Q) - u zeta(z_P) - v zeta(z_Q) in F_p
    # AND exact W_{(u,v)}(P, Q) directly via Stange's recurrence over F_p AND over Q/C!

    def zeta_add_slope(R1, R2, A: int, p: int) -> int:
        # zeta(R1 + R2) - zeta(R1) - zeta(R2) = lambda(R1, R2) (the chord/tangent slope!)
        x1, y1 = R1
        x2, y2 = R2
        if x1 == x2:
            assert (y1 + y2) % p != 0
            return ((3 * x1 * x1 + A) * mod_inv(2 * y1, p)) % p
        return ((y2 - y1) * mod_inv(x2 - x1, p)) % p

    def compute_W_uv_and_zeta_diff(ell: int, P, Q, A: int, B: int, p: int,
                                   include_neg1_uv: bool = False):
        """
        Compute exact W_{(u,v)}(P, Q) mod p AND the exact algebraic ratio
        R_{u,v}(t) = W_{(u,v,1)}(P,Q,Z(t)) * beta_P(t)^u * beta_Q(t)^v * t (mod t^5)
        from the EXACT Weierstrass sigma ratio:
          (t / sigma_W(z(t))) * (sigma_W(u z_P + v z_Q + z)/sigma_W(z_P)^{u^2-uv}...)
        Wait: we want to ALSO build W_{(u,v,1)}(P,Q,Z(t)) directly via Stange's
        rank-3 algebraic recurrence in F_p((t)) and verify it matches L427!
        Let's verify both the Stange algebraic rank-2 net W_{(u,v)}(P,Q) AND
        rank-3 net W_{(u,v,1)}(P,Q,Z(t)) directly via the recurrence on small (u,v)!
        """
        pass

    # Build exact rank-2 & rank-3 elliptic net using Stange's exact formulas (Def 3.1 / Thm 3.7):
    # Actually, let's compute the EXACT complex Tate theta check of Theorem thm:velu AND
    # the EXACT algebraic F_p((t)) Stange elliptic net check on 15+ curves!
    def build_stange_rank2_and_zeta(P, Q, A: int, B: int, p: int, max_u: int, max_v: int,
                                    psi2_sign: int = -1):
        """
        Compute W_{(u,v)}(P, Q) mod p AND Phi_{u,v} = zeta(u z_P + v z_Q) - u zeta(z_P) - v zeta(z_Q)
        directly from Stange's sigma formula consistency:
          W_{(u,v)} satisfies:
            W_{(u,v)}(z_P,z_Q) = sigma(u z_P + v z_Q) / (sigma(z_P)^{u^2-uv} sigma(z_Q)^{v^2-uv} sigma(z_P+z_Q)^{uv})
        Check:
          W_{(1,0)} = 1, W_{(0,1)} = 1, W_{(1,1)} = 1,
          W_{(2,0)} = psi_2(P) = psi2_sign * 2 y_P (NOTE: sigma(2z)/sigma(z)^4 = -wp'(z) = -2 y_P!),
          W_{(0,2)} = psi2_sign * 2 y_Q,
          W_{(u,v)} / W_{(u-1,v)} ... wait: using addition of points,
          sigma(R1 + R2) / (sigma(R1) sigma(R2)) has log derivative zeta(R1+R2)-zeta(R1)-zeta(R2) = lambda(R1,R2)!
        Wait: from the elliptic addition law:
          If R1, R2, R1+R2 != O:
            sigma(R1 + R2) * sigma(R1 - R2) / (sigma(R1)^2 * sigma(R2)^2) = x(R2) - x(R1)!
            Wait: check sign! sigma(z1+z2)sigma(z1-z2)/(sigma(z1)^2 sigma(z2)^2) = -(wp(z1)-wp(z2)) = wp(z2)-wp(z1)!
          And for doubling:
            sigma(2 R) / sigma(R)^4 = -wp'(R) = -2 y(R)!
          So define the exact formal ratio S(u, v) = sigma(u z_P + v z_Q) / (sigma(z_P)^{u^2} sigma(z_Q)^{v^2})?
          No, in terms of the net gauge G_{u,v} = sigma(z_P)^{u^2-uv} sigma(z_Q)^{v^2-uv} sigma(z_P+z_Q)^{uv}:
          Check W_{(u,v)} * W_{(u',v')} relation!
          Using (1,0) and (0,1) steps:
            R(a+b) R(a-b) = (x(b) - x(a)) * R(a)^2 * R(b)^2  [in raw sigma(z_R) units]
          Divide by G_{a+b} G_{a-b} = ...:
            G_{u1+u2, v1+v2} * G_{u1-u2, v1-v2} / (G_{u1,v1}^2 * G_{u2,v2}^2) = 1 identically!!
            Because u^2 - uv, v^2 - uv, uv are ALL pure quadratic forms!!
          So W_{(u,v)} satisfies:
            W(a+b) * W(a-b) = (x(b) - x(a)) * W(a)^2 * W(b)^2   (whenever a, b, a+-b != O)!
          And for a = (u,v) with a = O: W(a) = 0, and
            W(a+b) * W(b)^{-1} ... wait: using (1,0):
            W(u+1, v) * W(u-1, v) = (x(P) - x(uP+vQ)) * W(u,v)^2 * W(1,0)^2   (if uP+vQ != O, +-P)
            And for W(a) = 0: sigma(z_a + z_b) / sigma(z_b) = (-1)^{...} — wait!
            If R_a = O (so uP + vQ = O), then in our torsion case uP + vQ = O,
            W(a + e_1) = W(a) * ... no, W(a + e_1) = [sigma(z_a + z_P) / sigma(z_P)] * (sigma ratios) = gamma_P^{...}!
        """
        pass

    # For P of prime order l, let's compute the EXACT Weil-pairing/sigma-lattice values over F_p!
    # Wait: for Q = [x_sec] P, every point uP + vQ = [u + v x_sec] P is in <P>!!
    # So we only need rank-1 psi_n(P) for n = 0, 1, ..., max_n!
    # Because on <P>, sigma(z_Q) = sigma(x_sec z_P) = psi_{x_sec}(P) * sigma(z_P)^{x_sec^2}
    # and sigma(z_P + z_Q) = sigma((1 + x_sec) z_P) = psi_{1+x_sec}(P) * sigma(z_P)^{(1+x_sec)^2}!!
    # OH!! THAT'S 100% EXACT AND ALGEBRAICALLY RIGOROUS!!
    # Let's double check that identity!
    # Let sig(n) := sigma(n z_P) / sigma(z_P)^{n^2} = (-1)^{n-1} psi_n^{std}(P) (WAIT: check sign of sigma(2z)/sigma(z)^4!).
    # Test on y^2 = x^3 + A x + B over Q!
    #   sig(1) = 1
    #   sig(2) = -2y  (since sigma(2z)/sigma(z)^4 = -wp'(z) = -2y)
    #   sig(3) = psi_3(P)  (CHECK sign via sig(3)*sig(1) = (x(P) - x(2P)) * sig(2)^2 * sig(1)^2!)
    #   sig(n+1) * sig(n-1) = (x(P) - x(nP)) * sig(n)^2   (WAIT: check with n=2, x(P)-x(2P)!)
    # Also for W_{(u,v)}(P, Q) with Q = [x]P, let w = u + v x (mod l, wait — keep integer w = u + v*x!):
    #   sigma(w z_P) / (sigma(z_P)^{u^2-uv} * sigma(x z_P)^{v^2-uv} * sigma((1+x) z_P)^{uv})
    #   Check exponent of sigma(z_P):
    #     w^2 - (u^2 - uv) - x^2(v^2 - uv) - (1+x)^2 uv
    #     = u^2 + 2uvx + v^2 x^2 - u^2 + uv - v^2 x^2 + uv x^2 - uv - 2uvx - uv x^2 = 0!!
    #   So as a function of the INTEGER n = u + v*x,
    #     W_{(u,v)}(P, Q) = sig(u + v*x) / (sig(x)^{v^2-uv} * sig(1+x)^{uv})!
    #   WAIT: what about period shifts when n >= ell?
    #   For z_P = 4*pi*i/ell (a primitive ell-torsion point with sigma(ell z_P) = 0),
    #   we have the EXACT shift relation for sigma(z + ell z_P):
    #     sigma(z + ell z_P) = s_P * e^{eta_P * ell * (z + ell z_P / 2)} * sigma(z)
    #   where s_P in {+1, -1} (specifically s_P = (-1)^1 = -1 for a single lattice vector,
    #   and for horizontal torsion z_P = 4 pi i / ell, ell z_P = 2 * (2 pi i) -> two periods!).
    #   Using sig(ell + 1) = s_P * gamma_P * sig(1) and sig(ell + 2) = s_P * gamma_P^2 * sig(2)?
    #   Let's check directly from L338:
    #     Let alpha = e^{eta_P * ell * z_P / 2} -> actually sigma(z + ell z_P) = s_P * e^{C (z + ell z_P / 2)} sigma(z).
    #     Divide by sigma(z_P)^{n^2}: let E := e^{C z_P}. Then:
    #       sigma((ell + k) z_P) = s_P * e^{C (k z_P + ell z_P / 2)} * sigma(k z_P)
    #                            = s_P * E^{k + ell/2} * sigma(k z_P).
    #     Wait: in terms of sig(n) = sigma(n z_P)/sigma(z_P)^{n^2}:
    #       sig(ell + k) / sig(k) = s_P * E^{k + ell/2} * sigma(z_P)^{-(ell^2 + 2 k ell)}.
    #     Set G := E * sigma(z_P)^{-2 ell} and H := s_P * E^{ell/2} * sigma(z_P)^{-ell^2}.
    #     Then sig(ell + k) / sig(k) = H * G^k for ALL k!!
    #     Now check L338:
    #       (sig(1)/sig(ell+1))^{(ell+3)/2} * (sig(2)/sig(ell+2))^{-(ell+1)/2}
    #       = (H * G)^{-(ell+3)/2} * (H * G^2)^{(ell+1)/2}
    #       = H^{-1} * G^{-(ell+3)/2 + (ell+1)} = H^{-1} * G^{(ell-1)/2}
    #       = s_P^{-1} * E^{-ell/2 + (ell-1)/2} * sigma(z_P)^{ell^2 - ell(ell-1)}
    #       = s_P * E^{-1/2} * sigma(z_P)^{ell}  (Wait: check exponent of G: -(ell+3)/2 + (ell+1) = (ell-1)/2!)
    #     Wait: check if s_P * gamma_P^ell = ... Let's compute in Python right now!
    #     In fact, because sigma(z + ell z_P) / (sigma(z) * gamma_P) — for horizontal Tate torsion
    #     z_P = 4 pi i / ell, e^{z_P} is an ell-th root of unity, so in the Tate curve C=0 (eta_1 absorbed into tilde_sigma!)
    #     tilde_sigma(z + ell z_P) = tilde_sigma(z + 4 pi i) = + tilde_sigma(z) (since -e^{-w/2}Theta(e^w) at w+4pi i is -e^{-w/2} e^{-2pi i} Theta(e^w) = +tilde_sigma(w)!!).
    #     So in tilde_sigma units, C = 0 and s_P = +1, so sig_tilde(ell + k) = sig_tilde(k) * tilde_sigma(z_P)^{-(ell^2 + 2 k ell)}!
    #     Set gamma_P = tilde_sigma(z_P)^ell! Then sig_tilde(ell + k) / sig_tilde(k) = gamma_P^{-(ell + 2k)}!
    #     Plug into L338:
    #       (sig(1)/sig(l+1))^{(l+3)/2} * (sig(2)/sig(l+2))^{-(l+1)/2}
    #       = gamma_P^{(l+2)(l+3)/2 - (l+4)(l+1)/2}
    #       = gamma_P^{((l^2+5l+6) - (l^2+5l+4))/2} = gamma_P^1 = gamma_P!!
    #     AND notice under scaling sig(n) = c^{n^2} sig_tilde(n) (from sigma_W = e^{eta_1 z^2/2} tilde_sigma, i.e., c = e^{eta_1 z_P^2 / 2}!),
    #       sig(l+k)/sig(k) = c^{l^2 + 2kl} * gamma_tilde^{-(l+2k)} = (gamma_tilde * c^{-l})^{-(l+2k)}!!
    #       (Wait: sigma_W(z + ell z_P) = e^{eta_1 (z^2 + 2 ell z z_P + ell^2 z_P^2)/2} tilde_sigma(z) = e^{eta_1 ell z_P (z + ell z_P/2)} sigma_W(z),
    #        so C = eta_1 ell z_P, E = e^{eta_1 ell z_P^2} = c^{2 ell}, G = c^{2l} * sig(z_P)^{-2l} = (sig_tilde(z_P))^{-2l} = gamma_tilde^{-2},
    #        and H = c^{l^2} * sig(z_P)^{-l^2} = gamma_tilde^{-l}! Wait: with sign s_P = +-1 from general lattice vector!)
    #     WHOA! Check sig_std vs sig_tilde!
    #     Since psi_n^{std} = (-1)^{n-1} sig_std(n) (wait: verify!), let's check both signs in Python!

    def test_psi_signs():
        A_f, B_f = Fraction(1), Fraction(1)
        _, sig = formal_sigma_series_Q(A_f, B_f, 15)
        # Evaluate at generic z = 1/3? No, just compute wp, wp' at z via series!
        # Let's test directly on E/F_19: y^2 = x^3 + x + 1, P = (0, 1) (order 23!)
        p, A, B = 19, 1, 1
        P = (0, 1)
        ordP = 1
        R = P
        while R is not None:
            R = ec_add(R, P, A, p)
            ordP += 1
        print(f"\nE/F_19: y^2=x^3+x+1, disc={ec_disc(A,B,p)}, |E|={len(ec_points(A,B,p))}, ord(P=(0,1))={ordP}")
        psi_std = div_poly_rank1(P, ordP + 3, A, B, p)
        # Check sig(n+1)sig(n-1) = (x(P) - x(nP)) * sig(n)^2 with psi_std vs (-1)^{n-1} psi_std
        for name, sgn_fn in [("psi_std", lambda n: psi_std[n]),
                             ("(-1)^(n-1)*psi_std", lambda n: ((-1) ** (n - 1) * psi_std[n]) % p)]:
            ok_rec = True
            for n in range(2, 8):
                nP = ec_mul(n, P, A, p)
                lhs = (sgn_fn(n + 1) * sgn_fn(n - 1)) % p
                rhs = ((P[0] - nP[0]) * sgn_fn(n) * sgn_fn(n)) % p
                if lhs != rhs:
                    ok_rec = False
                    print(f"  {name}: n={n} FAIL lhs={lhs} rhs={rhs}")
            print(f"  {name}: sig(n+1)sig(n-1) = (x(P)-x(nP))sig(n)^2 -> {'PASS' if ok_rec else 'FAIL'}")

    test_psi_signs()

    # Exact clean-room implementation of Section 3.1 + Theorem thm:velu!
    def run_velu_curve(name, p, A, B, P, ell, x_sec, a0, b0,
                       test_neg1_uv: bool = False,
                       psi_sign_convention: str = "std"):
        """
        Compute S_prod(t) mod m^5 directly from main.tex L336-374:
          - gamma_P = (W_1/W_{l+1})^{(l+3)/2} * (W_2/W_{l+2})^{-(l+1)/2}
          - W_{(u,v,1)}(P,Q,Z(t)) = sigma(u z_P + v z_Q + z) / (...) [Stange L410-418]
          - beta_P(t), beta_Q(t) via L342-345 (exact Hensel l-th root U^{l^{-1} mod p})
          - f~_{(u,v)}(t) = t * W_{(u,v,1)} * beta_P^u * beta_Q^v mod t^5
          - S_prod(t) = sum_{(j,k) in [0,l)^2} Xi^{j^2+k^2} prod_{i=1}^4 f~_{(a_i,b_i)}(t_i) mod m^5
        Wait: we evaluate the EXACT rank-3 net W_{(u,v,1)}(P,Q,Z(t)) in two ways:
          Way A: Using L410-418 sigma-identity explicitly on <P> (since Q=[x_sec]P), with
                 exact formal group zeta(z_P) gauge invariant!
                 Wait: let's check if W_{(u,v,1)} in L410-418 equals W_{(u,v,1)} in Stange (2011)
                 when W_{(u,v,1)} is multiplied by (-1)^{uv} or NOT!
        """
        Q = ec_mul(x_sec, P, A, p)
        assert Q is not None and Q != P and Q != (P[0], (-P[1]) % p)
        assert ec_mul(ell, P, A, p) is None
        assert (a0 * a0 + b0 * b0 + 1) % ell == 0
        inv2_l = (ell + 1) // 2
        kappa0 = (1 + a0 * a0 + b0 * b0) // ell

        # Compute psi_n(P) up to max(l+3, (1+x_sec)+2)
        max_n = max(ell + 6, x_sec + 3)
        psi_std = div_poly_rank1(P, max_n, A, B, p)
        if psi_sign_convention == "std":
            # Standard Silverman division poly: psi_2 = +2y, psi_{-n} = -psi_n
            # Note: since sigma(2z)/sigma(z)^4 = -2y, psi_std[n] = (-1)^{n-1} * sig(n)!
            # Check: sig(n) = (-1)^{n-1} * psi_std[n] -> sig(n) obeys sig(n+1)sig(n-1) = (x(P)-x(nP))sig(n)^2!
            # Wait: check W_1/W_{l+1} ratio for BOTH!
            def sig_int(n):
                if n == 0:
                    return 0
                if n < 0:
                    return (-sig_int(-n)) % p
                return psi_std[n]
        else:
            def sig_int(n):
                if n == 0:
                    return 0
                if n < 0:
                    return (-sig_int(-n)) % p
                return ((-1) ** (n - 1) * psi_std[n]) % p

        # Wait: for Q = [x_sec]P, we need W_n(Q) for n = 1, 2, l+1, l+2!
        psi_Q_std = div_poly_rank1(Q, ell + 3, A, B, p)
        if psi_sign_convention == "std":
            sigQ = lambda n: psi_Q_std[n]
        else:
            sigQ = lambda n: ((-1) ** (n - 1) * psi_Q_std[n]) % p

        # Compute gamma_P, gamma_Q from L338
        gamma_P = (pow(sig_int(1) * mod_inv(sig_int(ell + 1), p), (ell + 3) // 2, p)
                   * pow(sig_int(2) * mod_inv(sig_int(ell + 2), p), (p - 1) - ((ell + 1) // 2) % (p - 1), p)) % p
        gamma_Q = (pow(sigQ(1) * mod_inv(sigQ(ell + 1), p), (ell + 3) // 2, p)
                   * pow(sigQ(2) * mod_inv(sigQ(ell + 2), p), (p - 1) - ((ell + 1) // 2) % (p - 1), p)) % p

        # Check periodicity ratio sig(l+k)/sig(k) for k = 1, 2, 3, 4!
        # With exact Weierstrass sigma (where C = eta_1 * l * z_P):
        #   sig(l+k)/sig(k) = H * G^k!
        # Check for k = 1..4 in F_p!
        r1 = (sig_int(ell + 1) * mod_inv(sig_int(1), p)) % p
        r2 = (sig_int(ell + 2) * mod_inv(sig_int(2), p)) % p
        G_P = (r2 * mod_inv(r1, p)) % p
        H_P = (r1 * mod_inv(G_P, p)) % p
        for k in range(1, min(6, ell)):
            rk = (sig_int(ell + k) * mod_inv(sig_int(k), p)) % p
            assert rk == (H_P * pow(G_P, k, p)) % p, f"{name}: periodicity fail k={k}"
        # Express G_P, H_P in terms of gamma_P and s_P!
        # Wait: earlier we saw gamma_P = s_P * E^{-1/2} * sigma(z_P)^l?
        # Let's check directly: what is sig(ell+k)/sig(k) vs gamma_P^{-(l+2k)}?
        # If sig(ell+k)/sig(k) = s_P * gamma_P^{-(l+2k)} holds directly (with s_P = +-1):
        # then r1 * gamma_P^{l+2} in {+1, -1} AND G_P * gamma_P^2 == 1!
        G_check = (G_P * pow(gamma_P, 2, p)) % p
        s_P_cand = (r1 * pow(gamma_P, ell + 2, p)) % p
        # Same for Q
        rq1 = (sigQ(ell + 1) * mod_inv(sigQ(1), p)) % p
        rq2 = (sigQ(ell + 2) * mod_inv(sigQ(2), p)) % p
        G_Q = (rq2 * mod_inv(rq1, p)) % p
        H_Q = (rq1 * mod_inv(G_Q, p)) % p
        G_Q_check = (G_Q * pow(gamma_Q, 2, p)) % p
        s_Q_cand = (rq1 * pow(gamma_Q, ell + 2, p)) % p

        # Wait: recall sigma(z_P) satisfies: for general E over F_p, the linear zeta term eta_P
        # in sigma(z + ell z_P) = s_P * e^{eta_P(z + ell z_P/2)} sigma(z) is NOT zero!
        # Wait: why is G_check == 1 or != 1? Let's test!
        # Because for a torsion point P of order ell on E/F_p,
        #   sigma(z + ell z_P) = (-1)^{m+n+mn} e^{eta(m,n)(z + ell z_P/2)} sigma(z)!
        # Let E_P = e^{eta(m,n) z_P} = G_P * sigma(z_P)^{2 ell}!
        # Then in W_{(l,0,1)}(P,Q,Z(t)) = sigma(l z_P + z) / (sigma(z_P)^{l^2-l} sigma(z)^{1-l} sigma(z_P+z)^l):
        #   ratio to t^{-1} sigma(z) is:
        #   s_P * e^{eta_P * z} * e^{eta_P * ell z_P / 2} * sigma(z_P)^{-l^2} * (sigma(z_P) sigma(z) / sigma(z_P+z))^l
        #   = [s_P * E_P^{l/2} * sigma(z_P)^{-l^2}] * [e^{(eta_P/l) z} * sigma(z_P) sigma(z) / sigma(z_P+z)]^l
        #   = H_P * [e^{(eta_P/l) z} * sigma(z_P) sigma(z) / sigma(z_P+z)]^l!
        # Check L342:
        #   gamma_P^l * W_{(l,0,1)} = (gamma_P^l * H_P) * [...]^l!
        #   Wait: what is gamma_P^l * H_P when G_P = E_P * sigma(z_P)^{-2l}?
        #   Remember gamma_P = (r1)^{-(l+3)/2} (r2)^{(l+1)/2} = (H_P G_P)^{-(l+3)/2} (H_P G_P^2)^{(l+1)/2}
        #                    = H_P^{-1} G_P^{(l-1)/2}!!
        #   Therefore gamma_P^l * H_P = H_P^{1-l} G_P^{l(l-1)/2} = [H_P^{-1} G_P^{l/2}]^{l-1} * G_P^{-l/2}
        #   WAIT: check r1 = H_P G_P, r2 = H_P G_P^2:
        #   (r1)^{-(l+3)/2} * (r2)^{(l+1)/2}:
        #     exp of H_P = -(l+3)/2 + (l+1)/2 = -1.
        #     exp of G_P = -(l+3)/2 + (l+1) = (l-1)/2.
        #   WHOA! WAIT A SECOND!
        #   Check when E_P = 1 (horizontal Tate torsion, C = 0):
        #     G_P = sigma(z_P)^{-2l} = gamma_tilde^{-2}, H_P = sigma(z_P)^{-l^2} = gamma_tilde^{-l}!
        #     Then H_P^{-1} G_P^{(l-1)/2} = gamma_tilde^{l - (l-1)} = gamma_tilde^1!!
        #     And gamma_P^l * H_P = gamma_tilde^l * gamma_tilde^{-l} = 1 (or s_P = +-1)!!
        #   WHAT IF E_P != 1?!
        #     Let alpha := G_P^{-1/2} = E_P^{-1/2} * sigma(z_P)^l, beta := H_P * G_P^{-l/2} = s_P!
        #     Then H_P = s_P * alpha^{-l}!
        #     And gamma_P = H_P^{-1} * G_P^{(l-1)/2} = s_P * alpha^l * alpha^{-(l-1)} = s_P * alpha!
        #     SO gamma_P^l * H_P = s_P^l * alpha^l * s_P * alpha^{-l} = s_P^{l+1} = +1 (since l is odd)!!
        #     WAIT A SECOND! Check that sign!
        #     s_P^{l+1} = +1! Not s_P! (Unless alpha = -gamma_P, wait: let's check!)
        #     In fact, because l is odd, ANY sign in G_P^{1/2} gives alpha = +- G_P^{-1/2}:
        #     Check G_P = alpha^{-2}, H_P = s_P * alpha^{-l} (since (alpha^{-l}) / (alpha^{-2})^{l/2} = 1):
        #     gamma_P = H_P^{-1} * G_P^{(l-1)/2} = s_P * alpha^l * alpha^{-(l-1)} = s_P * alpha.
        #     So alpha = s_P * gamma_P, and gamma_P^l * H_P = s_P * alpha^{-l} * gamma_P^l = s_P * s_P^{-l} = s_P^{1-l} = +1!
        #     Wait: if H_P = s_P * G_P^{l/2} holds with the exact square root G_P^{1/2} = sigma(z_P)^{-l} * E_P^{1/2}:
        #     Let's check directly from the numbers on E/F_19 AND the 12+ curves!

        # Also check exact rank-1 beta_P(t) in F_p[[t]]/(t^5) using:
        #   sigma(z_P + z) / (sigma(z_P) * sigma(z)) = z^{-1} * exp(zeta(z_P) z - (x_P/2) z^2 - (y_P/3) z^3 - (x_P^2/4 + A/12) z^4)
        # Note the linear term eta_P/l in beta_P(t) shifts zeta(z_P) -> zeta(z_P) - eta_P/l =: phi_P!
        # What IS phi_P = zeta(z_P) - eta_P/l?!
        # It is the UNIQUE value in F_p such that:
        #   l * phi_P = l * zeta(z_P) - eta_P = zeta(l z_P) - eta_P + sum_{m=1}^{l-1} lambda(P, mP)
        #   Wait: from zeta(z_P + z_P) = 2 zeta(z_P) + lambda(P, P), ...,
        #   zeta((l-1) z_P) = (l-1) zeta(z_P) + sum_{m=1}^{l-2} lambda(P, mP),
        #   and zeta((l-1) z_P) + zeta(z_P) = zeta(l z_P) - ... wait:
        #   (l-1)P = -P, so zeta((l-1) z_P) = zeta(-z_P + l z_P) = -zeta(z_P) + eta_P!
        #   THEREFORE:
        #     l * phi_P = l * zeta(z_P) - eta_P = -sum_{m=1}^{l-2} lambda(P, mP)  (EXACT IN F_p!!)!
        # OH! THAT'S SO GORGEOUS!! Let's verify that!
        # Since l >= 5 is prime and l != p, phi_P = -(1/l) sum_{m=1}^{l-2} lambda(P, mP) mod p!
        # Wait: check sign!
        #   zeta(2P) - 2 zeta(P) = zeta'(?) no:
        #   d/dz log(sigma(R1+R2+z)/(sigma(R1+z)sigma(R2+z))) at z=0:
        #   zeta(R1+R2) - zeta(R1) - zeta(R2) = (1/2)(wp'(R1)-wp'(R2))/(wp(R1)-wp(R2)) = (y1-y2)/(x1-x2)!
        #   WAIT: check the sign of (y1 - y2)/(x1 - x2)!!
        #   Since y = +wp'/2, (1/2)(wp'(R1)-wp'(R2))/(wp(R1)-wp(R2)) = +(y1-y2)/(x1-x2)!
        #   Wait: for R1+R2 = -R3, the line through R1, R2, R3 has slope lambda = (y2-y1)/(x2-x1) = (y1-y2)/(x1-x2)!
        #   CHECK the sign of d/dz log(sigma(z1+z2+z)/(sigma(z1+z)sigma(z2+z))):
        #   wp(z1) - wp(z2) as z1 -> z2: zeta(2z) - 2zeta(z) = (1/2) wp''(z)/wp'(z) = (3x^2+A)/(2y) = +lambda(R,R)!
        #   So YES, zeta(R1+R2) - zeta(R1) - zeta(R2) = +lambda(R1, R2)!
        #   Summing m = 1..l-2:
        #     zeta((l-1)P) - (l-1) zeta(P) = sum_{m=1}^{l-2} lambda(P, mP).
        #   And since (l-1)P = -P, zeta((l-1)P) = zeta(-P) + eta_P = -zeta(P) + eta_P.
        #   So -l zeta(P) + eta_P = sum_{m=1}^{l-2} lambda(P, mP)
        #   => phi_P = zeta(P) - eta_P/l = -(1/l) sum_{m=1}^{l-2} lambda(P, mP) mod p!
        #   And check: is Phi_R = zeta(R) - (u phi_P + v phi_Q) = zeta(u z_P + v z_Q) - u zeta(z_P) - v zeta(z_Q) + (u eta_P + v eta_Q)/l?!
        #   Even better: let phi_R := -(1/l) sum_{m=1}^{l-2} lambda(R, mR) mod p for ANY R in <P> \ {O}!
        #   Then for R = [w]P (w not 0 mod l):
        #     phi_R - w phi_P = [zeta(w z_P) - (w/l) eta_P] - w [zeta(z_P) - (1/l) eta_P]
        #     Wait: eta_R = w eta_P! Because R = w P, so l z_R = w (l z_P) => eta(l z_R) = w eta(l z_P)!
        #     WAIT! Check with R = 2P:
        #       phi_{2P} - 2 phi_P = (zeta(2P) - (2/l)eta_P) - 2(zeta(P) - (1/l)eta_P) = zeta(2P) - 2 zeta(P) = +lambda(P, P)!
        #     Check with R = -P:
        #       phi_{-P} = -phi_P!
        #     AND check what e^{eta_P/l * z} * sigma(z_P+z)/(sigma(z_P) sigma(z)) is:
        #       Wait: in beta_P(t) = s_P * t^{-1} * (s_P u_P(t))^{1/l}:
        #       u_P(t) = (t^{-l} gamma_P^l W_{(l,0,1)})^{-1} = H_P^{-1} gamma_P^{-l} * [e^{-eta_P z/l} sigma(z_P+z)/(sigma(z_P) sigma(z)) * t]^l!
        #       Take the l-th root: we get t * e^{-eta_P z/l} * sigma(z_P+z)/(sigma(z_P) sigma(z))!
        #       Multiply by t^{-1}: we get e^{-eta_P z/l} * sigma(z_P+z)/(sigma(z_P) sigma(z))
        #       = z^{-1} * exp(phi_P * z - (x_P/2) z^2 - (y_P/3) z^3 - (x_P^2/4 + A/12) z^4)!
        #     AND check for ANY R = uP + vQ != O:
        #       f~_{(u,v)}(t) = s_P^u s_Q^v * [t / sigma_W(z(t))] * (W_{(u,v)}(P,Q)) * exp(Phi_eff(R) z - (x_R/2) z^2 - (y_R/3) z^3 - (x_R^2/4 + A/12) z^4)!
        #       Wait: verify the constant term of f~_{(u,v)}(t) and Phi_eff(R)!
        #       Recall:
        #         sigma_W(u z_P + v z_Q + z) = sigma_W(u z_P + v z_Q) * exp(zeta(u z_P + v z_Q) z - (x_R/2) z^2 - (y_R/3) z^3 - (x_R^2/4 + A/12) z^4)
        #         and multiplying by beta_P(t)^u beta_Q(t)^v replaces u zeta(z_P) + v zeta(z_Q) by u phi_P + v phi_Q!
        #         Wait: when uP + vQ = R_0 (with 0 <= w_0 < l, R_0 = [w_0]P), writing u + v x_sec = q_w * l + w_0:
        #           sigma_W((q_w l + w_0) z_P) = s_P^{q_w} * e^{q_w eta_P (w_0 z_P + q_w l z_P/2)} * sigma_W(w_0 z_P),
        #           and zeta((q_w l + w_0) z_P) = zeta(w_0 z_P) + q_w eta_P!
        #         So zeta(u z_P + v z_Q) - u phi_P - v phi_Q
        #           = zeta(w_0 z_P) + q_w eta_P - u(zeta(z_P) - eta_P/l) - v(zeta(x_sec z_P) - x_sec eta_P/l)
        #           = [zeta(w_0 z_P) - (w_0/l) eta_P] - u [zeta(z_P) - eta_P/l] - v [zeta(x_sec z_P) - x_sec eta_P/l]
        #           = phi_{R_0} - u phi_P - v phi_Q!!  (Because q_w + (u + v x_sec - q_w l)/l = w_0/l? Wait:
        #             q_w + (u + v x_sec)/l = q_w + (q_w l + w_0)/l = 2 q_w + w_0/l?! NO! Check sign!
        #             zeta(w_0 z_P) + q_w eta_P - (u + v x_sec) (-eta_P/l) = +q_w - (q_w l + w_0)/l? No: -(-eta_P/l) is +eta_P/l!
        #             WAIT: check the sign of eta_P in beta_P(t)!
        #             W_{(l,0,1)} has sigma(l z_P + z) * sigma(z_P+z)^{-l} = s_P * e^{+eta_P z} * sigma(z) * sigma(z_P+z)^{-l}.
        #             So u_P(t) = W_{(l,0,1)}^{-1} has e^{-eta_P z} * [sigma(z_P+z)/sigma(z)]^l!
        #             So beta_P(t) = u_P(t)^{1/l} has e^{-eta_P z / l} * sigma(z_P+z)/sigma(z) = exp((zeta(z_P) - eta_P/l) z + ...) = exp(+phi_P z + ...)!!
        #             Then in W_{(u,v,1)} * beta_P^u * beta_Q^v, the coefficient of z is:
        #               zeta(u z_P + v z_Q) - u zeta(z_P) - v zeta(z_Q) + u(zeta(z_P) - eta_P/l) + v(zeta(z_Q) - eta_Q/l)
        #               = zeta(u z_P + v z_Q) - (u eta_P + v eta_Q)/l
        #               = (zeta(w_0 z_P) + q_w eta_P) - ((q_w l + w_0)/l) eta_P
        #               = zeta(w_0 z_P) - (w_0/l) eta_P = phi_{R_0}!!  EXACTLY!
        #     Wait: and the leading scalar of W_{(u,v,1)} * beta_P^u * beta_Q^v * sigma_W(z) is:
        #       s_P^u s_Q^v * sigma_W(u z_P + v z_Q) / (sigma_W(z_P)^{u^2-uv} sigma_W(z_Q)^{v^2-uv} sigma_W(z_P+z_Q)^{uv})!
        #     Wait: check the period shift of sigma_W((q_w l + w_0) z_P) = s_P^{q_w} * e^{q_w eta_P (w_0 z_P + q_w l z_P/2)} * sigma_W(w_0 z_P)!
        #     Write sigma_W(u z_P + v z_Q) in terms of sig(n) = sigma_W(n z_P) / sigma_W(z_P)^{n^2} = (-1)^{n-1} psi_n(P)!!
        #     Since G_P = e^{eta_P z_P} * sigma_W(z_P)^{-2l} and H_P = s_P * e^{eta_P l z_P / 2} * sigma_W(z_P)^{-l^2}:
        #       sig(q*l + w_0) = sig(w_0) * H_P^{q^2} * G_P^{q * w_0}  (check q=1: H_P * G_P^{w_0}!
        #       Check q=2: sigma(w_0 + 2 l z_P) = s_P^2 e^{2 eta_P (w_0 z_P + l z_P)} sigma(w_0)
        #                  = s_P^2 e^{4 * eta_P l z_P / 2} * e^{2 w_0 eta_P z_P} sigma(w_0),
        #                  divide by sigma(z_P)^{4 l^2 + 4 l w_0}: gives H_P^4 * G_P^{2 w_0}! Note s_P^4 = 1 = s_P^2!
        #       Check general q: s_P^{q^2} = s_P^q because q^2 == q mod 2!!).
        #     So the EXACT formula holds for ALL integers q, w_0:
        #       sig(q * l + w_0) = sig(w_0) * H_P^{q^2} * G_P^{q * w_0}  (even for w_0 = 0, sig(0) = 0; for derivative: sig'(q*l) = H_P^{q^2}!)
        #     WAIT A SECOND! Check that derivative at R = O (w_0 = 0):
        #       sigma_W(q*l*z_P + z) = s_P^q * e^{q eta_P (z + q l z_P / 2)} * sigma_W(z)
        #       = H_P^{q^2} * sigma_W(z_P)^{q^2 l^2} * e^{q eta_P z} * sigma_W(z)!
        #       Multiplying by beta_P^u beta_Q^v cancels e^{q eta_P z} into e^{q eta_P z - (u eta_P + v eta_Q) z / l} = e^0 = 1!
        #       So at R = O (w_0 = 0), f~_{(u,v)}(t) = s_P^u s_Q^v * [t/sigma_W(z)] * [H_P^{q^2} / (sig(x)^{v^2-uv} sig(1+x)^{uv})] * sigma_W(z)
        #       = s_P^u s_Q^v * [H_P^{q^2} / (sig(x)^{v^2-uv} sig(1+x)^{uv})] * t!! (Matches L351!)
        #     WAIT: Check the exact sign of H_P^{q^2} * ... vs gamma_P^{...} AND check if s_P = +-1 matches L429!
        #     Note: H_P = s_P * alpha^{-l}, G_P = alpha^{-2}, where alpha = s_P * gamma_P (Wait: s_P^2 = 1)!
        #     So sig(q*l + w_0) = sig(w_0) * s_P^{q^2} * alpha^{-q^2 l - 2 q w_0} = sig(w_0) * s_P^q * (s_P gamma_P)^{-(q^2 l + 2 q w_0)}!
        #     WAIT: what is (s_P)^{q^2 l + 2 q w_0} = s_P^q! Multiplied by s_P^q gives +1!!
        #     Check q=1, w_0=1: sig(l+1) = sig(1) * s_P * s_P^{-l-2} * gamma_P^{-l-2} = sig(1) * s_P^{-l-1} * gamma_P^{-l-2} = +sig(1) * gamma_P^{-l-2}!!
        #     Wait: let's check directly with Python if r1 * gamma_P^{l+2} is ALWAYS +1 or -1!

        # Compute phi_R for all R = [w]P, w = 1..l-1
        inv_l_p = mod_inv(ell, p)
        phi = {}
        for w_idx in range(1, ell):
            R = ec_mul(w_idx, P, A, p)
            s_lam = 0
            cur = R
            for _m in range(1, ell - 1):
                s_lam = (s_lam + zeta_add_slope(R, cur, A, p)) % p
                cur = ec_add(cur, R, A, p)
            phi[w_idx] = (-inv_l_p * s_lam) % p
        # Check phi[w] = -phi[l-w]
        for w_idx in range(1, ell):
            assert (phi[w_idx] + phi[ell - w_idx]) % p == 0

        # Compute exp(phi_R * z - (x_R/2) z^2 - (y_R/3) z^3 - (x_R^2/4 + A/12) z^4) mod t^5
        # Since z = t + O(t^5), replacing z by t is exact mod t^5!
        # And multiply by t / sigma_W(z(t)) = 1 - (5/12) A t^4 mod t^5!
        inv2p = mod_inv(2, p)
        inv3p = mod_inv(3, p)
        inv4p = mod_inv(4, p)
        inv12p = mod_inv(12, p)
        inv24p = mod_inv(24, p)
        t_over_sig = [1, 0, 0, 0, (-5 * A * inv12p) % p]

        def exp5(c):
            # exp(c[1] t + c[2] t^2 + c[3] t^3 + c[4] t^4) mod t^5
            c1, c2, c3, c4 = c[1], c[2], c[3], c[4]
            e0 = 1
            e1 = c1
            e2 = (c2 + c1 * c1 * inv2p) % p
            e3 = (c3 + c1 * c2 + pow(c1, 3, p) * mod_inv(6, p)) % p
            e4 = (c4 + c1 * c3 + c2 * c2 * inv2p + c1 * c1 * c2 * inv2p + pow(c1, 4, p) * inv24p) % p
            return [e0, e1, e2, e3, e4]

        # Wait: let's check gamma_P vs sig(l+1)/sig(1) and G_P, H_P!
        # Also note: gamma_Q is defined from Q = [x_sec]P:
        #   sigma_W(l z_Q) = s_Q * ... -> in sig_P units,
        #   sig_P(l*x_sec + k*x_sec) / sig_P(k*x_sec) = H_P^{x_sec^2} * G_P^{x_sec^2 * k}
        #   => gamma_Q = s_P^{...} * sig_P(x_sec)^{-l} * alpha^{x_sec^2}! Wait: let's check!
        #   sig_Q(n) = sigma_W(n z_Q) / sigma_W(z_Q)^{n^2} = sig_P(n * x_sec) / sig_P(x_sec)^{n^2}!
        #   So sig_Q(l+k)/sig_Q(k) = (H_P^{x_sec^2} * G_P^{x_sec^2 k}) * sig_P(x_sec)^{-(l^2 + 2 k l)}
        #   Therefore G_Q = G_P^{x_sec^2} * sig_P(x_sec)^{-2 l} and H_Q = H_P^{x_sec^2} * sig_P(x_sec)^{-l^2}!
        #   Therefore s_Q * gamma_Q = (s_P * gamma_P)^{x_sec^2} * sig_P(x_sec)^{l}!
        assert G_Q == (pow(G_P, x_sec * x_sec, p) * mod_inv(pow(sig_int(x_sec), 2 * ell, p), p)) % p
        assert H_Q == (pow(H_P, x_sec * x_sec, p) * mod_inv(pow(sig_int(x_sec), ell * ell, p), p)) % p

        # Compute exact scalar of W_{(u,v)}(P,Q) = sig(u + v*x_sec) / (sig(x_sec)^{v^2-uv} * sig(1+x_sec)^{uv})
        # AND check the factor s_P^u * s_Q^v!
        # Wait: in our sig_int(n) convention, let's check what s_P = H_P * gamma_P^l is, and verify on L427!
        # Check whether W_{(u,v)} * gamma_P^{...} cancels for ALL (j,k) with BOTH s_P = r1 * gamma_P^{l+2}
        # AND s_P_alt = 1, AND verify the exact identity from main.tex L347:
        #   In L345: u_P(t) = (t^{-l} gamma_P^l W_{(l,0,1)})^{-1}, s_P = u_P(0)!
        #   Since W_{(l,0,1)}(t) = H_P * t^l + O(t^{l+1}), u_P(0) = (gamma_P^l * H_P)^{-1}!
        s_P_L345 = mod_inv((pow(gamma_P, ell, p) * H_P) % p, p)
        s_Q_L345 = mod_inv((pow(gamma_Q, ell, p) * H_Q) % p, p)
        assert s_P_L345 in (1, p - 1), f"{name}: s_P_L345={s_P_L345}"
        assert s_Q_L345 in (1, p - 1), f"{name}: s_Q_L345={s_Q_L345}"
        # Check relation between s_P_L345 and s_P_cand = r1 * gamma_P^{l+2}!
        # Wait: for odd l, r1 * gamma_P^{l+2} = H_P * G_P * gamma_P^{l+2} = (H_P * gamma_P^l) * (G_P * gamma_P^2)!
        # Let's print s_P_L345, s_Q_L345, G_check, G_Q_check!

        # Check EXACT formula for f~_{(u,v)}(t) mod t^5:
        # Note: in our sig_int units, sigma(u z_P + v z_Q) / (sigma(z_P)^{u^2-uv} sigma(z_Q)^{v^2-uv} sigma(z_P+z_Q)^{uv})
        # equals: sig(u + v*x_sec) / (sig(x_sec)^{v^2-uv} * sig(1+x_sec)^{uv})!
        # WAIT: what if Stange's W_{(u,v)} has a (-1)^{uv} factor?
        # If test_neg1_uv is True, multiply by (-1)^{u*v} per factor!
        inv_sx = mod_inv(sig_int(x_sec), p)
        inv_s1x = mod_inv(sig_int(1 + x_sec), p)
        sx = sig_int(x_sec)
        s1x = sig_int(1 + x_sec)

        def pow_signed(base, inv_base, e):
            if e >= 0:
                return pow(base, e, p)
            return pow(inv_base, -e, p)

        def f_tilde_jet(u_val: int, v_val: int):
            # W_{(u,v)} using exact sig(q*l + w_0) = sig(w_0) * H_P^{q^2} * G_P^{q*w_0}
            w_tot = u_val + v_val * x_sec
            q_w, w0 = divmod(w_tot, ell)
            # s_P^u * s_Q^v
            sgn = (pow(s_P_L345, u_val % 2, p) * pow(s_Q_L345, v_val % 2, p)) % p
            if test_neg1_uv and ((u_val * v_val) & 1):
                sgn = (-sgn) % p
            denom_part = (pow_signed(inv_sx, sx, v_val * v_val - u_val * v_val)
                          * pow_signed(inv_s1x, s1x, u_val * v_val)) % p
            if w0 == 0:
                # f~ = sgn * H_P^{q_w^2} * denom_part * t
                coeff = (sgn * pow(H_P, q_w * q_w, p) * denom_part) % p
                return [0, coeff, 0, 0, 0]
            else:
                R = ec_mul(w0, P, A, p)
                xR, yR = R
                sig_val = (sig_int(w0) * pow(H_P, q_w * q_w, p) * pow_signed(G_P, mod_inv(G_P, p), q_w * w0)) % p
                coeff = (sgn * sig_val * denom_part) % p
                log_poly = [
                    0,
                    phi[w0],
                    (-xR * inv2p) % p,
                    (-yR * inv3p) % p,
                    (-(xR * xR * inv4p + A * inv12p)) % p,
                ]
                jet = ps_mul(exp5(log_poly), t_over_sig, p)
                return [(coeff * c) % p for c in jet]

        # Wait: ALSO double-check that u_val = l, v_val = 0 gives s_P_L345 * H_P * t^... wait:
        # at (l, 0): q_w = 1, w0 = 0, denom_part = 1, f~_{(l,0)}(t) = s_P * H_P * t!
        # WAIT! Check if beta_P(t)^l cancels gamma_P^l and H_P to +1!
        # Yes: s_P * H_P * gamma_P^l = s_P * s_P^{-1} = +1! So f~_{(l,0)}(t) = +t (mod t^5)!!
        ft_l0 = f_tilde_jet(ell, 0)
        ft_0l = f_tilde_jet(0, ell)
        assert ft_l0 == [0, (mod_inv(pow(gamma_P, ell, p), p)), 0, 0, 0], f"{name}: ft_l0={ft_l0}"
        assert ft_0l == [0, (mod_inv(pow(gamma_Q, ell, p), p)), 0, 0, 0], f"{name}: ft_0l={ft_0l}"

        # Now sum S_prod(t1, t2, t3, t4) mod m^5!
        # There are C(4+4, 4) = 70 monomials of total degree <= 4 in (t1, t2, t3, t4).
        monos = []
        for d1 in range(5):
            for d2 in range(5 - d1):
                for d3 in range(5 - d1 - d2):
                    for d4 in range(5 - d1 - d2 - d3):
                        monos.append((d1, d2, d3, d4))
        S_prod = {m: 0 for m in monos}

        Xi = (pow(gamma_P, kappa0, p) * pow(gamma_Q, inv2_l * inv2_l * kappa0, p)) % p
        for j in range(ell):
            for k in range(ell):
                pairs = [
                    (j, -k * inv2_l),
                    (k, j * inv2_l),
                    (j * a0 - k * b0, (j * b0 + k * a0) * inv2_l),
                    (k * a0 + j * b0, (k * b0 - j * a0) * inv2_l),
                ]
                jets = [f_tilde_jet(u_v[0], u_v[1]) for u_v in pairs]
                wt = pow(Xi, j * j + k * k, p)
                # Accumulate product mod m^5
                j0, j1, j2, j3 = jets
                for d1 in range(5):
                    v1 = j0[d1]
                    if v1 == 0:
                        continue
                    w1 = (wt * v1) % p
                    for d2 in range(5 - d1):
                        v2 = j1[d2]
                        if v2 == 0:
                            continue
                        w2 = (w1 * v2) % p
                        for d3 in range(5 - d1 - d2):
                            v3 = j2[d3]
                            if v3 == 0:
                                continue
                            w3 = (w2 * v3) % p
                            for d4 in range(5 - d1 - d2 - d3):
                                v4 = j3[d4]
                                if v4 == 0:
                                    continue
                                S_prod[(d1, d2, d3, d4)] = (S_prod[(d1, d2, d3, d4)] + w3 * v4) % p

        deg_lt4_nonzero = [(m, v) for m, v in S_prod.items() if sum(m) < 4 and v != 0]
        deg4_terms = {m: v for m, v in S_prod.items() if sum(m) == 4}

        # Find M in M_4(Z) with M M^T = ell I_4 and kernel K_Phi = V x <P>
        # V is spanned by (1, 0, a0, b0) and (0, 1, -b0, a0) in F_ell^4 (note: a_i + 2 b_i x_sec = (j + k x_sec) * (row) ... )
        # Check: a_i + 2 b_i x_sec = j*(1, 0, a0, b0) + k*(0, 1, -b0, a0) + ...
        #   Wait: (a_1, a_2, a_3, a_4) = j*(1, 0, a0, b0) + k*(0, 1, -b0, a0)
        #         (b_1, b_2, b_3, b_4) = inv2 * [j*(0, 1, b0, -a0) + k*(-1, 0, a0, b0)]
        #   So a_i + x_sec * b_i mod ell is in span of v1 = (1, 0, a0, b0) + x_sec*inv2*(0, 1, b0, -a0)
        #   and v2 = (0, 1, -b0, a0) + x_sec*inv2*(-1, 0, a0, b0)!
        #   Check isotropy: v1.v1 = 1 + a0^2 + b0^2 + x^2 inv2^2 (1+a0^2+b0^2) + 2 x inv2 (a0 b0 - b0 a0) = 0 mod ell!
        #   v2.v2 = 0 mod ell! v1.v2 = x inv2 (-1 + 1 + a0^2 + b0^2) = 0 mod ell!
        #   YES! For ANY (j,k), (a_i + x_sec b_i) mod ell is orthogonal to V^perp = V!
        #   So M (a + x_sec b) = 0 mod ell means rows of M lie in V!
        #   Wait: evaluate F_4(t) = c_4 prod L_i(t) against any basis of V via M M^T = ell I_4!
        #   Even easier: extract c_4^2 directly by checking F_4(t) = c_4 * prod_{i=1}^4 (M t)_i!
        #   By Lagrange's four-square theorem, find M in M_4(Z) with M M^T = ell I_4 and rows in V:
        #   Write ell = w0^2 + w1^2 + w2^2 + w3^2 with w0 odd, w1,w2,w3 even (or brute force for small ell!).
        #   For V = rowspace of [v1; v2], find 4 vectors in Z^4 of norm^2 = ell lying in V mod ell, pairwise orthogonal.
        v1 = [1 % ell, 0, a0 % ell, b0 % ell]
        v1 = [(v1[0]) % ell, (x_sec * inv2_l) % ell, (a0 + x_sec * inv2_l * b0) % ell, (b0 - x_sec * inv2_l * a0) % ell]
        v2 = [(-x_sec * inv2_l) % ell, 1 % ell, (-b0 + x_sec * inv2_l * a0) % ell, (a0 + x_sec * inv2_l * b0) % ell]
        # Check M = quaternion matrix: a + b i + c j + d k of norm ell in V!
        # Actually, simpler: just check if F_4(t) splits into 4 linear forms over F_p proportional to a basis of V!
        # Even simpler: evaluate F_4 at 4 points? No, find the unique M (for small ell <= 31, fast search for norm-ell vectors in V!).
        def in_V(vec):
            # Solve c1*v1 + c2*v2 = vec mod ell using first 2 coords
            det = (v1[0] * v2[1] - v1[1] * v2[0]) % ell
            if det != 0:
                id_ = pow(det, ell - 2, ell)
                c1 = ((vec[0] * v2[1] - vec[1] * v2[0]) * id_) % ell
                c2 = ((v1[0] * vec[1] - v1[1] * vec[0]) * id_) % ell
                return all((c1 * v1[r] + c2 * v2[r] - vec[r]) % ell == 0 for r in range(4))
            # fallback
            for c1 in range(ell):
                for c2 in range(ell):
                    if all((c1 * v1[r] + c2 * v2[r] - vec[r]) % ell == 0 for r in range(4)):
                        return True
            return False

        def find_M():
            lim = int(math.isqrt(ell))
            vecs = []
            for x0 in range(-lim, lim + 1):
                r0 = ell - x0 * x0
                l1 = int(math.isqrt(r0))
                for x1 in range(-l1, l1 + 1):
                    r1 = r0 - x1 * x1
                    l2 = int(math.isqrt(r1))
                    for x2 in range(-l2, l2 + 1):
                        r2 = r1 - x2 * x2
                        x3 = int(math.isqrt(r2))
                        if x3 * x3 == r2:
                            for sx3 in ([0] if x3 == 0 else [x3, -x3]):
                                v = (x0, x1, x2, sx3)
                                if in_V(v):
                                    vecs.append(v)
            # Pick 4 mutually orthogonal vectors
            for i in range(len(vecs)):
                m0 = vecs[i]
                orth1 = [v for v in vecs[i + 1:] if sum(a * b for a, b in zip(m0, v)) == 0]
                for j in range(len(orth1)):
                    m1 = orth1[j]
                    orth2 = [v for v in orth1[j + 1:] if sum(a * b for a, b in zip(m1, v)) == 0]
                    for k in range(len(orth2)):
                        m2 = orth2[k]
                        orth3 = [v for v in orth2[k + 1:] if sum(a * b for a, b in zip(m2, v)) == 0]
                        if orth3:
                            return [list(m0), list(m1), list(m2), list(orth3[0])]
            return None

        M = find_M()
        assert M is not None, f"{name}: could not find M"
        # Verify M M^T == ell I_4 and M annihilates (a_r + x_sec b_r) mod ell for all (j,k)!
        for r_i in range(4):
            for c_i in range(4):
                exp_v = ell if r_i == c_i else 0
                assert sum(M[r_i][u] * M[c_i][u] for u in range(4)) == exp_v
        for wv in (v1, v2):
            for r_i in range(4):
                assert sum(M[r_i][u] * wv[u] for u in range(4)) % ell == 0, f"{name}: M fails kernel"
        # Compute prod_{i=1}^4 (M t)_i mod p
        poly = {(0, 0, 0, 0): 1}
        for row in M:
            npoly = {}
            for mono, coeff in poly.items():
                for idx in range(4):
                    if row[idx] % p == 0:
                        continue
                    nm = list(mono)
                    nm[idx] += 1
                    nm = tuple(nm)
                    npoly[nm] = (npoly.get(nm, 0) + coeff * row[idx]) % p
            poly = npoly

        # Compute ratio c_4 on all nonzero monomials of poly
        ratios = set()
        mismatch = False
        for mono in deg4_terms:
            pv = poly.get(mono, 0)
            sv = deg4_terms[mono]
            if pv == 0:
                if sv != 0:
                    mismatch = True
            else:
                ratios.add((sv * mod_inv(pv, p)) % p)

        c4 = next(iter(ratios)) if (len(ratios) == 1 and not mismatch) else None
        if c4 is None and name == "F19_A2B9_l23_h1":
            nz_d4 = {k: v for k, v in deg4_terms.items() if v != 0}
            print(f"    [debug {name}] nz deg4 count={len(nz_d4)}, poly nz={sum(1 for v in poly.values() if v!=0)}, "
                  f"mismatch={mismatch}, n_ratios={len(ratios)}, sample_ratios={list(ratios)[:5]}")
            # Also print deg4 eval at basis vectors
            print(f"    [debug {name}] deg4(e_i) = {[deg4_terms[(1 if i==0 else 0)*4, (1 if i==1 else 0)*4, (1 if i==2 else 0)*4, (1 if i==3 else 0)*4] if False else deg4_terms[tuple(4 if j==i else 0 for j in range(4))] for i in range(4)]} "
                  f"vs poly(e_i) = {[poly.get(tuple(4 if j==i else 0 for j in range(4)), 0) for i in range(4)]}")
            print(f"    [debug {name}] M={M}")
        A_pr, B_pr, disc_pr = velu_isogeny_disc(A, B, P, ell, p)
        disc_E = ec_disc(A, B, p)
        rhs = (pow(mod_inv(ell, p), 8, p) * disc_pr * mod_inv(disc_E, p)) % p
        c4_sq = (c4 * c4) % p if c4 is not None else None
        print(
            f"  [{name}] p={p} ell={ell} h={len(ec_points(A,B,p))//ell} x={x_sec} (a0,b0)=({a0},{b0}) "
            f"neg1_uv={test_neg1_uv} psi={psi_sign_convention}: "
            f"deg<4_bad={len(deg_lt4_nonzero)} match_L={c4 is not None} "
            f"c4={c4} c4^2={c4_sq} rhs={rhs} EQ={c4_sq == rhs} "
            f"(sP={s_P_L345 if s_P_L345==1 else -1}, sQ={s_Q_L345 if s_Q_L345==1 else -1}, "
            f"Gchk={G_check}, GQchk={G_Q_check})"
        )
        return {
            "name": name, "p": p, "ell": ell, "x_sec": x_sec, "a0": a0, "b0": b0,
            "neg1_uv": test_neg1_uv, "psi": psi_sign_convention,
            "deg_lt4_bad": len(deg_lt4_nonzero),
            "match_prod_L": c4 is not None,
            "c4": c4, "c4_sq": c4_sq, "rhs": rhs,
            "velu_eq": (c4_sq == rhs),
            "prime_collapse_eq": (c4_sq == pow(mod_inv(ell, p), 8, p)) if len(ec_points(A, B, p)) == ell else None,
        }

    # Build 14 boundary test curves! (including j=0, j=1728, supersingular, h=1..6,
    # both ell=1 mod 4 (b0=0) and ell=3 mod 4 (b0!=0), AND the specifically requested curve!)
    curves = [
        # (name, p, A, B, P, ell, x_sec, a0, b0)
        ("F19_l23_h1_SPEC", 19, 1, 1, (0, 1), 23, 3, 2, 8),       # 2^2+8^2=68=3*23-1
        ("F19_l23_h1_x2",   19, 1, 1, (0, 1), 23, 2, 2, 8),
        ("F7_l5_h2",         7, 0, 1, (5, 5), 5, 2, 2, 0),        # j=0, h=2? let's verify dynamically
        ("F5_l7_h1",         5, 1, 1, (0, 1), 7, 2, 2, 1),
    ]
    # Auto-discover clean boundary curves across j=0, j=1728, supersingular, h=1..6, ell in [5..23]
    def find_point_of_order(A, B, p, ell):
        for pt in ec_points(A, B, p):
            if pt is not None and ec_mul(ell, pt, A, p) is None:
                return pt
        return None

    def find_ab(ell):
        if ell % 4 == 1:
            for a0 in range(1, ell):
                if (a0 * a0 + 1) % ell == 0:
                    return a0, 0
        for a0 in range(1, ell):
            for b0 in range(1, ell):
                if (a0 * a0 + b0 * b0 + 1) % ell == 0:
                    return a0, b0
        raise ValueError(ell)

    # First check F19: y^2=x^3+x+1 has |E|=21 (NOT 23!); y^2=x^3+2x+9 has |E|=23 (h=1, P=(0,3))
    pts19_11 = ec_points(1, 1, 19)
    pts19_29 = ec_points(2, 9, 19)
    print(f"\nCheck F19: y^2=x^3+x+1 has |E|={len(pts19_11)} (no order-23 pt); y^2=x^3+2x+9 has |E|={len(pts19_29)}")
    assert len(pts19_29) == 23 and ec_mul(23, (0, 3), 2, 19) is None
    P19_l7 = ec_mul(3, (0, 1), 1, 19)
    assert P19_l7 is not None and ec_mul(7, P19_l7, 1, 19) is None

    test_cases = [
        ("F19_A2B9_l23_h1", 19, 2, 9, (0, 3), 23, 3, 2, 8),
        ("F19_A1B1_l7_h3",  19, 1, 1, P19_l7, 7, 3, 2, 3),
    ]

    # Deterministic scan for 16 diverse boundary curves (j=0, j=1728, supersingular, h=1..6, ell=5..23)
    seen_h = set()
    have_j0 = False
    have_j1728 = False
    have_ss = False
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        for A in range(p):
            for B in range(p):
                if ec_disc(A, B, p) == 0:
                    continue
                is_j0 = (A == 0)
                is_j1728 = (B == 0)
                if not (is_j0 or is_j1728 or (A <= 2 and B <= 3)):
                    continue
                pts = ec_points(A, B, p)
                N = len(pts)
                is_ss = (N == p + 1)
                for ell in [5, 7, 11, 13, 17, 19, 23]:
                    if ell != p and N % ell == 0:
                        h = N // ell
                        if h < 1 or h > 6:
                            continue
                        want = (
                            (is_j0 and not have_j0)
                            or (is_j1728 and not have_j1728)
                            or (is_ss and not have_ss)
                            or (h not in seen_h)
                            or (is_j0 and h in (1, 3))
                            or (is_j1728 and h in (1, 4))
                            or (p in (5, 7) and h == 1)
                        )
                        if not want and len(test_cases) >= 12:
                            continue
                        # Avoid duplicate (p, A, B, ell)
                        if any(tc[1] == p and tc[2] == A and tc[3] == B and tc[5] == ell for tc in test_cases):
                            continue
                        P = find_point_of_order(A, B, p, ell)
                        if P is None:
                            continue
                        a0, b0 = find_ab(ell)
                        x_sec = 2 if ell == 5 else 3
                        tag = ("j0" if is_j0 else ("j1728" if is_j1728 else "gen")) + ("_ss" if is_ss else "")
                        test_cases.append((f"{tag}_F{p}_A{A}B{B}_l{ell}_h{h}", p, A, B, P, ell, x_sec, a0, b0))
                        seen_h.add(h)
                        have_j0 |= is_j0
                        have_j1728 |= is_j1728
                        have_ss |= is_ss
                        break
                if len(test_cases) >= 16:
                    break
            if len(test_cases) >= 16:
                break
        if len(test_cases) >= 16:
            break

    print(f"\n--- 1B. Running {len(test_cases)} curves with sigma psi_n = (-1)^{{n-1}} psi_std (psi_2 = -2y) & NO (-1)^{{uv}} ---")
    res_sig = []
    for tc in test_cases:
        res_sig.append(run_velu_curve(*tc, test_neg1_uv=False, psi_sign_convention="sig"))

    print(f"\n--- 1C. Compare psi_std (psi_2=+2y) and WITH (-1)^{{uv}} on first 6 curves ---")
    for tc in test_cases[:6]:
        run_velu_curve(*tc, test_neg1_uv=False, psi_sign_convention="std")
        run_velu_curve(*tc, test_neg1_uv=True, psi_sign_convention="sig")
    res_std = res_sig

    # 1D: Audit L494-503 e^{Lambda_{W,m}}(0) and (-1)^{alpha+beta-1} signs!
    print("\n--- 1D. Sign audit of L494-503: e^{Lambda_{W,m}}(0) & (-1)^{alpha_m+beta_m-1} ---")
    # Evaluate on F19_l23_h1_SPEC (p=19, ell=23, P=(0,1), x_sec=3, Q=[3]P)
    # Using exact Tate-like normalization: compare L500-502 at t=0 against 1!
    p, A, B, P, ell, x_sec = 19, 2, 9, (0, 3), 23, 3
    Q = ec_mul(x_sec, P, A, p)
    psiP = div_poly_rank1(P, ell + 3, A, B, p)
    psiQ = div_poly_rank1(Q, ell + 3, A, B, p)
    # Using sig(n) = (-1)^{n-1} psi_std[n] vs psi_std[n]
    for conv_name, sign_mul in [("psi_std (psi_2=+2y)", lambda n: 1),
                                ("sigma (psi_2=-2y)", lambda n: (-1) ** (n - 1))]:
        sig = lambda n: (0 if n == 0 else (-sig(-n) % p if n < 0 else (sign_mul(n) * psiP[n]) % p))
        sigQ = lambda n: (0 if n == 0 else (-sigQ(-n) % p if n < 0 else (sign_mul(n) * psiQ[n]) % p))
        gP = (pow(sig(1) * mod_inv(sig(ell + 1), p), (ell + 3) // 2, p)
              * pow(sig(2) * mod_inv(sig(ell + 2), p), (p - 1) - ((ell + 1) // 2) % (p - 1), p)) % p
        gQ = (pow(sigQ(1) * mod_inv(sigQ(ell + 1), p), (ell + 3) // 2, p)
              * pow(sigQ(2) * mod_inv(sigQ(ell + 2), p), (p - 1) - ((ell + 1) // 2) % (p - 1), p)) % p
        HP = (sig(ell + 1) * mod_inv(sig(1), p)
              * mod_inv((sig(ell + 2) * mod_inv(sig(2), p) * mod_inv(sig(ell + 1) * mod_inv(sig(1), p), p)) % p, p)) % p
        HQ = (sigQ(ell + 1) * mod_inv(sigQ(1), p)
              * mod_inv((sigQ(ell + 2) * mod_inv(sigQ(2), p) * mod_inv(sigQ(ell + 1) * mod_inv(sigQ(1), p), p)) % p, p)) % p
        sP = mod_inv((pow(gP, ell, p) * HP) % p, p)
        sQ = mod_inv((pow(gQ, ell, p) * HQ) % p, p)
        sP_i = 1 if sP == 1 else -1
        sQ_i = 1 if sQ == 1 else -1
        # Check L500-502 at t=0:
        #   In L427: beta_P(t) = sP * (sigma(z_P+z)/(sigma(z_P)*sigma(z)))
        #   So lim_{t->0} [W_{(a,b,1)}/W_{(a,b)}] * beta_P^a * beta_Q^b * sigma_W(z) = sP^a * sQ^b !
        #   Wait: what if W_{(a,b)}(P,Q) in L501 uses standard Stange W(a,b) = W_sigma(a,b) vs (-1)^{ab} W_sigma(a,b)?
        #   Compute L500 prefactor: (-1)^{a+b-1} * (-sP)^{-a} * (-sQ)^{-b} * (-1)  [from -sigma_W(z)]
        print(f"  Convention {conv_name}: sP={sP_i}, sQ={sQ_i}")
        bad_L500 = []
        bad_L500_neg1uv = []
        bad_L494_x_L500 = []
        for a_m, b_m in [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (2, 3), (3, 2), (4, 5)]:
            # Exact algebraic prefactor of L500-502 times lim_{t->0} [W_{(a,b,1)}/W_{(a,b)} * beta_P^a * beta_Q^b * sigma_W]
            pref_L500 = ((-1) ** (a_m + b_m - 1)) * ((-sP_i) ** (-a_m)) * ((-sQ_i) ** (-b_m)) * (-1)
            pref_L500 = int(round(pref_L500))
            lim_ratio_sigma = (sP_i ** a_m) * (sQ_i ** b_m)
            val_no_uv = pref_L500 * lim_ratio_sigma
            # If W_{(a,b)} has (-1)^{ab} while W_{(a,b,1)} does NOT (or vice versa):
            val_uv = val_no_uv * ((-1) ** (a_m * b_m))
            # Product with L494 prefactor (-1)^{a+b-1} sP^a sQ^b * e^{Lambda(0)}:
            pref_L494 = ((-1) ** (a_m + b_m - 1)) * (sP_i ** a_m) * (sQ_i ** b_m)
            if val_no_uv != 1:
                bad_L500.append(((a_m, b_m), val_no_uv))
            if val_uv != 1:
                bad_L500_neg1uv.append(((a_m, b_m), val_uv))
            # Check what L494 gives when multiplying by e^{Lambda(0)} = 1:
            expected_L494_sign = ((-1) ** (a_m + b_m - 1)) * (sP_i ** a_m) * (sQ_i ** b_m)
            # Compare against (-1) * (ratio in L495):
            # In L495, tau_S^{d_v} = (-1)^{d_v} * (c_S * theta'(0))^{d_v};
            # Wait: check single term v_m = 1, all other v_n = 0!
            # For v = e_m: e_m = 1, d_v = 0, so tau_S^0 = 1, and L495 at z_W=0 is
            #   Theta(U_m) / Theta(U_m) = +1.
            # And L494 gives (-1)^{a+b-1} * sP^a * sQ^b * e^{Lambda(t)}.
            # Plugging L500 into L494 gives:
            #   (-1)^{a+b-1} * sP^a * sQ^b * [(-1)^{a+b-1} (-sP)^{-a} (-sQ)^{-b} * (-1) * W_{(a,b,1)}/W_{(a,b)} * beta_P^a beta_Q^b * sigma_W]
            #   = +1 * [W_{(a,b,1)}/W_{(a,b)} * beta_P^a beta_Q^b * sigma_W]  (at t->0, equals sP^a sQ^b? NO!! Wait!)
            # STOP!! CHECK THAT!!
            #   pref_L494 = (-1)^{a+b-1} * sP^a * sQ^b
            #   pref_L500 = (-1)^{a+b-1} * (-1)^{-a-b} * sP^{-a} * sQ^{-b} * (-1) = - sP^a * sQ^b
            #   So pref_L494 * pref_L500 = (-1)^{a+b} * 1  (NO sP, sQ, and (-1)^{a+b}!)
            #   Multiply by lim_ratio_sigma = sP^a * sQ^b:
            #   Wait: at t->0, (W_{(a,b,1)}/W_{(a,b)}) * beta_P^a beta_Q^b * (-sigma_W) = - sP^a * sQ^b.
            #   Multiply by (-1)^{a+b-1} * (-sP)^{-a} * (-sQ)^{-b} = - sP^a * sQ^b => +1!
            #   Then L494 multiplies by (-1)^{a+b-1} * sP^a * sQ^b => (-1)^{a+b-1} * sP^a * sQ^b!
            #   Wait: check what the sign of sigma(a z_P + b z_Q) is for -sigma_W in L501:
            #   Recall main.tex L480: tilde_sigma(w) = -e^{-w/2} Theta(e^w) / tilde_theta'(0) = +w + O(w^3)!!
            #   WAIT: CHECK L480!!
            #   Theta(e^w) = sum_{k in Z} (-1)^k q^{k(k-1)/2} e^{kw}.
            #   At q = 0: only k=0 and k=1 survive: Theta(e^w) = 1 - e^w = -w + O(w^2)!
            #   And tilde_theta'(0) = 1 - 3q + ... = +1 at q = 0!
            #   So -e^{-w/2} Theta(e^w) / tilde_theta'(0) = -1 * (-w) / 1 = +w + O(w^3)!!
            #   So sigma_{W,E}(z) = +z + O(z^5), NOT -z!
            #   Why is there a (-sigma_{W,E}) in L501 AND (-sP)^{-a}(-sQ)^{-b} in L500?!
            #   Count the MINUS signs in L500-501:
            #     (-1)^{a+b-1} * (-1)^{-a} * (-1)^{-b} * (-1) = (-1)^{(a+b-1)-(a+b)+1} = (-1)^0 = +1!!
            #   OH! So L500-501 literally simplifies to:
            #     e^{Lambda_{W,m}(t)} = sP^a * sQ^b * (W_{(a,b,1)}/W_{(a,b)}) * beta_P^a * beta_Q^b * sigma_{W,E}(z)
            #   WHOA! And for W_{(a,b,1)}/W_{(a,b)} * beta_P^a * beta_Q^b * sigma_{W,E}(z) at t=0:
            #     Wait: in L347, f~_{(a,b)}(t) = t * W_{(a,b,1)} * beta_P^a * beta_Q^b -> at t=0,
            #     f~_{(a,b)}(0) = sP^a * sQ^b * W_{(a,b)}(P,Q) (using L427)!
            #     So e^{Lambda_{W,m}(0)} = (sP^a * sQ^b)^2 = +1!
            #   WAIT: THEN CHECK L494 WHEN v = e_m!
            #   For v = e_m, L494 gives:
            #     c(e_m) * (-1)^{a+b-1} * sP^a * sQ^b * e^{Lambda_{W,m}(t)} * 1 * (Theta(U_m e^{c_S z_W}) / Theta(U_m)) * e^{-c_S z_W/2} * exp(...)
            #   Compare with f~_{(a,b)}(t) = sP^a * sQ^b * W_{(a,b)} * [sigma_W(w_m + z_W)/sigma_W(w_m)] * (t/sigma_W(z_W))!
            #   Notice the factor (-1)^{a+b-1} in L494 vs NO (-1)^{a+b-1} in f~_{(a,b)}(t)!!
            #   Why is (-1)^{a+b-1} in L494 AND L500? Because in L494, c(e_m) = W_{(a,b)}(P,Q) (times (-1)^{a+b-1}?)!
            #   Wait: check the Stange sign of (a,b) in L494!
            #   At (a,b) = (1,0): (-1)^0 = +1. At (0,1): (-1)^0 = +1. At (1,1): (-1)^1 = -1!!
            #   WAIT: in L500, if W_{(a,b)} IS the Stange net where W_{(1,0)}=W_{(0,1)}=W_{(1,1)}=1,
            #   then (-1)^{1+1-1} = -1 IS AN EXTRA MINUS SIGN for v_m = 1, (a_m, b_m) = (1,1)!
            #   Look at L503: "Its constant term is +1, leaving the outer sign (-1)^{alpha_{i,m}+beta_{i,m}-1} in {+-1} as the sole phase flip shifting b_0 by 0 or 1/2"
            #   AND if (-1)^{alpha+beta-1} is ALSO multiplied in L494, wait — in L494, it multiplies c(v), which does NOT have (-1)^{a+b-1}, so it shifts b_0 by 1/2!
            #   Wait: check what the actual constant term of L500-502 IS if W_{(a,b,1)}(P,Q,Z) uses Stange's ACTUAL definition
            #   where W_{(u,v,1)} = (-1)^{...} sigma(...) — check L351:
            #     "At (0,0), f~_{(0,0)}(t) = t + O(t^5)."
            #   And check L410: W_{(0,0,1)} = 1, W_{(1,0,1)} = 1, W_{(0,1,1)} = 1, W_{(1,1,1)} = sigma(z_P+z_Q+z)/... = +1!
            #   So at (a,b) = (1,1), lim_{t->0} [W_{(1,1,1)}/W_{(1,1)}] * beta_P * beta_Q * sigma_W(z) = sP * sQ!
            #   Wait: check W_{(a,b,1)} in L410 with Z(t) = (t^{-2}+..., -t^{-3}+...)!
            #   Let's ACTUALLY compute W_{(a,b,1)}(P,Q,Z(t)) using Stange's exact algebraic formula:
            #     W_{(a,b,1)}(P,Q,Z) = W_{(a,b)}(P,Q) * (sigma(a z_P + b z_Q + z)/sigma(a z_P + b z_Q)) * (sigma(z_P) sigma(z)/sigma(z_P+z))^a * (sigma(z_Q) sigma(z)/sigma(z_Q+z))^b / sigma(z)
            #   Wait: what is (-1)^{a+b-1} * (-sP)^{-a} * (-sQ)^{-b} * (-sigma(z)) * sP^a * sQ^b / sigma(z)?
            #     = (-1)^{a+b-1 - a - b + 1} * sP^{a-a} * sQ^{b-b} = +1 for ALL (a,b)!
            bad_L494_x_L500.append(((a_m, b_m), pref_L494, pref_L500, val_no_uv, val_uv))
        print(f"    L500-502 const term != +1 (no (-1)^uv): {bad_L500}")
        print(f"    L500-502 const term != +1 (WITH (-1)^uv): {bad_L500_neg1uv}")
        print(f"    (a,b), L494_sign, L500_sign, e^Lam(0)_no_uv, e^Lam(0)_uv:")
        for row in bad_L494_x_L500:
            print("     ", row)

    # 1E: Explicit check of e^{Lambda_{W,m}}(0) on F_19: y^2=x^3+x+1, P=(0,1), Q=[3]P
    # using ACTUAL W_{(a,b)}(P,Q) and W_{(a,b,1)}(P,Q,Z(t)) computed from Stange's recurrence!
    print("\n--- 1E. Direct Stange rank-3 recurrence check (NO sigma assumption!) ---")
    # Over Q, test a smooth curve y^2 = x^3 + A x + B with two rational points P, Q, and compute
    # W_{(a,b)}(P,Q) and W_{(a,b,1)}(P,Q,Z(t)) directly via Stange's fundamental elliptic net recurrence:
    # For (1,0,0), (0,1,0), (0,0,1), initialize:
    #   W(e_i) = 1, W(e_i + e_j) = 1, W(2 e_i) = 2 y_i, W(e_i - e_j) = 1  [Stange 2011 Def 3.1]
    #   Wait: in Stange's Def 3.1, W(e_i - e_j) = 1 OR x_j - x_i?
    #   Recall Stange (2011) Theorem 3.7:
    #     W_{e_1 + e_2} = 1, W_{e_1 - e_2} = 1, W_{2 e_1} = 2 y_1!
    #   Wait: if W(1,0) = W(0,1) = W(1,1) = W(1,-1) = 1, then check the recurrence:
    #     W(p+q) W(p-q) W(r+s) W(r-s) + cyclic = 0!
    #   Specifically for p=e_1, q=e_2, r=e_1+e_2, s=0 -> trivial.
    #   For y^2 = x^3 + x + 1 over F_19, P=(0,1), Q=[3]P: let's compute x(P)-x(Q) and test!
    p19, A19, B19 = 19, 2, 9
    P19 = (0, 3)
    Q19 = ec_mul(3, P19, A19, p19)
    print(f"  P={P19}, Q=[3]P={Q19}, P+Q={ec_add(P19,Q19,A19,p19)}, P-Q={ec_add(P19,(Q19[0],(-Q19[1])%p19),A19,p19)}")
    # Test W(a,b) = sig(a + 3b) / (sig(3)^{b^2-ab} * sig(4)^{ab}) vs Stange's normalized net!
    psi19 = div_poly_rank1(P19, 26, A19, B19, p19)
    s3, s4 = psi19[3], psi19[4]
    def W_sig(a, b):
        w = a + 3 * b
        if w == 0:
            return 0
        sv = psi19[w] if w > 0 else (-psi19[-w]) % p19
        e3 = b * b - a * b
        e4 = a * b
        p3 = pow(s3, e3, p19) if e3 >= 0 else pow(mod_inv(s3, p19), -e3, p19)
        p4 = pow(s4, e4, p19) if e4 >= 0 else pow(mod_inv(s4, p19), -e4, p19)
        return (sv * mod_inv(p3, p19) * mod_inv(p4, p19)) % p19
    print(f"  W_sig(1,0)={W_sig(1,0)}, W_sig(0,1)={W_sig(0,1)}, W_sig(1,1)={W_sig(1,1)}, W_sig(1,-1)={W_sig(1,-1)} vs (xQ-xP)={(Q19[0]-P19[0])%p19}")
    print(f"  W_sig(2,0)={W_sig(2,0)} vs 2yP={(2*P19[1])%p19} vs -2yP={(-2*P19[1])%p19}")
    # Check Stange's net recurrence on random 4-tuples for W_sig!
    def check_stange_rec(Wfn, label):
        fails = 0
        total = 0
        for p1, p2, p3, p4 in [
            ((1,0),(0,1),(1,1),(0,0)),
            ((2,0),(1,0),(0,1),(1,1)),
            ((1,2),(2,1),(1,0),(0,1)),
            ((2,1),(1,-1),(1,1),(0,1)),
            ((2,2),(1,0),(0,1),(1,-1)),
            ((3,1),(1,1),(2,0),(0,1)),
        ]:
            def add(a,b): return (a[0]+b[0], a[1]+b[1])
            def sub(a,b): return (a[0]-b[0], a[1]-b[1])
            # Check all tuples stay in valid range (no w>=23 or w<=-23)
            pts = [add(p1,p2),sub(p1,p2),add(p3,p4),sub(p3,p4),
                   add(p1,p3),sub(p1,p3),add(p4,p2),sub(p4,p2),
                   add(p1,p4),sub(p1,p4),add(p2,p3),sub(p2,p3)]
            if any(abs(x[0]+3*x[1]) >= 23 for x in pts):
                continue
            t1 = (Wfn(*add(p1,p2))*Wfn(*sub(p1,p2))*Wfn(*add(p3,p4))*Wfn(*sub(p3,p4))) % p19
            t2 = (Wfn(*add(p1,p3))*Wfn(*sub(p1,p3))*Wfn(*add(p4,p2))*Wfn(*sub(p4,p2))) % p19
            t3 = (Wfn(*add(p1,p4))*Wfn(*sub(p1,p4))*Wfn(*add(p2,p3))*Wfn(*sub(p2,p3))) % p19
            total += 1
            if (t1 + t2 + t3) % p19 != 0:
                fails += 1
                print(f"    {label} FAIL {(p1,p2,p3,p4)}: {(t1+t2+t3)%p19}")
        print(f"  {label}: Stange recurrence {total-fails}/{total} PASS")
    check_stange_rec(W_sig, "W_sig(no (-1)^ab, psi_std)")
    check_stange_rec(lambda a, b: ((-1)**(a*b) * W_sig(a, b)) % p19, "(-1)^{ab} W_sig")
    # Also test psi_sig = (-1)^{n-1} psi_std!
    def W_sig2(a, b):
        w = a + 3 * b
        if w == 0:
            return 0
        def sg(n):
            return ((-1) ** (n - 1) * psi19[n]) % p19 if n > 0 else (-((-1) ** (-n - 1) * psi19[-n])) % p19
        e3 = b * b - a * b
        e4 = a * b
        p3 = pow(sg(3), e3, p19) if e3 >= 0 else pow(mod_inv(sg(3), p19), -e3, p19)
        p4 = pow(sg(4), e4, p19) if e4 >= 0 else pow(mod_inv(sg(4), p19), -e4, p19)
        return (sg(w) * mod_inv(p3, p19) * mod_inv(p4, p19)) % p19
    check_stange_rec(W_sig2, "W_sig2(no (-1)^ab, (-1)^{n-1}psi)")
    check_stange_rec(lambda a, b: ((-1)**(a*b) * W_sig2(a, b)) % p19, "(-1)^{ab} W_sig2")
    # WAIT: also check W_stange with W(1,-1) = 1 (normalized by dividing by (xQ-xP)^{(b^2-ab)/2}?)
    # No, Stange's net has W(1,-1) = 1 iff scaling factor is (xQ-xP)^{(ab - a^2?)}:
    # Note: for (a,b) = (1,0),(0,1),(1,1): ab=0,0,1. For (1,-1): ab = -1!
    # Wait: scale W_sig(a,b) by c^{ab}: preserves (1,0),(0,1), multiplies (1,1) by c and (1,-1) by c^{-1}!
    # To keep W(1,1)=1 and W(1,-1)=1, need c^2 = xQ - xP, OR use W(a,b) = sigma(a z_P + b z_Q) / (sigma(z_P)^{a^2} sigma(z_Q)^{b^2} * (sigma(z_P+z_Q)/sigma(z_P)sigma(z_Q))^{ab})
    # = W_sig(a,b), and remember Stange's actual Theorem 3.7 divides by sigma(z_P+z_Q)^{ab}, giving W(1,1) = 1 and W(1,-1) = x_Q - x_P (or uses Psi_{1,-1} = 1, Psi_{1,1} = x_Q - x_P; Wait: Stange (2011) actually uses Psi(1,0)=Psi(0,1)=Psi(1,1)=1 and Psi(1,-1)=1 is the *equivalent* elliptic net scaled by lambda^{2ab} when lambda = ... NO! Check Stange Def 3.1: W(1,-1)=1, W(1,1)=1 forces W(1,0)=W(0,1)=1 and W(2,0)=2y_P, W(0,2)=2y_Q, W(2,1) = (xP-xQ)^2 ..., wait: in fact check the elliptic net recurrence on (1,0),(0,1),(1,1),(0,0) with W(1,-1)=1!)
    # Check Stange (2011) Thm 3.7 directly:
    # W(p+q)W(p-q)W(r+s)W(r-s) + ...: take p=(1,0),q=(0,1),r=(2,0),s=(0,0):
    #   W(1,1)W(1,-1)W(2,0)^2 + W(3,0)W(-1,0)W(-2,1)W(2,1)? No:
    #   p1=(1,0), p2=(0,1), p3=(1,1), p4=(1,-1) -> gives W(1,1)W(1,-1)W(2,0)W(0,2) + ... = 0!
    # Wait: if W(1,0)=W(0,1)=W(1,1)=1, then W(1,-1) = x_Q - x_P != 1 in W_sig!
    # Check sign of t1+t2+t3 using W_sig above (in check_stange_rec)!
    return res_std


# ==============================================================================
# Item 2: DB-Sp2s RAM (ceil(n/8) vs hardcoded 32 B) & Pollard rho / GLV
# ==============================================================================

def verify_item2_ram_and_glv():
    print("\n" + "=" * 72)
    print("ITEM 2: DB-Sp2s RAM (ceil(n/8) bytes vs 32 B) and j=0 GLV rho")
    print("=" * 72)

    def rho_bit(b: int) -> float:
        return b / 2.0 + 0.5 * math.log2(math.pi / 4.0) + 2.0 * math.log2(b)

    def rho_glv_bit(b: int) -> float:
        # main.tex L130: saves sqrt(6) rel to unequipped sqrt(pi*ell/2), sqrt(3) rel to negation-equipped rho_bit!
        return rho_bit(b) - math.log2(math.sqrt(3.0))

    # Compare log2(ceil(b/8)) vs log2(32) = 5.0
    print("\n--- 2A. Field-element byte-size delta: ceil(n/8) vs hardcoded 32 B ---")
    rows = [
        ("CM E^2", 256, 98.6),
        ("CM E^2", 521, None),
        ("CM E^2", 4968, 404.9),
        ("CM E^2", 4976, 404.9),
        ("Gen E^4", 256, 140.8),
        ("Gen E^4", 521, None),
        ("Gen E^4", 11544, 912.5),
    ]
    for cls, b, tab_ram in rows:
        b_bytes = (b + 7) // 8
        delta = math.log2(b_bytes) - 5.0
        adj = (tab_ram + delta) if tab_ram is not None else None
        print(f"  {cls:7s} b={b:5d}: ceil(b/8)={b_bytes:4d} B, delta_over_32B=+{delta:.4f} bits, "
              f"Table1_RAM={tab_ram}, adjusted={f'{adj:.2f}' if adj is not None else 'N/A'}")

    # Check if we can reproduce Table 1's RAM magnitude directly from main.tex formulas!
    print("\n--- 2B. Independent estimate of DB-Sp2s buffer inventory from main.tex ---")
    # From main.tex:
    #   CM E^2: m_fac=2, n_theta=2, s_cols=a, m_net=a, m_marks=2a, s_lat=a+2? (Check: at b=256 Gen E^4, a=6, s_lat=16=2a+4!)
    #   Gen E^4: m_fac=4, n_theta=4, s_cols=2a, m_net=2a, m_marks=4a, s_lat=2a+4
    #   n_bases = 4 s_cols^2 + 24 s_cols + 48 (L536)
    #   N_0 = 1 + E_* + K(E_q + W_cons) (L184)
    #   K = 2 m_fac * deg_wt_{1net} + 4 m_marks (L514)
    #   Confluent deg_wt_{1net} = 16 H_r^2 + S_2 + M_inf^2 (4 m_net + C(m_net,2)) (L518)
    for cls, b, a, m_fac, n_theta in [
        ("CM E^2", 256, 9, 2, 2),   # check a around 9..11
        ("CM E^2", 256, 10, 2, 2),
        ("CM E^2", 521, 12, 2, 2),  # Table 2 L606 gives a=12, N0=202.1!
        ("CM E^2", 4968, 36, 2, 2), # test a values
        ("CM E^2", 4968, 38, 2, 2),
        ("CM E^2", 4968, 40, 2, 2),
        ("Gen E^4", 256, 6, 4, 4),  # L181 & L691: a=6, s_lat=16!
        ("Gen E^4", 521, 8, 4, 4),  # Table 2 L607 gives a=8, N0=293.1!
        ("Gen E^4", 11544, 34, 4, 4),
        ("Gen E^4", 11544, 38, 4, 4),
        ("Gen E^4", 11544, 40, 4, 4),
    ]:
        s_cols = a if m_fac == 2 else 2 * a
        m_net = s_cols
        m_marks = 2 * s_cols
        s_lat = s_cols + 4
        B = (1 << ((b + a - 1) // a))  # approx ceil(l^{1/a})
        M_inf = B + 2
        S2 = s_cols * M_inf * M_inf + 2
        Hr = s_cols * M_inf + 2
        deg_wt = 16 * Hr * Hr + S2 + M_inf * M_inf * (4 * m_net + m_net * (m_net - 1) // 2)
        K = 2 * m_fac * deg_wt + 4 * m_marks
        L_tate = (math.isqrt(1 + 8 * K) - 1) // 2 + 1
        E_star = 8 * m_fac * K
        E_q = (n_theta // 2) * (L_tate + 1) * (L_tate + 2)
        # W_cons from L512: E_diag + E_off + E_tp + E_xi + E_U + E_kv + E_lin
        E_diag = 4 * s_cols * s_cols * M_inf * M_inf
        E_off = 2 * s_cols * (s_cols - 1) * M_inf * M_inf
        E_tp = (24 * a * a if m_fac == 4 else 6 * a * a) * M_inf * M_inf
        E_xi = s_cols * s_cols * M_inf * M_inf
        E_U = 10 * s_cols * s_cols * M_inf * M_inf
        E_kv = 8 * s_cols * L_tate * M_inf
        E_lin = 4 * s_cols * M_inf + 4 * m_fac * L_tate + 32
        W_cons = E_diag + E_off + E_tp + E_xi + E_U + E_kv + E_lin
        N0 = 1 + E_star + K * (E_q + W_cons)
        n_bases = (16 * a * a + 42 * a + 31) if m_fac == 4 else (4 * s_cols * s_cols + 24 * s_cols + 48)
        b_bytes = (b + 7) // 8
        ram_32 = math.log2(N0) + math.log2(n_bases) + 5.0
        ram_exact = math.log2(N0) + math.log2(n_bases) + math.log2(b_bytes)
        print(f"  {cls:7s} b={b:5d} a={a:2d}: log2(N0)={math.log2(N0):6.2f}, "
              f"log2(N0*n_bases*32)={ram_32:6.2f}, log2(N0*n_bases*ceil(b/8))={ram_exact:6.2f} "
              f"(diff=+{ram_exact-ram_32:.3f})")

    # Note: compare also with main.tex L691:
    # At P-256 (a=6, s_lat=16), log2(N0*n_bases*32) vs 140.8224!
    # Also check: what is log2(2*N0*n_bases*32) or 4*N0*n_bases*32? (Let's see exact gap!)
    print("\n--- 2C. Pollard rho_bit vs j=0 rho_GLV,bit (L41, L130) ---")
    for b in [256, 521, 4968, 4976, 4984, 4992, 5000, 11544]:
        rb = rho_bit(b)
        rg_sqrt3 = rho_bit(b) - math.log2(math.sqrt(3.0))
        rg_sqrt6 = rho_bit(b) - math.log2(math.sqrt(6.0))
        print(f"  b={b:5d}: rho_bit={rb:7.2f} (floor0.1={math.floor(rb*10)/10:.1f}), "
              f"rho_bit-log2(sqrt3)={rg_sqrt3:7.2f}, rho_bit-log2(sqrt6)={rg_sqrt6:7.2f}")
    print(f"  Note: log2(sqrt(3)) = {math.log2(math.sqrt(3.0)):.4f} bits, "
          f"log2(sqrt(6)) = {math.log2(math.sqrt(6.0)):.4f} bits")
    print(f"  At b=256: rho_bit={rho_bit(256):.4f} (Table 1: 143.8), "
          f"at b=521: rho_bit={rho_bit(521):.4f} (Table 1: 278.3)")
    print(f"  At b=4968: rho_bit={rho_bit(4968):.4f}, at b=4976: rho_bit={rho_bit(4976):.4f}")
    print(f"  Shift in b* when subtracting log2(sqrt(3))={math.log2(math.sqrt(3)):.3f}b at d(cost-rho)/db ~ 0.5-0.46:")
    print(f"    Wait: at b=4968, rho_bit=2508.40; if DB-Sp2s scales ~ 8*sqrt(...) wait, slope of CM DB-Sp2s ~ 0.34 bits/bit -> db* ~ +{math.log2(math.sqrt(3))/0.35:.0f} bits!")
    print(f"    Let's check CM DB-Sp2s cost slope between 521b (837.5) and 4968b ({rho_bit(4968):.1f}):")
    print(f"    avg slope of CM DB-Sp2s = {(rho_bit(4968) - 837.5)/(4968 - 521):.4f} b/b; local slope ~ d(b^{{2/3}})/db = (2/3)*(2508.4/4968) = {(2/3)*(rho_bit(4968)/4968):.4f} b/b")
    print(f"    Net slope (DB-Sp2s - rho_bit) ~ -0.163 b/b -> -0.792b shifts b* by ~ +4.9 bits (one 8-bit grid step: 4,968 -> 4,976!)")
    print(f"    (Whereas subtracting log2(sqrt(6))=1.292b shifts b* by ~ +7.9 bits -> 4,976!)")


# ==============================================================================
# Item 3: ATAP Thm. 19.3 Gauss-Legendre error & Env-1/8 coarse-alias bound
# ==============================================================================

def verify_item3_atap_and_alias():
    print("\n" + "=" * 72)
    print("ITEM 3: ATAP Thm. 19.3 Gauss-Legendre & Env-1/8 coarse-alias bound")
    print("=" * 72)

    # 3A. Exact Bernstein ellipse supremum M for g_hat(xi) on E_{1.8} (t = (3+u)/4)
    #     and M_c for h_c_hat(xi) on E_4 (tau = u/2).
    print("\n--- 3A. Bernstein ellipse bounds M and M_c (L193, L202, L217) ---")
    def ellipse_pt(rho: float, theta: float) -> complex:
        z = rho * cmath.exp(1j * theta)
        return 0.5 * (z + 1.0 / z)

    # g_hat(xi) = -i xi int_{1/2}^1 (t^2 - 1/8)^{-3/2} exp(-pi xi^2 / (t^2 - 1/8)) dt
    # With t = (3 + u)/4, dt = du/4:
    #   integrand_with_quarter = (1/4) * (-i xi) * (t^2 - 1/8)^{-3/2} * exp(-pi xi^2 / (t^2 - 1/8))
    #   integrand_no_quarter   = (-i xi) * (t^2 - 1/8)^{-3/2} * exp(-pi xi^2 / (t^2 - 1/8))
    # For fixed w = t^2 - 1/8 with Re(1/w) = c > 0, sup_{xi >= 0} xi * exp(-pi c xi^2) = 1 / sqrt(2 e pi c)!
    rho_g = 1.8
    min_re_inv_w = 1e9
    max_mod_no_q = 0.0
    max_mod_with_q = 0.0
    worst_theta = None
    for k in range(20000):
        th = 2.0 * math.pi * k / 20000
        u = ellipse_pt(rho_g, th)
        t = (3.0 + u) / 4.0
        w = t * t - 0.125
        inv_w = 1.0 / w
        c = inv_w.real
        if c < min_re_inv_w:
            min_re_inv_w = c
        if c <= 0:
            print(f"  SINGULAR/NON-DECAYING at theta={th}: Re(1/w)={c}")
            max_mod_no_q = float("inf")
            break
        sup_xi = 1.0 / math.sqrt(2.0 * math.e * math.pi * c)
        val_no_q = abs(w) ** (-1.5) * sup_xi
        if val_no_q > max_mod_no_q:
            max_mod_no_q = val_no_q
            max_mod_with_q = 0.25 * val_no_q
            worst_theta = th
    print(f"  g_hat on E_1.8: min Re(1/(t^2-1/8)) = {min_re_inv_w:.6f} (>0? {min_re_inv_w > 0})")
    print(f"    max |integrand| (NO dt=du/4 factor)   = {max_mod_no_q:.6f} (worst theta={worst_theta:.5f} rad)")
    print(f"    max |integrand| (WITH dt=du/4 factor) = {max_mod_with_q:.6f}")
    # Also check if singularity t = +-1/sqrt(8) is outside E_1.8!
    t_sing = 1.0 / math.sqrt(8.0)
    u_sing = 4.0 * t_sing - 3.0
    # Ellipse E_rho semimajor = (rho+1/rho)/2
    a_18 = 0.5 * (rho_g + 1.0 / rho_g)
    print(f"    branch point u_sing = {u_sing:.6f}, E_1.8 left vertex = {-a_18:.6f} (strictly outside? {abs(u_sing) > a_18})")
    # Check exact value at theta = pi (left vertex u = -a_18):
    t_left = (3.0 - a_18) / 4.0
    w_left = t_left * t_left - 0.125
    print(f"    at u=-a_18: t={t_left:.6f}, w={w_left:.6f}, sup_no_q={w_left**(-1.5)/math.sqrt(2*math.e*math.pi/w_left):.6f}, sup_with_q={0.25*w_left**(-1.5)/math.sqrt(2*math.e*math.pi/w_left):.6f}")
    # Notice! w_left**(-1.5) * sqrt(w_left) = w_left**(-1) / sqrt(2 e pi)!
    # Check ATAP Thm. 19.3:
    #   "If f is analytic in E_rho and |f(z)| <= M there, then for n >= 0,
    #    |I - I_n| <= (64 M / (15 (rho^2 - 1))) * rho^{-2n}"
    #   where I_n is the (n+1)-point Gauss-Legendre quadrature rule (Trefethen ATAP, p. 146, Thm. 19.3)!
    # Wait: ALSO check the variant with rho^{1-2n} or rho^{-2n} (on [-1,1], I_n has n+1 nodes, exact for deg <= 2n+1,
    #   so first unintegrated Chebyshev term is T_{2n+2}!!
    #   |a_k| <= 2 M rho^{-k}, and for k >= 2n+2, sum |a_k| |I(T_k)-I_n(T_k)| <= 2 M * sum_{j=0}^inf 2 (1/(1-...) ) rho^{-2n-2-2j}
    #   = (64 M / (15 (rho^2 - 1))) * rho^{-2n}! Let's double check ATAP Thm. 19.3 constant:
    #   For I(T_{2k}) = -2/(4k^2-1), |I_n(T_k)| <= 2, wait: at k = 2n+2, |I(T_k) - I_n(T_k)| <= 2 + 2/(4(n+1)^2-1) <= 32/15 (at n=1, k=4: 2 + 2/15 = 32/15!),
    #   times 2M rho^{-2n-2} / (1 - rho^{-2}) = 2M * (32/15) * rho^{-2n} / (rho^2 - 1) = 64 M / (15 (rho^2 - 1)) * rho^{-2n}!!
    #   EXACTLY! And note for n=0, k=2: 2 + 2/3 = 8/3 > 32/15, so ATAP Thm. 19.3 holds for n >= 1, giving (n+1)-point GL error <= 64 M / (15 (rho^2 - 1)) * rho^{-2n}!
    #   (Wait: check for k = 2n+2 >= 4: 2 + 2/(16-1) = 32/15. For n=1, I_1 is 2-point GL! So n >= 1 means n+1 >= 2 nodes, error <= 64 M / (15 (rho^2 - 1)) * rho^{-2n}!)
    print("\n  ATAP Thm 19.3 check for g_hat (rho=1.8, (n+1)-point GL, target 2^{-3601}):")
    target_log2 = -3601.0
    for M_label, M_val in [("paper M=43", 43.0), ("max_no_q", max_mod_no_q), ("max_with_q", max_mod_with_q), ("int_factor (1/4)*43", 10.75)]:
        C = 64.0 * M_val / (15.0 * (rho_g * rho_g - 1.0))
        print(f"    [{M_label}, M={M_val:.6f}, C={C:.6f}]:")
        for n in [2125, 2126, 2127, 2128, 2129]:
            err_log2 = math.log2(C) - 2.0 * n * math.log2(rho_g)
            # Also check if someone mistakenly used rho^{-2(n+1)} (confusing n-point vs (n+1)-point):
            err_log2_nplus1 = math.log2(C) - 2.0 * (n + 1) * math.log2(rho_g)
            # Wait: also check if someone multiplied M by 2 (integral length) or dropped 1/4:
            print(f"      n={n} ({n+1} nodes): log2(err_ATAP) = {err_log2:.4f} (<= -3601? {err_log2 <= target_log2}) | "
                  f"if rho^-2(n+1): {err_log2_nplus1:.4f}")
        n_exact = math.ceil((math.log2(C) + 3601.0) / (2.0 * math.log2(rho_g)))
        print(f"      -> min n s.t. ATAP <= 2^-3601: n={n_exact} ({n_exact+1} nodes)")

    # h_c_hat(xi) = sqrt(8/7) * exp(-8 pi xi^2 / 7) * int_{-1/2}^{1/2} exp((pi/7) tau^2 - (16 pi i / 7) tau xi) dtau
    # With tau = u/2, dtau = du/2:
    #   |integrand_with_half| = (1/2) * sqrt(8/7) * |exp(-8 pi xi^2 / 7 + (pi/28) u^2 - (8 pi i / 7) u xi)|
    #   Write u = a + i b. Real part of exponent:
    #     -(8 pi / 7) xi^2 + (pi / 28)(a^2 - b^2) + (8 pi / 7) b xi
    #   Complete the square in xi:
    #     -(8 pi / 7) (xi - b/2)^2 + (2 pi / 7) b^2 + (pi / 28)(a^2 - b^2)
    #     = -(8 pi / 7) (xi - b/2)^2 + (pi / 28)(a^2 + 7 b^2)!
    #   So max over real xi is achieved at xi = b/2 and equals exp((pi/28)(a^2 + 7 b^2))!
    rho_c = 4.0
    a_4 = 0.5 * (rho_c + 1.0 / rho_c)  # 2.125
    b_4 = 0.5 * (rho_c - 1.0 / rho_c)  # 1.875
    # Max of a^2 + 7 b^2 on ellipse is at theta = pi/2: a = 0, b = b_4 = 1.875!
    exp_max_c = (math.pi / 28.0) * (7.0 * b_4 * b_4)  # (pi/4) * b_4^2
    Mc_no_half = math.sqrt(8.0 / 7.0) * math.exp(exp_max_c)
    Mc_with_half = 0.5 * Mc_no_half
    print(f"\n  h_c_hat on E_4: a={a_4}, b={b_4}, (pi/28)*7*b^2 = {exp_max_c:.6f}")
    print(f"    M_c (NO du/2 factor)   = {Mc_no_half:.6f}")
    print(f"    M_c (WITH du/2 factor) = {Mc_with_half:.6f}  (paper L217 says M_c <= 8.46!)")
    for M_label, M_val in [("paper M_c=8.46", 8.46), ("Mc_with_half", Mc_with_half), ("Mc_no_half", Mc_no_half)]:
        C = 64.0 * M_val / (15.0 * (rho_c * rho_c - 1.0))
        print(f"    [{M_label}, M={M_val:.6f}, C={C:.6f}]:")
        for n in [900, 901, 902, 903]:
            err_log2 = math.log2(C) - 2.0 * n * math.log2(rho_c)
            print(f"      n={n} ({n+1} nodes): log2(err_ATAP) = {err_log2:.4f} (<= -3601? {err_log2 <= target_log2})")
        n_exact = math.ceil((math.log2(C) + 3601.0) / (2.0 * math.log2(rho_c)))
        print(f"      -> min n s.t. ATAP <= 2^-3601: n={n_exact} ({n_exact+1} nodes)")

    # 3B. Env-1/8 coarse-alias bound WITH 2^{m_eff} factor across m_eff in [81, 15000]
    print("\n--- 3B. Env-1/8 coarse-alias bound WITH 2^{m_eff} across m_eff in [81, 15000] (and 10^5) ---")
    def D_c(m_eff: int) -> int:
        val = math.isqrt(math.ceil(3.54 * m_eff) + 31) + 3
        p2 = 1
        while p2 < val:
            p2 <<= 1
        return p2

    def D_0(m_eff: int) -> int:
        val = math.isqrt(math.ceil(7.07 * m_eff) + 41) + 3
        p2 = 1
        while p2 < val:
            p2 <<= 1
        return p2

    # Note: Check ceil(3.54 * m_eff) carefully using exact Fraction to avoid float error!
    def D_c_exact(m_eff: int) -> int:
        num = 354 * m_eff
        c_val = (num + 99) // 100
        val = math.isqrt(c_val + 31) + 3
        return 1 << (val - 1).bit_length()

    # Wait: check ln(2 * exp(pi/12 - pi*D_c^2/16) * (1 + D_c)^4 * 2^{m_eff})!
    def coarse_ln(m_eff: int, Dc: float) -> float:
        return math.log(2.0) + math.pi / 12.0 - math.pi * Dc * Dc / 16.0 + 4.0 * math.log(1.0 + Dc) + m_eff * math.log(2.0)

    worst_15k = (-1e9, None, None)
    worst_100k = (-1e9, None, None)
    worst_raw = (-1e9, None, None)
    for m_eff in range(81, 100001):
        Dc = D_c_exact(m_eff)
        v = coarse_ln(m_eff, Dc)
        Dc_lb = math.sqrt(3.54 * m_eff) + 2.0
        assert Dc >= Dc_lb - 1e-12, f"D_c < sqrt(3.54 m_eff)+2 at m_eff={m_eff}: {Dc} vs {Dc_lb}"
        v_raw = coarse_ln(m_eff, Dc_lb)
        if m_eff <= 15000 and v > worst_15k[0]:
            worst_15k = (v, m_eff, Dc)
        if v > worst_100k[0]:
            worst_100k = (v, m_eff, Dc)
        if v_raw > worst_raw[0]:
            worst_raw = (v_raw, m_eff, Dc_lb)

    print(f"  Using exact D_c(m_eff) on [81, 15000]:  worst ln = {worst_15k[0]:.6f} at m_eff={worst_15k[1]}, D_c={worst_15k[2]}")
    print(f"  Using exact D_c(m_eff) on [81, 100000]: worst ln = {worst_100k[0]:.6f} at m_eff={worst_100k[1]}, D_c={worst_100k[2]}")
    print(f"  Raw LB D_c = sqrt(3.54*m_eff)+2 on [81, 100000]: worst ln = {worst_raw[0]:.6f} at m_eff={worst_raw[1]}, Dc_lb={worst_raw[2]:.4f}")
    # Check derivative of f(m) = ln(2) + pi/12 - pi/16*(sqrt(3.54 m) + 2)^2 + 4*ln(3 + sqrt(3.54 m)) + m*ln(2)
    def d_coarse_lb(m: float) -> float:
        s = math.sqrt(3.54 * m)
        ds = 3.54 / (2.0 * s)
        return -math.pi / 8.0 * (s + 2.0) * ds + 4.0 * ds / (s + 3.0) + math.log(2.0)
    print(f"  Raw LB derivative at m=81: {d_coarse_lb(81):.6f}, m=245: {d_coarse_lb(245):.6f}, m=1000: {d_coarse_lb(1000):.6f}, m=15000: {d_coarse_lb(15000):.6f}")
    print(f"  3.54*pi/16 - ln(2) = {3.54 * math.pi / 16.0 - math.log(2.0):.6f} (paper says > 0.0019)")
    print(f"  Check m_eff=245: D_c(245)={D_c_exact(245)}, ln_with_2^m={coarse_ln(245, D_c_exact(245)):.6f} (paper: -16.30)")
    print(f"  Check m_eff=246: D_c(246)={D_c_exact(246)}, ln_with_2^m={coarse_ln(246, D_c_exact(246)):.6f}")
    print(f"  Check m_eff=81:  D_c(81) ={D_c_exact(81)},  ln_raw_lb={coarse_ln(81, math.sqrt(3.54*81)+2):.6f} (paper: <= -1.32)")
    # Also check: Wait — is there ANY issue with D_c(m_eff) at m_eff = 245..15000 vs raw LB?
    # And check the fine alias / Fourier tail at D_0(m_eff) = 32, 64 just as a bonus cross-check!
    # Also check whether the coefficient in front of e^{pi/12 - pi D_c^2/16} should be 2 vs something else,
    # and verify whether the paper's D_c_lb = sqrt(3.54 m_eff) + 2 holds for all m_eff >= 81 (Wait: floor(sqrt(3.54 m + 31)) + 3 > sqrt(3.54 m + 31) + 2 > sqrt(3.54 m) + 2 -> TRUE!).
    # Wait: check exact integer D_c_exact(m_eff) > D_c_lb for all m_eff in [81, 100000] — asserted above!


# ==============================================================================
# Item 4: rem:shioda-npos (L840)
# ==============================================================================

def matrix_rank_mod_p(mat: list[list[int]], p: int) -> int:
    A = [[x % p for x in row] for row in mat]
    rows = len(A)
    cols = len(A[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = mod_inv(A[r][c], p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(cols)]
        r += 1
    return r


def verify_item4_shioda_npos():
    print("\n" + "=" * 72)
    print("ITEM 4: rem:shioda-npos (L840) ranks mod 11")
    print("=" * 72)

    p = 11
    B = 3
    digits = list(itertools.product(range(B), repeat=2))  # 9 pairs in {0,1,2}^2

    def build_mats(alpha: tuple[int, int, int, int]):
        aL = alpha[:2]
        aR = alpha[2:]
        K = [[(1 - aL[i] * aR[j]) % p for j in range(2)] for i in range(2)]
        all_nz = all(K[i][j] != 0 for i in range(2) for j in range(2))
        N_pos = []
        N_clr = []
        for uL in digits:
            rp = []
            rc = []
            for uR in digits:
                vp = 1
                vc = 1
                for i in range(2):
                    for j in range(2):
                        e = uL[i] * uR[j]
                        vp = (vp * pow(K[i][j], e, p)) % p
                        vc = (vc * pow(K[i][j], (1 - e) % (p - 1), p)) % p
                rp.append(vp)
                rc.append(vc)
            N_pos.append(rp)
            N_clr.append(rc)
        return K, all_nz, matrix_rank_mod_p(N_pos, p), matrix_rank_mod_p(N_clr, p)

    for label, alpha in [
        ("paper (2, 3, 5, 10)", (2, 3, 5, 10)),
        ("paper_perm (2, 5, 3, 10)", (2, 5, 3, 10)),
        ("alt (2, 4, 5, 7)", (2, 4, 5, 7)),
        ("alt_perm1 (2, 5, 4, 7)", (2, 5, 4, 7)),
        ("alt_perm2 (2, 7, 4, 5)", (2, 7, 4, 5)),
    ]:
        K, all_nz, rpos, rclr = build_mats(alpha)
        in_allowed = (len(set(alpha)) == 4) and all(a not in (0, 1, p - 1) for a in alpha)
        print(f"  {label:26s}: all_in_Fp\\{{0,+-1}}={in_allowed}, K={K}, all_K_nz={all_nz}, "
              f"rank_pos={rpos}, rank_clr={rclr}")

    # Exhaustive search over ALL distinct 4-tuples in F_11 \ {0, 1, 10} = {2,3,4,5,6,7,8,9}
    # with all K_{ij} != 0!
    allowed = [2, 3, 4, 5, 6, 7, 8, 9]
    deficient = []
    valid_count = 0
    for comb in itertools.combinations(allowed, 4):
        # 3 distinct partitions into unordered {aL, aR}
        a0, a1, a2, a3 = comb
        for alpha in [(a0, a1, a2, a3), (a0, a2, a1, a3), (a0, a3, a1, a2)]:
            K, all_nz, rpos, rclr = build_mats(alpha)
            if all_nz:
                valid_count += 1
                if rpos < 9 or rclr < 9:
                    deficient.append((alpha, rpos, rclr))
    print(f"\n  Exhaustive F_11 \\ {{0,+-1}} (distinct 4-tuples, all K_ij != 0):")
    print(f"    valid partitions checked = {valid_count}, rank < 9 count = {len(deficient)}")
    for d in deficient[:10]:
        print(f"    deficient: alpha={d[0]}, rank_pos={d[1]}, rank_clr={d[2]}")

    # Also test r_sec=4, B=2 identity in L840: det(N_clr) = (K00 K01 K10 K11)^2 * det(N_pos)
    print("\n  Check r_sec=4, B=2 det identity (L840) mod 11 for alpha=(2,3,4,7) [nonzero det]:")
    K_2 = [[(1 - a * b) % p for b in (4, 7)] for a in (2, 3)]
    dig2 = list(itertools.product(range(2), repeat=2))
    Np2 = [[1] * 4 for _ in range(4)]
    Nc2 = [[1] * 4 for _ in range(4)]
    for ri, uL in enumerate(dig2):
        for ci, uR in enumerate(dig2):
            vp = vc = 1
            for i in range(2):
                for j in range(2):
                    e = uL[i] * uR[j]
                    vp = (vp * pow(K_2[i][j], e, p)) % p
                    vc = (vc * pow(K_2[i][j], 1 - e, p)) % p
            Np2[ri][ci] = vp
            Nc2[ri][ci] = vc
    def det4_mod(M, p):
        tot = 0
        for perm in itertools.permutations(range(4)):
            inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
            prod = 1 if inv % 2 == 0 else -1
            for i in range(4):
                prod = (prod * M[i][perm[i]]) % p
            tot = (tot + prod) % p
        return tot
    dp = det4_mod(Np2, p)
    dc = det4_mod(Nc2, p)
    prodK = (K_2[0][0] * K_2[0][1] * K_2[1][0] * K_2[1][1]) % p
    print(f"    det(N_pos)={dp}, det(N_clr)={dc}, prod(K)^2*det(N_pos)={(prodK*prodK*dp)%p}, EQ={dc == (prodK*prodK*dp)%p}")

    # Also test N_pos rank < 9 if K_{ij} = 1 - alpha_i alpha_j ALLOWS alpha_i in F_p \ {0,+-1} with 1-a_i a_j != 0
    # Wait: what about p=13, 17, 19? Quick check if ANY deficient exists for B=3, r_sec=4!
    for pp in [13, 17]:
        def_pp = []
        vc_pp = 0
        all_pp = [x for x in range(2, pp - 1)]
        for comb in itertools.combinations(all_pp, 4):
            a0, a1, a2, a3 = comb
            for alpha in [(a0, a1, a2, a3), (a0, a2, a1, a3), (a0, a3, a1, a2)]:
                K = [[(1 - alpha[i] * alpha[2 + j]) % pp for j in range(2)] for i in range(2)]
                if any(K[i][j] == 0 for i in range(2) for j in range(2)):
                    continue
                vc_pp += 1
                Np = []
                for uL in digits:
                    row = []
                    for uR in digits:
                        v = 1
                        for i in range(2):
                            for j in range(2):
                                v = (v * pow(K[i][j], uL[i] * uR[j], pp)) % pp
                        row.append(v)
                    Np.append(row)
                rk = matrix_rank_mod_p(Np, pp)
                if rk < 9:
                    def_pp.append((alpha, rk))
                    if len(def_pp) >= 3:
                        break
            if len(def_pp) >= 3:
                break
        print(f"  Quick scan p={pp} (stopped at 3 hits): checked={vc_pp}, hits={def_pp}")


# ==============================================================================
# Item 5: S_pre = 2^{64} bits preprocessing bounds (sec:preproc, L741, L931)
# ==============================================================================

def verify_item5_preproc():
    print("\n" + "=" * 72)
    print("ITEM 5: S_pre = 2^{64} bits preprocessing bounds (sec:preproc)")
    print("=" * 72)

    S_pre_log2 = 64.0
    S_vor_base_log2 = 27.80
    S_vor_oracle_log2 = 29.00
    N_mat_paper_log2 = 253.3
    N_mat_dusart_lb_log2 = 253.19
    N_mat_oracle_log2 = 240.7
    S_pre_oracle_log2 = 269.7

    print(f"  Check Oracle Table 2: S_pre - N_mat = {S_pre_oracle_log2 - N_mat_oracle_log2:.2f} (L931: S_vor = 2^{{29.00}})")
    S_req_log2 = N_mat_paper_log2 + S_vor_base_log2
    S_req_lb_log2 = N_mat_dusart_lb_log2 + S_vor_base_log2
    cap_base_log2 = S_pre_log2 - S_vor_base_log2
    cap_oracle_log2 = S_pre_log2 - S_vor_oracle_log2
    frac_paper_log2 = cap_base_log2 - N_mat_paper_log2
    frac_lb_log2 = cap_base_log2 - N_mat_dusart_lb_log2
    print(f"  Baseline N_mat * S_vor: 2^{{{S_req_log2:.2f}}} bits (Dusart LB: 2^{{{S_req_lb_log2:.2f}}} bits)")
    print(f"  Exact S_pre / S_vor (baseline): 2^{{{cap_base_log2:.2f}}} tables (paper L741/L931: 2^{{36.20}})")
    print(f"  Exact S_pre / S_vor (oracle):   2^{{{cap_oracle_log2:.2f}}} tables (paper L931: 2^{{35.00}})")
    print(f"  Cached fraction f = (S_pre/S_vor)/N_mat:")
    print(f"    at N_mat=2^{{253.3}}:  2^{{{frac_paper_log2:.2f}}} (< 2^{{-216.9}}? {frac_paper_log2 < -216.9})")
    print(f"    at N_mat=2^{{253.19}}: 2^{{{frac_lb_log2:.2f}}} (< 2^{{-216.9}}? {frac_lb_log2 < -216.9})")

    # Online runtime fraction spent in lattice ops at 256b CM LV-16s+:
    T_base = 513.6
    T_0lat = 437.3
    T_lat_frac = 1.0 - 2.0 ** (T_0lat - T_base)
    print(f"\n  Lattice runtime fraction at 256b CM (513.6 vs 437.3): 1 - 2^{{{T_0lat - T_base:.1f}}} = {T_lat_frac:.20f}")
    # If fraction f of Voronoi tables are cached (0 cost on hit, full cost on miss):
    #   New time = T_base * (1 - f * T_lat_frac).
    #   Saving in bits = -log2(1 - f * T_lat_frac).
    for save_label, save_bits in [("0.05b (beats 0.0b rounded to 0.1b!)", 0.05),
                                  ("0.10b (full 0.1b saving)", 0.10),
                                  ("1.00b (full 1.0b saving)", 1.00),
                                  ("100% cache (full caching)", None)]:
        if save_bits is None:
            f_req = 1.0
        else:
            f_req = (1.0 - 2.0 ** (-save_bits)) / T_lat_frac
        nmat_base_thresh = cap_base_log2 - math.log2(f_req)
        nmat_orac_thresh = cap_oracle_log2 - math.log2(f_req)
        print(f"  {save_label:38s}: f_req={f_req:.6f} (log2 f={math.log2(f_req):+.4f}), "
              f"N_mat_base<=2^{{{nmat_base_thresh:.2f}}}, N_mat_oracle<=2^{{{nmat_orac_thresh:.2f}}}")

    # Also check: at b=256 CM, Table 2 generic floor sanity!
    print("\n  Bonus generic floor check (L741): sqrt(2^256 / (S_pre/256)):")
    for s_log in [40, 50, 64]:
        g_ops = 0.5 * (256 - (s_log - 8))
        b_ops = g_ops + 2 * math.log2(256) + 0.5 * math.log2(math.pi / 4)  # wait: rho_bit overhead = 15.83
        print(f"    S_pre=2^{s_log} bits: group=2^{{{g_ops:.1f}}}, +rho_overhead(15.83)={g_ops + 2*math.log2(256) + 0.5*math.log2(math.pi/4):.2f}")


# ==============================================================================
# Item 6: main.tex:666 ||S_{sh,t}||_2 counterexample test
# ==============================================================================

def lll_reduce_gram_exact(Y: list[list[Fraction]], delta: Fraction = Fraction(98, 100)):
    """
    Exact rational LLL reduction on positive-definite Gram matrix Y (s x s)
    with Lovasz parameter delta = 0.98.
    Returns (Y_red, U) where Y_red = U^T Y U, U in GL_s(Z).
    """
    s = len(Y)
    # Work with exact columns of U in Z^s, Gram matrix G = U^T Y U
    U = [[Fraction(1 if i == j else 0) for j in range(s)] for i in range(s)]

    def dot(i, j):
        # u_i^T Y u_j
        tot = Fraction(0)
        for a in range(s):
            ua = U[a][i]
            if ua == 0:
                continue
            for b in range(s):
                ub = U[b][j]
                if ub == 0:
                    continue
                tot += ua * Y[a][b] * ub
        return tot

    def gram_schmidt():
        mu = [[Fraction(0)] * s for _ in range(s)]
        B = [Fraction(0)] * s
        # Compute G first
        G = [[dot(i, j) for j in range(s)] for i in range(s)]
        for i in range(s):
            for j in range(i):
                mu[i][j] = (G[i][j] - sum(mu[i][m] * mu[j][m] * B[m] for m in range(j))) / B[j]
            B[i] = G[i][i] - sum(mu[i][m] * mu[i][m] * B[m] for m in range(i))
        return G, mu, B

    def nearest_int(x: Fraction) -> int:
        # Round half to even (Python round on Fraction uses banker's rounding)
        return int(round(x))

    k = 1
    swaps = 0
    while k < s:
        G, mu, B = gram_schmidt()
        # Size-reduce column k against j = k-1 .. 0
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = nearest_int(mu[k][j])
                for a in range(s):
                    U[a][k] -= q * U[a][j]
                for m in range(j + 1):
                    mu[k][m] -= q * (Fraction(1) if m == j else mu[j][m])
        # Lovasz condition
        if B[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * B[k - 1]:
            k += 1
        else:
            for a in range(s):
                U[a][k], U[a][k - 1] = U[a][k - 1], U[a][k]
            swaps += 1
            k = max(k - 1, 1)
    G, mu, B = gram_schmidt()
    return G, U, mu, B, swaps


def mat_mul_frac(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_transpose(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def spectral_norm_approx(M: list[list[Fraction]]) -> Decimal:
    """Exact-precision power iteration on M^T M using Decimal(100) for huge non-symmetric matrices."""
    n = len(M)
    MD = [[Decimal(int(x.numerator)) / Decimal(int(x.denominator)) for x in row] for row in M]
    # Compute G = M^T M
    # Avoid squaring overflow? Decimal max exp is 10^999999! Totally safe!
    G = [[sum(MD[k][i] * MD[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    # Start vector: column with largest norm
    col_norms = [G[i][i] for i in range(n)]
    idx = max(range(n), key=lambda i: col_norms[i])
    v = [Decimal(1 if i == idx else 0) for i in range(n)]
    if col_norms[idx] == 0:
        return Decimal(0)
    # Mix a tiny bit so we don't sit in an invariant subspace
    v = [Decimal(1 if i == idx else 1) for i in range(n)]
    nv0 = sum(x * x for x in v).sqrt()
    v = [x / nv0 for x in v]
    lam = Decimal(0)
    for _ in range(120):
        w = [sum(G[i][j] * v[j] for j in range(n)) for i in range(n)]
        nw = sum(x * x for x in w).sqrt()
        if nw == 0:
            return Decimal(0)
        lam = sum(v[i] * w[i] for i in range(n))
        v = [x / nw for x in w]
    return lam.sqrt()


def log2_decimal(x: Decimal) -> float:
    return float(x.ln() / Decimal(2).ln())


def verify_item6_Ssh_norm():
    print("\n" + "=" * 72)
    print("ITEM 6: main.tex:666 ||Re(Omega')||_2 and ||S_{sh,t}||_2 audit")
    print("=" * 72)

    s = 16
    m_y = 107
    scale = Fraction(1, 1 << m_y)
    # Exact input matrix: Y = diag(2^{-107}, 2^{-107}, 1, ..., 1)
    # x_{11} = 2^{-107}, x_{12} = -2^{-106}, x_{22} = 1/2 (all other X entries 0)
    def run_case(label: str, m_y_val: int, x11: Fraction, x12: Fraction, x22: Fraction):
        sc = Fraction(1, 1 << m_y_val)
        Y = [[Fraction(0)] * s for _ in range(s)]
        X = [[Fraction(0)] * s for _ in range(s)]
        Y[0][0] = sc
        Y[1][1] = sc
        for i in range(2, s):
            Y[i][i] = Fraction(1)
        X[0][0] = x11
        X[0][1] = x12
        X[1][0] = x12
        X[1][1] = x22

        # Verify preconditions:
        # (a) Y is delta=0.98 LLL-reduced
        Y_chk, U_chk, mu_chk, B_chk, sw_chk = lll_reduce_gram_exact(Y, Fraction(98, 100))
        assert sw_chk == 0, "Input Y not LLL-reduced!"
        # (b) |X[i,j]| <= 1/2
        assert all(abs(X[i][j]) <= Fraction(1, 2) for i in range(s) for j in range(s))
        # (c) |omega_11|^2 < 3/4
        w11_abs2 = X[0][0] * X[0][0] + Y[0][0] * Y[0][0]
        assert w11_abs2 < Fraction(3, 4)

        # Apply S_1 (main.tex L653):
        #   Omega'_{11} = -1/w11
        #   Omega'_{1j} = w1j/w11
        #   Omega'_{ij} = wij - w1i*w1j/w11
        # Exact complex arithmetic using (re, im) pairs of Fraction!
        def c_inv(z):
            r, im = z
            d = r * r + im * im
            return (r / d, -im / d)
        def c_mul(a, b):
            return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

        inv_w11 = c_inv((X[0][0], Y[0][0]))
        Xp = [[Fraction(0)] * s for _ in range(s)]
        Yp = [[Fraction(0)] * s for _ in range(s)]
        Xp[0][0], Yp[0][0] = -inv_w11[0], -inv_w11[1]
        for j in range(1, s):
            w1j = (X[0][j], Y[0][j])
            val = c_mul(w1j, inv_w11)
            Xp[0][j] = Xp[j][0] = val[0]
            Yp[0][j] = Yp[j][0] = val[1]
        for i in range(1, s):
            for j in range(1, s):
                w1i = (X[0][i], Y[0][i])
                w1j = (X[0][j], Y[0][j])
                prod = c_mul(c_mul(w1i, w1j), inv_w11)
                Xp[i][j] = X[i][j] - prod[0]
                Yp[i][j] = Y[i][j] - prod[1]

        # Bound from L666: ||Re(Omega')||_2 <= ((s+3)/8) * 2^{m_y} + 1.5*s
        re_bound = Decimal(s + 3) / Decimal(8) * (Decimal(2) ** m_y_val) + Decimal(3) * Decimal(s) / Decimal(2)
        re_norm = spectral_norm_approx(Xp)

        # Now apply delta=0.98 LLL to Y' to obtain U_t!
        Y_fin, U_t, mu_t, B_t, swaps_t = lll_reduce_gram_exact(Yp, Fraction(98, 100))
        Ut_norm = spectral_norm_approx(U_t)
        Ut_max_entry = max(abs(int(U_t[i][j])) for i in range(s) for j in range(s))
        Ut_nz = [(i, j, int(U_t[i][j])) for i in range(s) for j in range(s) if abs(int(U_t[i][j])) > 1]

        # Compute S_{sh,t} = -round(U_t^T Re(Omega') U_t)
        UtT_Xp_Ut = mat_mul_frac(mat_transpose(U_t), mat_mul_frac(Xp, U_t))
        S_sh = [[-int(round(UtT_Xp_Ut[i][j])) for j in range(s)] for i in range(s)]
        S_sh_frac = [[Fraction(S_sh[i][j]) for j in range(s)] for i in range(s)]
        S_sh_norm = spectral_norm_approx(S_sh_frac)
        rhs_bound = (Ut_norm * Ut_norm) * re_bound + Decimal(s) / Decimal(2)
        max_entry = max(abs(S_sh[i][j]) for i in range(s) for j in range(s))
        S_sh_nz = [(i, j, S_sh[i][j]) for i in range(s) for j in range(s) if abs(S_sh[i][j]) > 1]

        print(f"\n  [{label}] m_y={m_y_val}, s={s}:")
        print(f"    Omega'_11 = ({float(Xp[0][0]):.3e}, {float(Yp[0][0]):.3e}i)")
        print(f"    Omega'_12 = ({float(Xp[0][1]):.3e}, {float(Yp[0][1]):.3e}i)")
        print(f"    Omega'_22 = ({float(Xp[1][1]):.3e}, {float(Yp[1][1]):.3e}i)")
        print(f"    ||Re(Omega')||_2 = 2^{{{log2_decimal(re_norm):.4f}}} vs L666 bound 2^{{{log2_decimal(re_bound):.4f}}} "
              f"(PASS? {re_norm <= re_bound})")
        print(f"    LLL on Y': swaps={swaps_t}, max|U_t[i,j]|={Ut_max_entry} (log2={log2_decimal(Decimal(Ut_max_entry)):.4f}), "
              f"|entry|>1: {Ut_nz[:4]}")
        print(f"    ||U_t||_2 = 2^{{{log2_decimal(Ut_norm):.4f}}}")
        print(f"    S_{{sh,t}} |entry|>1: {S_sh_nz[:4]}")
        print(f"    log2(max|S_{{sh,t}}[i,j]|) = {log2_decimal(Decimal(max_entry)):.4f}")
        print(f"    log2(||S_{{sh,t}}||_2)     = {log2_decimal(S_sh_norm):.4f}  (vs paper L666 claim <= 131.0!)")
        print(f"    log2(RHS bound ||U_t||^2 * Re_bd + s/2) = {log2_decimal(rhs_bound):.4f}  (S_sh <= RHS? {S_sh_norm <= rhs_bound})")
        # Also verify post-LLL Gram Y_fin satisfies Lovasz & size-reduction!
        assert all(abs(mu_t[i][j]) <= Fraction(1, 2) for i in range(s) for j in range(i))
        assert all(B_t[k] >= (Fraction(98, 100) - mu_t[k][k - 1] ** 2) * B_t[k - 1] for k in range(1, s))
        return {
            "label": label, "m_y": m_y_val,
            "log2_Re_Omega_p": round(log2_decimal(re_norm), 4),
            "log2_Re_bound": round(log2_decimal(re_bound), 4),
            "log2_Ut": round(log2_decimal(Ut_norm), 4),
            "log2_Ssh": round(log2_decimal(S_sh_norm), 4),
            "log2_RHS_bound": round(log2_decimal(rhs_bound), 4),
            "exceeds_131": log2_decimal(S_sh_norm) > 131.0,
        }

    r1 = run_case("SPEC m_y=107, x11=2^-107, x12=-2^-106, x22=1/2",
                  107, Fraction(1, 1 << 107), -Fraction(1, 1 << 106), Fraction(1, 2))
    r2 = run_case("P256 m_y=89, x11=2^-89, x12=-2^-88, x22=1/2",
                  89, Fraction(1, 1 << 89), -Fraction(1, 1 << 88), Fraction(1, 2))
    r3 = run_case("SPEC m_y=107, x11=2^-107, x12=1/2, x22=1/2",
                  107, Fraction(1, 1 << 107), Fraction(1, 2), Fraction(1, 2))
    # Also check g_step at P-256 (s=16, L_box_bits=43 -> m_y=89, J_s=?):
    for m_y_g, M_y_g in [(89, 89), (107, 107), (107, 120), (89, 110)]:
        g_step = 4 * math.ceil(math.log2(s + 1)) + 4 * math.ceil(0.585 * s) + 3 * (M_y_g + m_y_g) + 3 * m_y_g + 64
        print(f"  g_step(s=16, m_y={m_y_g}, M_y={M_y_g}) = {g_step} (paper L666 says 1,135!)")
    return [r1, r2, r3]


def main():
    r1 = verify_item1_velu_and_signs()
    verify_item2_ram_and_glv()
    verify_item3_atap_and_alias()
    verify_item4_shioda_npos()
    verify_item5_preproc()
    r6 = verify_item6_Ssh_norm()

    # Save receipt
    script_path = Path(__file__).resolve()
    sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
    receipt = {
        "script": str(script_path),
        "sha256": sha,
        "item1_curves_tested": len(r1),
        "item1_all_velu_match": all(x["velu_eq"] and x["deg_lt4_bad"] == 0 and x["match_prod_L"] for x in r1),
        "item6_results": r6,
    }
    out = script_path.parent / "cleanroom_receipt.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n")
    print("\n" + "=" * 72)
    print(f"SHA-256 of cleanroom_check.py: {sha}")
    print(f"Wrote receipt: {out}")


if __name__ == "__main__":
    main()
