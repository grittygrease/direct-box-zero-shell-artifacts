#!/usr/bin/env python3
"""
Pure-stdlib Python 3 verification of the algebraic and number-theoretic
theorems in GlnVeluBridge and DbSp2sVeluBridge (DbSp2sClean.VeluDiscriminant)
across concrete odd-order Velu isogenies over finite fields.

No third-party imports. Deterministic.
"""

import itertools
import math
import sys


# ---------------------------------------------------------------------------
# Finite field arithmetic: F_p and extensions F_{p^k} (k = 2, 3, ...)
# ---------------------------------------------------------------------------

class PrimeField:
    def __init__(self, p):
        self.p = p
        self.char = p
        self.order = p
        self.zero = 0
        self.one = 1

    def from_int(self, n):
        return n % self.p

    def is_zero(self, x):
        return x == 0

    def add(self, x, y):
        return (x + y) % self.p

    def sub(self, x, y):
        return (x - y) % self.p

    def neg(self, x):
        return (-x) % self.p

    def mul(self, x, y):
        return (x * y) % self.p

    def inv(self, x):
        if x == 0:
            raise ZeroDivisionError("inverse of zero")
        return pow(x, self.p - 2, self.p)

    def div(self, x, y):
        return self.mul(x, self.inv(y))

    def pow(self, x, n):
        if n < 0:
            raise ValueError("negative exponent")
        return pow(x, n, self.p)

    def elements(self):
        return range(self.p)

    def is_in_prime_field(self, x):
        return True


class ExtensionField:
    """F_p[t] / (modulus), modulus monic of degree k >= 2, coefficients ints mod p."""

    def __init__(self, p, modulus):
        mod = [c % p for c in modulus]
        if mod[-1] != 1:
            raise ValueError("modulus must be monic")
        if len(mod) < 3:
            raise ValueError("extension degree must be >= 2")
        self.p = p
        self.char = p
        self.k = len(mod) - 1
        self.modulus = mod
        self.order = p ** self.k
        self.zero = (0,) * self.k
        self.one = (1,) + (0,) * (self.k - 1)

    def from_int(self, n):
        return (n % self.p,) + (0,) * (self.k - 1)

    def gen(self):
        v = [0] * self.k
        v[1] = 1
        return tuple(v)

    def is_zero(self, x):
        return all(c == 0 for c in x)

    def add(self, x, y):
        return tuple((x[i] + y[i]) % self.p for i in range(self.k))

    def sub(self, x, y):
        return tuple((x[i] - y[i]) % self.p for i in range(self.k))

    def neg(self, x):
        return tuple((-x[i]) % self.p for i in range(self.k))

    def mul(self, x, y):
        k = self.k
        p = self.p
        mod = self.modulus
        tmp = [0] * (2 * k - 1)
        for i in range(k):
            xi = x[i]
            if xi:
                for j in range(k):
                    yj = y[j]
                    if yj:
                        tmp[i + j] = (tmp[i + j] + xi * yj) % p
        for d in range(2 * k - 2, k - 1, -1):
            coef = tmp[d]
            if coef:
                for i in range(k):
                    ci = mod[i]
                    if ci:
                        tmp[d - k + i] = (tmp[d - k + i] - coef * ci) % p
        return tuple(tmp[:k])

    def inv(self, x):
        if self.is_zero(x):
            raise ZeroDivisionError("inverse of zero")
        return self.pow(x, self.order - 2)

    def div(self, x, y):
        return self.mul(x, self.inv(y))

    def pow(self, x, n):
        if n < 0:
            raise ValueError("negative exponent")
        res = self.one
        base = x
        while n:
            if n & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            n >>= 1
        return res

    def elements(self):
        for coeffs in itertools.product(range(self.p), repeat=self.k):
            yield coeffs

    def is_in_prime_field(self, x):
        if any(c != 0 for c in x[1:]):
            return False
        return self.pow(x, self.p) == x


def field_sqrt(F, n):
    """Return a square root of n in finite field F, or None if non-square."""
    if F.is_zero(n):
        return F.zero
    q = F.order
    if F.pow(n, (q - 1) // 2) != F.one:
        return None
    if q % 4 == 3:
        r = F.pow(n, (q + 1) // 4)
        assert F.mul(r, r) == n
        return r
    s = 0
    t = q - 1
    while t % 2 == 0:
        t //= 2
        s += 1
    z = None
    minus_one = F.neg(F.one)
    for cand in F.elements():
        if F.is_zero(cand):
            continue
        if F.pow(cand, (q - 1) // 2) == minus_one:
            z = cand
            break
    if z is None:
        raise RuntimeError("no quadratic nonresidue found")
    c = F.pow(z, t)
    x = F.pow(n, (t + 1) // 2)
    b = F.pow(n, t)
    m = s
    while b != F.one:
        i = 0
        temp = b
        while temp != F.one:
            temp = F.mul(temp, temp)
            i += 1
            if i >= m:
                raise RuntimeError("Tonelli-Shanks failure")
        bb = F.pow(c, 1 << (m - i - 1))
        x = F.mul(x, bb)
        b = F.mul(b, F.mul(bb, bb))
        c = F.mul(bb, bb)
        m = i
    if F.mul(x, x) != n:
        raise RuntimeError("sqrt check failed")
    return x


def to_prime_int(F, x):
    if not F.is_in_prime_field(x):
        raise ValueError("element is not in the prime subfield: %r" % (x,))
    if isinstance(F, PrimeField):
        return x
    return x[0]


# ---------------------------------------------------------------------------
# Polynomial arithmetic over a Field object
# ---------------------------------------------------------------------------

def poly_trim(F, A):
    A = list(A)
    while A and F.is_zero(A[-1]):
        A.pop()
    return A


def poly_add(F, A, B):
    n = max(len(A), len(B))
    C = []
    for i in range(n):
        ai = A[i] if i < len(A) else F.zero
        bi = B[i] if i < len(B) else F.zero
        C.append(F.add(ai, bi))
    return poly_trim(F, C)


def poly_sub(F, A, B):
    n = max(len(A), len(B))
    C = []
    for i in range(n):
        ai = A[i] if i < len(A) else F.zero
        bi = B[i] if i < len(B) else F.zero
        C.append(F.sub(ai, bi))
    return poly_trim(F, C)


def poly_scale(F, A, s):
    if F.is_zero(s):
        return []
    return poly_trim(F, [F.mul(c, s) for c in A])


def poly_mul(F, A, B):
    if not A or not B:
        return []
    C = [F.zero] * (len(A) + len(B) - 1)
    for i, ai in enumerate(A):
        if F.is_zero(ai):
            continue
        for j, bj in enumerate(B):
            if F.is_zero(bj):
                continue
            C[i + j] = F.add(C[i + j], F.mul(ai, bj))
    return poly_trim(F, C)


def poly_deriv(F, A):
    C = []
    for i in range(1, len(A)):
        C.append(F.mul(F.from_int(i), A[i]))
    return poly_trim(F, C)


def poly_eval(F, A, x):
    res = F.zero
    for c in reversed(A):
        res = F.add(F.mul(res, x), c)
    return res


def poly_divmod(F, A, B):
    A = poly_trim(F, A)
    B = poly_trim(F, B)
    if not B:
        raise ZeroDivisionError("polynomial division by zero")
    if len(A) < len(B):
        return [], A
    q = [F.zero] * (len(A) - len(B) + 1)
    r = A[:]
    inv_lead = F.inv(B[-1])
    while len(r) >= len(B) and r:
        d = len(r) - len(B)
        coef = F.mul(r[-1], inv_lead)
        q[d] = coef
        for i, c in enumerate(B):
            r[d + i] = F.sub(r[d + i], F.mul(coef, c))
        r = poly_trim(F, r)
    return poly_trim(F, q), r


def poly_mod(F, A, B):
    return poly_divmod(F, A, B)[1]


def poly_from_roots(F, roots):
    P = [F.one]
    for r in roots:
        P = poly_mul(F, P, [F.neg(r), F.one])
    return P


# ---------------------------------------------------------------------------
# Elliptic curve group law over an arbitrary Field object
# ---------------------------------------------------------------------------

def ec_neg(F, P):
    if P is None:
        return None
    return (P[0], F.neg(P[1]))


def ec_add(F, a, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if F.is_zero(F.add(y1, y2)):
            return None
        if F.is_zero(y1):
            return None
        num = F.add(F.mul(F.from_int(3), F.mul(x1, x1)), a)
        den = F.mul(F.from_int(2), y1)
        lam = F.div(num, den)
    else:
        lam = F.div(F.sub(y2, y1), F.sub(x2, x1))
    x3 = F.sub(F.sub(F.mul(lam, lam), x1), x2)
    y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
    return (x3, y3)


def ec_mul(F, a, n, P):
    if n < 0:
        return ec_mul(F, a, -n, ec_neg(F, P))
    R = None
    Q = P
    while n:
        if n & 1:
            R = ec_add(F, a, R, Q)
        Q = ec_add(F, a, Q, Q)
        n >>= 1
    return R


# ---------------------------------------------------------------------------
# Short Weierstrass curve helpers and Velu maps (verbatim Lean formulas)
# ---------------------------------------------------------------------------

def short_delta_int(a, b, p):
    return (-16 * (4 * pow(a, 3, p) + 27 * pow(b, 2, p))) % p


def short_delta_field(F, a, b):
    a2 = F.mul(a, a)
    a3 = F.mul(a2, a)
    b2 = F.mul(b, b)
    inner = F.add(F.mul(F.from_int(4), a3), F.mul(F.from_int(27), b2))
    return F.mul(F.neg(F.from_int(16)), inner)


def cubic_eval_int(x, a, b, p):
    return (pow(x, 3, p) + a * x + b) % p


def velu_a_prime(F, a, S):
    """Exact Lean GlnVeluBridge.veluA' a S."""
    total = F.zero
    for xQ in S:
        xq2 = F.mul(xQ, xQ)
        term = F.mul(F.from_int(2), F.add(F.mul(F.from_int(3), xq2), a))
        total = F.add(total, term)
    return F.sub(a, F.mul(F.from_int(5), total))


def velu_b_prime(F, a, b, S):
    """Exact Lean GlnVeluBridge.veluB' a b S."""
    total = F.zero
    for xQ in S:
        xq2 = F.mul(xQ, xQ)
        xq3 = F.mul(xq2, xQ)
        fx = F.add(F.add(xq3, F.mul(a, xQ)), b)
        gx = F.add(F.mul(F.from_int(3), xq2), a)
        term = F.add(F.mul(F.from_int(4), fx), F.mul(xQ, F.mul(F.from_int(2), gx)))
        total = F.add(total, term)
    return F.sub(b, F.mul(F.from_int(7), total))


def velu_x(F, a, b, S, x):
    """Exact Lean veluXMap / veluXShort."""
    res = x
    for xQ in S:
        d = F.sub(x, xQ)
        if F.is_zero(d):
            raise ZeroDivisionError("velu_x pole")
        d2 = F.mul(d, d)
        xq2 = F.mul(xQ, xQ)
        xq3 = F.mul(xq2, xQ)
        gx = F.add(F.mul(F.from_int(3), xq2), a)
        fx = F.add(F.add(xq3, F.mul(a, xQ)), b)
        term1 = F.div(F.mul(F.from_int(2), gx), d)
        term2 = F.div(F.mul(F.from_int(4), fx), d2)
        res = F.add(res, F.add(term1, term2))
    return res


def velu_y_factor(F, a, b, S, x):
    """Exact Lean veluYFactor a b S x."""
    acc = F.zero
    for xQ in S:
        d = F.sub(x, xQ)
        if F.is_zero(d):
            raise ZeroDivisionError("velu_y_factor pole")
        d2 = F.mul(d, d)
        d3 = F.mul(d2, d)
        xq2 = F.mul(xQ, xQ)
        xq3 = F.mul(xq2, xQ)
        gx = F.add(F.mul(F.from_int(3), xq2), a)
        fx = F.add(F.add(xq3, F.mul(a, xQ)), b)
        term1 = F.div(F.mul(F.from_int(2), gx), d2)
        term2 = F.div(F.mul(F.from_int(8), fx), d3)
        acc = F.add(acc, F.add(term1, term2))
    return F.sub(F.one, acc)


def velu_y(F, a, b, S, x, y):
    """Exact Lean veluYMap / veluYShort."""
    return F.mul(y, velu_y_factor(F, a, b, S, x))


def build_velu_polys(F, a, b, S):
    """Build D, veluNumX, veluNumY over field F."""
    D = [F.one]
    for xQ in S:
        D = poly_mul(F, D, [F.neg(xQ), F.one])
    D2 = poly_mul(F, D, D)
    qX = poly_mul(F, D2, [F.zero, F.one])  # D^2 * X
    qY = poly_mul(F, D2, D)                # D^3
    for xQ in S:
        Qpoly, rem = poly_divmod(F, D, [F.neg(xQ), F.one])
        if rem:
            raise AssertionError("linear factor does not divide D")
        xq2 = F.mul(xQ, xQ)
        xq3 = F.mul(xq2, xQ)
        fx = F.add(F.add(xq3, F.mul(a, xQ)), b)
        gx = F.add(F.mul(F.from_int(3), xq2), a)
        vcoef = F.mul(F.from_int(2), gx)
        ucoef = F.mul(F.from_int(4), fx)
        # qX += vcoef * Qpoly * D + ucoef * Qpoly^2
        term1 = poly_scale(F, poly_mul(F, Qpoly, D), vcoef)
        term2 = poly_scale(F, poly_mul(F, Qpoly, Qpoly), ucoef)
        qX = poly_add(F, qX, poly_add(F, term1, term2))
        # qY -= vcoef * Qpoly^2 * D + 8 f(xQ) * Qpoly^3
        term3 = poly_scale(F, poly_mul(F, poly_mul(F, Qpoly, Qpoly), D), vcoef)
        eight_f = F.mul(F.from_int(8), fx)
        term4 = poly_scale(F, poly_mul(F, poly_mul(F, Qpoly, Qpoly), Qpoly), eight_f)
        qY = poly_sub(F, qY, poly_add(F, term3, term4))
    return D, qX, qY


def cpoly_trim(F, A):
    res = list(A)
    while res:
        t = res[-1]
        if F.is_zero(t[0]) and F.is_zero(t[1]) and F.is_zero(t[2]):
            res.pop()
        else:
            break
    return res


def verify_deriv_identity(F, D, qX, qY):
    """
    Verify P_c'(X)*D(X) - 2*P_c(X)*D'(X) = qY(X) identically in F[X][c],
    where P_c(X) = qX(X) - c*D(X)^2.  Coefficients in c are triples.
    """
    zero3 = (F.zero, F.zero, F.zero)

    def cp_add(A, B):
        n = max(len(A), len(B))
        out = []
        for i in range(n):
            a = A[i] if i < len(A) else zero3
            b = B[i] if i < len(B) else zero3
            out.append((F.add(a[0], b[0]), F.add(a[1], b[1]), F.add(a[2], b[2])))
        return cpoly_trim(F, out)

    def cp_sub(A, B):
        n = max(len(A), len(B))
        out = []
        for i in range(n):
            a = A[i] if i < len(A) else zero3
            b = B[i] if i < len(B) else zero3
            out.append((F.sub(a[0], b[0]), F.sub(a[1], b[1]), F.sub(a[2], b[2])))
        return cpoly_trim(F, out)

    def cp_scale(A, s):
        out = []
        for a in A:
            out.append((F.mul(a[0], s), F.mul(a[1], s), F.mul(a[2], s)))
        return cpoly_trim(F, out)

    def cp_mul(A, B):
        if not A or not B:
            return []
        out = [[F.zero, F.zero, F.zero] for _ in range(len(A) + len(B) - 1)]
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                for d in range(3):
                    val = F.zero
                    for u in range(d + 1):
                        v = d - u
                        if u < 3 and v < 3:
                            val = F.add(val, F.mul(a[u], b[v]))
                    out[i + j][d] = F.add(out[i + j][d], val)
        return cpoly_trim(F, [tuple(t) for t in out])

    def cp_deriv(A):
        out = []
        for i in range(1, len(A)):
            mult = F.from_int(i)
            out.append((F.mul(mult, A[i][0]), F.mul(mult, A[i][1]), F.mul(mult, A[i][2])))
        return cpoly_trim(F, out)

    def cp_of_scalar(A):
        return [(c, F.zero, F.zero) for c in A]

    D2 = poly_mul(F, D, D)
    n = max(len(qX), len(D2))
    Pc = []
    for i in range(n):
        qxi = qX[i] if i < len(qX) else F.zero
        d2i = D2[i] if i < len(D2) else F.zero
        Pc.append((qxi, F.neg(d2i), F.zero))
    Pc = cpoly_trim(F, Pc)
    Pc_deriv = cp_deriv(Pc)
    Dc = cp_of_scalar(D)
    Dpc = cp_of_scalar(poly_deriv(F, D))
    lhs = cp_sub(cp_mul(Pc_deriv, Dc), cp_scale(cp_mul(Pc, Dpc), F.from_int(2)))
    rhs = cp_of_scalar(qY)
    n = max(len(lhs), len(rhs))
    for i in range(n):
        L = lhs[i] if i < len(lhs) else zero3
        R = rhs[i] if i < len(rhs) else zero3
        if L != R:
            raise AssertionError("derivative identity failed at X^%d: lhs=%r rhs=%r" % (i, L, R))
    return True


# ---------------------------------------------------------------------------
# F_p arithmetic helpers: points, counts, subgroups
# ---------------------------------------------------------------------------

_LEG_CACHE = {}
_COUNT_CACHE = {}
_PTS_CACHE = {}


def legendre_table(p):
    if p not in _LEG_CACHE:
        chi = [-1] * p
        chi[0] = 0
        for y in range(1, p):
            chi[(y * y) % p] = 1
        _LEG_CACHE[p] = chi
    return _LEG_CACHE[p]


def count_points_fp(p, a, b):
    key = (p, a, b)
    if key in _COUNT_CACHE:
        return _COUNT_CACHE[key]
    chi = legendre_table(p)
    s = 0
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        s += chi[rhs]
    n = p + 1 + s
    _COUNT_CACHE[key] = n
    return n


def ec_points_fp(p, a, b):
    key = (p, a, b)
    if key in _PTS_CACHE:
        return _PTS_CACHE[key]
    sq = {}
    for y in range(p):
        sq.setdefault((y * y) % p, y)
    affine = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs in sq:
            y = sq[rhs]
            affine.append((x, y))
            if y != 0:
                affine.append((x, (p - y) % p))
    affine.sort()
    pts = affine + [None]
    if len(pts) != count_points_fp(p, a, b):
        raise AssertionError("point enumeration / count mismatch")
    _PTS_CACHE[key] = pts
    return pts


def prime_factors(n):
    res = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            res.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        res.append(n)
    return res


def point_key(P):
    if P is None:
        return (10 ** 9, 10 ** 9)
    return P


def find_subgroup_fp(p, a, b, ell, pts=None):
    """Return a subgroup (list of points incl. None) of order ell in E(F_p), or None."""
    F = PrimeField(p)
    pts = ec_points_fp(p, a, b) if pts is None else pts
    n = len(pts)
    if n % ell != 0:
        return None
    H = []
    for P in pts:
        if ec_mul(F, a, ell, P) is None:
            H.append(P)
    if len(H) < ell:
        return None
    if len(H) == ell:
        return sorted(H, key=point_key)
    pf = prime_factors(ell)
    for P in sorted(H, key=point_key):
        if P is None:
            continue
        exact = True
        for q in pf:
            if ec_mul(F, a, ell // q, P) is None:
                exact = False
                break
        if exact:
            G = set()
            for k in range(ell):
                G.add(ec_mul(F, a, k, P))
            if len(G) == ell:
                return sorted(G, key=point_key)
    raise AssertionError("could not construct subgroup of order %d over F_%d" % (ell, p))


def iter_smooth_curves(p):
    for a in range(p):
        for b in range(p):
            if short_delta_int(a, b, p) != 0:
                yield a, b


def has_multiple_in_hasse(p, ell):
    r = math.isqrt(4 * p)
    low = p + 1 - r
    high = p + 1 + r
    first = ((low + ell - 1) // ell) * ell
    return first <= high


def has_strict_multiple_in_hasse(p, ell):
    r = math.isqrt(4 * p)
    low = p + 1 - r
    high = p + 1 + r
    first = ((low + ell - 1) // ell) * ell
    while first <= high:
        if first > ell:
            return True
        first += ell
    return False


def find_curve_for_order(p, ell, require_proper=False):
    if not has_multiple_in_hasse(p, ell):
        return None
    if require_proper and not has_strict_multiple_in_hasse(p, ell):
        return None
    for a, b in iter_smooth_curves(p):
        n = count_points_fp(p, a, b)
        if n % ell != 0:
            continue
        if require_proper and n <= ell:
            continue
        G = find_subgroup_fp(p, a, b, ell)
        if G is not None:
            return a, b, n, G
    return None


# ---------------------------------------------------------------------------
# Cubic splitting field over F_p (degree 1, 2, or 3)
# ---------------------------------------------------------------------------

def splitting_field_and_roots(p, a, b):
    Fp = PrimeField(p)
    roots_p = [x for x in range(p) if cubic_eval_int(x, a, b, p) == 0]
    cubic = [b % p, a % p, 0, 1]
    if len(roots_p) == 3:
        return Fp, [x for x in roots_p]
    if len(roots_p) == 1:
        r0 = roots_p[0]
        q, rem = poly_divmod(Fp, cubic, [(-r0) % p, 1])
        assert not rem and len(q) == 3 and q[2] == 1
        # quadratic factor irreducible over F_p
        for x in range(p):
            if (x * x + q[1] * x + q[0]) % p == 0:
                raise AssertionError("quadratic factor unexpectedly reducible")
        L = ExtensionField(p, [q[0] % p, q[1] % p, 1])
        t = L.gen()
        r_other = L.sub(L.neg(L.from_int(q[1])), t)
        roots = [L.from_int(r0), t, r_other]
        cubic_L = [L.from_int(c) for c in cubic]
        for r in roots:
            assert L.is_zero(poly_eval(L, cubic_L, r))
        assert len(set(roots)) == 3
        return L, roots
    if len(roots_p) == 0:
        L = ExtensionField(p, [b % p, a % p, 0, 1])
        t = L.gen()
        r0 = t
        r1 = L.pow(t, p)
        r2 = L.pow(r1, p)
        roots = [r0, r1, r2]
        cubic_L = [L.from_int(c) for c in cubic]
        for r in roots:
            assert L.is_zero(poly_eval(L, cubic_L, r))
        assert len(set(roots)) == 3
        return L, roots
    raise AssertionError("cubic with exactly 2 roots over F_p?")


# ---------------------------------------------------------------------------
# Generic E[2] injectivity / curve equation / discriminant QR checks
# ---------------------------------------------------------------------------

def cubic_vand(F, r):
    r0, r1, r2 = r
    return F.mul(F.mul(F.sub(r0, r1), F.sub(r1, r2)), F.sub(r2, r0))


def verify_e2_curve_and_discriminant(p, a, b, a_prime, b_prime, L, roots, S_L):
    """
    Verify hinj on E[2], hcurve on E[2], cubic factorization in L[X],
    Vandermonde ratio descent, shortDelta nonzero, Delta' = c^2 Delta,
    IsSquare(Delta'/Delta) and IsSquare(ell^-8 Delta'/Delta) for all ell in F_p.
    """
    Fp = PrimeField(p)
    aL = L.from_int(a)
    bL = L.from_int(b)
    apL = L.from_int(a_prime)
    bpL = L.from_int(b_prime)
    cubic_orig_L = [bL, aL, L.zero, L.one]
    if len(set(roots)) != 3 or poly_from_roots(L, roots) != cubic_orig_L:
        raise AssertionError("original cubic does not factor over its splitting field")
    vals = [velu_x(L, aL, bL, S_L, r) for r in roots]
    if len(set(vals)) != 3:
        raise AssertionError("hinj failed: veluX(r_i) not distinct")
    cubicL = [bpL, apL, L.zero, L.one]
    for i, r in enumerate(roots):
        # hcurve: veluY(r_i,0)=0 and veluX(r_i) is root of x^3+a'x+b'
        if not L.is_zero(velu_y(L, aL, bL, S_L, r, L.zero)):
            raise AssertionError("veluY(r_i,0) != 0")
        if not L.is_zero(poly_eval(L, cubicL, vals[i])):
            raise AssertionError("hcurve failed on E[2]")
    if poly_from_roots(L, vals) != cubicL:
        raise AssertionError("cubic factorization of codomain cubic failed")
    delta = cubic_vand(L, roots)
    delta2 = cubic_vand(L, vals)
    if L.is_zero(delta) or L.is_zero(delta2):
        raise AssertionError("Vandermonde vanishes")
    c_ratio = L.div(delta2, delta)
    c_int = to_prime_int(L, c_ratio)
    if c_int == 0:
        raise AssertionError("Vandermonde ratio c = 0")
    delta_int = short_delta_int(a, b, p)
    delta_p_int = short_delta_int(a_prime, b_prime, p)
    if delta_int == 0 or delta_p_int == 0:
        raise AssertionError("shortDelta zero")
    if (c_int * c_int % p) * delta_int % p != delta_p_int:
        raise AssertionError("shortDelta' != c^2 shortDelta")
    ratio = delta_p_int * pow(delta_int, p - 2, p) % p
    if ratio == 0:
        raise AssertionError("discriminant ratio is zero")
    if ratio != (c_int * c_int) % p:
        raise AssertionError("ratio != c^2")
    rt = field_sqrt(Fp, ratio)
    if rt is None or rt == 0 or (rt * rt) % p != ratio:
        raise AssertionError("discriminant ratio is not a nonzero square")
    # Verify IsSquare(ell^{-8} * ratio) for every ell in F_p (including ell = 0).
    for ell in range(p):
        inv_ell = 0 if ell == 0 else pow(ell, p - 2, p)
        val = (pow(inv_ell, 8, p) * ratio) % p
        root = (pow(inv_ell, 4, p) * c_int) % p
        if (root * root) % p != val:
            raise AssertionError("IsSquare(ell^-8 * ratio) failed for ell=%d" % ell)
    return vals, c_int, ratio


# ---------------------------------------------------------------------------
# Fiber polynomial and double-root factorization
# ---------------------------------------------------------------------------

def map_poly_to_field(L, A):
    return [L.from_int(c) for c in A]


def fiber_poly_over(L, D_L, qX_L, c):
    D2 = poly_mul(L, D_L, D_L)
    return poly_sub(L, qX_L, poly_scale(L, D2, c))


def check_fiber_factorization(L, a_L, b_L, D_L, qX_L, roots, vals, S0_points_L):
    """
    Verify P_c(X) = (X - r_i) * prod_{Q in S0} (X - x(P1+Q))^2 in L[X],
    where P1 = (r_i,0), c = veluX(r_i).
    Returns number of roots i checked (3).
    """
    checked = 0
    for i, r_i in enumerate(roots):
        c = vals[i]
        Pc = fiber_poly_over(L, D_L, qX_L, c)
        P1 = (r_i, L.zero)
        t_vals = []
        for Q in S0_points_L:
            R = ec_add(L, a_L, P1, Q)
            if R is None:
                raise AssertionError("P1 + Q = O (odd order subgroup issue)")
            t_vals.append(R[0])
        if len(set(t_vals)) != len(S0_points_L):
            raise AssertionError("coset x-coordinates not distinct")
        rhs = poly_mul(L, [L.neg(r_i), L.one], [L.one])
        for tQ in t_vals:
            fac = [L.neg(tQ), L.one]
            rhs = poly_mul(L, rhs, poly_mul(L, fac, fac))
        if rhs != Pc:
            raise AssertionError("double-root fiber factorization failed for root %d" % i)
        checked += 1
    return checked


# ---------------------------------------------------------------------------
# Rational subgroup verification
# ---------------------------------------------------------------------------

def verify_rational_case(p, a, b, ell, tag):
    F = PrimeField(p)
    aF = F.from_int(a)
    bF = F.from_int(b)
    pts = ec_points_fp(p, a, b)
    G = find_subgroup_fp(p, a, b, ell, pts)
    if G is None or len(G) != ell:
        raise AssertionError("bad subgroup")
    Gset = set(G)
    if len(G) % 2 != 1:
        raise AssertionError("|G| is not odd")
    if short_delta_int(a, b, p) == 0:
        raise AssertionError("curve is singular")
    # closure
    for P in G:
        for Q in G:
            if ec_add(F, aF, P, Q) not in Gset:
                raise AssertionError("G is not closed")
    nonzero = sorted([P for P in G if P is not None])
    # half-set S0
    used = set()
    S0 = []
    for P in nonzero:
        if P in used:
            continue
        S0.append(P)
        used.add(P)
        used.add(ec_neg(F, P))
    if len(S0) != (ell - 1) // 2 or len(used) != len(nonzero):
        raise AssertionError("bad half-set S0")
    S = sorted(set(P[0] for P in nonzero))
    if len(S) != (ell - 1) // 2:
        raise AssertionError("kernel x-coordinate collision / bad |S|")
    if sorted(P[0] for P in S0) != S:
        raise AssertionError("S0 image xc != S")
    S_F = [F.from_int(x) for x in S]

    # veluA', veluB' verbatim
    a_p = to_prime_int(F, velu_a_prime(F, aF, S_F))
    b_p = to_prime_int(F, velu_b_prime(F, aF, bF, S_F))
    vsum = 0
    wsum = 0
    for xQ in S:
        gx = (3 * pow(xQ, 2, p) + a) % p
        fx = (pow(xQ, 3, p) + a * xQ + b) % p
        vsum = (vsum + 2 * gx) % p
        wsum = (wsum + 4 * fx + xQ * 2 * gx) % p
    if a_p != (a - 5 * vsum) % p:
        raise AssertionError("veluA' mismatch")
    if b_p != (b - 7 * wsum) % p:
        raise AssertionError("veluB' mismatch")
    # same sums over S0 via veluV / veluU
    vsum_half = 0
    wsum_half = 0
    for xQ, yQ in S0:
        gx = (3 * pow(xQ, 2, p) + a) % p
        fx = (pow(xQ, 3, p) + a * xQ + b) % p
        if (yQ * yQ - fx) % p != 0:
            raise AssertionError("point not on curve")
        vsum_half = (vsum_half + 2 * gx) % p
        wsum_half = (wsum_half + 4 * fx + xQ * 2 * gx) % p
    if vsum_half != vsum or wsum_half != wsum:
        raise AssertionError("half-set sum != S sum")
    if short_delta_int(a_p, b_p, p) == 0:
        raise AssertionError("shortDelta(a',b') = 0")

    # Pointwise Velu curve equation at all affine P in E(Fp) \ G
    points_checked = 0
    for P in pts:
        if P is None or P in Gset:
            continue
        x, y = P
        if x in S:
            raise AssertionError("affine point outside G has kernel x-coordinate")
        xp = velu_x(F, aF, bF, S_F, F.from_int(x))
        yp = velu_y(F, aF, bF, S_F, F.from_int(x), F.from_int(y))
        rhs = F.add(F.add(F.mul(xp, F.mul(xp, xp)), F.mul(F.from_int(a_p), xp)),
                    F.from_int(b_p))
        if F.mul(yp, yp) != rhs:
            raise AssertionError("pointwise Velu curve equation failed")
        points_checked += 1

    # Polynomial derivative identity
    D, qX, qY = build_velu_polys(F, aF, bF, S_F)
    if len(D) - 1 != len(S) or len(qX) - 1 != 2 * len(S) + 1:
        raise AssertionError("bad degree for D or qX")
    verify_deriv_identity(F, D, qX, qY)
    # qX(x) = D(x)^2 veluX(x), qY(x) = D(x)^3 veluYFactor(x) for x not in S
    for xv in range(p):
        if xv in S:
            continue
        xF = F.from_int(xv)
        Dv = poly_eval(F, D, xF)
        qXv = poly_eval(F, qX, xF)
        qYv = poly_eval(F, qY, xF)
        if qXv != F.mul(F.mul(Dv, Dv), velu_x(F, aF, bF, S_F, xF)):
            raise AssertionError("veluNumX evaluation identity failed")
        if qYv != F.mul(F.mul(F.mul(Dv, Dv), Dv), velu_y_factor(F, aF, bF, S_F, xF)):
            raise AssertionError("veluNumY evaluation identity failed")

    # Splitting field, hinj, hcurve, cubic factorization, discriminant QR
    L, roots = splitting_field_and_roots(p, a, b)
    S_L = [L.from_int(x) for x in S]
    vals, c_int, ratio = verify_e2_curve_and_discriminant(
        p, a, b, a_p, b_p, L, roots, S_L)

    # Double-root fiber factorization in L[X]
    D_L = map_poly_to_field(L, D)
    qX_L = map_poly_to_field(L, qX)
    aL = L.from_int(a)
    bL = L.from_int(b)
    S0_L = [(L.from_int(x), L.from_int(y)) for (x, y) in S0]
    fiber_count = check_fiber_factorization(L, aL, bL, D_L, qX_L, roots, vals, S0_L)

    return {
        "p": p, "a": a, "b": b, "ell": ell, "tag": tag,
        "curve_order": len(pts),
        "split_degree": 1 if isinstance(L, PrimeField) else L.k,
        "points_checked": points_checked,
        "fiber_checks": fiber_count,
        "deriv_identities": 1,
        "scalar_squares": p,
        "c": c_int, "ratio": ratio,
    }


# ---------------------------------------------------------------------------
# Division polynomials (odd psi_3, psi_5, psi_7) over F_p, x-doubling formula
# ---------------------------------------------------------------------------

def division_poly(p, a, b, ell):
    F = PrimeField(p)
    f = [b % p, a % p, 0, 1]
    psi3 = poly_trim(F, [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p])
    if ell == 3:
        return psi3
    P4 = poly_trim(F, [
        (-8 * b * b - a * a * a) % p,
        (-4 * a * b) % p,
        (-5 * a * a) % p,
        (20 * b) % p,
        (5 * a) % p,
        0,
        1,
    ])
    f2 = poly_mul(F, f, f)
    psi3_3 = poly_mul(F, poly_mul(F, psi3, psi3), psi3)
    # psi5 = 32 f^2 P4 - psi3^3
    psi5 = poly_sub(F, poly_scale(F, poly_mul(F, f2, P4), F.from_int(32)), psi3_3)
    if ell == 5:
        return psi5
    if ell == 7:
        P4_3 = poly_mul(F, poly_mul(F, P4, P4), P4)
        term = poly_scale(F, poly_mul(F, f2, P4_3), F.from_int(128))
        psi7 = poly_sub(F, poly_mul(F, psi5, psi3_3), term)
        return psi7
    raise ValueError("unsupported ell")


def x_double(F, a, b, x):
    """x-coordinate of 2P from x(P) for y^2 = x^3 + a x + b."""
    x2 = F.mul(x, x)
    x3 = F.mul(x2, x)
    x4 = F.mul(x2, x2)
    f = F.add(F.add(x3, F.mul(a, x)), b)
    if F.is_zero(f):
        raise ZeroDivisionError("point is 2-torsion")
    num = F.add(
        F.sub(F.sub(x4, F.mul(F.from_int(2), F.mul(a, x2))),
              F.mul(F.from_int(8), F.mul(b, x))),
        F.mul(a, a),
    )
    den = F.mul(F.from_int(4), f)
    return F.div(num, den)


def nonresidue(p):
    chi = legendre_table(p)
    for d in range(2, p):
        if chi[d] == -1:
            return d
    raise RuntimeError("no nonresidue")


def quadratic_field(p):
    d = nonresidue(p)
    return ExtensionField(p, [(-d) % p, 0, 1])


# ---------------------------------------------------------------------------
# Non-rational F_p-invariant odd subgroups
# ---------------------------------------------------------------------------

def find_curve_nr_quadratic(p):
    """For ell=5, p=11: trace = 0 mod 5 (Frob eigenvalues 2,3 mod 5),
    cubic has exactly one F_p root (splitting field F_{p^2})."""
    for a, b in iter_smooth_curves(p):
        n = count_points_fp(p, a, b)
        t = p + 1 - n
        if t % 5 != 0:
            continue
        roots_p = [x for x in range(p) if cubic_eval_int(x, a, b, p) == 0]
        if len(roots_p) == 1:
            return a, b, n, t
    raise AssertionError("no curve found for quadratic-kernel NR case")


def verify_nr_quadratic_kernel():
    """ell = 5, p = 11: kernel hker irreducible quadratic over F_p,
    roots in F_{p^2}, G is F_p-Galois-stable, G not contained in E(F_{p^2})
    (x-coords in F_{p^2}; y-coords in F_{p^4})."""
    p = 11
    a, b, n, t = find_curve_nr_quadratic(p)
    if short_delta_int(a, b, p) == 0:
        raise AssertionError("singular curve")
    if (t % 5 != 0) or (p % 5 != 1):
        raise AssertionError("bad Frobenius mod 5 configuration")
    # eigenvalues of Frobenius mod 5 are 2, 3 (2*3=6=1, 2+3=5=0)
    if ((2 * 3) % 5, (2 + 3) % 5) != (p % 5, t % 5):
        raise AssertionError("Frobenius eigenvalues mismatch")
    Fp = PrimeField(p)
    psi5 = division_poly(p, a, b, 5)
    if len(psi5) - 1 != 12:
        raise AssertionError("psi_5 degree != 12")
    F = quadratic_field(p)
    psi5_L = [F.from_int(c) for c in psi5]
    roots5 = [x for x in F.elements() if F.is_zero(poly_eval(F, psi5_L, x))]
    if len(roots5) != 12:
        raise AssertionError("psi_5 does not split in F_{p^2}")
    aF = F.from_int(a)
    bF = F.from_int(b)
    chosen = None
    for x1 in roots5:
        x2 = x_double(F, aF, bF, x1)
        if x2 == x1:
            continue
        if F.pow(x1, p) != x2:
            continue
        if not F.is_zero(poly_eval(F, psi5_L, x2)):
            continue
        if x_double(F, aF, bF, x2) != x1:
            continue
        chosen = (x1, x2)
        break
    if chosen is None:
        raise AssertionError("no Frobenius-stable quadratic kernel found")
    x1, x2 = chosen
    if F.pow(x2, p) != x1:
        raise AssertionError("Frobenius does not swap the two x-coordinates")
    if F.is_in_prime_field(x1) or F.is_in_prime_field(x2):
        raise AssertionError("x-coordinates unexpectedly rational")
    f1 = poly_eval(F, [bF, aF, F.zero, F.one], x1)
    if F.is_zero(f1):
        raise AssertionError("f(x1) = 0 (2-torsion)")
    # Because G is not in E(F_{p^2}), f(x1) must be non-square in F_{p^2},
    # so y lives in the quadratic extension F_{p^4}.
    if field_sqrt(F, f1) is not None:
        raise AssertionError("curve unexpectedly has 5-torsion over F_{p^2}")
    # hker in F_p[X]
    s = F.add(x1, x2)
    pr = F.mul(x1, x2)
    s_int = to_prime_int(F, s)
    pr_int = to_prime_int(F, pr)
    hker = [pr_int, (-s_int) % p, 1]
    disc = (s_int * s_int - 4 * pr_int) % p
    if legendre_table(p)[disc] != -1:
        raise AssertionError("hker discriminant is a square; not irreducible")
    hker_L = [F.from_int(c) for c in hker]
    if not F.is_zero(poly_eval(F, hker_L, x1)) or not F.is_zero(poly_eval(F, hker_L, x2)):
        raise AssertionError("hker roots mismatch")
    q, rem = poly_divmod(Fp, psi5, hker)
    if rem:
        raise AssertionError("hker does not divide psi_5")
    # a', b' computed from S and descent to F_p
    S_L = [x1, x2]
    ap_L = velu_a_prime(F, aF, S_L)
    bp_L = velu_b_prime(F, aF, bF, S_L)
    if not F.is_in_prime_field(ap_L) or not F.is_in_prime_field(bp_L):
        raise AssertionError("veluA'/veluB' do not descend to F_p")
    if F.pow(ap_L, p) != ap_L or F.pow(bp_L, p) != bp_L:
        raise AssertionError("veluA'/veluB' not Frobenius-fixed")
    a_p = to_prime_int(F, ap_L)
    b_p = to_prime_int(F, bp_L)
    if short_delta_int(a_p, b_p, p) == 0:
        raise AssertionError("codomain singular")
    # Roots of x^3 + a x + b in F_{p^2} (splitting field since one rational root)
    cubic_L = [F.from_int(b), F.from_int(a), F.zero, F.one]
    roots = [x for x in F.elements() if F.is_zero(poly_eval(F, cubic_L, x))]
    if len(roots) != 3 or len(set(roots)) != 3:
        raise AssertionError("cubic does not split into 3 roots in F_{p^2}")
    if sum(1 for r in roots if F.is_in_prime_field(r)) != 1:
        raise AssertionError("expected exactly one rational cubic root")
    # hinj, hcurve, discriminant QR and IsSquare(ell^-8 ratio)
    vals, c_int, ratio = verify_e2_curve_and_discriminant(
        p, a, b, a_p, b_p, F, roots, S_L)
    # Polynomial derivative identity over the extension field F_{p^2}
    D, qX, qY = build_velu_polys(F, aF, bF, S_L)
    verify_deriv_identity(F, D, qX, qY)
    # Pointwise check on E(F_p) embedded in F_{p^2}
    pts = ec_points_fp(p, a, b)
    pts_checked = 0
    for P in pts:
        if P is None:
            continue
        x, y = P
        xL = F.from_int(x)
        yL = F.from_int(y)
        xp = velu_x(F, aF, bF, S_L, xL)
        yp = velu_y(F, aF, bF, S_L, xL, yL)
        if not F.is_in_prime_field(xp) or not F.is_in_prime_field(yp):
            raise AssertionError("isogeny does not descend on E(F_p)")
        xpi = to_prime_int(F, xp)
        ypi = to_prime_int(F, yp)
        rhs = (pow(xpi, 3, p) + a_p * xpi + b_p) % p
        if (ypi * ypi) % p != rhs:
            raise AssertionError("pointwise curve equation failed on E(F_p)")
        pts_checked += 1
    return {
        "kind": "NR_quadratic_kernel",
        "ell": 5, "p": p, "a": a, "b": b, "curve_order": n, "trace": t,
        "hker": hker, "hker_degree": 2,
        "kernel_field_degree": 2,
        "group_location": "G not in E(F_{p^2}); x(P) in F_{p^2}\\F_p, y(P) in F_{p^4}",
        "a_prime": a_p, "b_prime": b_p,
        "split_degree": 2,
        "hker_irreducible": True,
        "points_checked": pts_checked,
        "fiber_checks": 0,
        "deriv_identities": 1,
        "scalar_squares": p,
        "c": c_int, "ratio": ratio,
    }


def find_curve_nr_eps2(p):
    """p=19: trace = 0 mod 5 (Frob eigenvalues 1,-1 mod 5),
    cubic has exactly one F_p root (splitting field F_{p^2})."""
    for a, b in iter_smooth_curves(p):
        n = count_points_fp(p, a, b)
        t = p + 1 - n
        if t % 5 != 0:
            continue
        roots_p = [x for x in range(p) if cubic_eval_int(x, a, b, p) == 0]
        if len(roots_p) == 1:
            return a, b, n, t
    raise AssertionError("no curve found for literal G subset E(F_{p^2}) case")


def verify_nr_literal_fp2_subgroup():
    """ell = 5, p = 19: G subset E(F_{p^2}) but G not contained in E(F_p);
    Frobenius acts as -1 on G; kernel x-coordinates are rational (hker splits),
    y-coordinates lie in F_{p^2}\\F_p."""
    p = 19
    a, b, n, t = find_curve_nr_eps2(p)
    if short_delta_int(a, b, p) == 0:
        raise AssertionError("singular curve")
    if (p % 5 != 4) or (t % 5 != 0):
        raise AssertionError("bad Frobenius mod 5 configuration")
    # eigenvalues 1 and -1 mod 5: product -1 = 4 = p mod 5, sum 0 = t mod 5
    if (1 * 4) % 5 != p % 5 or (1 + 4) % 5 != t % 5:
        raise AssertionError("Frobenius eigenvalues mismatch")
    Fp = PrimeField(p)
    psi5 = division_poly(p, a, b, 5)
    if len(psi5) - 1 != 12:
        raise AssertionError("psi_5 degree != 12")
    roots5_p = [x for x in range(p) if poly_eval(Fp, psi5, x) == 0]
    chi = legendre_table(p)
    non_sq_roots = []
    sq_roots = []
    for x in roots5_p:
        fx = cubic_eval_int(x, a, b, p)
        if chi[fx] == 1:
            sq_roots.append(x)
        elif chi[fx] == -1:
            non_sq_roots.append(x)
    if len(non_sq_roots) != 2:
        raise AssertionError("expected 2 rational x-coords of anti-invariant 5-torsion, got %d" % len(non_sq_roots))
    x1, x2 = non_sq_roots
    aFp = Fp.from_int(a)
    bFp = Fp.from_int(b)
    if x_double(Fp, aFp, bFp, Fp.from_int(x1)) != Fp.from_int(x2):
        raise AssertionError("x-doubling does not connect the two roots")
    if x_double(Fp, aFp, bFp, Fp.from_int(x2)) != Fp.from_int(x1):
        raise AssertionError("x-doubling does not close the 5-cycle")
    # Build F_{p^2} and the actual point P in E(F_{p^2})\E(F_p)
    F = quadratic_field(p)
    aF = F.from_int(a)
    bF = F.from_int(b)
    fx1 = cubic_eval_int(x1, a, b, p)
    y1 = field_sqrt(F, F.from_int(fx1))
    if y1 is None or F.is_zero(y1):
        raise AssertionError("no y in F_{p^2}")
    if F.is_in_prime_field(y1):
        raise AssertionError("y unexpectedly rational")
    P = (F.from_int(x1), y1)
    if not F.is_zero(F.sub(F.mul(y1, y1), poly_eval(F, [bF, aF, F.zero, F.one], F.from_int(x1)))):
        raise AssertionError("P not on curve")
    if ec_mul(F, aF, 5, P) is not None:
        raise AssertionError("point does not have order dividing 5")
    mults = [ec_mul(F, aF, k, P) for k in range(5)]
    if len(set(mults)) != 5:
        raise AssertionError("point does not have order 5")
    if {mults[1][0], mults[2][0]} != {F.from_int(x1), F.from_int(x2)}:
        raise AssertionError("x-coordinate set mismatch")
    Qfrob = (F.pow(P[0], p), F.pow(P[1], p))
    if Qfrob != ec_neg(F, P):
        raise AssertionError("Frobenius does not act as -1 on G")
    if any(Pt is not None and F.is_in_prime_field(Pt[1]) for Pt in mults):
        raise AssertionError("G unexpectedly contains nonidentity rational points")
    S = [x1, x2]
    S_Fp = [Fp.from_int(x) for x in S]
    a_p = to_prime_int(Fp, velu_a_prime(Fp, aFp, S_Fp))
    b_p = to_prime_int(Fp, velu_b_prime(Fp, aFp, bFp, S_Fp))
    # Also compute through F and check descent
    apL = velu_a_prime(F, aF, [F.from_int(x) for x in S])
    bpL = velu_b_prime(F, aF, bF, [F.from_int(x) for x in S])
    if not F.is_in_prime_field(apL) or not F.is_in_prime_field(bpL):
        raise AssertionError("descent failed")
    if to_prime_int(F, apL) != a_p or to_prime_int(F, bpL) != b_p:
        raise AssertionError("descent value mismatch")
    if short_delta_int(a_p, b_p, p) == 0:
        raise AssertionError("codomain singular")
    cubic_L = [F.from_int(b), F.from_int(a), F.zero, F.one]
    roots = [x for x in F.elements() if F.is_zero(poly_eval(F, cubic_L, x))]
    if len(roots) != 3 or len(set(roots)) != 3:
        raise AssertionError("cubic does not split in F_{p^2}")
    S_L = [F.from_int(x) for x in S]
    vals, c_int, ratio = verify_e2_curve_and_discriminant(
        p, a, b, a_p, b_p, F, roots, S_L)
    D_Fp, qX_Fp, qY_Fp = build_velu_polys(Fp, aFp, bFp, S_Fp)
    verify_deriv_identity(Fp, D_Fp, qX_Fp, qY_Fp)
    D_L = map_poly_to_field(F, D_Fp)
    qX_L = map_poly_to_field(F, qX_Fp)
    # Half-set {P, 2P} has x-coordinates {x1, x2}
    S0_L = [mults[1], mults[2]]
    fiber_count = check_fiber_factorization(F, aF, bF, D_L, qX_L, roots, vals, S0_L)
    # Pointwise check on all E(F_p) affine points (all outside G)
    pts = ec_points_fp(p, a, b)
    pts_checked = 0
    for Pt in pts:
        if Pt is None:
            continue
        x, y = Pt
        xp = velu_x(Fp, aFp, bFp, S_Fp, Fp.from_int(x))
        yp = velu_y(Fp, aFp, bFp, S_Fp, Fp.from_int(x), Fp.from_int(y))
        rhs = (pow(xp, 3, p) + a_p * xp + b_p) % p
        if (yp * yp) % p != rhs:
            raise AssertionError("pointwise equation failed")
        pts_checked += 1
    return {
        "kind": "NR_literal_G_in_E_Fp2",
        "ell": 5, "p": p, "a": a, "b": b, "curve_order": n, "trace": t,
        "hker": [(x1 * x2) % p, (-(x1 + x2)) % p, 1],
        "hker_degree": 2,
        "kernel_field_degree": 1,
        "group_location": "G subset E(F_{p^2}) with nonrational y; x(P) in F_p",
        "a_prime": a_p, "b_prime": b_p,
        "split_degree": 2,
        "hker_irreducible": False,
        "points_checked": pts_checked,
        "fiber_checks": fiber_count,
        "deriv_identities": 1,
        "scalar_squares": p,
        "c": c_int, "ratio": ratio,
        "x_roots": S,
        "y_nonrational": True,
    }


def find_curve_nr_cubic(p):
    """p=29: trace = -1 mod 7 (Frob eigenvalues 2,4 mod 7, both order 3),
    cubic x^3+a x+b irreducible over F_p (splitting field F_{p^3})."""
    for a, b in iter_smooth_curves(p):
        n = count_points_fp(p, a, b)
        t = p + 1 - n
        if t % 7 != (-1) % 7:
            continue
        roots_p = [x for x in range(p) if cubic_eval_int(x, a, b, p) == 0]
        if len(roots_p) == 0:
            return a, b, n, t
    raise AssertionError("no curve found for cubic-kernel NR case")


def verify_nr_cubic_kernel():
    """ell = 7, p = 29: hker irreducible cubic over F_p; E[7] subset E(F_{p^3});
    G subset E(F_{p^3}) Galois-stable with kernel polynomial hker."""
    p = 29
    ell = 7
    a, b, n, t = find_curve_nr_cubic(p)
    if short_delta_int(a, b, p) == 0:
        raise AssertionError("singular curve")
    if (p % 7 != 1) or (t % 7 != (-1) % 7):
        raise AssertionError("bad Frobenius mod 7 configuration")
    # characteristic polynomial mod 7: T^2 + T + 1 = (T-2)(T-4)
    if ((2 * 4) % 7, (2 + 4) % 7) != (p % 7, t % 7):
        raise AssertionError("Frobenius eigenvalues mismatch")
    Fp = PrimeField(p)
    psi7 = division_poly(p, a, b, 7)
    if len(psi7) - 1 != 24:
        raise AssertionError("psi_7 degree != 24: %d" % (len(psi7) - 1))
    # L = F_{p^3} constructed with modulus = cubic f_E (irreducible)
    L = ExtensionField(p, [b % p, a % p, 0, 1])
    aL = L.from_int(a)
    bL = L.from_int(b)
    cubic_L = [bL, aL, L.zero, L.one]
    tgen = L.gen()
    if not L.is_zero(poly_eval(L, cubic_L, tgen)):
        raise AssertionError("generator is not a cubic root")
    r0 = tgen
    r1 = L.pow(tgen, p)
    r2 = L.pow(r1, p)
    roots = [r0, r1, r2]
    if len(set(roots)) != 3:
        raise AssertionError("cubic roots not distinct")
    for r in roots:
        if not L.is_zero(poly_eval(L, cubic_L, r)):
            raise AssertionError("bad cubic root")
    # Group order over F_{p^3}: p^3 + 1 - (t^3 - 3 p t)
    N3 = p ** 3 + 1 - (t ** 3 - 3 * p * t)
    if N3 % 49 != 0:
        raise AssertionError("E(F_{p^3}) not divisible by 49")
    v7 = 0
    tmp = N3
    while tmp % 7 == 0:
        tmp //= 7
        v7 += 1
    if v7 < 2:
        raise AssertionError("E[7](F_{p^3}) not full")
    cofactor = N3 // (7 ** v7)
    # Find a point whose 7-primary part lands in a Frobenius-stable order-7 subgroup
    found = None
    elements = L.elements()
    for x in elements:
        if L.is_in_prime_field(x):
            continue
        rhs = poly_eval(L, cubic_L, x)
        y = field_sqrt(L, rhs)
        if y is None or L.is_zero(y):
            continue
        P = (x, y)
        Q = ec_mul(L, aL, cofactor, P)
        if Q is None:
            continue
        while ec_mul(L, aL, 7, Q) is not None:
            Q = ec_mul(L, aL, 7, Q)
            if Q is None:
                break
        if Q is None:
            continue
        if ec_mul(L, aL, 7, Q) is not None:
            continue
        mults = [ec_mul(L, aL, k, Q) for k in range(7)]
        if len(set(mults)) != 7:
            continue
        S_candidate = [mults[1][0], mults[2][0], mults[3][0]]
        if len(set(S_candidate)) != 3:
            continue
        if {L.pow(z, p) for z in S_candidate} != set(S_candidate):
            continue
        Qfrob = (L.pow(Q[0], p), L.pow(Q[1], p))
        if Qfrob not in mults:
            continue
        found = (mults, S_candidate)
        break
    if found is None:
        raise AssertionError("no Frobenius-stable order-7 subgroup found")
    mults, S_L = found
    # Kernel polynomial hker in F_p[X]
    e1 = L.add(L.add(S_L[0], S_L[1]), S_L[2])
    e2 = L.add(L.add(L.mul(S_L[0], S_L[1]), L.mul(S_L[0], S_L[2])),
               L.mul(S_L[1], S_L[2]))
    e3 = L.mul(L.mul(S_L[0], S_L[1]), S_L[2])
    e1i = to_prime_int(L, e1)
    e2i = to_prime_int(L, e2)
    e3i = to_prime_int(L, e3)
    hker = [(-e3i) % p, e2i % p, (-e1i) % p, 1]
    # Irreducible cubic over F_p (no root)
    for x in range(p):
        if poly_eval(Fp, hker, x) == 0:
            raise AssertionError("hker has a rational root")
    for z in S_L:
        if poly_eval(L, [L.from_int(c) for c in hker], z) != L.zero:
            raise AssertionError("hker does not vanish on S")
    q, rem = poly_divmod(Fp, psi7, hker)
    if rem:
        raise AssertionError("hker does not divide psi_7")
    if any(L.is_in_prime_field(z) for z in S_L):
        raise AssertionError("kernel x-coordinate unexpectedly rational")
    # Velu codomain coefficients and descent
    ap_L = velu_a_prime(L, aL, S_L)
    bp_L = velu_b_prime(L, aL, bL, S_L)
    if not L.is_in_prime_field(ap_L) or not L.is_in_prime_field(bp_L):
        raise AssertionError("veluA'/veluB' do not descend to F_p")
    if L.pow(ap_L, p) != ap_L or L.pow(bp_L, p) != bp_L:
        raise AssertionError("veluA'/veluB' not Frobenius-fixed")
    a_p = to_prime_int(L, ap_L)
    b_p = to_prime_int(L, bp_L)
    if short_delta_int(a_p, b_p, p) == 0:
        raise AssertionError("codomain singular")
    vals, c_int, ratio = verify_e2_curve_and_discriminant(
        p, a, b, a_p, b_p, L, roots, S_L)
    D, qX, qY = build_velu_polys(L, aL, bL, S_L)
    verify_deriv_identity(L, D, qX, qY)
    # Double-root fiber factorization in L (G lies in E(L) here)
    S0_L = mults[1:4]
    fiber_count = check_fiber_factorization(L, aL, bL, D, qX, roots, vals, S0_L)
    # Pointwise check on E(F_p) embedded in L
    pts = ec_points_fp(p, a, b)
    pts_checked = 0
    for Pt in pts:
        if Pt is None:
            continue
        x, y = Pt
        xL = L.from_int(x)
        yL = L.from_int(y)
        xp = velu_x(L, aL, bL, S_L, xL)
        yp = velu_y(L, aL, bL, S_L, xL, yL)
        if not L.is_in_prime_field(xp) or not L.is_in_prime_field(yp):
            raise AssertionError("isogeny does not descend on E(F_p)")
        xpi = to_prime_int(L, xp)
        ypi = to_prime_int(L, yp)
        rhs = (pow(xpi, 3, p) + a_p * xpi + b_p) % p
        if (ypi * ypi) % p != rhs:
            raise AssertionError("pointwise equation failed on E(F_p)")
        pts_checked += 1
    return {
        "kind": "NR_cubic_kernel",
        "ell": ell, "p": p, "a": a, "b": b, "curve_order": n, "trace": t,
        "hker": hker, "hker_degree": 3,
        "kernel_field_degree": 3,
        "group_location": "G subset E(F_{p^3}); x(P) in F_{p^3}\\F_p, hker irreducible cubic",
        "a_prime": a_p, "b_prime": b_p,
        "split_degree": 3,
        "hker_irreducible": True,
        "points_checked": pts_checked,
        "fiber_checks": fiber_count,
        "deriv_identities": 1,
        "scalar_squares": p,
        "c": c_int, "ratio": ratio,
    }


# ---------------------------------------------------------------------------
# Build rational test coverage and run all verifications
# ---------------------------------------------------------------------------

PRIMES = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 61, 71, 89, 101]
TARGET_ORDERS = [1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 25]


def build_rational_cases():
    cases = []

    def add(p, a, b, ell, tag):
        for c in cases:
            if c["p"] == p and c["a"] == a and c["b"] == b and c["ell"] == ell:
                return
        cases.append({"p": p, "a": a, "b": b, "ell": ell, "tag": tag})

    # 1. char p = ell = 5 with a smooth curve, preferring #E = 10 (nonempty E(F5)\G)
    picked = None
    fallback = None
    for a, b in iter_smooth_curves(5):
        n = count_points_fp(5, a, b)
        if n % 5 == 0:
            if fallback is None:
                fallback = (a, b)
            if n > 5:
                picked = (a, b)
                break
    if picked is None:
        picked = fallback
    if picked is None:
        raise AssertionError("no p=ell=5 rational 5-torsion curve")
    add(5, picked[0], picked[1], 5, "char_p_eq_ell_p=5")
    add(5, picked[0], picked[1], 1, "trivial_order_1")

    # 2. char p = ell = 7
    picked7 = None
    for a, b in iter_smooth_curves(7):
        n = count_points_fp(7, a, b)
        if n % 7 == 0:
            picked7 = (a, b)
            break
    if picked7 is None:
        raise AssertionError("no p=ell=7 rational 7-torsion curve")
    add(7, picked7[0], picked7[1], 7, "char_p_eq_ell_p=7")

    # 3. non-cyclic Z/3 x Z/3 subgroup of order 9
    noncyclic_found = False
    for strict in (True, False):
        if noncyclic_found:
            break
        for p in [q for q in PRIMES if q % 3 == 1]:
            if noncyclic_found:
                break
            Fp = PrimeField(p)
            for a, b in iter_smooth_curves(p):
                n = count_points_fp(p, a, b)
                if n % 9 != 0:
                    continue
                if strict and n <= 9:
                    continue
                pts = ec_points_fp(p, a, b)
                H3 = [P for P in pts if ec_mul(Fp, a, 3, P) is None]
                if len(H3) == 9:
                    add(p, a, b, 9, "noncyclic_Z3xZ3")
                    noncyclic_found = True
                    break
    if not noncyclic_found:
        raise AssertionError("no non-cyclic Z/3 x Z/3 subgroup found")

    # 4. cover all target orders
    for ell in [25, 21, 17, 15, 13, 11, 9, 7, 5, 3]:
        if any(c["ell"] == ell for c in cases):
            continue
        used_primes = set(c["p"] for c in cases)
        order_primes = [p for p in PRIMES if p not in used_primes] + \
                       [p for p in PRIMES if p in used_primes]
        found = None
        for require_proper in (True, False):
            for p in order_primes:
                res = find_curve_for_order(p, ell, require_proper=require_proper)
                if res is not None:
                    found = (p, res)
                    break
            if found is not None:
                break
        if found is None:
            raise AssertionError("no rational case found for order %d" % ell)
        p, (a, b, n, G) = found
        add(p, a, b, ell, "order_%d" % ell)

    # 4b. additionally include non-characteristic rational prime-order 5 and 7 cases
    for ell in [5, 7]:
        used_primes = set(c["p"] for c in cases)
        order_primes = [p for p in PRIMES if p != ell and p not in used_primes] + \
                       [p for p in PRIMES if p != ell and p in used_primes]
        found = None
        for require_proper in (True, False):
            for p in order_primes:
                res = find_curve_for_order(p, ell, require_proper=require_proper)
                if res is not None:
                    found = (p, res)
                    break
            if found is not None:
                break
        if found is None:
            raise AssertionError("no non-characteristic rational case found for order %d" % ell)
        p, (a, b, n, G) = found
        add(p, a, b, ell, "order_%d_nonchar" % ell)

    # 5. add a cyclic order-9 subgroup example if not present (distinct from Z/3xZ/3)
    if not any(c["ell"] == 9 and c["tag"] == "cyclic_order_9" for c in cases):
        found9 = False
        for strict in (True, False):
            if found9:
                break
            for p in PRIMES:
                if found9:
                    break
                Fp = PrimeField(p)
                for a, b in iter_smooth_curves(p):
                    n = count_points_fp(p, a, b)
                    if n % 9 != 0:
                        continue
                    if strict and n <= 9:
                        continue
                    pts = ec_points_fp(p, a, b)
                    has_order9 = False
                    for P in pts:
                        if P is None:
                            continue
                        if ec_mul(Fp, a, 9, P) is None and ec_mul(Fp, a, 3, P) is not None:
                            has_order9 = True
                            break
                    if has_order9:
                        add(p, a, b, 9, "cyclic_order_9")
                        found9 = True
                        break
        if not found9:
            raise AssertionError("no cyclic order-9 example found")

    # 6. ensure every prime in PRIMES has at least one rational case
    for p in PRIMES:
        if any(c["p"] == p for c in cases):
            continue
        added = False
        Fp = PrimeField(p)
        for a, b in iter_smooth_curves(p):
            n = count_points_fp(p, a, b)
            # prefer small odd divisors in our target set
            for ell in [25, 21, 17, 15, 13, 11, 9, 7, 5, 3, 1]:
                if ell == 1 or n % ell == 0:
                    if ell == 1:
                        add(p, a, b, 1, "prime_coverage_trivial")
                        added = True
                        break
                    try:
                        G = find_subgroup_fp(p, a, b, ell)
                    except AssertionError:
                        G = None
                    if G is not None:
                        add(p, a, b, ell, "prime_coverage")
                        added = True
                        break
            if added:
                break
        if not added:
            raise AssertionError("could not add a rational case for prime %d" % p)

    cases.sort(key=lambda c: (c["p"], c["a"], c["b"], c["ell"], c["tag"]))
    return cases


def main():
    print("=== Velu General Odd Verification (pure-stdlib Python 3) ===")
    rational_cases = build_rational_cases()
    results = []
    total_points = 0
    total_fiber = 0
    total_deriv = 0
    total_scalars = 0
    for c in rational_cases:
        res = verify_rational_case(c["p"], c["a"], c["b"], c["ell"], c["tag"])
        results.append(res)
        total_points += res["points_checked"]
        total_fiber += res["fiber_checks"]
        total_deriv += res["deriv_identities"]
        total_scalars += res["scalar_squares"]

    nr_results = [
        verify_nr_quadratic_kernel(),
        verify_nr_literal_fp2_subgroup(),
        verify_nr_cubic_kernel(),
    ]
    for res in nr_results:
        total_points += res["points_checked"]
        total_fiber += res["fiber_checks"]
        total_deriv += res["deriv_identities"]
        total_scalars += res["scalar_squares"]

    # Coverage asserts
    covered_orders = sorted(set(r["ell"] for r in results))
    for ell in TARGET_ORDERS:
        assert ell in covered_orders, "missing order %d" % ell
    covered_primes = sorted(set(r["p"] for r in results))
    for p in PRIMES:
        assert p in covered_primes, "missing prime %d" % p
    assert any(r["p"] == 5 and r["ell"] == 5 and "char_p" in r["tag"] for r in results)
    assert any(r["p"] == 7 and r["ell"] == 7 and "char_p" in r["tag"] for r in results)
    assert any(r["ell"] == 9 and r["tag"] == "noncyclic_Z3xZ3" for r in results)
    assert any(r["ell"] == 9 and r["tag"] == "cyclic_order_9" for r in results)

    rational_curves = sorted(set((r["p"], r["a"], r["b"]) for r in results))
    nr_curves = sorted(set((r["p"], r["a"], r["b"]) for r in nr_results))
    all_curves = sorted(set(rational_curves) | set(nr_curves))

    print("primes tested (%d): %s" % (len(covered_primes), covered_primes))
    print("target orders covered (%d): %s" % (len(covered_orders), covered_orders))
    print("rational isogenies tested: %d" % len(results))
    print("rational distinct curves: %d" % len(rational_curves))
    print("non-rational isogenies tested: %d" % len(nr_results))
    print("total distinct curves: %d" % len(all_curves))
    print("total isogenies tested: %d" % (len(results) + len(nr_results)))
    print("")
    order_counts = {}
    for r in results:
        order_counts[r["ell"]] = order_counts.get(r["ell"], 0) + 1
    split_counts = {}
    for r in list(results) + list(nr_results):
        split_counts[r["split_degree"]] = split_counts.get(r["split_degree"], 0) + 1
    print("rational order counts: %s" % ", ".join(
        "%d:%d" % (k, order_counts[k]) for k in sorted(order_counts)))
    print("splitting-field degree counts k in {1,2,3}: %s" % ", ".join(
        "k=%d:%d" % (k, split_counts.get(k, 0)) for k in (1, 2, 3)))
    print("")
    print("-- Rational cases (p, a, b, ell, |E|, |G|, tag, points, fibers) --")
    for r in results:
        print("  p=%-3d a=%-3d b=%-3d ell=%-2d |E|=%-3d |G|=%-2d tag=%-22s pts=%-3d fibers=%d" % (
            r["p"], r["a"], r["b"], r["ell"], r["curve_order"], r["ell"],
            r["tag"], r["points_checked"], r["fiber_checks"]))
    print("")
    print("-- Non-rational cases --")
    for r in nr_results:
        print("  %s: p=%d a=%d b=%d ell=%d |E(F_p)|=%d trace=%d hker=%s" % (
            r["kind"], r["p"], r["a"], r["b"], r["ell"], r["curve_order"],
            r["trace"], r["hker"]))
        print("    hker_degree=%d irreducible=%s split_degree=%d" % (
            r["hker_degree"], r["hker_irreducible"], r["split_degree"]))
        print("    placement: %s" % r["group_location"])
        print("    descended (a',b')=(%d,%d), c=%d, ratio=%d, pts=%d, fibers=%d" % (
            r["a_prime"], r["b_prime"], r["c"], r["ratio"],
            r["points_checked"], r["fiber_checks"]))
    print("")
    print("affine points checked pointwise (rational E(F_p)\\G + NR E(F_p)): %d" % total_points)
    print("characteristic-free derivative identities verified: %d" % total_deriv)
    print("double-root fiber factorizations verified: %d" % total_fiber)
    print("scalar IsSquare(ell^-8 Delta'/Delta) evaluations: %d" % total_scalars)
    print("splitting-field E[2] checks (hinj, hcurve, cubic factor, Vandermonde QR): %d" % (
        len(results) + len(nr_results)))
    print("")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print("FAILED: %s" % e)
        sys.exit(1)
