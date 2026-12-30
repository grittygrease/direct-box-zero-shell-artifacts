#!/usr/bin/env python3
"""Pure Python 3 stdlib verification for Archive v12 additions:
Independent arithmetic check of the Weil quadratic character-sum bound,
non-monic normalization invariance, hyperelliptic affine point count,
and root-aware / root-free Stepanov bounds across non-prime extension fields
F_{p^m} (F_9, F_25, F_27, F_49, F_81, F_125).
"""
import math


def gf_trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def gf_poly_add(a, b, p):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return gf_trim(res)


def gf_poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return gf_trim(res)


def gf_poly_mul(a, b, p):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % p
    return gf_trim(res)


def gf_poly_mod(a, b, p):
    a = gf_trim(a)
    inv_lc = pow(b[-1], -1, p)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        fac = (a[-1] * inv_lc) % p
        for i in range(len(b)):
            a[shift + i] = (a[shift + i] - fac * b[i]) % p
        a = gf_trim(a)
    return a


def gf_poly_gcd(a, b, p):
    a, b = gf_trim(a), gf_trim(b)
    while b:
        a, b = b, gf_poly_mod(a, b, p)
    return a


class GFExt:
    """F_{p^m} = F_p[t] / (mod_poly), elements represented as tuples of length m."""

    def __init__(self, p, m, mod_poly):
        self.p = p
        self.m = m
        self.Q = p ** m
        self.mod_poly = mod_poly  # monic irreducible of degree m
        assert len(mod_poly) == m + 1 and mod_poly[-1] == 1
        self.zero = tuple([0] * m)
        self.one = tuple([1] + [0] * (m - 1))
        self._build_elements()

    def _norm(self, poly):
        r = gf_poly_mod(poly, self.mod_poly, self.p)
        return tuple(r + [0] * (self.m - len(r)))

    def _build_elements(self):
        elems = []
        cur = [0] * self.m

        def rec(idx):
            if idx == self.m:
                elems.append(tuple(cur))
                return
            for v in range(self.p):
                cur[idx] = v
                rec(idx + 1)

        rec(0)
        self.elements = elems
        assert len(elems) == self.Q
        # Verify mod_poly is irreducible (no nontrivial zero divisor via order check)
        self.mul_tbl = {}
        self.add_tbl = {}
        self.sub_tbl = {}
        for i, a in enumerate(elems):
            pa = gf_trim(a)
            for b in elems:
                pass
        # Faster: build index map and only compute on demand + pow table
        self.half = (self.Q - 1) // 2
        self.chi_tbl = {}
        for a in self.elements:
            self.chi_tbl[a] = self._compute_chi(a)
        # Sanity: equal number of +1 and -1
        c1 = sum(1 for v in self.chi_tbl.values() if v == 1)
        cm1 = sum(1 for v in self.chi_tbl.values() if v == -1)
        assert c1 == self.half and cm1 == self.half, (self.Q, c1, cm1)

    def add(self, a, b):
        p = self.p
        return tuple((a[i] + b[i]) % p for i in range(self.m))

    def sub(self, a, b):
        p = self.p
        return tuple((a[i] - b[i]) % p for i in range(self.m))

    def mul(self, a, b):
        return self._norm(gf_poly_mul(list(a), list(b), self.p))

    def pow(self, a, e):
        res = self.one
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a):
        assert a != self.zero
        return self.pow(a, self.Q - 2)

    def _compute_chi(self, a):
        if a == self.zero:
            return 0
        r = self.pow(a, self.half)
        if r == self.one:
            return 1
        neg_one = tuple((self.p - self.one[i]) % self.p for i in range(self.m))
        assert r == neg_one, f"Not field mod {self.mod_poly}: {a}^{self.half} = {r}"
        return -1

    def eval_poly(self, coeffs, x):
        acc = self.zero
        for c in reversed(coeffs):
            acc = self.add(self.mul(acc, x), c)
        return acc

    def is_squarefree(self, coeffs):
        """Squarefree check over F_{p^m} via gcd(f, f') = 1."""
        while coeffs and coeffs[-1] == self.zero:
            coeffs = coeffs[:-1]
        if len(coeffs) <= 1:
            return False
        deriv = []
        for i in range(1, len(coeffs)):
            k = i % self.p
            deriv.append(tuple((c * k) % self.p for c in coeffs[i]))
        a = list(coeffs)
        b = list(deriv)
        while b and b[-1] == self.zero:
            b.pop()
        while b:
            inv_lc = self.inv(b[-1])
            while len(a) >= len(b):
                shift = len(a) - len(b)
                fac = self.mul(a[-1], inv_lc)
                for i in range(len(b)):
                    a[shift + i] = self.sub(a[shift + i], self.mul(fac, b[i]))
                while a and a[-1] == self.zero:
                    a.pop()
            a, b = b, a
        return len(a) == 1


def verify_extension_fields():
    # (p, m, monic irreducible mod_poly over F_p)
    fields = [
        (3, 2, [1, 0, 1]),          # F_9:  t^2 + 1
        (5, 2, [2, 0, 1]),          # F_25: t^2 + 2
        (3, 3, [1, 2, 0, 1]),       # F_27: t^3 + 2t + 1
        (7, 2, [1, 0, 1]),          # F_49: t^2 + 1
        (3, 4, [2, 1, 0, 0, 1]),    # F_81: t^4 + t + 2
        (5, 3, [2, 3, 0, 1]),       # F_125: t^3 + 3t + 2
    ]
    total_checked = 0
    max_ratio = 0.0
    max_witness = None
    rootless_ces = []
    for p, m, mod_poly in fields:
        F = GFExt(p, m, mod_poly)
        sq = math.sqrt(F.Q)
        # Non-trivial deterministic squarefree sample (monic & non-monic, odd & even deg 1..5)
        # Plus exhaustive degree 1..2 over F_9
        polys = []
        if F.Q == 9:
            # All monic and selected non-monic degree 1, 2 + rich deg 3, 4, 5
            for a_idx in [1, 2, 3, 4]:  # non-monic leading coeffs incl. non-squares
                lead = F.elements[a_idx]
                for b in F.elements:
                    polys.append([b, lead])
                    for c in F.elements:
                        polys.append([c, b, lead])
            # Add rich deg 3, 4, 5 polynomials including rootless ones and non-monic twists
            seed = 1234567
            for d in [3, 4, 5]:
                for _ in range(80):
                    seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
                    lead = F.elements[1 + (seed % (F.Q - 1))]
                    cs = []
                    for _i in range(d):
                        seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
                        cs.append(F.elements[seed % F.Q])
                    polys.append(cs + [lead])
        else:
            seed = 9876543 + F.Q
            for d in [1, 2, 3, 4, 5]:
                count = 40 if F.Q <= 49 else 25
                for _ in range(count):
                    seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
                    lead = F.elements[1 + (seed % (F.Q - 1))]
                    cs = []
                    for _i in range(d):
                        seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
                        cs.append(F.elements[seed % F.Q])
                    polys.append(cs + [lead])
        field_checked = 0
        for f in polys:
            if not F.is_squarefree(f):
                continue
            d = len(f) - 1
            lead = f[-1]
            inv_lead = F.inv(lead)
            g = [F.mul(c, inv_lead) for c in f]
            assert g[-1] == F.one and F.is_squarefree(g)
            sf = sum(F.chi_tbl[F.eval_poly(f, x)] for x in F.elements)
            sg = sum(F.chi_tbl[F.eval_poly(g, x)] for x in F.elements)
            assert sf == F.chi_tbl[lead] * sg
            assert abs(sf) == abs(sg)
            bound = (d - 1) * sq
            assert abs(sf) <= bound + 1e-12, (F.Q, d, f, sf, bound)
            if d >= 2:
                ratio = abs(sf) / bound
                if ratio > max_ratio:
                    max_ratio = ratio
                    max_witness = (p, m, F.Q, d, sf, round(bound, 4))
            s_plus = sum(1 for x in F.elements if F.chi_tbl[F.eval_poly(f, x)] == 1)
            s_zero = sum(1 for x in F.elements if F.eval_poly(f, x) == F.zero)
            assert 2 * s_plus + s_zero == F.Q + sf
            # Hyperelliptic affine point count check for odd degree 2g+1
            if d % 2 == 1:
                g_genus = (d - 1) // 2
                aff_cnt = F.Q + sf
                assert abs(aff_cnt - F.Q) <= 2 * g_genus * sq + 1e-12
            # Sharp root-aware and root-free Stepanov bounds
            assert s_plus <= (F.Q + ((d - 1) - s_zero / sq) * sq) / 2.0 + 1e-12
            assert s_plus <= (F.Q + (d - 1) * sq) / 2.0 + 1e-12
            if s_zero == 0 and s_plus > (F.Q + ((d - 1) - d / sq) * sq) / 2.0 + 1e-12:
                rootless_ces.append((F.Q, d, sf, s_plus))
            field_checked += 1
        total_checked += field_checked
        print(f"GF({p}^{m}={F.Q})_OK checked={field_checked}")
    assert total_checked > 1000, total_checked
    assert max_ratio <= 1.0 + 1e-12
    print(f"ALL_EXT_FIELDS_OK total_checked={total_checked} max_ratio={max_ratio:.6f} witness={max_witness} rootless_ces={len(rootless_ces)}")


if __name__ == "__main__":
    verify_extension_fields()
    print("ALL_V12_CHECKS_OK")
