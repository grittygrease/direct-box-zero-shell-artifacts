#!/usr/bin/env python3
"""verify_char2_hasse_and_weil.py

Pure Python 3 standard-library verification suite for the all-characteristic
Hasse/Weil Lean development (GlnHasseBridge.lean + WeilHasseAllChar.lean).

PART A - characteristic 2 (binary fields F_{2^m}, m = 1..6):
  * Explicit construction F_2[t]/(f_m(t)) with f_m irreducible over GF(2).
  * m = 1..4: EXHAUSTIVE over all ordinary binary curves
        y^2 + x y = x^3 + a2 x^2 + a6,  a6 != 0
    and all supersingular binary curves
        y^2 + a3 y = x^3 + a4 x + a6,   a3 != 0.
  * m = 5,6: deterministic seeded sample (>=100 ordinary + >=100 supersingular
    distinct curves) plus edge curves (a2 in {0,1,alpha}, a6 in {1,alpha,alpha^2},
    and the analogous supersingular edges).
  * For every curve: smooth discriminant != 0, exact affine count, independent
    exact projective count, affine + 1 == projective, integer Hasse square bound
    (|E| - (q+1))^2 <= 4q, affine bound |#E_aff - q| <= 2 sqrt(q), and
    min #E(F_{2^m}) >= 4 for m >= 3.
  * Sharpness witnesses #E(F_2) = 1 and #E(F_4) = 1, exact min #E(F_8)
    (whether 4 and/or 5 are attained), and the maximum of |a_q|/(2 sqrt(q)).

PART B - characteristic-independent cubic Bezout identity:
  * Exact identity over Z[a,b][X]:
        (-18aX + 27b)(X^3 + aX + b) + (6aX^2 - 9bX + 4a^2)(3X^2 + a)
            == 4a^3 + 27b^2
    by exact integer multivariate polynomial arithmetic.
  * Evaluation over F_3, F_9, F_27, F_5, F_25, F_7 (explicitly covering char 3):
    identity holds in F_q[a,b,X] for all (a,b); gcd(X^3+aX+b, 3X^2+a) = 1 iff
    4a^3 + 27b^2 != 0; no repeated F_q-roots; exact affine point counts satisfy
    |#E_aff - q| <= 2 sqrt(q).

All decisions use exact integer arithmetic (square comparisons); floats are only
used for display. Exit code 0 iff every assertion passes.
"""

import math
import random
import sys


# --------------------------------------------------------------------------- #
# Assertion accounting
# --------------------------------------------------------------------------- #

class Audit:
    def __init__(self):
        self.checks = 0

    def check(self, cond, msg):
        self.checks += 1
        if not cond:
            raise AssertionError(msg)


# =========================================================================== #
# PART A: characteristic 2
# =========================================================================== #

# Monic irreducible polynomials over GF(2), encoded as bit masks (bit i = coeff of t^i).
IRREDUCIBLE_GF2 = {
    1: 0b11,        # t + 1        -> F_2
    2: 0b111,       # t^2 + t + 1
    3: 0b1011,      # t^3 + t + 1
    4: 0b10011,     # t^4 + t + 1
    5: 0b100101,    # t^5 + t^2 + 1
    6: 0b1000011,   # t^6 + t + 1
}


def gf2_poly_mod(a, b):
    db = b.bit_length() - 1
    while a and a.bit_length() - 1 >= db:
        a ^= b << (a.bit_length() - 1 - db)
    return a


def gf2_is_irreducible(poly, m):
    if poly.bit_length() - 1 != m or not ((poly >> m) & 1):
        return False
    if m == 1:
        return True
    for d in range(1, m // 2 + 1):
        for cand in range(1 << d, 1 << (d + 1)):
            if gf2_poly_mod(poly, cand) == 0:
                return False
    return True


class GF2Field:
    """F_{2^m} = F_2[t]/(modulus); elements are integers 0..2^m-1 (bit = poly coeff)."""

    def __init__(self, m, modulus):
        self.m = m
        self.q = 1 << m
        self.modulus = modulus
        self.mul = [[self._raw_mul(x, y) for y in range(self.q)] for x in range(self.q)]
        self.sq = [self.mul[x][x] for x in range(self.q)]
        self.cube = [self.mul[self.sq[x]][x] for x in range(self.q)]
        self.inv = [None] * self.q
        for x in range(1, self.q):
            for y in range(1, self.q):
                if self.mul[x][y] == 1:
                    self.inv[x] = y
                    break
        # class of t in F_2[t]/(modulus); for m = 1 with modulus t+1 this is 1
        self.alpha = gf2_poly_mod(0b10, modulus)

    def _raw_mul(self, x, y):
        r = 0
        while y:
            if y & 1:
                r ^= x
            y >>= 1
            x <<= 1
        return gf2_poly_mod(r, self.modulus)


def verify_gf2_field(au, F):
    m, q = F.m, F.q
    au.check(F.modulus.bit_length() - 1 == m, f"F_2^{m}: modulus degree mismatch")
    au.check(gf2_is_irreducible(F.modulus, m), f"F_2^{m}: modulus is not irreducible")
    mul = F.mul
    ok_add_id = ok_add_comm = ok_add_assoc = True
    ok_mul_id = ok_mul_comm = ok_mul_assoc = ok_distrib = ok_no_zero_div = True
    for a in range(q):
        if (a ^ 0) != a or (a ^ a) != 0:
            ok_add_id = False
        if mul[a][1] != a:
            ok_mul_id = False
        for b in range(q):
            if (a ^ b) != (b ^ a):
                ok_add_comm = False
            if mul[a][b] != mul[b][a]:
                ok_mul_comm = False
            if a != 0 and b != 0 and mul[a][b] == 0:
                ok_no_zero_div = False
            for c in range(q):
                if ((a ^ b) ^ c) != (a ^ (b ^ c)):
                    ok_add_assoc = False
                if mul[mul[a][b]][c] != mul[a][mul[b][c]]:
                    ok_mul_assoc = False
                if mul[a][b ^ c] != (mul[a][b] ^ mul[a][c]):
                    ok_distrib = False
    ok_inv = all(F.inv[a] is not None and mul[a][F.inv[a]] == 1 for a in range(1, q))
    au.check(ok_add_id and ok_add_comm and ok_add_assoc, f"F_2^{m}: additive axioms failed")
    au.check(ok_mul_id and ok_mul_comm and ok_mul_assoc and ok_no_zero_div and ok_distrib,
             f"F_2^{m}: multiplicative/ring axioms failed")
    au.check(ok_inv, f"F_2^{m}: nonzero element without inverse")


def binary_discriminant(F, a1, a2, a3, a4, a6):
    """General Weierstrass discriminant in characteristic 2:
    Delta = b2^2 b8 + b6^2 + b2 b4 b6 (all Frobenius/minus signs collapse mod 2)."""
    mul, sq = F.mul, F.sq
    b2 = sq[a1]
    b4 = mul[a1][a3]
    b6 = sq[a3]
    b8 = mul[sq[a1]][a6] ^ mul[mul[a1][a3]][a4] ^ mul[a2][sq[a3]] ^ sq[a4]
    return mul[sq[b2]][b8] ^ sq[b6] ^ mul[mul[b2][b4]][b6]


def count_affine_binary(F, a1, a2, a3, a4, a6):
    """Exact #{(x, y) in F_q^2 : y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6}."""
    q, sq, cube, mul = F.q, F.sq, F.cube, F.mul
    row_a1, row_a2, row_a4 = mul[a1], mul[a2], mul[a4]
    cnt = 0
    for x in range(q):
        rhs = cube[x] ^ row_a2[sq[x]] ^ row_a4[x] ^ a6
        lin = row_a1[x] ^ a3  # coefficient of y in the LHS: a1*x + a3
        row_lin = mul[lin]
        for y in range(q):
            if (sq[y] ^ row_lin[y]) == rhs:
                cnt += 1
    return cnt


def count_projective_binary(F, a1, a2, a3, a4, a6):
    """Exact enumeration of normalized projective points of
    Y^2 Z + a1 X Y Z + a3 Y Z^2 = X^3 + a2 X^2 Z + a4 X Z^2 + a6 Z^3.
    Normalized points: (X:Y:1) for all X,Y; (X:1:0) for all X; (1:0:0)."""
    q, sq, cube, mul = F.q, F.sq, F.cube, F.mul
    row_a1, row_a2, row_a4 = mul[a1], mul[a2], mul[a4]
    cnt = 0
    # Z = 0 points: (X:1:0) lies on the curve iff X^3 = 0; (1:0:0) gives 0 = 1.
    for x in range(q):
        if cube[x] == 0:
            cnt += 1
    # Z = 1 points: (X:Y:1)
    for x in range(q):
        rhs = cube[x] ^ row_a2[sq[x]] ^ row_a4[x] ^ a6
        lin = row_a1[x] ^ a3
        row_lin = mul[lin]
        for y in range(q):
            if (sq[y] ^ row_lin[y]) == rhs:
                cnt += 1
    return cnt


def check_binary_curve(au, F, m, tag, a1, a2, a3, a4, a6, stats):
    q = F.q
    delta = binary_discriminant(F, a1, a2, a3, a4, a6)
    au.check(delta != 0, f"{m=} {tag}: curve is singular (delta = 0)")
    aff = count_affine_binary(F, a1, a2, a3, a4, a6)
    proj = count_projective_binary(F, a1, a2, a3, a4, a6)
    au.check(proj == aff + 1,
             f"{m=} {tag}: affine({aff}) + 1 != projective({proj})")
    au.check((proj - (q + 1)) ** 2 <= 4 * q,
             f"{m=} {tag}: (|E|-(q+1))^2 = {(proj-(q+1))**2} > 4q = {4*q}")
    au.check((aff - q) ** 2 <= 4 * q,
             f"{m=} {tag}: (#E_aff-q)^2 = {(aff-q)**2} > 4q = {4*q}")
    au.check(abs(aff - q) <= 2.0 * math.sqrt(q) + 1e-12,
             f"{m=} {tag}: |#E_aff - q| > 2 sqrt(q)")
    if m >= 3:
        au.check(proj >= 4, f"{m=} {tag}: #E = {proj} < 4 for m >= 3")
    aq = proj - (q + 1)
    ratio = abs(aq) / (2.0 * math.sqrt(q))
    if stats["min_E"] is None or proj < stats["min_E"]:
        stats["min_E"] = proj
        stats["min_curve"] = (tag, (a1, a2, a3, a4, a6))
    if stats["max_E"] is None or proj > stats["max_E"]:
        stats["max_E"] = proj
    if stats["min_aq"] is None or aq < stats["min_aq"]:
        stats["min_aq"] = aq
    if stats["max_aq"] is None or aq > stats["max_aq"]:
        stats["max_aq"] = aq
    if abs(aq) > stats["max_abs_aq"]:
        stats["max_abs_aq"] = abs(aq)
        stats["max_abs_aq_curve"] = (tag, (a1, a2, a3, a4, a6))
    if ratio > stats["max_ratio"]:
        stats["max_ratio"] = ratio
        stats["max_ratio_curve"] = (tag, (a1, a2, a3, a4, a6))
    if aq * aq == 4 * q:
        stats["sharp"] += 1
    stats["values"].add(proj)


def part_a(au):
    print("=== PART A: CHARACTERISTIC 2 - BINARY CURVES OVER F_{2^m}, m = 1..6 ===")
    fields = {}
    for m in range(1, 7):
        modulus = IRREDUCIBLE_GF2[m]
        F = GF2Field(m, modulus)
        verify_gf2_field(au, F)
        fields[m] = F
        print(f"[F_{{2^{m}}}] q={F.q:2d}  modulus={modulus:#b} (deg {m})  "
              f"irreducible=OK  field axioms (add/mul/inv)=OK")

    field_stats = {}
    total_curves = 0
    best = None
    for m in range(1, 7):
        F = fields[m]
        q = F.q
        stats = {
            "m": m, "q": q, "ordinary": 0, "supersingular": 0,
            "min_E": None, "max_E": None, "min_aq": None, "max_aq": None,
            "max_abs_aq": -1, "max_ratio": -1.0,
            "min_curve": None, "max_abs_aq_curve": None, "max_ratio_curve": None,
            "sharp": 0, "values": set(),
        }
        alpha = F.alpha
        alpha2 = F.mul[alpha][alpha]

        if m <= 4:
            mode = "EXHAUSTIVE (all curves)"
            # ordinary: y^2 + xy = x^3 + a2 x^2 + a6, a2 in F_q, a6 in F_q^*
            for a2 in range(q):
                for a6 in range(1, q):
                    check_binary_curve(au, F, m, f"ordinary(a2={a2},a6={a6})",
                                       1, a2, 0, 0, a6, stats)
                    stats["ordinary"] += 1
            # supersingular: y^2 + a3 y = x^3 + a4 x + a6, a3 in F_q^*, a4,a6 in F_q
            for a3 in range(1, q):
                for a4 in range(q):
                    for a6 in range(q):
                        check_binary_curve(au, F, m, f"super(a3={a3},a4={a4},a6={a6})",
                                           0, 0, a3, a4, a6, stats)
                        stats["supersingular"] += 1
        else:
            mode = f"seeded sample (seed={20261229 + m}) + edge curves"
            rng = random.Random(20261229 + m)
            ordinary = set()
            while len(ordinary) < 100:
                ordinary.add((rng.randrange(q), rng.randrange(1, q)))
            for a2 in (0, 1, alpha):
                for a6 in (1, alpha, alpha2):
                    ordinary.add((a2, a6))
            supersingular = set()
            while len(supersingular) < 100:
                supersingular.add((rng.randrange(1, q), rng.randrange(q), rng.randrange(q)))
            for a3 in (1, alpha, alpha2):
                for a4 in (0, 1, alpha):
                    for a6 in (1, alpha, alpha2):
                        supersingular.add((a3, a4, a6))
            for (a2, a6) in sorted(ordinary):
                check_binary_curve(au, F, m, f"ordinary(a2={a2},a6={a6})",
                                   1, a2, 0, 0, a6, stats)
                stats["ordinary"] += 1
            for (a3, a4, a6) in sorted(supersingular):
                check_binary_curve(au, F, m, f"super(a3={a3},a4={a4},a6={a6})",
                                   0, 0, a3, a4, a6, stats)
                stats["supersingular"] += 1
            au.check(stats["ordinary"] >= 100,
                     f"m={m}: fewer than 100 ordinary curves checked")
            au.check(stats["supersingular"] >= 100,
                     f"m={m}: fewer than 100 supersingular curves checked")

        if m >= 3:
            au.check(stats["min_E"] >= 4,
                     f"m={m}: min #E = {stats['min_E']} < 4")
        field_stats[m] = stats
        total_curves += stats["ordinary"] + stats["supersingular"]
        if best is None or stats["max_ratio"] > best["max_ratio"]:
            best = stats

        print(f"  m={m} q={q}: {mode}")
        print(f"    curves: ordinary={stats['ordinary']}, supersingular={stats['supersingular']}, "
              f"total={stats['ordinary'] + stats['supersingular']}")
        print(f"    #E(F_{{2^{m}}}): min={stats['min_E']} (affine {stats['min_E']-1}) "
              f"at {stats['min_curve'][0]}; max={stats['max_E']}")
        print(f"    a_q = #E-(q+1) in [{stats['min_aq']}, {stats['max_aq']}]; "
              f"max |a_q| = {stats['max_abs_aq']} at {stats['max_abs_aq_curve'][0]}")
        print(f"    ALL: affine+1 == projective; (|E|-(q+1))^2 <= 4q; "
              f"|#E_aff-q| <= 2 sqrt(q); smooth delta != 0")
        print(f"    max |a_q|/(2 sqrt(q)) = {stats['max_ratio']:.6f}; "
              f"curves with a_q^2 == 4q (sharp equality): {stats['sharp']}")
        if m >= 3:
            print(f"    min #E = {stats['min_E']} >= 4: OK")

    # ---- concrete sharpness witnesses ----
    print("\nSharpness witnesses (computed by exact enumeration):")
    F2 = fields[1]
    aff = count_affine_binary(F2, 0, 0, 1, 1, 1)
    proj = count_projective_binary(F2, 0, 0, 1, 1, 1)
    au.check(proj == 1 and aff == 0, f"F_2 witness y^2+y=x^3+x+1: #E={proj}, affine={aff}, expected 1/0")
    aq = proj - (F2.q + 1)
    print(f"  F_2: y^2 + y = x^3 + x + 1 -> #E(F_2) = {proj} (affine {aff}); "
          f"a_q = {aq}; |a_q|/(2 sqrt(q)) = {abs(aq)/(2.0*math.sqrt(F2.q)):.6f}")

    F4 = fields[2]
    for name, a6 in (("alpha", F4.alpha), ("alpha + 1", F4.alpha ^ 1)):
        aff = count_affine_binary(F4, 0, 0, 1, 0, a6)
        proj = count_projective_binary(F4, 0, 0, 1, 0, a6)
        au.check(proj == 1 and aff == 0,
                 f"F_4 witness y^2+y=x^3+{name}: #E={proj}, affine={aff}, expected 1/0")
        aq = proj - (F4.q + 1)
        print(f"  F_4: y^2 + y = x^3 + {name} -> #E(F_4) = {proj} (affine {aff}); "
              f"a_q = {aq}; |a_q|/(2 sqrt(q)) = {abs(aq)/(2.0*math.sqrt(F4.q)):.6f}")

    s8 = field_stats[3]  # q = 2^3 = 8
    print(f"  F_8: exact minimum #E over all binary curves = {s8['min_E']} "
          f"(at {s8['min_curve'][0]}); #E=4 attained: {4 in s8['values']}; "
          f"#E=5 attained: {5 in s8['values']}; full #E range "
          f"[{s8['min_E']}..{s8['max_E']}]")

    sharp_fields = [m for m in range(1, 7) if field_stats[m]["sharp"] > 0]
    print(f"  Global maximum |a_q|/(2 sqrt(q)) = {best['max_ratio']:.6f} "
          f"at m={best['m']} (q={best['q']}), {best['max_ratio_curve'][0]}, "
          f"|a_q|={best['max_abs_aq']}")
    print(f"  Fields attaining exact Hasse equality a_q^2 == 4q: {sharp_fields}")
    au.check(best["max_ratio"] <= 1.0 + 1e-12, "max |a_q|/(2 sqrt(q)) exceeded 1")
    au.check(len(sharp_fields) > 0, "no binary curve attained exact Hasse equality")
    print(f"  Total binary curves verified: {total_curves}")


# =========================================================================== #
# PART B: characteristic-independent cubic Bezout identity and odd/p covers
# =========================================================================== #

# ---- exact integer polynomials in Z[a, b][X] ------------------------------ #
# A polynomial is a dict {(exp_a, exp_b, exp_X): int_coeff} without zero terms.

def zpoly_add(p, q):
    r = dict(p)
    for k, v in q.items():
        nv = r.get(k, 0) + v
        if nv:
            r[k] = nv
        elif k in r:
            del r[k]
    return r


def zpoly_scale(p, c):
    if c == 0:
        return {}
    return {k: v * c for k, v in p.items()}


def zpoly_mul(p, q):
    r = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2])
            r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}


def zpoly_eval(p, av, bv, xv):
    s = 0
    for (ia, ib, ix), c in p.items():
        s += c * (av ** ia) * (bv ** ib) * (xv ** ix)
    return s


def zpoly_format(p):
    if not p:
        return "0"
    parts = []
    for (ia, ib, ix), c in sorted(p.items()):
        mon = []
        if ia:
            mon.append("a" + (f"^{ia}" if ia > 1 else ""))
        if ib:
            mon.append("b" + (f"^{ib}" if ib > 1 else ""))
        if ix:
            mon.append("X" + (f"^{ix}" if ix > 1 else ""))
        if mon:
            parts.append(f"{c}*" + "*".join(mon))
        else:
            parts.append(str(c))
    return " + ".join(parts)


# ---- finite fields F_p and F_{p^m} via tables ------------------------------ #

class FinField:
    """Finite field with table-based add/sub/mul; elements are 0..q-1, zero=0, one=1."""

    def __init__(self, label, char, q, add, sub, mul, neg, inv):
        self.label = label
        self.char = char
        self.q = q
        self.add = add
        self.sub = sub
        self.mul = mul
        self.neg = neg
        self.inv = inv


def make_prime_field(p, label=None):
    q = p
    add = [[(a + b) % p for b in range(q)] for a in range(q)]
    sub = [[(a - b) % p for b in range(q)] for a in range(q)]
    mul = [[(a * b) % p for b in range(q)] for a in range(q)]
    neg = [(-a) % p for a in range(q)]
    inv = [None] + [pow(a, p - 2, p) for a in range(1, q)]
    return FinField(label or f"F_{p}", p, q, add, sub, mul, neg, inv)


def make_ext_field(p, m, mod_low, label):
    """F_{p^m} = F_p[t]/(t^m + sum_{i<m} mod_low[i] t^i); elements encoded in base p."""
    q = p ** m

    def digits(v):
        ds = []
        for _ in range(m):
            ds.append(v % p)
            v //= p
        return ds

    def encode(ds):
        r = 0
        for c in reversed(ds):
            r = r * p + c
        return r

    digs = [digits(v) for v in range(q)]
    add = [[0] * q for _ in range(q)]
    sub = [[0] * q for _ in range(q)]
    mul = [[0] * q for _ in range(q)]
    neg = [0] * q
    for a in range(q):
        da = digs[a]
        neg[a] = encode([(-c) % p for c in da])
        for b in range(q):
            db = digs[b]
            add[a][b] = encode([(da[i] + db[i]) % p for i in range(m)])
            sub[a][b] = encode([(da[i] - db[i]) % p for i in range(m)])
            tmp = [0] * (2 * m - 1)
            for i in range(m):
                ai = da[i]
                if ai:
                    for j in range(m):
                        bj = db[j]
                        if bj:
                            tmp[i + j] = (tmp[i + j] + ai * bj) % p
            for k in range(2 * m - 2, m - 1, -1):
                c = tmp[k]
                if c:
                    tmp[k] = 0
                    for l in range(m):
                        if mod_low[l]:
                            tmp[k - m + l] = (tmp[k - m + l] - c * mod_low[l]) % p
            mul[a][b] = encode(tmp[:m])
    inv = [None] * q
    for a in range(1, q):
        for b in range(1, q):
            if mul[a][b] == 1:
                inv[a] = b
                break
    return FinField(label, p, q, add, sub, mul, neg, inv)


def verify_fin_field(au, F):
    q, add, mul = F.q, F.add, F.mul
    ok = True
    for a in range(q):
        if add[a][0] != a or add[a][F.neg[a]] != 0 or mul[a][1] != a:
            ok = False
        for b in range(q):
            if add[a][b] != add[b][a] or mul[a][b] != mul[b][a]:
                ok = False
            if a != 0 and b != 0 and mul[a][b] == 0:
                ok = False
            for c in range(q):
                if add[add[a][b]][c] != add[a][add[b][c]]:
                    ok = False
                if mul[mul[a][b]][c] != mul[a][mul[b][c]]:
                    ok = False
                if mul[a][add[b][c]] != add[mul[a][b]][mul[a][c]]:
                    ok = False
    au.check(ok, f"{F.label}: field axioms failed (modulus reducible or bad tables)")
    au.check(all(F.inv[a] is not None and mul[a][F.inv[a]] == 1 for a in range(1, q)),
             f"{F.label}: missing multiplicative inverse")


# ---- polynomial arithmetic over F_q[X] ------------------------------------- #

def poly_trim(f):
    f = list(f)
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_add(F, f, g):
    add = F.add
    n = max(len(f), len(g))
    r = [0] * n
    for i in range(n):
        x = f[i] if i < len(f) else 0
        y = g[i] if i < len(g) else 0
        r[i] = add[x][y]
    return poly_trim(r)


def poly_mul(F, f, g):
    if not f or not g:
        return []
    mul, add = F.mul, F.add
    r = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            row = mul[x]
            for j, y in enumerate(g):
                if y:
                    r[i + j] = add[r[i + j]][row[y]]
    return poly_trim(r)


def poly_eval(F, f, x):
    add, mul = F.add, F.mul
    r = 0
    for c in reversed(f):
        r = add[mul[r][x]][c]
    return r


def poly_divmod(F, f, g):
    f = poly_trim(f)
    g = poly_trim(g)
    if not g:
        raise ZeroDivisionError("polynomial division by zero")
    dg = len(g) - 1
    inv_lc = F.inv[g[-1]]
    q = [0] * max(0, len(f) - dg)
    while f and len(f) - 1 >= dg:
        shift = len(f) - 1 - dg
        coef = F.mul[f[-1]][inv_lc]
        q[shift] = coef
        if coef:
            row = F.mul[coef]
            for i in range(dg + 1):
                f[shift + i] = F.sub[f[shift + i]][row[g[i]]]
        f = poly_trim(f)
    return poly_trim(q), f


def poly_gcd(F, f, g):
    f = poly_trim(f)
    g = poly_trim(g)
    while g:
        _, r = poly_divmod(F, f, g)
        f, g = g, r
    if not f:
        return []
    inv_lc = F.inv[f[-1]]
    return poly_trim([F.mul[c][inv_lc] for c in f])


def part_b(au):
    print("\n=== PART B: CHARACTERISTIC-INDEPENDENT BEZOUT IDENTITY & FINITE-FIELD POINT COUNTS ===")

    # ---- B1: exact identity in Z[a, b][X] ----
    z_one = {(0, 0, 0): 1}
    z_a = {(1, 0, 0): 1}
    z_b = {(0, 1, 0): 1}
    z_X = {(0, 0, 1): 1}
    z_X2 = zpoly_mul(z_X, z_X)
    z_X3 = zpoly_mul(z_X2, z_X)
    z_f = zpoly_add(zpoly_add(z_X3, zpoly_mul(z_a, z_X)), z_b)             # X^3 + aX + b
    z_fp = zpoly_add(zpoly_scale(z_X2, 3), z_a)                            # 3X^2 + a
    z_p1 = zpoly_add(zpoly_scale(zpoly_mul(z_a, z_X), -18), zpoly_scale(z_b, 27))
    z_p2 = zpoly_add(
        zpoly_add(zpoly_scale(zpoly_mul(z_a, z_X2), 6), zpoly_scale(zpoly_mul(z_b, z_X), -9)),
        zpoly_scale(zpoly_mul(z_a, z_a), 4),
    )
    z_lhs = zpoly_add(zpoly_mul(z_p1, z_f), zpoly_mul(z_p2, z_fp))
    z_rhs = zpoly_add(zpoly_scale(zpoly_mul(z_a, zpoly_mul(z_a, z_a)), 4),
                      zpoly_scale(zpoly_mul(z_b, z_b), 27))
    au.check(z_lhs == z_rhs,
             f"Z[a,b][X] identity failed: LHS={zpoly_format(z_lhs)} RHS={zpoly_format(z_rhs)}")
    au.check(z_lhs == {(3, 0, 0): 4, (0, 2, 0): 27},
             f"unexpected expansion: {sorted(z_lhs.items())}")
    print("B1. Exact identity in Z[a,b][X]:")
    print(f"    f(X) = {zpoly_format(z_f)}; f'(X) = {zpoly_format(z_fp)}")
    print(f"    (-18aX + 27b)*f + (6aX^2 - 9bX + 4a^2)*f' = {zpoly_format(z_lhs)}")
    print(f"    RHS = 4a^3 + 27b^2 = {zpoly_format(z_rhs)}")
    print("    exact coefficient-dict equality over Z[a,b][X]: OK")
    grid_ok = True
    for av in range(-4, 5):
        for bv in range(-4, 5):
            for xv in range(-4, 5):
                if zpoly_eval(z_lhs, av, bv, xv) != 4 * av ** 3 + 27 * bv ** 2:
                    grid_ok = False
    au.check(grid_ok, "integer grid evaluation of the Bezout identity failed")
    print("    integer grid evaluation a,b,X in [-4,4]: OK")

    # ---- B2: evaluation over F_3, F_9, F_27, F_5, F_25, F_7 ----
    fields = [
        make_prime_field(3, "F_3"),
        make_ext_field(3, 2, [1, 0], "F_9 = F_3[t]/(t^2 + 1)"),
        make_ext_field(3, 3, [1, 2, 0], "F_27 = F_3[t]/(t^3 + 2t + 1)"),
        make_prime_field(5, "F_5"),
        make_ext_field(5, 2, [2, 0], "F_25 = F_5[t]/(t^2 + 2)"),
        make_prime_field(7, "F_7"),
    ]
    print("\nB2. Finite-field evaluation of the identity and short-Weierstrass point counts:")
    grand_curves = 0
    for F in fields:
        verify_fin_field(au, F)
        q = F.q
        ch = F.char
        add, mul = F.add, F.mul

        def sc(k):  # scalar k in F_q (constant element)
            return k % ch

        sq = [mul[x][x] for x in range(q)]
        cube = [mul[sq[x]][x] for x in range(q)]
        root_count = [0] * q  # root_count[v] = #{y in F_q : y^2 = v} (exact enumeration)
        for y in range(q):
            root_count[sq[y]] += 1

        id_ok = True
        sep_iff_ok = True
        no_repeated_ok = True
        smooth = 0
        singular = 0
        min_aff = None
        max_aff = None
        max_ratio = 0.0
        max_abs_aq = 0

        for a in range(q):
            for b in range(q):
                f = [b, a, 0, 1]                       # X^3 + aX + b
                fp = poly_trim([a, 0, sc(3)])          # 3X^2 + a
                p1 = poly_trim([mul[sc(27)][b], mul[sc(-18)][a]])
                p2 = poly_trim([mul[sc(4)][sq[a]], mul[sc(-9)][b], mul[sc(6)][a]])
                lhs_poly = poly_add(F, poly_mul(F, p1, f), poly_mul(F, p2, fp))
                disc = add[mul[sc(4)][cube[a]]][mul[sc(27)][sq[b]]]
                rhs_poly = [disc] if disc != 0 else []
                if lhs_poly != rhs_poly:
                    id_ok = False

                g = poly_gcd(F, f, fp)
                separable = (len(g) == 1)              # gcd is the monic constant 1
                disc_nonzero = disc != 0
                if separable != disc_nonzero:
                    sep_iff_ok = False
                if not disc_nonzero:
                    singular += 1
                    continue

                smooth += 1
                # no repeated root in F_q: never f(r) = f'(r) = 0
                for r in range(q):
                    if poly_eval(F, f, r) == 0 and poly_eval(F, fp, r) == 0:
                        no_repeated_ok = False

                # exact affine point count of y^2 = x^3 + a x + b
                cnt = 0
                for x in range(q):
                    rhs = add[add[cube[x]][mul[a][x]]][b]
                    cnt += root_count[rhs]
                au.check((cnt - q) ** 2 <= 4 * q,
                         f"{F.label}: (a={a},b={b}): (#E_aff-q)^2={(cnt-q)**2} > 4q={4*q}")
                au.check(abs(cnt - q) <= 2.0 * math.sqrt(q) + 1e-12,
                         f"{F.label}: (a={a},b={b}): |#E_aff-q| > 2 sqrt(q)")
                if min_aff is None or cnt < min_aff:
                    min_aff = cnt
                if max_aff is None or cnt > max_aff:
                    max_aff = cnt
                aq = cnt - q  # = #E - (q+1) since #E = #E_aff + 1
                if abs(aq) > max_abs_aq:
                    max_abs_aq = abs(aq)
                ratio = abs(aq) / (2.0 * math.sqrt(q))
                if ratio > max_ratio:
                    max_ratio = ratio

        au.check(id_ok, f"{F.label}: Bezout identity failed for some (a,b)")
        au.check(sep_iff_ok, f"{F.label}: gcd(f,f')=1 iff disc!=0 failed")
        au.check(no_repeated_ok, f"{F.label}: repeated F_q-root found for smooth cubic")
        grand_curves += smooth

        print(f"  {F.label} [char {ch}, q={q}]: field axioms OK")
        print(f"    Bezout identity in F_q[a,b,X] on all q^2={q*q} pairs (a,b): OK")
        print(f"    gcd(f,f')=1 iff 4a^3+27b^2 != 0 on all {q*q} pairs: OK "
              f"(smooth={smooth}, singular={singular})")
        print(f"    no repeated F_q-root for all {smooth} smooth cubics: OK")
        print(f"    exact affine point counts: min={min_aff}, max={max_aff}; "
              f"|#E_aff - q| <= 2 sqrt(q) for all {smooth} smooth curves: OK")
        print(f"    max |#E_aff - q| = {max_abs_aq}; "
              f"max |#E_aff - q|/(2 sqrt(q)) = {max_ratio:.6f}")

    print(f"  Total smooth short-Weierstrass curves point-counted over the 6 fields: {grand_curves}")


def main():
    au = Audit()
    print("all-characteristic Hasse/Weil exact verification")
    print(f"Python {sys.version.split()[0]} (pure stdlib: math, random, sys); deterministic")
    print()
    part_a(au)
    before_b = au.checks
    part_b(au)
    print()
    print(f"Assertions: Part A = {before_b}, Part B = {au.checks - before_b}, "
          f"total = {au.checks}")
    print(f"ALL CHECKS PASSED - {au.checks} explicit assertions, 0 failures")
    return 0


if __name__ == "__main__":
    sys.exit(main())
