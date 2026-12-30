#!/usr/bin/env python3
"""Pure-stdlib exact numerical cross-check for the voronoi_halving_6s specification.

Checks on deterministic random integer lattices G = B^T B (s = 2,3,4,5):
  * explicit D2 (coeff=16 box bound M) is strictly positive definite (exact LDL),
  * D2 eliminates non-antipodal ties on a covering box,
  * |U_3(G_eps)| = 3^s (unique representative per mod-3 coset),
  * L2(G_eps) has one antipodal pair per nonzero mod-2 coset,
  * U_4(G) subset L2(G_eps) + 2 U_3(G_eps) with <v1,v2>_{G_eps} <= 0,
  * L2 + 2 U_3 subset U_8,
  * box bound derived from G covers all U_8 representatives and v1 +- 2 v2.
All arithmetic is exact (int / fractions.Fraction); no external dependencies.
"""
import itertools, random, math, sys, time
from fractions import Fraction

def transpose(A):
    return [list(row) for row in zip(*A)]

def matmul(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]

def qform(G, x):
    s = len(x)
    return sum(x[i] * sum(G[i][j] * x[j] for j in range(s)) for i in range(s))

def inner(G, x, y):
    s = len(x)
    return sum(x[i] * sum(G[i][j] * y[j] for j in range(s)) for i in range(s))

def build_idx(s):
    d, cnt = {}, 0
    for i in range(s):
        for j in range(i, s):
            d[(i, j)] = cnt; d[(j, i)] = cnt; cnt += 1
    return d, s * (s + 1) // 2

def build_D2(s, M):
    idxd, N = build_idx(s)
    W = 4 * M * M + 1
    K = 2 * s * (W ** (N + 1))
    D = [[0] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            D[i][j] = (K + 2 * (W ** idxd[(i, i)])) if i == j else W ** idxd[(i, j)]
    return D

def mat_inv_frac(A):
    s = len(A)
    M = [[Fraction(A[i][j]) for j in range(s)] +
         [Fraction(1 if i == j else 0) for j in range(s)] for i in range(s)]
    for col in range(s):
        piv = next(r for r in range(col, s) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(s):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    return [row[s:] for row in M]

def ldl(G):
    s = len(G)
    L = [[Fraction(1 if i == j else 0) for j in range(s)] for i in range(s)]
    D = [Fraction(0)] * s
    for j in range(s):
        d = Fraction(G[j][j]) - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if d <= 0:
            raise ValueError("not positive definite")
        D[j] = d
        for i in range(j + 1, s):
            L[i][j] = (Fraction(G[i][j]) -
                       sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / d
    return L, D

def floor_frac(f):
    return f.numerator // f.denominator

def ceil_frac(f):
    return -((-f.numerator) // f.denominator)

def floor_sqrt_frac(f):
    assert f >= 0
    return math.isqrt(f.numerator // f.denominator)

def lex_less(a, b):
    return a[0] < b[0] or (a[0] == b[0] and a[1] < b[1])

def lex_leq(a, b):
    return a[0] < b[0] or (a[0] == b[0] and a[1] <= b[1])

def coset_min_exact(G, D, s, m, c, L, DD):
    z = [round(-c[i] / m) for i in range(s)]
    x0 = tuple(c[i] + m * z[i] for i in range(s))
    best = (Fraction(qform(G, x0)), qform(D, x0))
    best_vecs = [x0]
    xcur = [0] * s

    def rec(j, partial):
        nonlocal best, best_vecs
        if j < 0:
            if partial > best[0]:
                return
            xt = tuple(xcur)
            val = (partial, qform(D, xt))
            if lex_less(val, best):
                best, best_vecs = val, [xt]
            elif val == best:
                best_vecs.append(xt)
            return
        shift = sum(L[i][j] * xcur[i] for i in range(j + 1, s))
        rem = best[0] - partial
        if rem < 0:
            return
        B = floor_sqrt_frac(rem / DD[j]) + 1
        lo = ceil_frac(Fraction(-B) - c[j] - shift)
        hi = floor_frac(Fraction(B) - c[j] - shift)
        zmin = ceil_frac(Fraction(lo, m))
        zmax = floor_frac(Fraction(hi, m))
        for zz in range(zmin, zmax + 1):
            xj = c[j] + m * zz
            u = Fraction(xj) + shift
            npart = partial + DD[j] * u * u
            if npart <= best[0]:
                xcur[j] = xj
                rec(j - 1, npart)

    rec(s - 1, Fraction(0))
    return best, sorted(set(best_vecs))

def all_coset_minima(G, D, s, m, L, DD):
    return {c: coset_min_exact(G, D, s, m, c, L, DD)
            for c in itertools.product(range(m), repeat=s)}

def canon(ms):
    return min(tuple(sign * t for t in x) for x in ms for sign in (1, -1))

def box_bound_from_G(G, coeff=16):
    s = len(G)
    Ginv = mat_inv_frac(G)
    S = sum(abs(Fraction(G[i][j])) for i in range(s) for j in range(s))
    Dmax = max(Ginv[i][i] for i in range(s))
    return ceil_frac(coeff * (S * Dmax + 1)), S, Dmax

def test_dim(s, seeds, maxB=1, check_u8=True):
    rng = random.Random(9000 + s)
    for trial in range(seeds):
        while True:
            B = [[rng.randint(-maxB, maxB) for _ in range(s)] for _ in range(s)]
            for i in range(s):
                B[i][i] += rng.choice([1, 2])
            G = matmul(transpose(B), B)
            try:
                L, DD = ldl(G); mat_inv_frac(G); break
            except (ValueError, StopIteration):
                continue
        M_expl, S, Dmax = box_bound_from_G(G, 16)
        R_est = int(math.ceil(4 * math.sqrt(float(S * Dmax)))) + 2
        M_D = max(R_est, 8)
        D = build_D2(s, M_D)
        L, DD = ldl(G)
        # Exact positive-definiteness of D2 over Q via LDL (D2 entries integral)
        ldl(D)
        m2 = all_coset_minima(G, D, s, 2, L, DD)
        m3 = all_coset_minima(G, D, s, 3, L, DD)
        m4 = all_coset_minima(G, D, s, 4, L, DD)
        all_vecs = [x for md in (m2, m3, m4) for (val, ms) in md.values() for x in ms]
        assert max(max(abs(t) for t in x) for x in all_vecs) <= M_expl
        # U3 uniqueness and cardinality 3^s
        for c, (val, ms) in m3.items():
            assert len(ms) == 1, ("U3 tie", s, trial, c, ms)
        U3 = {ms[0] for (val, ms) in m3.values()}
        assert len(U3) == 3 ** s
        # L2: one antipodal pair per nonzero 2-coset, {0} for zero coset
        for c, (val, ms) in m2.items():
            if c == (0,) * s:
                assert ms == [(0,) * s]
            else:
                assert len(ms) == 2 and ms[0] == tuple(-t for t in ms[1])
        # U4 antipodal structure + halving inclusion + inner product sign
        for c, (val, ms) in m4.items():
            assert len(ms) <= 2
            if len(ms) == 2:
                assert ms[0] == tuple(-t for t in ms[1])
            u = canon(ms)
            for v1 in m2[tuple(t % 2 for t in c)][1]:
                diff = tuple(u[i] - v1[i] for i in range(s))
                assert all(t % 2 == 0 for t in diff)
                v2 = tuple(t // 2 for t in diff)
                assert v2 in U3, ("halving failed", s, trial, u, v1, v2)
                ip = (inner(G, v1, v2), inner(D, v1, v2))
                assert lex_leq(ip, (0, 0)), ("inner product positive", s, trial, u, v1, v2, ip)
        if check_u8:
            m8 = all_coset_minima(G, D, s, 8, L, DD)
            for c, (val, ms) in m8.items():
                assert len(ms) <= 2
                if len(ms) == 2:
                    assert ms[0] == tuple(-t for t in ms[1])
            assert max(max(abs(t) for t in x) for (val, ms) in m8.values() for x in ms) <= M_expl
            for (val, ms) in m2.values():
                for v1 in ms:
                    for v2 in U3:
                        for sgn in (1, -1):
                            w = tuple(v1[i] + sgn * 2 * v2[i] for i in range(s))
                            c = tuple(t % 8 for t in w)
                            assert (qform(G, w), qform(D, w)) == m8[c][0], ("L2+2U3 not in U8", s, trial)
                            assert max(abs(t) for t in w) <= M_expl
    return True

def main():
    t0 = time.time()
    test_dim(2, seeds=5, maxB=2, check_u8=True)
    print("s=2: PASS (5 trials, exact)")
    test_dim(3, seeds=3, maxB=1, check_u8=True)
    print("s=3: PASS (3 trials, exact)")
    test_dim(4, seeds=1, maxB=1, check_u8=True)
    print("s=4: PASS (1 trial, exact)")
    test_dim(5, seeds=1, maxB=1, check_u8=True)
    print("s=5: PASS (1 trial, exact)")
    print(f"ALL EXACT NUMERICAL CHECKS PASSED ({time.time()-t0:.1f}s)")

if __name__ == "__main__":
    main()
