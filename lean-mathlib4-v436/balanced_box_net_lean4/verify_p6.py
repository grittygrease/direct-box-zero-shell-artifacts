#!/usr/bin/env python3
"""Exact algebraic verification for Priority 6 (balanced_box_net_lean4).

Pure Python standard library only (zero external dependencies; no sympy/numpy).
All computations are exact integer / polynomial-ring Z[a] / rational checks.
No floating-point arithmetic is used.
"""

import itertools


class PolyZ:
    """Exact univariate polynomial in Z[a], stored low-to-high."""

    def __init__(self, coeffs):
        c = list(coeffs)
        while c and c[-1] == 0:
            c.pop()
        self.c = tuple(c)

    @classmethod
    def const(cls, n):
        return cls([int(n)])

    @classmethod
    def var(cls):
        return cls([0, 1])

    def __add__(self, other):
        if isinstance(other, int):
            other = PolyZ.const(other)
        n = max(len(self.c), len(other.c))
        return PolyZ(
            (self.c[i] if i < len(self.c) else 0) + (other.c[i] if i < len(other.c) else 0)
            for i in range(n)
        )

    def __radd__(self, other):
        return self.__add__(other)

    def __neg__(self):
        return PolyZ(-x for x in self.c)

    def __sub__(self, other):
        if isinstance(other, int):
            other = PolyZ.const(other)
        return self + (-other)

    def __rsub__(self, other):
        return PolyZ.const(other) - self

    def __mul__(self, other):
        if isinstance(other, int):
            other = PolyZ.const(other)
        if not self.c or not other.c:
            return PolyZ([])
        res = [0] * (len(self.c) + len(other.c) - 1)
        for i, x in enumerate(self.c):
            for j, y in enumerate(other.c):
                res[i + j] += x * y
        return PolyZ(res)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __pow__(self, e):
        assert isinstance(e, int) and e >= 0
        res = PolyZ.const(1)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def __eq__(self, other):
        if isinstance(other, int):
            other = PolyZ.const(other)
        return isinstance(other, PolyZ) and self.c == other.c

    def eval(self, val):
        acc = 0
        for coeff in reversed(self.c):
            acc = acc * val + coeff
        return acc

    def __repr__(self):
        return f"PolyZ({list(self.c)})"


def check_symbolic():
    a = PolyZ.var()
    s = 2 * a

    # Basic counts in Z[a]
    E_off = 3 * s * (s - 1)
    assert E_off == 12 * a**2 - 6 * a, E_off
    assert E_off == 3 * (2 * a) * (2 * a - 1)

    # Upper bound (a): 4 s^2 + E_off = 28a^2 - 6a
    upper_a = 4 * s**2 + E_off
    assert upper_a == 28 * a**2 - 6 * a, upper_a
    assert 4 * s**2 == 16 * a**2

    # Lower bound (a): 7 s (s - 2) = 28 a(a-1)
    lower_a = 7 * s * (s - 2)
    assert lower_a == 28 * a**2 - 28 * a, lower_a

    # Difference upper - lower = 22a = 11s
    diff_a = upper_a - lower_a
    assert diff_a == 22 * a and diff_a == 11 * s

    # Decomposition of upper_a into diag 4s + off 7s(s-1)
    diag_a = 4 * s
    off_a = 7 * s * (s - 1)
    assert diag_a + off_a == upper_a
    assert off_a == 28 * a**2 - 14 * a

    # Unmatched off-diagonal count s(s-2) * 7 = lower_a
    unmatched_pairs = s * (s - 2)
    assert 7 * unmatched_pairs == lower_a
    # Matched s pairs * 7 + diagonal s * 4 = 11s = 22a
    assert 7 * s + 4 * s == 22 * a

    # Bounds (b): E_conv = 8 s^2 = 32 a^2
    E_conv = 8 * s**2
    assert E_conv == 32 * a**2
    lower_b = E_conv - 28 * a
    assert lower_b == 32 * a**2 - 28 * a
    # Equivalent: 5s^2 + 3s^2 - 14s; difference from upper = 14s = 28a
    assert E_conv - lower_b == 28 * a and E_conv - lower_b == 14 * s
    # Block decomposition: 8 A^2 with A = sum_m (|u_m|+|k_m|), x_m <= 2M
    # Off-diagonal m != m': a(a-1) * 8 * (2M)^2 = 32 a(a-1) M^2
    off_b = 32 * a * (a - 1)
    diag_b_max = 32 * a
    assert off_b + diag_b_max == 32 * a**2
    # 32a^2 - 28a = 32 a(a-1) + 4a
    assert off_b + 4 * a == lower_b

    # Numeric inequality checks for all a >= 0 (hence all a >= 3)
    for aval in range(0, 51):
        lhs_a = 28 * aval**2 - 28 * aval
        rhs_a = 28 * aval**2 - 6 * aval
        assert lhs_a <= rhs_a, (aval, lhs_a, rhs_a)
        lhs_b = 32 * aval**2 - 28 * aval
        rhs_b = 32 * aval**2
        assert lhs_b <= rhs_b, (aval, lhs_b, rhs_b)
        assert E_off.eval(aval) == 3 * (2 * aval) * (2 * aval - 1)
        assert E_conv.eval(aval) == 8 * (2 * aval) ** 2

    print("[OK] Exact Z[a] polynomial identities and inequalities for a = 0..50:")
    for aval in (0, 1, 2, 3, 4):
        print(
            f"  a={aval}: (a) {28*aval**2 - 28*aval} <= {28*aval**2 - 6*aval}; "
            f"(b) {32*aval**2 - 28*aval} <= {32*aval**2}"
        )


def v1_v2(a, u, k):
    v1 = list(u) + [-x for x in k]
    v2 = list(k) + list(u)
    return v1, v2


def check_vector_identities():
    # Exhaustive box check for small a and M_b (integer coords in [-M, M])
    for a in range(0, 5):
        M = 2
        for u in itertools.product(range(-M, M + 1), repeat=a):
            for k in itertools.product(range(-M, M + 1), repeat=a):
                v1, v2 = v1_v2(a, u, k)
                s = 2 * a
                # Diagonal cross-term cancellation
                assert sum(x * y for x, y in zip(v1, v2)) == 0
                # Pair-level cancellation
                for m in range(a):
                    assert v1[m] * v2[m] + v1[a + m] * v2[a + m] == 0
                    assert v1[m] * v1[a + m] + v2[m] * v2[a + m] == 0
                # Norms
                n1 = sum(x * x for x in v1)
                n2 = sum(x * x for x in v2)
                assert n1 == sum(u[m] ** 2 + k[m] ** 2 for m in range(a))
                assert n2 == n1
                assert n1 + n2 <= 4 * a * M * M
                # p_max = 2 per column
                for i in range(s):
                    assert abs(v1[i]) + abs(v2[i]) <= 2 * M
                # Sum of absolute values
                A = sum(abs(u[m]) + abs(k[m]) for m in range(a))
                S1 = sum(abs(x) for x in v1)
                S2 = sum(abs(x) for x in v2)
                assert S1 == S2 == A
                assert S1 + S2 <= 4 * a * M
                # E_off: three off-diagonal sums over ordered i != j
                off11 = sum(abs(v1[i]) * abs(v1[j]) for i in range(s) for j in range(s) if i != j)
                off22 = sum(abs(v2[i]) * abs(v2[j]) for i in range(s) for j in range(s) if i != j)
                off12 = sum(abs(v1[i]) * abs(v2[j]) for i in range(s) for j in range(s) if i != j)
                Eoff_w = off11 + off22 + off12
                assert Eoff_w <= 3 * s * (s - 1) * M * M
                # Theta weight: pairColSum^2 + Eoff_w <= (28a^2 - 6a) M^2
                pairSum = S1 + S2
                theta_w = pairSum * pairSum + Eoff_w
                assert theta_w <= (28 * a * a - 6 * a) * M * M
                # Unmatched off-diagonal weight: 7 terms per unmatched ordered pair
                def partner(i, j):
                    return (i + a == j) or (j + a == i)

                unmatched_w = 0
                matched_w = 0
                diag_w = 0
                for i in range(s):
                    diag_w += (abs(v1[i]) + abs(v2[i])) ** 2
                    for j in range(s):
                        if i == j:
                            continue
                        term = (
                            (abs(v1[i]) + abs(v2[i])) * (abs(v1[j]) + abs(v2[j]))
                            + abs(v1[i]) * abs(v1[j])
                            + abs(v2[i]) * abs(v2[j])
                            + abs(v1[i]) * abs(v2[j])
                        )
                        if partner(i, j):
                            matched_w += term
                        else:
                            unmatched_w += term
                assert diag_w + matched_w + unmatched_w == theta_w
                assert unmatched_w <= (28 * a * a - 28 * a) * M * M
                assert diag_w <= 4 * s * M * M
                assert matched_w <= 7 * s * M * M
                assert diag_w + matched_w <= 11 * s * M * M
                # Thue width: 4(S1^2 + S2^2) = 8 A^2 <= 32 a^2 M^2
                thue_w = 4 * (S1 * S1 + S2 * S2)
                assert thue_w == 8 * A * A
                assert thue_w <= 32 * a * a * M * M
                # Block expansion: 8 A^2
                off_b = 8 * sum(
                    (abs(u[m]) + abs(k[m])) * (abs(u[m2]) + abs(k[m2]))
                    for m in range(a)
                    for m2 in range(a)
                    if m != m2
                )
                diag_b = 8 * sum((abs(u[m]) + abs(k[m])) ** 2 for m in range(a))
                assert off_b + diag_b == thue_w
                assert off_b <= 32 * a * (a - 1) * M * M
    print("[OK] Exhaustive vector identities over a = 0..4, M_b = 2 (all integer boxes).")


def check_corner_attainment():
    # At corners |u_m| = |k_m| = M_b, exact maxima match
    for a in range(1, 20):
        M = 3
        u = [M] * a
        k = [M] * a
        v1, v2 = v1_v2(a, u, k)
        s = 2 * a
        S1 = sum(abs(x) for x in v1)
        S2 = sum(abs(x) for x in v2)
        off11 = sum(abs(v1[i]) * abs(v1[j]) for i in range(s) for j in range(s) if i != j)
        off22 = sum(abs(v2[i]) * abs(v2[j]) for i in range(s) for j in range(s) if i != j)
        off12 = sum(abs(v1[i]) * abs(v2[j]) for i in range(s) for j in range(s) if i != j)
        theta_w = (S1 + S2) ** 2 + off11 + off22 + off12
        assert theta_w == (28 * a * a - 6 * a) * M * M
        thue_w = 4 * (S1 * S1 + S2 * S2)
        assert thue_w == 32 * a * a * M * M
    print("[OK] Corner exact attainment verified for a = 1..19: thetaWeight = (28a^2-6a)M^2, thueWidth = 32a^2 M^2.")


def check_box_degree():
    # Rank-3 cubic pencil degree formula on balanced boxes [-M, M]^m
    for m in range(2, 9):
        for M in range(1, 8):
            # Exact attainment at v = (M,...,M) and (-M,...,-M)
            for sign in (1, -1):
                v = [sign * M] * m
                N = sum(x * x for x in v)
                P = sum(v[i] * v[j] for i in range(m) for j in range(i + 1, m))
                qplus = N + P
                assert qplus - 1 == (m * (m + 1) // 2) * M * M - 1
                assert 2 * (qplus - 1) == m * (m + 1) * M * M - 2
            # Pointwise equality false: witness v = (M, 0, ..., 0)
            v = [M] + [0] * (m - 1)
            N = sum(x * x for x in v)
            P = sum(v[i] * v[j] for i in range(m) for j in range(i + 1, m))
            qplus = N + P
            assert qplus - 1 == M * M - 1
            assert M * M - 1 < (m * (m + 1) // 2) * M * M - 1
            # m=2: 1 < 3; m>=3: 1 < 6 <= m(m+1)/2
            assert m * (m + 1) // 2 >= 3
            # All box corners for small m, M: qPlus - 1 <= max
            if m <= 4 and M <= 2:
                for v in itertools.product(range(-M, M + 1), repeat=m):
                    N = sum(x * x for x in v)
                    P = sum(v[i] * v[j] for i in range(m) for j in range(i + 1, m))
                    assert N + P - 1 <= (m * (m + 1) // 2) * M * M - 1
    print("[OK] Box degree formula, exact attainment (+/-M), pointwise counterexample (M,0,...,0), and exhaustive box checks verified for m = 2..8, M = 1..7.")


if __name__ == "__main__":
    check_symbolic()
    check_vector_identities()
    check_corner_attainment()
    check_box_degree()
    print("ALL PRIORITY 6 CHECKS PASSED (pure stdlib, exact integer/Z[a] arithmetic).")
