#!/usr/bin/env python3
"""Deterministic high-precision checks for Lean 4 Archive v9 (mp.dps = 60)."""
import math
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 60

r16 = Fraction(6987, 10000)**16 / (1 - Fraction(6987, 10000)**16)
assert Fraction(32, 10000) < r16 < Fraction(324, 100000)
print(f"S16_BANASZCZYK_RATIO_OK exact={float(r16):.12f}")

lam1 = mp.sqrt(3) / 2
J_exact = int(mp.ceil(mp.log(512 * mp.log(2) / (mp.pi * lam1), 2))) + 1
assert J_exact == 9
assert 9 * (16 + 4) + 16 + 9 + 32 == 237 and 9 * (40 + 4) + 40 + 9 + 32 == 477
print(f"CORRECTED_J_EJ_OK J={J_exact} E_J(16)=237 E_J(40)=477")

u0, u1 = Fraction(1), Fraction(43, 40)
pasted = (u1**2 + u0**2 - 1) / (2 * u0 * u1)
true_b = 1 - Fraction(1) / (2 * u1**2)
assert pasted == Fraction(43, 80) and true_b == Fraction(1049, 1849)
assert true_b - pasted > Fraction(29, 1000)
print(f"SHELL0_K8_REFUTATION_OK pasted={float(pasted):.6f} true={float(true_b):.6f}")

def det_int(M):
    return int(round(mp.det(mp.matrix(M))))
for K in range(2, 9):
    a = [1 if (n == 0 or n == K) else 0 for n in range(2 * K + 4)]
    for m in range(1, K):
        assert det_int([[a[1 + i + j] for j in range(m)] for i in range(m)]) == 0
    assert det_int([[a[1 + i + j] for j in range(K)] for i in range(K)]) == (-1)**(K * (K - 1) // 2)
    assert det_int([[a[1 + i + j] for j in range(K + 1)] for i in range(K + 1)]) == 0
    assert det_int([[a[i + j] for j in range(1)] for i in range(1)]) == 1
    for m in range(2, K):
        assert det_int([[a[i + j] for j in range(m)] for i in range(m)]) == 0
    assert det_int([[a[i + j] for j in range(K)] for i in range(K)]) == (-1)**((K - 1) * (K - 2) // 2)
    assert det_int([[a[i + j] for j in range(K + 1)] for i in range(K + 1)]) == (-1)**((K + 1) * K // 2)
    assert det_int([[a[i + j] for j in range(K + 2)] for i in range(K + 2)]) == 0
print("PROP31_COMPLETE_OK")

g = [1, 3, -2, 5, 7, -11, 13, 17, 19]
for m in (2, 3, 4):
    base = det_int([[g[1 + i + j] for j in range(m)] for i in range(m)])
    for lam in (-3, -1, 1, 2, 5):
        a = [g[0]] + [sum(math.comb(n - 1, k) * lam**(n - 1 - k) * g[k + 1] for k in range(n)) for n in range(1, 2 * m + 1)]
        assert det_int([[a[1 + i + j] for j in range(m)] for i in range(m)]) == base
print("PASCAL_EULER_CONGRUENCE_OK")

for K in range(2, 10):
    for lam in (1, 2, 3):
        a = [1 if n == 0 else (math.comb(K, n) * lam**(K - n) if n <= K else 0) for n in range(6)]
        assert a[1] == K * lam**(K - 1)
        d2 = a[1] * a[3] - a[2] * a[2]
        assert 12 * d2 == -(K**2 * (K**2 - 1)) * lam**(2 * (K - 2))
print("SHIFTED_SPARSE_M1_M2_OK")

alpha_p = Fraction(1) / (Fraction(3, 4) - Fraction(1, 2**90) - Fraction(11, 20)**2)
assert alpha_p < Fraction(9, 4)
assert 3**1000 < 2**1585
print(f"SIEGEL_CONSTANTS_OK alpha_p={float(alpha_p):.6f} < 2.25")

s_setup = next(s for s in range(1, 50) if 6 * s * 12**s < 16**s)
s_query = next(s for s in range(1, 50) if 6 * s * 8**s < 16**s)
assert s_setup == 16 and s_query == 5
print(f"VORONOI_CROSSOVER_OK setup_s>={s_setup} query_s>={s_query}")

e16 = mp.exp(16 * mp.pi / mp.sqrt(3))
e40 = mp.exp(40 * mp.pi / mp.sqrt(3))
tau0_40 = (1 + 2.01 * mp.exp(-mp.pi * mp.sqrt(3)))**40 - 1
print(f"EXP_DRIFT_OK exp(16pi/sqrt3)={mp.nstr(e16, 6)} exp(40pi/sqrt3)={mp.nstr(e40, 6)} tau0(40)={mp.nstr(tau0_40, 8)}")
print("ALL_V9_CHECKS_OK")
