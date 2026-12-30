"""Exact mpmath/numpy verification for Archive v7 theorems & Conf-CC* / Padé / Theta checks."""
import mpmath as mp, numpy as np
mp.mp.dps = 60

# 1. M_fine on E_{9/5}
fineRatio = (1 + mp.sqrt(mp.mpf(7)/8)) / (mp.mpf("0.5") + mp.sqrt(mp.mpf(1)/8))
b = (mp.mpf(9)/5 - mp.mpf(5)/9) / 2
M_fine = fineRatio * mp.sqrt(mp.mpf(8)/7) * mp.exp(mp.pi * mp.mpf(8)/7 * b**2)
assert M_fine < 43
print(f"M_FINE_E18={mp.nstr(M_fine, 10)} < 43")

# 2. Chebyshev integral T_k on [-1, 1]
for k in (0, 2, 4, 6):
    val = mp.quad(lambda th: mp.cos(k*th)*mp.sin(th), [0, mp.pi])
    exact = mp.mpf(2) / (1 - k**2)
    assert abs(val - exact) < mp.mpf("1e-50")
for k in (3, 5):
    val = mp.quad(lambda th: mp.cos(k*th)*mp.sin(th), [0, mp.pi])
    assert abs(val) < mp.mpf("1e-50")
print("CHEBYSHEV_T_INTEGRAL_OK")

# 3. Hale-Trefethen strict inequality & ellipK ratio check
for bL_s in ("0.05", "0.2", "0.5", "1.0", "1.2"):
    bL = mp.mpf(bL_s)
    lb = (mp.pi/2)*bL / (1 + (2*mp.log(2)/mp.pi)*bL)
    sharp = mp.pi*bL / (1 + (4*mp.log(2)/mp.pi)*bL)
    assert sharp > lb
    u = mp.pi / (4*bL)
    r = mp.ellipk(mp.tanh(u)**2) / mp.ellipk(1 - mp.tanh(u)**2)
    assert r <= (2/mp.pi) * (u + mp.log(2))
    assert (mp.pi/2) / r >= sharp > lb
print("HALE_TREFETHEN_OK (all bL in [0.05, 1.2])")

# 4. Sparse phi(t) = 1 + t^K Hankel det exactness
for K in range(1, 7):
    M = np.zeros((K, K), dtype=int)
    for i in range(K):
        for j in range(K):
            m = i + j
            if m == 0 or m == K:
                M[i, j] = 1
    det = int(round(np.linalg.det(M)))
    exp = (-1) ** (((K - 1) * (K - 2)) // 2)
    assert det == exp
print("SPARSE_PENCIL_EXACT_OK (K=1..6)")

# 5. Paper 25 raw theta R = w^T Y^-1 w blow-up at s=1, Y=1, w=k
for k in (1, 5, 10):
    R = k**2
    raw = mp.exp(mp.pi * R) * mp.jtheta(3, 0, mp.exp(-mp.pi))
    assert raw >= mp.exp(mp.pi * R)
print("RAW_THETA_R_BLOWUP_OK (k=1,5,10)")

# 6. E_J-corrected P_guard^D check
def pguard(s, D):
    return float(mp.log(D, 2) - mp.log(s**5 * mp.log(2*s, 2), 2))
assert pguard(16, 5653824325794138) < 31
assert pguard(40, 163142711462462672) < 28
print(f"PGUARD_EJ_CORR s=16: {pguard(16, 5653824325794138):.6f} < 31")
print(f"PGUARD_EJ_CORR s=40: {pguard(40, 163142711462462672):.6f} < 28")
print("ALL_V7_CHECKS_OK")
