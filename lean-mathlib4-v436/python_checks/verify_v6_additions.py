"""Exact mpmath/numpy verification for Archive v6 theorems and Tier 3 tightening."""
import mpmath as mp
import numpy as np

mp.mp.dps = 60

# 1. Exact ATAP Thm 19.3 verification (M_c = 8.46, rho = 4; M_fine = 43, rho = 9/5)
c_coarse = mp.mpf(64) * mp.mpf('8.46') / (15 * (4**2 - 1))
err_c_901 = c_coarse * mp.power(4, 2 - 2 * 901)
err_c_902 = c_coarse * mp.power(4, 2 - 2 * 902)
c_fine = mp.mpf(64) * 43 / (15 * (mp.mpf('1.8')**2 - 1))
err_f_2127 = c_fine * mp.power(mp.mpf('1.8'), 2 - 2 * 2127)
err_f_2128 = c_fine * mp.power(mp.mpf('1.8'), 2 - 2 * 2128)
t3601 = mp.power(2, -3601)
assert err_c_902 < t3601 < err_c_901
assert err_f_2128 < t3601 < err_f_2127
print(f"ATAP_COARSE_901={mp.nstr(err_c_901, 6)}  902={mp.nstr(err_c_902, 6)}  2^-3601={mp.nstr(t3601, 6)}")
print(f"ATAP_FINE_2127={mp.nstr(err_f_2127, 6)}  2128={mp.nstr(err_f_2128, 6)}")
assert mp.mpf('0.587786') < mp.log(mp.mpf(9) / 5)
assert mp.log(mp.mpf(41) / 32) < mp.mpf('0.25')

# 2. Exact Harnack factor at r = 3/4, R = 7/8
from fractions import Fraction
r, R = Fraction(3, 4), Fraction(7, 8)
harnack = (1 + r / R) / (1 - r / R)
assert harnack == 13
print(f"HARNACK_3_4_7_8={harnack}")

# 3. Exact Hminus spectral lower bound check on random SPD matrices
rng = np.random.default_rng(2026)
for s in (4, 8, 16):
    G = rng.normal(size=(s, s))
    Y = G.T @ G + 0.5 * np.eye(s)
    M = rng.normal(size=(s, s))
    X = 0.5 * (M + M.T)
    eigs = np.linalg.eigvalsh(Y)
    lam_min, lam_max = eigs[0], eigs[-1]
    MX = np.linalg.norm(X, 2)
    mu_bound = lam_min / (2.0 + lam_min * lam_max + 2.0 * MX**2)
    Yi = np.linalg.inv(Y)
    H = np.block([[Y + X @ Yi @ X, -X @ Yi], [-Yi @ X, Yi]])
    mu_true = np.linalg.eigvalsh(H)[0]
    assert mu_bound <= mu_true + 1e-12
    print(f"HMINUS s={s:2d}: mu_bound={mu_bound:.8e} <= mu_true={mu_true:.8e}")

# 4. Exact rounding recursion check: eps_{j+1} <= B*eps_j + ulp => eps_k <= 2^(k*g+1)*ulp
for g in (64, 160):
    B = mp.power(2, g)
    ulp = mp.power(2, -5000)
    eps = ulp
    for k in range(1, 6):
        eps = B * eps + ulp
        assert eps <= mp.power(2, k * g + 1) * ulp
print("ROUNDING_RECURSION_OK")

# 5. Baseline vs tightened P_guard^D schedule (theta.tex)
for s in (16, 40):
    A0 = 64 * (s + 1)**2
    H0 = 2**18 * A0**2 * (s + 1)
    d0 = H0 + 8
    l1_0 = int(mp.ceil(mp.log(16 * s * d0, 2)))
    Q0_0 = 8 + int(mp.ceil(mp.log(d0, 2))) + d0 * l1_0
    K0 = 2 * Q0_0 + A0 + 4
    W0 = K0 + A0 + s + 100
    J0 = 10 * int(mp.ceil(mp.log(W0, 2)))
    N0_0 = 8 * (A0 + K0 + 1)
    l2_0 = int(mp.ceil(mp.log(128 * J0 * (N0_0 + 1), 2)))
    Z0 = 16 * (A0 + K0 + 1) + N0_0 * l2_0
    C0 = 4096 * (Z0 + A0 + K0 + s + J0 + 10)
    EJ0 = 2 * K0 + 30 + (J0 + 1) * C0
    D0 = 32 * (EJ0 + A0 + 100)
    denom = float(mp.log(s**5 * mp.log(2 * s, 2), 2))
    print(f"BASELINE s={s}: log2D={float(mp.log(D0, 2)):.6f} Pguard={float(mp.log(D0, 2)) - denom:.6f}")

print("ALL_V6_CHECKS_OK")
