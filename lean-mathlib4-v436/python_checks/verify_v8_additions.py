#!/usr/bin/env python3
"""Deterministic high-precision checks for Lean 4 Archive v8 (mp.dps = 60)."""
import mpmath as mp
mp.mp.dps = 60

# 1. Elliptic integral ratio bound K(tanh u) / K'(tanh u) <= (2/pi)(u + log 2)
for u in [0.001, 0.05, 0.2, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0]:
    k = mp.tanh(u); kp = mp.sech(u)
    r = mp.ellipk(k**2) / mp.ellipk(kp**2)
    ub = (2 / mp.pi) * (u + mp.log(2))
    assert r <= ub, f"FAIL at u={u}: {r} > {ub}"
print("ELLIPK_RATIO_OK")

# 2. complexErfPi strip bound on |Im z| < 1.2
b = 1.2
bound_pi = 1 + 2 * b * mp.exp(mp.pi * b**2)
for x in [-5, -1, 0, 1, 5]:
    for y in [-1.19, 0, 1.19]:
        val = abs(mp.erf(mp.sqrt(mp.pi) * (x + 1j * y)))
        assert val <= bound_pi, f"FAIL erfPi at ({x},{y}): {val} > {bound_pi}"
print(f"COMPLEX_ERF_PI_STRIP_OK bound={mp.nstr(bound_pi, 8)}")

# 3. shiftedHankel (1 + i + j) det = 0 for 1 + t^K, 1 <= m <= K - 1
for K in range(2, 9):
    a = [1 if (n == 0 or n == K) else 0 for n in range(2 * K + 2)]
    for m in range(1, K):
        M = [[a[1 + i + j] for j in range(m)] for i in range(m)]
        det = int(round(mp.det(mp.matrix(M))))
        assert det == 0, f"FAIL shiftedHankel K={K} m={m} det={det}"
print("SHIFTED_HANKEL_SPARSE_ZERO_OK")

# 4. Exact prime sum up to 2^22 vs sumPrimesEnv(2^22)
X0 = 2**22
sieve = bytearray(b"\x01") * (X0 + 1)
sieve[0:2] = b"\x00\x00"
for i in range(2, int(X0**0.5) + 1):
    if sieve[i]:
        sieve[i*i::i] = b"\x00" * ((X0 - i*i)//i + 1)
S0 = sum(i for i in range(2, X0 + 1) if sieve[i])
assert S0 == 596946687124, f"S0 mismatch: {S0}"
U0 = (mp.mpf(X0)**2 / (2 * mp.log(X0))) * (1 + 1 / mp.log(X0))
assert S0 < U0
print(f"SUM_PRIMES_2_22_OK S0={S0} U0={mp.nstr(U0, 18)}")

# 5. E_J-corrected P_guard^D
for s, D, cap in [(16, 5653824325794138, 31), (40, 163142711462462672, 28)]:
    pg = mp.log(D, 2) - mp.log(s**5 * mp.log(2 * s, 2), 2)
    assert pg < cap
    print(f"PGUARD_EJ_OK s={s} P_guard^D={mp.nstr(pg, 10)} < {cap}")

print("ALL_V8_CHECKS_OK")
