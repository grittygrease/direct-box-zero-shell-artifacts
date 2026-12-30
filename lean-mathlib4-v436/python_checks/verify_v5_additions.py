import mpmath as mp

mp.mp.dps = 50

M, R, r, d, N = mp.mpf(1), mp.mpf(2), mp.mpf("0.5"), 4, 32
rho = r / R
cauchy_tail = M / R**d * rho**N / (1 - rho**N)
for k, m, exp in [(4, 4, 16), (4, 7, 0)]:
    s = sum(mp.exp(2j * mp.pi * j * (k - m) / 16) for j in range(16))
    assert abs(s - exp) < mp.mpf("1e-45")

assert 3 / 16 + 1 / 2 == 11 / 16 and 1 - 11 / 16 == 5 / 16
assert 4 * 8**1 > 2**(4 * 1) and 4 * 8**2 == 2**(4 * 2) and 8 * 8**2 > 2**(4 * 2)

a = [mp.mpf("0.7"), mp.mpf("1.3"), mp.mpf("2.1")]
lhs = rhs = mp.mpf(1)
for ai in a:
    lhs *= mp.nsum(lambda n: mp.exp(-mp.pi * ai * n**2), [-mp.inf, mp.inf])
    rhs *= (1 / mp.sqrt(ai)) * mp.nsum(lambda n: mp.exp(-mp.pi * n**2 / ai), [-mp.inf, mp.inf])
assert abs(lhs - rhs) < mp.mpf("1e-45")

a0, x0, y0 = mp.mpf("1.4"), mp.mpf("0.31"), mp.mpf("0.17")
sL = mp.nsum(lambda n: mp.exp(-mp.pi * a0 * (n + x0)**2 + 2j * mp.pi * y0 * n), [-20, 20])
b0 = 1j * y0 - a0 * x0
sR = mp.exp(-mp.pi * a0 * x0**2) / mp.sqrt(a0) * mp.nsum(
    lambda m: mp.exp(-mp.pi / a0 * (m + 1j * b0)**2), [-20, 20]
)
assert abs(sL - sR) < mp.mpf("1e-45")

M_p, D_p = 5, 2
f = {(x, y): mp.mpc(x + 2 * y - 3, (x * y) % 5 - 2) for x in range(M_p) for y in range(M_p)}
norm_x = sum(abs(v)**2 for v in f.values())
norm_xi = sum(
    abs(sum(f[(x, y)] * mp.exp(2j * mp.pi * (x * u + y * v) / M_p)
            for x in range(M_p) for y in range(M_p)))**2
    for u in range(M_p) for v in range(M_p)
)
assert abs(norm_xi - (M_p**D_p) * norm_x) < mp.mpf("1e-44")
assert 2**3 <= 3**3 * 30

print("ALL_V5_CHECKS_OK")
print("cauchy_tail=", mp.nstr(cauchy_tail, 10))
