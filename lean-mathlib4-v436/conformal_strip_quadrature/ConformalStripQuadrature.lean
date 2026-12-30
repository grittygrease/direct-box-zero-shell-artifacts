import ConformalStripQuadrature.JacobiEllipticStrip
import ConformalStripQuadrature.JacobiSnBounds
import ConformalStripQuadrature.SinhContourQuadrature
import ConformalStripQuadrature.DiscreteGaussianBox
import ConformalStripQuadrature.ConformalStripQuadratureGlue

/-!
# Analytic Special Functions & Conformal Strip Quadrature (`ConformalStripQuadrature`)

Self-contained pure-mathematics Lean 4.36.0 + Mathlib4 v4.36.0 package covering:
1. `JacobiEllipticStrip`: Complete elliptic integrals `K, K'` (modulus `k` and parameter `m = k²`),
   Gauss AGM invariance, Landen doubling, `K(tanh u) / K'(tanh u) ≤ (2 / π)(u + log 2)`,
   entire Jacobi theta series `θ₁..θ₄`, Jacobi triple product, Bernstein ellipse geometry,
   and Chebyshev/Gauss–Legendre quadrature machinery.
2. `JacobiSnBounds`: Jacobi elliptic function `sn(w | m)` holomorphic on `|Im w| < K'(m)`,
   quasi-periodicity, 2D lattice quartic theta identity `θ₂(0)² θ₄(z)² - θ₃(0)² θ₁(z)² = θ₄(0)² θ₂(z)²`,
   real-axis bound `|sn(x | m)| ≤ 1`, and strip boundary lower bounds `|sn(w | m)| ≥ tanh(|Re w|)`
   on both the half-strip `|Im w| = K'(m) / 2` and full-strip `|Im w| = K'(m)` boundaries.
3. `SinhContourQuadrature`: Unconditional Rodrigues Legendre polynomials, `n`-fold IBP orthogonality,
   `n` distinct roots in `(-1, 1)` via Rolle's theorem, unconditional Gauss–Legendre rules,
   ATAP Theorem 19.3 on Bernstein ellipses, and the oscillatory `sinh`-contour quadrature error bound
   for `M_t ≥ 10` nodes.
4. `DiscreteGaussianBox`: Exact rational enclosures for `π`, `log 2`, and Gaussian moments `k = 0..4`,
   1D discrete Fourier Gaussian-delta tail error, explicit finite Gaussian atom list `{(w_k, y_k, c_k, ξ_k)}`
   with `1 / B² ≤ y_k ≤ 1` achieving weighted-`ℓ¹` error `≤ ε` against `1_{[0, B)}` for all `B ≥ 16`,
   `ε ∈ (0, 1/4]`, plus the heat-equation `[1/B², 1]` Gauss–Legendre composite quadrature bridge.
-/
