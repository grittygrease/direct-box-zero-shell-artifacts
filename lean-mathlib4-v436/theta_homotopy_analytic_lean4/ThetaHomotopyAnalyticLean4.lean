import ThetaHomotopyAnalyticLean4.GaussianPoisson
import ThetaHomotopyAnalyticLean4.GaussianSumHomotopy
import ThetaHomotopyAnalyticLean4.HarnackBlaschkeRay
import ThetaHomotopyAnalyticLean4.BlichfeldtDyadicTail
import ThetaHomotopyAnalyticLean4.RieszBlaschkeRay
import ThetaHomotopyAnalyticLean4.RieszBlaschkeRayFull
import ThetaHomotopyAnalyticLean4.BorelCaratheodoryPhase
import ThetaHomotopyAnalyticLean4.SturmTarskiPositivity
import ThetaHomotopyAnalyticLean4.ChainedDiskLogRay
import ThetaHomotopyAnalyticLean4.TightRayPhase
import ThetaHomotopyAnalyticLean4.MultiLevelDyadicRecursion

/-!
# `ThetaHomotopyAnalyticLean4`

Standalone certified formalization of Priority A + Priority 1:
- `GaussianPoisson`: `s`-dimensional shifted Gaussian Poisson summation via
  Schur complement + 1D `Complex.tsum_exp_neg_quadratic`, Gaussian shift
  inequality `θ(M, a) ≤ θ(M, 0)`, scaling inequality, and Banaszczyk's Lemma 1.5.
- `GaussianSumHomotopy`: Part 1 — unconditional absolute convergence and
  holomorphicity on `{Re u > 0}`, uniform half-plane bound on `{Re u ≥ 1/8}`,
  exact complex-`u` bilinear duplication re-indexing, `b₀` derivative jets
  orders 1..4, and the exact Siegel heat equation.
- `HarnackBlaschkeRay`: Part 2 — Cayley–Blaschke RHP identities, Blaschke
  radius monotonicity, boundary-kernel antitonicity, discrete `3 N_Z + 1`
  ray-selection & averaging lemma, disk Harnack inequality via Poisson kernel,
  and certified optimized multiplier tables strictly below `(3510, 1552, 714, 367, 323)`.
- `BlichfeldtDyadicTail`: Part 3 — Blichfeldt ball-packing lattice count,
  uniform all-`s` closed-form Blichfeldt tail bound (`K₀ = 0.38` for `s ≥ 2`,
  `K₀ = 0.77` and `0.95` for `s ≥ 1` at `a = 767/1024`; also `a = 1/2, 45/100`),
  and certified `j₀ = 5` (`t = 16`, `s ≤ 76`) Banaszczyk bounds.
- `RieszBlaschkeRay`: Priority 1(a) — sharp Möbius–Blaschke ray lower bound,
  `κ₁` bound, and `blaschke_outer_counterexample`.
- `RieszBlaschkeRayFull`: Priority 1(b) — end-to-end full-disk Riesz–Blaschke +
  Harnack ray theorem (`disk_riesz_blaschke_harnack_ray`, `r → 1⁻` limit).
- `BorelCaratheodoryPhase`: Priority 1(c) — Borel–Carathéodory, holomorphic log
  branch via Morera, and `C_Φ = 2 * C_f` phase-doubling bounds.
- `SturmTarskiPositivity`: Priority 1(d) — Sturm–Tarski positivity equivalence,
  square-free odd-multiplicity factorization, sign dichotomy, slit-plane iff,
  and formal tangent-zero / Q-dip counterexamples.
-/
