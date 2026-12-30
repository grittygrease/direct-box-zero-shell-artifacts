import DbSp2sClean.ModularCurveY1
import VeluHalf2.FormalGroupJet
import VeluHalf2.FormalTateS1
import VeluHalf2.ComplexTateStep123
import VeluHalf2.DivPolyBridge

/-!
# `thm:velu` Half 2 Integration & Explicit Minimal Remaining-Gap Isolation

Assembles every Lean-proved component of **`thm:velu` Half 2** and **Section 3.3 formal Tate
equivalence at `S = 1`**:

- **Unconditional in Lean `v4.36.0` (0 custom axioms, 0 `sorry`, default `maxHeartbeats = 200000`):**
  1. `VeluHalf2.FormalGroupJet`: formal-group `w(t), x(t), y(t), ω(t), z(t) = t + (2/5)At⁵ + (3/7)Bt⁷ + O(t⁹)`,
     Weierstrass `℘(z), σ_W(z)` ODEs, `t/σ_W(z(t)) ≡ 1 - (5/12)At⁴ (mod t⁵)` (plus cleared-denom
     `ℤ[1/6]`/`𝔽₅` form), local `σ_W`-log jet mod `z⁵` over all `p ≥ 5`, multivariate quartic-jet
     prefactor/uniformizer invariance in `MvPowerSeries (Fin 4) R`, and weight-`u⁰` invariance.
  2. `VeluHalf2.ComplexTateStep123`: Jacobi triple product link `θ(z; q, q₈) = i θ₁'(0) σ(z; q)`,
     `thm:velu` Steps 1 & 2 (`step1_step2_theta_factorization`, `step1_step2_sigma_factorization`),
     Step 3a (`isEllipticNet_stangeSigmaNet3`, `exp(c w²)` invariance, `γ_P = -σ(z_P)^ℓ`,
     `u_P`, `β_P`, `f̃_{(u,v)}`, `Ξ^{j²+k²}` cancellation, `sProd_sigma_eq_factorized`),
     Step 3b (`c4Analytic_sq_eq_ell4_cusp_ratio`, `fourFactorVeluLink_of_complex_tate`,
     `complex_sprod_quartic_leading_form`).
  3. `VeluHalf2.DivPolyBridge`: `wpSigma_sub_eq`, `wpSigma_deriv_eq`, `stangeSigma_psi2_psi3_eq`,
     and `eds_unique_of_init`.
  4. `VeluHalf2.FormalTateS1`: `Θ(U; q)` inversion & `qⁿ`-shift functional equations,
     `tateRankMFactor_period_shift_eq`, `lambdaWm_const_term_eq_one`,
     `rankM_degree_parity_sigma_invariant`, `galois_trace_reconstruction_S1`,
     and `cuspidal_rescaling_eq`.
  5. `DbSp2sClean.ModularCurveY1`: universal Tate normal form, explicit affine `Y₁(5), Y₁(7), Y₁(11)`,
     integral base `ℤ[1/6, 1/ℓ]`, `reductionModP`, and `VariableChange` descent cocycle.

- **Exact remaining minimal external hypothesis (isolated cleanly below, NOT disguised as proved):**
  `Y1DescentAndVeluScaling`: packages the two theorems outside current Mathlib4:
  (i) Katz–Mazur / Deligne–Rapoport smoothness, connectedness, and flatness of the fine moduli
      curve `Y₁(ℓ)/ℤ[1/6, 1/ℓ]` for arbitrary odd prime `ℓ ≥ 5` (so the weight-`u⁰` identity
      `c₄(S_prod)² = ℓ⁻⁸ Δ(E'_Velu)/Δ(E)` proved on `Y₁(ℓ)(ℂ)` specializes identically to every
      smooth fiber `Y₁(ℓ)(𝔽_p)`, `p ≥ 5, p ≠ ℓ`), and
  (ii) identification of the complex Tate quotient scaling `Δ(E'_Velu) = ℓ¹² · 256 Δ(q^ℓ)` and
      Stange's rank-3 algebraic-to-analytic division-polynomial equality on `E/ℂ`.
-/

namespace VeluHalf2

open DbSp2sClean.VeluDiscriminant
open DbSp2sClean.ModularCurveY1
open VeluHalf2.ComplexTateStep123

/-- **Exact minimal unformalized algebraic-geometry boundary** for general odd prime `ℓ ≥ 5`
and prime `p ≥ 5` (`p ≠ ℓ`): descent of the weight-`u⁰` identity `c₄(S_prod)² = ℓ⁻⁸ Δ(E')/Δ(E)`
from `Y₁(ℓ)(ℂ)` (`ComplexTateStep123.fourFactorVeluLink_of_complex_tate`) to `Y₁(ℓ)(𝔽_p)` via
Katz–Mazur / Deligne–Rapoport smoothness, connectedness, and flatness of `Y₁(ℓ)/ℤ[1/6, 1/ℓ]`. -/
structure Y1DescentBridge (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] where
  hp5 : 5 ≤ p
  hℓ5 : 5 ≤ ℓ
  hℓp : ℓ ≠ p
  a : ZMod p
  b : ZMod p
  a' : ZMod p
  b' : ZMod p
  smooth_E : shortDelta a b ≠ 0
  smooth_E' : shortDelta a' b' ≠ 0
  /-- The actual degree-4 leading coefficient extracted from the pure-`𝔽_p` division-polynomial
  sum `S_prod(t) mod 𝔪⁵`. -/
  c4Sprod : ZMod p
  /-- Output of `Y₁(ℓ)/ℤ[1/6, 1/ℓ]` descent specializing `ComplexTateStep123.c4Analytic_sq_eq_ell4_cusp_ratio`
  (and `Δ(E') = ℓ¹² Δ(E_{q^ℓ})`) from `Y₁(ℓ)(ℂ)` to `Y₁(ℓ)(𝔽_p)`. -/
  descent_c4_sq_eq :
    c4Sprod ^ 2 = (ℓ : ZMod p)⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)

/-- Given `Y1DescentBridge p ℓ` (the exact minimal Katz–Mazur / `Y₁(ℓ)` descent gap),
constructs a `FourFactorVeluLink (ZMod p)` whose `.c4` IS `c4Sprod` (the actual quartic-jet
leading coefficient) and proves `c4Sprod ≠ 0` unconditionally. -/
def thm_velu_half2_of_y1_descent {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Y1DescentBridge p ℓ) :
    { h : FourFactorVeluLink (ZMod p) // h.c4 = D.c4Sprod ∧ D.c4Sprod ≠ 0 } := by
  have hp : p.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have hℓ_ne : (ℓ : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ p).mp h0
    exact D.hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hdvd).symm
  have hc4_ne : D.c4Sprod ≠ 0 := by
    intro h0
    have hsq := D.descent_c4_sq_eq
    rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    have hrhs_ne : (ℓ : ZMod p)⁻¹ ^ 8 * (shortDelta D.a' D.b' / shortDelta D.a D.b) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 8 (inv_ne_zero hℓ_ne)) (div_ne_zero D.smooth_E' D.smooth_E)
    exact hrhs_ne hsq.symm
  refine ⟨⟨D.a, D.b, D.a', D.b', (ℓ : ZMod p), D.c4Sprod,
    D.smooth_E, D.smooth_E', hℓ_ne, D.descent_c4_sq_eq⟩, rfl, hc4_ne⟩

end VeluHalf2
