import DbSp2sClean.JacobiDerivative
import DbSp2sClean.EllipticNets
import DbSp2sClean.VeluDiscriminant

/-!
# Theta–Elliptic-Net Bridge: Normalized Weierstrass `σ`, Jacobi `θ₁` and Stange Elliptic Nets

This module bridges three certified modules of the `DbSp2sClean` bundle:

* `DbSp2sClean.JacobiDerivative` — the unconditional discriminant identity
  `Δ = (θ₁'(0) / 2)⁸` (`discriminant_eq_theta1_deriv_div_two_pow_eight_uncond`,
  `theta1_deriv_pow_eight_eq_256_discriminant_uncond`), Jacobi's triple product and
  `jacobiDerivSeries q = eulerPhi q ^ 3`.
* `DbSp2sClean.EllipticNets` — Stange (2011) rank-`r` elliptic nets `IsEllipticNet`,
  quadratic scalers `IsQuadraticScaler`, the nodal family `isEllipticNet_nodal`, and
  scale equivalence `IsEllipticNet.scale`.
* `DbSp2sClean.VeluDiscriminant` — the Vélu discriminant bridge `FourFactorVeluLink`
  (`c₄² = ℓ⁻⁸ Δ(E') / Δ(E)`).

## Main contents

1. The normalized sigma product `sigmaNormProd q z` and the unnormalized Jacobi
   `theta1Prod q q8 z`.
2. Unconditional elliptic-function laws for `‖q‖ < 1`:
   `sigmaNormProd_zero`, `sigmaNormProd_neg`, `sigmaNormProd_add_one`,
   `sigmaNormProd_add_tau`, `sigmaNormProd_cusp_zero`.
3. Elliptic-net structure: the cusp degeneration
   `isEllipticNet_sigmaNormProd_cusp`, the general criterion
   `isEllipticNet_of_weierstrassThreeTerm` from `WeierstrassThreeTermIdentity`,
   and the exponential-factor scale `isQuadraticScaler_exp_quad`, yielding
   `isEllipticNet_weierstrassSigma_of_threeTerm`.
4. Exact normalization `HasDerivAt (sigmaNormProd q) 1 0`, the factorization
   `theta1Prod = 2 q8 jacobiDerivSeries * (π * sigmaNormProd)`, the derivative
   formula `theta1Prod_eq_deriv_mul_sigmaNormProd`, and
   `theta1Prod_deriv_zero_pow_eight_eq_256_discriminant`.
5. The cusp three-term identity `weierstrassThreeTermIdentity_cusp_zero`
   (pure trigonometry, no assumptions), and the `FourFactorVeluLink` comparison
   `fourFactorVeluLink_theta1_ratio`.

No `sorry`, no axioms, no `native_decide`, no `unsafe`, no `partial`.
-/

namespace DbSp2sClean.ThetaEllipticNet

open Complex Metric Filter Topology
open DbSp2sClean.JacobiDerivative
open DbSp2sClean.EllipticNets
open DbSp2sClean.VeluDiscriminant
open scoped ModularForm UpperHalfPlane

/-! ## 1. Definitions: normalized sigma factor/product and Jacobi `theta1Prod` -/

/-- The `n`-th infinite-product factor of `sigmaNormProd`, parametrized by the
multiplicative variable `u = exp(2πiz)`. -/
noncomputable def sigmaNormFactorU (q u : ℂ) (n : ℕ) : ℂ :=
  ((1 - u * q ^ (n + 1)) * (1 - u⁻¹ * q ^ (n + 1))) / (1 - q ^ (n + 1)) ^ 2

/-- The `n`-th factor of `sigmaNormProd` as a function of `(q, z)`. -/
noncomputable def sigmaNormFactor (q z : ℂ) (n : ℕ) : ℂ :=
  sigmaNormFactorU q (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) n

/-- Normalized Jacobi theta-1 / Weierstrass sigma-ratio product:
`σ(z) = (sin πz / π) ∏' n, (1 - u q^{n+1})(1 - u⁻¹ q^{n+1}) / (1 - q^{n+1})²`,
with `u = exp(2πiz)`. -/
noncomputable def sigmaNormProd (q z : ℂ) : ℂ :=
  let u := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)
  (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
    ∏' n : ℕ, ((1 - u * q ^ (n + 1)) * (1 - u⁻¹ * q ^ (n + 1))) / (1 - q ^ (n + 1)) ^ 2

/-- The matching unnormalized Jacobi `θ₁` product
`θ₁(z, τ) = 2 q8 sin(πz) ∏' n, (1 - q^{n+1})(1 - u q^{n+1})(1 - u⁻¹ q^{n+1})`. -/
noncomputable def theta1Prod (q q8 z : ℂ) : ℂ :=
  2 * q8 * Complex.sin ((Real.pi : ℂ) * z) *
    ∏' n : ℕ, (1 - q ^ (n + 1)) *
      ((1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * q ^ (n + 1)) *
       (1 - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) * q ^ (n + 1)))

/-- The summable coefficient sequence `q^{n+1} / (1 - q^{n+1})²` in the
`1 + A · cₙ` decomposition of `sigmaNormFactorU`. -/
noncomputable def sigmaC (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) / (1 - q ^ (n + 1)) ^ 2

private lemma sigmaNormProd_eq_tprod (q z : ℂ) :
    sigmaNormProd q z = (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
      ∏' n : ℕ, sigmaNormFactor q z n := by
  simp only [sigmaNormProd, sigmaNormFactor, sigmaNormFactorU]

/-! ## 2. Unconditional infinite-product convergence and nonzero factors -/

/-- For `‖q‖ < 1`, every denominator `1 - q^{n+1}` is nonzero. -/
theorem one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    1 - q ^ (n + 1) ≠ 0 := by
  intro h
  have heq : q ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma multipliable_one_sub_pow_succ {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) := by
  have hsum : Summable (fun n : ℕ => ‖-(q ^ (n + 1))‖) := by
    have hg : Summable (fun n : ℕ => ‖q‖ * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖
    refine hg.congr fun n => ?_
    rw [norm_neg, norm_pow, pow_succ']
  have hm := multipliable_one_add_of_summable hsum
  exact hm.congr fun n => by ring

/-- Non-vanishing of Euler's infinite product `φ(q) = ∏' n, (1 - q^{n+1})`
for `‖q‖ < 1`. -/
theorem eulerPhi_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : eulerPhi q ≠ 0 := by
  have hsum : Summable (fun n : ℕ => ‖-(q ^ (n + 1))‖) := by
    have hg : Summable (fun n : ℕ => ‖q‖ * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖
    refine hg.congr fun n => ?_
    rw [norm_neg, norm_pow, pow_succ']
  have hne : ∀ n : ℕ, 1 + -(q ^ (n + 1)) ≠ 0 := by
    intro n h
    exact one_sub_pow_succ_ne_zero hq n (by linear_combination h)
  have h := tprod_one_add_ne_zero_of_summable hne hsum
  simpa [eulerPhi, sub_eq_add_neg] using h

private lemma summable_norm_sigmaC {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖sigmaC q n‖) := by
  have hden_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hbound : ∀ n : ℕ, ‖sigmaC q n‖ ≤ ‖q‖ ^ (n + 1) / (1 - ‖q‖) ^ 2 := by
    intro n
    unfold sigmaC
    rw [norm_div, norm_pow, norm_pow]
    have h1 : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1))
      rw [norm_one, norm_pow] at htri
      have hp : ‖q‖ ^ (n + 1) ≤ ‖q‖ := by
        calc ‖q‖ ^ (n + 1) = ‖q‖ * ‖q‖ ^ n := pow_succ' ‖q‖ n
          _ ≤ ‖q‖ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg q)
              exact pow_le_one₀ (norm_nonneg q) hq.le
          _ = ‖q‖ := mul_one _
      linarith
    have hsq : (1 - ‖q‖) ^ 2 ≤ ‖1 - q ^ (n + 1)‖ ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hden_pos) h1 2
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _)
      (pow_pos hden_pos 2) hsq
  have hsum : Summable (fun n : ℕ => ‖q‖ ^ (n + 1) / (1 - ‖q‖) ^ 2) := by
    have hg : Summable (fun n : ℕ => (‖q‖ / (1 - ‖q‖) ^ 2) * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
        (‖q‖ / (1 - ‖q‖) ^ 2)
    refine hg.congr fun n => ?_
    rw [pow_succ']
    ring
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hsum

/-- The `1 + (1 - u)(1 - u⁻¹) cₙ` decomposition of `sigmaNormFactorU`
(for `u ≠ 0`). -/
private lemma sigmaNormFactorU_eq_one_add {q : ℂ} (hq : ‖q‖ < 1) {u : ℂ}
    (hu : u ≠ 0) (n : ℕ) :
    sigmaNormFactorU q u n = 1 + (1 - u) * (1 - u⁻¹) * sigmaC q n := by
  simp only [sigmaNormFactorU, sigmaC]
  have hne : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_succ_ne_zero hq n
  have hne2 : (1 - q ^ (n + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  field_simp [hne, hne2, hu]
  ring

private lemma multipliable_sigmaNormFactorU {q : ℂ} (hq : ‖q‖ < 1) {u : ℂ}
    (hu : u ≠ 0) :
    Multipliable (fun n : ℕ => sigmaNormFactorU q u n) := by
  have hsum := summable_norm_sigmaC hq
  have hc : Summable (fun n : ℕ => ‖(1 - u) * (1 - u⁻¹) * sigmaC q n‖) := by
    have h := hsum.mul_left ‖(1 - u) * (1 - u⁻¹)‖
    refine h.congr fun n => ?_
    rw [← norm_mul]
  refine (multipliable_one_add_of_summable hc).congr fun n => ?_
  exact (sigmaNormFactorU_eq_one_add hq hu n).symm

private lemma multipliable_sigmaNormFactorU_succ {q : ℂ} (hq : ‖q‖ < 1) {u : ℂ}
    (hu : u ≠ 0) :
    Multipliable (fun n : ℕ => sigmaNormFactorU q u (n + 1)) := by
  have hsum : Summable (fun n : ℕ => ‖sigmaC q (n + 1)‖) :=
    (summable_nat_add_iff 1).mpr (summable_norm_sigmaC hq)
  have hc : Summable (fun n : ℕ => ‖(1 - u) * (1 - u⁻¹) * sigmaC q (n + 1)‖) := by
    have h := hsum.mul_left ‖(1 - u) * (1 - u⁻¹)‖
    refine h.congr fun n => ?_
    rw [← norm_mul]
  refine (multipliable_one_add_of_summable hc).congr fun n => ?_
  exact (sigmaNormFactorU_eq_one_add hq hu (n + 1)).symm

/-- **Infinite-product convergence of the normalized sigma factor** for every `z : ℂ`
and every `q` in the open unit disc `‖q‖ < 1`. -/
theorem multipliable_sigmaNormFactor {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Multipliable (fun n : ℕ => sigmaNormFactor q z n) := by
  have hm := multipliable_sigmaNormFactorU hq (u := Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * z)) (Complex.exp_ne_zero _)
  simpa [sigmaNormFactor] using hm

/-! ## 3. Elementary symmetries and cusp degeneration -/

/-- `σ(0) = 0`. -/
theorem sigmaNormProd_zero (q : ℂ) : sigmaNormProd q 0 = 0 := by
  rw [sigmaNormProd_eq_tprod]
  simp

/-- Oddness `σ(-z) = -σ(z)`. -/
theorem sigmaNormProd_neg (q z : ℂ) : sigmaNormProd q (-z) = -sigmaNormProd q z := by
  rw [sigmaNormProd_eq_tprod, sigmaNormProd_eq_tprod]
  have hsin : Complex.sin ((Real.pi : ℂ) * -z) = -Complex.sin ((Real.pi : ℂ) * z) := by
    rw [mul_neg, Complex.sin_neg]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * -z) =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hfac : ∀ n : ℕ, sigmaNormFactor q (-z) n = sigmaNormFactor q z n := by
    intro n
    simp only [sigmaNormFactor, sigmaNormFactorU, hexp, inv_inv]
    ring
  have ht : (∏' n : ℕ, sigmaNormFactor q (-z) n) =
      ∏' n : ℕ, sigmaNormFactor q z n := tprod_congr hfac
  rw [hsin, ht]
  ring

/-- Period-`1` anti-periodicity `σ(z + 1) = -σ(z)`. -/
theorem sigmaNormProd_add_one (q z : ℂ) : sigmaNormProd q (z + 1) = -sigmaNormProd q z := by
  rw [sigmaNormProd_eq_tprod, sigmaNormProd_eq_tprod]
  have hsin : Complex.sin ((Real.pi : ℂ) * (z + 1)) = -Complex.sin ((Real.pi : ℂ) * z) := by
    have h : (Real.pi : ℂ) * (z + 1) = (Real.pi : ℂ) * z + (Real.pi : ℂ) := by ring
    rw [h, Complex.sin_add, Complex.cos_pi, Complex.sin_pi]
    ring
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + 1)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by
    have h : 2 * (Real.pi : ℂ) * Complex.I * (z + 1) =
        2 * (Real.pi : ℂ) * Complex.I * z + 2 * (Real.pi : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hfac : ∀ n : ℕ, sigmaNormFactor q (z + 1) n = sigmaNormFactor q z n := by
    intro n
    simp only [sigmaNormFactor, sigmaNormFactorU, hexp]
  have ht : (∏' n : ℕ, sigmaNormFactor q (z + 1) n) =
      ∏' n : ℕ, sigmaNormFactor q z n := tprod_congr hfac
  rw [hsin, ht]
  ring

/-- Exact cusp degeneration (`q = 0`): `σ(z) = sin(πz) / π`. -/
theorem sigmaNormProd_cusp_zero (z : ℂ) :
    sigmaNormProd 0 z = Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
  rw [sigmaNormProd_eq_tprod]
  have h : ∀ n : ℕ, sigmaNormFactor (0 : ℂ) z n = 1 := by
    intro n
    have h0 : (0 : ℂ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
    simp [sigmaNormFactor, sigmaNormFactorU, h0]
  simp_rw [h]
  rw [tprod_one, mul_one]

/-- `4 sin²(πz) = 2 - e^{2πiz} - e^{-2πiz}` (the exact Weierstrass/sigma
`(1 - u)(1 - u⁻¹)` factor). -/
private lemma four_mul_sin_sq_eq (z : ℂ) :
    4 * Complex.sin ((Real.pi : ℂ) * z) ^ 2 =
      2 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) -
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ := by
  have h1 := Complex.cos_two_mul_eq_one_sub ((Real.pi : ℂ) * z)
  have h2 := Complex.two_cos (2 * ((Real.pi : ℂ) * z))
  have he : Complex.exp ((2 * ((Real.pi : ℂ) * z)) * Complex.I) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by
    congr 1
    ring
  have he' : Complex.exp ((-(2 * ((Real.pi : ℂ) * z))) * Complex.I) =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ := by
    rw [show (-(2 * ((Real.pi : ℂ) * z))) * Complex.I =
        -(2 * (Real.pi : ℂ) * Complex.I * z) by ring, Complex.exp_neg]
  rw [he, he'] at h2
  linear_combination 2 * h1 - h2

/-- Pointwise `1 + 4 sin²(πz) cₙ` form of `sigmaNormFactor`. -/
private lemma sigmaNormFactor_eq_one_add {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) (n : ℕ) :
    sigmaNormFactor q z n = 1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * (4 * sigmaC q n) := by
  unfold sigmaNormFactor
  rw [sigmaNormFactorU_eq_one_add hq (Complex.exp_ne_zero _)]
  have hu : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hA : (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
      (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹) =
      2 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) -
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ := by
    linear_combination mul_inv_cancel₀ hu
  rw [hA, ← four_mul_sin_sq_eq z]
  ring

/-! ## 4. The exact `τ`-quasi-periodicity of `sigmaNormProd` -/

private noncomputable def numProd (q w : ℂ) (N : ℕ) : ℂ :=
  ∏ n ∈ Finset.range N, (1 - w * q ^ (n + 1)) * (1 - w⁻¹ * q ^ (n + 1))

private noncomputable def denProd (q : ℂ) (N : ℕ) : ℂ :=
  ∏ n ∈ Finset.range N, (1 - q ^ (n + 1)) ^ 2

private lemma denProd_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) : denProd q N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr
    (fun n _ => pow_ne_zero 2 (one_sub_pow_succ_ne_zero hq n))

private lemma sigmaNormFactorU_prod_eq (q w : ℂ) (N : ℕ) :
    (∏ n ∈ Finset.range N, sigmaNormFactorU q w n) = numProd q w N / denProd q N := by
  simp only [sigmaNormFactorU, numProd, denProd]
  rw [Finset.prod_div_distrib]

private lemma numProd_mul_shift {q : ℂ} (hq0 : q ≠ 0) (u : ℂ) (N : ℕ) :
    numProd q (u * q) N * (1 - u * q) * (1 - u⁻¹ * q ^ N) =
      numProd q u N * (1 - u * q ^ (N + 1)) * (1 - u⁻¹) := by
  have ht1 : ∀ N : ℕ,
      (1 - u * q) * (∏ n ∈ Finset.range N, (1 - u * q * q ^ (n + 1))) =
        (∏ n ∈ Finset.range N, (1 - u * q ^ (n + 1))) * (1 - u * q ^ (N + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ (fun n => 1 - u * q * q ^ (n + 1)) N,
          Finset.prod_range_succ (fun n => 1 - u * q ^ (n + 1)) N]
      rw [← mul_assoc, ih]
      rw [show (1 - u * q * q ^ (N + 1)) = (1 - u * q ^ (N + 1 + 1)) by
        rw [pow_succ]
        ring]
  have ht2 : ∀ N : ℕ,
      (1 - u⁻¹ * q ^ N) * (∏ n ∈ Finset.range N, (1 - (u * q)⁻¹ * q ^ (n + 1))) =
        (1 - u⁻¹) * (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1))) := by
    have hterm : ∀ n : ℕ, (u * q)⁻¹ * q ^ (n + 1) = u⁻¹ * q ^ n := by
      intro n
      calc (u * q)⁻¹ * q ^ (n + 1)
          = (q⁻¹ * u⁻¹) * (q * q ^ n) := by rw [mul_inv_rev, pow_succ']
        _ = u⁻¹ * (q⁻¹ * q) * q ^ n := by ring
        _ = u⁻¹ * q ^ n := by rw [inv_mul_cancel₀ hq0, mul_one]
    simp_rw [hterm]
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ (fun n => 1 - u⁻¹ * q ^ n) N,
          Finset.prod_range_succ (fun n => 1 - u⁻¹ * q ^ (n + 1)) N]
      calc (1 - u⁻¹ * q ^ (N + 1)) *
            ((∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ n)) * (1 - u⁻¹ * q ^ N))
          = (1 - u⁻¹ * q ^ (N + 1)) *
              ((1 - u⁻¹ * q ^ N) * (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ n))) := by ring
        _ = (1 - u⁻¹ * q ^ (N + 1)) *
              ((1 - u⁻¹) * (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1)))) := by rw [ih]
        _ = (1 - u⁻¹) *
              ((∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1))) *
                (1 - u⁻¹ * q ^ (N + 1))) := by ring
  have hQv : numProd q (u * q) N =
      (∏ n ∈ Finset.range N, (1 - u * q * q ^ (n + 1))) *
        (∏ n ∈ Finset.range N, (1 - (u * q)⁻¹ * q ^ (n + 1))) := by
    unfold numProd
    rw [Finset.prod_mul_distrib]
  have hQu : numProd q u N =
      (∏ n ∈ Finset.range N, (1 - u * q ^ (n + 1))) *
        (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1))) := by
    unfold numProd
    rw [Finset.prod_mul_distrib]
  rw [hQv, hQu]
  calc ((∏ n ∈ Finset.range N, (1 - u * q * q ^ (n + 1))) *
        (∏ n ∈ Finset.range N, (1 - (u * q)⁻¹ * q ^ (n + 1)))) *
        (1 - u * q) * (1 - u⁻¹ * q ^ N)
      = ((1 - u * q) * (∏ n ∈ Finset.range N, (1 - u * q * q ^ (n + 1)))) *
        ((1 - u⁻¹ * q ^ N) *
          (∏ n ∈ Finset.range N, (1 - (u * q)⁻¹ * q ^ (n + 1)))) := by ring
    _ = ((∏ n ∈ Finset.range N, (1 - u * q ^ (n + 1))) * (1 - u * q ^ (N + 1))) *
        ((1 - u⁻¹) * (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1)))) := by
          rw [ht1 N, ht2 N]
    _ = ((∏ n ∈ Finset.range N, (1 - u * q ^ (n + 1))) *
          (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1)))) *
        (1 - u * q ^ (N + 1)) * (1 - u⁻¹) := by ring

/-- Infinite-product telescoping shift:
`P(u q) · (1 - u q) = P(u) · (1 - u⁻¹)` for `q ≠ 0`, `u ≠ 0`, `‖q‖ < 1`. -/
private lemma sigmaNormProd_tprod_shift {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {u : ℂ} (hu : u ≠ 0) :
    (∏' n : ℕ, sigmaNormFactorU q (u * q) n) * (1 - u * q) =
      (∏' n : ℕ, sigmaNormFactorU q u n) * (1 - u⁻¹) := by
  have huq : u * q ≠ 0 := mul_ne_zero hu hq0
  have hstep : ∀ N : ℕ,
      (∏ n ∈ Finset.range N, sigmaNormFactorU q (u * q) n) * (1 - u * q) *
          (1 - u⁻¹ * q ^ N) =
        (∏ n ∈ Finset.range N, sigmaNormFactorU q u n) * (1 - u * q ^ (N + 1)) *
          (1 - u⁻¹) := by
    intro N
    rw [sigmaNormFactorU_prod_eq q (u * q) N, sigmaNormFactorU_prod_eq q u N]
    have hnum := numProd_mul_shift hq0 u N
    have hden := denProd_ne_zero hq N
    calc (numProd q (u * q) N / denProd q N) * (1 - u * q) * (1 - u⁻¹ * q ^ N)
        = (numProd q (u * q) N * (1 - u * q) * (1 - u⁻¹ * q ^ N)) / denProd q N := by ring
      _ = (numProd q u N * (1 - u * q ^ (N + 1)) * (1 - u⁻¹)) / denProd q N := by rw [hnum]
      _ = (numProd q u N / denProd q N) * (1 - u * q ^ (N + 1)) * (1 - u⁻¹) := by ring
  have hPv : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, sigmaNormFactorU q (u * q) n)
      atTop (𝓝 (∏' n : ℕ, sigmaNormFactorU q (u * q) n)) :=
    (multipliable_sigmaNormFactorU hq huq).hasProd.tendsto_prod_nat
  have hPu : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, sigmaNormFactorU q u n)
      atTop (𝓝 (∏' n : ℕ, sigmaNormFactorU q u n)) :=
    (multipliable_sigmaNormFactorU hq hu).hasProd.tendsto_prod_nat
  have hqpow : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hL : Tendsto (fun N : ℕ =>
      (∏ n ∈ Finset.range N, sigmaNormFactorU q (u * q) n) * (1 - u * q) *
        (1 - u⁻¹ * q ^ N)) atTop
      (𝓝 ((∏' n : ℕ, sigmaNormFactorU q (u * q) n) * (1 - u * q) *
        (1 - u⁻¹ * 0))) := by
    have h1 : Tendsto (fun N : ℕ => 1 - u⁻¹ * q ^ N) atTop (𝓝 (1 - u⁻¹ * 0)) :=
      tendsto_const_nhds.sub (hqpow.const_mul u⁻¹)
    have h2 : Tendsto (fun N : ℕ =>
        (∏ n ∈ Finset.range N, sigmaNormFactorU q (u * q) n) * (1 - u * q)) atTop
        (𝓝 ((∏' n : ℕ, sigmaNormFactorU q (u * q) n) * (1 - u * q))) :=
      hPv.mul_const (1 - u * q)
    exact h2.mul h1
  have hR : Tendsto (fun N : ℕ =>
      (∏ n ∈ Finset.range N, sigmaNormFactorU q u n) * (1 - u * q ^ (N + 1)) *
        (1 - u⁻¹)) atTop
      (𝓝 ((∏' n : ℕ, sigmaNormFactorU q u n) * (1 - 0) * (1 - u⁻¹))) := by
    have hq1 : Tendsto (fun N : ℕ => u * q ^ (N + 1)) atTop (𝓝 0) := by
      have h : Tendsto (fun N : ℕ => q ^ N * q) atTop (𝓝 (0 * q)) := hqpow.mul_const q
      have h2 := h.const_mul u
      simpa [pow_succ] using h2
    have h1 : Tendsto (fun N : ℕ => 1 - u * q ^ (N + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hq1
    exact (hPu.mul h1).mul_const (1 - u⁻¹)
  have hlim := tendsto_nhds_unique
    (hL.congr' (Eventually.of_forall hstep)) hR
  simpa using hlim

/-- Exact complex sine algebra for the `τ`-shift
`sin(π(z+τ))(1 - u⁻¹) = -e^{-2πiz-πiτ} sin(πz)(1 - uq)` where `u = e^{2πiz}`,
`q = e^{2πiτ}`. -/
private lemma sin_pi_shift (z τ : ℂ) :
    Complex.sin ((Real.pi : ℂ) * (z + τ)) *
      (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹) =
      -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
          (Real.pi : ℂ) * Complex.I * τ) *
        Complex.sin ((Real.pi : ℂ) * z) *
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) := by
  set X : ℂ := Complex.exp ((Real.pi : ℂ) * z * Complex.I) with hX
  set Y : ℂ := Complex.exp ((Real.pi : ℂ) * τ * Complex.I) with hY
  have hXne : X ≠ 0 := by rw [hX]; exact Complex.exp_ne_zero _
  have hYne : Y ≠ 0 := by rw [hY]; exact Complex.exp_ne_zero _
  have hX2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) = X ^ 2 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * z =
        (Real.pi : ℂ) * z * Complex.I + (Real.pi : ℂ) * z * Complex.I by ring,
      Complex.exp_add, ← hX, pow_two]
  have hY2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ) = Y ^ 2 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * τ =
        (Real.pi : ℂ) * τ * Complex.I + (Real.pi : ℂ) * τ * Complex.I by ring,
      Complex.exp_add, ← hY, pow_two]
  have hsin_sum : Complex.sin ((Real.pi : ℂ) * (z + τ)) =
      (X⁻¹ * Y⁻¹ - X * Y) * Complex.I / 2 := by
    unfold Complex.sin
    have h1 : Complex.exp (-((Real.pi : ℂ) * (z + τ)) * Complex.I) = X⁻¹ * Y⁻¹ := by
      rw [show -((Real.pi : ℂ) * (z + τ)) * Complex.I =
          -(((Real.pi : ℂ) * z * Complex.I) + ((Real.pi : ℂ) * τ * Complex.I)) by ring,
        Complex.exp_neg, Complex.exp_add, mul_inv_rev]
      rw [← hX, ← hY]
      ring
    have h2 : Complex.exp (((Real.pi : ℂ) * (z + τ)) * Complex.I) = X * Y := by
      rw [show ((Real.pi : ℂ) * (z + τ)) * Complex.I =
          (Real.pi : ℂ) * z * Complex.I + (Real.pi : ℂ) * τ * Complex.I by ring,
        Complex.exp_add, ← hX, ← hY]
    rw [h1, h2]
  have hsin_z : Complex.sin ((Real.pi : ℂ) * z) = (X⁻¹ - X) * Complex.I / 2 := by
    unfold Complex.sin
    have h1 : Complex.exp (-((Real.pi : ℂ) * z) * Complex.I) = X⁻¹ := by
      rw [show -((Real.pi : ℂ) * z) * Complex.I =
          -(((Real.pi : ℂ) * z) * Complex.I) by ring, Complex.exp_neg, ← hX]
    have h2 : Complex.exp (((Real.pi : ℂ) * z) * Complex.I) = X := by rw [← hX]
    rw [h1, h2]
  have hexp_shift : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
      (Real.pi : ℂ) * Complex.I * τ) = (X ^ 2)⁻¹ * Y⁻¹ := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ =
        -(((Real.pi : ℂ) * z * Complex.I) + ((Real.pi : ℂ) * z * Complex.I)) +
          -((Real.pi : ℂ) * τ * Complex.I) := by ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_add,
      ← hX, ← hY, ← pow_two]
  have halg : ((X⁻¹ * Y⁻¹ - X * Y) * Complex.I / 2) * (1 - (X ^ 2)⁻¹) =
      -((X ^ 2)⁻¹ * Y⁻¹) * ((X⁻¹ - X) * Complex.I / 2) * (1 - X ^ 2 * Y ^ 2) := by
    have hX2ne : X ^ 2 ≠ 0 := pow_ne_zero 2 hXne
    have hY2ne : Y ^ 2 ≠ 0 := pow_ne_zero 2 hYne
    field_simp [hXne, hYne, hX2ne, hY2ne]
    ring
  rw [hsin_sum, hX2, hY2, hsin_z, hexp_shift]
  exact halg

/-- **Exact `τ`-quasi-periodicity of the normalized sigma product**:
for `0 < Im τ` and `q = e^{2πiτ}`,
`σ(z + τ) = -e^{-2πiz - πiτ} σ(z)`. -/
theorem sigmaNormProd_add_tau {τ z : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    sigmaNormProd q (z + τ) =
      -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
          (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q z := by
  have hqnorm : ‖q‖ < 1 := by
    rw [hq_eq]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * τ =
        ((2 : ℂ) * (Real.pi : ℂ) * τ) * Complex.I := by ring
    rw [harg, Complex.norm_exp_mul_I]
    have him : ((2 : ℂ) * (Real.pi : ℂ) * τ).im = 2 * Real.pi * τ.im := by
      simp [Complex.mul_im, Complex.mul_re]
    rw [him, Real.exp_lt_one_iff]
    have hpos : 0 < 2 * Real.pi * τ.im :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) hτ
    linarith
  have hq_ne : q ≠ 0 := by
    rw [hq_eq]
    exact Complex.exp_ne_zero _
  let u : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  let v : ℂ := u * q
  have hv_eq : v = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + τ)) := by
    simp only [v, u, hq_eq]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hσ_st : sigmaNormProd q (z + τ) =
      (Complex.sin ((Real.pi : ℂ) * (z + τ)) / (Real.pi : ℂ)) *
        (∏' n : ℕ, sigmaNormFactorU q v n) := by
    rw [sigmaNormProd_eq_tprod]
    have ht : (∏' n : ℕ, sigmaNormFactor q (z + τ) n) =
        ∏' n : ℕ, sigmaNormFactorU q v n := by
      refine tprod_congr fun n => ?_
      unfold sigmaNormFactor
      rw [← hv_eq]
    rw [ht]
  have hσ_z : sigmaNormProd q z =
      (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
        (∏' n : ℕ, sigmaNormFactorU q u n) := by
    rw [sigmaNormProd_eq_tprod]
    have ht : (∏' n : ℕ, sigmaNormFactor q z n) =
        ∏' n : ℕ, sigmaNormFactorU q u n := by
      refine tprod_congr fun n => ?_
      unfold sigmaNormFactor
      rfl
    rw [ht]
  have hP : (∏' n : ℕ, sigmaNormFactorU q v n) * (1 - v) =
      (∏' n : ℕ, sigmaNormFactorU q u n) * (1 - u⁻¹) := by
    simpa [v] using sigmaNormProd_tprod_shift hqnorm hq_ne hu
  have hs : Complex.sin ((Real.pi : ℂ) * (z + τ)) * (1 - u⁻¹) =
      -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
          (Real.pi : ℂ) * Complex.I * τ) *
        Complex.sin ((Real.pi : ℂ) * z) * (1 - v) := by
    have h0 := sin_pi_shift z τ
    rw [← hq_eq] at h0
    simpa [u, v] using h0
  have hmain : (Complex.sin ((Real.pi : ℂ) * (z + τ)) / (Real.pi : ℂ)) *
        (∏' n : ℕ, sigmaNormFactorU q v n) =
      -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
          (Real.pi : ℂ) * Complex.I * τ) *
        ((Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
          (∏' n : ℕ, sigmaNormFactorU q u n)) := by
    by_cases hv1 : 1 - v = 0
    · have hv_eq_one : v = 1 := by linear_combination -hv1
      have hsin0 : Complex.sin ((Real.pi : ℂ) * (z + τ)) = 0 := by
        rw [Complex.sin_eq_zero_iff]
        have hve : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + τ)) = 1 := by
          rw [← hv_eq, hv_eq_one]
        rw [Complex.exp_eq_one_iff] at hve
        obtain ⟨n, hn⟩ := hve
        refine ⟨n, ?_⟩
        have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          have h1 : (2 : ℂ) ≠ 0 := by norm_num
          have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
          exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
        have hzτ : z + τ = (n : ℂ) :=
          mul_left_cancel₀ hc (by
            rw [show (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) =
                (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
            exact hn)
        rw [hzτ]
        ring
      have huq : u * q = 1 := by simpa [v] using hv_eq_one
      have hu_ne : u ≠ 0 := hu
      have huinv : u⁻¹ = q := by
        calc u⁻¹ = u⁻¹ * (u * q) := by rw [huq, mul_one]
          _ = (u⁻¹ * u) * q := by ring
          _ = q := by rw [inv_mul_cancel₀ hu_ne, one_mul]
      have hPu0 : (∏' n : ℕ, sigmaNormFactorU q u n) = 0 := by
        have hsplit := tprod_eq_zero_mul' (f := fun n : ℕ => sigmaNormFactorU q u n)
          (multipliable_sigmaNormFactorU_succ hqnorm hu)
        rw [hsplit]
        have h0 : sigmaNormFactorU q u 0 = 0 := by
          rw [sigmaNormFactorU_eq_one_add hqnorm hu 0]
          have h1q : (1 - q) ≠ 0 := by
            simpa using one_sub_pow_succ_ne_zero hqnorm 0
          have hu_eq : u = q⁻¹ := by
            calc u = u * (q * q⁻¹) := by rw [mul_inv_cancel₀ hq_ne, mul_one]
              _ = (u * q) * q⁻¹ := by ring
              _ = q⁻¹ := by rw [huq, one_mul]
          have hval : (1 - u) * (1 - u⁻¹) * sigmaC q 0 = -1 := by
            rw [hu_eq, inv_inv]
            unfold sigmaC
            simp only [zero_add, pow_one]
            have h1q2 : (1 - q) ^ 2 ≠ 0 := pow_ne_zero 2 h1q
            field_simp [hq_ne, h1q, h1q2]
            ring
          rw [hval]
          ring
        rw [h0, zero_mul]
      rw [hsin0, hPu0]
      simp
    · have hcancel : Complex.sin ((Real.pi : ℂ) * (z + τ)) *
            (∏' n : ℕ, sigmaNormFactorU q v n) =
          -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
              (Real.pi : ℂ) * Complex.I * τ) *
            (Complex.sin ((Real.pi : ℂ) * z) *
              (∏' n : ℕ, sigmaNormFactorU q u n)) := by
        have hmul : (Complex.sin ((Real.pi : ℂ) * (z + τ)) *
              (∏' n : ℕ, sigmaNormFactorU q v n)) * (1 - v) =
            (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
                (Real.pi : ℂ) * Complex.I * τ) *
              (Complex.sin ((Real.pi : ℂ) * z) *
                (∏' n : ℕ, sigmaNormFactorU q u n))) * (1 - v) := by
          calc (Complex.sin ((Real.pi : ℂ) * (z + τ)) *
                (∏' n : ℕ, sigmaNormFactorU q v n)) * (1 - v)
              = Complex.sin ((Real.pi : ℂ) * (z + τ)) *
                  ((∏' n : ℕ, sigmaNormFactorU q v n) * (1 - v)) := by ring
            _ = Complex.sin ((Real.pi : ℂ) * (z + τ)) *
                  ((∏' n : ℕ, sigmaNormFactorU q u n) * (1 - u⁻¹)) := by rw [hP]
            _ = (Complex.sin ((Real.pi : ℂ) * (z + τ)) * (1 - u⁻¹)) *
                  (∏' n : ℕ, sigmaNormFactorU q u n) := by ring
            _ = (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
                    (Real.pi : ℂ) * Complex.I * τ) *
                  Complex.sin ((Real.pi : ℂ) * z) * (1 - v)) *
                  (∏' n : ℕ, sigmaNormFactorU q u n) := by rw [hs]
            _ = (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
                    (Real.pi : ℂ) * Complex.I * τ) *
                  (Complex.sin ((Real.pi : ℂ) * z) *
                    (∏' n : ℕ, sigmaNormFactorU q u n))) * (1 - v) := by ring
        exact mul_right_cancel₀ hv1 hmul
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      calc (Complex.sin ((Real.pi : ℂ) * (z + τ)) / (Real.pi : ℂ)) *
            (∏' n : ℕ, sigmaNormFactorU q v n)
          = (Complex.sin ((Real.pi : ℂ) * (z + τ)) *
              (∏' n : ℕ, sigmaNormFactorU q v n)) / (Real.pi : ℂ) := by
                rw [div_mul_eq_mul_div]
        _ = (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
                (Real.pi : ℂ) * Complex.I * τ) *
              (Complex.sin ((Real.pi : ℂ) * z) *
                (∏' n : ℕ, sigmaNormFactorU q u n))) / (Real.pi : ℂ) := by rw [hcancel]
        _ = -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
                (Real.pi : ℂ) * Complex.I * τ) *
              ((Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
                (∏' n : ℕ, sigmaNormFactorU q u n)) := by
                rw [div_mul_eq_mul_div, ← mul_div_assoc]
  rw [hσ_st, hσ_z]
  exact hmain

/-! ## 5. Cusp elliptic net, three-term identity and scale equivalence -/

/-- Explicit cusp-sine expression in terms of `w = exp(πiz)`:
`σ(z) = -(I / 2π)(w - w⁻¹)` at `q = 0`. -/
private lemma sigmaNormProd_zero_eq (z : ℂ) :
    sigmaNormProd 0 z =
      -(Complex.I / (2 * (Real.pi : ℂ))) *
        (Complex.exp ((Real.pi : ℂ) * z * Complex.I) -
          (Complex.exp ((Real.pi : ℂ) * z * Complex.I))⁻¹) := by
  rw [sigmaNormProd_cusp_zero]
  unfold Complex.sin
  have hneg : Complex.exp (-((Real.pi : ℂ) * z) * Complex.I) =
      (Complex.exp (((Real.pi : ℂ) * z) * Complex.I))⁻¹ := by
    rw [show -((Real.pi : ℂ) * z) * Complex.I =
        -(((Real.pi : ℂ) * z) * Complex.I) by ring, Complex.exp_neg]
  rw [hneg]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- **Cusp degeneration is an exact elliptic net**: for EVERY additive homomorphism
`L : A →+ ℂ`, `v ↦ σ_0(L v) = sin(π L v)/π` is a Stange elliptic net, obtained from
`isEllipticNet_nodal` plus `IsEllipticNet.const_mul`. -/
theorem isEllipticNet_sigmaNormProd_cusp {A : Type*} [AddCommGroup A] (L : A →+ ℂ) :
    IsEllipticNet (fun v => sigmaNormProd 0 (L v)) := by
  let u : A → ℂˣ := fun v =>
    Units.mk0 (Complex.exp ((Real.pi : ℂ) * L v * Complex.I)) (Complex.exp_ne_zero _)
  have hadd : ∀ x y : A, u (x + y) = u x * u y := by
    intro x y
    apply Units.ext
    simp only [u, Units.val_mk0, Units.val_mul]
    rw [map_add, show (Real.pi : ℂ) * (L x + L y) * Complex.I =
        (Real.pi : ℂ) * L x * Complex.I + (Real.pi : ℂ) * L y * Complex.I by ring,
      Complex.exp_add]
  let g : A → ℂ := fun v => (u v : ℂ) - ↑((u v)⁻¹ : ℂˣ)
  have hc : ∀ v : A, sigmaNormProd 0 (L v) =
      -(Complex.I / (2 * (Real.pi : ℂ))) * g v := by
    intro v
    rw [sigmaNormProd_zero_eq]
    simp [g, u, Units.val_mk0, Units.val_inv_eq_inv_val]
  have hnetg : IsEllipticNet g := by
    simpa [g] using isEllipticNet_nodal u hadd
  have hscaled : IsEllipticNet
      (fun v => -(Complex.I / (2 * (Real.pi : ℂ))) * g v) :=
    IsEllipticNet.const_mul hnetg _
  refine ⟨?_, ?_, ?_⟩
  · rw [L.map_zero]
    exact sigmaNormProd_zero 0
  · intro v
    rw [L.map_neg]
    exact sigmaNormProd_neg 0 (L v)
  · intro p q₁ r s
    have h := hscaled.recurrence p q₁ r s
    simp only [stangeExpr] at h ⊢
    rw [hc (p + q₁ + s), hc (p - q₁), hc (r + s), hc r,
      hc (q₁ + r + s), hc (q₁ - r), hc (p + s), hc p,
      hc (r + p + s), hc (r - p), hc (q₁ + s), hc q₁]
    exact h

/-- **Weierstrass three-term sigma identity** for `sigmaNormProd q`
(equivalent to divisor-class Weil reciprocity): for all `a b c d : ℂ`,
`σ(a+b)σ(a-b)σ(c+d)σ(c-d) + σ(b+c)σ(b-c)σ(a+d)σ(a-d) + σ(c+a)σ(c-a)σ(b+d)σ(b-d) = 0`. -/
def WeierstrassThreeTermIdentity (q : ℂ) : Prop :=
  ∀ a b c d : ℂ,
    sigmaNormProd q (a + b) * sigmaNormProd q (a - b) *
        sigmaNormProd q (c + d) * sigmaNormProd q (c - d) +
      sigmaNormProd q (b + c) * sigmaNormProd q (b - c) *
        sigmaNormProd q (a + d) * sigmaNormProd q (a - d) +
      sigmaNormProd q (c + a) * sigmaNormProd q (c - a) *
        sigmaNormProd q (b + d) * sigmaNormProd q (b - d) = 0

/-- Exact trigonometric product identity
`sin(π(x+y)) sin(π(x-y)) = sin²(πx) - sin²(πy)`. -/
private lemma sinPi_add_mul_sinPi_sub (x y : ℂ) :
    Complex.sin ((Real.pi : ℂ) * (x + y)) * Complex.sin ((Real.pi : ℂ) * (x - y)) =
      Complex.sin ((Real.pi : ℂ) * x) ^ 2 - Complex.sin ((Real.pi : ℂ) * y) ^ 2 := by
  have h1 : (Real.pi : ℂ) * (x + y) = (Real.pi : ℂ) * x + (Real.pi : ℂ) * y := by ring
  have h2 : (Real.pi : ℂ) * (x - y) = (Real.pi : ℂ) * x - (Real.pi : ℂ) * y := by ring
  rw [h1, h2, Complex.sin_add, Complex.sin_sub]
  have hcx := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * x)
  have hcy := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * y)
  linear_combination Complex.sin ((Real.pi : ℂ) * x) ^ 2 * hcy -
    Complex.sin ((Real.pi : ℂ) * y) ^ 2 * hcx

private lemma sigmaNorm_cusp_four (x y u v : ℂ) :
    sigmaNormProd 0 (x + y) * sigmaNormProd 0 (x - y) *
        sigmaNormProd 0 (u + v) * sigmaNormProd 0 (u - v) =
      ((Complex.sin ((Real.pi : ℂ) * x) ^ 2 -
          Complex.sin ((Real.pi : ℂ) * y) ^ 2) *
        (Complex.sin ((Real.pi : ℂ) * u) ^ 2 -
          Complex.sin ((Real.pi : ℂ) * v) ^ 2)) /
        (Real.pi : ℂ) ^ 4 := by
  rw [sigmaNormProd_cusp_zero, sigmaNormProd_cusp_zero,
    sigmaNormProd_cusp_zero, sigmaNormProd_cusp_zero]
  have hxy := sinPi_add_mul_sinPi_sub x y
  have huv := sinPi_add_mul_sinPi_sub u v
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpi4 : (Real.pi : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hpi
  field_simp [hpi, hpi4]
  calc Complex.sin ((Real.pi : ℂ) * (x + y)) * Complex.sin ((Real.pi : ℂ) * (x - y)) *
        Complex.sin ((Real.pi : ℂ) * (u + v)) * Complex.sin ((Real.pi : ℂ) * (u - v))
      = (Complex.sin ((Real.pi : ℂ) * (x + y)) * Complex.sin ((Real.pi : ℂ) * (x - y))) *
        (Complex.sin ((Real.pi : ℂ) * (u + v)) * Complex.sin ((Real.pi : ℂ) * (u - v))) := by
          ring
    _ = (Complex.sin ((Real.pi : ℂ) * x) ^ 2 -
          Complex.sin ((Real.pi : ℂ) * y) ^ 2) *
        (Complex.sin ((Real.pi : ℂ) * u) ^ 2 -
          Complex.sin ((Real.pi : ℂ) * v) ^ 2) := by rw [hxy, huv]

/-- **Unconditional cusp three-term identity** (`q = 0`): exact trigonometry,
zero assumptions. -/
theorem weierstrassThreeTermIdentity_cusp_zero : WeierstrassThreeTermIdentity 0 := by
  intro a b c d
  rw [sigmaNorm_cusp_four (x := a) (y := b) (u := c) (v := d),
    sigmaNorm_cusp_four (x := b) (y := c) (u := a) (v := d),
    sigmaNorm_cusp_four (x := c) (y := a) (u := b) (v := d)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpi4 : (Real.pi : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hpi
  field_simp [hpi, hpi4]
  ring

/-- **Weierstrass three-term identity ⇒ Stange elliptic net** (arbitrary rank and
arbitrary additive homomorphism `L : A →+ ℂ`). -/
theorem isEllipticNet_of_weierstrassThreeTerm {q : ℂ}
    (hW : WeierstrassThreeTermIdentity q) :
    ∀ (A : Type*) [AddCommGroup A], ∀ (L : A →+ ℂ),
      IsEllipticNet (fun v => sigmaNormProd q (L v)) := by
  intro A _ L
  refine ⟨?_, ?_, ?_⟩
  · rw [L.map_zero]
    exact sigmaNormProd_zero q
  · intro v
    rw [L.map_neg]
    exact sigmaNormProd_neg q (L v)
  · intro p q₁ r s
    have h := hW (L p + L s / 2) (L q₁ + L s / 2) (L r + L s / 2) (L s / 2)
    rw [show (L p + L s / 2) + (L q₁ + L s / 2) = L p + L q₁ + L s by ring,
        show (L p + L s / 2) - (L q₁ + L s / 2) = L p - L q₁ by ring,
        show (L q₁ + L s / 2) + (L r + L s / 2) = L q₁ + L r + L s by ring,
        show (L q₁ + L s / 2) - (L r + L s / 2) = L q₁ - L r by ring,
        show (L r + L s / 2) + (L p + L s / 2) = L r + L p + L s by ring,
        show (L r + L s / 2) - (L p + L s / 2) = L r - L p by ring,
        show (L r + L s / 2) + (L s / 2) = L r + L s by ring,
        show (L r + L s / 2) - (L s / 2) = L r by ring,
        show (L p + L s / 2) + (L s / 2) = L p + L s by ring,
        show (L p + L s / 2) - (L s / 2) = L p by ring,
        show (L q₁ + L s / 2) + (L s / 2) = L q₁ + L s by ring,
        show (L q₁ + L s / 2) - (L s / 2) = L q₁ by ring] at h
    simpa [stangeExpr] using h

/-- **Exponential quadratic factor is an exact Stange quadratic scaler**:
for any `c : ℂ` and additive `L : A →+ ℂ`,
`v ↦ exp(c · (L v)²)` is a quadratic scaling factor (Stange 2011, Section 2). -/
theorem isQuadraticScaler_exp_quad {A : Type*} [AddCommGroup A]
    (c : ℂ) (L : A →+ ℂ) :
    IsQuadraticScaler (fun v : A => Complex.exp (c * (L v) ^ 2)) := by
  constructor
  · intro v
    dsimp only; rw [L.map_neg, neg_sq]
  · intro p q r s
    simp only [map_add, map_sub]
    have hl : Complex.exp (c * (L p + L q + L s) ^ 2) *
        Complex.exp (c * (L p - L q) ^ 2) *
        Complex.exp (c * (L r + L s) ^ 2) *
        Complex.exp (c * (L r) ^ 2) =
        Complex.exp (c * ((L p + L q + L s) ^ 2 + (L p - L q) ^ 2 +
          (L r + L s) ^ 2 + (L r) ^ 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    have hr : Complex.exp (c * (L q + L r + L s) ^ 2) *
        Complex.exp (c * (L q - L r) ^ 2) *
        Complex.exp (c * (L p + L s) ^ 2) *
        Complex.exp (c * (L p) ^ 2) =
        Complex.exp (c * ((L q + L r + L s) ^ 2 + (L q - L r) ^ 2 +
          (L p + L s) ^ 2 + (L p) ^ 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [hl, hr]
    congr 1
    ring

/-- **Weierstrass sigma with exponential factor is an elliptic net**:
if `WeierstrassThreeTermIdentity q` holds, then for any `c : ℂ` and additive `L`,
`v ↦ exp(c · (L v)²) · σ_q(L v)` is a Stange elliptic net (`IsEllipticNet.scale`). -/
theorem isEllipticNet_weierstrassSigma_of_threeTerm {q : ℂ}
    (hW : WeierstrassThreeTermIdentity q) {A : Type*} [AddCommGroup A]
    (L : A →+ ℂ) (c : ℂ) :
    IsEllipticNet (fun v => Complex.exp (c * (L v) ^ 2) * sigmaNormProd q (L v)) :=
  (isEllipticNet_of_weierstrassThreeTerm hW A L).scale (isQuadraticScaler_exp_quad c L)

/-! ## 6. Exact Weierstrass normalization `σ'(0) = 1` -/

/-- General differentiation lemma for products `w ↦ ∏' n, (1 + w aₙ)` with
`∑ ‖aₙ‖ < ∞`: derivative at `0` equals `∑' aₙ`. -/
private lemma hasDerivAt_tprod_one_add {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ => ‖a n‖)) :
    HasDerivAt (fun w : ℂ => ∏' n : ℕ, (1 + w * a n)) (∑' n : ℕ, a n) 0 := by
  let P : ℂ → ℂ := fun w => ∏' n : ℕ, (1 + w * a n)
  have hmul : ∀ w : ℂ, Multipliable (fun n : ℕ => 1 + w * a n) := by
    intro w
    refine multipliable_one_add_of_summable ?_
    have h := ha.mul_left ‖w‖
    refine h.congr fun n => ?_
    rw [norm_mul]
  have hP0 : P 0 = 1 := by
    simp only [P, zero_mul, add_zero]
    exact tprod_one
  have htele : ∀ (N : ℕ) (w : ℂ),
      (∏ n ∈ Finset.range N, (1 + w * a n)) - 1 =
        w * ∑ n ∈ Finset.range N, a n *
          (∏ k ∈ Finset.range n, (1 + w * a k)) := by
    intro N w
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hPN : (∏ n ∈ Finset.range N, (1 + w * a n)) =
          1 + w * ∑ n ∈ Finset.range N, a n *
            (∏ k ∈ Finset.range n, (1 + w * a k)) := by
        rw [← ih]
        ring
      rw [hPN]
      ring
  let f : ℕ → ℂ → ℂ := fun n w => a n *
    ∏ k ∈ Finset.range n, (1 + w * a k)
  have hprod_lim : ∀ n : ℕ,
      Tendsto (fun w : ℂ => ∏ k ∈ Finset.range n, (1 + w * a k)) (𝓝[≠] 0) (𝓝 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlin : Tendsto (fun w : ℂ => 1 + w * a n) (𝓝[≠] 0) (𝓝 (1 + 0 * a n)) :=
        tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
      have hm := ih.mul hlin
      simpa [Finset.prod_range_succ] using hm
  have hpoint : ∀ n : ℕ, Tendsto (fun w : ℂ => f n w) (𝓝[≠] 0) (𝓝 (a n)) := by
    intro n
    have h := (hprod_lim n).const_mul (a n)
    simpa [f] using h
  let S : ℝ := ∑' n : ℕ, ‖a n‖
  let B : ℕ → ℝ := fun n => ‖a n‖ * Real.exp S
  have hB_sum : Summable B := by
    have h := ha.mul_left (Real.exp S)
    refine h.congr fun n => ?_
    exact mul_comm (Real.exp S) ‖a n‖
  have hbound_all : ∀ (w : ℂ), ‖w‖ ≤ 1 → ∀ n : ℕ, ‖f n w‖ ≤ B n := by
    intro w hw n
    have hprod_bound : ‖∏ k ∈ Finset.range n, (1 + w * a k)‖ ≤ Real.exp S := by
      calc ‖∏ k ∈ Finset.range n, (1 + w * a k)‖
          ≤ ∏ k ∈ Finset.range n, ‖1 + w * a k‖ := le_of_eq (norm_prod _ _)
        _ ≤ ∏ k ∈ Finset.range n, (1 + ‖w‖ * ‖a k‖) := by
            refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) (fun k _ => ?_)
            calc ‖1 + w * a k‖ ≤ ‖(1 : ℂ)‖ + ‖w * a k‖ := norm_add_le _ _
              _ = 1 + ‖w‖ * ‖a k‖ := by rw [norm_one, norm_mul]
        _ ≤ ∏ k ∈ Finset.range n, Real.exp (‖w‖ * ‖a k‖) := by
            refine Finset.prod_le_prod₀ (fun k _ => by positivity) (fun k _ => ?_)
            have h := Real.add_one_le_exp (‖w‖ * ‖a k‖)
            linarith
        _ = Real.exp (∑ k ∈ Finset.range n, ‖w‖ * ‖a k‖) := by
            rw [Real.exp_sum]
        _ ≤ Real.exp S := by
            apply Real.exp_le_exp.mpr
            calc ∑ k ∈ Finset.range n, ‖w‖ * ‖a k‖
                = ‖w‖ * ∑ k ∈ Finset.range n, ‖a k‖ := by rw [Finset.mul_sum]
              _ ≤ 1 * ∑ k ∈ Finset.range n, ‖a k‖ := by
                  have hs : 0 ≤ ∑ k ∈ Finset.range n, ‖a k‖ :=
                    Finset.sum_nonneg fun k _ => norm_nonneg _
                  exact mul_le_mul_of_nonneg_right hw hs
              _ = ∑ k ∈ Finset.range n, ‖a k‖ := one_mul _
              _ ≤ ∑' k : ℕ, ‖a k‖ :=
                  Summable.sum_le_tsum (Finset.range n)
                    (fun k _ => norm_nonneg _) ha
              _ = S := rfl
    calc ‖f n w‖ = ‖a n‖ * ‖∏ k ∈ Finset.range n, (1 + w * a k)‖ := by
          simp [f]
      _ ≤ ‖a n‖ * Real.exp S :=
          mul_le_mul_of_nonneg_left hprod_bound (norm_nonneg _)
      _ = B n := rfl
  have hlim_sum : Tendsto (fun w : ℂ => ∑' n : ℕ, f n w) (𝓝[≠] 0)
      (𝓝 (∑' n : ℕ, a n)) := by
    refine tendsto_tsum_of_dominated_convergence hB_sum hpoint ?_
    have hball : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds (ball_mem_nhds 0 one_pos)
    filter_upwards [hball] with w hw
    have hw' : ‖w‖ ≤ 1 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
    exact hbound_all w hw'
  have hquot : ∀ᶠ w : ℂ in 𝓝[≠] 0, (P w - 1) / w = ∑' n : ℕ, f n w := by
    have hball : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds (ball_mem_nhds 0 one_pos)
    filter_upwards [hball, self_mem_nhdsWithin] with w hw hwne
    have hw' : ‖w‖ ≤ 1 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
    have hsum_f : Summable (fun n : ℕ => f n w) :=
      Summable.of_norm_bounded hB_sum (hbound_all w hw')
    have hPw : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1 + w * a n)) atTop
        (𝓝 (P w)) := (hmul w).hasProd.tendsto_prod_nat
    have hL : Tendsto (fun N : ℕ =>
        ((∏ n ∈ Finset.range N, (1 + w * a n)) - 1) / w) atTop
        (𝓝 ((P w - 1) / w)) :=
      (hPw.sub tendsto_const_nhds).div_const w
    have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n w) atTop
        (𝓝 (∑' n : ℕ, f n w)) := hsum_f.hasSum.tendsto_sum_nat
    have heq : ∀ N : ℕ,
        ((∏ n ∈ Finset.range N, (1 + w * a n)) - 1) / w =
          ∑ n ∈ Finset.range N, f n w := by
      intro N
      rw [htele N w, mul_div_cancel_left₀ _ hwne]
    have hlim := tendsto_nhds_unique (hL.congr' (Eventually.of_forall heq)) hR
    exact hlim
  have hfinal : Tendsto (fun w : ℂ => (P w - 1) / w) (𝓝[≠] 0)
      (𝓝 (∑' n : ℕ, a n)) := hlim_sum.congr' (hquot.mono fun _ h => h.symm)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hfinal.congr' ?_
  filter_upwards with t
  change (P t - 1) / t = t⁻¹ • (P (0 + t) - P 0)
  rw [zero_add, hP0, div_eq_mul_inv, smul_eq_mul]
  ring

/-- **Exact Weierstrass normalization `σ'(0) = 1`** for every `‖q‖ < 1`. -/
theorem hasDerivAt_sigmaNormProd_zero {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (sigmaNormProd q) 1 0 := by
  let c : ℕ → ℂ := fun n => 4 * sigmaC q n
  have hc_sum : Summable (fun n : ℕ => ‖c n‖) := by
    have h := (summable_norm_sigmaC hq).mul_left (4 : ℝ)
    refine h.congr fun n => ?_
    simp [c]
  have hG : HasDerivAt (fun w : ℂ => ∏' n : ℕ, (1 + w * c n)) (∑' n : ℕ, c n) 0 :=
    hasDerivAt_tprod_one_add hc_sum
  have hsin1 : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z)) (Real.pi : ℂ) 0 := by
    have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) 0 := by
      have h := HasDerivAt.const_mul (Real.pi : ℂ) (hasDerivAt_id (0 : ℂ))
      simpa using h
    have h := HasDerivAt.comp (0 : ℂ) (Complex.hasDerivAt_sin ((Real.pi : ℂ) * 0)) hlin
    convert h using 1
    · rfl
    · simp
  have hsin2 : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) ^ 2) 0 0 := by
    have h := HasDerivAt.mul hsin1 hsin1
    convert h using 1; ext z; exact sq _ ; simp [Complex.sin_zero]
  have hsin_div : HasDerivAt
      (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) 1 0 := by
    have h := HasDerivAt.div_const hsin1 (Real.pi : ℂ)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    simpa [div_self hpi] using h
  have hG' : HasDerivAt (fun w : ℂ => ∏' n : ℕ, (1 + w * c n)) (∑' n : ℕ, c n)
      (Complex.sin ((Real.pi : ℂ) * 0) ^ 2) := by
    simpa using hG
  have hcomp : HasDerivAt
      (fun z : ℂ => ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * c n)) 0 0 := by
    have h := HasDerivAt.comp (0 : ℂ) hG' hsin2
    convert h using 1
    · rfl
    · simp
  have hP : ∀ z : ℂ, (∏' n : ℕ, sigmaNormFactor q z n) =
      ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * c n) := by
    intro z
    refine tprod_congr fun n => ?_
    change sigmaNormFactor q z n =
      1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * (4 * sigmaC q n)
    exact sigmaNormFactor_eq_one_add hq z n
  have hσ : ∀ z : ℂ, sigmaNormProd q z =
      (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
        ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * c n) := by
    intro z
    rw [sigmaNormProd_eq_tprod, hP z]
  have hG0 : (∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * 0) ^ 2 * c n)) = 1 := by
    have hone : ∀ n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * 0) ^ 2 * c n) = 1 := by
      intro n
      simp [Complex.sin_zero]
    simp_rw [hone]
    exact tprod_one
  have hprod := HasDerivAt.mul hsin_div hcomp
  have hfeq : (fun z : ℂ => sigmaNormProd q z) = fun z : ℂ =>
      (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
        ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * c n) := by
    funext z
    exact hσ z
  change HasDerivAt (fun z : ℂ => sigmaNormProd q z) 1 0; rw [hfeq]
  convert hprod using 1
  simp [Complex.sin_zero]

/-! ## 7. Factorization `theta1Prod ↔ theta1Deriv ↔ sigmaNormProd` -/

/-- **Exact factorization** of the unnormalized Jacobi `θ₁` product by the
normalized sigma product:
`θ₁(z, τ) = 2 q8 jacobiDerivSeries(q) · (π σ(z))`. -/
theorem theta1Prod_eq_mul_sigmaNormProd {q q8 z : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    theta1Prod q q8 z =
      2 * q8 * jacobiDerivSeries q * ((Real.pi : ℂ) * sigmaNormProd q z) := by
  have hqnorm : ‖q‖ < 1 := by simpa [mem_ball, dist_zero_right] using hq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hA_mul : Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) :=
    multipliable_one_sub_pow_succ hqnorm
  have hA3_mul : Multipliable (fun n : ℕ => (1 - q ^ (n + 1)) ^ 3) := by
    have h := hA_mul.mul (hA_mul.mul hA_mul)
    refine h.congr fun n => ?_
    ring
  have hD_mul : Multipliable (fun n : ℕ => sigmaNormFactor q z n) :=
    multipliable_sigmaNormFactor hqnorm z
  have h_exp_neg : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * z =
        -(2 * (Real.pi : ℂ) * Complex.I * z) by ring, Complex.exp_neg]
  have hAB : ∀ n : ℕ,
      (1 - q ^ (n + 1)) *
        ((1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * q ^ (n + 1)) *
         (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ * q ^ (n + 1))) =
      sigmaNormFactor q z n * (1 - q ^ (n + 1)) ^ 3 := by
    intro n
    simp only [sigmaNormFactor, sigmaNormFactorU]
    have hne : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_succ_ne_zero hqnorm n
    have hne2 : (1 - q ^ (n + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    field_simp [hne, hne2]
  have hprod_eq :
      (∏' n : ℕ, (1 - q ^ (n + 1)) *
        ((1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * q ^ (n + 1)) *
         (1 - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) * q ^ (n + 1)))) =
      ∏' n : ℕ, sigmaNormFactor q z n * (1 - q ^ (n + 1)) ^ 3 := by
    refine tprod_congr fun n => ?_
    rw [h_exp_neg]
    exact hAB n
  have hsplit : (∏' n : ℕ, sigmaNormFactor q z n * (1 - q ^ (n + 1)) ^ 3) =
      (∏' n : ℕ, sigmaNormFactor q z n) *
        (∏' n : ℕ, (1 - q ^ (n + 1)) ^ 3) :=
    hD_mul.tprod_mul hA3_mul
  have hpow : (∏' n : ℕ, (1 - q ^ (n + 1)) ^ 3) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3 :=
    hA_mul.tprod_pow 3
  have heuler : (∏' n : ℕ, (1 - q ^ (n + 1))) = eulerPhi q := rfl
  have hJ : jacobiDerivSeries q = eulerPhi q ^ 3 :=
    jacobiTripleProductDeriv_proved q hq
  have hsinP : Complex.sin ((Real.pi : ℂ) * z) *
      (∏' n : ℕ, sigmaNormFactor q z n) =
      (Real.pi : ℂ) * sigmaNormProd q z := by
    rw [sigmaNormProd_eq_tprod]
    calc Complex.sin ((Real.pi : ℂ) * z) * ∏' n : ℕ, sigmaNormFactor q z n
        = (Complex.sin ((Real.pi : ℂ) * z) *
            (∏' n : ℕ, sigmaNormFactor q z n) / (Real.pi : ℂ)) *
            (Real.pi : ℂ) := by
              rw [div_mul_cancel₀ _ hpi]
      _ = ((Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
            ∏' n : ℕ, sigmaNormFactor q z n) * (Real.pi : ℂ) := by
              conv_rhs => rw [div_mul_eq_mul_div]
      _ = (Real.pi : ℂ) * ((Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
            ∏' n : ℕ, sigmaNormFactor q z n) := by ring
  unfold theta1Prod
  rw [hprod_eq, hsplit, hpow, heuler, ← hJ]
  calc 2 * q8 * Complex.sin ((Real.pi : ℂ) * z) *
        ((∏' n : ℕ, sigmaNormFactor q z n) * jacobiDerivSeries q)
      = 2 * q8 * (Complex.sin ((Real.pi : ℂ) * z) *
          (∏' n : ℕ, sigmaNormFactor q z n)) * jacobiDerivSeries q := by ring
    _ = 2 * q8 * ((Real.pi : ℂ) * sigmaNormProd q z) *
          jacobiDerivSeries q := by rw [hsinP]
    _ = 2 * q8 * jacobiDerivSeries q *
          ((Real.pi : ℂ) * sigmaNormProd q z) := by ring

/-- **Derivative of `theta1Prod` at `0`**:
`θ₁'(0) = 2π q8 jacobiDerivSeries(q)`. -/
theorem hasDerivAt_theta1Prod_zero {q q8 : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (theta1Prod q q8)
      (2 * (Real.pi : ℂ) * q8 * jacobiDerivSeries q) 0 := by
  have hqnorm : ‖q‖ < 1 := by simpa [mem_ball, dist_zero_right] using hq
  have hσ : HasDerivAt (sigmaNormProd q) 1 0 := hasDerivAt_sigmaNormProd_zero hqnorm
  let C : ℂ := 2 * q8 * jacobiDerivSeries q * (Real.pi : ℂ)
  have hC : HasDerivAt (fun z : ℂ => C * sigmaNormProd q z) C 0 := by
    have h := HasDerivAt.const_mul C hσ
    simpa using h
  have hfun : (fun z : ℂ => theta1Prod q q8 z) =
      (fun z : ℂ => C * sigmaNormProd q z) := by
    funext z
    rw [theta1Prod_eq_mul_sigmaNormProd hq]
    dsimp [C]
    ring
  have hCeq : C = 2 * (Real.pi : ℂ) * q8 * jacobiDerivSeries q := by
    dsimp [C]
    ring
  change HasDerivAt (fun z : ℂ => theta1Prod q q8 z) _ 0; rw [hfun, ← hCeq]
  exact hC

/-- `deriv theta1Prod 0 = 2π q8 jacobiDerivSeries q`. -/
theorem deriv_theta1Prod_zero {q q8 : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    deriv (theta1Prod q q8) 0 =
      2 * (Real.pi : ℂ) * q8 * jacobiDerivSeries q :=
  (hasDerivAt_theta1Prod_zero hq).deriv

/-- **`theta1Prod` is the derivative-normalized sigma product**:
`θ₁(z, τ) = θ₁'(0, τ) · σ(z)` (literally `w(z) = θ₁(z,τ)/θ₁'(0,τ)`). -/
theorem theta1Prod_eq_deriv_mul_sigmaNormProd {q q8 z : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    theta1Prod q q8 z = deriv (theta1Prod q q8) 0 * sigmaNormProd q z := by
  rw [theta1Prod_eq_mul_sigmaNormProd hq, deriv_theta1Prod_zero hq]
  ring

/-- **Jacobi derivative formula in `theta1Prod` form**:
for `q ∈ ball 0 1` and `q8 ^ 8 = q`,
`(θ₁'(0) / π)⁸ = 256 · Δ(q)`, citing
`JacobiDerivative.theta1_deriv_pow_eight_eq_256_discriminant_uncond`. -/
theorem theta1Prod_deriv_zero_pow_eight_eq_256_discriminant {q q8 : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) 1) (hq8 : q8 ^ 8 = q) :
    (deriv (theta1Prod q q8) 0 / (Real.pi : ℂ)) ^ 8 =
      256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [deriv_theta1Prod_zero hq]
  have hdiv : 2 * (Real.pi : ℂ) * q8 * jacobiDerivSeries q / (Real.pi : ℂ) =
      2 * q8 * jacobiDerivSeries q := by
    field_simp [hπ]
  rw [hdiv]
  exact theta1_deriv_pow_eight_eq_256_discriminant_uncond hq hq8

/-! ## 8. Vélu `FourFactorVeluLink` comparison with the theta-1 8th-power ratio -/

/-- **`FourFactorVeluLink` ↔ theta-1 8th-root ratio over `ℂ`**.
When `E : y² = x³ + a x + b` and its Vélu codomain `E'` are uniformized over `ℂ`
by `q, q' ∈ ball 0 1` (encoded by the two `shortDelta = 256 Δ(q)` identification
hypotheses), the manuscript link
`c₄² = ℓ⁻⁸ · Δ(E') / Δ(E)` reads exactly as the 8th power of the normalized
derivative ratio:
`c₄² = (ℓ⁻¹ · (θ₁'(0, q') / π) / (θ₁'(0, q) / π))⁸`,
and consequently `c₄ = ±(ℓ⁻¹ · θ₁'(0, q') / θ₁'(0, q))⁴`. -/
theorem fourFactorVeluLink_theta1_ratio (h : FourFactorVeluLink ℂ)
    {q q' q8 q8' : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) 1) (hq' : q' ∈ Metric.ball (0 : ℂ) 1)
    (hq8 : q8 ^ 8 = q) (hq8' : q8' ^ 8 = q')
    (hE : shortDelta h.a h.b =
      256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q)
    (hE' : shortDelta h.a' h.b' =
      256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q') :
    let r1 : ℂ := deriv (theta1Prod q q8) 0 / (Real.pi : ℂ)
    let r2 : ℂ := deriv (theta1Prod q' q8') 0 / (Real.pi : ℂ)
    h.c4 ^ 2 = (h.ell⁻¹ * (r2 / r1)) ^ 8 ∧
      (h.c4 = (h.ell⁻¹ * (r2 / r1)) ^ 4 ∨
        h.c4 = -((h.ell⁻¹ * (r2 / r1)) ^ 4)) := by
  dsimp only
  set r1 : ℂ := deriv (theta1Prod q q8) 0 / (Real.pi : ℂ) with hr1
  set r2 : ℂ := deriv (theta1Prod q' q8') 0 / (Real.pi : ℂ) with hr2
  have h1 : r1 ^ 8 = shortDelta h.a h.b := by
    rw [hr1, hE]
    exact theta1Prod_deriv_zero_pow_eight_eq_256_discriminant hq hq8
  have h2 : r2 ^ 8 = shortDelta h.a' h.b' := by
    rw [hr2, hE']
    exact theta1Prod_deriv_zero_pow_eight_eq_256_discriminant hq' hq8'
  have hsq : h.c4 ^ 2 = (h.ell⁻¹ * (r2 / r1)) ^ 8 := by
    rw [h.c4_sq_eq, ← h1, ← h2]; rw [hr1, hr2]; ring
  have hsq' : h.c4 ^ 2 = ((h.ell⁻¹ * (r2 / r1)) ^ 4) ^ 2 := by
    rw [hsq, ← pow_mul]
  exact ⟨hsq, sq_eq_sq_iff_eq_or_eq_neg.mp hsq'⟩

/-! ## 9. Unconditional Weierstrass three-term identity for all `‖q‖ < 1`
(via the doubly-periodic Liouville theorem on the fundamental parallelogram) -/

/-- Period lattice `Λ_τ = ℤ + ℤτ`. -/
private def InLattice (τ z : ℂ) : Prop :=
  ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ

private lemma InLattice.zero (τ : ℂ) : InLattice τ 0 :=
  ⟨0, 0, by simp⟩

private lemma InLattice.add {τ z w : ℂ} (hz : InLattice τ z) (hw : InLattice τ w) :
    InLattice τ (z + w) := by
  rcases hz with ⟨m₁, n₁, rfl⟩
  rcases hw with ⟨m₂, n₂, rfl⟩
  exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩

private lemma InLattice.sub {τ z w : ℂ} (hz : InLattice τ z) (hw : InLattice τ w) :
    InLattice τ (z - w) := by
  rcases hz with ⟨m₁, n₁, rfl⟩
  rcases hw with ⟨m₂, n₂, rfl⟩
  exact ⟨m₁ - m₂, n₁ - n₂, by push_cast; ring⟩

private lemma InLattice.neg {τ z : ℂ} (hz : InLattice τ z) : InLattice τ (-z) := by
  rcases hz with ⟨m, n, rfl⟩
  exact ⟨-m, -n, by push_cast; ring⟩

/-- For `0 < Im τ`, `q = e^{2πiτ}` satisfies `‖q‖ < 1`. -/
private lemma norm_exp_two_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)‖ < 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * τ =
      ((2 : ℂ) * (Real.pi : ℂ) * τ) * Complex.I := by ring
  rw [harg, Complex.norm_exp_mul_I]
  have him : ((2 : ℂ) * (Real.pi : ℂ) * τ).im = 2 * Real.pi * τ.im := by
    simp [Complex.mul_im, Complex.mul_re]
  rw [him, Real.exp_lt_one_iff]
  have hpos : 0 < 2 * Real.pi * τ.im :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) hτ
  linarith

/-- Every nonzero `q` in the open unit disc has a period `τ` with `0 < Im τ`
and `q = e^{2πiτ}`. -/
private lemma exists_tau_of_mem_ball_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ τ : ℂ, 0 < τ.im ∧ q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ) := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have h1 : (2 : ℂ) ≠ 0 := by norm_num
    have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
  let τ : ℂ := Complex.log q / (2 * (Real.pi : ℂ) * Complex.I)
  refine ⟨τ, ?_, ?_⟩
  · have hτeq : τ = -(Complex.I * Complex.log q) / (2 * (Real.pi : ℂ)) := by
      dsimp only [τ]
      field_simp [hc, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hτeq]
    have hre : (Complex.log q).re = Real.log ‖q‖ := Complex.log_re q
    have hlog_neg : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq
    have him : (-(Complex.I * Complex.log q) / (2 * (Real.pi : ℂ))).im =
        -Real.log ‖q‖ / (2 * Real.pi) := by
      have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.div_ofReal_im, Complex.neg_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, hre]
    rw [him]
    exact div_pos (neg_pos.mpr hlog_neg) (mul_pos (by norm_num) Real.pi_pos)
  · have hmul : 2 * (Real.pi : ℂ) * Complex.I * τ = Complex.log q := by
      dsimp only [τ]
      exact mul_div_cancel₀ _ hc
    rw [hmul, Complex.exp_log hq0]

/-- Entireness of `w ↦ ∏' n, (1 + w * a n)` when `∑ ‖a n‖ < ∞`. -/
private lemma differentiable_tprod_one_add {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ => ‖a n‖)) :
    Differentiable ℂ (fun w : ℂ => ∏' n : ℕ, (1 + w * a n)) := by
  intro w₀
  let R : ℝ := ‖w₀‖ + 1
  have hR : 0 < R := by positivity
  have hu : Summable (fun n : ℕ => R * ‖a n‖) := ha.mul_left R
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ w ∈ Metric.ball (0 : ℂ) R,
      ‖w * a n‖ ≤ R * ‖a n‖ := by
    refine Eventually.of_forall fun n w hw => ?_
    rw [norm_mul]
    have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
    exact mul_le_mul_of_nonneg_right hwR (norm_nonneg _)
  have hcts : ∀ n : ℕ, ContinuousOn (fun w : ℂ => w * a n) (Metric.ball (0 : ℂ) R) :=
    fun n => (continuous_id.mul continuous_const).continuousOn
  have hloc := hu.hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball hbound hcts
  have htend := hloc.tendstoLocallyUniformlyOn_finsetRange
  have hF : ∀ᶠ N : ℕ in atTop,
      DifferentiableOn ℂ (fun w : ℂ => ∏ n ∈ Finset.range N, (1 + w * a n))
        (Metric.ball (0 : ℂ) R) :=
    Eventually.of_forall fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        simp_rw [Finset.prod_range_succ]
        exact ih.mul (((differentiable_const (1 : ℂ)).add (differentiable_id.mul_const (a N))).differentiableOn)
  have hdiffOn : DifferentiableOn ℂ (fun w : ℂ => ∏' n : ℕ, (1 + w * a n))
      (Metric.ball (0 : ℂ) R) :=
    htend.differentiableOn hF Metric.isOpen_ball
  have hw₀ : w₀ ∈ Metric.ball (0 : ℂ) R := by
    simp [mem_ball, dist_zero_right, R]
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hw₀)

/-- **Entireness of `sigmaNormProd q`** for every `‖q‖ < 1`. -/
theorem differentiable_sigmaNormProd {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (sigmaNormProd q) := by
  let c : ℕ → ℂ := fun n => 4 * sigmaC q n
  have hc_sum : Summable (fun n : ℕ => ‖c n‖) := by
    have h := (summable_norm_sigmaC hq).mul_left (4 : ℝ)
    refine h.congr fun n => ?_
    simp [c]
  have hG : Differentiable ℂ (fun w : ℂ => ∏' n : ℕ, (1 + w * c n)) :=
    differentiable_tprod_one_add hc_sum
  have hsin : Differentiable ℂ (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z)) :=
    Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))
  have hsin_div : Differentiable ℂ (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) :=
    hsin.div_const (Real.pi : ℂ)
  have hsin_sq : Differentiable ℂ (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) ^ 2) :=
    hsin.pow 2
  have hfeq : sigmaNormProd q = fun z : ℂ =>
      (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
        ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * c n) := by
    funext z
    rw [sigmaNormProd_eq_tprod]
    congr 1
    refine tprod_congr fun n => ?_
    exact sigmaNormFactor_eq_one_add hq z n
  rw [hfeq]
  exact hsin_div.mul (hG.comp hsin_sq)

private lemma sigmaNormProd_sub_one (q z : ℂ) :
    sigmaNormProd q (z - 1) = -sigmaNormProd q z := by
  have h := sigmaNormProd_add_one q (z - 1)
  rw [sub_add_cancel] at h
  linear_combination h

private lemma sigmaNormProd_sub_tau {τ z : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    sigmaNormProd q (z - τ) =
      -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z -
          (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q z := by
  have h := sigmaNormProd_add_tau (τ := τ) (z := z - τ) hτ hq_eq
  rw [sub_add_cancel] at h
  have hmul : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ) = 1 := by
    rw [← Complex.exp_add]
    have : (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) +
        (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ) = 0 := by ring
    rw [this, Complex.exp_zero]
  calc sigmaNormProd q (z - τ)
      = 1 * sigmaNormProd q (z - τ) := (one_mul _).symm
    _ = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ)) *
          sigmaNormProd q (z - τ) := by rw [hmul]
    _ = -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
          (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ) *
            sigmaNormProd q (z - τ)) := by ring
    _ = -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
          sigmaNormProd q z := by rw [← h]

/-- Full lattice quasi-periodicity of `sigmaNormProd q`: for every `ω = m + nτ ∈ Λ_τ`,
`σ(z + ω) = c * exp(k * z) * σ(z)` with `c ≠ 0`. -/
private lemma sigmaNormProd_add_lattice {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (m n : ℤ) :
    ∃ c k : ℂ, c ≠ 0 ∧
      ∀ z : ℂ, sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ)) =
        c * Complex.exp (k * z) * sigmaNormProd q z := by
  have hm : ∀ (m : ℤ), ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, sigmaNormProd q (z + (m : ℂ)) = c * sigmaNormProd q z := by
    intro m
    induction m using Int.induction_on with
    | zero => exact ⟨1, one_ne_zero, fun z => by simp⟩
    | succ m ih =>
      rcases ih with ⟨c, hc, hfac⟩
      refine ⟨-c, neg_ne_zero.mpr hc, fun z => ?_⟩
      rw [show z + (((m : ℤ) + 1 : ℤ) : ℂ) = (z + ((m : ℤ) : ℂ)) + 1 by push_cast; ring,
        sigmaNormProd_add_one, hfac z]
      ring
    | pred m ih =>
      rcases ih with ⟨c, hc, hfac⟩
      refine ⟨-c, neg_ne_zero.mpr hc, fun z => ?_⟩
      rw [show z + ((-(m : ℤ) - 1 : ℤ) : ℂ) = (z + ((-(m : ℤ) : ℤ) : ℂ)) - 1 by push_cast; ring,
        sigmaNormProd_sub_one, hfac z]
      ring
  have hn : ∀ (n : ℤ), ∃ c k : ℂ, c ≠ 0 ∧
      ∀ z : ℂ, sigmaNormProd q (z + (n : ℂ) * τ) = c * Complex.exp (k * z) * sigmaNormProd q z := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, fun z => by simp⟩
    | succ n ih =>
      rcases ih with ⟨c, k, hc, hfac⟩
      refine ⟨-c * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) : ℂ) * τ) -
          (Real.pi : ℂ) * Complex.I * τ), k - 2 * (Real.pi : ℂ) * Complex.I, ?_, fun z => ?_⟩
      · exact mul_ne_zero (neg_ne_zero.mpr hc) (Complex.exp_ne_zero _)
      · rw [show z + (((n : ℤ) + 1 : ℤ) : ℂ) * τ = (z + ((n : ℤ) : ℂ) * τ) + τ by push_cast; ring,
          sigmaNormProd_add_tau hτ hq_eq]
        rw [hfac z]
        have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z + ((n : ℤ) : ℂ) * τ) -
            (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z) =
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) *
            Complex.exp ((k - 2 * (Real.pi : ℂ) * Complex.I) * z) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        calc -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z + ((n : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) * (c * Complex.exp (k * z) * sigmaNormProd q z)
            = -c * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z + ((n : ℤ) : ℂ) * τ) -
                (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z)) * sigmaNormProd q z := by ring
          _ = -c * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) : ℂ) * τ) -
                (Real.pi : ℂ) * Complex.I * τ) *
              Complex.exp ((k - 2 * (Real.pi : ℂ) * Complex.I) * z)) * sigmaNormProd q z := by rw [hexp]
          _ = _ := by ring
    | pred n ih =>
      rcases ih with ⟨c, k, hc, hfac⟩
      refine ⟨-c * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((-(n : ℤ) : ℤ) : ℂ) * τ) -
          (Real.pi : ℂ) * Complex.I * τ), k + 2 * (Real.pi : ℂ) * Complex.I, ?_, fun z => ?_⟩
      · exact mul_ne_zero (neg_ne_zero.mpr hc) (Complex.exp_ne_zero _)
      · rw [show z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ = (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) - τ by push_cast; ring,
          sigmaNormProd_sub_tau hτ hq_eq]
        rw [hfac z]
        have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) -
            (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((-(n : ℤ) : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) *
            Complex.exp ((k + 2 * (Real.pi : ℂ) * Complex.I) * z) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        calc -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) * (c * Complex.exp (k * z) * sigmaNormProd q z)
            = -c * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) -
                (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z)) * sigmaNormProd q z := by ring
          _ = -c * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((-(n : ℤ) : ℤ) : ℂ) * τ) -
                (Real.pi : ℂ) * Complex.I * τ) *
              Complex.exp ((k + 2 * (Real.pi : ℂ) * Complex.I) * z)) * sigmaNormProd q z := by rw [hexp]
          _ = _ := by ring
  rcases hm m with ⟨cm, hcm, hfm⟩
  rcases hn n with ⟨cn, kn, hcn, hfn⟩
  refine ⟨cn * cm * Complex.exp (kn * (m : ℂ)), kn,
    mul_ne_zero (mul_ne_zero hcn hcm) (Complex.exp_ne_zero _), fun z => ?_⟩
  rw [show z + ((m : ℂ) + (n : ℂ) * τ) = (z + (m : ℂ)) + (n : ℂ) * τ by ring,
    hfn (z + (m : ℂ)), hfm z, show kn * (z + (m : ℂ)) = kn * (m : ℂ) + kn * z by ring,
    Complex.exp_add]
  ring

/-- **Exact zero set of `sigmaNormProd q`**: `σ(z) = 0 ↔ z ∈ ℤ + ℤτ`. -/
private lemma sigmaNormProd_eq_zero_iff {τ z : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    sigmaNormProd q z = 0 ↔ InLattice τ z := by
  have hqnorm : ‖q‖ < 1 := hq_eq ▸ norm_exp_two_pi_I_mul_lt_one hτ
  constructor
  · intro hz
    rw [sigmaNormProd_eq_tprod] at hz
    rcases mul_eq_zero.mp hz with hsin | htprod
    · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hs0 : Complex.sin ((Real.pi : ℂ) * z) = 0 := (div_eq_zero_iff.mp hsin).resolve_right hpi
      rw [Complex.sin_eq_zero_iff] at hs0
      rcases hs0 with ⟨m, hm⟩
      exact ⟨m, 0, mul_left_cancel₀ hpi (by simpa [mul_comm] using hm)⟩
    · by_contra hnot
      have hfac_ne : ∀ n : ℕ, 1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * (4 * sigmaC q n) ≠ 0 := by
        intro n h0
        rw [← sigmaNormFactor_eq_one_add hqnorm z n] at h0
        simp only [sigmaNormFactor, sigmaNormFactorU] at h0
        have hden : (1 - q ^ (n + 1)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (one_sub_pow_succ_ne_zero hqnorm n)
        have hnum : (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * q ^ (n + 1)) *
            (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ * q ^ (n + 1)) = 0 :=
          (div_eq_zero_iff.mp h0).resolve_right hden
        have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          have h1 : (2 : ℂ) ≠ 0 := by norm_num
          have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
          exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
        have hqn : q ^ (n + 1) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℂ) * τ)) := by
          rw [hq_eq, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        rcases mul_eq_zero.mp hnum with h1 | h2
        · have he1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + (n + 1 : ℂ) * τ)) = 1 := by
            have heq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * q ^ (n + 1) = 1 :=
              (sub_eq_zero.mp h1).symm
            rw [hqn, ← Complex.exp_add] at heq
            simpa [mul_add] using heq
          rcases Complex.exp_eq_one_iff.mp he1 with ⟨m, hm⟩
          have hlin : z + (n + 1 : ℂ) * τ = (m : ℂ) :=
            mul_left_cancel₀ hc (by simpa [mul_comm] using hm)
          exact hnot ⟨m, -(n + 1 : ℤ), by push_cast; linear_combination hlin⟩
        · have he2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-z + (n + 1 : ℂ) * τ)) = 1 := by
            have heq : (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ * q ^ (n + 1) = 1 :=
              (sub_eq_zero.mp h2).symm
            rw [hqn, ← Complex.exp_neg, ← Complex.exp_add] at heq
            have : -(2 * (Real.pi : ℂ) * Complex.I * z) +
                2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℂ) * τ) =
                2 * (Real.pi : ℂ) * Complex.I * (-z + (n + 1 : ℂ) * τ) := by ring
            rwa [this] at heq
          rcases Complex.exp_eq_one_iff.mp he2 with ⟨m, hm⟩
          have hlin : -z + (n + 1 : ℂ) * τ = (m : ℂ) :=
            mul_left_cancel₀ hc (by simpa [mul_comm] using hm)
          exact hnot ⟨-m, (n + 1 : ℤ), by push_cast; linear_combination -hlin⟩
      have hsum : Summable (fun n : ℕ =>
          ‖Complex.sin ((Real.pi : ℂ) * z) ^ 2 * (4 * sigmaC q n)‖) := by
        have h := (summable_norm_sigmaC hqnorm).mul_left
          (‖Complex.sin ((Real.pi : ℂ) * z) ^ 2‖ * 4)
        refine h.congr fun n => ?_
        simp [mul_assoc]
      have hne := tprod_one_add_ne_zero_of_summable hfac_ne hsum
      have heq : (∏' n : ℕ, sigmaNormFactor q z n) =
          ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * (4 * sigmaC q n)) :=
        tprod_congr fun n => sigmaNormFactor_eq_one_add hqnorm z n
      exact hne (heq ▸ htprod)
  · rintro ⟨m, n, rfl⟩
    rcases sigmaNormProd_add_lattice hτ hq_eq m n with ⟨c, k, _, hfac⟩
    simpa [sigmaNormProd_zero] using hfac 0

/-- Every zero of `sigmaNormProd q` is simple: `σ'(ω) ≠ 0` for all `ω ∈ ℤ + ℤτ`. -/
private lemma deriv_sigmaNormProd_ne_zero_of_inLattice {τ ω : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (hω : InLattice τ ω) :
    deriv (sigmaNormProd q) ω ≠ 0 := by
  have hqnorm : ‖q‖ < 1 := hq_eq ▸ norm_exp_two_pi_I_mul_lt_one hτ
  rcases hω with ⟨m, n, rfl⟩
  rcases sigmaNormProd_add_lattice hτ hq_eq m n with ⟨c, k, hc, hfac⟩
  have hL : HasDerivAt (fun z : ℂ => sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ)))
      (deriv (sigmaNormProd q) ((m : ℂ) + (n : ℂ) * τ)) 0 := by
    have hd : HasDerivAt (sigmaNormProd q)
        (deriv (sigmaNormProd q) (0 + ((m : ℂ) + (n : ℂ) * τ)))
        (0 + ((m : ℂ) + (n : ℂ) * τ)) := by
      rw [zero_add]
      exact (differentiable_sigmaNormProd hqnorm ((m : ℂ) + (n : ℂ) * τ)).hasDerivAt
    have ht : HasDerivAt (fun z : ℂ => z + ((m : ℂ) + (n : ℂ) * τ)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).add_const _
    have hcomp := hd.comp (0 : ℂ) ht
    change HasDerivAt (fun z : ℂ => sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ))) _ 0 at hcomp
    rw [zero_add, mul_one] at hcomp
    exact hcomp
  have hR : HasDerivAt (fun z : ℂ => c * Complex.exp (k * z) * sigmaNormProd q z) c 0 := by
    have hE : HasDerivAt (fun z : ℂ => c * Complex.exp (k * z)) (c * k) 0 := by
      have hlin : HasDerivAt (fun z : ℂ => k * z) k 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul k
      have hexp := (Complex.hasDerivAt_exp (k * 0)).comp (0 : ℂ) hlin
      simpa using hexp.const_mul c
    have hσ := hasDerivAt_sigmaNormProd_zero hqnorm
    convert hE.mul hσ using 1
    simp [sigmaNormProd_zero]
  have hfun : (fun z : ℂ => sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ))) =
      fun z : ℂ => c * Complex.exp (k * z) * sigmaNormProd q z := funext hfac
  rw [hfun] at hL
  rw [hL.unique hR]
  exact hc

private noncomputable def weierstrassF (q b c d a : ℂ) : ℂ :=
  sigmaNormProd q (a + b) * sigmaNormProd q (a - b) *
      sigmaNormProd q (c + d) * sigmaNormProd q (c - d) +
    sigmaNormProd q (b + c) * sigmaNormProd q (b - c) *
      sigmaNormProd q (a + d) * sigmaNormProd q (a - d) +
    sigmaNormProd q (c + a) * sigmaNormProd q (c - a) *
      sigmaNormProd q (b + d) * sigmaNormProd q (b - d)

private lemma sigmaPair_add_one (q x a : ℂ) :
    sigmaNormProd q ((a + 1) + x) * sigmaNormProd q ((a + 1) - x) =
      sigmaNormProd q (a + x) * sigmaNormProd q (a - x) := by
  rw [show (a + 1) + x = (a + x) + 1 by ring, show (a + 1) - x = (a - x) + 1 by ring,
    sigmaNormProd_add_one, sigmaNormProd_add_one]
  ring

private lemma sigmaPair_add_tau {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (x a : ℂ) :
    sigmaNormProd q ((a + τ) + x) * sigmaNormProd q ((a + τ) - x) =
      Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * a - 2 * (Real.pi : ℂ) * Complex.I * τ) *
        (sigmaNormProd q (a + x) * sigmaNormProd q (a - x)) := by
  rw [show (a + τ) + x = (a + x) + τ by ring, show (a + τ) - x = (a - x) + τ by ring,
    sigmaNormProd_add_tau hτ hq_eq, sigmaNormProd_add_tau hτ hq_eq]
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a + x) -
        (Real.pi : ℂ) * Complex.I * τ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a - x) -
        (Real.pi : ℂ) * Complex.I * τ) =
      Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * a - 2 * (Real.pi : ℂ) * Complex.I * τ) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a + x) -
          (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q (a + x)) *
        (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a - x) -
          (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q (a - x))
      = (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a + x) -
            (Real.pi : ℂ) * Complex.I * τ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a - x) -
            (Real.pi : ℂ) * Complex.I * τ)) *
        (sigmaNormProd q (a + x) * sigmaNormProd q (a - x)) := by ring
    _ = _ := by rw [hexp]

private lemma weierstrassF_differentiable {q : ℂ} (hq : ‖q‖ < 1) (b c d : ℂ) :
    Differentiable ℂ (weierstrassF q b c d) := by
  have hσ := differentiable_sigmaNormProd hq
  have hpair : ∀ x : ℂ, Differentiable ℂ (fun a => sigmaNormProd q (a + x) * sigmaNormProd q (a - x)) :=
    fun x => (hσ.comp (differentiable_id.add_const x)).mul (hσ.comp (differentiable_id.sub_const x))
  have h3 : Differentiable ℂ (fun a => sigmaNormProd q (c + a) * sigmaNormProd q (c - a)) :=
    (hσ.comp (differentiable_id.const_add c)).mul (hσ.comp (differentiable_const c |>.sub differentiable_id))
  unfold weierstrassF
  exact (((hpair b).mul_const _).mul_const _ |>.add
    (((differentiable_const _).mul (hσ.comp (differentiable_id.add_const d))).mul
      (hσ.comp (differentiable_id.sub_const d)))).add ((h3.mul_const _).mul_const _)

private lemma weierstrassF_neg (q b c d a : ℂ) :
    weierstrassF q b c d (-a) = weierstrassF q b c d a := by
  unfold weierstrassF
  have h1 : sigmaNormProd q (-a + b) = -sigmaNormProd q (a - b) := by
    rw [show -a + b = -(a - b) by ring, sigmaNormProd_neg]
  have h2 : sigmaNormProd q (-a - b) = -sigmaNormProd q (a + b) := by
    rw [show -a - b = -(a + b) by ring, sigmaNormProd_neg]
  have h3 : sigmaNormProd q (-a + d) = -sigmaNormProd q (a - d) := by
    rw [show -a + d = -(a - d) by ring, sigmaNormProd_neg]
  have h4 : sigmaNormProd q (-a - d) = -sigmaNormProd q (a + d) := by
    rw [show -a - d = -(a + d) by ring, sigmaNormProd_neg]
  rw [h1, h2, h3, h4, show c + -a = c - a by ring, show c - -a = c + a by ring]
  ring

private lemma weierstrassF_self_d (q b c d : ℂ) :
    weierstrassF q b c d d = 0 := by
  unfold weierstrassF
  have h1 : sigmaNormProd q (d - b) = -sigmaNormProd q (b - d) := by
    rw [show d - b = -(b - d) by ring, sigmaNormProd_neg]
  have h2 : sigmaNormProd q (d - d) = 0 := by rw [sub_self, sigmaNormProd_zero]
  have h3 : sigmaNormProd q (d + b) = sigmaNormProd q (b + d) := by rw [add_comm]
  rw [h1, h2, h3]
  ring

private lemma weierstrassF_self_b (q b c d : ℂ) :
    weierstrassF q b c d b = 0 := by
  unfold weierstrassF
  have h1 : sigmaNormProd q (b - b) = 0 := by rw [sub_self, sigmaNormProd_zero]
  have h2 : sigmaNormProd q (c - b) = -sigmaNormProd q (b - c) := by
    rw [show c - b = -(b - c) by ring, sigmaNormProd_neg]
  have h3 : sigmaNormProd q (c + b) = sigmaNormProd q (b + c) := by rw [add_comm]
  rw [h1, h2, h3]
  ring

private lemma weierstrassF_add_one (q b c d a : ℂ) :
    weierstrassF q b c d (a + 1) = weierstrassF q b c d a := by
  unfold weierstrassF
  have hc_eq : ∀ x : ℂ, sigmaNormProd q (c + x) * sigmaNormProd q (c - x) =
      -(sigmaNormProd q (x + c) * sigmaNormProd q (x - c)) := by
    intro x
    rw [show c + x = x + c by ring, show c - x = -(x - c) by ring, sigmaNormProd_neg]
    ring
  rw [hc_eq (a + 1), hc_eq a]
  have h1 := sigmaPair_add_one q b a
  have h2 := sigmaPair_add_one q d a
  have h3 := sigmaPair_add_one q c a
  linear_combination (sigmaNormProd q (c + d) * sigmaNormProd q (c - d)) * h1 +
    (sigmaNormProd q (b + c) * sigmaNormProd q (b - c)) * h2 -
    (sigmaNormProd q (b + d) * sigmaNormProd q (b - d)) * h3

private lemma weierstrassF_add_tau {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (b c d a : ℂ) :
    weierstrassF q b c d (a + τ) =
      Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * a - 2 * (Real.pi : ℂ) * Complex.I * τ) *
        weierstrassF q b c d a := by
  unfold weierstrassF
  have hc_eq : ∀ x : ℂ, sigmaNormProd q (c + x) * sigmaNormProd q (c - x) =
      -(sigmaNormProd q (x + c) * sigmaNormProd q (x - c)) := by
    intro x
    rw [show c + x = x + c by ring, show c - x = -(x - c) by ring, sigmaNormProd_neg]
    ring
  rw [hc_eq (a + τ), hc_eq a]
  have h1 := sigmaPair_add_tau hτ hq_eq b a
  have h2 := sigmaPair_add_tau hτ hq_eq d a
  have h3 := sigmaPair_add_tau hτ hq_eq c a
  linear_combination (sigmaNormProd q (c + d) * sigmaNormProd q (c - d)) * h1 +
    (sigmaNormProd q (b + c) * sigmaNormProd q (b - c)) * h2 -
    (sigmaNormProd q (b + d) * sigmaNormProd q (b - d)) * h3

private lemma weierstrassF_eq_zero_add_lattice {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    {b c d a : ℂ} (ha : weierstrassF q b c d a = 0) (m n : ℤ) :
    weierstrassF q b c d (a + ((m : ℂ) + (n : ℂ) * τ)) = 0 := by
  have h1_sub : ∀ x : ℂ, weierstrassF q b c d x = 0 → weierstrassF q b c d (x - 1) = 0 := by
    intro x hx
    have h := weierstrassF_add_one q b c d (x - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans hx
  have hτ_sub : ∀ x : ℂ, weierstrassF q b c d x = 0 → weierstrassF q b c d (x - τ) = 0 := by
    intro x hx
    have h := weierstrassF_add_tau hτ hq_eq b c d (x - τ)
    rw [sub_add_cancel, hx] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Complex.exp_ne_zero _)
  have hm : weierstrassF q b c d (a + (m : ℂ)) = 0 := by
    induction m using Int.induction_on with
    | zero => simpa using ha
    | succ m ih =>
      rw [show a + (((m : ℤ) + 1 : ℤ) : ℂ) = (a + ((m : ℤ) : ℂ)) + 1 by push_cast; ring,
        weierstrassF_add_one]
      exact ih
    | pred m ih =>
      rw [show a + ((-(m : ℤ) - 1 : ℤ) : ℂ) = (a + ((-(m : ℤ) : ℤ) : ℂ)) - 1 by push_cast; ring]
      exact h1_sub _ ih
  have hn : ∀ x : ℂ, weierstrassF q b c d x = 0 →
      weierstrassF q b c d (x + (n : ℂ) * τ) = 0 := by
    intro x hx
    induction n using Int.induction_on with
    | zero => simpa using hx
    | succ n ih =>
      rw [show x + (((n : ℤ) + 1 : ℤ) : ℂ) * τ = (x + ((n : ℤ) : ℂ) * τ) + τ by push_cast; ring,
        weierstrassF_add_tau hτ hq_eq]
      rw [ih, mul_zero]
    | pred n ih =>
      rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ = (x + ((-(n : ℤ) : ℤ) : ℂ) * τ) - τ by push_cast; ring]
      exact hτ_sub _ ih
  rw [show a + ((m : ℂ) + (n : ℂ) * τ) = (a + (m : ℂ)) + (n : ℂ) * τ by ring]
  exact hn _ hm

/-- Any continuous doubly-periodic function `ℂ → ℂ` with periods `1` and `τ` (`0 < Im τ`)
is bounded on `ℂ` (by compactness of the fundamental parallelogram). -/
private lemma isBounded_of_doubly_periodic {τ : ℂ} (hτ : 0 < τ.im) {H : ℂ → ℂ}
    (hcont : Continuous H) (h1 : ∀ z, H (z + 1) = H z) (hτp : ∀ z, H (z + τ) = H z) :
    Bornology.IsBounded (Set.range H) := by
  have hlat : ∀ (m n : ℤ) (z : ℂ), H (z + ((m : ℂ) + (n : ℂ) * τ)) = H z := by
    intro m n z
    have h1s : ∀ x, H (x - 1) = H x := fun x => by
      have h := h1 (x - 1); rw [sub_add_cancel] at h; exact h.symm
    have hτs : ∀ x, H (x - τ) = H x := fun x => by
      have h := hτp (x - τ); rw [sub_add_cancel] at h; exact h.symm
    have hm : ∀ x, H (x + (m : ℂ)) = H x := by
      intro x
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show x + (((m : ℤ) + 1 : ℤ) : ℂ) = (x + ((m : ℤ) : ℂ)) + 1 by push_cast; ring, h1]; exact ih
      | pred m ih =>
        rw [show x + ((-(m : ℤ) - 1 : ℤ) : ℂ) = (x + ((-(m : ℤ) : ℤ) : ℂ)) - 1 by push_cast; ring, h1s]; exact ih
    have hn : ∀ x, H (x + (n : ℂ) * τ) = H x := by
      intro x
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [show x + (((n : ℤ) + 1 : ℤ) : ℂ) * τ = (x + ((n : ℤ) : ℂ) * τ) + τ by push_cast; ring, hτp]
        exact ih
      | pred n ih =>
        rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ = (x + ((-(n : ℤ) : ℤ) : ℂ) * τ) - τ by push_cast; ring, hτs]
        exact ih
    rw [show z + ((m : ℂ) + (n : ℂ) * τ) = (z + (m : ℂ)) + (n : ℂ) * τ by ring, hn, hm]
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * τ
  have hφ : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  let P : Set ℂ := φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hP_compact : IsCompact P := (isCompact_Icc.prod isCompact_Icc).image hφ
  have hsub : Set.range H ⊆ H '' P := by
    rintro _ ⟨z, rfl⟩
    let t : ℝ := z.im / τ.im
    let s : ℝ := z.re - t * τ.re
    let n : ℤ := ⌊t⌋
    let m : ℤ := ⌊s⌋
    let z₀ : ℂ := φ (s - (m : ℝ), t - (n : ℝ))
    have hz₀_mem : z₀ ∈ P :=
      ⟨(s - (m : ℝ), t - (n : ℝ)),
        ⟨⟨sub_nonneg.mpr (Int.floor_le s),
            by linarith [Int.lt_floor_add_one s]⟩,
         ⟨sub_nonneg.mpr (Int.floor_le t),
            by linarith [Int.lt_floor_add_one t]⟩⟩, rfl⟩
    have hzeq : z = z₀ + ((m : ℂ) + (n : ℂ) * τ) := by
      apply Complex.ext
      · simp [z₀, φ, s, Complex.add_re, Complex.mul_re]
        ring
      · simp [z₀, φ, t, Complex.add_im, Complex.mul_im]
        have hne : τ.im ≠ 0 := hτ.ne'
        field_simp [hne]
        ring
    exact ⟨z₀, hz₀_mem, (by rw [hzeq, hlat m n z₀])⟩
  exact (hP_compact.image hcont).isBounded.subset hsub

/-- Generic case of Weierstrass's three-term identity, proved via the
doubly-periodic Liouville theorem on the fundamental parallelogram. -/
private lemma weierstrassThreeTerm_generic {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (a b c d : ℂ)
    (h2d : ¬InLattice τ (2 * d))
    (hbd1 : ¬InLattice τ (b + d))
    (hbd2 : ¬InLattice τ (b - d)) :
    weierstrassF q b c d a = 0 := by
  have hqnorm : ‖q‖ < 1 := hq_eq ▸ norm_exp_two_pi_I_mul_lt_one hτ
  let F : ℂ → ℂ := weierstrassF q b c d
  let G : ℂ → ℂ := fun z => sigmaNormProd q (z + d) * sigmaNormProd q (z - d)
  have hF_diff : Differentiable ℂ F := weierstrassF_differentiable hqnorm b c d
  have hG_diff : Differentiable ℂ G := by
    have hσ := differentiable_sigmaNormProd hqnorm
    exact (hσ.comp (differentiable_id.add_const d)).mul (hσ.comp (differentiable_id.sub_const d))
  have hF_zero_of_G : ∀ z, G z = 0 → F z = 0 := by
    intro z hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · rcases (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h1 with ⟨m, n, hmn⟩
      have hzeq : z = (-d) + ((m : ℂ) + (n : ℂ) * τ) := by linear_combination hmn
      rw [hzeq]
      exact weierstrassF_eq_zero_add_lattice hτ hq_eq
        ((weierstrassF_neg q b c d d).trans (weierstrassF_self_d q b c d)) m n
    · rcases (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h2 with ⟨m, n, hmn⟩
      have hzeq : z = d + ((m : ℂ) + (n : ℂ) * τ) := by linear_combination hmn
      rw [hzeq]
      exact weierstrassF_eq_zero_add_lattice hτ hq_eq (weierstrassF_self_d q b c d) m n
  have hdG_ne : ∀ z, G z = 0 → deriv G z ≠ 0 := by
    intro z hz
    have hσ := differentiable_sigmaNormProd hqnorm
    have hderiv_G : deriv G z = deriv (sigmaNormProd q) (z + d) * sigmaNormProd q (z - d) +
        sigmaNormProd q (z + d) * deriv (sigmaNormProd q) (z - d) := by
      have h1 : HasDerivAt (fun w => sigmaNormProd q (w + d))
          (deriv (sigmaNormProd q) (z + d)) z := by
        have hc := (hσ (z + d)).hasDerivAt.comp z ((hasDerivAt_id z).add_const d)
        simpa [Function.comp_def] using hc
      have h2 : HasDerivAt (fun w => sigmaNormProd q (w - d))
          (deriv (sigmaNormProd q) (z - d)) z := by
        have hc := (hσ (z - d)).hasDerivAt.comp z ((hasDerivAt_id z).sub_const d)
        simpa [Function.comp_def] using hc
      exact (h1.mul h2).deriv
    rw [hderiv_G]
    rcases mul_eq_zero.mp hz with h1 | h2
    · have h1L : InLattice τ (z + d) := (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h1
      have h2ne : sigmaNormProd q (z - d) ≠ 0 := fun h2' => by
        have h2L : InLattice τ (z - d) := (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h2'
        have hsub := h1L.sub h2L
        rw [show (z + d) - (z - d) = 2 * d by ring] at hsub
        exact h2d hsub
      rw [h1, zero_mul, add_zero]
      exact mul_ne_zero (deriv_sigmaNormProd_ne_zero_of_inLattice hτ hq_eq h1L) h2ne
    · have h2L : InLattice τ (z - d) := (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h2
      have h1ne : sigmaNormProd q (z + d) ≠ 0 := fun h1' => by
        have h1L : InLattice τ (z + d) := (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h1'
        have hsub := h1L.sub h2L
        rw [show (z + d) - (z - d) = 2 * d by ring] at hsub
        exact h2d hsub
      rw [h2, mul_zero, zero_add]
      exact mul_ne_zero h1ne (deriv_sigmaNormProd_ne_zero_of_inLattice hτ hq_eq h2L)
  let H : ℂ → ℂ := fun z => if G z = 0 then deriv F z / deriv G z else F z / G z
  have hG_ne_ev : ∀ z₀, G z₀ = 0 → ∀ᶠ z in 𝓝[≠] z₀, G z ≠ 0 := by
    intro z₀ hz₀
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hG_diff z₀).hasDerivAt)
    have hne := hdG_ne z₀ hz₀
    have hev : ∀ᶠ z in 𝓝[≠] z₀, slope G z₀ z ≠ 0 :=
      hslope.eventually (isOpen_ne.mem_nhds hne)
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz_ne hGz
    apply hz
    simp [slope_def_field, hGz, hz₀]
  have hH_diff_and_cont : ∀ z₀, DifferentiableAt ℂ H z₀ := by
    intro z₀
    by_cases hz₀ : G z₀ = 0
    · have hF0 : F z₀ = 0 := hF_zero_of_G z₀ hz₀
      have hGne_ev := hG_ne_ev z₀ hz₀
      have hF_sl := hasDerivAt_iff_tendsto_slope.mp (hF_diff z₀).hasDerivAt
      have hG_sl := hasDerivAt_iff_tendsto_slope.mp (hG_diff z₀).hasDerivAt
      have htend : Tendsto (fun z => F z / G z) (𝓝[≠] z₀) (𝓝 (deriv F z₀ / deriv G z₀)) := by
        have hdiv := hF_sl.div hG_sl (hdG_ne z₀ hz₀)
        refine hdiv.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz_ne
        have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz_ne
        rw [Pi.div_apply, slope_def_field, slope_def_field, hF0, hz₀, sub_zero, sub_zero,
          div_div_div_cancel_right₀ hsub]
      have hH_eq_ev : ∀ᶠ z in 𝓝[≠] z₀, H z = F z / G z := by
        filter_upwards [hGne_ev] with z hGz
        simp [H, hGz]
      have hH_cont : ContinuousAt H z₀ := by
        rw [continuousAt_iff_punctured_nhds]
        have : H z₀ = deriv F z₀ / deriv G z₀ := by simp [H, hz₀]
        rw [this]
        exact htend.congr' (hH_eq_ev.mono fun _ h => h.symm)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hGne_ev
      have hdiff_on : DifferentiableOn ℂ H (Metric.ball z₀ r \ {z₀}) := by
        intro z hz
        have hGz : G z ≠ 0 := hball ⟨hz.1, hz.2⟩
        have hnhds : {w | G w ≠ 0} ∈ 𝓝 z :=
          (isOpen_ne.preimage hG_diff.continuous).mem_nhds hGz
        have hfg : DifferentiableAt ℂ (fun w => F w / G w) z :=
          (hF_diff z).div (hG_diff z) hGz
        have heq : H =ᶠ[𝓝 z] fun w => F w / G w := by
          filter_upwards [hnhds] with w hw
          simp [H, hw]
        exact (hfg.congr_of_eventuallyEq heq).differentiableWithinAt
      have hball_nhds : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
      have hfull := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        hball_nhds).mp ⟨hdiff_on, hH_cont⟩
      exact hfull.differentiableAt hball_nhds
    · have hnhds : {w | G w ≠ 0} ∈ 𝓝 z₀ :=
        (isOpen_ne.preimage hG_diff.continuous).mem_nhds hz₀
      have hfg : DifferentiableAt ℂ (fun w => F w / G w) z₀ :=
        (hF_diff z₀).div (hG_diff z₀) hz₀
      have heq : H =ᶠ[𝓝 z₀] fun w => F w / G w := by
        filter_upwards [hnhds] with w hw
        simp [H, hw]
      exact hfg.congr_of_eventuallyEq heq
  have hH_diff : Differentiable ℂ H := hH_diff_and_cont
  have hH_per_ne : ∀ z, G z ≠ 0 → H (z + 1) = H z ∧ H (z + τ) = H z := by
    intro z hGz
    have hG1 : G (z + 1) = G z := sigmaPair_add_one q d z
    have hGτ : G (z + τ) =
        Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * z - 2 * (Real.pi : ℂ) * Complex.I * τ) *
          G z := sigmaPair_add_tau hτ hq_eq d z
    have hG1_ne : G (z + 1) ≠ 0 := by rw [hG1]; exact hGz
    have hGτ_ne : G (z + τ) ≠ 0 := by rw [hGτ]; exact mul_ne_zero (Complex.exp_ne_zero _) hGz
    constructor
    · have h1 : H (z + 1) = F (z + 1) / G (z + 1) := by dsimp only [H]; exact ite_eq_right hG1_ne
      have h2 : H z = F z / G z := by dsimp only [H]; exact ite_eq_right hGz
      have hF1 : F (z + 1) = F z := weierstrassF_add_one q b c d z
      rw [h1, h2, hG1, hF1]
    · have h1 : H (z + τ) = F (z + τ) / G (z + τ) := by dsimp only [H]; exact ite_eq_right hGτ_ne
      have h2 : H z = F z / G z := by dsimp only [H]; exact ite_eq_right hGz
      have hFτ := weierstrassF_add_tau hτ hq_eq b c d z
      rw [h1, h2, hGτ, show F (z + τ) = _ from hFτ, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  have hH_1 : ∀ z, H (z + 1) = H z := by
    intro z
    by_cases hGz : G z = 0
    · have ht1 : Tendsto (fun w => H (w + 1)) (𝓝[≠] z) (𝓝 (H (z + 1))) :=
        (hH_diff.continuous.tendsto (z + 1)).comp
          (((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds)
      have ht2 : Tendsto H (𝓝[≠] z) (𝓝 (H z)) :=
        hH_diff.continuous.continuousAt.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ w in 𝓝[≠] z, H (w + 1) = H w :=
        (hG_ne_ev z hGz).mono fun w hw => (hH_per_ne w hw).1
      exact tendsto_nhds_unique ht1 (ht2.congr' (hev.mono fun _ h => h.symm))
    · exact (hH_per_ne z hGz).1
  have hH_τ : ∀ z, H (z + τ) = H z := by
    intro z
    by_cases hGz : G z = 0
    · have ht1 : Tendsto (fun w => H (w + τ)) (𝓝[≠] z) (𝓝 (H (z + τ))) :=
        (hH_diff.continuous.tendsto (z + τ)).comp
          (((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds)
      have ht2 : Tendsto H (𝓝[≠] z) (𝓝 (H z)) :=
        hH_diff.continuous.continuousAt.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ w in 𝓝[≠] z, H (w + τ) = H w :=
        (hG_ne_ev z hGz).mono fun w hw => (hH_per_ne w hw).2
      exact tendsto_nhds_unique ht1 (ht2.congr' (hev.mono fun _ h => h.symm))
    · exact (hH_per_ne z hGz).2
  have hbdd := isBounded_of_doubly_periodic hτ hH_diff.continuous hH_1 hH_τ
  have hconst := hH_diff.apply_eq_apply_of_bounded hbdd a b
  have hGb_ne : G b ≠ 0 := by
    intro hGb
    rcases mul_eq_zero.mp hGb with h1 | h2
    · exact hbd1 ((sigmaNormProd_eq_zero_iff hτ hq_eq).mp h1)
    · exact hbd2 ((sigmaNormProd_eq_zero_iff hτ hq_eq).mp h2)
  have hHb : H b = 0 := by
    simp [H, hGb_ne, F, weierstrassF_self_b]
  have hHa : H a = 0 := hconst.trans hHb
  by_cases hGa : G a = 0
  · exact hF_zero_of_G a hGa
  · simp only [H, hGa, ↓reduceIte] at hHa
    exact (div_eq_zero_iff.mp hHa).resolve_right hGa

/-- Pigeonhole helper: for any `b, d ∈ ℂ` and `ε > 0`, there is a real shift `t ∈ (0, ε)`
avoiding all three discrete lattice-coset obstructions `2(d+t), b+(d+t), b-(d+t) ∈ Λ_τ`. -/
private lemma exists_good_shift {τ b d : ℂ} (hτ : 0 < τ.im) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧
      ¬InLattice τ (2 * (d + (t : ℂ))) ∧
      ¬InLattice τ (b + (d + (t : ℂ))) ∧
      ¬InLattice τ (b - (d + (t : ℂ))) := by
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_eps : δ ≤ ε := min_le_left _ _
  have hsep : ∀ {x : ℂ} {s : ℝ}, s ≠ 0 → |s| ≤ 2 →
      ∀ {t₁ t₂ : ℝ}, |t₁ - t₂| < 1 / 2 →
        InLattice τ (x + ((s * t₁ : ℝ) : ℂ)) →
        InLattice τ (x + ((s * t₂ : ℝ) : ℂ)) →
        t₁ = t₂ := by
    intro x s hs hsle t₁ t₂ hdiff h1 h2
    rcases h1 with ⟨m₁, n₁, hmn₁⟩
    rcases h2 with ⟨m₂, n₂, hmn₂⟩
    have him1 : x.im = (n₁ : ℝ) * τ.im := by
      have h := congr_arg Complex.im hmn₁
      simpa [Complex.add_im, Complex.mul_im] using h
    have him2 : x.im = (n₂ : ℝ) * τ.im := by
      have h := congr_arg Complex.im hmn₂
      simpa [Complex.add_im, Complex.mul_im] using h
    have hn_eq : n₁ = n₂ := by
      have h : (n₁ : ℝ) = (n₂ : ℝ) := mul_right_cancel₀ hτ.ne' (him1.symm.trans him2)
      exact_mod_cast h
    subst hn_eq
    have hre1 : x.re + s * t₁ = (m₁ : ℝ) + (n₁ : ℝ) * τ.re := by
      have h := congr_arg Complex.re hmn₁
      simpa [Complex.add_re, Complex.mul_re] using h
    have hre2 : x.re + s * t₂ = (m₂ : ℝ) + (n₁ : ℝ) * τ.re := by
      have h := congr_arg Complex.re hmn₂
      simpa [Complex.add_re, Complex.mul_re] using h
    have hdiff_re : s * (t₁ - t₂) = ((m₁ - m₂ : ℤ) : ℝ) := by
      push_cast; linarith
    have hlt_one : |((m₁ - m₂ : ℤ) : ℝ)| < 1 := by
      rw [← hdiff_re, abs_mul]
      calc |s| * |t₁ - t₂| ≤ 2 * |t₁ - t₂| :=
            mul_le_mul_of_nonneg_right hsle (abs_nonneg _)
        _ < 2 * (1 / 2) := by linarith
        _ = 1 := by norm_num
    have hm_zero : m₁ - m₂ = 0 := by
      have : |m₁ - m₂| < 1 := by exact_mod_cast hlt_one
      rw [abs_lt] at this
      omega
    have hst : s * (t₁ - t₂) = 0 := by rw [hdiff_re, hm_zero]; simp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hst).resolve_left hs)
  let t : Fin 4 → ℝ := fun k => ((k.val : ℝ) + 1) * (δ / 5)
  have ht_pos : ∀ k : Fin 4, 0 < t k := fun k => by positivity
  have ht_lt : ∀ k : Fin 4, t k < ε := fun k => by
    have hk : (k.val : ℝ) + 1 ≤ 4 := by
      have : k.val ≤ 3 := Nat.lt_succ_iff.mp k.isLt
      exact_mod_cast Nat.succ_le_succ this
    calc t k = ((k.val : ℝ) + 1) * (δ / 5) := rfl
      _ ≤ 4 * (δ / 5) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ < δ := by linarith
      _ ≤ ε := hδ_eps
  have ht_diff : ∀ i j : Fin 4, |t i - t j| < 1 / 2 := fun i j => by
    have hi : (i.val : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have h0i : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have h0j : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
    rw [abs_lt]
    constructor <;> dsimp [t] <;> nlinarith
  have ht_inj : Function.Injective t := fun i j hij => by
    have h := mul_right_cancel₀ (div_pos hδ_pos (by norm_num)).ne' hij
    have : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast this)
  let bad1 : Fin 4 → Prop := fun k => InLattice τ (2 * (d + (t k : ℂ)))
  let bad2 : Fin 4 → Prop := fun k => InLattice τ (b + (d + (t k : ℂ)))
  let bad3 : Fin 4 → Prop := fun k => InLattice τ (b - (d + (t k : ℂ)))
  have hsub1 : ∀ i j : Fin 4, bad1 i → bad1 j → i = j := fun i j hi hj => by
    apply ht_inj
    have hi' : InLattice τ ((2 * d) + (((2 * t i : ℝ) : ℂ))) := by
      convert hi using 1; push_cast; ring
    have hj' : InLattice τ ((2 * d) + (((2 * t j : ℝ) : ℂ))) := by
      convert hj using 1; push_cast; ring
    exact hsep (by norm_num) (by norm_num) (ht_diff i j) hi' hj'
  have hsub2 : ∀ i j : Fin 4, bad2 i → bad2 j → i = j := fun i j hi hj => by
    apply ht_inj
    have hi' : InLattice τ ((b + d) + (((1 * t i : ℝ) : ℂ))) := by
      convert hi using 1; push_cast; ring
    have hj' : InLattice τ ((b + d) + (((1 * t j : ℝ) : ℂ))) := by
      convert hj using 1; push_cast; ring
    exact hsep (by norm_num) (by norm_num) (ht_diff i j) hi' hj'
  have hsub3 : ∀ i j : Fin 4, bad3 i → bad3 j → i = j := fun i j hi hj => by
    apply ht_inj
    have hi' : InLattice τ ((b - d) + (((-1 * t i : ℝ) : ℂ))) := by
      convert hi using 1; push_cast; ring
    have hj' : InLattice τ ((b - d) + (((-1 * t j : ℝ) : ℂ))) := by
      convert hj using 1; push_cast; ring
    exact hsep (by norm_num) (by norm_num) (ht_diff i j) hi' hj'
  classical
  have hcard1 : (Finset.univ.filter bad1).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj => hsub1 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hcard2 : (Finset.univ.filter bad2).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj => hsub2 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hcard3 : (Finset.univ.filter bad3).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj => hsub3 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hlt_univ : ((Finset.univ.filter bad1) ∪ (Finset.univ.filter bad2) ∪
      (Finset.univ.filter bad3)).card < (Finset.univ : Finset (Fin 4)).card := by
    have hu1 := Finset.card_union_le ((Finset.univ.filter bad1) ∪ (Finset.univ.filter bad2))
      (Finset.univ.filter bad3)
    have hu2 := Finset.card_union_le (Finset.univ.filter bad1) (Finset.univ.filter bad2)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hex : ∃ k : Fin 4, k ∉ (Finset.univ.filter bad1) ∪ (Finset.univ.filter bad2) ∪
      (Finset.univ.filter bad3) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆
        (Finset.univ.filter bad1) ∪ (Finset.univ.filter bad2) ∪ (Finset.univ.filter bad3) :=
      fun k _ => hall k
    exact not_le_of_gt hlt_univ (Finset.card_le_card hsub)
  rcases hex with ⟨k, hk⟩
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
  exact ⟨t k, ht_pos k, ht_lt k, hk.1.1, hk.1.2, hk.2⟩

/-- **Unconditional Weierstrass three-term sigma identity** for every `q` in the
open unit disc `‖q‖ < 1` (zero `sorry`, zero custom axioms). -/
theorem weierstrassThreeTermIdentity_proved {q : ℂ} (hq : ‖q‖ < 1) :
    WeierstrassThreeTermIdentity q := by
  by_cases hq0 : q = 0
  · subst hq0
    exact weierstrassThreeTermIdentity_cusp_zero
  · obtain ⟨τ, hτ, hq_eq⟩ := exists_tau_of_mem_ball_ne_zero hq hq0
    intro a b c d
    choose t ht_pos ht_lt h2d hbd1 hbd2 using
      fun n : ℕ => exists_good_shift (τ := τ) (b := b) (d := d) hτ
        (ε := (1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    have hzero : ∀ n : ℕ, weierstrassF q b c (d + (t n : ℂ)) a = 0 :=
      fun n => weierstrassThreeTerm_generic hτ hq_eq a b c (d + (t n : ℂ))
        (h2d n) (hbd1 n) (hbd2 n)
    have ht_zero : Tendsto t atTop (𝓝 0) :=
      squeeze_zero (fun n => (ht_pos n).le) (fun n => (ht_lt n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hdt : Tendsto (fun n : ℕ => d + (t n : ℂ)) atTop (𝓝 d) := by
      simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_zero)
    have hcont_d : Continuous (fun w : ℂ => weierstrassF q b c w a) := by
      have hσ := (differentiable_sigmaNormProd hq).continuous
      unfold weierstrassF
      have hc1 : Continuous (fun w : ℂ => sigmaNormProd q (c + w)) :=
        hσ.comp (continuous_const.add continuous_id)
      have hc2 : Continuous (fun w : ℂ => sigmaNormProd q (c - w)) :=
        hσ.comp (continuous_const.sub continuous_id)
      have ha1 : Continuous (fun w : ℂ => sigmaNormProd q (a + w)) :=
        hσ.comp (continuous_const.add continuous_id)
      have ha2 : Continuous (fun w : ℂ => sigmaNormProd q (a - w)) :=
        hσ.comp (continuous_const.sub continuous_id)
      have hb1 : Continuous (fun w : ℂ => sigmaNormProd q (b + w)) :=
        hσ.comp (continuous_const.add continuous_id)
      have hb2 : Continuous (fun w : ℂ => sigmaNormProd q (b - w)) :=
        hσ.comp (continuous_const.sub continuous_id)
      exact ((continuous_const.mul hc1).mul hc2).add
        ((continuous_const.mul ha1).mul ha2) |>.add ((continuous_const.mul hb1).mul hb2)
    have hlim : Tendsto (fun n : ℕ => weierstrassF q b c (d + (t n : ℂ)) a)
        atTop (𝓝 (weierstrassF q b c d a)) :=
      hcont_d.continuousAt.tendsto.comp hdt
    have hlim0 : Tendsto (fun n : ℕ => weierstrassF q b c (d + (t n : ℂ)) a) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℂ))).congr fun n => (hzero n).symm
    have heq := tendsto_nhds_unique hlim hlim0
    simpa [weierstrassF] using heq

/-- **Unconditional Stange elliptic net** from `sigmaNormProd q` for every `‖q‖ < 1`. -/
theorem isEllipticNet_sigmaNormProd {q : ℂ} (hq : ‖q‖ < 1)
    (A : Type*) [AddCommGroup A] (L : A →+ ℂ) :
    IsEllipticNet (fun v => sigmaNormProd q (L v)) :=
  isEllipticNet_of_weierstrassThreeTerm (weierstrassThreeTermIdentity_proved hq) A L

/-- **Unconditional Weierstrass sigma elliptic net** with arbitrary exponential
quadratic factor for every `‖q‖ < 1`. -/
theorem isEllipticNet_weierstrassSigma {q : ℂ} (hq : ‖q‖ < 1)
    {A : Type*} [AddCommGroup A] (L : A →+ ℂ) (c : ℂ) :
    IsEllipticNet (fun v => Complex.exp (c * (L v) ^ 2) * sigmaNormProd q (L v)) :=
  isEllipticNet_weierstrassSigma_of_threeTerm (weierstrassThreeTermIdentity_proved hq) L c

end DbSp2sClean.ThetaEllipticNet
