import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Jacobi Derivative Formula `Δ = (θ₁'(0) / 2)⁸` & Dedekind `η`

Connects Mathlib4's kernel-certified modular discriminant `ModularForm.discriminant` (`Δ`)
and Dedekind eta function `ModularForm.eta` (`η`) to Jacobi's derivative formula
`Δ(τ) = (θ₁'(0, τ) / 2)⁸`.

## What Is Proved Unconditionally
1. **Exact Mathlib4 `Δ` & `η` product & modularity theorems**:
   - `discriminant_eq_q_tprod`: `Δ(z) = q · ∏' n, (1 - q^{n+1})²⁴` on `ℍ`.
   - `discriminant_cusp_eqOn`: cusp-function equality on the open unit disc `ball 0 1`.
   - `discriminant_qExpansion_leading`: `(qExpansion 1 Δ).coeff 1 = 1`.
   - `discriminant_ne_zero_uhp`: `Δ(z) ≠ 0` on `ℍ`.
   - `discriminant_S_modularity`: `(Δ ∣[12] S) = Δ`.
   - `discriminant_T_modularity`: `(Δ ∣[12] T) = Δ`.
   - `euler_prod_pow_differentiableOn`: `q ↦ ∏' n, (1 - q^{n+1})ᵏ` is holomorphic on `ball 0 1`.
   - `jacobiTheta2_deriv_at_zero_eq_zero`: `jacobiTheta₂' 0 τ = 0` (evenness of `θ₃` in `z`).
2. **Exact algebraic power-law core & finite truncation**:
   - `theta1_deriv_pow_eight_alg`: `(q^{1/8} φ³)⁸ = q φ²⁴`.
   - `two_theta1_deriv_pow_eight_alg`: `(2 q^{1/8} φ³)⁸ = 256 q φ²⁴`.
   - `jacobi_deriv_series_mod_q7`: `∏_{k=1}^{6} (1 - qᵏ)³ ≡ 1 - 3q + 5q³ - 7q⁶ (mod q⁷)`
     over ANY `CommRing`!
   - `jacobi_deriv_coeff_pattern`: alternating odd coefficient sign pattern `(-1)ⁿ(2n+1)`.
3. **Self-contained proof of Jacobi's Triple Product & Derivative Identity**:
   - `jacobi_triple_product_finite`: finite polynomial recurrence & coefficient formula
     for `∏_{k=0}^{N-1} (1 + w q^{2k+1})(1 + w⁻¹ q^{2k+1})`.
   - `jacobi_triple_product`: full infinite Jacobi triple product
     `∏' k, (1 - q^{2(k+1)})(1 + w q^{2k+1})(1 + w⁻¹ q^{2k+1}) = ∑' m : ℤ, wᵐ q^{m²}`
     for all `‖q‖ < 1`, `w ≠ 0`.
   - `jacobiTripleProductDeriv_proved : JacobiTripleProductDeriv`: unconditional proof of
     `∑_{n≥0} (-1)ⁿ (2n+1) q^{n(n+1)/2} = ∏_{n≥1} (1 - qⁿ)³` for all `q ∈ ball 0 1`.
4. **Unconditional `Δ = (θ₁'(0) / 2)⁸` corollaries**:
   - `discriminant_eq_theta1_deriv_div_two_pow_eight_uncond`
   - `theta1_deriv_pow_eight_eq_256_discriminant_uncond`
   (The original conditional versions `discriminant_eq_theta1_deriv_div_two_pow_eight` and
   `theta1_deriv_pow_eight_eq_256_discriminant` are preserved for backwards compatibility.)
-/

namespace DbSp2sClean.JacobiDerivative

open ModularForm UpperHalfPlane Complex Metric Filter Topology
open scoped ModularForm UpperHalfPlane

/-- Mathlib4's exact `q`-product formula for the modular discriminant on `ℍ`:
`Δ(z) = q · ∏' n, (1 - q^{n+1})²⁴`. -/
theorem discriminant_eq_q_tprod (z : ℍ) :
    ModularForm.discriminant z =
      Function.Periodic.qParam 1 z * ∏' n : ℕ, (1 - ModularForm.eta_q n z) ^ 24 :=
  ModularForm.discriminant_eq_q_prod z

/-- Exact equality of `cuspFunction 1 Δ` with `q · ∏' n, (1 - q^{n+1})²⁴` on `ball 0 1`. -/
theorem discriminant_cusp_eqOn :
    Set.EqOn (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant)
      (fun q : ℂ => q * ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24) (ball (0 : ℂ) 1) :=
  ModularForm.discriminant_cuspFunction_eqOn

/-- Leading Fourier coefficient of `Δ` is `1`. -/
theorem discriminant_qExpansion_leading :
    (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff 1 = 1 :=
  ModularForm.discriminant_qExpansion_coeff_one

/-- Non-vanishing of `Δ` everywhere on the upper half-plane `ℍ`. -/
theorem discriminant_ne_zero_uhp (z : ℍ) : ModularForm.discriminant z ≠ 0 :=
  ModularForm.discriminant_ne_zero z

/-- Weight-12 modularity of `Δ` under `S : z ↦ -1 / z`. -/
theorem discriminant_S_modularity :
    (ModularForm.discriminant ∣[(12 : ℤ)] ModularGroup.S) = ModularForm.discriminant :=
  ModularForm.discriminant_S_invariant

/-- Weight-12 invariance of `Δ` under `T : z ↦ z + 1`. -/
theorem discriminant_T_modularity :
    (ModularForm.discriminant ∣[(12 : ℤ)] ModularGroup.T) = ModularForm.discriminant :=
  ModularForm.discriminant_T_invariant

/-- Holomorphy of Euler's product `q ↦ ∏' n, (1 - q^{n+1})ᵏ` on the open unit disc. -/
theorem euler_prod_pow_differentiableOn (k : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1)) ^ k) (ball (0 : ℂ) 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow_pow k

/-- The fundamental 8th/24th-power algebraic match `(q8 · φ³)⁸ = q · φ²⁴`. -/
theorem theta1_deriv_pow_eight_alg {q q8 φ : ℂ} (hq8 : q8 ^ 8 = q) :
    (q8 * φ ^ 3) ^ 8 = q * φ ^ 24 := by
  rw [mul_pow, hq8, ← pow_mul]

/-- Normalized form `(2 · q8 · φ³)⁸ = 256 · q · φ²⁴`. -/
theorem two_theta1_deriv_pow_eight_alg {q q8 φ : ℂ} (hq8 : q8 ^ 8 = q) :
    (2 * q8 * φ ^ 3) ^ 8 = 256 * (q * φ ^ 24) := by
  have h := theta1_deriv_pow_eight_alg (φ := φ) hq8
  calc (2 * q8 * φ ^ 3) ^ 8 = 2 ^ 8 * (q8 * φ ^ 3) ^ 8 := by ring
    _ = 256 * (q * φ ^ 24) := by rw [h]; norm_num

/-- Exact truncated Euler cube agrees with Jacobi's derivative series
`1 - 3q + 5q³ - 7q⁶` modulo `q⁷` over ANY `CommRing`. -/
theorem jacobi_deriv_series_mod_q7 {R : Type*} [CommRing R] (q : R) :
    ∃ r : R,
      (∏ k ∈ Finset.Icc 1 6, (1 - q ^ k) ^ 3) - (1 - 3 * q + 5 * q ^ 3 - 7 * q ^ 6) =
        q ^ 7 * r := by
  refine ⟨q ^ 56 - 3 * q ^ 55 + 5 * q ^ 53 - 7 * q ^ 50 + 3 * q ^ 49 - 6 * q ^ 48 -
      6 * q ^ 47 + 18 * q ^ 46 + 9 * q ^ 45 + 9 * q ^ 44 - 12 * q ^ 43 - 6 * q ^ 42 -
      32 * q ^ 41 - 24 * q ^ 40 + 18 * q ^ 39 + 30 * q ^ 38 + 45 * q ^ 37 + 15 * q ^ 36 +
      32 * q ^ 35 - 66 * q ^ 34 - 78 * q ^ 33 - 39 * q ^ 32 - 9 * q ^ 31 + 54 * q ^ 30 +
      56 * q ^ 29 + 117 * q ^ 28 + 6 * q ^ 27 - 49 * q ^ 26 - 81 * q ^ 25 - 81 * q ^ 24 -
      49 * q ^ 23 + 6 * q ^ 22 + 117 * q ^ 21 + 56 * q ^ 20 + 54 * q ^ 19 - 9 * q ^ 18 -
      39 * q ^ 17 - 78 * q ^ 16 - 66 * q ^ 15 + 32 * q ^ 14 + 15 * q ^ 13 + 45 * q ^ 12 +
      30 * q ^ 11 + 18 * q ^ 10 - 24 * q ^ 9 - 32 * q ^ 8 - 6 * q ^ 7 - 12 * q ^ 6 +
      9 * q ^ 5 + 9 * q ^ 4 + 18 * q ^ 3 - 6 * q ^ 2 - 6 * q + 3, ?_⟩
  have hprod : ∏ k ∈ Finset.Icc 1 6, (1 - q ^ k) ^ 3 =
      (1 - q) ^ 3 * (1 - q ^ 2) ^ 3 * (1 - q ^ 3) ^ 3 *
      (1 - q ^ 4) ^ 3 * (1 - q ^ 5) ^ 3 * (1 - q ^ 6) ^ 3 := by
    rw [show (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} by decide]
    simp [Finset.prod_insert, Finset.prod_singleton]
    ring
  rw [hprod]
  ring

/-- Alternating odd coefficient pattern `(-1)ⁿ (2n + 1)`. -/
theorem jacobi_deriv_coeff_pattern (n : ℕ) :
    (((-1 : ℤ) ^ n) * (2 * n + 1 : ℤ)) =
      if n % 2 = 0 then (2 * n + 1 : ℤ) else -(2 * n + 1 : ℤ) := by
  by_cases h : n % 2 = 0
  · rw [ite_eq_left h]
    rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul]
  · rw [ite_eq_right h]
    rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow, neg_one_mul]

/-- Euler's infinite product `φ(q) = ∏' n, (1 - q^{n+1})`. -/
noncomputable def eulerPhi (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1))

/-- Jacobi's alternating triangular series `∑' n, (-1)ⁿ (2n+1) q^{n(n+1)/2}`. -/
noncomputable def jacobiDerivSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2)

/-- Explicit bridge hypothesis for Jacobi's triple-product derivative identity
`∑_{n≥0} (-1)ⁿ (2n+1) q^{n(n+1)/2} = ∏_{n≥1} (1 - qⁿ)³` for all `|q| < 1`. -/
def JacobiTripleProductDeriv : Prop :=
  ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → jacobiDerivSeries q = eulerPhi q ^ 3

/-- Exact 24th-power product identity linking `eulerPhi q ^ 24` to `∏' (1 - q^{n+1})²⁴`. -/
theorem eulerPhi_pow_24_eq_tprod_pow_24 {q : ℂ}
    (hmulti : Multipliable (fun n : ℕ => 1 - q ^ (n + 1))) :
    eulerPhi q ^ 24 = ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24 := by
  unfold eulerPhi
  exact (hmulti.tprod_pow 24).symm

/-- **Main conditional theorem: `Δ(τ) = (θ₁'(0, τ) / 2)⁸` on `ball 0 1`.** -/
theorem discriminant_eq_theta1_deriv_div_two_pow_eight
    (hJ : JacobiTripleProductDeriv)
    {q q8 : ℂ} (hq : q ∈ ball (0 : ℂ) 1) (hq8 : q8 ^ 8 = q)
    (hmulti : Multipliable (fun n : ℕ => 1 - q ^ (n + 1))) :
    (q8 * jacobiDerivSeries q) ^ 8 =
      UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q := by
  rw [hJ q hq, theta1_deriv_pow_eight_alg hq8, eulerPhi_pow_24_eq_tprod_pow_24 hmulti]
  exact (discriminant_cusp_eqOn hq).symm

/-- Normalized form: `(2 · q8 · jacobiDerivSeries q)⁸ = 256 · cuspFunction 1 Δ q`. -/
theorem theta1_deriv_pow_eight_eq_256_discriminant
    (hJ : JacobiTripleProductDeriv)
    {q q8 : ℂ} (hq : q ∈ ball (0 : ℂ) 1) (hq8 : q8 ^ 8 = q)
    (hmulti : Multipliable (fun n : ℕ => 1 - q ^ (n + 1))) :
    (2 * q8 * jacobiDerivSeries q) ^ 8 =
      256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q := by
  have h := discriminant_eq_theta1_deriv_div_two_pow_eight hJ hq hq8 hmulti
  calc (2 * q8 * jacobiDerivSeries q) ^ 8
      = 2 ^ 8 * (q8 * jacobiDerivSeries q) ^ 8 := by ring
    _ = 256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q := by rw [h]; norm_num

/-- Unconditional vanishing of the first `z`-derivative of `jacobiTheta₂` at `z = 0`. -/
theorem jacobiTheta2_deriv_at_zero_eq_zero {τ : ℂ} :
    jacobiTheta₂' 0 τ = 0 := by
  have h := jacobiTheta₂'_neg_left 0 τ
  simp only [neg_zero] at h
  linear_combination (1 / 2 : ℂ) * h

/-! ## Self-Contained Proof of Jacobi's Triple Product & Derivative Identity -/

section JacobiTripleProductProof

open Polynomial

/-- Finite `q`-factorial `∏_{j=0}^{k-1} (1 - q^{2(j+1)})`. -/
private noncomputable def qFac (q : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (1 - q ^ (2 * (j + 1)))

/-- Finite Jacobi polynomial `∏_{k=0}^{N-1} (1 + q^{2k+1} X)(X + q^{2k+1})`. -/
private noncomputable def polyJN (q : ℂ) (N : ℕ) : Polynomial ℂ :=
  ∏ k ∈ Finset.range N, (1 + C (q ^ (2 * k + 1)) * X) * (X + C (q ^ (2 * k + 1)))

private lemma qFac_zero (q : ℂ) : qFac q 0 = 1 := by
  simp [qFac]

private lemma qFac_succ (q : ℂ) (k : ℕ) :
    qFac q (k + 1) = qFac q k * (1 - q ^ (2 * (k + 1))) := by
  simp [qFac, Finset.prod_range_succ]

private lemma qFac_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : qFac q k ≠ 0 := by
  induction k with
  | zero => simp [qFac]
  | succ k ih =>
    rw [qFac_succ]
    refine mul_ne_zero ih ?_
    intro h
    have heq : q ^ (2 * (k + 1)) = 1 := sub_eq_zero.mp h |>.symm
    have hlt : ‖q ^ (2 * (k + 1))‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt

private lemma coeff_comp_C_mul_X (p : Polynomial ℂ) (c : ℂ) (m : ℕ) :
    (p.comp (C c * X)).coeff m = c ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [Polynomial.add_comp, ihp, ihq, mul_add]
  | monomial n a =>
    simp only [monomial_comp, mul_pow, ← C_pow]
    rw [show C a * (C (c ^ n) * X ^ n) = C (a * c ^ n) * X ^ n by rw [← mul_assoc, ← C_mul]]
    simp only [coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h
    · subst h; simp [mul_comm]
    · simp [Ne.symm h]

private lemma polyA_func_eq (q : ℂ) (N : ℕ) :
    (1 + C q * X) * (∏ k ∈ Finset.range N, (1 + C (q ^ (2 * k + 1)) * X)).comp (C (q ^ 2) * X) =
      (1 + C (q ^ (2 * N + 1)) * X) * ∏ k ∈ Finset.range N, (1 + C (q ^ (2 * k + 1)) * X) := by
  rw [Polynomial.prod_comp]
  have hcomp : ∀ k, (1 + C (q ^ (2 * k + 1)) * X).comp (C (q ^ 2) * X) =
      1 + C (q ^ (2 * (k + 1) + 1)) * X := by
    intro k
    simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← C_mul]
    congr 2; congr 1; ring
  simp_rw [hcomp]
  have h1 := Finset.prod_range_succ' (fun k => (1 + C (q ^ (2 * k + 1)) * X)) N
  have h2 := Finset.prod_range_succ (fun k => (1 + C (q ^ (2 * k + 1)) * X)) N
  calc (1 + C q * X) * ∏ k ∈ Finset.range N, (1 + C (q ^ (2 * (k + 1) + 1)) * X)
      = (∏ k ∈ Finset.range N, (1 + C (q ^ (2 * (k + 1) + 1)) * X)) * (1 + C (q ^ (2 * 0 + 1)) * X) := by
          rw [mul_comm]; simp only [mul_zero, zero_add, pow_one]
    _ = ∏ k ∈ Finset.range (N + 1), (1 + C (q ^ (2 * k + 1)) * X) := h1.symm
    _ = (∏ k ∈ Finset.range N, (1 + C (q ^ (2 * k + 1)) * X)) * (1 + C (q ^ (2 * N + 1)) * X) := h2
    _ = (1 + C (q ^ (2 * N + 1)) * X) * ∏ k ∈ Finset.range N, (1 + C (q ^ (2 * k + 1)) * X) := by ring

private lemma polyB_func_eq (q : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (X + C (q ^ (2 * N - 1))) *
        (∏ k ∈ Finset.range N, (X + C (q ^ (2 * k + 1)))).comp (C (q ^ 2) * X) =
      C (q ^ (2 * N - 1)) * (1 + C q * X) *
        ∏ k ∈ Finset.range N, (X + C (q ^ (2 * k + 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Polynomial.prod_comp, Finset.prod_range_succ']
  have h0 : (X + C (q ^ (2 * 0 + 1))).comp (C (q ^ 2) * X) = C q * (1 + C q * X) := by
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    apply Polynomial.funext; intro x
    simp [eval_add, eval_mul, eval_C, eval_X, eval_one]; ring
  have hs : ∀ k, (X + C (q ^ (2 * (k + 1) + 1))).comp (C (q ^ 2) * X) =
      C (q ^ 2) * (X + C (q ^ (2 * k + 1))) := by
    intro k
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    apply Polynomial.funext; intro x
    simp [eval_add, eval_mul, eval_C, eval_X]; ring
  simp_rw [h0, hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← C_pow]
  have hpow : C q * C ((q ^ 2) ^ m) = C (q ^ (2 * (m + 1) - 1)) := by
    rw [← C_mul]; congr 1
    rw [← pow_mul, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring
  have hrec : ∏ k ∈ Finset.range (m + 1), (X + C (q ^ (2 * k + 1))) =
      (∏ k ∈ Finset.range m, (X + C (q ^ (2 * k + 1)))) * (X + C (q ^ (2 * m + 1))) :=
    Finset.prod_range_succ _ m
  rw [hrec, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  calc (X + C (q ^ (2 * m + 1))) *
        ((C ((q ^ 2) ^ m) * ∏ k ∈ Finset.range m, (X + C (q ^ (2 * k + 1)))) * (C q * (1 + C q * X)))
      = (C q * C ((q ^ 2) ^ m)) * (1 + C q * X) *
          ((∏ k ∈ Finset.range m, (X + C (q ^ (2 * k + 1)))) * (X + C (q ^ (2 * m + 1)))) := by ring
    _ = C (q ^ (2 * m + 1)) * (1 + C q * X) *
          ((∏ k ∈ Finset.range m, (X + C (q ^ (2 * k + 1)))) * (X + C (q ^ (2 * m + 1)))) := by
          rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hpow; rw [hpow]

private lemma polyJN_func_eq (q : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (X + C (q ^ (2 * N - 1))) * (polyJN q N).comp (C (q ^ 2) * X) =
      C (q ^ (2 * N - 1)) * (1 + C (q ^ (2 * N + 1)) * X) * polyJN q N := by
  have hsplit : polyJN q N =
      (∏ k ∈ Finset.range N, (1 + C (q ^ (2 * k + 1)) * X)) *
      (∏ k ∈ Finset.range N, (X + C (q ^ (2 * k + 1)))) := by
    simp [polyJN, Finset.prod_mul_distrib]
  have hne : (1 + C q * X : Polynomial ℂ) ≠ 0 := by
    intro h
    have hc := congr_arg (fun p : Polynomial ℂ => p.coeff 0) h
    simp at hc
  apply mul_left_cancel₀ hne
  rw [hsplit, Polynomial.mul_comp]
  set A : Polynomial ℂ := ∏ k ∈ Finset.range N, (1 + C (q ^ (2 * k + 1)) * X)
  set B : Polynomial ℂ := ∏ k ∈ Finset.range N, (X + C (q ^ (2 * k + 1)))
  set Ac : Polynomial ℂ := A.comp (C (q ^ 2) * X)
  set Bc : Polynomial ℂ := B.comp (C (q ^ 2) * X)
  set p0 : Polynomial ℂ := 1 + C q * X
  set p1 : Polynomial ℂ := X + C (q ^ (2 * N - 1))
  set p2 : Polynomial ℂ := 1 + C (q ^ (2 * N + 1)) * X
  set c1 : Polynomial ℂ := C (q ^ (2 * N - 1))
  have hA : p0 * Ac = p2 * A := polyA_func_eq q N
  have hB : p1 * Bc = c1 * p0 * B := polyB_func_eq q hN
  calc p0 * (p1 * (Ac * Bc))
      = (p0 * Ac) * (p1 * Bc) := by ring
    _ = (p2 * A) * (c1 * p0 * B) := by rw [hA, hB]
    _ = p0 * (c1 * p2 * (A * B)) := by ring

private lemma polyJN_natDegree_le (q : ℂ) (N : ℕ) : (polyJN q N).natDegree ≤ 2 * N := by
  unfold polyJN
  calc (∏ k ∈ Finset.range N, (1 + C (q ^ (2 * k + 1)) * X) * (X + C (q ^ (2 * k + 1)))).natDegree
      ≤ ∑ k ∈ Finset.range N, ((1 + C (q ^ (2 * k + 1)) * X) * (X + C (q ^ (2 * k + 1)))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc ((1 + C (q ^ (2 * i + 1)) * X) * (X + C (q ^ (2 * i + 1)))).natDegree
            ≤ (1 + C (q ^ (2 * i + 1)) * X).natDegree + (X + C (q ^ (2 * i + 1))).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 1 + 1 := by
              gcongr
              · exact (Polynomial.natDegree_add_le _ _).trans (by
                  simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
                  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
              · exact (Polynomial.natDegree_add_le _ _).trans (by
                  simp [Polynomial.natDegree_C])
          _ = 2 := rfl
    _ = 2 * N := by simp [mul_comm]

private lemma polyJN_coeff_rec (q : ℂ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    q ^ (2 * N - 1) * (1 - q ^ (2 * (k + 1))) * (polyJN q N).coeff (k + 1) =
      q ^ (2 * k) * (1 - q ^ (2 * (2 * N - k))) * (polyJN q N).coeff k := by
  by_cases hk : k ≤ 2 * N
  · have h := congr_arg (fun p : Polynomial ℂ => p.coeff (k + 1)) (polyJN_func_eq q hN)
    have hlhs : ((X + C (q ^ (2 * N - 1))) * (polyJN q N).comp (C (q ^ 2) * X)).coeff (k + 1) =
        q ^ (2 * k) * (polyJN q N).coeff k +
        q ^ (2 * N - 1) * q ^ (2 * (k + 1)) * (polyJN q N).coeff (k + 1) := by
      rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul, coeff_comp_C_mul_X, coeff_comp_C_mul_X]
      rw [← pow_mul, ← pow_mul]
      ring
    have hrhs : (C (q ^ (2 * N - 1)) * (1 + C (q ^ (2 * N + 1)) * X) * polyJN q N).coeff (k + 1) =
        q ^ (2 * N - 1) * (polyJN q N).coeff (k + 1) +
        q ^ (4 * N) * (polyJN q N).coeff k := by
      rw [mul_assoc, add_mul, one_mul, mul_assoc, coeff_C_mul, coeff_add, coeff_C_mul, coeff_X_mul]
      have hpow : q ^ (2 * N - 1) * q ^ (2 * N + 1) = q ^ (4 * N) := by
        rw [← pow_add]; congr 1; omega
      rw [mul_add, ← mul_assoc, hpow]
    rw [hlhs, hrhs] at h
    have hexp : q ^ (2 * k) * q ^ (2 * (2 * N - k)) = q ^ (4 * N) := by
      rw [← pow_add]; congr 1; omega
    linear_combination -h + (polyJN q N).coeff k * hexp
  · have hdeg : (polyJN q N).natDegree ≤ 2 * N := by
      exact polyJN_natDegree_le q N
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (polyJN q N).natDegree < k + 1),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (polyJN q N).natDegree < k)]
    simp

private lemma sum_odd_eq_sq (N : ℕ) : ∑ k ∈ Finset.range N, (2 * k + 1) = N ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma polyJN_coeff_zero (q : ℂ) (N : ℕ) :
    (polyJN q N).coeff 0 = q ^ (N ^ 2) := by
  unfold polyJN
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp only [eval_mul, eval_add, eval_one, eval_C, eval_X, mul_zero, add_zero, zero_add, one_mul]
  rw [Finset.prod_pow_eq_pow_sum, sum_odd_eq_sq]

private lemma polyJN_coeff {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) (hk : k ≤ 2 * N) :
    (polyJN q N).coeff k =
      q ^ (((k : ℤ) - (N : ℤ)).natAbs ^ 2) * qFac q (2 * N) /
        (qFac q k * qFac q (2 * N - k)) := by
  by_cases hN : N = 0
  · subst hN
    have : k = 0 := by omega
    subst this
    simp [polyJN, qFac]
  have hN1 : 1 ≤ N := by omega
  induction k with
  | zero =>
    rw [polyJN_coeff_zero, qFac_zero, one_mul, Nat.sub_zero,
      mul_div_cancel_right₀ _ (qFac_ne_zero hq (2 * N))]
    simp
  | succ k ih =>
    have hk_le : k ≤ 2 * N := by omega
    have hrec := polyJN_coeff_rec q hN1 k
    rw [ih hk_le] at hrec
    have hqpow_ne : q ^ (2 * N - 1) ≠ 0 := pow_ne_zero _ hq0
    have hfac_ne : (1 - q ^ (2 * (k + 1))) ≠ 0 := by
      intro h
      have heq : q ^ (2 * (k + 1)) = 1 := (sub_eq_zero.mp h).symm
      have hlt : ‖q ^ (2 * (k + 1))‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hq1_ne : qFac q (k + 1) ≠ 0 := qFac_ne_zero hq (k + 1)
    have hqk_ne : qFac q k ≠ 0 := qFac_ne_zero hq k
    have hq2Nk_ne : qFac q (2 * N - (k + 1)) ≠ 0 := qFac_ne_zero hq (2 * N - (k + 1))
    have hq2N_eq : qFac q (2 * N - k) = qFac q (2 * N - (k + 1)) * (1 - q ^ (2 * (2 * N - k))) := by
      have heq : 2 * N - k = (2 * N - (k + 1)) + 1 := by omega
      rw [heq, qFac_succ]
    have hsub_ne : (1 - q ^ (2 * (2 * N - k))) ≠ 0 := by
      intro h
      have heq : q ^ (2 * (2 * N - k)) = 1 := (sub_eq_zero.mp h).symm
      have hlt : ‖q ^ (2 * (2 * N - k))‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hexp_eq : (2 * N - 1) + (((k + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 =
        2 * k + ((k : ℤ) - (N : ℤ)).natAbs ^ 2 := by
      zify [show 1 ≤ 2 * N by omega]
      simp only [sq_abs]; ring
    have hq_exp : q ^ (2 * N - 1) * q ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 =
        q ^ (2 * k) * q ^ ((k : ℤ) - (N : ℤ)).natAbs ^ 2 := by
      rw [← pow_add, ← pow_add, hexp_eq]
    apply mul_left_cancel₀ (mul_ne_zero hqpow_ne hfac_ne)
    rw [hrec, hq2N_eq, qFac_succ]
    field_simp [hqk_ne, hq2Nk_ne, hfac_ne, hsub_ne]
    linear_combination qFac q (2 * N) * (-hq_exp)

/-- Finite Jacobi Triple Product for `q ≠ 0`, `‖q‖ < 1`, `w ≠ 0`, and any `N : ℕ`. -/
private theorem jacobi_triple_product_finite {q w : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hw : w ≠ 0) (N : ℕ) :
    (∏ k ∈ Finset.range N, (1 + w * q ^ (2 * k + 1)) * (1 + w⁻¹ * q ^ (2 * k + 1))) =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        w ^ m * q ^ (m.natAbs ^ 2) * qFac q (2 * N) /
          (qFac q (N + m).toNat * qFac q (N - m).toNat) := by
  have heval_lhs : (w ^ (-(N : ℤ))) * (polyJN q N).eval w =
      ∏ k ∈ Finset.range N, (1 + w * q ^ (2 * k + 1)) * (1 + w⁻¹ * q ^ (2 * k + 1)) := by
    unfold polyJN
    rw [Polynomial.eval_prod]
    have hprod_w : w ^ (-(N : ℤ)) = ∏ _k ∈ Finset.range N, w⁻¹ := by
      simp [zpow_neg, zpow_natCast]
    rw [hprod_w, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [eval_mul, eval_add, eval_one, eval_C, eval_X]
    field_simp [hw]
  rw [← heval_lhs, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (polyJN_natDegree_le q N)),
    Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => (k : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]; omega
  · intro a _ b _ h; omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨(N + m).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [polyJN_coeff hq0 hq N k (by omega)]
    have hk1 : ((N : ℤ) + ((k : ℤ) - (N : ℤ))).toNat = k := by omega
    have hk2 : ((N : ℤ) - ((k : ℤ) - (N : ℤ))).toNat = 2 * N - k := by omega
    rw [hk1, hk2]
    have hw_pow : w ^ (-(N : ℤ)) * w ^ k = w ^ ((k : ℤ) - (N : ℤ)) := by
      rw [← zpow_natCast w k, ← zpow_add₀ hw]; congr 1; omega
    calc w ^ (-(N : ℤ)) *
          (q ^ (((k : ℤ) - (N : ℤ)).natAbs ^ 2) * qFac q (2 * N) /
              (qFac q k * qFac q (2 * N - k)) * w ^ k)
        = (w ^ (-(N : ℤ)) * w ^ k) * q ^ (((k : ℤ) - (N : ℤ)).natAbs ^ 2) * qFac q (2 * N) /
            (qFac q k * qFac q (2 * N - k)) := by ring
      _ = w ^ ((k : ℤ) - (N : ℤ)) * q ^ (((k : ℤ) - (N : ℤ)).natAbs ^ 2) * qFac q (2 * N) /
            (qFac q k * qFac q (2 * N - k)) := by rw [hw_pow]

private lemma summable_norm_pow_mul {c : ℂ} (hc : ‖c‖ < 1) (a : ℂ) (k : ℕ) :
    Summable (fun n : ℕ => ‖a * c ^ (n + k)‖) := by
  have hg : Summable (fun n : ℕ => ‖a‖ * ‖c‖ ^ k * ‖c‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg c) hc).mul_left _
  refine hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow, pow_add]
  linarith [mul_comm (‖c‖ ^ n) (‖c‖ ^ k)]

private lemma multipliable_one_add_mul_pow {c : ℂ} (hc : ‖c‖ < 1) (a : ℂ) (k : ℕ) :
    Multipliable (fun n : ℕ => 1 + a * c ^ (n + k)) :=
  multipliable_one_add_of_summable (summable_norm_pow_mul hc a k)

private lemma multipliable_one_sub_pow_succ {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) := by
  have h := multipliable_one_add_mul_pow hq (-1) 1
  convert h using 1; ext n; ring

private lemma multipliable_one_sub_mul_pow_succ {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    Multipliable (fun n : ℕ => 1 - u * q ^ (n + 1)) := by
  have h := multipliable_one_add_mul_pow hq (-u) 1
  convert h using 1; ext n; ring

private lemma multipliable_qFac_seq {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun j : ℕ => 1 - q ^ (2 * (j + 1))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := multipliable_one_add_mul_pow hq2 (-1) 1
  convert h using 1; ext j
  rw [← pow_mul]; ring

private lemma qFac_tprod_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' j : ℕ, (1 - q ^ (2 * (j + 1)))) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs : Summable (fun j : ℕ => ‖-q ^ (2 * (j + 1))‖) := by
    have h := summable_norm_pow_mul hq2 (-1) 1
    convert h using 1; ext j
    simp only [neg_mul, one_mul, norm_neg, ← pow_mul]
  have hne : ∀ j : ℕ, 1 + (-q ^ (2 * (j + 1))) ≠ 0 := by
    intro j h
    have heq : q ^ (2 * (j + 1)) = 1 := by linear_combination -h
    have hlt : ‖q ^ (2 * (j + 1))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h := tprod_one_add_ne_zero_of_summable hne hs
  convert h using 1

private lemma qFac_tendsto_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => qFac q n) atTop (𝓝 (∏' j : ℕ, (1 - q ^ (2 * (j + 1))))) :=
  (multipliable_qFac_seq hq).hasProd.tendsto_prod_nat

private lemma real_one_sub_tprod_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < ∏' j : ℕ, (1 - r ^ (2 * (j + 1))) := by
  have hsum : Summable (fun j : ℕ => ‖-(r ^ (2 * (j + 1)))‖) := by
    have hg : Summable (fun j : ℕ => r ^ 2 * (r ^ 2) ^ j) :=
      (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left _
    refine hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hr0 _), ← pow_mul,
      show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
  have hne : ∀ j : ℕ, 1 + (-(r ^ (2 * (j + 1)))) ≠ 0 := by
    intro j h
    have heq : r ^ (2 * (j + 1)) = 1 := by linarith
    have hlt : r ^ (2 * (j + 1)) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
    linarith
  have htne : (∏' j : ℕ, (1 - r ^ (2 * (j + 1)))) ≠ 0 := by
    have h := tprod_one_add_ne_zero_of_summable hne hsum
    convert h using 1
  have hmulti : Multipliable (fun j : ℕ => 1 - r ^ (2 * (j + 1))) := by
    have h := multipliable_one_add_of_summable hsum
    convert h using 1
  have hnonneg : 0 ≤ ∏' j : ℕ, (1 - r ^ (2 * (j + 1))) :=
    ge_of_tendsto hmulti.hasProd.tendsto_prod_nat (Eventually.of_forall fun n =>
      Finset.prod_nonneg fun j _ => sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le))
  exact lt_of_le_of_ne hnonneg htne.symm

private lemma real_one_sub_prod_ge_tprod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    (∏' j : ℕ, (1 - r ^ (2 * (j + 1)))) ≤ ∏ j ∈ Finset.range k, (1 - r ^ (2 * (j + 1))) := by
  have hsum : Summable (fun j : ℕ => ‖-(r ^ (2 * (j + 1)))‖) := by
    have hg : Summable (fun j : ℕ => r ^ 2 * (r ^ 2) ^ j) :=
      (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left _
    refine hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hr0 _), ← pow_mul,
      show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
  have hmulti : Multipliable (fun j : ℕ => 1 - r ^ (2 * (j + 1))) := by
    have h := multipliable_one_add_of_summable hsum
    convert h using 1
  have hanti : Antitone (fun n : ℕ => ∏ j ∈ Finset.range n, (1 - r ^ (2 * (j + 1)))) :=
    antitone_nat_of_succ_le fun n => by
      rw [Finset.prod_range_succ]
      have hpos : 0 ≤ ∏ j ∈ Finset.range n, (1 - r ^ (2 * (j + 1))) :=
        Finset.prod_nonneg fun j _ => sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
      have hle : 1 - r ^ (2 * (n + 1)) ≤ 1 := sub_le_self _ (pow_nonneg hr0 _)
      nlinarith
  exact le_of_tendsto hmulti.hasProd.tendsto_prod_nat
    (Filter.eventually_atTop.mpr ⟨k, fun n hn => hanti hn⟩)

private lemma real_one_add_prod_le_tprod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    (∏ j ∈ Finset.range k, (1 + r ^ (2 * (j + 1)))) ≤ ∏' j : ℕ, (1 + r ^ (2 * (j + 1))) := by
  have hsum : Summable (fun j : ℕ => ‖r ^ (2 * (j + 1))‖) := by
    have hg : Summable (fun j : ℕ => r ^ 2 * (r ^ 2) ^ j) :=
      (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left _
    refine hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    rw [Real.norm_of_nonneg (pow_nonneg hr0 _), ← pow_mul,
      show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
  have hmulti : Multipliable (fun j : ℕ => 1 + r ^ (2 * (j + 1))) :=
    multipliable_one_add_of_summable hsum
  have hmono : Monotone (fun n : ℕ => ∏ j ∈ Finset.range n, (1 + r ^ (2 * (j + 1)))) :=
    monotone_nat_of_le_succ fun n => by
      rw [Finset.prod_range_succ]
      have hpos : 0 ≤ ∏ j ∈ Finset.range n, (1 + r ^ (2 * (j + 1))) :=
        Finset.prod_nonneg fun j _ => by linarith [pow_nonneg hr0 (2 * (j + 1))]
      have hge : 1 ≤ 1 + r ^ (2 * (n + 1)) := by linarith [pow_nonneg hr0 (2 * (n + 1))]
      nlinarith
  exact ge_of_tendsto hmulti.hasProd.tendsto_prod_nat (Filter.eventually_atTop.mpr ⟨k, fun n hn => hmono hn⟩)

private lemma qFac_norm_bounds {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    (∏' j : ℕ, (1 - ‖q‖ ^ (2 * (j + 1)))) ≤ ‖qFac q k‖ ∧
    ‖qFac q k‖ ≤ (∏' j : ℕ, (1 + ‖q‖ ^ (2 * (j + 1)))) := by
  constructor
  · calc (∏' j : ℕ, (1 - ‖q‖ ^ (2 * (j + 1))))
        ≤ ∏ j ∈ Finset.range k, (1 - ‖q‖ ^ (2 * (j + 1))) :=
          real_one_sub_prod_ge_tprod (norm_nonneg q) hq k
      _ ≤ ∏ j ∈ Finset.range k, ‖1 - q ^ (2 * (j + 1))‖ :=
          Finset.prod_le_prod₀ (fun j _ => sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))
            fun j _ => by
              have h := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (j + 1)))
              simpa [norm_one, norm_pow] using h
      _ = ‖qFac q k‖ := by simp [qFac, norm_prod]
  · calc ‖qFac q k‖
        = ∏ j ∈ Finset.range k, ‖1 - q ^ (2 * (j + 1))‖ := by simp [qFac, norm_prod]
      _ ≤ ∏ j ∈ Finset.range k, (1 + ‖q‖ ^ (2 * (j + 1))) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
            have h := norm_sub_le (1 : ℂ) (q ^ (2 * (j + 1)))
            simpa [norm_one, norm_pow] using h
      _ ≤ ∏' j : ℕ, (1 + ‖q‖ ^ (2 * (j + 1))) :=
          real_one_add_prod_le_tprod (norm_nonneg q) hq k

private lemma summable_pow_mul_pow_sq {r c : ℝ} (hr : 0 ≤ r) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable (fun n : ℕ => r ^ n * c ^ (n ^ 2)) := by
  have hlim : Tendsto (fun n : ℕ => r * c ^ n) atTop (𝓝 (r * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul r
  rw [mul_zero] at hlim
  have hev : ∀ᶠ n : ℕ in atTop, r * c ^ n < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hev] with n hn
  -- Wait: ratio test directly on `f n = r^n * c^(n^2)`: `f (n+1) = r * c^(2n+1) * f n ≤ r * c^n * f n`
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg hc0 _)),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg hc0 _))]
  have hpow : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  rw [pow_succ, hpow, pow_add]
  have hcle : c ^ (2 * n + 1) ≤ c ^ n := pow_le_pow_of_le_one hc0 hc1.le (by omega)
  calc r ^ n * r * (c ^ (n ^ 2) * c ^ (2 * n + 1))
      = (r * c ^ (2 * n + 1)) * (r ^ n * c ^ (n ^ 2)) := by ring
    _ ≤ (r * c ^ n) * (r ^ n * c ^ (n ^ 2)) := by gcongr
    _ ≤ (1 / 2) * (r ^ n * c ^ (n ^ 2)) := by gcongr

private lemma summable_zpow_mul_pow_sq {q w : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun m : ℤ => ‖w ^ m * q ^ (m.natAbs ^ 2)‖) := by
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · have h := summable_pow_mul_pow_sq (norm_nonneg w) (norm_nonneg q) hq
    refine h.congr fun n => ?_
    simp [norm_pow, zpow_natCast]
  · have h := summable_pow_mul_pow_sq (norm_nonneg w⁻¹) (norm_nonneg q) hq
    have hshift : Summable (fun n : ℕ => ‖w⁻¹‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2)) :=
      (summable_nat_add_iff 1).mpr h
    refine hshift.congr fun n => ?_
    rw [norm_mul, norm_zpow, norm_pow, zpow_neg,
      show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, norm_inv]
    rw [← inv_pow, show (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 by omega]

/-- **Jacobi Triple Product Identity** for all `q, w ∈ ℂ` with `‖q‖ < 1` and `w ≠ 0`. -/
theorem jacobi_triple_product {q w : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    (∏' k : ℕ, (1 - q ^ (2 * (k + 1))) * (1 + w * q ^ (2 * k + 1)) *
        (1 + w⁻¹ * q ^ (2 * k + 1))) =
      ∑' m : ℤ, w ^ m * q ^ (m.natAbs ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs : (∏' k : ℕ, (1 - (0 : ℂ) ^ (2 * (k + 1))) * (1 + w * (0 : ℂ) ^ (2 * k + 1)) *
        (1 + w⁻¹ * (0 : ℂ) ^ (2 * k + 1))) = 1 := by
      have h1 : ∀ k : ℕ, (1 - (0 : ℂ) ^ (2 * (k + 1))) * (1 + w * (0 : ℂ) ^ (2 * k + 1)) *
          (1 + w⁻¹ * (0 : ℂ) ^ (2 * k + 1)) = 1 := by
        intro k
        simp [zero_pow (by omega : 2 * (k + 1) ≠ 0), zero_pow (by omega : 2 * k + 1 ≠ 0)]
      simp_rw [h1, tprod_one]
    have hrhs : (∑' m : ℤ, w ^ m * (0 : ℂ) ^ (m.natAbs ^ 2)) = 1 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro m hm
        have hne : m.natAbs ^ 2 ≠ 0 := by positivity
        simp [zero_pow hne]
    rw [hlhs, hrhs]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hm1 : Multipliable (fun k : ℕ => 1 - q ^ (2 * (k + 1))) := multipliable_qFac_seq hq
  have hm2 : Multipliable (fun k : ℕ => 1 + w * q ^ (2 * k + 1)) := by
    have h := multipliable_one_add_mul_pow hq2 (w * q) 0
    convert h using 1; ext k; rw [add_zero, ← pow_mul]; ring
  have hm3 : Multipliable (fun k : ℕ => 1 + w⁻¹ * q ^ (2 * k + 1)) := by
    have h := multipliable_one_add_mul_pow hq2 (w⁻¹ * q) 0
    convert h using 1; ext k; rw [add_zero, ← pow_mul]; ring
  have hprod_split :
      (∏' k : ℕ, (1 - q ^ (2 * (k + 1))) * (1 + w * q ^ (2 * k + 1)) *
          (1 + w⁻¹ * q ^ (2 * k + 1))) =
        (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) *
          (∏' k : ℕ, (1 + w * q ^ (2 * k + 1)) * (1 + w⁻¹ * q ^ (2 * k + 1))) := by
    rw [show (fun k : ℕ => (1 - q ^ (2 * (k + 1))) * (1 + w * q ^ (2 * k + 1)) *
        (1 + w⁻¹ * q ^ (2 * k + 1))) =
      (fun k : ℕ => (1 - q ^ (2 * (k + 1))) *
        ((1 + w * q ^ (2 * k + 1)) * (1 + w⁻¹ * q ^ (2 * k + 1)))) by ext k; ring]
    exact hm1.tprod_mul (hm2.mul hm3)
  rw [hprod_split]
  set P : ℂ := ∏' j : ℕ, (1 - q ^ (2 * (j + 1))) with hP_def
  have hP_ne : P ≠ 0 := qFac_tprod_ne_zero hq
  set L : ℝ := ∏' j : ℕ, (1 - ‖q‖ ^ (2 * (j + 1))) with hL_def
  set U : ℝ := ∏' j : ℕ, (1 + ‖q‖ ^ (2 * (j + 1))) with hU_def
  have hL_pos : 0 < L := real_one_sub_tprod_pos (norm_nonneg q) hq
  have hU_nonneg : 0 ≤ U := le_trans (by norm_num : (0 : ℝ) ≤ 1)
    (le_trans (by simp : (1 : ℝ) ≤ ∏ j ∈ Finset.range 0, (1 + ‖q‖ ^ (2 * (j + 1))))
      (real_one_add_prod_le_tprod (norm_nonneg q) hq 0))
  -- Define RHS terms supported on Icc (-N) N
  let f : ℕ → ℤ → ℂ := fun N m =>
    if m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then
      w ^ m * q ^ (m.natAbs ^ 2) * qFac q (2 * N) /
        (qFac q (N + m).toNat * qFac q (N - m).toNat)
    else 0
  let g : ℤ → ℂ := fun m => w ^ m * q ^ (m.natAbs ^ 2) * P⁻¹
  let b : ℤ → ℝ := fun m => ‖w ^ m * q ^ (m.natAbs ^ 2)‖ * (U / L ^ 2)
  have hsum_b : Summable b := (summable_zpow_mul_pow_sq hq).mul_right (U / L ^ 2)
  have hpoint : ∀ m : ℤ, Tendsto (fun N : ℕ => f N m) atTop (𝓝 (g m)) := by
    intro m
    have hmem : ∀ᶠ N : ℕ in atTop, m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      refine Filter.eventually_atTop.mpr ⟨m.natAbs, fun N hN => ?_⟩
      rw [Finset.mem_Icc]; omega
    have ht1 : Tendsto (fun N : ℕ => qFac q (2 * N)) atTop (𝓝 P) :=
      (qFac_tendsto_tprod hq).comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    have ht2 : Tendsto (fun N : ℕ => qFac q (N + m).toNat) atTop (𝓝 P) := by
      refine (qFac_tendsto_tprod hq).comp ?_
      refine tendsto_atTop_atTop.mpr fun k => ⟨k + m.natAbs, fun N hN => by omega⟩
    have ht3 : Tendsto (fun N : ℕ => qFac q (N - m).toNat) atTop (𝓝 P) := by
      refine (qFac_tendsto_tprod hq).comp ?_
      refine tendsto_atTop_atTop.mpr fun k => ⟨k + m.natAbs, fun N hN => by omega⟩
    have ht_ratio : Tendsto (fun N : ℕ =>
        qFac q (2 * N) / (qFac q (N + m).toNat * qFac q (N - m).toNat)) atTop (𝓝 P⁻¹) := by
      have h := ht1.div (ht2.mul ht3) (mul_ne_zero hP_ne hP_ne)
      convert h using 1
      field_simp [hP_ne]
    have ht_full := ht_ratio.const_mul (w ^ m * q ^ (m.natAbs ^ 2))
    refine ht_full.congr' ?_
    filter_upwards [hmem] with N hN
    simp only [f, hN, ↓reduceIte]
    ring
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ m : ℤ, ‖f N m‖ ≤ b m := by
    refine Eventually.of_forall fun N m => ?_
    simp only [f, b]
    split_ifs with hm
    · rw [norm_div, norm_mul, norm_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hU1 := (qFac_norm_bounds hq (2 * N)).2
      have hL1 := (qFac_norm_bounds hq (N + m).toNat).1
      have hL2 := (qFac_norm_bounds hq (N - m).toNat).1
      have hden_ge : L ^ 2 ≤ ‖qFac q (N + m).toNat‖ * ‖qFac q (N - m).toNat‖ := by
        rw [sq]; exact mul_le_mul hL1 hL2 hL_pos.le (norm_nonneg _)
      exact div_le_div₀ hU_nonneg hU1 (sq_pos_of_pos hL_pos) (by rwa [norm_mul])
    · simp only [norm_zero]
      exact mul_nonneg (norm_nonneg _) (div_nonneg hU_nonneg (sq_nonneg L))
  have ht_rhs : Tendsto (fun N : ℕ => ∑' m : ℤ, f N m) atTop (𝓝 (∑' m : ℤ, g m)) :=
    tendsto_tsum_of_dominated_convergence hsum_b hpoint hbound
  have ht_lhs : Tendsto (fun N : ℕ =>
      ∏ k ∈ Finset.range N, (1 + w * q ^ (2 * k + 1)) * (1 + w⁻¹ * q ^ (2 * k + 1)))
      atTop (𝓝 (∏' k : ℕ, (1 + w * q ^ (2 * k + 1)) * (1 + w⁻¹ * q ^ (2 * k + 1)))) :=
    (hm2.mul hm3).hasProd.tendsto_prod_nat
  have heq_seq : ∀ N : ℕ,
      (∏ k ∈ Finset.range N, (1 + w * q ^ (2 * k + 1)) * (1 + w⁻¹ * q ^ (2 * k + 1))) =
        ∑' m : ℤ, f N m := by
    intro N
    rw [jacobi_triple_product_finite hq0 hq hw N]
    symm
    have hz : ∀ m : ℤ, m ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) → f N m = 0 := fun m hm => ite_eq_right hm
    rw [tsum_eq_sum hz]
    exact Finset.sum_congr rfl fun m hm => ite_eq_left hm
  have hlim_eq : (∏' k : ℕ, (1 + w * q ^ (2 * k + 1)) * (1 + w⁻¹ * q ^ (2 * k + 1))) =
      ∑' m : ℤ, g m := by
    simp_rw [heq_seq] at ht_lhs
    exact tendsto_nhds_unique ht_lhs ht_rhs
  rw [hlim_eq]
  simp only [g, tsum_mul_right]
  field_simp [hP_ne]

/-! ### Step 3: Deduce `JacobiTripleProductDeriv` from `jacobi_triple_product` -/

private def tri (m : ℤ) : ℕ := (m * (m + 1) / 2).toNat

private lemma two_mul_tri (m : ℤ) : 2 * (tri m : ℤ) = m * (m + 1) := by
  unfold tri
  have hnonneg : 0 ≤ m * (m + 1) := by
    rcases le_or_gt 0 m with h | h
    · positivity
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  have heven : 2 ∣ m * (m + 1) := Int.even_mul_succ_self m |>.two_dvd
  have hdiv_nonneg : 0 ≤ m * (m + 1) / 2 := Int.ediv_nonneg hnonneg (by norm_num)
  rw [Int.toNat_of_nonneg hdiv_nonneg]
  exact Int.mul_ediv_cancel' heven

private lemma tri_nat (n : ℕ) : tri (n : ℤ) = n * (n + 1) / 2 := by
  unfold tri
  have : ((n : ℤ) * ((n : ℤ) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    push_cast; rfl
  rw [this, Int.toNat_natCast]

private lemma tri_neg_succ (n : ℕ) : tri (-(n + 1 : ℤ)) = tri (n : ℤ) := by
  unfold tri
  congr 1
  congr 1
  ring

private lemma neg_one_zpow_neg_succ (n : ℕ) : (-1 : ℂ) ^ (-(n + 1 : ℤ)) = -((-1 : ℂ) ^ n) := by
  rw [zpow_neg, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
    pow_succ, mul_neg_one, inv_neg, ← inv_pow, inv_neg, inv_one]

private lemma summable_pow_mul_pow_tri {r c : ℝ} (hr : 0 ≤ r) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable (fun n : ℕ => r ^ n * c ^ (n * (n + 1) / 2)) := by
  have hlim : Tendsto (fun n : ℕ => r * c ^ ((n + 1) / 2)) atTop (𝓝 (r * 0)) := by
    refine Tendsto.const_mul r ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp ?_)
    exact tendsto_atTop_atTop.mpr fun k => ⟨2 * k, fun n hn => by omega⟩
  rw [mul_zero] at hlim
  have hev : ∀ᶠ n : ℕ in atTop, r * c ^ ((n + 1) / 2) ≤ 1 / 2 :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hev] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg hc0 _)),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg hc0 _))]
  have htri_succ : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
    have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    omega
  rw [pow_succ, htri_succ, pow_add]
  have hcle : c ^ (n + 1) ≤ c ^ ((n + 1) / 2) := pow_le_pow_of_le_one hc0 hc1.le (Nat.div_le_self _ _)
  calc r ^ n * r * (c ^ (n * (n + 1) / 2) * c ^ (n + 1))
      = (r * c ^ (n + 1)) * (r ^ n * c ^ (n * (n + 1) / 2)) := by ring
    _ ≤ (r * c ^ ((n + 1) / 2)) * (r ^ n * c ^ (n * (n + 1) / 2)) := by gcongr
    _ ≤ (1 / 2) * (r ^ n * c ^ (n * (n + 1) / 2)) := by gcongr

private lemma summable_nat_mul_pow_mul_pow_tri {r c : ℝ} (hr : 0 ≤ r) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ n * c ^ (n * (n + 1) / 2)) := by
  have h := summable_pow_mul_pow_tri (show 0 ≤ 2 * r by linarith) hc0 hc1
  refine h.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [mul_pow]
  gcongr

private lemma summable_jacobi_deriv_int {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun m : ℤ => (-1 : ℂ) ^ m * (m : ℂ) * q ^ tri m) := by
  refine Summable.of_norm ?_
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · have h := summable_nat_mul_pow_mul_pow_tri (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg q) hq
    refine h.congr fun n => ?_
    simp [norm_pow, zpow_natCast, tri_nat]
  · have h := summable_nat_mul_pow_mul_pow_tri (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg q) hq
    have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖q‖ ^ (n * (n + 1) / 2)) := by
      have h1 := summable_pow_mul_pow_tri (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg q) hq
      have hsum := h.add h1
      refine hsum.congr fun n => by simp; ring
    refine h2.congr fun n => ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow,
      tri_neg_succ, tri_nat]
    congr 1
    have : (-(↑n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.cast_neg, norm_neg, Int.cast_natCast, Complex.norm_natCast]
    push_cast; rfl

private lemma continuousAt_tprod_one_sub_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    ContinuousAt (fun u : ℂ => ∏' k : ℕ, (1 - u * q ^ (k + 1))) 1 := by
  let K : Set ℂ := closedBall (1 : ℂ) (1 / 2)
  have hK : IsCompact K := isCompact_closedBall 1 (1 / 2)
  have hu : Summable (fun k : ℕ => (2 : ℝ) * ‖q‖ ^ (k + 1)) := by
    have hg : Summable (fun k : ℕ => 2 * ‖q‖ * ‖q‖ ^ k) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
    refine hg.congr fun k => by rw [pow_succ]; ring
  have hbound : ∀ᶠ k : ℕ in atTop, ∀ u ∈ K, ‖-u * q ^ (k + 1)‖ ≤ 2 * ‖q‖ ^ (k + 1) := by
    refine Eventually.of_forall fun k u huK => ?_
    rw [norm_mul, norm_neg, norm_pow]
    have hnorm_u : ‖u‖ ≤ 2 := by
      have hd : ‖u - 1‖ ≤ 1 / 2 := by simpa [K, mem_closedBall, dist_eq_norm] using huK
      have htri := norm_add_le (u - 1) 1
      have : ‖u‖ ≤ ‖u - 1‖ + ‖(1 : ℂ)‖ := by simpa using htri
      linarith [norm_one (α := ℂ)]
    gcongr
  have hcts : ∀ k : ℕ, ContinuousOn (fun u : ℂ => -u * q ^ (k + 1)) K :=
    fun k => (continuous_neg.mul continuous_const).continuousOn
  have hp : HasProdUniformlyOn (fun k u => 1 + (-u * q ^ (k + 1)))
      (fun u => ∏' k : ℕ, (1 + (-u * q ^ (k + 1)))) K :=
    hu.hasProdUniformlyOn_nat_one_add hK hbound hcts
  have hcont_range : ∀ n : ℕ, ContinuousOn (fun u : ℂ => ∏ k ∈ Finset.range n, (1 + (-u * q ^ (k + 1)))) K := by
    intro n; induction n with
    | zero => simpa using continuousOn_const
    | succ n ih =>
      have hstep : ContinuousOn (fun u : ℂ => 1 + (-u * q ^ (n + 1))) K :=
        (continuous_const.add (continuous_neg.mul continuous_const)).continuousOn
      exact (ih.mul hstep).congr fun u _ => by rw [Finset.prod_range_succ]; rfl
  have hcontOn : ContinuousOn (fun u => ∏' k : ℕ, (1 + (-u * q ^ (k + 1)))) K :=
    hp.tendstoUniformlyOn_finsetRange.continuousOn (Eventually.of_forall hcont_range).frequently
  have hcontAt : ContinuousAt (fun u => ∏' k : ℕ, (1 + (-u * q ^ (k + 1)))) 1 :=
    hcontOn.continuousAt (closedBall_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
  convert hcontAt using 1
  ext u; exact tprod_congr fun k => by ring

/-- Unconditional proof of `JacobiTripleProductDeriv`:
`∑' n, (-1)ⁿ (2n + 1) q^{n(n+1)/2} = ∏' n, (1 - q^{n+1})³` for all `q ∈ ball 0 1`. -/
theorem jacobiTripleProductDeriv_proved : JacobiTripleProductDeriv := by
  intro q hq_mem
  have hq : ‖q‖ < 1 := by simpa [mem_ball, dist_zero_right] using hq_mem
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs : jacobiDerivSeries 0 = 1 := by
      unfold jacobiDerivSeries
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        have htri : n * (n + 1) / 2 ≠ 0 := by
          have : 1 ≤ n := by omega
          have : 2 ≤ n * (n + 1) := by nlinarith
          omega
        simp [zero_pow htri]
    have hrhs : eulerPhi 0 = 1 := by
      unfold eulerPhi
      simp_rw [zero_pow (Nat.succ_ne_zero _), sub_zero, tprod_one]
    rw [hlhs, hrhs, one_pow]
  -- Pick a square root s of q
  set s : ℂ := Complex.exp (Complex.log q / 2) with hs_def
  have hs_sq : s ^ 2 = q := by
    rw [hs_def, sq, ← Complex.exp_add, add_halves, Complex.exp_log hq0]
  have hs_norm : ‖s‖ < 1 := by
    have hsq : ‖s‖ ^ 2 < 1 := by rw [← norm_pow, hs_sq]; exact hq
    nlinarith [norm_nonneg s]
  have hs_ne : s ≠ 0 := Complex.exp_ne_zero _
  -- Define H(u) and S(u)
  let H : ℂ → ℂ := fun u =>
    eulerPhi q * (∏' k : ℕ, (1 - u * q ^ (k + 1))) * (∏' k : ℕ, (1 - u⁻¹ * q ^ (k + 1)))
  let S : ℂ → ℂ := fun u => ∑' m : ℤ, (-1 : ℂ) ^ m * u ^ m * q ^ tri m
  -- Functional relation from Jacobi Triple Product: (1 - u⁻¹) * H u = S u for u ≠ 0
  have hrel : ∀ u : ℂ, u ≠ 0 → (1 - u⁻¹) * H u = S u := by
    intro u hu
    have hw_ne : -u * s ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hu) hs_ne
    have hJTP := jacobi_triple_product (q := s) (w := -u * s) hs_norm hw_ne
    -- Simplify LHS of hJTP
    have hlhs_term : ∀ k : ℕ,
        (1 - s ^ (2 * (k + 1))) * (1 + (-u * s) * s ^ (2 * k + 1)) *
            (1 + (-u * s)⁻¹ * s ^ (2 * k + 1)) =
          (1 - q ^ (k + 1)) * (1 - u * q ^ (k + 1)) * (1 - u⁻¹ * q ^ k) := by
      intro k
      have hp1 : s ^ (2 * (k + 1)) = q ^ (k + 1) := by rw [pow_mul, hs_sq]
      have hp2 : s * s ^ (2 * k + 1) = q ^ (k + 1) := by
        rw [← pow_succ', show (2 * k + 1) + 1 = 2 * (k + 1) by omega, pow_mul, hs_sq]
      have hp3 : s⁻¹ * s ^ (2 * k + 1) = q ^ k := by
        rw [pow_succ, mul_comm (s ^ (2 * k)) s, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul,
          pow_mul, hs_sq]
      rw [hp1]
      have ht2 : 1 + (-u * s) * s ^ (2 * k + 1) = 1 - u * q ^ (k + 1) := by
        linear_combination -u * hp2
      have ht3 : 1 + (-u * s)⁻¹ * s ^ (2 * k + 1) = 1 - u⁻¹ * q ^ k := by
        rw [mul_inv, inv_neg]
        linear_combination -u⁻¹ * hp3
      rw [ht2, ht3]
    -- Simplify RHS of hJTP
    have hrhs_term : ∀ m : ℤ,
        (-u * s) ^ m * s ^ (m.natAbs ^ 2) = (-1 : ℂ) ^ m * u ^ m * q ^ tri m := by
      intro m
      have h1 : (-u * s) ^ m = (-1 : ℂ) ^ m * u ^ m * s ^ m := by
        rw [show -u * s = (-1 : ℂ) * u * s by ring, mul_zpow, mul_zpow]
      have h2 : s ^ (m.natAbs ^ 2) = s ^ (m ^ 2) := by
        rw [← zpow_natCast s (m.natAbs ^ 2)]
        congr 1; exact_mod_cast Int.natAbs_sq m
      have h3 : s ^ m * s ^ (m ^ 2) = q ^ tri m := by
        rw [← zpow_add₀ hs_ne, show m + m ^ 2 = m * (m + 1) by ring, ← two_mul_tri m,
          show (2 : ℤ) * (tri m : ℤ) = ((2 * tri m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, pow_mul, hs_sq]
      rw [h1, h2, mul_assoc ((-1 : ℂ) ^ m * u ^ m), h3]
    simp_rw [hlhs_term, hrhs_term] at hJTP
    have hm1 := multipliable_one_sub_pow_succ hq
    have hm2 := multipliable_one_sub_mul_pow_succ hq u
    have hsplit : (∏' k : ℕ, (1 - q ^ (k + 1)) * (1 - u * q ^ (k + 1)) * (1 - u⁻¹ * q ^ k)) =
        eulerPhi q * (∏' k : ℕ, (1 - u * q ^ (k + 1))) * (∏' k : ℕ, (1 - u⁻¹ * q ^ k)) := by
      have hm3 : Multipliable (fun k : ℕ => 1 - u⁻¹ * q ^ k) := by
        have h := multipliable_one_add_mul_pow hq (-u⁻¹) 0
        convert h using 1; ext k; rw [add_zero]; ring
      have h12 : Multipliable (fun k : ℕ => (1 - q ^ (k + 1)) * (1 - u * q ^ (k + 1))) := hm1.mul hm2
      have hA : (∏' k : ℕ, ((1 - q ^ (k + 1)) * (1 - u * q ^ (k + 1))) * (1 - u⁻¹ * q ^ k)) =
          (∏' k : ℕ, (1 - q ^ (k + 1)) * (1 - u * q ^ (k + 1))) * (∏' k : ℕ, (1 - u⁻¹ * q ^ k)) :=
        h12.tprod_mul hm3
      have hB : (∏' k : ℕ, (1 - q ^ (k + 1)) * (1 - u * q ^ (k + 1))) =
          eulerPhi q * (∏' k : ℕ, (1 - u * q ^ (k + 1))) := hm1.tprod_mul hm2
      rw [hA, hB]
    have hshift : (∏' k : ℕ, (1 - u⁻¹ * q ^ k)) =
        (1 - u⁻¹) * (∏' k : ℕ, (1 - u⁻¹ * q ^ (k + 1))) := by
      have h := tprod_eq_zero_mul' (f := fun k : ℕ => 1 - u⁻¹ * q ^ k) (multipliable_one_sub_mul_pow_succ hq u⁻¹)
      simpa using h
    change (1 - u⁻¹) * H u = ∑' m : ℤ, (-1 : ℂ) ^ m * u ^ m * q ^ tri m
    rw [← hJTP, hsplit, hshift]
    simp only [H]; ring
  -- S(1) = 0 by pairing m = n and m = -(n+1)
  have hsum_S : ∀ u : ℂ, Summable (fun m : ℤ => (-1 : ℂ) ^ m * u ^ m * q ^ tri m) := by
    intro u
    refine Summable.of_norm ?_
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · have h := summable_pow_mul_pow_tri (norm_nonneg u) (norm_nonneg q) hq
      refine h.congr fun n => ?_
      simp [norm_pow, zpow_natCast, tri_nat]
    · have h := summable_pow_mul_pow_tri (norm_nonneg u⁻¹) (norm_nonneg q) hq
      refine (h.mul_left ‖u⁻¹‖).congr fun n => ?_
      rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_pow, norm_neg, norm_one, one_zpow,
        one_mul, zpow_neg, show (-(↑n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl,
        show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
      rw [zpow_natCast, norm_inv]
      have htri : tri (-((n + 1 : ℕ) : ℤ)) = n * (n + 1) / 2 := by
        rw [show (-((n + 1 : ℕ) : ℤ)) = -(↑n + 1 : ℤ) by push_cast; rfl, tri_neg_succ, tri_nat]
      rw [htri, ← inv_pow, pow_succ']
      ring
  have hS1 : S 1 = 0 := by
    have hs1 : Summable (fun m : ℤ => (-1 : ℂ) ^ m * (1 : ℂ) ^ m * q ^ tri m) := hsum_S 1
    change (∑' m : ℤ, (-1 : ℂ) ^ m * (1 : ℂ) ^ m * q ^ tri m) = 0
    rw [← tsum_nat_add_neg_add_one hs1]
    have hpair : ∀ n : ℕ,
        (-1 : ℂ) ^ (n : ℤ) * (1 : ℂ) ^ (n : ℤ) * q ^ tri (n : ℤ) +
        (-1 : ℂ) ^ (-(↑n + 1 : ℤ)) * (1 : ℂ) ^ (-(↑n + 1 : ℤ)) * q ^ tri (-(↑n + 1 : ℤ)) = 0 := by
      intro n
      rw [one_zpow, mul_one, one_zpow, mul_one, zpow_natCast, neg_one_zpow_neg_succ, tri_neg_succ]
      ring
    simp_rw [hpair, tsum_zero]
  -- Difference quotient limit: RHS → eulerPhi q ^ 3
  have hH_cont : ContinuousAt H 1 := by
    have h1 : ContinuousAt (fun u : ℂ => ∏' k : ℕ, (1 - u * q ^ (k + 1))) 1 :=
      continuousAt_tprod_one_sub_mul_pow hq
    have h2 : ContinuousAt (fun u : ℂ => ∏' k : ℕ, (1 - u⁻¹ * q ^ (k + 1))) 1 := by
      have hinv : ContinuousAt (fun u : ℂ => u⁻¹) 1 := continuousAt_inv₀ one_ne_zero
      have h1' : ContinuousAt (fun u : ℂ => ∏' k : ℕ, (1 - u * q ^ (k + 1))) (1 : ℂ)⁻¹ := by
        simpa using h1
      exact h1'.comp hinv
    exact ((continuousAt_const.mul h1).mul h2)
  have hRHS_lim : Tendsto (fun u : ℂ => u⁻¹ * H u) (𝓝[≠] (1 : ℂ)) (𝓝 (eulerPhi q ^ 3)) := by
    have ht : Tendsto (fun u : ℂ => u⁻¹ * H u) (𝓝 (1 : ℂ)) (𝓝 ((1 : ℂ)⁻¹ * H 1)) :=
      (continuousAt_inv₀ one_ne_zero).mul hH_cont
    have hval : (1 : ℂ)⁻¹ * H 1 = eulerPhi q ^ 3 := by
      simp only [H, eulerPhi, inv_one, one_mul]
      ring
    rw [hval] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  -- Difference quotient limit: LHS → ∑' m : ℤ, (-1)^m * m * q^(tri m) = jacobiDerivSeries q
  let F : ℂ → ℤ → ℂ := fun u m => (-1 : ℂ) ^ m * ((u ^ m - 1) / (u - 1)) * q ^ tri m
  let G : ℤ → ℂ := fun m => (-1 : ℂ) ^ m * (m : ℂ) * q ^ tri m
  let B : ℤ → ℝ := fun m => (m.natAbs : ℝ) * (3 : ℝ) ^ m.natAbs * ‖q‖ ^ tri m
  have hsum_B : Summable B := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · have h := summable_nat_mul_pow_mul_pow_tri (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg q) hq
      refine h.congr fun n => ?_
      simp [B, tri_nat]
    · have h := summable_nat_mul_pow_mul_pow_tri (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg q) hq
      have h1 := summable_pow_mul_pow_tri (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg q) hq
      have hsum := (h.add h1).mul_left (3 : ℝ)
      refine hsum.congr fun n => ?_
      simp only [B, tri_neg_succ, tri_nat]
      have hna : (-(↑n + 1 : ℤ)).natAbs = n + 1 := by omega
      rw [hna, pow_succ]
      push_cast; ring
  have hpoint_F : ∀ m : ℤ, Tendsto (fun u : ℂ => F u m) (𝓝[≠] (1 : ℂ)) (𝓝 (G m)) := by
    intro m
    have hd : HasDerivAt (fun u : ℂ => u ^ m) ((m : ℂ) * (1 : ℂ) ^ (m - 1)) 1 :=
      hasDerivAt_zpow m 1 (Or.inl one_ne_zero)
    rw [one_zpow, mul_one] at hd
    have hs : Tendsto (fun u : ℂ => (u ^ m - 1) / (u - 1)) (𝓝[≠] (1 : ℂ)) (𝓝 (m : ℂ)) := by
      have h := hd.tendsto_slope
      convert h using 1; ext u
      simp [slope, one_zpow, smul_eq_mul, div_eq_inv_mul]
    exact (hs.const_mul ((-1 : ℂ) ^ m)).mul_const (q ^ tri m)
  have hbound_F : ∀ᶠ u : ℂ in 𝓝[≠] (1 : ℂ), ∀ m : ℤ, ‖F u m‖ ≤ B m := by
    have hmem : ball (1 : ℂ) (1 / 2) ∈ 𝓝[≠] (1 : ℂ) :=
      nhdsWithin_le_nhds (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
    have hne : {u : ℂ | u ≠ 1} ∈ 𝓝[≠] (1 : ℂ) := self_mem_nhdsWithin
    filter_upwards [hmem, hne] with u hu hu1 m
    have hdu : ‖u - 1‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hu
    have hu_hi : ‖u‖ ≤ 3 / 2 := by
      have htri : ‖u‖ ≤ ‖u - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (u - 1) 1
      linarith [norm_one (α := ℂ)]
    have hu_lo : 1 / 2 ≤ ‖u‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖u‖ ≤ ‖1 - u‖ := norm_sub_norm_le 1 u
      rw [norm_sub_rev] at htri
      linarith [norm_one (α := ℂ)]
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_lo; linarith
    have hsub_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hgeom : ∀ n : ℕ, ‖(u ^ n - 1) / (u - 1)‖ ≤ (n : ℝ) * (3 / 2 : ℝ) ^ n := by
      intro n
      have hfac : u ^ n - 1 = (∑ j ∈ Finset.range n, u ^ j) * (u - 1) := by
        simpa using (geom_sum_mul u n).symm
      rw [hfac, mul_div_cancel_right₀ _ hsub_ne]
      calc ‖∑ j ∈ Finset.range n, u ^ j‖
          ≤ ∑ j ∈ Finset.range n, ‖u ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, (3 / 2 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_pow]
            exact (pow_le_pow_left₀ (norm_nonneg u) hu_hi j).trans
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (Finset.mem_range.mp hj).le)
        _ = (n : ℝ) * (3 / 2 : ℝ) ^ n := by simp
    have hslope_bound : ‖(u ^ m - 1) / (u - 1)‖ ≤ (m.natAbs : ℝ) * (3 : ℝ) ^ m.natAbs := by
      cases m with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
        exact (hgeom n).trans (by gcongr; norm_num)
      | negSucc n =>
        have hna : (Int.negSucc n).natAbs = n + 1 := rfl
        rw [hna, zpow_negSucc]
        have hpow_ne : u ^ (n + 1) ≠ 0 := pow_ne_zero _ hu_ne
        have heq : ((u ^ (n + 1))⁻¹ - 1) / (u - 1) =
            -((u ^ (n + 1))⁻¹ * ((u ^ (n + 1) - 1) / (u - 1))) := by
          field_simp [hpow_ne, hsub_ne]; ring
        rw [heq, norm_neg, norm_mul, norm_inv, norm_pow]
        have hinv : (‖u‖ ^ (n + 1))⁻¹ ≤ (2 : ℝ) ^ (n + 1) := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (by positivity) (by
            have : (‖u‖ : ℝ)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hu_lo
            norm_num at this; exact this) (n + 1)
        calc (‖u‖ ^ (n + 1))⁻¹ * ‖(u ^ (n + 1) - 1) / (u - 1)‖
            ≤ (2 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) * (3 / 2 : ℝ) ^ (n + 1)) := by
              gcongr; exact hgeom (n + 1)
          _ = ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) * (3 / 2)) ^ (n + 1) := by
              rw [mul_pow]; ring
          _ = ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (n + 1) := by norm_num
    simp only [F, B, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right hslope_bound (pow_nonneg (norm_nonneg q) _)
  have hLHS_lim : Tendsto (fun u : ℂ => ∑' m : ℤ, F u m) (𝓝[≠] (1 : ℂ)) (𝓝 (∑' m : ℤ, G m)) :=
    tendsto_tsum_of_dominated_convergence hsum_B hpoint_F hbound_F
  -- Eventually on 𝓝[≠] 1, ∑' m, F u m = u⁻¹ * H u
  have heq_quot : (fun u : ℂ => ∑' m : ℤ, F u m) =ᶠ[𝓝[≠] (1 : ℂ)] (fun u : ℂ => u⁻¹ * H u) := by
    have hmem : ball (1 : ℂ) (1 / 2) ∈ 𝓝[≠] (1 : ℂ) :=
      nhdsWithin_le_nhds (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
    have hne : {u : ℂ | u ≠ 1} ∈ 𝓝[≠] (1 : ℂ) := self_mem_nhdsWithin
    filter_upwards [hmem, hne] with u hu hu1
    have hdu : ‖u - 1‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hu
    have hu_lo : 1 / 2 ≤ ‖u‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖u‖ ≤ ‖1 - u‖ := norm_sub_norm_le 1 u
      rw [norm_sub_rev] at htri
      linarith [norm_one (α := ℂ)]
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_lo; linarith
    have hsub_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hF_eq : (fun m : ℤ => F u m) = fun m : ℤ =>
        ((-1 : ℂ) ^ m * u ^ m * q ^ tri m - (-1 : ℂ) ^ m * (1 : ℂ) ^ m * q ^ tri m) / (u - 1) := by
      ext m; simp only [F, one_zpow]; ring
    rw [hF_eq, tsum_div_const, (hsum_S u).tsum_sub (hsum_S 1)]
    change (S u - S 1) / (u - 1) = u⁻¹ * H u
    rw [hS1, sub_zero, ← hrel u hu_ne]
    field_simp [hu_ne, hsub_ne]
  have hG_eq_euler : (∑' m : ℤ, G m) = eulerPhi q ^ 3 :=
    tendsto_nhds_unique (hLHS_lim.congr' heq_quot) hRHS_lim
  -- Pair m = n with m = -(n + 1) to identify ∑' m, G m = jacobiDerivSeries q
  have hG_eq_jacobi : (∑' m : ℤ, G m) = jacobiDerivSeries q := by
    rw [← tsum_nat_add_neg_add_one (summable_jacobi_deriv_int hq)]
    unfold jacobiDerivSeries
    refine tsum_congr fun n => ?_
    simp only [zpow_natCast, neg_one_zpow_neg_succ, tri_neg_succ, tri_nat]
    push_cast
    ring
  rw [← hG_eq_jacobi, hG_eq_euler]

end JacobiTripleProductProof

/-- **Unconditional theorem: `Δ(τ) = (θ₁'(0, τ) / 2)⁸` on `ball 0 1`.** -/
theorem discriminant_eq_theta1_deriv_div_two_pow_eight_uncond
    {q q8 : ℂ} (hq : q ∈ ball (0 : ℂ) 1) (hq8 : q8 ^ 8 = q) :
    (q8 * jacobiDerivSeries q) ^ 8 =
      UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q := by
  have hnorm : ‖q‖ < 1 := by simpa [mem_ball, dist_zero_right] using hq
  exact discriminant_eq_theta1_deriv_div_two_pow_eight
    jacobiTripleProductDeriv_proved hq hq8 (multipliable_one_sub_pow_succ hnorm)

/-- **Unconditional normalized form: `(2 · q8 · jacobiDerivSeries q)⁸ = 256 · cuspFunction 1 Δ q`.** -/
theorem theta1_deriv_pow_eight_eq_256_discriminant_uncond
    {q q8 : ℂ} (hq : q ∈ ball (0 : ℂ) 1) (hq8 : q8 ^ 8 = q) :
    (2 * q8 * jacobiDerivSeries q) ^ 8 =
      256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q := by
  have hnorm : ‖q‖ < 1 := by simpa [mem_ball, dist_zero_right] using hq
  exact theta1_deriv_pow_eight_eq_256_discriminant
    jacobiTripleProductDeriv_proved hq hq8 (multipliable_one_sub_pow_succ hnorm)

end DbSp2sClean.JacobiDerivative
