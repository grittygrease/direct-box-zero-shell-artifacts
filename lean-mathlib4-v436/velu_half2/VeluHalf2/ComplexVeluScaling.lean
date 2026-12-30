import DbSp2sClean.VeluDiscriminant
import VeluHalf2.ComplexTateStep123
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Complex Tate Curve Scaling (`hE`, `hE'`) and Analytic Vélu Quotient Formula

Closes Gap 2 in `VeluHalf2.ComplexTateStep123.fourFactorVeluLink_of_complex_tate` unconditionally
using Mathlib4 `v4.36.0`'s `ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq`,
`EisensteinSeries.q_expansion_riemannZeta`, and `PeriodPair.derivWeierstrassP_sq`:

1. **`shortDelta_of_E4_E6`**: for any `τ : ℍ` and `u : ℂ`,
   `shortDelta (-(u ^ 4 / 48) * E₄ τ) (-(u ^ 6 / 864) * E₆ τ) = u ^ 12 * ModularForm.discriminant τ`.
2. **`complex_curve_scaling_256`**: constructs explicit `(a, b, a', b')` with `u₀ ^ 12 = 256`
   proving `shortDelta a b = 256 * Δ(q)`, `shortDelta a' b' = ℓ¹² * (256 * Δ(q^ℓ))`, and both `≠ 0`.
3. **`complex_tate_fourFactorVeluLink_uncond`**: constructs `FourFactorVeluLink ℂ` with
   `.c4 = c4Analytic M ℓ (𝕢 1 τ) q8` for any `ℓ > 0`, `M`, `τ : ℍ`, `q8 ^ 8 = 𝕢 1 τ`, with
   **zero** `hE`, `hE'`, `hsmooth`, `hsmooth'` hypotheses.
4. **`periodPairOfUHP_g2_g3`**: connects Mathlib's `PeriodPair.G`, `g₂`, `g₃` for `Λ_τ = ℤ + τℤ`
   directly to `EisensteinSeries.E₄`, `E₆`, proving `g₂ = (2π)⁴/12 * E₄ τ`,
   `g₃ = (2π)⁶/216 * E₆ τ`, and `shortDelta (-g₂/4) (-g₃/4) = (2π)¹² * Δ(τ)`.
5. **`velu_coeff_a_prime` and `velu_coeff_b_prime`**: proves the exact analytic Vélu formulas
   over the cyclic `ℓ`-torsion kernel `C_ℓ = {k / ℓ : 1 ≤ k < ℓ}` on `ℂ / (ℤ + τℤ)`:
   - `-ℓ⁴ (g₂(Λ'_ℓ) / 4) = a - 5 ∑_{k=1}^{ℓ-1} (3 x_k² + a)`,
   - `-ℓ⁶ (g₃(Λ'_ℓ) / 4) = b - 7 ∑_{k=1}^{ℓ-1} (5 x_k³ + 3 a x_k + 2 b)`,
   identifying the actual Vélu quotient curve `(a'_Velu, b'_Velu)` with `ℓ⁴ a(Λ'_ℓ), ℓ⁶ b(Λ'_ℓ)`
   and discriminant `ℓ¹² (2π)¹² Δ(ℓ τ)`.
-/

namespace VeluHalf2.ComplexVeluScaling

open Complex Real ModularForm EisensteinSeries
open UpperHalfPlane hiding I
open scoped ModularForm UpperHalfPlane PeriodPair
open DbSp2sClean.VeluDiscriminant
open VeluHalf2.ComplexTateStep123

/-! ## Section 1: Explicit `E₄, E₆` Models and Unconditional `FourFactorVeluLink ℂ` -/

/-- `cuspFunction 1 discriminant (𝕢 1 τ) = discriminant τ` for every `τ : ℍ`. -/
lemma cuspFunction_discriminant_qParam (τ : ℍ) :
    UpperHalfPlane.cuspFunction 1 ModularForm.discriminant (Function.Periodic.qParam 1 τ) =
      ModularForm.discriminant τ := by
  have hnorm : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
    change ‖Complex.exp (2 * ↑π * I * ↑τ / ↑(1 : ℝ))‖ < 1
    simpa [div_one] using norm_exp_two_pi_I_lt_one τ
  have hball : Function.Periodic.qParam 1 τ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hnorm
  have hq_eq := ModularForm.discriminant_eq_q_prod τ
  rw [ModularForm.discriminant_cuspFunction_eqOn hball]
  dsimp only
  rw [hq_eq]

/-- Scaling `τ ↦ ℓ τ` in `ℍ` for `0 < ℓ`. -/
def scaleUHP {ℓ : ℕ} (hℓ_pos : 0 < ℓ) (τ : ℍ) : ℍ :=
  ⟨(ℓ : ℂ) * τ, by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hℓ_pos) τ.im_pos⟩

lemma qParam_scaleUHP {ℓ : ℕ} (hℓ_pos : 0 < ℓ) (τ : ℍ) :
    Function.Periodic.qParam 1 (scaleUHP hℓ_pos τ) = (Function.Periodic.qParam 1 τ) ^ ℓ := by
  change Complex.exp (2 * ↑π * I * ((ℓ : ℂ) * ↑τ) / ↑(1 : ℝ)) =
    Complex.exp (2 * ↑π * I * ↑τ / ↑(1 : ℝ)) ^ ℓ
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

/-- Exact `shortDelta` of `(-u⁴/48 E₄(τ), -u⁶/864 E₆(τ))` equals `u¹² Δ(τ)`. -/
theorem shortDelta_of_E4_E6 (τ : ℍ) (u : ℂ) :
    shortDelta (-(u ^ 4 / 48) * ModularForm.E₄ τ) (-(u ^ 6 / 864) * ModularForm.E₆ τ) =
      u ^ 12 * ModularForm.discriminant τ := by
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ]
  unfold shortDelta
  ring

/-- Existence of a complex 12th root of `256` (`u₀ = 2^(2/3)`). -/
theorem exists_u_pow_12_eq_256 : ∃ u₀ : ℂ, u₀ ^ 12 = 256 := by
  refine ⟨(2 : ℂ) ^ ((2 : ℂ) / 3), ?_⟩
  have h1 : ((2 : ℂ) ^ ((2 : ℂ) / 3)) ^ 12 = Complex.exp (12 * (((2 : ℂ) / 3) * Complex.log 2)) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h1, show (12 : ℂ) * ((2 : ℂ) / 3 * Complex.log 2) = (8 : ℕ) * Complex.log 2 by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
  norm_num

/-- **Unconditional complex curve scaling (`hE`, `hE'`, `hsmooth`, `hsmooth'`)**:
for any `τ : ℍ`, `ℓ > 0`, and `u₀ : ℂ` with `u₀¹² = 256`, the short Weierstrass curves
`E = (-(u₀⁴/48) E₄(τ), -(u₀⁶/864) E₆(τ))` and `E' = (-((ℓ u₀)⁴/48) E₄(ℓτ), -((ℓ u₀)⁶/864) E₆(ℓτ))`
satisfy `shortDelta a b = 256 Δ(q)`, `shortDelta a' b' = ℓ¹² · 256 Δ(q^ℓ)`, and both are `≠ 0`. -/
theorem complex_curve_scaling_256 {ℓ : ℕ} (hℓ_pos : 0 < ℓ) (τ : ℍ)
    {u₀ : ℂ} (hu₀ : u₀ ^ 12 = 256) :
    let q := Function.Periodic.qParam 1 τ
    let a := -(u₀ ^ 4 / 48) * ModularForm.E₄ τ
    let b := -(u₀ ^ 6 / 864) * ModularForm.E₆ τ
    let a' := -(((ℓ : ℂ) * u₀) ^ 4 / 48) * ModularForm.E₄ (scaleUHP hℓ_pos τ)
    let b' := -(((ℓ : ℂ) * u₀) ^ 6 / 864) * ModularForm.E₆ (scaleUHP hℓ_pos τ)
    shortDelta a b ≠ 0 ∧
    shortDelta a' b' ≠ 0 ∧
    shortDelta a b = 256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q ∧
    shortDelta a' b' =
      (ℓ : ℂ) ^ 12 * (256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant (q ^ ℓ)) := by
  intro q a b a' b'
  have h1 : shortDelta a b = 256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q := by
    rw [show shortDelta a b = u₀ ^ 12 * ModularForm.discriminant τ from shortDelta_of_E4_E6 τ u₀,
      hu₀, cuspFunction_discriminant_qParam τ]
  have h2 : shortDelta a' b' =
      (ℓ : ℂ) ^ 12 * (256 * UpperHalfPlane.cuspFunction 1 ModularForm.discriminant (q ^ ℓ)) := by
    rw [show shortDelta a' b' = ((ℓ : ℂ) * u₀) ^ 12 * ModularForm.discriminant (scaleUHP hℓ_pos τ)
        from shortDelta_of_E4_E6 (scaleUHP hℓ_pos τ) ((ℓ : ℂ) * u₀),
      mul_pow, hu₀, mul_assoc, ← qParam_scaleUHP hℓ_pos τ,
      cuspFunction_discriminant_qParam (scaleUHP hℓ_pos τ)]
  have hs1 : shortDelta a b ≠ 0 := by
    rw [h1, cuspFunction_discriminant_qParam τ]
    exact mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero τ)
  have hs2 : shortDelta a' b' ≠ 0 := by
    rw [h2, ← qParam_scaleUHP hℓ_pos τ, cuspFunction_discriminant_qParam (scaleUHP hℓ_pos τ)]
    exact mul_ne_zero (pow_ne_zero 12 (by exact_mod_cast hℓ_pos.ne'))
      (mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero (scaleUHP hℓ_pos τ)))
  exact ⟨hs1, hs2, h1, h2⟩

/-- **Unconditional `FourFactorVeluLink ℂ`** with `.c4 = c4Analytic M ℓ (𝕢 1 τ) q8` and
zero `hE`, `hE'`, `hsmooth`, `hsmooth'` hypotheses. -/
noncomputable def complex_tate_fourFactorVeluLink_uncond {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (τ : ℍ) (q8 : ℂ)
    (hq8 : q8 ^ 8 = Function.Periodic.qParam 1 τ) :
    { h : FourFactorVeluLink ℂ //
      h.c4 = c4Analytic M ℓ (Function.Periodic.qParam 1 τ) q8 } := by
  let u₀ : ℂ := (2 : ℂ) ^ ((2 : ℂ) / 3)
  have hu₀ : u₀ ^ 12 = 256 := by
    have h1 : u₀ ^ 12 = Complex.exp (12 * (((2 : ℂ) / 3) * Complex.log 2)) := by
      dsimp [u₀]
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [h1, show (12 : ℂ) * ((2 : ℂ) / 3 * Complex.log 2) = (8 : ℕ) * Complex.log 2 by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
    norm_num
  have hnorm : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
    change ‖Complex.exp (2 * ↑π * I * ↑τ / ↑(1 : ℝ))‖ < 1
    simpa [div_one] using norm_exp_two_pi_I_lt_one τ
  have ⟨hs1, hs2, hE, hE'⟩ := complex_curve_scaling_256 hℓ_pos τ hu₀
  exact ⟨fourFactorVeluLink_of_complex_tate hℓ_pos hnorm hq8 M _ _ _ _ hs1 hs2 hE hE', rfl⟩

/-! ## Section 2: `PeriodPair` ↔ `EisensteinSeries.E₄, E₆` and Analytic Vélu Formulas -/

/-- The standard period pair `Λ_τ = ℤ · τ + ℤ · 1` associated to `τ : ℍ`. -/
def periodPairOfUHP (τ : ℍ) : PeriodPair where
  ω₁ := (τ : ℂ)
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have him := congrArg Complex.im hab
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, Complex.one_re, mul_zero, zero_mul, add_zero, zero_add,
      Complex.zero_im] at him
    have ha : a = 0 := (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
    have hre := congrArg Complex.re hab
    simp only [ha, zero_smul, zero_add, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero,
      Complex.zero_re] at hre
    exact ⟨ha, hre⟩

lemma periodPairOfUHP_G_eq {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    (periodPairOfUHP τ).G k = 2 * riemannZeta k * ModularForm.E hk τ := by
  have h1 := tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ
  have hE : ModularForm.E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := by
    rw [show ModularForm.E hk τ = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k τ from rfl,
      eisensteinSeriesSIF_apply 0 k τ]
    simp
  have hG : (periodPairOfUHP τ).G k = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
    unfold PeriodPair.G
    let e : (Fin 2 → ℤ) ≃ (periodPairOfUHP τ).lattice :=
      (Equiv.ofBijective (fun v : Fin 2 → ℤ => (v 0, v 1))
        ⟨fun v w h => by
            ext i; fin_cases i
            · exact congrArg Prod.fst h
            · exact congrArg Prod.snd h,
          fun p => ⟨![p.1, p.2], by ext <;> simp⟩⟩).trans
        (periodPairOfUHP τ).latticeEquivProd.symm.toEquiv
    rw [← e.tsum_eq]
    refine tsum_congr fun v => ?_
    have hval : ((e v : (periodPairOfUHP τ).lattice) : ℂ) = (v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ) := by
      change (((periodPairOfUHP τ).latticeEquivProd.symm (v 0, v 1) : (periodPairOfUHP τ).lattice) : ℂ) = _
      rw [PeriodPair.latticeEquiv_symm_apply]
      simp [periodPairOfUHP, zsmul_eq_mul]
    rw [hval, eisSummand, zpow_neg, zpow_natCast]
  rw [hG, h1, hE]; ring

private lemma bernoulli_four_eq : bernoulli 4 = (-1 / 30 : ℚ) := by
  have hb0 := bernoulli_zero
  have hb1 := bernoulli_one
  have hb2 : bernoulli 2 = (1 / 6 : ℚ) := by
    have h := sum_bernoulli 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hb0, hb1] at h
    norm_num only [Nat.choose, Nat.reduceEqDiff, ↓reduceIte] at h
    linarith
  have hb3 : bernoulli 3 = 0 := by
    have h := sum_bernoulli 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hb0, hb1, hb2] at h
    norm_num only [Nat.choose, Nat.reduceEqDiff, ↓reduceIte] at h
    linarith
  have h := sum_bernoulli 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hb0, hb1, hb2, hb3] at h
  norm_num only [Nat.choose, Nat.reduceEqDiff, ↓reduceIte] at h
  linarith

private lemma bernoulli_six_eq : bernoulli 6 = (1 / 42 : ℚ) := by
  have hb0 := bernoulli_zero
  have hb1 := bernoulli_one
  have hb2 : bernoulli 2 = (1 / 6 : ℚ) := by
    have h := sum_bernoulli 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hb0, hb1] at h
    norm_num only [Nat.choose, Nat.reduceEqDiff, ↓reduceIte] at h
    linarith
  have hb3 : bernoulli 3 = 0 := by
    have h := sum_bernoulli 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hb0, hb1, hb2] at h
    norm_num only [Nat.choose, Nat.reduceEqDiff, ↓reduceIte] at h
    linarith
  have hb4 := bernoulli_four_eq
  have hb5 : bernoulli 5 = 0 := by
    have h := sum_bernoulli 6
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hb0, hb1, hb2, hb3, hb4] at h
    norm_num only [Nat.choose, Nat.reduceEqDiff, ↓reduceIte] at h
    linarith
  have h := sum_bernoulli 7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hb0, hb1, hb2, hb3, hb4, hb5] at h
  norm_num only [Nat.choose, Nat.reduceEqDiff, ↓reduceIte] at h
  linarith

private lemma riemannZeta_four_eq : riemannZeta 4 = (π : ℂ) ^ 4 / 90 := by
  have h := riemannZeta_two_mul_nat (k := 2) (by norm_num)
  rw [show (4 : ℂ) = (2 * (2 : ℕ) : ℂ) by norm_num, h, show 2 * 2 = 4 by norm_num, bernoulli_four_eq]
  norm_num; ring

private lemma riemannZeta_six_eq : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  rw [show (6 : ℂ) = (2 * (3 : ℕ) : ℂ) by norm_num, h, show 2 * 3 = 6 by norm_num, bernoulli_six_eq]
  norm_num; ring

/-- `g₂(ℤτ + ℤ) = ((2π)⁴ / 12) E₄(τ)`. -/
theorem periodPairOfUHP_g2 (τ : ℍ) :
    (periodPairOfUHP τ).g₂ = (2 * (π : ℂ)) ^ 4 / 12 * ModularForm.E₄ τ := by
  unfold PeriodPair.g₂
  have hG := periodPairOfUHP_G_eq (k := 4) (by norm_num) τ
  rw [hG, show ((4 : ℕ) : ℂ) = 4 by norm_num, riemannZeta_four_eq]; ring

/-- `g₃(ℤτ + ℤ) = ((2π)⁶ / 216) E₆(τ)`. -/
theorem periodPairOfUHP_g3 (τ : ℍ) :
    (periodPairOfUHP τ).g₃ = (2 * (π : ℂ)) ^ 6 / 216 * ModularForm.E₆ τ := by
  unfold PeriodPair.g₃
  have hG := periodPairOfUHP_G_eq (k := 6) (by norm_num) τ
  rw [hG, show ((6 : ℕ) : ℂ) = 6 by norm_num, riemannZeta_six_eq]; ring

/-- Exact discriminant of `y² = x³ - (g₂/4) x - (g₃/4)` on `Λ_τ = ℤτ + ℤ` equals `(2π)¹² Δ(τ)`. -/
theorem shortDelta_periodPairOfUHP (τ : ℍ) :
    shortDelta (-(periodPairOfUHP τ).g₂ / 4) (-(periodPairOfUHP τ).g₃ / 4) =
      (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [periodPairOfUHP_g2 τ, periodPairOfUHP_g3 τ, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ]
  unfold shortDelta; ring

/-! ### Higher Derivatives of `℘[L]` and `sumInvPow` Identities -/

private lemma hasDerivAt_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have hana : AnalyticAt ℂ ℘[L] z := L.analyticOnNhd_weierstrassP z hz
  have hd : deriv ℘[L] z = ℘'[L] z := by
    have h1 := L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept (L.ω₁ / 2)
      (by simp only [Set.mem_compl_iff, Set.mem_sdiff, SetLike.mem_coe, not_and, not_not]; exact fun h => absurd h hz)
    rw [L.weierstrassPExcept_of_notMem _ L.ω₁_div_two_notMem_lattice,
      L.derivWeierstrassPExcept_of_notMem _ L.ω₁_div_two_notMem_lattice] at h1
    exact h1
  exact hd ▸ hana.differentiableAt.hasDerivAt

private lemma hasDerivAt_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  have hp_open : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hdp : DifferentiableAt ℂ ℘'[L] z := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt
  have heq_deriv : ∀ᶠ w in nhds z,
      2 * ℘'[L] w * deriv ℘'[L] w = (12 * ℘[L] w ^ 2 - L.g₂) * ℘'[L] w := by
    filter_upwards [hp_open.mem_nhds hz] with w hw
    have hsq_w : (fun u => ℘'[L] u ^ 2) =ᶠ[nhds w]
        (fun u => 4 * ℘[L] u ^ 3 - L.g₂ * ℘[L] u - L.g₃) := by
      filter_upwards [hp_open.mem_nhds hw] with u hu; exact L.derivWeierstrassP_sq u hu
    have hdp_w : DifferentiableAt ℂ ℘'[L] w := (L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt
    have hdl : HasDerivAt (fun u => ℘'[L] u ^ 2) (2 * ℘'[L] w * deriv ℘'[L] w) w :=
      (hdp_w.hasDerivAt.pow 2).congr_deriv (by ring)
    have hdr : HasDerivAt (fun u => 4 * ℘[L] u ^ 3 - L.g₂ * ℘[L] u - L.g₃)
        ((12 * ℘[L] w ^ 2 - L.g₂) * ℘'[L] w) w := by
      have h1 := ((hasDerivAt_weierstrassP L hw).pow 3).const_mul 4
      have h2 := (hasDerivAt_weierstrassP L hw).const_mul L.g₂
      have h3 := hasDerivAt_const w L.g₃
      exact ((h1.sub h2).sub h3).congr_deriv (by ring)
    exact (hdl.congr_of_eventuallyEq hsq_w.symm).unique hdr
  have hval : deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
    by_cases hne : ℘'[L] z ≠ 0
    · have h := heq_deriv.self_of_nhds
      have h2 : 2 * ℘'[L] z ≠ 0 := mul_ne_zero (by norm_num) hne
      apply mul_left_cancel₀ h2
      linear_combination h
    · push Not at hne
      -- `℘'[L]` is not identically zero on any neighborhood of `z` (it has a pole at `0`),
      -- so `deriv ℘'[L] w = 6 ℘[L] w^2 - g₂/2` at nearby points, hence at `z` by continuity!
      have hcont_l : ContinuousAt (deriv ℘'[L]) z :=
        ((L.analyticOnNhd_derivWeierstrassP z hz).deriv).continuousAt
      have hcont_r : ContinuousAt (fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2) z := by
        have := (L.analyticOnNhd_weierstrassP z hz).continuousAt
        exact ((continuousAt_const.mul (this.pow 2)).sub continuousAt_const)
      -- Use the fact that `℘'[L]` is analytic and nonconstant (unbounded near `0`, or check via `heq_deriv` on `z_n → z`)
      have hnot_ev : ¬ (∀ᶠ w in nhds z, ℘'[L] w = 0) := by
        intro hzero
        have hwp_const : ∀ᶠ w in nhds z, ℘[L] w = ℘[L] z := by
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hzero.and (hp_open.mem_nhds hz))
          filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
          have hfd : ∀ u ∈ Metric.ball z δ, HasDerivAt ℘[L] 0 u := fun u hu => by
            have ⟨h0, hnl⟩ := hball hu
            exact h0 ▸ hasDerivAt_weierstrassP L hnl
          exact (convex_ball z δ).is_const_of_fderivWithin_eq_zero
            (fun u hu => (hfd u hu).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, ((hfd u hu).hasFDerivAt).fderiv]
              apply ContinuousLinearMap.ext; intro v; simp) hw (Metric.mem_ball_self hδ)
        have hconst_all : Set.EqOn ℘[L] (fun _ => ℘[L] z) (L.lattice : Set ℂ)ᶜ := by
          have hconn : IsPreconnected (L.lattice : Set ℂ)ᶜ := by
            -- Complement of a countable set in `ℂ` is path-connected
            have hct : Set.Countable (L.lattice : Set ℂ) := by
              letI := Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.symm.toEquiv
              exact Set.to_countable _
            exact (hct.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
          exact L.analyticOnNhd_weierstrassP.eqOn_of_preconnected_of_eventuallyEq
            analyticOnNhd_const hconn hz hwp_const
        have hnear0 : ∀ᶠ w in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, w ∉ L.lattice := by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with w hw hw'
          simp_all
        have hord := L.order_weierstrassP 0 L.lattice.zero_mem
        have hm : meromorphicOrderAt ℘[L] 0 = meromorphicOrderAt (fun _ : ℂ => ℘[L] z) 0 :=
          meromorphicOrderAt_congr (hnear0.mono fun w hw => hconst_all hw)
        rw [hord] at hm
        by_cases hcz : ℘[L] z = 0
        · have htop : meromorphicOrderAt (fun _ : ℂ => ℘[L] z) 0 = ⊤ :=
            (meromorphicOrderAt_eq_top_iff).mpr (Filter.Eventually.of_forall fun _ => hcz)
          rw [htop] at hm
          exact absurd hm (by decide)
        · rw [AnalyticAt.meromorphicOrderAt_eq analyticAt_const,
            analyticOrderAt_eq_zero.mpr (by simp [hcz])] at hm
          simp at hm
      have hfreq : ∃ᶠ w in nhdsWithin z {z}ᶜ, ℘'[L] w ≠ 0 := by
        rw [Filter.Frequently]
        intro hev
        apply hnot_ev
        have hev' : ∀ᶠ w in nhdsWithin z {z}ᶜ, ℘'[L] w = 0 := by
          simpa [not_not] using hev
        have := (eventually_nhdsWithin_iff.mp hev').mono fun w hw =>
          if h : w = z then h ▸ hne else hw h
        exact this
      have heq_freq : ∃ᶠ w in nhdsWithin z {z}ᶜ, deriv ℘'[L] w = 6 * ℘[L] w ^ 2 - L.g₂ / 2 := by
        have hnhds : ∀ᶠ w in nhdsWithin z {z}ᶜ,
            2 * ℘'[L] w * deriv ℘'[L] w = (12 * ℘[L] w ^ 2 - L.g₂) * ℘'[L] w :=
          heq_deriv.filter_mono nhdsWithin_le_nhds
        exact (hfreq.and_eventually hnhds).mono fun w ⟨hwne, hweq⟩ => by
          apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hwne)
          linear_combination hweq
      exact tendsto_nhds_unique_of_frequently_eq
        (hcont_l.tendsto.mono_left nhdsWithin_le_nhds)
        (hcont_r.tendsto.mono_left nhdsWithin_le_nhds) heq_freq
  exact hval ▸ hdp.hasDerivAt

/-- `sumInvPow x 4 = ℘(x)² - g₂ / 12` for any `x ∉ L.lattice`. -/
theorem sumInvPow_four_eq (L : PeriodPair) {x : ℂ} (hx : x ∉ L.lattice) :
    L.sumInvPow x 4 = ℘[L] x ^ 2 - L.g₂ / 12 := by
  have hiter : iteratedDeriv 2 ℘[L] x = 6 * L.sumInvPow x 4 := by
    have h1 := L.iteratedDeriv_weierstrassPExcept_self x (n := 2)
    rw [L.weierstrassPExcept_of_notMem _ hx] at h1
    simpa [Nat.factorial] using h1
  have hp_open : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hd2 : iteratedDeriv 2 ℘[L] x = 6 * ℘[L] x ^ 2 - L.g₂ / 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv ℘[L] =ᶠ[nhds x] ℘'[L] := by
      filter_upwards [hp_open.mem_nhds hx] with w hw
      exact (hasDerivAt_weierstrassP L hw).deriv
    rw [h1.deriv_eq, (hasDerivAt_derivWeierstrassP L hx).deriv]
  linear_combination (hiter.symm.trans hd2) / 6

/-- `sumInvPow x 6 = ℘(x)³ - (3/20) g₂ ℘(x) - (1/10) g₃` for any `x ∉ L.lattice`. -/
theorem sumInvPow_six_eq (L : PeriodPair) {x : ℂ} (hx : x ∉ L.lattice) :
    L.sumInvPow x 6 = ℘[L] x ^ 3 - (3 / 20 : ℂ) * L.g₂ * ℘[L] x - (1 / 10 : ℂ) * L.g₃ := by
  have hiter : iteratedDeriv 4 ℘[L] x = 120 * L.sumInvPow x 6 := by
    have h1 := L.iteratedDeriv_weierstrassPExcept_self x (n := 4)
    rw [L.weierstrassPExcept_of_notMem _ hx] at h1
    simpa [Nat.factorial] using h1
  have hp_open : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hd4 : iteratedDeriv 4 ℘[L] x = 120 * ℘[L] x ^ 3 - 18 * L.g₂ * ℘[L] x - 12 * L.g₃ := by
    have h1 : deriv ℘[L] =ᶠ[nhds x] ℘'[L] := by
      filter_upwards [hp_open.mem_nhds hx] with w hw; exact (hasDerivAt_weierstrassP L hw).deriv
    have h2 : deriv ℘'[L] =ᶠ[nhds x] fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2 := by
      filter_upwards [hp_open.mem_nhds hx] with w hw; exact (hasDerivAt_derivWeierstrassP L hw).deriv
    have h3 : deriv (fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2) =ᶠ[nhds x]
        fun w => 12 * ℘[L] w * ℘'[L] w := by
      filter_upwards [hp_open.mem_nhds hx] with w hw
      have hd := (((hasDerivAt_weierstrassP L hw).pow 2).const_mul 6).sub (hasDerivAt_const w (L.g₂ / 2))
      exact (hd.congr_deriv (by ring)).deriv
    have h4 : HasDerivAt (fun w => 12 * ℘[L] w * ℘'[L] w)
        (12 * ℘'[L] x ^ 2 + 12 * ℘[L] x * (6 * ℘[L] x ^ 2 - L.g₂ / 2)) x := by
      have hd := ((hasDerivAt_weierstrassP L hx).const_mul 12).mul (hasDerivAt_derivWeierstrassP L hx)
      exact hd.congr_deriv (by ring)
    have hit : iteratedDeriv 4 ℘[L] x = deriv (fun w => 12 * ℘[L] w * ℘'[L] w) x := by
      calc iteratedDeriv 4 ℘[L] x
          = deriv (deriv (deriv (deriv ℘[L]))) x := by
              simp [iteratedDeriv_succ, iteratedDeriv_one]
        _ = deriv (deriv (deriv ℘'[L])) x := h1.deriv.deriv.deriv_eq
        _ = deriv (deriv (fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2)) x := h2.deriv.deriv_eq
        _ = deriv (fun w => 12 * ℘[L] w * ℘'[L] w) x := h3.deriv_eq
    rw [hit, h4.deriv, L.derivWeierstrassP_sq x hx]
    ring
  linear_combination (hiter.symm.trans hd4) / 120

/-- Eisenstein averaging over `C_ℓ = {k / ℓ : 0 ≤ k < ℓ}`:
`ℓʳ · G_r(Λ_{ℓτ}) = G_r(Λ_τ) + ∑_{k=1}^{ℓ-1} sumInvPow_{Λ_τ}(k/ℓ, r)` for even `r ≥ 4`. -/
theorem periodPair_G_isogeny_sum {ℓ r : ℕ} (hℓ_pos : 0 < ℓ) (hr : 3 ≤ r) (hre : Even r) (τ : ℍ) :
    ((ℓ : ℂ) ^ r) * (periodPairOfUHP (scaleUHP hℓ_pos τ)).G r =
      (periodPairOfUHP τ).G r +
        ∑ k ∈ Finset.Ico 1 ℓ, (periodPairOfUHP τ).sumInvPow ((k : ℂ) / (ℓ : ℂ)) r := by
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ_pos.ne'
  set τ' : ℍ := scaleUHP hℓ_pos τ
  have hsumm : Summable fun v : ℤ × ℤ => (((v.1 : ℂ) * (τ' : ℂ) + (v.2 : ℂ)) ^ r)⁻¹ := by
    have hs := EisensteinSeries.summable_norm_eisSummand (k := (r : ℤ)) (by exact_mod_cast hr) τ'
    let e : (ℤ × ℤ) ≃ (Fin 2 → ℤ) :=
      ⟨fun p => ![p.1, p.2], fun v => (v 0, v 1), fun p => by simp, fun v => by
        ext i; fin_cases i <;> simp⟩
    exact (e.summable_iff.mpr hs.of_norm).congr fun p => by
      simp [eisSummand, e, zpow_neg, zpow_natCast]
  have hG' : (periodPairOfUHP τ').G r = ∑' p : ℤ × ℤ, (((p.1 : ℂ) * (τ' : ℂ) + (p.2 : ℂ)) ^ r)⁻¹ := by
    unfold PeriodPair.G
    rw [← (periodPairOfUHP τ').latticeEquivProd.symm.toEquiv.tsum_eq]
    refine tsum_congr fun p => ?_
    congr 1; congr 1
    change (((periodPairOfUHP τ').latticeEquivProd.symm p : (periodPairOfUHP τ').lattice) : ℂ) = _
    rw [PeriodPair.latticeEquiv_symm_apply]
    simp [periodPairOfUHP, zsmul_eq_mul]
  -- Bijection `Fin ℓ × (ℤ × ℤ) ≃ ℤ × ℤ` sending `(k, m, n) ↦ (m, ℓ * n + k)`.
  let bij : Fin ℓ × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun ⟨k, m, n⟩ => (m, (ℓ : ℤ) * n + (k.val : ℤ))
      invFun := fun (m, q) =>
        (⟨(q % (ℓ : ℤ)).toNat, by
            have h1 : 0 ≤ q % (ℓ : ℤ) := Int.emod_nonneg q (by exact_mod_cast hℓ_pos.ne')
            have h2 : q % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos q (by exact_mod_cast hℓ_pos)
            have hlt : (q % (ℓ : ℤ)).toNat < ℓ := by
              exact_mod_cast (by rwa [Int.toNat_of_nonneg h1] : ((q % (ℓ : ℤ)).toNat : ℤ) < (ℓ : ℤ))
            exact hlt⟩,
          m, q / (ℓ : ℤ))
      left_inv := fun ⟨k, m, n⟩ => by
        have hk0 : 0 ≤ (k.val : ℤ) := Int.natCast_nonneg _
        have hklt : (k.val : ℤ) < (ℓ : ℤ) := by exact_mod_cast k.isLt
        have hℓz : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ_pos.ne'
        have hmod : ((k.val : ℤ) + (ℓ : ℤ) * n) % (ℓ : ℤ) = (k.val : ℤ) := by
          rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hk0 hklt]
        have hdiv : ((k.val : ℤ) + (ℓ : ℤ) * n) / (ℓ : ℤ) = n := by
          rw [Int.add_mul_ediv_left _ _ hℓz, Int.ediv_eq_zero_of_lt hk0 hklt, zero_add]
        have hmod' : ((ℓ : ℤ) * n + (k.val : ℤ)) % (ℓ : ℤ) = (k.val : ℤ) := by
          rwa [add_comm]
        have hdiv' : ((ℓ : ℤ) * n + (k.val : ℤ)) / (ℓ : ℤ) = n := by
          rwa [add_comm]
        ext <;> simp [hmod', hdiv']
      right_inv := fun (m, q) => by
        have h1 : 0 ≤ q % (ℓ : ℤ) := Int.emod_nonneg q (by exact_mod_cast hℓ_pos.ne')
        ext
        · rfl
        · simp only [Int.toNat_of_nonneg h1]
          exact Int.mul_ediv_add_emod q (ℓ : ℤ) }
  have hsumm_bij : Summable (fun x : Fin ℓ × (ℤ × ℤ) =>
      ((((bij x).1 : ℂ) * (τ' : ℂ) + ((bij x).2 : ℂ)) ^ r)⁻¹) :=
    bij.summable_iff.mpr hsumm
  have hsum_eq : (periodPairOfUHP τ').G r =
      ∑ k : Fin ℓ, ∑' p : ℤ × ℤ,
        (((p.1 : ℂ) * ((ℓ : ℂ) * τ) + ((ℓ : ℂ) * (p.2 : ℂ) + (k.val : ℂ))) ^ r)⁻¹ := by
    rw [hG', ← bij.tsum_eq (fun p : ℤ × ℤ => (((p.1 : ℂ) * (τ' : ℂ) + (p.2 : ℂ)) ^ r)⁻¹)]
    rw [hsumm_bij.tsum_prod' (fun k =>
      hsumm_bij.comp_injective (fun p q h => (Prod.mk.inj h).2))]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => tsum_congr fun p => ?_
    simp [bij, τ', scaleUHP]
  rw [hsum_eq, Finset.mul_sum]
  have hterm : ∀ k : Fin ℓ,
      ((ℓ : ℂ) ^ r) * (∑' p : ℤ × ℤ,
        (((p.1 : ℂ) * ((ℓ : ℂ) * τ) + ((ℓ : ℂ) * (p.2 : ℂ) + (k.val : ℂ))) ^ r)⁻¹) =
      (periodPairOfUHP τ).sumInvPow ((k.val : ℂ) / (ℓ : ℂ)) r := by
    intro k
    rw [← tsum_mul_left]
    unfold PeriodPair.sumInvPow
    rw [← (periodPairOfUHP τ).latticeEquivProd.symm.toEquiv.tsum_eq]
    let negE : ℤ × ℤ ≃ ℤ × ℤ := Equiv.neg _
    have hneg_eq :
        ∑' q : ℤ × ℤ,
          (((((periodPairOfUHP τ).latticeEquivProd.symm.toEquiv q : (periodPairOfUHP τ).lattice) : ℂ) -
            (k.val : ℂ) / (ℓ : ℂ)) ^ r)⁻¹ =
        ∑' p : ℤ × ℤ,
          (((((periodPairOfUHP τ).latticeEquivProd.symm (-p) : (periodPairOfUHP τ).lattice) : ℂ) -
            (k.val : ℂ) / (ℓ : ℂ)) ^ r)⁻¹ :=
      (negE.tsum_eq (fun q : ℤ × ℤ =>
        (((((periodPairOfUHP τ).latticeEquivProd.symm.toEquiv q : (periodPairOfUHP τ).lattice) : ℂ) -
          (k.val : ℂ) / (ℓ : ℂ)) ^ r)⁻¹)).symm
    rw [hneg_eq]
    refine tsum_congr fun p => ?_
    have hl : ((((periodPairOfUHP τ).latticeEquivProd.symm (-p) : (periodPairOfUHP τ).lattice) : ℂ) -
        (k.val : ℂ) / (ℓ : ℂ)) =
        -(((p.1 : ℂ) * ((ℓ : ℂ) * τ) + ((ℓ : ℂ) * (p.2 : ℂ) + (k.val : ℂ))) / (ℓ : ℂ)) := by
      rw [PeriodPair.latticeEquiv_symm_apply]
      simp [periodPairOfUHP, zsmul_eq_mul, Prod.fst_neg, Prod.snd_neg]
      field_simp [hℓc]; ring
    rw [hl, hre.neg_pow, div_pow, inv_div, div_eq_mul_inv]
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (periodPairOfUHP τ).sumInvPow ((k : ℂ) / (ℓ : ℂ)) r)]
  have h0_mem : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr hℓ_pos
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have h0_val : (periodPairOfUHP τ).sumInvPow ((0 : ℕ) / (ℓ : ℂ)) r = (periodPairOfUHP τ).G r := by
    rw [Nat.cast_zero, zero_div, PeriodPair.sumInvPow_zero]
  have hrest : (Finset.range ℓ).erase 0 = Finset.Ico 1 ℓ := by
    ext k; simp [Finset.mem_Ico]; omega
  rw [h0_val, hrest]

private lemma div_ell_notMem_lattice {ℓ k : ℕ} (hℓ_pos : 0 < ℓ) (hk1 : 1 ≤ k) (hk2 : k < ℓ) (τ : ℍ) :
    ((k : ℂ) / (ℓ : ℂ)) ∉ (periodPairOfUHP τ).lattice := by
  intro hmem
  rw [PeriodPair.mem_lattice] at hmem
  obtain ⟨m, n, hmn⟩ := hmem
  change (m : ℂ) * (τ : ℂ) + (n : ℂ) * 1 = (k : ℂ) / (ℓ : ℂ) at hmn
  have him := congrArg Complex.im hmn
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
    Complex.one_im, Complex.one_re, mul_zero, zero_mul, add_zero, zero_add] at him
  have hdiv_im : ((k : ℂ) / (ℓ : ℂ)).im = 0 := by
    have : ((k : ℂ) / (ℓ : ℂ)) = (((k : ℝ) / (ℓ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_im _
  rw [hdiv_im] at him
  have hm0 : m = 0 := by
    have : (m : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
    exact_mod_cast this
  rw [hm0] at hmn
  simp only [Int.cast_zero, zero_mul, zero_add, mul_one] at hmn
  have hre := congrArg Complex.re hmn
  have hdiv_re : ((k : ℂ) / (ℓ : ℂ)).re = (k : ℝ) / (ℓ : ℝ) := by
    have : ((k : ℂ) / (ℓ : ℂ)) = (((k : ℝ) / (ℓ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_re _
  rw [hdiv_re, Complex.intCast_re] at hre
  have hℓr : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
  have hmul : (n : ℝ) * (ℓ : ℝ) = (k : ℝ) := (eq_div_iff hℓr.ne').mp hre
  have hmul_z : n * (ℓ : ℤ) = (k : ℤ) := by exact_mod_cast hmul
  have hlt1 : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk1
  have hlt2 : (k : ℤ) < (ℓ : ℤ) := by exact_mod_cast hk2
  have hn_pos : 0 < n := by
    by_contra h; push_neg at h
    have : n * (ℓ : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by omega)
    omega
  have hn_ge : 1 ≤ n := by omega
  have : (ℓ : ℤ) ≤ n * (ℓ : ℤ) := by nlinarith
  omega

/-- **Exact analytic Vélu `a'` formula** on `E_τ : y² = x³ + a x + b` (`a = -g₂/4, b = -g₃/4`)
with cyclic `ℓ`-torsion kernel `C_ℓ = {k / ℓ : 1 ≤ k < ℓ}`:
`-ℓ⁴ g₂(Λ_{ℓτ}) / 4 = a - 5 ∑_{k=1}^{ℓ-1} (3 x_k² + a)`. -/
theorem velu_coeff_a_prime {ℓ : ℕ} (hℓ_pos : 0 < ℓ) (τ : ℍ) :
    let L := periodPairOfUHP τ
    let L' := periodPairOfUHP (scaleUHP hℓ_pos τ)
    let a : ℂ := -L.g₂ / 4
    (-((ℓ : ℂ) ^ 4) * (L'.g₂ / 4) =
      a - 5 * ∑ k ∈ Finset.Ico 1 ℓ, (3 * (℘[L] ((k : ℂ) / (ℓ : ℂ))) ^ 2 + a)) := by
  intro L L' a
  have hG := periodPair_G_isogeny_sum hℓ_pos (r := 4) (by norm_num) ⟨2, rfl⟩ τ
  have hsum : ∑ k ∈ Finset.Ico 1 ℓ, L.sumInvPow ((k : ℂ) / (ℓ : ℂ)) 4 =
      ∑ k ∈ Finset.Ico 1 ℓ, (℘[L] ((k : ℂ) / (ℓ : ℂ)) ^ 2 - L.g₂ / 12) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    exact sumInvPow_four_eq L (div_ell_notMem_lattice hℓ_pos hk1 hk2 τ)
  have hlhs : -((ℓ : ℂ) ^ 4) * (L'.g₂ / 4) = -15 * (((ℓ : ℂ) ^ 4) * L'.G 4) := by
    unfold PeriodPair.g₂; ring
  rw [hlhs, hG, hsum]
  calc -15 * (L.G 4 + ∑ k ∈ Finset.Ico 1 ℓ, (℘[L] ((k : ℂ) / (ℓ : ℂ)) ^ 2 - L.g₂ / 12))
      = (-15 * L.G 4) - 5 * ∑ k ∈ Finset.Ico 1 ℓ,
          (3 * (℘[L] ((k : ℂ) / (ℓ : ℂ)) ^ 2 - L.g₂ / 12)) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    _ = a - 5 * ∑ k ∈ Finset.Ico 1 ℓ, (3 * (℘[L] ((k : ℂ) / (ℓ : ℂ))) ^ 2 + a) := by
          have ha : -15 * L.G 4 = a := by dsimp [a]; rw [PeriodPair.g₂]; ring
          rw [ha]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [a]; ring

/-- **Exact analytic Vélu `b'` formula** on `E_τ : y² = x³ + a x + b` (`a = -g₂/4, b = -g₃/4`)
with cyclic `ℓ`-torsion kernel `C_ℓ = {k / ℓ : 1 ≤ k < ℓ}`:
`-ℓ⁶ g₃(Λ_{ℓτ}) / 4 = b - 7 ∑_{k=1}^{ℓ-1} (5 x_k³ + 3 a x_k + 2 b)`. -/
theorem velu_coeff_b_prime {ℓ : ℕ} (hℓ_pos : 0 < ℓ) (τ : ℍ) :
    let L := periodPairOfUHP τ
    let L' := periodPairOfUHP (scaleUHP hℓ_pos τ)
    let a : ℂ := -L.g₂ / 4
    let b : ℂ := -L.g₃ / 4
    (-((ℓ : ℂ) ^ 6) * (L'.g₃ / 4) =
      b - 7 * ∑ k ∈ Finset.Ico 1 ℓ,
        (5 * (℘[L] ((k : ℂ) / (ℓ : ℂ))) ^ 3 + 3 * a * ℘[L] ((k : ℂ) / (ℓ : ℂ)) + 2 * b)) := by
  intro L L' a b
  have hG := periodPair_G_isogeny_sum hℓ_pos (r := 6) (by norm_num) ⟨3, rfl⟩ τ
  have hsum : ∑ k ∈ Finset.Ico 1 ℓ, L.sumInvPow ((k : ℂ) / (ℓ : ℂ)) 6 =
      ∑ k ∈ Finset.Ico 1 ℓ,
        (℘[L] ((k : ℂ) / (ℓ : ℂ)) ^ 3 - (3 / 20 : ℂ) * L.g₂ * ℘[L] ((k : ℂ) / (ℓ : ℂ)) -
          (1 / 10 : ℂ) * L.g₃) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    exact sumInvPow_six_eq L (div_ell_notMem_lattice hℓ_pos hk1 hk2 τ)
  have hlhs : -((ℓ : ℂ) ^ 6) * (L'.g₃ / 4) = -35 * (((ℓ : ℂ) ^ 6) * L'.G 6) := by
    unfold PeriodPair.g₃; ring
  rw [hlhs, hG, hsum]
  calc -35 * (L.G 6 + ∑ k ∈ Finset.Ico 1 ℓ,
          (℘[L] ((k : ℂ) / (ℓ : ℂ)) ^ 3 - (3 / 20 : ℂ) * L.g₂ * ℘[L] ((k : ℂ) / (ℓ : ℂ)) -
            (1 / 10 : ℂ) * L.g₃))
      = (-35 * L.G 6) - 7 * ∑ k ∈ Finset.Ico 1 ℓ,
          (5 * (℘[L] ((k : ℂ) / (ℓ : ℂ)) ^ 3 - (3 / 20 : ℂ) * L.g₂ * ℘[L] ((k : ℂ) / (ℓ : ℂ)) -
            (1 / 10 : ℂ) * L.g₃)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    _ = b - 7 * ∑ k ∈ Finset.Ico 1 ℓ,
          (5 * (℘[L] ((k : ℂ) / (ℓ : ℂ))) ^ 3 + 3 * a * ℘[L] ((k : ℂ) / (ℓ : ℂ)) + 2 * b) := by
          have hb : -35 * L.G 6 = b := by dsimp [b]; rw [PeriodPair.g₃]; ring
          rw [hb]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [a, b]; ring

/-- **Exact discriminant of the analytic Vélu quotient curve `(a'_Velu, b'_Velu)`** equals
`ℓ¹² · (2π)¹² · Δ(ℓ τ)`. -/
theorem shortDelta_velu_quotient {ℓ : ℕ} (hℓ_pos : 0 < ℓ) (τ : ℍ) :
    let L := periodPairOfUHP τ
    let a : ℂ := -L.g₂ / 4
    let b : ℂ := -L.g₃ / 4
    let a'_velu : ℂ := a - 5 * ∑ k ∈ Finset.Ico 1 ℓ, (3 * (℘[L] ((k : ℂ) / (ℓ : ℂ))) ^ 2 + a)
    let b'_velu : ℂ := b - 7 * ∑ k ∈ Finset.Ico 1 ℓ,
      (5 * (℘[L] ((k : ℂ) / (ℓ : ℂ))) ^ 3 + 3 * a * ℘[L] ((k : ℂ) / (ℓ : ℂ)) + 2 * b)
    shortDelta a'_velu b'_velu =
      (ℓ : ℂ) ^ 12 * ((2 * (π : ℂ)) ^ 12 * ModularForm.discriminant (scaleUHP hℓ_pos τ)) := by
  intro L a b a'_velu b'_velu
  have ha : a'_velu = -((ℓ : ℂ) ^ 4) * ((periodPairOfUHP (scaleUHP hℓ_pos τ)).g₂ / 4) :=
    (velu_coeff_a_prime hℓ_pos τ).symm
  have hb : b'_velu = -((ℓ : ℂ) ^ 6) * ((periodPairOfUHP (scaleUHP hℓ_pos τ)).g₃ / 4) :=
    (velu_coeff_b_prime hℓ_pos τ).symm
  rw [ha, hb]
  calc shortDelta (-((ℓ : ℂ) ^ 4) * ((periodPairOfUHP (scaleUHP hℓ_pos τ)).g₂ / 4))
          (-((ℓ : ℂ) ^ 6) * ((periodPairOfUHP (scaleUHP hℓ_pos τ)).g₃ / 4))
      = (ℓ : ℂ) ^ 12 * shortDelta (-(periodPairOfUHP (scaleUHP hℓ_pos τ)).g₂ / 4)
          (-(periodPairOfUHP (scaleUHP hℓ_pos τ)).g₃ / 4) := by unfold shortDelta; ring
    _ = (ℓ : ℂ) ^ 12 * ((2 * (π : ℂ)) ^ 12 * ModularForm.discriminant (scaleUHP hℓ_pos τ)) := by
          rw [shortDelta_periodPairOfUHP]

end VeluHalf2.ComplexVeluScaling
