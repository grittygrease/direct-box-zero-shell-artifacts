import ThetaHomotopyAnalyticLean4.GaussianPoisson
import ThetaHomotopyAnalyticLean4.GaussianSumHomotopy
import ThetaHomotopyAnalyticLean4.BlichfeldtDyadicTail
import ThetaHomotopyAnalyticLean4.TightRayPhase
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic

noncomputable section

namespace MultiLevelDyadicRecursion

open ThetaHomotopyAnalyticLean4 Complex Metric Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

/-! ## (a) Möbius maps and segment geometry -/

/-- Möbius map from the half-plane `{Re z > u0}` to the unit disk. -/
def mobiusW (xEnd u0 : ℝ) (z : ℂ) : ℂ :=
  ((xEnd : ℂ) - z) / (z + (xEnd : ℂ) - 2 * (u0 : ℂ))

/-- Inverse Möbius map from the unit disk to the half-plane `{Re z > u0}`. -/
def mobiusZ (xEnd u0 : ℝ) (w : ℂ) : ℂ :=
  (u0 : ℂ) + ((xEnd - u0 : ℝ) : ℂ) * ((1 - w) / (1 + w))

/-- Real Möbius image of a real target point `uTarget`. -/
def mobiusR (xEnd u0 uTarget : ℝ) : ℝ :=
  (xEnd - uTarget) / (uTarget + xEnd - 2 * u0)

private lemma mobiusW_den_ne_zero {xEnd u0 : ℝ} (h : u0 < xEnd) {z : ℂ}
    (hz : u0 < z.re) :
    z + (xEnd : ℂ) - 2 * (u0 : ℂ) ≠ 0 := by
  intro h0
  have hre : z.re + xEnd - 2 * u0 = 0 := by
    simpa using congrArg Complex.re h0
  linarith

theorem mobiusW_analyticOnNhd {xEnd u0 : ℝ} (h : u0 < xEnd) :
    AnalyticOnNhd ℂ (mobiusW xEnd u0) {z : ℂ | u0 < z.re} := by
  unfold mobiusW
  refine AnalyticOnNhd.div ?_ ?_ ?_
  · exact analyticOnNhd_const.sub analyticOnNhd_id
  · exact (analyticOnNhd_id.add analyticOnNhd_const).sub analyticOnNhd_const
  · intro z hz
    exact mobiusW_den_ne_zero h hz

theorem mobiusZ_analyticOnNhd (xEnd u0 : ℝ) :
    AnalyticOnNhd ℂ (mobiusZ xEnd u0) (ball (0 : ℂ) 1) := by
  have hnum : AnalyticOnNhd ℂ (fun w : ℂ => (1 : ℂ) - w) (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.sub analyticOnNhd_id
  have hden : AnalyticOnNhd ℂ (fun w : ℂ => (1 : ℂ) + w) (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.add analyticOnNhd_id
  have hdiv : AnalyticOnNhd ℂ
      (fun w : ℂ => ((1 : ℂ) - w) / (1 + w)) (ball (0 : ℂ) 1) := by
    refine AnalyticOnNhd.div hnum hden ?_
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
    intro hzero
    have hw_eq : w = -1 := by linear_combination hzero
    rw [hw_eq] at hw1
    norm_num at hw1
  unfold mobiusZ
  exact analyticOnNhd_const.add (analyticOnNhd_const.mul hdiv)

theorem mobiusW_mem_ball {xEnd u0 : ℝ} (h : u0 < xEnd) {z : ℂ}
    (hz : u0 < z.re) :
    ‖mobiusW xEnd u0 z‖ < 1 := by
  have hden : z + (xEnd : ℂ) - 2 * (u0 : ℂ) ≠ 0 :=
    mobiusW_den_ne_zero h hz
  have hdenpos : 0 < ‖z + (xEnd : ℂ) - 2 * (u0 : ℂ)‖ :=
    norm_pos_iff.mpr hden
  rw [mobiusW, norm_div, div_lt_one hdenpos]
  set A : ℂ := (xEnd : ℂ) - z
  set B : ℂ := z + (xEnd : ℂ) - 2 * (u0 : ℂ)
  have hA : A.re = xEnd - z.re := by simp [A]
  have hAim : A.im = -z.im := by simp [A]
  have hB : B.re = z.re + xEnd - 2 * u0 := by
    simp [B]
  have hBim : B.im = z.im := by simp [B]
  have hsq : ‖A‖ ^ 2 < ‖B‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, hA, hAim, hB, hBim]
    nlinarith [mul_pos (sub_pos.mpr hz) (sub_pos.mpr h)]
  have hsumpos : 0 < ‖A‖ + ‖B‖ := by
    have := norm_nonneg A
    linarith
  have hsumpos' : 0 < ‖B‖ + ‖A‖ := by linarith
  have hdiff : 0 < ‖B‖ - ‖A‖ := by
    by_contra hle
    have hle' : ‖B‖ - ‖A‖ ≤ 0 := le_of_not_gt hle
    have hmul : (‖B‖ - ‖A‖) * (‖B‖ + ‖A‖) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg hle' hsumpos'.le
    have hfact : (‖B‖ - ‖A‖) * (‖B‖ + ‖A‖) = ‖B‖ ^ 2 - ‖A‖ ^ 2 := by
      ring
    linarith
  linarith

private lemma mobiusW_ofReal (xEnd u0 t : ℝ) :
    mobiusW xEnd u0 (t : ℂ) = ((mobiusR xEnd u0 t : ℝ) : ℂ) := by
  unfold mobiusW mobiusR
  push_cast
  ring

theorem mobiusZ_mobiusW {xEnd u0 : ℝ} (h : u0 < xEnd) {z : ℂ}
    (hz : u0 < z.re) :
    mobiusZ xEnd u0 (mobiusW xEnd u0 z) = z := by
  have hden : z + (xEnd : ℂ) - 2 * (u0 : ℂ) ≠ 0 :=
    mobiusW_den_ne_zero h hz
  have hd : ((xEnd - u0 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr h).ne'
  have h1w_eq : 1 + ((xEnd : ℂ) - z) / (z + (xEnd : ℂ) - 2 * (u0 : ℂ)) =
      2 * ((xEnd - u0 : ℝ) : ℂ) / (z + (xEnd : ℂ) - 2 * (u0 : ℂ)) := by
    field_simp [hden]
    push_cast
    ring
  have h1mw_eq : 1 - ((xEnd : ℂ) - z) / (z + (xEnd : ℂ) - 2 * (u0 : ℂ)) =
      2 * (z - (u0 : ℂ)) / (z + (xEnd : ℂ) - 2 * (u0 : ℂ)) := by
    field_simp [hden]
    ring
  have h1w : 1 + ((xEnd : ℂ) - z) / (z + (xEnd : ℂ) - 2 * (u0 : ℂ)) ≠ 0 := by
    rw [h1w_eq]
    exact div_ne_zero (mul_ne_zero two_ne_zero hd) hden
  unfold mobiusZ mobiusW
  rw [h1w_eq, h1mw_eq]
  have hratio : (2 * (z - (u0 : ℂ)) / (z + (xEnd : ℂ) - 2 * (u0 : ℂ))) /
      (2 * ((xEnd - u0 : ℝ) : ℂ) / (z + (xEnd : ℂ) - 2 * (u0 : ℂ))) =
      (z - (u0 : ℂ)) / ((xEnd - u0 : ℝ) : ℂ) := by
    field_simp [hden, hd]
  rw [hratio]
  field_simp [hd]
  ring

theorem mobiusW_mobiusZ {xEnd u0 : ℝ} (h : u0 < xEnd) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    mobiusW xEnd u0 (mobiusZ xEnd u0 w) = w := by
  have hw1 : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  have h1w : 1 + w ≠ 0 := by
    intro hzero
    have hw_eq : w = -1 := by linear_combination hzero
    rw [hw_eq] at hw1
    norm_num at hw1
  have hd : ((xEnd - u0 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr h).ne'
  have hnum : (xEnd : ℂ) -
      ((u0 : ℂ) + ((xEnd - u0 : ℝ) : ℂ) * ((1 - w) / (1 + w))) =
      2 * ((xEnd - u0 : ℝ) : ℂ) * w / (1 + w) := by
    field_simp [h1w]
    push_cast
    ring
  have hden_eq : (u0 : ℂ) + ((xEnd - u0 : ℝ) : ℂ) * ((1 - w) / (1 + w)) +
      (xEnd : ℂ) - 2 * (u0 : ℂ) =
      2 * ((xEnd - u0 : ℝ) : ℂ) / (1 + w) := by
    field_simp [h1w]
    push_cast
    ring
  unfold mobiusW mobiusZ
  rw [hnum, hden_eq]
  field_simp [h1w, hd]

theorem mobiusW_xEnd (xEnd u0 : ℝ) :
    mobiusW xEnd u0 (xEnd : ℂ) = 0 := by
  simp [mobiusW]

theorem mobiusR_nonneg_lt_one {xEnd u0 uTarget : ℝ} (h0 : u0 < uTarget)
    (h1 : uTarget ≤ xEnd) :
    0 ≤ mobiusR xEnd u0 uTarget ∧ mobiusR xEnd u0 uTarget < 1 := by
  have hden : 0 < uTarget + xEnd - 2 * u0 := by linarith
  unfold mobiusR
  exact ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by linarith)⟩

theorem mobiusW_maps_Icc {xEnd u0 uTarget : ℝ} (h0 : u0 < uTarget)
    (h1 : uTarget ≤ xEnd) {t : ℝ} (ht : t ∈ Icc uTarget xEnd) :
    mobiusW xEnd u0 (t : ℂ) = ((mobiusR xEnd u0 t : ℝ) : ℂ) ∧
      mobiusR xEnd u0 t ∈ Icc (0 : ℝ) (mobiusR xEnd u0 uTarget) := by
  rcases ht with ⟨ht1, ht2⟩
  constructor
  · exact mobiusW_ofReal xEnd u0 t
  · have hden : 0 < t + xEnd - 2 * u0 := by linarith
    have hdenR : 0 < uTarget + xEnd - 2 * u0 := by linarith
    constructor
    · exact div_nonneg (by linarith) hden.le
    · unfold mobiusR
      rw [div_le_div_iff₀ hden hdenR]
      have hprod : 0 ≤ 2 * (xEnd - u0) * (t - uTarget) := by
        exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      nlinarith

private lemma mobiusZReal_mobiusR {xEnd u0 uTarget : ℝ} (h0 : u0 < uTarget)
    (h1 : uTarget ≤ xEnd) :
    u0 + (xEnd - u0) * ((1 - mobiusR xEnd u0 uTarget) /
      (1 + mobiusR xEnd u0 uTarget)) = uTarget := by
  have hR := mobiusR_nonneg_lt_one h0 h1
  have h1R : 1 + mobiusR xEnd u0 uTarget ≠ 0 := by linarith [hR.1, hR.2]
  have hD : uTarget + xEnd - 2 * u0 ≠ 0 := by linarith
  have hRmul : mobiusR xEnd u0 uTarget * (uTarget + xEnd - 2 * u0) =
      xEnd - uTarget := by
    unfold mobiusR
    field_simp [hD]
  field_simp [h1R]
  nlinarith [hRmul]

private lemma mobiusZReal_eq_sub {xEnd u0 s : ℝ} (hs : 1 + s ≠ 0) :
    u0 + (xEnd - u0) * ((1 - s) / (1 + s)) =
      xEnd - 2 * (xEnd - u0) * (s / (1 + s)) := by
  field_simp [hs]
  ring

theorem mobiusW_surj_Icc {xEnd u0 uTarget : ℝ} (h0 : u0 < uTarget)
    (h1 : uTarget ≤ xEnd) :
    ∀ s ∈ Icc (0 : ℝ) (mobiusR xEnd u0 uTarget),
      ∃ t ∈ Icc uTarget xEnd, mobiusW xEnd u0 (t : ℂ) = (s : ℂ) := by
  intro s hs
  rcases hs with ⟨hs0, hsR⟩
  have hR := mobiusR_nonneg_lt_one h0 h1
  have hs1 : s < 1 := lt_of_le_of_lt hsR hR.2
  have h1s : 0 < 1 + s := by linarith
  have h1s_ne : 1 + s ≠ 0 := h1s.ne'
  have h1R : 0 < 1 + mobiusR xEnd u0 uTarget := by linarith [hR.1, hR.2]
  have h1R_ne : 1 + mobiusR xEnd u0 uTarget ≠ 0 := h1R.ne'
  let t : ℝ := u0 + (xEnd - u0) * ((1 - s) / (1 + s))
  have ht_eq : t = xEnd - 2 * (xEnd - u0) * (s / (1 + s)) := by
    dsimp [t]
    exact mobiusZReal_eq_sub h1s_ne
  have hu_eq : uTarget =
      xEnd - 2 * (xEnd - u0) *
        (mobiusR xEnd u0 uTarget / (1 + mobiusR xEnd u0 uTarget)) := by
    have h1 := mobiusZReal_mobiusR h0 h1
    have h2 := mobiusZReal_eq_sub (xEnd := xEnd) (u0 := u0)
      (s := mobiusR xEnd u0 uTarget) h1R_ne
    exact h1.symm.trans h2
  have hfrac : s / (1 + s) ≤
      mobiusR xEnd u0 uTarget / (1 + mobiusR xEnd u0 uTarget) := by
    rw [div_le_div_iff₀ h1s h1R]
    nlinarith [hs0, hR.1]
  have hdpos : 0 < xEnd - u0 := sub_pos.mpr (lt_of_lt_of_le h0 h1)
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · -- `uTarget ≤ t`
    have : 2 * (xEnd - u0) * (s / (1 + s)) ≤
        2 * (xEnd - u0) *
          (mobiusR xEnd u0 uTarget / (1 + mobiusR xEnd u0 uTarget)) := by
      exact mul_le_mul_of_nonneg_left hfrac (mul_nonneg (by norm_num) hdpos.le)
    linarith
  · -- `t ≤ xEnd`
    have hsdiv : 0 ≤ s / (1 + s) := div_nonneg hs0 h1s.le
    have : 0 ≤ 2 * (xEnd - u0) * (s / (1 + s)) :=
      mul_nonneg (mul_nonneg (by norm_num) hdpos.le) hsdiv
    linarith
  · -- `mobiusW xEnd u0 t = s`
    have ht_cast : (t : ℂ) = mobiusZ xEnd u0 (s : ℂ) := by
      unfold mobiusZ
      dsimp [t]
      push_cast
      ring
    have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact hs1
    rw [ht_cast]
    exact mobiusW_mobiusZ (lt_of_lt_of_le h0 h1) hs_ball

/-! ## (b) Bessel–Blichfeldt majorant -/

/-- Nonnegative integrand of the Bessel–Blichfeldt majorant. -/
def besselIntegrand (s : ℕ) (α x : ℝ) : ℝ :=
  2 * α * x * (2 * x + 1) ^ s * Real.exp (-α * x ^ 2)

/-- Bessel–Blichfeldt majorant `2^s * (1 + ∫_1^∞ 2 α x (2x+1)^s e^{-αx²} dx)`. -/
def besselMajorant (s : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ s * (1 + ∫ x in Ioi (1 : ℝ), besselIntegrand s α x)

/-- Dyadic majorant `M_j` at level `j`. -/
def Mj (s j : ℕ) (cMin u0 : ℝ) : ℝ :=
  besselMajorant s (Real.pi * u0 * (2 : ℝ) ^ j * cMin)

/-- Base-2 logarithm. -/
def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

lemma log2_two : log2 2 = 1 := by
  unfold log2
  have h : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [h]

lemma besselIntegrand_nonneg (s : ℕ) {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 ≤ besselIntegrand s α x := by
  unfold besselIntegrand
  have h2x : 0 < 2 * x + 1 := by linarith
  positivity

lemma besselIntegrand_pos (s : ℕ) {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < besselIntegrand s α x := by
  unfold besselIntegrand
  have h2x : 0 < 2 * x + 1 := by linarith
  positivity

lemma besselMajorant_pos (s : ℕ) {α : ℝ} (hα : 0 < α) :
    0 < besselMajorant s α := by
  unfold besselMajorant
  have hint_nonneg : 0 ≤ ∫ x in Ioi (1 : ℝ), besselIntegrand s α x :=
    setIntegral_nonneg measurableSet_Ioi
      (fun x hx => besselIntegrand_nonneg s hα (le_of_lt (lt_trans zero_lt_one hx)))
  have h2 : 0 < (2 : ℝ) ^ s := pow_pos (by norm_num) s
  exact mul_pos h2 (by linarith)

lemma besselIntegrand_integrableOn (s : ℕ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x : ℝ => besselIntegrand s α x) (Ioi (1 : ℝ)) := by
  have hbase : IntegrableOn
      (fun x : ℝ => x ^ ((s : ℝ) + 1) * Real.exp (-α * x ^ 2)) (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hα (s := (s : ℝ) + 1)
      (by have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith)
  have hbase1 : IntegrableOn
      (fun x : ℝ => x ^ ((s : ℝ) + 1) * Real.exp (-α * x ^ 2)) (Ioi (1 : ℝ)) :=
    hbase.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hmajor : IntegrableOn
      (fun x : ℝ => (2 * α * (3 : ℝ) ^ s) *
        (x ^ ((s : ℝ) + 1) * Real.exp (-α * x ^ 2))) (Ioi (1 : ℝ)) :=
    hbase1.const_mul (2 * α * (3 : ℝ) ^ s)
  have hcont : Continuous (fun x : ℝ => besselIntegrand s α x) := by
    unfold besselIntegrand
    fun_prop
  refine hmajor.mono' (hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi (1 : ℝ))),
      ‖besselIntegrand s α x‖ ≤
        (2 * α * (3 : ℝ) ^ s) * (x ^ ((s : ℝ) + 1) * Real.exp (-α * x ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hxpos : 0 < x := by linarith
    rw [Real.norm_of_nonneg (besselIntegrand_nonneg s hα hxpos.le)]
    unfold besselIntegrand
    have hpow : (2 * x + 1) ^ s ≤ (3 * x) ^ s := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    have hxpow : x ^ s * x = x ^ ((s : ℝ) + 1) := by
      rw [← Real.rpow_natCast x s]
      exact (Real.rpow_add_one hxpos.ne' (s : ℝ)).symm
    have h1 : 2 * α * x * (2 * x + 1) ^ s * Real.exp (-α * x ^ 2) ≤
        2 * α * x * (3 * x) ^ s * Real.exp (-α * x ^ 2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le
    calc 2 * α * x * (2 * x + 1) ^ s * Real.exp (-α * x ^ 2)
        ≤ 2 * α * x * (3 * x) ^ s * Real.exp (-α * x ^ 2) := h1
      _ = (2 * α * (3 : ℝ) ^ s) *
            (x ^ ((s : ℝ) + 1) * Real.exp (-α * x ^ 2)) := by
          rw [mul_pow]
          have hxpow' : x ^ s * x = x ^ ((s : ℝ) + 1) := hxpow
          calc 2 * α * x * ((3 : ℝ) ^ s * x ^ s) * Real.exp (-α * x ^ 2)
              = (2 * α * (3 : ℝ) ^ s) * (x ^ s * x) * Real.exp (-α * x ^ 2) := by ring
            _ = (2 * α * (3 : ℝ) ^ s) *
                  (x ^ ((s : ℝ) + 1) * Real.exp (-α * x ^ 2)) := by rw [hxpow']; ring
  exact hbound

private lemma integral_rpow_mul_exp_neg_le (r : ℝ) (hr : 0 < r) :
    ∫ y in Ioi (0 : ℝ), y ^ r * Real.exp (-y) ≤
      2 * (2 * r / Real.exp 1) ^ r := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h2r : 0 < 2 * r := by positivity
  have hbase : 0 < 2 * r / Real.exp 1 := div_pos h2r he
  have hInt_f : IntegrableOn (fun y : ℝ => y ^ r * Real.exp (-y)) (Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r) (b := 1)
      (by linarith) (by norm_num) (by norm_num)
    simpa using h
  have hInt_g : IntegrableOn
      (fun y : ℝ => (2 * r / Real.exp 1) ^ r * Real.exp (-(1 / 2) * y)) (Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have h2 : IntegrableOn (fun y : ℝ => Real.exp (-(1 / 2) * y)) (Ioi (0 : ℝ)) := by
      simpa using h
    exact h2.const_mul ((2 * r / Real.exp 1) ^ r)
  have hpoint : ∀ y ∈ Ioi (0 : ℝ),
      y ^ r * Real.exp (-y) ≤
        (2 * r / Real.exp 1) ^ r * Real.exp (-(1 / 2) * y) := by
    intro y hy
    have hypos : 0 < y := hy
    have hlog : Real.log (y / r) ≤ (y / r) / 2 + Real.log 2 - 1 := by
      have h := Real.log_le_sub_one_of_pos (x := y / (2 * r)) (by positivity)
      have hlog_eq : Real.log (y / (2 * r)) = Real.log (y / r) - Real.log 2 := by
        rw [show y / (2 * r) = (y / r) / 2 by field_simp [hr.ne'],
          Real.log_div (div_pos hypos hr).ne' (by norm_num : (2 : ℝ) ≠ 0)]
      rw [hlog_eq] at h
      have hyr : y / (2 * r) = (y / r) / 2 := by field_simp [hr.ne']
      rw [hyr] at h
      linarith
    have hrat : 0 < y / r := div_pos hypos hr
    have hpow_le : (y / r) ^ r ≤ Real.exp (y / 2 + r * Real.log 2 - r) := by
      rw [Real.rpow_def_of_pos hrat]
      rw [show Real.log (y / r) * r = r * Real.log (y / r) by ring]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hlog hr.le
      have hRH : r * ((y / r) / 2 + Real.log 2 - 1) =
          y / 2 + r * Real.log 2 - r := by
        field_simp [hr.ne']
      linarith
    have hydecomp : y ^ r = r ^ r * (y / r) ^ r := by
      rw [← Real.mul_rpow hr.le (div_nonneg hypos.le hr.le)]
      congr 1
      field_simp [hr.ne']
    have hconst : r ^ r * Real.exp (r * Real.log 2 - r) =
        (2 * r / Real.exp 1) ^ r := by
      rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hbase]
      rw [Real.log_div h2r.ne' he.ne', Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr.ne',
        Real.log_exp]
      rw [← Real.exp_add]
      congr 1
      ring
    calc y ^ r * Real.exp (-y)
        = r ^ r * (y / r) ^ r * Real.exp (-y) := by rw [hydecomp]
      _ ≤ r ^ r * Real.exp (y / 2 + r * Real.log 2 - r) * Real.exp (-y) := by
          have hrpow : 0 < r ^ r := Real.rpow_pos_of_pos hr r
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hrpow.le) (Real.exp_pos _).le
      _ = (2 * r / Real.exp 1) ^ r * Real.exp (-(1 / 2) * y) := by
          have hsplit : Real.exp (y / 2 + r * Real.log 2 - r) * Real.exp (-y) =
              Real.exp (r * Real.log 2 - r) * Real.exp (-(1 / 2) * y) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc r ^ r * Real.exp (y / 2 + r * Real.log 2 - r) * Real.exp (-y)
              = r ^ r * (Real.exp (y / 2 + r * Real.log 2 - r) * Real.exp (-y)) := by ring
            _ = r ^ r * (Real.exp (r * Real.log 2 - r) * Real.exp (-(1 / 2) * y)) := by
                rw [hsplit]
            _ = (r ^ r * Real.exp (r * Real.log 2 - r)) * Real.exp (-(1 / 2) * y) := by ring
            _ = (2 * r / Real.exp 1) ^ r * Real.exp (-(1 / 2) * y) := by rw [hconst]
  have hmono := setIntegral_mono_on hInt_f hInt_g measurableSet_Ioi hpoint
  have hint_exp : ∫ y in Ioi (0 : ℝ), Real.exp (-(1 / 2) * y) = 2 := by
    have hderiv : ∀ y ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -2 * Real.exp (-(1 / 2) * t))
          (Real.exp (-(1 / 2) * y)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(1 / 2) * t))
          (Real.exp (-(1 / 2) * y) * (-(1 / 2))) y := by
        have hlin : HasDerivAt (fun t : ℝ => -(1 / 2) * t) (-(1 / 2)) y := by
          have h := (hasDerivAt_id y).const_mul (-(1 / 2))
          simpa [one_div, smul_eq_mul] using h
        exact hlin.exp
      have h2 := h1.const_mul (-2)
      convert h2 using 1
      ring
    have htend : Tendsto (fun t : ℝ => -2 * Real.exp (-(1 / 2) * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ => -(1 / 2) * t) atTop atBot := by
        have h := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop_of_neg
          (by norm_num : (-(1 / 2) : ℝ) < 0)
        simpa [mul_comm] using h
      have h1 : Tendsto (fun t : ℝ => Real.exp (-(1 / 2) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa using h1.const_mul (-2)
    have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-(1 / 2) * y) :=
      fun y _ => (Real.exp_pos _).le
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ)) hderiv hnonneg htend
    simpa using hint
  have hInt_g_eval : ∫ y in Ioi (0 : ℝ),
      (2 * r / Real.exp 1) ^ r * Real.exp (-(1 / 2) * y) =
      (2 * r / Real.exp 1) ^ r * 2 := by
    rw [MeasureTheory.integral_const_mul, hint_exp]
  rw [hInt_g_eval] at hmono
  linarith [hmono]

private lemma sq_rpow_half_eq_pow (x : ℝ) (hx : 0 ≤ x) (s : ℕ) :
    (x ^ 2) ^ ((s : ℝ) / 2) = x ^ s := by
  rw [← Real.rpow_natCast x s]
  rw [show x ^ 2 = x ^ (2 : ℝ) by rw [Real.rpow_two, sq]]
  rw [← Real.rpow_mul hx]
  congr 1
  ring

private def besselG (s : ℕ) (α y : ℝ) : ℝ :=
  (3 : ℝ) ^ s * α * y ^ ((s : ℝ) / 2) * Real.exp (-α * y)

private def besselH (s : ℕ) (z : ℝ) : ℝ :=
  (3 : ℝ) ^ s * z ^ ((s : ℝ) / 2) * Real.exp (-z)

private lemma besselG_integrableOn (s : ℕ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (besselG s α) (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun y : ℝ => y ^ ((s : ℝ) / 2) * Real.exp (-α * y))
      (Ioi (0 : ℝ)) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (s : ℝ) / 2)
      (b := α) (by have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith)
      (by norm_num) hα
    simpa using h0
  have hc : IntegrableOn (fun y : ℝ => (3 : ℝ) ^ s * α *
      (y ^ ((s : ℝ) / 2) * Real.exp (-α * y))) (Ioi (0 : ℝ)) :=
    h.const_mul ((3 : ℝ) ^ s * α)
  refine IntegrableOn.congr_fun hc (fun y _ => ?_) measurableSet_Ioi
  dsimp [besselG]
  ring

private lemma besselH_integrableOn (s : ℕ) :
    IntegrableOn (besselH s) (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun z : ℝ => z ^ ((s : ℝ) / 2) * Real.exp (-z))
      (Ioi (0 : ℝ)) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (s : ℝ) / 2)
      (b := 1) (by have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith)
      (by norm_num) (by norm_num)
    simpa using h0
  have hc : IntegrableOn (fun z : ℝ => (3 : ℝ) ^ s *
      (z ^ ((s : ℝ) / 2) * Real.exp (-z))) (Ioi (0 : ℝ)) :=
    h.const_mul ((3 : ℝ) ^ s)
  refine IntegrableOn.congr_fun hc (fun z _ => ?_) measurableSet_Ioi
  dsimp [besselH]
  ring

private lemma besselG_sq_integrableOn (s : ℕ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x : ℝ => 2 * x * besselG s α (x ^ 2)) (Ioi (1 : ℝ)) := by
  have hbase : IntegrableOn
      (fun x : ℝ => x ^ ((s : ℝ) + 1) * Real.exp (-α * x ^ 2)) (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hα (s := (s : ℝ) + 1)
      (by have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith)
  have hmajor : IntegrableOn
      (fun x : ℝ => (2 * (3 : ℝ) ^ s * α) *
        (x ^ ((s : ℝ) + 1) * Real.exp (-α * x ^ 2))) (Ioi (0 : ℝ)) :=
    hbase.const_mul (2 * (3 : ℝ) ^ s * α)
  have hmajor' : IntegrableOn (fun x : ℝ => 2 * x * besselG s α (x ^ 2)) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun hmajor (fun x hx => ?_) measurableSet_Ioi
    have hxpos : 0 < x := hx
    have hxpow1 : x ^ ((s : ℝ) + 1) = x * x ^ s := by
      rw [← Real.rpow_natCast x s]
      simpa [mul_comm] using Real.rpow_add_one hxpos.ne' (s : ℝ)
    have hxpow2 : x ^ s = (x ^ 2) ^ ((s : ℝ) / 2) := by
      rw [sq_rpow_half_eq_pow x hxpos.le s]
    dsimp [besselG]
    rw [hxpow1, hxpow2]
    ring
  exact hmajor'.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))

private lemma besselG_sq_integral (s : ℕ) (α : ℝ) :
    ∫ x in Ioi (1 : ℝ), 2 * x * besselG s α (x ^ 2) =
      ∫ y in Ioi (1 : ℝ), besselG s α y := by
  have h := integral_comp_rpow_Ioi_of_pos' (g := besselG s α) (p := 2) (by norm_num)
    (c := 1) (by norm_num)
  simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, smul_eq_mul,
    Real.one_rpow] using h

private lemma besselG_scale_eq (s : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    besselG s α y = α ^ (1 - (s : ℝ) / 2) * besselH s (α * y) := by
  dsimp [besselG, besselH]
  have hexp : Real.exp (-α * y) = Real.exp (-(α * y)) := by
    congr 1
    ring
  rw [hexp]
  have hy_pow : (α * y) ^ ((s : ℝ) / 2) =
      α ^ ((s : ℝ) / 2) * y ^ ((s : ℝ) / 2) :=
    Real.mul_rpow hα.le hy.le
  have hαpow : α ^ (1 - (s : ℝ) / 2) * α ^ ((s : ℝ) / 2) = α := by
    rw [← Real.rpow_add hα]
    have h1 : 1 - (s : ℝ) / 2 + (s : ℝ) / 2 = 1 := by ring
    rw [h1, Real.rpow_one]
  have hstep1 : (3 : ℝ) ^ s * α * y ^ ((s : ℝ) / 2) * Real.exp (-(α * y)) =
      α ^ (1 - (s : ℝ) / 2) *
        ((3 : ℝ) ^ s * (α ^ ((s : ℝ) / 2) * y ^ ((s : ℝ) / 2)) *
          Real.exp (-(α * y))) := by
    calc (3 : ℝ) ^ s * α * y ^ ((s : ℝ) / 2) * Real.exp (-(α * y))
        = (α ^ (1 - (s : ℝ) / 2) * α ^ ((s : ℝ) / 2)) *
            (3 : ℝ) ^ s * y ^ ((s : ℝ) / 2) * Real.exp (-(α * y)) := by
              rw [hαpow]
              ring
      _ = α ^ (1 - (s : ℝ) / 2) *
            ((3 : ℝ) ^ s * (α ^ ((s : ℝ) / 2) * y ^ ((s : ℝ) / 2)) *
              Real.exp (-(α * y))) := by ring
  calc (3 : ℝ) ^ s * α * y ^ ((s : ℝ) / 2) * Real.exp (-(α * y))
      = α ^ (1 - (s : ℝ) / 2) *
          ((3 : ℝ) ^ s * (α ^ ((s : ℝ) / 2) * y ^ ((s : ℝ) / 2)) *
            Real.exp (-(α * y))) := hstep1
    _ = α ^ (1 - (s : ℝ) / 2) *
          ((3 : ℝ) ^ s * (α * y) ^ ((s : ℝ) / 2) * Real.exp (-(α * y))) := by
          rw [← hy_pow]

private lemma besselG_integral_scaled (s : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ y in Ioi (1 : ℝ), besselG s α y =
      α ^ (-((s : ℝ) / 2)) * ∫ z in Ioi α, besselH s z := by
  have h1 : ∫ y in Ioi (1 : ℝ), besselG s α y =
      ∫ y in Ioi (1 : ℝ), α ^ (1 - (s : ℝ) / 2) * besselH s (α * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    exact besselG_scale_eq s hα (lt_trans zero_lt_one hy)
  have h2 : ∫ y in Ioi (1 : ℝ), α ^ (1 - (s : ℝ) / 2) * besselH s (α * y) =
      α ^ (1 - (s : ℝ) / 2) * ∫ y in Ioi (1 : ℝ), besselH s (α * y) :=
    MeasureTheory.integral_const_mul _ _
  have h3 : ∫ y in Ioi (1 : ℝ), besselH s (α * y) =
      α⁻¹ * ∫ z in Ioi α, besselH s z := by
    have h := integral_comp_mul_left_Ioi (besselH s) 1 hα
    simpa [smul_eq_mul, mul_one] using h
  have h4 : α ^ (1 - (s : ℝ) / 2) * (α⁻¹ * ∫ z in Ioi α, besselH s z) =
      α ^ (-((s : ℝ) / 2)) * ∫ z in Ioi α, besselH s z := by
    have hαpow : α ^ (1 - (s : ℝ) / 2) * α⁻¹ = α ^ (-((s : ℝ) / 2)) := by
      have hinv : α⁻¹ = α ^ (-1 : ℝ) := by
        simpa using (Real.rpow_neg hα.le (1 : ℝ)).symm
      rw [hinv, ← Real.rpow_add hα]
      congr 1
      ring
    rw [← hαpow]
    ring
  rw [h1, h2, h3, h4]

private lemma besselH_integral_Ioi_alpha_le (s : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ z in Ioi α, besselH s z ≤ ∫ z in Ioi (0 : ℝ), besselH s z := by
  have hint := besselH_integrableOn s
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] besselH s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    dsimp [besselH]
    have hzpow : 0 ≤ z ^ ((s : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hz) _
    positivity
  have hsub : Ioi α ≤ᵐ[volume] Ioi (0 : ℝ) :=
    Filter.Eventually.of_forall (fun z hz => lt_trans hα hz)
  exact setIntegral_mono_set hint hnonneg hsub

private lemma besselH_integral_le (s : ℕ) (hs : 0 < s) :
    ∫ z in Ioi (0 : ℝ), besselH s z ≤
      2 * (3 : ℝ) ^ s * (s / Real.exp 1) ^ ((s : ℝ) / 2) := by
  have hcongr : ∫ z in Ioi (0 : ℝ), besselH s z =
      (3 : ℝ) ^ s * ∫ z in Ioi (0 : ℝ), z ^ ((s : ℝ) / 2) * Real.exp (-z) := by
    dsimp [besselH]
    have hfun : (fun z : ℝ => (3 : ℝ) ^ s * z ^ ((s : ℝ) / 2) * Real.exp (-z)) =
        fun z : ℝ => (3 : ℝ) ^ s * (z ^ ((s : ℝ) / 2) * Real.exp (-z)) := by
      funext z
      ring
    rw [hfun, MeasureTheory.integral_const_mul]
  rw [hcongr]
  have hle := integral_rpow_mul_exp_neg_le ((s : ℝ) / 2) (by positivity)
  have hrhs : 2 * (2 * ((s : ℝ) / 2) / Real.exp 1) ^ ((s : ℝ) / 2) =
      2 * (s / Real.exp 1) ^ ((s : ℝ) / 2) := by
    have h2s : 2 * ((s : ℝ) / 2) = (s : ℝ) := by ring
    rw [h2s]
  rw [hrhs] at hle
  have h3s : 0 ≤ (3 : ℝ) ^ s := by positivity
  calc (3 : ℝ) ^ s * ∫ z in Ioi (0 : ℝ), z ^ ((s : ℝ) / 2) * Real.exp (-z)
      ≤ (3 : ℝ) ^ s * (2 * (s / Real.exp 1) ^ ((s : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hle h3s
    _ = 2 * (3 : ℝ) ^ s * (s / Real.exp 1) ^ ((s : ℝ) / 2) := by ring

private lemma besselIntegrand_le_majorant (s : ℕ) {α x : ℝ} (hα : 0 < α) (hx : 1 < x) :
    besselIntegrand s α x ≤ 2 * x * besselG s α (x ^ 2) := by
  have hxpos : 0 < x := by linarith
  have hpow : (2 * x + 1) ^ s ≤ (3 * x) ^ s := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have hxpow : x ^ s = (x ^ 2) ^ ((s : ℝ) / 2) := by
    rw [sq_rpow_half_eq_pow x hxpos.le s]
  have h1 : 2 * α * x * (2 * x + 1) ^ s * Real.exp (-α * x ^ 2) ≤
      2 * α * x * (3 * x) ^ s * Real.exp (-α * x ^ 2) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le
  unfold besselIntegrand
  dsimp [besselG]
  calc 2 * α * x * (2 * x + 1) ^ s * Real.exp (-α * x ^ 2)
      ≤ 2 * α * x * (3 * x) ^ s * Real.exp (-α * x ^ 2) := h1
    _ = 2 * x * ((3 : ℝ) ^ s * α * (x ^ 2) ^ ((s : ℝ) / 2) *
          Real.exp (-α * x ^ 2)) := by
        rw [mul_pow, hxpow]
        ring

theorem besselIntegral_le_exp_bound {s : ℕ} (hs : 0 < s) {α : ℝ} (hα : 0 < α) :
    ∫ x in Ioi (1 : ℝ), besselIntegrand s α x ≤
      2 * (3 : ℝ) ^ s * (s / (Real.exp 1 * α)) ^ ((s : ℝ) / 2) := by
  have hb_int := besselIntegrand_integrableOn s hα
  have hmaj_int := besselG_sq_integrableOn s hα
  have hpoint : ∀ x ∈ Ioi (1 : ℝ), besselIntegrand s α x ≤ 2 * x * besselG s α (x ^ 2) :=
    fun x hx => besselIntegrand_le_majorant s hα hx
  have hmono := setIntegral_mono_on hb_int hmaj_int measurableSet_Ioi hpoint
  rw [besselG_sq_integral s α] at hmono
  have hHstep := besselH_integral_Ioi_alpha_le s hα
  have hHbound := besselH_integral_le s hs
  have hpow_nonneg : 0 ≤ α ^ (-((s : ℝ) / 2)) := Real.rpow_nonneg hα.le _
  have hchain : ∫ x in Ioi (1 : ℝ), besselIntegrand s α x ≤
      α ^ (-((s : ℝ) / 2)) *
        (2 * (3 : ℝ) ^ s * (s / Real.exp 1) ^ ((s : ℝ) / 2)) := by
    calc ∫ x in Ioi (1 : ℝ), besselIntegrand s α x
        ≤ ∫ y in Ioi (1 : ℝ), besselG s α y := hmono
      _ = α ^ (-((s : ℝ) / 2)) * ∫ z in Ioi α, besselH s z := by
          rw [besselG_integral_scaled s hα]
      _ ≤ α ^ (-((s : ℝ) / 2)) * ∫ z in Ioi (0 : ℝ), besselH s z :=
          mul_le_mul_of_nonneg_left hHstep hpow_nonneg
      _ ≤ α ^ (-((s : ℝ) / 2)) *
            (2 * (3 : ℝ) ^ s * (s / Real.exp 1) ^ ((s : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hHbound hpow_nonneg
  have hpow_eq : α ^ (-((s : ℝ) / 2)) * (s / Real.exp 1) ^ ((s : ℝ) / 2) =
      (s / (Real.exp 1 * α)) ^ ((s : ℝ) / 2) := by
    have hse : 0 < s / Real.exp 1 := by positivity
    have hstep1 : s / (Real.exp 1 * α) = (s / Real.exp 1) / α := by
      field_simp [hα.ne', (Real.exp_pos 1).ne']
    rw [hstep1, Real.div_rpow hse.le hα.le]
    have hinv : α ^ (-((s : ℝ) / 2)) = (α ^ ((s : ℝ) / 2))⁻¹ := by
      exact Real.rpow_neg hα.le ((s : ℝ) / 2)
    rw [hinv, div_eq_mul_inv]
    ring
  calc ∫ x in Ioi (1 : ℝ), besselIntegrand s α x
      ≤ α ^ (-((s : ℝ) / 2)) *
          (2 * (3 : ℝ) ^ s * (s / Real.exp 1) ^ ((s : ℝ) / 2)) := hchain
    _ = 2 * (3 : ℝ) ^ s *
          (α ^ (-((s : ℝ) / 2)) * (s / Real.exp 1) ^ ((s : ℝ) / 2)) := by ring
    _ = 2 * (3 : ℝ) ^ s * (s / (Real.exp 1 * α)) ^ ((s : ℝ) / 2) := by rw [hpow_eq]

theorem log2_besselMajorant_le {s : ℕ} (hs : 0 < s) {α : ℝ} (hα : 0 < α) :
    log2 (besselMajorant s α) ≤
      (s : ℝ) +
        Real.log (1 + 2 * (3 : ℝ) ^ s * (s / (Real.exp 1 * α)) ^ ((s : ℝ) / 2)) /
          Real.log 2 := by
  set I : ℝ := ∫ x in Ioi (1 : ℝ), besselIntegrand s α x with hI_def
  set J : ℝ := 2 * (3 : ℝ) ^ s * (s / (Real.exp 1 * α)) ^ ((s : ℝ) / 2) with hJ_def
  have hIJ : I ≤ J := by
    rw [hI_def, hJ_def]
    exact besselIntegral_le_exp_bound hs hα
  have hI_nonneg : 0 ≤ I := by
    rw [hI_def]
    exact setIntegral_nonneg measurableSet_Ioi
      (fun x hx => besselIntegrand_nonneg s hα (le_of_lt (lt_trans zero_lt_one hx)))
  have hJ_nonneg : 0 ≤ J := by
    rw [hJ_def]
    positivity
  have hlog : Real.log (1 + I) ≤ Real.log (1 + J) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2s_pos : 0 < (2 : ℝ) ^ s := pow_pos (by norm_num) s
  have h1I : 0 < 1 + I := by linarith
  unfold log2 besselMajorant
  rw [Real.log_mul h2s_pos.ne' h1I.ne', Real.log_pow]
  have hdiv1 : (s * Real.log 2 + Real.log (1 + I)) / Real.log 2 =
      (s : ℝ) + Real.log (1 + I) / Real.log 2 := by
    field_simp [hlog2pos.ne']
  rw [hdiv1]
  have hdiv2 : Real.log (1 + I) / Real.log 2 ≤ Real.log (1 + J) / Real.log 2 :=
    div_le_div_of_nonneg_right hlog hlog2pos.le
  linarith

/-! ## (a′) Completing the Möbius bijection -/

theorem mobiusZ_zero (xEnd u0 : ℝ) : mobiusZ xEnd u0 0 = (xEnd : ℂ) := by
  unfold mobiusZ
  simp only [sub_zero, add_zero, div_one, mul_one]
  push_cast
  ring

theorem mobiusZ_mem_halfPlane {xEnd u0 : ℝ} (h : u0 < xEnd) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    u0 < (mobiusZ xEnd u0 w).re := by
  have hw1 : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  have hden : 1 + w ≠ 0 := by
    intro h0
    have hw_eq : w = -1 := by linear_combination h0
    rw [hw_eq] at hw1
    norm_num at hw1
  have hns_lt : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hq_re : 0 < ((1 - w) / (1 + w)).re := by
    rw [Complex.div_re]
    have hnum : 0 < (1 - w).re * (1 + w).re + (1 - w).im * (1 + w).im := by
      have hval : (1 - w).re * (1 + w).re + (1 - w).im * (1 + w).im =
          1 - Complex.normSq w := by
        simp [Complex.normSq_apply]
        ring
      linarith
    have hdenpos : 0 < Complex.normSq (1 + w) := Complex.normSq_pos.mpr hden
    rw [← add_div]
    exact div_pos hnum hdenpos
  have hre : (mobiusZ xEnd u0 w).re =
      u0 + (xEnd - u0) * ((1 - w) / (1 + w)).re := by
    unfold mobiusZ
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  have hpos : 0 < xEnd - u0 := sub_pos.mpr h
  nlinarith [mul_pos hpos hq_re]

theorem mobiusW_mapsTo_halfPlane_ball {xEnd u0 : ℝ} (h : u0 < xEnd) :
    MapsTo (mobiusW xEnd u0) {z : ℂ | u0 < z.re} (ball (0 : ℂ) 1) :=
  fun _ hz => by
    exact mem_ball_zero_iff.mpr (mobiusW_mem_ball h hz)

theorem mobiusZ_mapsTo_ball_halfPlane {xEnd u0 : ℝ} (h : u0 < xEnd) :
    MapsTo (mobiusZ xEnd u0) (ball (0 : ℂ) 1) {z : ℂ | u0 < z.re} :=
  fun _ hw => mobiusZ_mem_halfPlane h hw

theorem mobiusW_bijective_halfPlane_ball {xEnd u0 : ℝ} (h : u0 < xEnd) :
    Set.BijOn (mobiusW xEnd u0) {z : ℂ | u0 < z.re} (ball (0 : ℂ) 1) := by
  refine ⟨mobiusW_mapsTo_halfPlane_ball h, ?_, ?_⟩
  · intro z1 hz1 z2 hz2 heq
    have h1 := mobiusZ_mobiusW h hz1
    have h2 := mobiusZ_mobiusW h hz2
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro w hw
    exact ⟨mobiusZ xEnd u0 w, mobiusZ_mem_halfPlane h hw, mobiusW_mobiusZ h hw⟩

theorem mobiusZ_bijective_ball_halfPlane {xEnd u0 : ℝ} (h : u0 < xEnd) :
    Set.BijOn (mobiusZ xEnd u0) (ball (0 : ℂ) 1) {z : ℂ | u0 < z.re} := by
  refine ⟨mobiusZ_mapsTo_ball_halfPlane h, ?_, ?_⟩
  · intro w1 hw1 w2 hw2 heq
    have h1 := mobiusW_mobiusZ h hw1
    have h2 := mobiusW_mobiusZ h hw2
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro z hz
    exact ⟨mobiusW xEnd u0 z, mem_ball_zero_iff.mpr (mobiusW_mem_ball h hz), mobiusZ_mobiusW h hz⟩

theorem mobiusW_mobiusZ_rayPt {xEnd u0 R θ : ℝ} (h : u0 < xEnd) (hR1 : R < 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) R) :
    mobiusW xEnd u0 (mobiusZ xEnd u0 (TightRayPhase.rayPt θ t)) =
      TightRayPhase.rayPt θ t := by
  apply mobiusW_mobiusZ h
  rw [mem_ball_zero_iff, TightRayPhase.norm_rayPt, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt ht.2 hR1

/-! ## (b′) Lattice theta-sum majorization by the Bessel--Blichfeldt integral -/

/-- The nonzero lattice theta tail is bounded by the Bessel--Blichfeldt integral. -/
theorem thetaTail_le_besselIntegral {s : ℕ} (_hs : 0 < s) {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → a ≤ quadFormR Y (fun i => (n i : ℝ))) :
    thetaTail Y (α / (2 * Real.pi * a)) ≤
      ∫ x in Ioi (1 : ℝ), besselIntegrand s α x := by
  classical
  have hπ : 0 < Real.pi := Real.pi_pos
  let u : {n : Fin s → ℤ // n ≠ 0} → ℝ :=
    fun n => Real.sqrt (quadFormR Y (fun i => (n.1 i : ℝ)) / a)
  have hu_ge1 : ∀ n : {n : Fin s → ℤ // n ≠ 0}, 1 ≤ u n := by
    intro n
    have h1 : 1 ≤ quadFormR Y (fun i => (n.1 i : ℝ)) / a :=
      (one_le_div ha).mpr (hmin n.1 n.2)
    simpa [u] using Real.sqrt_le_sqrt h1
  have hfin : ∀ F : Finset {n : Fin s → ℤ // n ≠ 0},
      ∑ n ∈ F, Real.exp (-2 * Real.pi * (α / (2 * Real.pi * a)) *
        quadFormR Y (fun i => (n.1 i : ℝ))) ≤
        ∫ x in Ioi (1 : ℝ), besselIntegrand s α x := by
    intro F
    have hterm_int : ∀ n : {n : Fin s → ℤ // n ≠ 0},
        ENNReal.ofReal (Real.exp (-2 * Real.pi * (α / (2 * Real.pi * a)) *
          quadFormR Y (fun i => (n.1 i : ℝ)))) =
          ∫⁻ v in Set.Ioi (1 : ℝ),
            Set.indicator (Set.Ici (u n))
              (fun v => ENNReal.ofReal (2 * α * v * Real.exp (-α * v ^ 2))) v ∂volume := by
      intro n
      have hu1 := hu_ge1 n
      have hexp_eq : Real.exp (-2 * Real.pi * (α / (2 * Real.pi * a)) *
          quadFormR Y (fun i => (n.1 i : ℝ))) = Real.exp (-α * (u n) ^ 2) := by
        congr 1
        have hq_nn : 0 ≤ quadFormR Y (fun i => (n.1 i : ℝ)) :=
          le_trans ha.le (hmin n.1 n.2)
        dsimp [u]
        rw [Real.sq_sqrt (div_nonneg hq_nn ha.le)]
        field_simp [hπ.ne', ha.ne']
      rw [hexp_eq]
      have hind_eq : (∫⁻ v in Set.Ioi (1 : ℝ),
          Set.indicator (Set.Ici (u n))
            (fun v => ENNReal.ofReal (2 * α * v * Real.exp (-α * v ^ 2))) v ∂volume) =
          ∫⁻ v in Set.Ici (u n),
            ENNReal.ofReal (2 * α * v * Real.exp (-α * v ^ 2)) ∂volume := by
        rw [MeasureTheory.lintegral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici]
        have h1 : Set.Ici (u n) ∩ Set.Ioi (1 : ℝ) =ᵐ[volume] Set.Ici (u n) := by
          filter_upwards [MeasureTheory.Ioi_ae_eq_Ici (μ := volume) (a := (1 : ℝ))] with x hx
          rw [Set.mem_inter_iff, hx]
          simp only [Set.mem_Ici]
          constructor
          · intro h; exact h.1
          · intro h; exact ⟨h, le_trans hu1 h⟩
        rw [MeasureTheory.Measure.restrict_congr_set h1]
      rw [hind_eq]
      have hIoi : (∫⁻ v in Set.Ici (u n),
          ENNReal.ofReal (2 * α * v * Real.exp (-α * v ^ 2)) ∂volume) =
          ∫⁻ v in Set.Ioi (u n),
            ENNReal.ofReal (2 * α * v * Real.exp (-α * v ^ 2)) ∂volume := by
        rw [MeasureTheory.restrict_Ioi_eq_restrict_Ici]
      rw [hIoi]
      have hderiv : ∀ v ∈ Set.Ici (u n),
          HasDerivAt (fun w : ℝ => -Real.exp (-α * w ^ 2))
            (2 * α * v * Real.exp (-α * v ^ 2)) v := by
        intro v _
        have hp : HasDerivAt (fun w : ℝ => -α * w ^ 2) (-α * (2 * v)) v := by
          simpa using (hasDerivAt_pow 2 v).const_mul (-α)
        convert hp.exp.neg using 1
        ring
      have htend : Filter.Tendsto (fun w : ℝ => -Real.exp (-α * w ^ 2))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun w : ℝ => -α * w ^ 2) Filter.atTop Filter.atBot :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg
            (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp h1).neg
      have hnonneg : ∀ v ∈ Set.Ioi (u n),
          0 ≤ 2 * α * v * Real.exp (-α * v ^ 2) := by
        intro v hv
        have hv1 : 0 ≤ v := le_trans (by linarith) (le_trans hu1 (le_of_lt hv))
        positivity
      have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
      rw [zero_sub, neg_neg] at hint
      have hlint := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hnonneg))
      rw [hint] at hlint
      rw [← hlint]
    have hsum_lint :
        ENNReal.ofReal (∑ n ∈ F, Real.exp (-2 * Real.pi * (α / (2 * Real.pi * a)) *
          quadFormR Y (fun i => (n.1 i : ℝ)))) =
        ∫⁻ v in Set.Ioi (1 : ℝ),
          (∑ n ∈ F, Set.indicator (Set.Ici (u n))
            (fun v => ENNReal.ofReal (2 * α * v * Real.exp (-α * v ^ 2))) v) ∂volume := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      simp_rw [hterm_int]
      have hf : ∀ n ∈ F, Measurable ((Set.Ici (u n)).indicator
          (fun v : ℝ => ENNReal.ofReal (2 * α * v * Real.exp (-α * v ^ 2)))) := by
        intro n _
        exact ((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).measurable.ennreal_ofReal.indicator measurableSet_Ici
      rw [MeasureTheory.lintegral_finsetSum F hf]
    have hptwise : ∀ v ∈ Set.Ioi (1 : ℝ),
        (∑ n ∈ F, Set.indicator (Set.Ici (u n))
          (fun v => ENNReal.ofReal (2 * α * v * Real.exp (-α * v ^ 2))) v) ≤
        ENNReal.ofReal (besselIntegrand s α v) := by
      intro v hv
      have hv1 : 1 ≤ v := le_of_lt hv
      set G : Finset (Fin s → ℤ) := (F.filter (fun n => u n ≤ v)).image Subtype.val
      have hcard_eq : (F.filter (fun n => u n ≤ v)).card = G.card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      have hcard_le : (G.card : ℝ) ≤ (2 * v + 1) ^ s := by
        have hbl := blichfeldt_lattice_card_le hY ha (R := v * Real.sqrt a) (by positivity) hmin G
          (fun m hm => by
            rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
            have hun : u n ≤ v := (Finset.mem_filter.mp hn).2
            have hq_nn : 0 ≤ quadFormR Y (fun i => (n.1 i : ℝ)) :=
              le_trans ha.le (hmin n.1 n.2)
            have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hun
            rw [← sq, ← sq, Real.sq_sqrt (div_nonneg hq_nn ha.le)] at hsq
            rw [mul_pow, Real.sq_sqrt ha.le]
            exact (div_le_iff₀ ha).mp hsq)
        convert hbl using 2
        field_simp [(Real.sqrt_pos.mpr ha).ne']
      rw [show (∑ n ∈ F, Set.indicator (Set.Ici (u n))
            (fun w => ENNReal.ofReal (2 * α * w * Real.exp (-α * w ^ 2))) v) =
          ∑ n ∈ F.filter (fun n => u n ≤ v),
            ENNReal.ofReal (2 * α * v * Real.exp (-α * v ^ 2)) by
        rw [← Finset.sum_filter_add_sum_filter_not F (fun n => u n ≤ v)]
        have h0 : ∑ n ∈ F.filter (fun n => ¬ u n ≤ v),
            Set.indicator (Set.Ici (u n))
              (fun w => ENNReal.ofReal (2 * α * w * Real.exp (-α * w ^ 2))) v = 0 :=
          Finset.sum_eq_zero fun n hn =>
            Set.indicator_of_notMem (Finset.mem_filter.mp hn).2 _
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun n hn =>
          Set.indicator_of_mem (Finset.mem_filter.mp hn).2 _]
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (G.card : ℝ) * (2 * α * v * Real.exp (-α * v ^ 2))
          ≤ (2 * v + 1) ^ s * (2 * α * v * Real.exp (-α * v ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = besselIntegrand s α v := by
            unfold besselIntegrand
            ring
    have hrhs_int :
        (∫⁻ v in Set.Ioi (1 : ℝ), ENNReal.ofReal (besselIntegrand s α v) ∂volume) =
        ENNReal.ofReal (∫ x in Ioi (1 : ℝ), besselIntegrand s α x) := by
      have hint_nn : ∀ᵐ v ∂(volume.restrict (Set.Ioi (1 : ℝ))),
          0 ≤ besselIntegrand s α v := by
        refine (ae_restrict_iff' measurableSet_Ioi).mpr
          (Filter.Eventually.of_forall fun v hv => ?_)
        exact besselIntegrand_nonneg s hα (le_of_lt (lt_trans zero_lt_one hv))
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (besselIntegrand_integrableOn s hα) hint_nn).symm
    have hle_enn : ENNReal.ofReal
        (∑ n ∈ F, Real.exp (-2 * Real.pi * (α / (2 * Real.pi * a)) *
          quadFormR Y (fun i => (n.1 i : ℝ)))) ≤
        ENNReal.ofReal (∫ x in Ioi (1 : ℝ), besselIntegrand s α x) := by
      rw [hsum_lint, ← hrhs_int]
      exact MeasureTheory.setLIntegral_mono' measurableSet_Ioi hptwise
    have hint_nn : 0 ≤ ∫ x in Ioi (1 : ℝ), besselIntegrand s α x :=
      setIntegral_nonneg measurableSet_Ioi
        (fun x hx => besselIntegrand_nonneg s hα (le_of_lt (lt_trans zero_lt_one hx)))
    exact (ENNReal.ofReal_le_ofReal_iff hint_nn).mp hle_enn
  have hsum : Summable (fun n : {n : Fin s → ℤ // n ≠ 0} =>
      Real.exp (-2 * Real.pi * (α / (2 * Real.pi * a)) *
        quadFormR Y (fun i => (n.1 i : ℝ)))) := by
    have htpos : 0 < 2 * (α / (2 * Real.pi * a)) := by positivity
    have h0 : Summable (fun n : {n : Fin s → ℤ // n ≠ 0} =>
        Real.exp (-Real.pi * quadFormR ((2 * (α / (2 * Real.pi * a))) • Y)
          (fun i => (n.1 i : ℝ) + (0 : Fin s → ℝ) i))) :=
      (summable_thetaReal (hY.smul htpos) 0).subtype _
    refine h0.congr fun n => ?_
    congr 1
    rw [quadFormR_smul_matrix]
    simp only [Pi.zero_apply, add_zero]
    ring
  exact hsum.tsum_le_of_sum_le hfin

/-- Half-plane theta sum is bounded by the Bessel--Blichfeldt majorant `Mj`. -/
theorem thetaReal_le_besselMajorant {s : ℕ} (hs : 0 < s)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    {cMin u0 : ℝ} (hcMin : 0 < cMin) (hu0 : 0 < u0)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → cMin ≤ quadFormR Y (fun i => (n i : ℝ)))
    (j : ℕ) (a : Fin s → ℝ) :
    thetaReal (((u0 * (2 : ℝ) ^ j) : ℝ) • Y) a ≤ Mj s j cMin u0 := by
  set t0 : ℝ := u0 * (2 : ℝ) ^ j with ht0_def
  have ht0_pos : 0 < t0 := mul_pos hu0 (pow_pos (by norm_num) j)
  have hMpos : (t0 • Y).PosDef := hY.smul ht0_pos
  have h1 : thetaReal (t0 • Y) a ≤ thetaReal (t0 • Y) 0 :=
    thetaReal_shift_le_zero hMpos a
  have ht_half : 0 < t0 / 2 := by positivity
  have hEq : thetaReal (t0 • Y) 0 = 1 + thetaTail Y (t0 / 2) := by
    have h := thetaReal_eq_one_add_thetaTail hY (t := t0 / 2) ht_half
    have hsm : (2 * (t0 / 2)) • Y = t0 • Y := by
      congr 1
      field_simp
    rw [hsm] at h
    exact h
  have hα : 0 < Real.pi * u0 * (2 : ℝ) ^ j * cMin := by positivity
  have ht_eq : t0 / 2 =
      (Real.pi * u0 * (2 : ℝ) ^ j * cMin) / (2 * Real.pi * cMin) := by
    dsimp [t0]
    field_simp [Real.pi_pos.ne', hcMin.ne']
  have htail := thetaTail_le_besselIntegral (s := s) hs hY
    (a := cMin) (α := Real.pi * u0 * (2 : ℝ) ^ j * cMin) hcMin hα hmin
  rw [← ht_eq] at htail
  have h2 : 1 + thetaTail Y (t0 / 2) ≤
      1 + ∫ x in Ioi (1 : ℝ),
        besselIntegrand s (Real.pi * u0 * (2 : ℝ) ^ j * cMin) x := by
    linarith
  have h2s : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hint_nn : 0 ≤ ∫ x in Ioi (1 : ℝ),
      besselIntegrand s (Real.pi * u0 * (2 : ℝ) ^ j * cMin) x :=
    setIntegral_nonneg measurableSet_Ioi
      (fun x hx => besselIntegrand_nonneg s hα (le_of_lt (lt_trans zero_lt_one hx)))
  have h3 : 1 + ∫ x in Ioi (1 : ℝ),
        besselIntegrand s (Real.pi * u0 * (2 : ℝ) ^ j * cMin) x ≤
      (2 : ℝ) ^ s * (1 + ∫ x in Ioi (1 : ℝ),
        besselIntegrand s (Real.pi * u0 * (2 : ℝ) ^ j * cMin) x) := by
    have hprod : 0 ≤ ((2 : ℝ) ^ s - 1) *
        (1 + ∫ x in Ioi (1 : ℝ),
          besselIntegrand s (Real.pi * u0 * (2 : ℝ) ^ j * cMin) x) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  calc thetaReal (((u0 * (2 : ℝ) ^ j) : ℝ) • Y) a
      = thetaReal (t0 • Y) a := rfl
    _ ≤ thetaReal (t0 • Y) 0 := h1
    _ = 1 + thetaTail Y (t0 / 2) := hEq
    _ ≤ 1 + ∫ x in Ioi (1 : ℝ),
          besselIntegrand s (Real.pi * u0 * (2 : ℝ) ^ j * cMin) x := h2
    _ ≤ (2 : ℝ) ^ s * (1 + ∫ x in Ioi (1 : ℝ),
          besselIntegrand s (Real.pi * u0 * (2 : ℝ) ^ j * cMin) x) := h3
    _ = Mj s j cMin u0 := by
        unfold Mj besselMajorant
        rfl

/-- Uniform half-plane bound on the dyadic homotopy step by `Mj`. -/
theorem norm_fStep_le_besselMajorant {s : ℕ} (hs : 0 < s)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ) (j : ℕ)
    {cMin u0 : ℝ} (hcMin : 0 < cMin) (hu0 : 0 < u0)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → cMin ≤ quadFormR Y (fun i => (n i : ℝ)))
    {u : ℂ} (hu : u0 ≤ u.re) :
    ‖fStep Y X a b j u‖ ≤ Mj s j cMin u0 := by
  have hu_pos : 0 < u.re := lt_of_lt_of_le hu0 hu
  set t0 : ℝ := u0 * (2 : ℝ) ^ j with ht0_def
  have ht0_pos : 0 < t0 := mul_pos hu0 (pow_pos (by norm_num) j)
  have hsumNorm := summable_norm_fStep hY X a b j hu_pos
  have h1 : ‖fStep Y X a b j u‖ ≤ thetaReal (t0 • Y) a := by
    have hnorm : ‖fStep Y X a b j u‖ ≤
        ∑' n : Fin s → ℤ,
          ‖thetaHomotopyTerm ((2 : ℝ) ^ j • Y) ((2 : ℝ) ^ j • X) a b u n‖ :=
      norm_tsum_le_tsum_norm hsumNorm
    have hle : (∑' n : Fin s → ℤ,
          ‖thetaHomotopyTerm ((2 : ℝ) ^ j • Y) ((2 : ℝ) ^ j • X) a b u n‖) ≤
        thetaReal (t0 • Y) a := by
      refine hsumNorm.tsum_le_tsum (fun n => ?_)
        (summable_thetaReal (hY.smul ht0_pos) a)
      rw [norm_thetaHomotopyTerm]
      refine Real.exp_le_exp.mpr ?_
      set v : Fin s → ℝ := fun i => (n i : ℝ) + a i
      have hq_nn : 0 ≤ quadFormR Y v := by
        obtain ⟨μ, hμ, hMe⟩ := hasMinEigGe_of_posDef hY
        exact quadFormR_nonneg hMe hμ.le v
      have hquad2 : quadFormR ((2 : ℝ) ^ j • Y) v = (2 : ℝ) ^ j * quadFormR Y v :=
        quadFormR_smul_matrix Y ((2 : ℝ) ^ j) v
      have hquadt : quadFormR (t0 • Y) v = t0 * quadFormR Y v :=
        quadFormR_smul_matrix Y t0 v
      rw [hquad2, hquadt]
      have hge : t0 ≤ u.re * (2 : ℝ) ^ j := by
        dsimp [t0]
        exact mul_le_mul_of_nonneg_right hu (by positivity)
      have hmul : t0 * quadFormR Y v ≤ u.re * (2 : ℝ) ^ j * quadFormR Y v :=
        mul_le_mul_of_nonneg_right hge hq_nn
      have hpi := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
      have hpi' : Real.pi * (t0 * quadFormR Y v) ≤
          Real.pi * (u.re * (2 : ℝ) ^ j * quadFormR Y v) := by
        simpa [mul_assoc] using hpi
      nlinarith
    exact hnorm.trans hle
  exact h1.trans (thetaReal_le_besselMajorant hs hY hcMin hu0 hmin j a)

lemma log2_eq_logb (x : ℝ) : log2 x = Real.logb 2 x := by
  unfold log2
  exact Real.log_div_log

def log2Mj (s j : ℕ) (cMin u0 : ℝ) : ℝ :=
  log2 (Mj s j cMin u0)

lemma log2Mj_eq_logb (s j : ℕ) (cMin u0 : ℝ) :
    log2Mj s j cMin u0 = Real.logb 2 (Mj s j cMin u0) := by
  unfold log2Mj
  exact log2_eq_logb _

lemma Mj_pos {s j : ℕ} (_hs : 0 < s) {cMin u0 : ℝ} (hcMin : 0 < cMin) (hu0 : 0 < u0) :
    0 < Mj s j cMin u0 := by
  unfold Mj
  exact besselMajorant_pos s (by positivity)

lemma Mj_ge_one {s j : ℕ} (_hs : 0 < s) {cMin u0 : ℝ} (hcMin : 0 < cMin) (hu0 : 0 < u0) :
    (1 : ℝ) ≤ Mj s j cMin u0 := by
  unfold Mj besselMajorant
  have hI_nn : 0 ≤ ∫ x in Ioi (1 : ℝ),
      besselIntegrand s (Real.pi * u0 * (2 : ℝ) ^ j * cMin) x :=
    setIntegral_nonneg measurableSet_Ioi
      (fun x hx => besselIntegrand_nonneg s (by positivity)
        (le_of_lt (lt_trans zero_lt_one hx)))
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  nlinarith [mul_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ s - 1) (by linarith : 0 ≤ 1 + ∫ x in Ioi (1 : ℝ),
      besselIntegrand s (Real.pi * u0 * (2 : ℝ) ^ j * cMin) x)]

lemma logb2_Mj_nonneg {s j : ℕ} (hs : 0 < s) {cMin u0 : ℝ}
    (hcMin : 0 < cMin) (hu0 : 0 < u0) :
    0 ≤ Real.logb 2 (Mj s j cMin u0) := by
  rw [← log2Mj_eq_logb]
  unfold log2Mj log2
  apply div_nonneg
  · exact Real.log_nonneg (Mj_ge_one hs hcMin hu0)
  · exact Real.log_nonneg (by norm_num)

/-- Explicit upper bound on `log_2 M_j(u_0)`. -/
theorem logb2_Mj_le {s j : ℕ} (hs : 0 < s) {cMin u0 : ℝ}
    (hcMin : 0 < cMin) (hu0 : 0 < u0) :
    Real.logb 2 (Mj s j cMin u0) ≤
      (s : ℝ) +
        Real.log (1 + 2 * (3 : ℝ) ^ s *
          (s / (Real.exp 1 * (Real.pi * u0 * (2 : ℝ) ^ j * cMin))) ^ ((s : ℝ) / 2)) /
          Real.log 2 := by
  rw [← log2_eq_logb]
  unfold Mj
  exact log2_besselMajorant_le hs (by positivity)

/-! ## (c) Multi-level recurrence and tight ray-phase connection -/

/-- Image of the disk ray under the inverse Möbius map `mobiusZ`. -/
def mobiusRayPt (xEnd u0 θ t : ℝ) : ℂ :=
  mobiusZ xEnd u0 (TightRayPhase.rayPt θ t)

theorem mobiusW_mobiusRayPt {xEnd u0 R θ : ℝ} (h : u0 < xEnd) (hR1 : R < 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) R) :
    mobiusW xEnd u0 (mobiusRayPt xEnd u0 θ t) = TightRayPhase.rayPt θ t :=
  mobiusW_mobiusZ_rayPt h hR1 ht

lemma tightConst_pos {R ρ r1 : ℝ} (hR0 : 0 < R) (_hRρ : R < ρ) (hρ1 : ρ < 1)
    (hr1R : R < r1) (hr1ρ : r1 < ρ) :
    0 < TightRayPhase.tightConst R ρ r1 := by
  unfold TightRayPhase.tightConst
  have hr1pos : 0 < r1 := lt_trans hR0 hr1R
  have h1 : 0 < 2 * R / (r1 - R) :=
    div_pos (by positivity) (sub_pos.mpr hr1R)
  have hratio : 1 < ((1 + ρ) / 2) / r1 := by
    rw [one_lt_div hr1pos]
    nlinarith
  have hlog : 0 < Real.log (((1 + ρ) / 2) / r1) := Real.log_pos hratio
  have h2 : 0 < (3 * Real.pi / 2) / Real.log (((1 + ρ) / 2) / r1) :=
    div_pos (by positivity) hlog
  linarith

def CPhi (K : ℝ) : ℝ := 2 * K * Real.log 2

def DPhi (K : ℝ) : ℝ := 2 * K * Real.log 2

lemma CPhi_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ CPhi K := by
  unfold CPhi
  exact mul_nonneg (mul_nonneg (by norm_num) hK) (Real.log_nonneg (by norm_num))

/-- The multi-level dyadic recurrence `B_{j+1} = C_j (B_j + 1) + D_j L_j + guard_j`. -/
def MultiLevelRecurrence (C D guard L B : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, B (j + 1) = C j * (B j + 1) + D j * L j + guard j

/-- A tight ray-phase bound plus a base-2 logarithmic lower-bound amplification yields
    the recurrence step bound with `CPhi`, `DPhi`, and `guard`. -/
theorem tight_phase_to_recurrence_bound {K logMA B L guard φ : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L) (hguard : 0 ≤ guard)
    (hphase : φ ≤ 2 * K * logMA)
    (hlog : logMA ≤ (B + L) * Real.log 2) :
    φ ≤ CPhi K * (B + 1) + DPhi K * L + guard := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2K : 0 ≤ 2 * K := by positivity
  have hBL : 0 ≤ B + L := by linarith
  calc φ ≤ 2 * K * logMA := hphase
    _ ≤ 2 * K * ((B + L) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num) hK)
    _ = CPhi K * (B + L) := by
        unfold CPhi
        ring
    _ ≤ CPhi K * (B + 1) + DPhi K * L + guard := by
        unfold CPhi DPhi
        have hCK : 0 ≤ 2 * K * Real.log 2 := mul_nonneg h2K hlog2
        nlinarith [hCK, hguard, hBL]

/-- Tight ray-phase bound transferred from the unit disk `B(0,1)` to the right half-plane
    `{Re z > u0}` along the Möbius-preimage ray `t ↦ mobiusZ xEnd u0 (rayPt θ t)`. -/
theorem tight_ray_phase_via_mobius {xEnd u0 : ℝ} (h : u0 < xEnd)
    {f L : ℂ → ℂ} {M A R ρ r1 θ : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1)
    (hf_an : AnalyticOnNhd ℂ f {z : ℂ | u0 < z.re})
    (hf_le : ∀ z ∈ {z : ℂ | u0 < z.re}, ‖f z‖ ≤ M)
    (hf_xEnd : A ≤ ‖f (xEnd : ℂ)‖)
    (hr1R : R < r1) (hr1ρ : r1 < ρ)
    (hr1_avoid : ∀ w ∈ closedBall (0 : ℂ) ρ,
      f (mobiusZ xEnd u0 w) = 0 → ‖w‖ ≠ r1)
    (hray_ne : ∀ t ∈ Icc (0 : ℝ) R,
      f (mobiusZ xEnd u0 (TightRayPhase.rayPt θ t)) ≠ 0)
    (hLexp : ∀ t ∈ Icc 0 R,
      Complex.exp (L (TightRayPhase.rayPt θ t)) =
        f (mobiusZ xEnd u0 (TightRayPhase.rayPt θ t)))
    (hLcont : ContinuousOn (fun t : ℝ => L (TightRayPhase.rayPt θ t)) (Icc 0 R)) :
    ∀ t ∈ Icc (0 : ℝ) R,
      |(L (TightRayPhase.rayPt θ t) - L (TightRayPhase.rayPt θ 0)).im| ≤
        TightRayPhase.tightConst R ρ r1 * Real.log (M / A) := by
  let F : ℂ → ℂ := fun w => f (mobiusZ xEnd u0 w)
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) :=
    hf_an.comp (mobiusZ_analyticOnNhd xEnd u0) (mobiusZ_mapsTo_ball_halfPlane h)
  have hF_le : ∀ w ∈ ball (0 : ℂ) 1, ‖F w‖ ≤ M :=
    fun w hw => hf_le _ (mobiusZ_mem_halfPlane h hw)
  have hF0 : A ≤ ‖F 0‖ := by
    simpa [F, mobiusZ_zero] using hf_xEnd
  exact TightRayPhase.tight_ray_phase_at_r1
    (f := F) (L := L) hM hA hR0 hRρ hρ1 hF_an hF_le hF0
    hr1R hr1ρ hr1_avoid hray_ne hLexp hLcont

/-- The squared-target (`f²`) version of `tight_ray_phase_via_mobius`. -/
theorem tight_ray_phase_sq_via_mobius {xEnd u0 : ℝ} (h : u0 < xEnd)
    {f L2 : ℂ → ℂ} {M A R ρ r1 θ : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1)
    (hf_an : AnalyticOnNhd ℂ f {z : ℂ | u0 < z.re})
    (hf_le : ∀ z ∈ {z : ℂ | u0 < z.re}, ‖f z‖ ≤ M)
    (hf_xEnd : A ≤ ‖f (xEnd : ℂ)‖)
    (hr1R : R < r1) (hr1ρ : r1 < ρ)
    (hr1_avoid : ∀ w ∈ closedBall (0 : ℂ) ρ,
      f (mobiusZ xEnd u0 w) = 0 → ‖w‖ ≠ r1)
    (hray_ne : ∀ t ∈ Icc (0 : ℝ) R,
      f (mobiusZ xEnd u0 (TightRayPhase.rayPt θ t)) ≠ 0)
    (hL2exp : ∀ t ∈ Icc 0 R,
      Complex.exp (L2 (TightRayPhase.rayPt θ t)) =
        (f (mobiusZ xEnd u0 (TightRayPhase.rayPt θ t))) ^ 2)
    (hL2cont : ContinuousOn (fun t : ℝ => L2 (TightRayPhase.rayPt θ t)) (Icc 0 R)) :
    ∀ t ∈ Icc (0 : ℝ) R,
      |(L2 (TightRayPhase.rayPt θ t) - L2 (TightRayPhase.rayPt θ 0)).im| ≤
        2 * TightRayPhase.tightConst R ρ r1 * Real.log (M / A) := by
  let F : ℂ → ℂ := fun w => (f (mobiusZ xEnd u0 w)) ^ 2
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := by
    have hbase : AnalyticOnNhd ℂ (fun w => f (mobiusZ xEnd u0 w)) (ball (0 : ℂ) 1) :=
      hf_an.comp (mobiusZ_analyticOnNhd xEnd u0) (mobiusZ_mapsTo_ball_halfPlane h)
    exact fun w hw => (hbase w hw).pow 2
  have hF_le : ∀ w ∈ ball (0 : ℂ) 1, ‖F w‖ ≤ M ^ 2 := by
    intro w hw
    have h1 : ‖f (mobiusZ xEnd u0 w)‖ ≤ M := hf_le _ (mobiusZ_mem_halfPlane h hw)
    rw [show F w = (f (mobiusZ xEnd u0 w)) ^ 2 from rfl, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hF0 : A ^ 2 ≤ ‖F 0‖ := by
    have h1 : A ≤ ‖f (mobiusZ xEnd u0 0)‖ := by simpa [mobiusZ_zero] using hf_xEnd
    rw [show F 0 = (f (mobiusZ xEnd u0 0)) ^ 2 from rfl, norm_pow]
    exact pow_le_pow_left₀ hA.le h1 2
  have hr1_avoid' : ∀ w ∈ closedBall (0 : ℂ) ρ, F w = 0 → ‖w‖ ≠ r1 := by
    intro w hw hzero hnorm
    apply hr1_avoid w hw _ hnorm
    by_contra hne
    exact (pow_ne_zero 2 hne) hzero
  have hray_ne' : ∀ t ∈ Icc (0 : ℝ) R, F (TightRayPhase.rayPt θ t) ≠ 0 := by
    intro t ht
    exact pow_ne_zero 2 (hray_ne t ht)
  have hL2exp' : ∀ t ∈ Icc 0 R,
      Complex.exp (L2 (TightRayPhase.rayPt θ t)) = F (TightRayPhase.rayPt θ t) := by
    simpa [F] using hL2exp
  have hb := TightRayPhase.tight_ray_phase_at_r1
    (f := F) (L := L2) (M := M ^ 2) (A := A ^ 2) (R := R) (ρ := ρ) (r1 := r1) (θ := θ)
    (by positivity) (by positivity) hR0 hRρ hρ1 hF_an hF_le hF0 hr1R hr1ρ
    hr1_avoid' hray_ne' hL2exp' hL2cont
  intro t ht
  have hb' := hb t ht
  have hlog : Real.log (M ^ 2 / A ^ 2) = 2 * Real.log (M / A) := by
    have hsq : M ^ 2 / A ^ 2 = (M / A) ^ 2 := by rw [div_pow]
    rw [hsq, Real.log_pow]
    push_cast
    ring
  rw [hlog] at hb'
  calc |(L2 (TightRayPhase.rayPt θ t) - L2 (TightRayPhase.rayPt θ 0)).im|
      ≤ TightRayPhase.tightConst R ρ r1 * (2 * Real.log (M / A)) := hb'
    _ = 2 * TightRayPhase.tightConst R ρ r1 * Real.log (M / A) := by ring

/-- Half-plane form of the tight ray-phase theorem, with the log branch evaluated along
    the Möbius-preimage ray `mobiusRayPt` (whose disk coordinate is `w_j = mobiusW`). -/
theorem tight_ray_phase_halfPlane_via_mobius {xEnd u0 : ℝ} (h : u0 < xEnd)
    {f L : ℂ → ℂ} {M A R ρ r1 θ : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1)
    (hf_an : AnalyticOnNhd ℂ f {z : ℂ | u0 < z.re})
    (hf_le : ∀ z ∈ {z : ℂ | u0 < z.re}, ‖f z‖ ≤ M)
    (hf_xEnd : A ≤ ‖f (xEnd : ℂ)‖)
    (hr1R : R < r1) (hr1ρ : r1 < ρ)
    (hr1_avoid : ∀ w ∈ closedBall (0 : ℂ) ρ,
      f (mobiusZ xEnd u0 w) = 0 → ‖w‖ ≠ r1)
    (hray_ne : ∀ t ∈ Icc (0 : ℝ) R, f (mobiusRayPt xEnd u0 θ t) ≠ 0)
    (hLexp : ∀ t ∈ Icc 0 R,
      Complex.exp (L (mobiusRayPt xEnd u0 θ t)) = f (mobiusRayPt xEnd u0 θ t))
    (hLcont : ContinuousOn (fun t : ℝ => L (mobiusRayPt xEnd u0 θ t)) (Icc 0 R)) :
    ∀ t ∈ Icc (0 : ℝ) R,
      |(L (mobiusRayPt xEnd u0 θ t) - L (mobiusRayPt xEnd u0 θ 0)).im| ≤
        TightRayPhase.tightConst R ρ r1 * Real.log (M / A) := by
  let Ld : ℂ → ℂ := fun w => L (mobiusZ xEnd u0 w)
  have hray_ne' : ∀ t ∈ Icc (0 : ℝ) R,
      f (mobiusZ xEnd u0 (TightRayPhase.rayPt θ t)) ≠ 0 := by
    simpa [mobiusRayPt] using hray_ne
  have hLexp' : ∀ t ∈ Icc 0 R,
      Complex.exp (Ld (TightRayPhase.rayPt θ t)) =
        f (mobiusZ xEnd u0 (TightRayPhase.rayPt θ t)) := by
    intro t ht
    simpa [Ld, mobiusRayPt] using hLexp t ht
  have hLcont' : ContinuousOn (fun t : ℝ => Ld (TightRayPhase.rayPt θ t)) (Icc 0 R) := by
    simpa [Ld, mobiusRayPt] using hLcont
  have hb := tight_ray_phase_via_mobius (L := Ld) h hM hA hR0 hRρ hρ1 hf_an hf_le hf_xEnd
    hr1R hr1ρ hr1_avoid hray_ne' hLexp' hLcont'
  intro t ht
  have hb' := hb t ht
  simpa [Ld, mobiusRayPt] using hb'

/-- Recurrence-step corollary: a tight ray-phase bound `2 K log(M/A)` plus the base-2
    amplification inequality yields the `B_{j+1}` step with `log2Mj`. -/
theorem multiLevel_step_of_tight_phase
    {R ρ r1 M A B guard φ : ℝ} {s j : ℕ} {cMin u0 : ℝ}
    (hs : 0 < s) (hcMin : 0 < cMin) (hu0 : 0 < u0)
    (hK : 0 ≤ TightRayPhase.tightConst R ρ r1)
    (hB : 0 ≤ B) (hguard : 0 ≤ guard)
    (hphase : φ ≤ 2 * TightRayPhase.tightConst R ρ r1 * Real.log (M / A))
    (hlog : Real.log (M / A) ≤ (B + log2Mj s j cMin u0) * Real.log 2) :
    φ ≤ CPhi (TightRayPhase.tightConst R ρ r1) * (B + 1) +
        DPhi (TightRayPhase.tightConst R ρ r1) * log2Mj s j cMin u0 + guard := by
  have hL : 0 ≤ log2Mj s j cMin u0 := by
    rw [log2Mj_eq_logb]
    exact logb2_Mj_nonneg hs hcMin hu0
  exact tight_phase_to_recurrence_bound hK hB hL hguard hphase hlog

/-! ## (d) Cauchy--Taylor truncation on the disk `‖w‖ ≤ 2/3` -/

/-- `k`-th Taylor coefficient of `g` at `0`. -/
def taylorCoeff (g : ℂ → ℂ) (k : ℕ) : ℂ :=
  ((Nat.factorial k : ℂ)⁻¹) * iteratedDeriv k g 0

/-- Generic Cauchy--Taylor truncation degree for givens `B` and `M`. -/
def taylorDegree (B M : ℝ) : ℕ :=
  Nat.ceil ((B + 2 * Real.logb 2 M + 4) / Real.logb 2 ((3 : ℝ) / 2))

/-- The level-`j` truncation degree
    `⌈(B_{j+1} + 2 log_2 M_j(0.45) + 4) / log_2(3/2)⌉`. -/
def taylorDegreeMj (s j : ℕ) (cMin Bnext : ℝ) : ℕ :=
  Nat.ceil ((Bnext + 2 * Real.logb 2 (Mj s j cMin (0.45 : ℝ)) + 4) /
    Real.logb 2 ((3 : ℝ) / 2))

lemma taylorDegreeMj_eq (s j : ℕ) (cMin Bnext : ℝ) :
    taylorDegreeMj s j cMin Bnext =
      Nat.ceil ((Bnext + 2 * Real.logb 2 (Mj s j cMin (0.45 : ℝ)) + 4) /
        Real.logb 2 ((3 : ℝ) / 2)) := rfl

/-- Cauchy's coefficient estimate: every Taylor coefficient of a function bounded by `M`
    on the unit disk is bounded by `M`. -/
theorem cauchy_taylor_coeff_bound {g : ℂ → ℂ} {M : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) (k : ℕ) :
    ‖taylorCoeff g k‖ ≤ M := by
  have hbound : ∀ r : ℝ, 0 < r → r < 1 → ‖taylorCoeff g k‖ ≤ M / r ^ k := by
    intro r hr0 hr1
    have hdiff : DiffContOnCl ℂ g (ball (0 : ℂ) r) :=
      hg.diffContOnCl_ball (Metric.closedBall_subset_ball hr1)
    have hsphere : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ M := by
      intro z hz
      have hz_ball : z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
        rw [hzr]
        exact hr1
      exact hg_le z hz_ball
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (f := g) k hr0 hdiff hsphere
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hnorm : ‖taylorCoeff g k‖ = ‖iteratedDeriv k g 0‖ / (Nat.factorial k : ℝ) := by
      unfold taylorCoeff
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      field_simp [hfac.ne']
    rw [hnorm]
    have h1 : ‖iteratedDeriv k g 0‖ / (Nat.factorial k : ℝ) ≤
        ((Nat.factorial k : ℝ) * M / r ^ k) / (Nat.factorial k : ℝ) :=
      div_le_div_of_nonneg_right hcauchy hfac.le
    have h2 : ((Nat.factorial k : ℝ) * M / r ^ k) / (Nat.factorial k : ℝ) =
        M / r ^ k := by
      field_simp [hfac.ne']
    linarith
  have hcont : ContinuousAt (fun r : ℝ => M / r ^ k) 1 := by
    have hpow : ContinuousAt (fun r : ℝ => r ^ k) 1 :=
      (continuous_id.pow k).continuousAt
    have hinv : ContinuousAt (fun r : ℝ => (r ^ k)⁻¹) 1 :=
      hpow.inv₀ (by norm_num)
    have hmul : ContinuousAt (fun r : ℝ => M * (r ^ k)⁻¹) 1 :=
      continuousAt_const.mul hinv
    simpa [div_eq_mul_inv] using hmul
  have hlim : Tendsto (fun r : ℝ => M / r ^ k) (𝓝[<] (1 : ℝ)) (𝓝 M) := by
    have h1 : Tendsto (fun r : ℝ => M / r ^ k) (𝓝[<] (1 : ℝ))
        (𝓝 (M / (1 : ℝ) ^ k)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1
  have hIoi : Ioi (0 : ℝ) ∈ 𝓝[<] (1 : ℝ) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hIio : Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ) := self_mem_nhdsWithin
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Filter.inter_mem hIoi hIio
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖taylorCoeff g k‖ ≤ M / r ^ k := by
    filter_upwards [hIoo] with r hr
    exact hbound r hr.1 hr.2
  exact ge_of_tendsto hlim hev

/-- Explicit Cauchy--Taylor tail bound on `‖w‖ ≤ 2/3`. -/
theorem cauchy_taylor_tail_bound {g : ℂ → ℂ} {M : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ (2 : ℝ) / 3) (D : ℕ) :
    ‖g w - ∑ k ∈ Finset.range D, taylorCoeff g k * w ^ k‖ ≤
      3 * M * ((2 : ℝ) / 3) ^ D := by
  have hw_ball : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hw (by norm_num)
  have hsummable_geom : Summable (fun k : ℕ => M * ((2 : ℝ) / 3) ^ k) := by
    have h0 : Summable (fun k : ℕ => ((2 : ℝ) / 3) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact h0.mul_left M
  have hcoeff_le : ∀ k, ‖taylorCoeff g k‖ ≤ M :=
    fun k => cauchy_taylor_coeff_bound hg hg_le k
  have hnorm_le : ∀ k : ℕ, ‖taylorCoeff g k * w ^ k‖ ≤ M * ((2 : ℝ) / 3) ^ k := by
    intro k
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hcoeff_le k) (pow_le_pow_left₀ (norm_nonneg w) hw k)
      (pow_nonneg (norm_nonneg w) k) (le_trans (norm_nonneg _) (hcoeff_le k))
  have hsum : Summable (fun k : ℕ => taylorCoeff g k * w ^ k) :=
    Summable.of_norm_bounded hsummable_geom hnorm_le
  have htsum_eq : ∑' k : ℕ, taylorCoeff g k * w ^ k = g w := by
    have h := Complex.taylorSeries_eq_on_ball' hw_ball hg
    simpa [taylorCoeff, sub_zero] using h
  have hsplit := hsum.sum_add_tsum_nat_add D
  have hEq : g w - ∑ k ∈ Finset.range D, taylorCoeff g k * w ^ k =
      ∑' k : ℕ, taylorCoeff g (k + D) * w ^ (k + D) := by
    rw [← htsum_eq, ← hsplit]
    ring
  have hsum_shift : Summable (fun k : ℕ => taylorCoeff g (k + D) * w ^ (k + D)) :=
    (summable_nat_add_iff D).2 hsum
  have hnorm_tsum : ‖∑' k : ℕ, taylorCoeff g (k + D) * w ^ (k + D)‖ ≤
      ∑' k : ℕ, ‖taylorCoeff g (k + D) * w ^ (k + D)‖ :=
    norm_tsum_le_tsum_norm hsum_shift.norm
  have hterm_shift : ∀ k : ℕ,
      ‖taylorCoeff g (k + D) * w ^ (k + D)‖ ≤ M * ((2 : ℝ) / 3) ^ (k + D) :=
    fun k => hnorm_le (k + D)
  have hgeom_shift : Summable (fun k : ℕ => M * ((2 : ℝ) / 3) ^ (k + D)) := by
    have h0 : Summable (fun k : ℕ => ((2 : ℝ) / 3) ^ (k + D)) :=
      (summable_nat_add_iff D).2
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    exact h0.mul_left M
  have hle_tsum : (∑' k : ℕ, ‖taylorCoeff g (k + D) * w ^ (k + D)‖) ≤
      ∑' k : ℕ, M * ((2 : ℝ) / 3) ^ (k + D) :=
    Summable.tsum_le_tsum hterm_shift hsum_shift.norm hgeom_shift
  have hgeom_eval : ∑' k : ℕ, M * ((2 : ℝ) / 3) ^ (k + D) =
      3 * M * ((2 : ℝ) / 3) ^ D := by
    have hfactor : (fun k : ℕ => M * ((2 : ℝ) / 3) ^ (k + D)) =
        fun k : ℕ => (M * ((2 : ℝ) / 3) ^ D) * ((2 : ℝ) / 3) ^ k := by
      funext k
      rw [pow_add]
      ring
    rw [hfactor, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : ((2 : ℝ) / 3) < 1)]
    norm_num
    ring
  calc ‖g w - ∑ k ∈ Finset.range D, taylorCoeff g k * w ^ k‖
      = ‖∑' k : ℕ, taylorCoeff g (k + D) * w ^ (k + D)‖ := by rw [hEq]
    _ ≤ ∑' k : ℕ, ‖taylorCoeff g (k + D) * w ^ (k + D)‖ := hnorm_tsum
    _ ≤ ∑' k : ℕ, M * ((2 : ℝ) / 3) ^ (k + D) := hle_tsum
    _ = 3 * M * ((2 : ℝ) / 3) ^ D := hgeom_eval

/-- Specialization of the Cauchy--Taylor tail bound to the degree `taylorDegree B M`. -/
theorem cauchy_taylor_tail_taylorDegree {g : ℂ → ℂ} {B M : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ (2 : ℝ) / 3) :
    ‖g w - ∑ k ∈ Finset.range (taylorDegree B M), taylorCoeff g k * w ^ k‖ ≤
      3 * M * ((2 : ℝ) / 3) ^ (taylorDegree B M) :=
  cauchy_taylor_tail_bound hg hg_le hw (taylorDegree B M)

/-- Level-`j` Cauchy--Taylor tail bound with the `Mj s j cMin 0.45` specialization. -/
theorem cauchy_taylor_tail_Mj {s j : ℕ} {cMin Bnext : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ Mj s j cMin (0.45 : ℝ))
    {w : ℂ} (hw : ‖w‖ ≤ (2 : ℝ) / 3) :
    ‖g w - ∑ k ∈ Finset.range (taylorDegreeMj s j cMin Bnext),
        taylorCoeff g k * w ^ k‖ ≤
      3 * Mj s j cMin (0.45 : ℝ) *
        ((2 : ℝ) / 3) ^ (taylorDegreeMj s j cMin Bnext) := by
  exact cauchy_taylor_tail_bound hg hg_le hw (taylorDegreeMj s j cMin Bnext)

/-- The Cauchy--Taylor truncation degree `taylorDegree B M` makes the tail bound at
    `‖w‖ ≤ 2/3` at most `2^(-B)`, for `1 ≤ M` and `0 ≤ B`. -/
theorem cauchy_taylor_tail_le_rpow_two {g : ℂ → ℂ} {B M : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    (hM1 : 1 ≤ M) (_hB0 : 0 ≤ B) {w : ℂ} (hw : ‖w‖ ≤ (2 : ℝ) / 3) :
    ‖g w - ∑ k ∈ Finset.range (taylorDegree B M), taylorCoeff g k * w ^ k‖ ≤
      (2 : ℝ) ^ (-B) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog32 : Real.log ((3 : ℝ) / 2) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < (3 : ℝ) / 2)).ne'
  set Y : ℝ := (2 : ℝ) ^ B * M ^ 2 * 16 with hYdef
  have hYpos : 0 < Y := by
    dsimp [Y]
    positivity
  have hlogbM : Real.logb 2 M = Real.log M / Real.log 2 :=
    (Real.log_div_log).symm
  have hlogb32 : Real.logb 2 ((3 : ℝ) / 2) =
      Real.log ((3 : ℝ) / 2) / Real.log 2 :=
    (Real.log_div_log).symm
  have hlogY : Real.log Y = (B + 2 * Real.logb 2 M + 4) * Real.log 2 := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    dsimp [Y]
    rw [Real.log_mul
      (mul_ne_zero (Real.rpow_pos_of_pos h2pos B).ne' (pow_ne_zero 2 hMpos.ne'))
      (by norm_num : (16 : ℝ) ≠ 0)]
    rw [Real.log_mul (Real.rpow_pos_of_pos h2pos B).ne' (pow_ne_zero 2 hMpos.ne')]
    rw [Real.log_rpow h2pos, Real.log_pow, h16, Real.log_pow]
    rw [hlogbM]
    field_simp [hlog2]
    ring
  have hlogb_eq : Real.logb ((3 : ℝ) / 2) Y =
      (B + 2 * Real.logb 2 M + 4) / Real.logb 2 ((3 : ℝ) / 2) := by
    rw [show Real.logb ((3 : ℝ) / 2) Y =
      Real.log Y / Real.log ((3 : ℝ) / 2) from (Real.log_div_log).symm]
    rw [hlogY, hlogbM, hlogb32]
    field_simp [hlog32, hlog2]
  have hX_le_D : (B + 2 * Real.logb 2 M + 4) /
      Real.logb 2 ((3 : ℝ) / 2) ≤ (taylorDegree B M : ℝ) := by
    unfold taylorDegree
    exact (Nat.gc_ceil_coe _ _).1 le_rfl
  have hY_le : Y ≤ ((3 : ℝ) / 2) ^ (taylorDegree B M : ℝ) := by
    have h1 : ((3 : ℝ) / 2) ^ Real.logb ((3 : ℝ) / 2) Y = Y :=
      Real.rpow_logb (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)
        (by norm_num : ((3 : ℝ) / 2) ≠ 1) hYpos
    rw [hlogb_eq] at h1
    rw [← h1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (3 : ℝ) / 2) hX_le_D
  have hpow_inv_le : ((2 : ℝ) / 3) ^ (taylorDegree B M) ≤ Y⁻¹ := by
    have hbase : ((2 : ℝ) / 3) = ((3 : ℝ) / 2)⁻¹ := by norm_num
    calc ((2 : ℝ) / 3) ^ (taylorDegree B M)
        = (((3 : ℝ) / 2) ^ (taylorDegree B M))⁻¹ := by
          rw [hbase, inv_pow]
      _ = (((3 : ℝ) / 2) ^ ((taylorDegree B M : ℕ) : ℝ))⁻¹ := by
          rw [Real.rpow_natCast]
      _ ≤ Y⁻¹ := inv_anti₀ hYpos hY_le
  have hstep : 3 * M * ((2 : ℝ) / 3) ^ (taylorDegree B M) ≤ 3 * M * Y⁻¹ :=
    mul_le_mul_of_nonneg_left hpow_inv_le (by positivity)
  have hfinal : 3 * M * Y⁻¹ ≤ (2 : ℝ) ^ (-B) := by
    have h2Bpos : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) B
    have hmul : 3 * M * Y⁻¹ = 3 / ((2 : ℝ) ^ B * (16 * M)) := by
      dsimp [Y]
      field_simp [h2Bpos.ne', hMpos.ne']
    rw [hmul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ B * (16 * M))]
    field_simp [h2Bpos.ne', hMpos.ne']
    nlinarith [hM1]
  exact (cauchy_taylor_tail_taylorDegree hg hg_le hw).trans (hstep.trans hfinal)

/-! ## (e) Closed-form unrolling and `2^{O((log s)^2)} * P` asymptotic bound -/

/-- Closed-form unrolling bound for the multi-level recurrence. -/
theorem multiLevel_recurrence_unrolling {C D guard L B : ℕ → ℝ}
    {Cmax Dmax Lmax Gmax : ℝ}
    (hrec : MultiLevelRecurrence C D guard L B)
    (hB0 : 0 ≤ B 0)
    (hC_nonneg : ∀ j, 0 ≤ C j)
    (hD_nonneg : ∀ j, 0 ≤ D j)
    (hL_nonneg : ∀ j, 0 ≤ L j)
    (hguard_nonneg : ∀ j, 0 ≤ guard j)
    (hC_le : ∀ j, C j ≤ Cmax)
    (hD_le : ∀ j, D j ≤ Dmax)
    (hL_le : ∀ j, L j ≤ Lmax)
    (hguard_le : ∀ j, guard j ≤ Gmax)
    (hCmax : 0 ≤ Cmax) (hDmax : 0 ≤ Dmax)
    (hLmax : 0 ≤ Lmax) (hGmax : 0 ≤ Gmax) :
    ∀ n : ℕ, B n ≤
      (B 0 + (n : ℝ) * (Cmax + Dmax * Lmax + Gmax)) * (1 + Cmax) ^ n := by
  classical
  set A : ℝ := Cmax + Dmax * Lmax + Gmax with hAdef
  have hA_nn : 0 ≤ A := by
    rw [hAdef]
    nlinarith [mul_nonneg hDmax hLmax]
  have hB_nonneg : ∀ n, 0 ≤ B n := by
    intro n
    induction n with
    | zero => exact hB0
    | succ n ih =>
        rw [hrec n]
        have h1 : 0 ≤ C n * (B n + 1) := mul_nonneg (hC_nonneg n) (by linarith)
        have h2 : 0 ≤ D n * L n := mul_nonneg (hD_nonneg n) (hL_nonneg n)
        linarith [hguard_nonneg n]
  intro n
  induction n with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
      exact le_rfl
  | succ n ih =>
      have hstep := hrec n
      have hCterm : C n * (B n + 1) ≤ Cmax * (B n + 1) :=
        mul_le_mul_of_nonneg_right (hC_le n) (by linarith [hB_nonneg n])
      have hDterm : D n * L n ≤ Dmax * Lmax :=
        mul_le_mul (hD_le n) (hL_le n) (hL_nonneg n) hDmax
      have hstep_le : B (n + 1) ≤ Cmax * (B n + 1) + Dmax * Lmax + Gmax := by
        rw [hstep]
        linarith [hCterm, hDterm, hguard_le n]
      have hstep_le' : Cmax * (B n + 1) + Dmax * Lmax + Gmax = Cmax * B n + A := by
        rw [hAdef]
        ring
      have hBn_le : B (n + 1) ≤ Cmax * B n + A := by
        linarith [hstep_le, hstep_le']
      set R : ℝ := (B 0 + (n : ℝ) * A) * (1 + Cmax) ^ n with hRdef
      have hR_nn : 0 ≤ R := by
        rw [hRdef]
        have hlin_nn : 0 ≤ B 0 + (n : ℝ) * A := by
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        exact mul_nonneg hlin_nn (pow_nonneg (by linarith) n)
      have hCmaxR : Cmax * B n ≤ Cmax * R :=
        mul_le_mul_of_nonneg_left ih hCmax
      have h1 : Cmax * R ≤ (1 + Cmax) * R :=
        mul_le_mul_of_nonneg_right (by linarith) hR_nn
      have h2 : A ≤ A * (1 + Cmax) ^ (n + 1) := by
        calc A = A * 1 := (mul_one A).symm
          _ ≤ A * (1 + Cmax) ^ (n + 1) :=
              mul_le_mul_of_nonneg_left
                (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + Cmax)) hA_nn
      calc B (n + 1)
          ≤ Cmax * B n + A := hBn_le
        _ ≤ Cmax * R + A := add_le_add hCmaxR le_rfl
        _ ≤ (1 + Cmax) * R + A * (1 + Cmax) ^ (n + 1) := add_le_add h1 h2
        _ = (B 0 + ((n + 1 : ℕ) : ℝ) * A) * (1 + Cmax) ^ (n + 1) := by
            rw [hRdef]
            push_cast
            ring

lemma one_le_log2_of_two_le {s : ℕ} (hs : 2 ≤ s) : 1 ≤ log2 (s : ℝ) := by
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  rw [log2_eq_logb]
  rw [← Real.logb_self_eq_one (b := 2) one_lt_two]
  exact Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num) hs2

lemma le_rpow_two_two_mul {L : ℝ} (hL : 1 ≤ L) : L ≤ (2 : ℝ) ^ (2 * L) := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have h14 : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)]
      exact lt_trans Real.exp_one_lt_three (by norm_num)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog4] at h14
    linarith
  have hexp : Real.exp L ≤ (2 : ℝ) ^ (2 * L) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hle : L ≤ Real.exp L := by
    have h := Real.add_one_le_exp L
    linarith
  exact hle.trans hexp

lemma one_add_64_mul_le_rpow {s L : ℝ} (hs2 : 2 ≤ s) (hL : L = log2 s)
    (hL1 : 1 ≤ L) :
    1 + 64 * s * L ≤ (2 : ℝ) ^ (16 * L ^ 2) := by
  have hs_pos : 0 < s := by linarith
  have h2L : (2 : ℝ) ^ L = s := by
    rw [hL, log2_eq_logb]
    exact Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hs_pos
  have hLle : L ≤ (2 : ℝ) ^ (2 * L) := le_rpow_two_two_mul hL1
  have hprod_le : 64 * s * L ≤ (2 : ℝ) ^ (3 * L + 6) := by
    have hstep1 : 64 * s * L ≤ 64 * s * ((2 : ℝ) ^ (2 * L)) :=
      mul_le_mul_of_nonneg_left hLle (by positivity)
    have hstep2 : 64 * s * ((2 : ℝ) ^ (2 * L)) ≤ (2 : ℝ) ^ (3 * L + 6) := by
      rw [← h2L]
      have h64eq : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [h64eq]
      have hpos : (0 : ℝ) < 2 := by norm_num
      have heq : (2 : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ L * (2 : ℝ) ^ (2 * L) =
          (2 : ℝ) ^ (3 * L + 6) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        congr 1
        ring
      exact heq.le
    exact hstep1.trans hstep2
  have hx1 : 1 ≤ (2 : ℝ) ^ (3 * L + 6) :=
    Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ 3 * L + 6)
  have h1 : 1 + 64 * s * L ≤ (2 : ℝ) ^ (3 * L + 7) := by
    have h2 : (1 : ℝ) + 64 * s * L ≤ 1 + (2 : ℝ) ^ (3 * L + 6) := by
      linarith [hprod_le]
    have h3 : (1 : ℝ) + (2 : ℝ) ^ (3 * L + 6) ≤
        (2 : ℝ) ^ (3 * L + 6) + (2 : ℝ) ^ (3 * L + 6) := by
      linarith [hx1]
    have h4 : (2 : ℝ) ^ (3 * L + 6) + (2 : ℝ) ^ (3 * L + 6) =
        (2 : ℝ) ^ (3 * L + 7) := by
      have hpos : (0 : ℝ) < 2 := by norm_num
      calc (2 : ℝ) ^ (3 * L + 6) + (2 : ℝ) ^ (3 * L + 6)
          = (2 : ℝ) ^ (3 * L + 6) * (1 + 1) := by ring
        _ = (2 : ℝ) ^ (3 * L + 6) * (2 : ℝ) ^ (1 : ℝ) := by
            norm_num [Real.rpow_one]
        _ = (2 : ℝ) ^ (3 * L + 6 + 1) := by
            rw [← Real.rpow_add hpos]
        _ = (2 : ℝ) ^ (3 * L + 7) := by
            congr 1
            ring
    linarith
  have hlin : 3 * L + 7 ≤ 16 * L ^ 2 := by
    have hL2 : L ≤ L ^ 2 := by
      have hprod : 0 ≤ L * (L - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    nlinarith
  have hpow_le : (2 : ℝ) ^ (3 * L + 7) ≤ (2 : ℝ) ^ (16 * L ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlin
  exact h1.trans hpow_le

/-- Final asymptotic bound for fixed-geometry schedules: explicit constants
    `c₁ = 24`, `c₂ = 0`, i.e. `B_{j₀} ≤ 2^{24 (log₂ s)²} * P`. -/
theorem multiLevel_recurrence_asymptotic {C D guard L B : ℕ → ℝ}
    {s : ℕ} {P : ℝ} {j0 : ℕ}
    (hrec : MultiLevelRecurrence C D guard L B)
    (hs : 2 ≤ s) (hP1 : 1 ≤ P)
    (hB0 : 0 ≤ B 0) (hB0_le : B 0 ≤ P)
    (hC_nonneg : ∀ j, 0 ≤ C j) (hD_nonneg : ∀ j, 0 ≤ D j)
    (hL_nonneg : ∀ j, 0 ≤ L j) (hguard_nonneg : ∀ j, 0 ≤ guard j)
    (hC_le : ∀ j, C j ≤ 10) (hD_le : ∀ j, D j ≤ 10)
    (hL_le : ∀ j, L j ≤ 2 * (s : ℝ)) (hguard_le : ∀ j, guard j ≤ (s : ℝ))
    (hj0 : (j0 : ℝ) ≤ 2 * log2 (s : ℝ)) :
    B j0 ≤ (2 : ℝ) ^ (24 * (log2 (s : ℝ)) ^ 2) * P := by
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by linarith
  have hlog1 : 1 ≤ log2 (s : ℝ) := one_le_log2_of_two_le hs
  set Ls : ℝ := log2 (s : ℝ) with hLsdef
  have hunroll := multiLevel_recurrence_unrolling (C := C) (D := D) (guard := guard)
    (L := L) (B := B) (Cmax := 10) (Dmax := 10)
    (Lmax := 2 * (s : ℝ)) (Gmax := (s : ℝ))
    hrec hB0 hC_nonneg hD_nonneg hL_nonneg hguard_nonneg
    hC_le hD_le hL_le hguard_le (by norm_num) (by norm_num) (by positivity) hs_nn
  have hAt := hunroll j0
  have hA_le : (10 : ℝ) + 10 * (2 * (s : ℝ)) + (s : ℝ) ≤ 32 * (s : ℝ) := by
    nlinarith [hs_real]
  have hj0_le : (j0 : ℝ) ≤ 2 * Ls := by simpa [Ls] using hj0
  have hj0_nn : 0 ≤ (j0 : ℝ) := Nat.cast_nonneg j0
  have hterm_le : (j0 : ℝ) * (10 + 10 * (2 * (s : ℝ)) + (s : ℝ)) ≤
      (2 * Ls) * (32 * (s : ℝ)) := by
    have h1 : (j0 : ℝ) * (10 + 10 * (2 * (s : ℝ)) + (s : ℝ)) ≤
        (j0 : ℝ) * (32 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hA_le hj0_nn
    have h2 : (j0 : ℝ) * (32 * (s : ℝ)) ≤ (2 * Ls) * (32 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_right hj0_le (by positivity)
    exact h1.trans h2
  have h64 : (2 * Ls) * (32 * (s : ℝ)) = 64 * (s : ℝ) * Ls := by ring
  have hsum_le : B 0 + (j0 : ℝ) * (10 + 10 * (2 * (s : ℝ)) + (s : ℝ)) ≤
      P * (1 + 64 * (s : ℝ) * Ls) := by
    have h1 : B 0 + (j0 : ℝ) * (10 + 10 * (2 * (s : ℝ)) + (s : ℝ)) ≤
        P + 64 * (s : ℝ) * Ls := by
      linarith [hB0_le, hterm_le, h64]
    have h2 : 64 * (s : ℝ) * Ls ≤ P * (64 * (s : ℝ) * Ls) := by
      calc 64 * (s : ℝ) * Ls = 1 * (64 * (s : ℝ) * Ls) := (one_mul _).symm
        _ ≤ P * (64 * (s : ℝ) * Ls) :=
            mul_le_mul_of_nonneg_right hP1 (by positivity)
    have h3 : P + 64 * (s : ℝ) * Ls ≤ P + P * (64 * (s : ℝ) * Ls) := by
      linarith [h2]
    calc B 0 + (j0 : ℝ) * (10 + 10 * (2 * (s : ℝ)) + (s : ℝ))
        ≤ P + 64 * (s : ℝ) * Ls := h1
      _ ≤ P + P * (64 * (s : ℝ) * Ls) := h3
      _ = P * (1 + 64 * (s : ℝ) * Ls) := by ring
  have hpowA : 1 + 64 * (s : ℝ) * Ls ≤ (2 : ℝ) ^ (16 * Ls ^ 2) := by
    have := one_add_64_mul_le_rpow hs_real (L := Ls) hLsdef (by simpa [Ls] using hlog1)
    simpa using this
  have hsum_le2 : B 0 + (j0 : ℝ) * (10 + 10 * (2 * (s : ℝ)) + (s : ℝ)) ≤
      P * (2 : ℝ) ^ (16 * Ls ^ 2) := by
    calc B 0 + (j0 : ℝ) * (10 + 10 * (2 * (s : ℝ)) + (s : ℝ))
        ≤ P * (1 + 64 * (s : ℝ) * Ls) := hsum_le
      _ ≤ P * ((2 : ℝ) ^ (16 * Ls ^ 2)) :=
          mul_le_mul_of_nonneg_left hpowA (by linarith)
  have hLs_le_sq : Ls ≤ Ls ^ 2 := by
    have hprod : 0 ≤ Ls * (Ls - 1) :=
      mul_nonneg (by linarith [show 1 ≤ Ls by simpa [Ls] using hlog1])
        (by linarith [show 1 ≤ Ls by simpa [Ls] using hlog1])
    nlinarith
  have hpow11 : (1 + (10 : ℝ)) ^ j0 ≤ (2 : ℝ) ^ (8 * Ls ^ 2) := by
    have hbase : (1 + (10 : ℝ)) ^ j0 ≤ (11 : ℝ) ^ j0 := by norm_num
    have hpow_le : (11 : ℝ) ^ j0 ≤ (11 : ℝ) ^ (2 * Ls) := by
      rw [show (11 : ℝ) ^ j0 = (11 : ℝ) ^ ((j0 : ℕ) : ℝ) by
        rw [Real.rpow_natCast]]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 11) hj0_le
    have h16 : (11 : ℝ) ^ (2 * Ls) ≤ (16 : ℝ) ^ (2 * Ls) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num : (11 : ℝ) ≤ 16) (by positivity)
    have h16eq : (16 : ℝ) ^ (2 * Ls) = (2 : ℝ) ^ (8 * Ls) := by
      have h16pow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [h16pow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have h8 : (2 : ℝ) ^ (8 * Ls) ≤ (2 : ℝ) ^ (8 * Ls ^ 2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith
    calc (1 + (10 : ℝ)) ^ j0 ≤ 11 ^ j0 := hbase
      _ ≤ 11 ^ (2 * Ls) := hpow_le
      _ ≤ 16 ^ (2 * Ls) := h16
      _ = 2 ^ (8 * Ls) := h16eq
      _ ≤ 2 ^ (8 * Ls ^ 2) := h8
  have hprod_le : (B 0 + (j0 : ℝ) * (10 + 10 * (2 * (s : ℝ)) + (s : ℝ))) *
        (1 + 10) ^ j0 ≤
      (P * (2 : ℝ) ^ (16 * Ls ^ 2)) * ((2 : ℝ) ^ (8 * Ls ^ 2)) :=
    mul_le_mul hsum_le2 hpow11 (by positivity) (by positivity)
  calc B j0 ≤ (B 0 + (j0 : ℝ) * (10 + 10 * (2 * (s : ℝ)) + (s : ℝ))) *
        (1 + 10) ^ j0 := by simpa using hAt
    _ ≤ (P * (2 : ℝ) ^ (16 * Ls ^ 2)) * ((2 : ℝ) ^ (8 * Ls ^ 2)) := hprod_le
    _ = P * ((2 : ℝ) ^ (16 * Ls ^ 2) * (2 : ℝ) ^ (8 * Ls ^ 2)) := by ring
    _ = P * ((2 : ℝ) ^ (16 * Ls ^ 2 + 8 * Ls ^ 2)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ = (2 : ℝ) ^ (24 * Ls ^ 2) * P := by
        rw [show 16 * Ls ^ 2 + 8 * Ls ^ 2 = 24 * Ls ^ 2 by ring, mul_comm]

/-! ## Prompt-form wrappers with `Real.logb 2` and `B_{j+1}` -/

/-- Prompt-form recurrence step with `Real.logb 2 (Mj ...)` directly. -/
theorem multiLevel_step_of_tight_phase_logb
    {R ρ r1 M A B guard φ : ℝ} {s j : ℕ} {cMin u0 : ℝ}
    (hs : 0 < s) (hcMin : 0 < cMin) (hu0 : 0 < u0)
    (hK : 0 ≤ TightRayPhase.tightConst R ρ r1)
    (hB : 0 ≤ B) (hguard : 0 ≤ guard)
    (hphase : φ ≤ 2 * TightRayPhase.tightConst R ρ r1 * Real.log (M / A))
    (hlog : Real.log (M / A) ≤ (B + Real.logb 2 (Mj s j cMin u0)) * Real.log 2) :
    φ ≤ CPhi (TightRayPhase.tightConst R ρ r1) * (B + 1) +
        DPhi (TightRayPhase.tightConst R ρ r1) * Real.logb 2 (Mj s j cMin u0) + guard := by
  have hlog' : Real.log (M / A) ≤ (B + log2Mj s j cMin u0) * Real.log 2 := by
    simpa [log2Mj_eq_logb] using hlog
  have h := multiLevel_step_of_tight_phase (R := R) (ρ := ρ) (r1 := r1)
    (M := M) (A := A) (B := B) (guard := guard) (φ := φ)
    (s := s) (j := j) (cMin := cMin) (u0 := u0)
    hs hcMin hu0 hK hB hguard hphase hlog'
  simpa [log2Mj_eq_logb] using h

/-- The exact `B_{j+1}`-dependent truncation degree of the prompt:
    `⌈(B_{j+1} + 2 log₂ M_j(0.45) + 4) / log₂(3/2)⌉`. -/
def Dtaylor (s j : ℕ) (cMin : ℝ) (B : ℕ → ℝ) : ℕ :=
  Nat.ceil ((B (j + 1) + 2 * Real.logb 2 (Mj s j cMin (0.45 : ℝ)) + 4) /
    Real.logb 2 ((3 : ℝ) / 2))

lemma Dtaylor_eq_taylorDegreeMj (s j : ℕ) (cMin : ℝ) (B : ℕ → ℝ) :
    Dtaylor s j cMin B = taylorDegreeMj s j cMin (B (j + 1)) := rfl

/-- Cauchy--Taylor tail bound for the prompt-form `Dtaylor`. -/
theorem cauchy_taylor_tail_Dtaylor {s j : ℕ} {cMin : ℝ} {B : ℕ → ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ Mj s j cMin (0.45 : ℝ))
    {w : ℂ} (hw : ‖w‖ ≤ (2 : ℝ) / 3) :
    ‖g w - ∑ k ∈ Finset.range (Dtaylor s j cMin B), taylorCoeff g k * w ^ k‖ ≤
      3 * Mj s j cMin (0.45 : ℝ) * ((2 : ℝ) / 3) ^ (Dtaylor s j cMin B) := by
  simpa [Dtaylor_eq_taylorDegreeMj] using
    cauchy_taylor_tail_Mj (s := s) (j := j) (cMin := cMin)
      (Bnext := B (j + 1)) hg hg_le hw

/-- The asymptotic bound with the concrete constants `c₁ = 24`, `c₂ = 0`. -/
theorem multiLevel_recurrence_asymptotic_constants {C D guard L B : ℕ → ℝ}
    {s : ℕ} {P : ℝ} {j0 : ℕ}
    (hrec : MultiLevelRecurrence C D guard L B)
    (hs : 2 ≤ s) (hP1 : 1 ≤ P)
    (hB0 : 0 ≤ B 0) (hB0_le : B 0 ≤ P)
    (hC_nonneg : ∀ j, 0 ≤ C j) (hD_nonneg : ∀ j, 0 ≤ D j)
    (hL_nonneg : ∀ j, 0 ≤ L j) (hguard_nonneg : ∀ j, 0 ≤ guard j)
    (hC_le : ∀ j, C j ≤ 10) (hD_le : ∀ j, D j ≤ 10)
    (hL_le : ∀ j, L j ≤ 2 * (s : ℝ)) (hguard_le : ∀ j, guard j ≤ (s : ℝ))
    (hj0 : (j0 : ℝ) ≤ 2 * log2 (s : ℝ)) :
    ∃ c1 c2 : ℝ, c1 = 24 ∧ c2 = 0 ∧
      B j0 ≤ (2 : ℝ) ^ (c1 * (log2 (s : ℝ)) ^ 2 + c2) * P := by
  exact ⟨24, 0, rfl, rfl, by
    simpa using multiLevel_recurrence_asymptotic hrec hs hP1 hB0 hB0_le
      hC_nonneg hD_nonneg hL_nonneg hguard_nonneg hC_le hD_le hL_le hguard_le hj0⟩

/-! ## P11 surgical additions -/

private lemma mul_logb_le_rpow {Ls : ℝ} (hLs : 1 ≤ Ls) :
    (2 : ℝ) ^ Ls * Ls * (Ls + 1) ≤ (2 : ℝ) ^ (6 * Ls ^ 2) := by
  have hLspos : 0 < Ls := by linarith
  have h1 : (2 : ℝ) ^ Ls * Ls * (Ls + 1) ≤ (2 : ℝ) ^ Ls * (2 * Ls ^ 2) := by
    have h2 : Ls * (Ls + 1) ≤ 2 * Ls ^ 2 := by nlinarith [hLspos]
    calc (2 : ℝ) ^ Ls * Ls * (Ls + 1)
        = (2 : ℝ) ^ Ls * (Ls * (Ls + 1)) := by ring
      _ ≤ (2 : ℝ) ^ Ls * (2 * Ls ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have h2 : (2 : ℝ) ^ Ls * (2 * Ls ^ 2) ≤ 2 * Ls * (2 : ℝ) ^ (3 * Ls) := by
    have hLs2le : Ls ^ 2 ≤ Ls * (2 : ℝ) ^ (2 * Ls) := by
      have h := le_rpow_two_two_mul (L := Ls) hLs
      nlinarith [hLspos, h]
    calc (2 : ℝ) ^ Ls * (2 * Ls ^ 2)
        ≤ (2 : ℝ) ^ Ls * (2 * (Ls * (2 : ℝ) ^ (2 * Ls))) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Ls * ((2 : ℝ) ^ Ls * (2 : ℝ) ^ (2 * Ls)) := by ring
      _ = 2 * Ls * (2 : ℝ) ^ (3 * Ls) := by
          have hpow : (2 : ℝ) ^ Ls * (2 : ℝ) ^ (2 * Ls) = (2 : ℝ) ^ (3 * Ls) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
            ring
          rw [hpow]
  have h3 : 2 * Ls ≤ (2 : ℝ) ^ (2 * Ls + 1) := by
    have h := le_rpow_two_two_mul (L := Ls) hLs
    calc 2 * Ls ≤ 2 * (2 : ℝ) ^ (2 * Ls) := by linarith
      _ = (2 : ℝ) ^ (2 * Ls + 1) := by
          rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
          ring
  have h4 : 2 * Ls * (2 : ℝ) ^ (3 * Ls) ≤ (2 : ℝ) ^ (5 * Ls + 1) := by
    calc 2 * Ls * (2 : ℝ) ^ (3 * Ls)
        ≤ (2 : ℝ) ^ (2 * Ls + 1) * (2 : ℝ) ^ (3 * Ls) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (2 : ℝ) ^ (5 * Ls + 1) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
  have h5 : (2 : ℝ) ^ (5 * Ls + 1) ≤ (2 : ℝ) ^ (6 * Ls ^ 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hprod : 0 ≤ (Ls - 1) * (6 * Ls + 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  exact h1.trans (h2.trans (h4.trans h5))

/-- General fixed-geometry asymptotic bound with arbitrary schedule constants
    `Cmax, Dmax, cL, cG, cj`: if `C_j ≤ Cmax`, `D_j ≤ Dmax`,
    `L_j ≤ cL * s * (log₂ s + 1)` (the shape produced by `logb2_Mj_le`),
    `guard_j ≤ cG * s`, and `j₀ ≤ cj * log₂ s`, then
    `B_{j₀} ≤ 2^{c₁ (log₂ s)² + c₂} * P` with
    `c₁ = cj * log₂(1 + Cmax) + 7` and `c₂ = 2 * cj * (Cmax + Dmax * cL + cG)`. -/
theorem multiLevel_recurrence_asymptotic_general {C D guard L B : ℕ → ℝ}
    {s : ℕ} {P : ℝ} {j0 : ℕ} {Cmax Dmax cL cG cj : ℝ}
    (hrec : MultiLevelRecurrence C D guard L B)
    (hs : 2 ≤ s) (hP1 : 1 ≤ P)
    (hB0 : 0 ≤ B 0) (hB0_le : B 0 ≤ P)
    (hC_nonneg : ∀ j, 0 ≤ C j) (hD_nonneg : ∀ j, 0 ≤ D j)
    (hL_nonneg : ∀ j, 0 ≤ L j) (hguard_nonneg : ∀ j, 0 ≤ guard j)
    (hCmax1 : 1 ≤ Cmax) (hDmax0 : 0 ≤ Dmax)
    (hcL0 : 0 ≤ cL) (hcG0 : 0 ≤ cG) (hcj0 : 0 ≤ cj)
    (hC_le : ∀ j, C j ≤ Cmax) (hD_le : ∀ j, D j ≤ Dmax)
    (hL_le : ∀ j, L j ≤ cL * (s : ℝ) * (Real.logb 2 (s : ℝ) + 1))
    (hguard_le : ∀ j, guard j ≤ cG * (s : ℝ))
    (hj0 : (j0 : ℝ) ≤ cj * Real.logb 2 (s : ℝ)) :
    B j0 ≤
      (2 : ℝ) ^ ((cj * Real.logb 2 (1 + Cmax) + 7) * (Real.logb 2 (s : ℝ)) ^ 2 +
        2 * cj * (Cmax + Dmax * cL + cG)) * P := by
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by linarith
  have hLs1 : 1 ≤ Real.logb 2 (s : ℝ) := by
    have h := one_le_log2_of_two_le hs
    rwa [log2_eq_logb] at h
  set Ls : ℝ := Real.logb 2 (s : ℝ) with hLsdef
  set K : ℝ := Cmax + Dmax * cL + cG with hKdef
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    nlinarith only [hCmax1, mul_nonneg hDmax0 hcL0, hcG0]
  have hK_nn : 0 ≤ K := by linarith
  set M : ℝ := cj * K with hMdef
  have hM_nn : 0 ≤ M := mul_nonneg hcj0 hK_nn
  set Lmax : ℝ := cL * (s : ℝ) * (Ls + 1) with hLmaxdef
  set Gmax : ℝ := cG * (s : ℝ) with hGmaxdef
  have hLmax_nn : 0 ≤ Lmax := by
    rw [hLmaxdef]
    exact mul_nonneg (mul_nonneg hcL0 hs_nn) (by linarith)
  have hGmax_nn : 0 ≤ Gmax := mul_nonneg hcG0 hs_nn
  have hCmax_nn : 0 ≤ Cmax := by linarith
  have hunroll := multiLevel_recurrence_unrolling (C := C) (D := D) (guard := guard)
    (L := L) (B := B) (Cmax := Cmax) (Dmax := Dmax) (Lmax := Lmax) (Gmax := Gmax)
    hrec hB0 hC_nonneg hD_nonneg hL_nonneg hguard_nonneg
    hC_le hD_le (fun j => by rw [hLmaxdef, hLsdef]; exact hL_le j)
    (fun j => by rw [hGmaxdef]; exact hguard_le j)
    hCmax_nn hDmax0 hLmax_nn hGmax_nn
  have hAt := hunroll j0
  have hA_nn : 0 ≤ Cmax + Dmax * Lmax + Gmax := by
    have h : 0 ≤ Dmax * Lmax := mul_nonneg hDmax0 hLmax_nn
    linarith
  have hA_le : Cmax + Dmax * Lmax + Gmax ≤ K * (s : ℝ) * (Ls + 1) := by
    have hCbound : Cmax ≤ Cmax * ((s : ℝ) * (Ls + 1)) := by
      have h1 : (1 : ℝ) ≤ (s : ℝ) * (Ls + 1) := by nlinarith only [hs_real, hLs1]
      calc Cmax = Cmax * 1 := (mul_one Cmax).symm
        _ ≤ Cmax * ((s : ℝ) * (Ls + 1)) := mul_le_mul_of_nonneg_left h1 hCmax_nn
    have hGbound : Gmax ≤ cG * (s : ℝ) * (Ls + 1) := by
      rw [hGmaxdef]
      have h1 : (1 : ℝ) ≤ Ls + 1 := by linarith
      calc cG * (s : ℝ) = cG * (s : ℝ) * 1 := (mul_one _).symm
        _ ≤ cG * (s : ℝ) * (Ls + 1) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hcG0 hs_nn)
    have hDL : Dmax * Lmax = Dmax * cL * (s : ℝ) * (Ls + 1) := by
      rw [hLmaxdef]; ring
    have hExp : K * (s : ℝ) * (Ls + 1) =
        Cmax * ((s : ℝ) * (Ls + 1)) + Dmax * cL * (s : ℝ) * (Ls + 1) +
          cG * (s : ℝ) * (Ls + 1) := by
      rw [hKdef]; ring
    linarith only [hCbound, hGbound, hDL, hExp]
  have hj0A : (j0 : ℝ) * (Cmax + Dmax * Lmax + Gmax) ≤
      M * ((s : ℝ) * Ls * (Ls + 1)) := by
    have h1 : (j0 : ℝ) * (Cmax + Dmax * Lmax + Gmax) ≤
        (cj * Ls) * (Cmax + Dmax * Lmax + Gmax) :=
      mul_le_mul_of_nonneg_right hj0 hA_nn
    have h2 : (cj * Ls) * (Cmax + Dmax * Lmax + Gmax) ≤
        (cj * Ls) * (K * (s : ℝ) * (Ls + 1)) :=
      mul_le_mul_of_nonneg_left hA_le (mul_nonneg hcj0 (by linarith))
    have h3 : (cj * Ls) * (K * (s : ℝ) * (Ls + 1)) =
        M * ((s : ℝ) * Ls * (Ls + 1)) := by
      rw [hMdef]; ring
    linarith only [h1, h2, h3]
  have hX_nn : 0 ≤ (s : ℝ) * Ls * (Ls + 1) :=
    mul_nonneg (mul_nonneg hs_nn (by linarith)) (by linarith)
  have hBX_le : B 0 + (j0 : ℝ) * (Cmax + Dmax * Lmax + Gmax) ≤
      P + M * ((s : ℝ) * Ls * (Ls + 1)) := by
    linarith only [hB0_le, hj0A]
  have hPstep : P + M * ((s : ℝ) * Ls * (Ls + 1)) ≤
      P * (1 + M * ((s : ℝ) * Ls * (Ls + 1))) := by
    have hMX_nn : 0 ≤ M * ((s : ℝ) * Ls * (Ls + 1)) := mul_nonneg hM_nn hX_nn
    nlinarith only [hP1, hMX_nn]
  have hX_le : (s : ℝ) * Ls * (Ls + 1) ≤ (2 : ℝ) ^ (6 * Ls ^ 2) := by
    have hs_eq : (s : ℝ) = (2 : ℝ) ^ Ls := by
      rw [hLsdef]
      exact (Real.rpow_logb (b := 2) (by norm_num) (by norm_num)
        (by linarith only [hs_real] : (0 : ℝ) < (s : ℝ))).symm
    rw [hs_eq]
    exact mul_logb_le_rpow hLs1
  have h1X_le : 1 + (s : ℝ) * Ls * (Ls + 1) ≤ (2 : ℝ) ^ (7 * Ls ^ 2) := by
    have hX1 : (1 : ℝ) ≤ (s : ℝ) * Ls * (Ls + 1) := by
      have h1 : (2 : ℝ) ≤ (s : ℝ) * Ls := by
        calc (2 : ℝ) = 2 * 1 := by norm_num
          _ ≤ (s : ℝ) * Ls := mul_le_mul hs_real hLs1 (by norm_num) hs_nn
      have h2 : (2 : ℝ) ≤ Ls + 1 := by linarith only [hLs1]
      calc (1 : ℝ) ≤ 2 * 2 := by norm_num
        _ ≤ ((s : ℝ) * Ls) * (Ls + 1) :=
            mul_le_mul h1 h2 (by norm_num) (mul_nonneg hs_nn (by linarith only [hLs1]))
        _ = (s : ℝ) * Ls * (Ls + 1) := by ring
    have h2 : 1 + (s : ℝ) * Ls * (Ls + 1) ≤ 2 * ((s : ℝ) * Ls * (Ls + 1)) := by
      linarith only [hX1]
    have h3 : 2 * ((s : ℝ) * Ls * (Ls + 1)) ≤ 2 * (2 : ℝ) ^ (6 * Ls ^ 2) :=
      mul_le_mul_of_nonneg_left hX_le (by norm_num)
    have h4 : 2 * (2 : ℝ) ^ (6 * Ls ^ 2) ≤ (2 : ℝ) ^ (7 * Ls ^ 2) := by
      have hLs2 : 1 ≤ Ls ^ 2 := by nlinarith only [hLs1]
      calc 2 * (2 : ℝ) ^ (6 * Ls ^ 2)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (6 * Ls ^ 2) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + 6 * Ls ^ 2) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (2 : ℝ) ^ (7 * Ls ^ 2) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            nlinarith only [hLs2]
    linarith only [h2, h3, h4]
  have h1M_le : 1 + M ≤ (2 : ℝ) ^ (2 * M) := by
    have h1 : M + 1 ≤ Real.exp M := Real.add_one_le_exp M
    have h2 : Real.exp M ≤ (4 : ℝ) ^ M := by
      rw [← Real.exp_one_rpow]
      exact Real.rpow_le_rpow (Real.exp_pos 1).le
        (by linarith only [Real.exp_one_lt_three]) hM_nn
    have h3 : (4 : ℝ) ^ M = (2 : ℝ) ^ (2 * M) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; norm_num
      rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [h1, h2, h3]
  have hMX_bound : 1 + M * ((s : ℝ) * Ls * (Ls + 1)) ≤
      (2 : ℝ) ^ (7 * Ls ^ 2 + 2 * M) := by
    have hprod : 1 + M * ((s : ℝ) * Ls * (Ls + 1)) ≤
        (1 + M) * (1 + (s : ℝ) * Ls * (Ls + 1)) := by
      nlinarith only [hM_nn, hX_nn]
    have hprod2 : (1 + M) * (1 + (s : ℝ) * Ls * (Ls + 1)) ≤
        (2 : ℝ) ^ (2 * M) * (2 : ℝ) ^ (7 * Ls ^ 2) :=
      mul_le_mul h1M_le h1X_le (by positivity) (by positivity)
    have hprod3 : (2 : ℝ) ^ (2 * M) * (2 : ℝ) ^ (7 * Ls ^ 2) =
        (2 : ℝ) ^ (7 * Ls ^ 2 + 2 * M) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    linarith only [hprod, hprod2, hprod3]
  have hsum_le : B 0 + (j0 : ℝ) * (Cmax + Dmax * Lmax + Gmax) ≤
      P * (2 : ℝ) ^ (7 * Ls ^ 2 + 2 * M) := by
    have h2 : P * (1 + M * ((s : ℝ) * Ls * (Ls + 1))) ≤
        P * (2 : ℝ) ^ (7 * Ls ^ 2 + 2 * M) :=
      mul_le_mul_of_nonneg_left hMX_bound (by linarith only [hP1])
    linarith only [hBX_le, hPstep, h2]
  have hp_eq : (1 + Cmax) ^ j0 =
      (2 : ℝ) ^ (Real.logb 2 (1 + Cmax) * (j0 : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (b := 2) (by norm_num) (by norm_num)
        (by linarith only [hCmax1] : (0 : ℝ) < 1 + Cmax)]
  have hb1 : 1 ≤ Real.logb 2 (1 + Cmax) := by
    have h2le : (2 : ℝ) ≤ 1 + Cmax := by linarith only [hCmax1]
    have h := Real.logb_le_logb_of_le (b := 2) one_lt_two (x := 2) (y := 1 + Cmax)
      (by norm_num) h2le
    rwa [Real.logb_self_eq_one one_lt_two] at h
  have hp_le : (1 + Cmax) ^ j0 ≤
      (2 : ℝ) ^ (Real.logb 2 (1 + Cmax) * cj * Ls ^ 2) := by
    rw [hp_eq]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hstep1 : Real.logb 2 (1 + Cmax) * (j0 : ℝ) ≤
        Real.logb 2 (1 + Cmax) * (cj * Ls) :=
      mul_le_mul_of_nonneg_left hj0 (by linarith only [hb1])
    have hstep2 : Real.logb 2 (1 + Cmax) * (cj * Ls) ≤
        Real.logb 2 (1 + Cmax) * (cj * Ls ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith only [hb1])
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hLs1] : Ls ≤ Ls ^ 2) hcj0
    have hEq : Real.logb 2 (1 + Cmax) * cj * Ls ^ 2 =
        Real.logb 2 (1 + Cmax) * (cj * Ls ^ 2) := by ring
    linarith only [hstep1, hstep2, hEq]
  have hprod_le : (B 0 + (j0 : ℝ) * (Cmax + Dmax * Lmax + Gmax)) * (1 + Cmax) ^ j0 ≤
      (P * (2 : ℝ) ^ (7 * Ls ^ 2 + 2 * M)) *
        (2 : ℝ) ^ (Real.logb 2 (1 + Cmax) * cj * Ls ^ 2) :=
    mul_le_mul hsum_le hp_le (by positivity) (by positivity)
  have hfinal : (P * (2 : ℝ) ^ (7 * Ls ^ 2 + 2 * M)) *
        (2 : ℝ) ^ (Real.logb 2 (1 + Cmax) * cj * Ls ^ 2) =
      (2 : ℝ) ^ ((cj * Real.logb 2 (1 + Cmax) + 7) * Ls ^ 2 +
        2 * cj * (Cmax + Dmax * cL + cG)) * P := by
    calc (P * (2 : ℝ) ^ (7 * Ls ^ 2 + 2 * M)) *
          (2 : ℝ) ^ (Real.logb 2 (1 + Cmax) * cj * Ls ^ 2)
        = P * ((2 : ℝ) ^ (7 * Ls ^ 2 + 2 * M) *
            (2 : ℝ) ^ (Real.logb 2 (1 + Cmax) * cj * Ls ^ 2)) := by ring
      _ = P * (2 : ℝ) ^ ((7 * Ls ^ 2 + 2 * M) +
            Real.logb 2 (1 + Cmax) * cj * Ls ^ 2) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (2 : ℝ) ^ ((cj * Real.logb 2 (1 + Cmax) + 7) * Ls ^ 2 +
            2 * cj * (Cmax + Dmax * cL + cG)) * P := by
          rw [hMdef, hKdef]
          have hexp : 7 * Ls ^ 2 + 2 * (cj * (Cmax + Dmax * cL + cG)) +
                Real.logb 2 (1 + Cmax) * cj * Ls ^ 2 =
              (cj * Real.logb 2 (1 + Cmax) + 7) * Ls ^ 2 +
                2 * cj * (Cmax + Dmax * cL + cG) := by ring
          rw [hexp]
          ring
  calc B j0 ≤ (B 0 + (j0 : ℝ) * (Cmax + Dmax * Lmax + Gmax)) * (1 + Cmax) ^ j0 := hAt
    _ ≤ (P * (2 : ℝ) ^ (7 * Ls ^ 2 + 2 * M)) *
        (2 : ℝ) ^ (Real.logb 2 (1 + Cmax) * cj * Ls ^ 2) := hprod_le
    _ = (2 : ℝ) ^ ((cj * Real.logb 2 (1 + Cmax) + 7) * Ls ^ 2 +
        2 * cj * (Cmax + Dmax * cL + cG)) * P := hfinal

/-- `Dtaylor`-form of `cauchy_taylor_tail_le_rpow_two`: the Cauchy--Taylor tail at
    truncation degree `Dtaylor s j cMin B` is at most `2 ^ (-(B (j + 1)))`. -/
theorem cauchy_taylor_tail_Dtaylor_le_rpow_two {s j : ℕ} {cMin : ℝ} {B : ℕ → ℝ}
    {g : ℂ → ℂ} (hs : 0 < s) (hcMin : 0 < cMin)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ Mj s j cMin (45 / 100 : ℝ))
    (hB0 : 0 ≤ B (j + 1)) {w : ℂ} (hw : ‖w‖ ≤ (2 : ℝ) / 3) :
    ‖g w - ∑ k ∈ Finset.range (Dtaylor s j cMin B), taylorCoeff g k * w ^ k‖ ≤
      (2 : ℝ) ^ (-(B (j + 1))) := by
  have hM1 : (1 : ℝ) ≤ Mj s j cMin (45 / 100 : ℝ) :=
    Mj_ge_one hs hcMin (by norm_num)
  have h045 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
  simpa [Dtaylor_eq_taylorDegreeMj, taylorDegreeMj, taylorDegree, h045] using
    cauchy_taylor_tail_le_rpow_two (B := B (j + 1))
      (M := Mj s j cMin (45 / 100 : ℝ)) hg hg_le hM1 hB0 hw

/-- End-to-end `fStep` single-level wrapper: composing the uniform half-plane bound
    `norm_fStep_le_besselMajorant` with the squared tight ray-phase estimate
    `tight_ray_phase_sq_via_mobius` and the recurrence step
    `multiLevel_step_of_tight_phase_logb` directly on `fStep Y X a b j`. -/
theorem fStep_multiLevel_step {s : ℕ} (hs : 0 < s)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    (X : Matrix (Fin s) (Fin s) ℝ) (a b : Fin s → ℝ) (j : ℕ)
    {cMin u0 : ℝ} (hcMin : 0 < cMin) (hu0 : 0 < u0)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → cMin ≤ quadFormR Y (fun i => (n i : ℝ)))
    {xEnd A R ρ r1 θ B guard : ℝ} {L2 : ℂ → ℂ}
    (hx : u0 < xEnd) (hA : 0 < A)
    (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1)
    (hf_xEnd : A ≤ ‖fStep Y X a b j (xEnd : ℂ)‖)
    (hr1R : R < r1) (hr1ρ : r1 < ρ)
    (hr1_avoid : ∀ w ∈ closedBall (0 : ℂ) ρ,
      fStep Y X a b j (mobiusZ xEnd u0 w) = 0 → ‖w‖ ≠ r1)
    (hray_ne : ∀ t ∈ Icc (0 : ℝ) R,
      fStep Y X a b j (mobiusZ xEnd u0 (TightRayPhase.rayPt θ t)) ≠ 0)
    (hL2exp : ∀ t ∈ Icc 0 R,
      Complex.exp (L2 (TightRayPhase.rayPt θ t)) =
        (fStep Y X a b j (mobiusZ xEnd u0 (TightRayPhase.rayPt θ t))) ^ 2)
    (hL2cont : ContinuousOn (fun t : ℝ => L2 (TightRayPhase.rayPt θ t)) (Icc 0 R))
    (hB : 0 ≤ B) (hguard : 0 ≤ guard)
    (hlog : Real.log (Mj s j cMin u0 / A) ≤
      (B + Real.logb 2 (Mj s j cMin u0)) * Real.log 2) :
    ∀ t ∈ Icc (0 : ℝ) R,
      |(L2 (TightRayPhase.rayPt θ t) - L2 (TightRayPhase.rayPt θ 0)).im| ≤
        CPhi (TightRayPhase.tightConst R ρ r1) * (B + 1) +
          DPhi (TightRayPhase.tightConst R ρ r1) * Real.logb 2 (Mj s j cMin u0) + guard := by
  have hM : 0 < Mj s j cMin u0 := Mj_pos hs hcMin hu0
  have hf_an : AnalyticOnNhd ℂ (fStep Y X a b j) {z : ℂ | u0 < z.re} := by
    have hopen : IsOpen {z : ℂ | u0 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hdiff : DifferentiableOn ℂ (fStep Y X a b j) {z : ℂ | u0 < z.re} :=
      (differentiableOn_fStep hY X a b j).mono (fun z hz => lt_trans hu0 hz)
    exact (Complex.analyticOnNhd_iff_differentiableOn hopen).2 hdiff
  have hf_le : ∀ z ∈ {z : ℂ | u0 < z.re}, ‖fStep Y X a b j z‖ ≤ Mj s j cMin u0 :=
    fun z hz => norm_fStep_le_besselMajorant hs hY X a b j hcMin hu0 hmin hz.le
  have hphase := tight_ray_phase_sq_via_mobius (f := fStep Y X a b j) (L2 := L2)
    hx hM hA hR0 hRρ hρ1 hf_an hf_le hf_xEnd hr1R hr1ρ hr1_avoid hray_ne hL2exp hL2cont
  have hK : 0 ≤ TightRayPhase.tightConst R ρ r1 :=
    (tightConst_pos hR0 hRρ hρ1 hr1R hr1ρ).le
  have hstep := multiLevel_step_of_tight_phase_logb
    (R := R) (ρ := ρ) (r1 := r1) (M := Mj s j cMin u0) (A := A)
    (B := B) (guard := guard)
    (φ := 2 * TightRayPhase.tightConst R ρ r1 * Real.log (Mj s j cMin u0 / A))
    (s := s) (j := j) (cMin := cMin) (u0 := u0)
    hs hcMin hu0 hK hB hguard le_rfl hlog
  exact fun t ht => (hphase t ht).trans hstep

/-- Concrete witness for the `logb2_Mj_le`-shaped hypothesis of
    `multiLevel_recurrence_asymptotic_general`: whenever
    `2 ≤ exp 1 * π * u0 * cMin`, the uniform level bound satisfies
    `log₂ M_j ≤ (2 + log₂ 3) * s * (log₂ s + 1)` for every level `j`. -/
private lemma logb2_Mj_le_linear_of_geometry {s j : ℕ} (hs : 2 ≤ s) {cMin u0 : ℝ}
    (hcMin : 0 < cMin) (hu0 : 0 < u0)
    (hgeom : (2 : ℝ) ≤ Real.exp 1 * Real.pi * u0 * cMin) :
    Real.logb 2 (Mj s j cMin u0) ≤
      (2 + Real.logb 2 3) * (s : ℝ) * (Real.logb 2 (s : ℝ) + 1) := by
  have hs0 : 0 < s := by omega
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by linarith
  have hLs1 : 1 ≤ Real.logb 2 (s : ℝ) := by
    have h := one_le_log2_of_two_le hs
    rwa [log2_eq_logb] at h
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb_nn : 0 ≤ Real.logb 2 3 := Real.logb_nonneg one_lt_two (by norm_num)
  set α : ℝ := Real.pi * u0 * (2 : ℝ) ^ j * cMin with hαdef
  have hαpos : 0 < α := by
    rw [hαdef]; positivity
  have hEα_ge : (2 : ℝ) ≤ Real.exp 1 * α := by
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hnn : 0 ≤ Real.pi * u0 * cMin := by positivity
    have hmul : Real.pi * u0 * cMin ≤ α := by
      rw [hαdef]
      nlinarith only [h2j, hnn]
    calc (2 : ℝ) ≤ Real.exp 1 * Real.pi * u0 * cMin := hgeom
      _ = Real.exp 1 * (Real.pi * u0 * cMin) := by ring
      _ ≤ Real.exp 1 * α := mul_le_mul_of_nonneg_left hmul (Real.exp_pos 1).le
  have hq_le : (s : ℝ) / (Real.exp 1 * α) ≤ (s : ℝ) / 2 :=
    div_le_div_of_nonneg_left hs_nn (by norm_num : (0 : ℝ) < 2) hEα_ge
  have hq_nn : 0 ≤ (s : ℝ) / (Real.exp 1 * α) :=
    div_nonneg hs_nn (le_of_lt (mul_pos (Real.exp_pos 1) hαpos))
  have hqpow : ((s : ℝ) / (Real.exp 1 * α)) ^ ((s : ℝ) / 2) ≤
      (s : ℝ) ^ ((s : ℝ) / 2) := by
    refine Real.rpow_le_rpow hq_nn ?_ (by positivity)
    have hsdiv2 : (s : ℝ) / 2 ≤ (s : ℝ) := by linarith only [hs_nn]
    exact hq_le.trans hsdiv2
  have h3eq : (3 : ℝ) ^ s = (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 3) := by
    rw [← Real.rpow_natCast (3 : ℝ) s]
    calc (3 : ℝ) ^ (s : ℝ) = ((2 : ℝ) ^ Real.logb 2 3) ^ (s : ℝ) := by
          rw [Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (by norm_num)]
      _ = (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 3) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            mul_comm (Real.logb 2 3) (s : ℝ)]
  have hs_pow_eq : (s : ℝ) ^ ((s : ℝ) / 2) =
      (2 : ℝ) ^ (Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) := by
    have hspos : (0 : ℝ) < (s : ℝ) := by linarith only [hs_real]
    calc (s : ℝ) ^ ((s : ℝ) / 2) =
          ((2 : ℝ) ^ Real.logb 2 (s : ℝ)) ^ ((s : ℝ) / 2) := by
          rw [Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hspos]
      _ = (2 : ℝ) ^ (Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  set X : ℝ := 2 * (3 : ℝ) ^ s * (s : ℝ) ^ ((s : ℝ) / 2) with hXdef
  have hX_eq : X = (2 : ℝ) ^ (1 + (s : ℝ) * Real.logb 2 3 +
      Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) := by
    rw [hXdef, h3eq, hs_pow_eq]
    have h1 : (2 : ℝ) ^ (1 + (s : ℝ) * Real.logb 2 3) =
        (2 : ℝ) * (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 3) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) (1 : ℝ)
          ((s : ℝ) * Real.logb 2 3), Real.rpow_one]
    have h2 : (2 : ℝ) ^ (1 + (s : ℝ) * Real.logb 2 3 +
          Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) =
        (2 : ℝ) ^ (1 + (s : ℝ) * Real.logb 2 3) *
          (2 : ℝ) ^ (Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [h2, h1]
  have hX1 : (1 : ℝ) ≤ X := by
    rw [hXdef]
    have h3s : (1 : ℝ) ≤ (3 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    have hsp : (1 : ℝ) ≤ (s : ℝ) ^ ((s : ℝ) / 2) :=
      Real.one_le_rpow (by linarith only [hs_real]) (by positivity)
    have h3sn : 0 ≤ (3 : ℝ) ^ s := by positivity
    have hprod : (1 : ℝ) ≤ (3 : ℝ) ^ s * (s : ℝ) ^ ((s : ℝ) / 2) := by
      have h := mul_le_mul h3s hsp (by norm_num) h3sn
      simpa using h
    nlinarith only [hprod]
  have hlog_bound :
      Real.log (1 + 2 * (3 : ℝ) ^ s *
          ((s : ℝ) / (Real.exp 1 * α)) ^ ((s : ℝ) / 2)) ≤
        (2 + (s : ℝ) * Real.logb 2 3 +
          Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) * Real.log 2 := by
    have hY_le_X : 2 * (3 : ℝ) ^ s * ((s : ℝ) / (Real.exp 1 * α)) ^ ((s : ℝ) / 2) ≤ X := by
      rw [hXdef]
      exact mul_le_mul_of_nonneg_left hqpow (by positivity)
    have hY_nn : 0 ≤ 2 * (3 : ℝ) ^ s * ((s : ℝ) / (Real.exp 1 * α)) ^ ((s : ℝ) / 2) := by
      positivity
    have h1Y_pos : 0 < 1 + 2 * (3 : ℝ) ^ s *
        ((s : ℝ) / (Real.exp 1 * α)) ^ ((s : ℝ) / 2) := by linarith only [hY_nn]
    have hstep1 : Real.log (1 + 2 * (3 : ℝ) ^ s *
          ((s : ℝ) / (Real.exp 1 * α)) ^ ((s : ℝ) / 2)) ≤ Real.log (2 * X) := by
      apply Real.log_le_log h1Y_pos
      have h1 : 1 + 2 * (3 : ℝ) ^ s * ((s : ℝ) / (Real.exp 1 * α)) ^ ((s : ℝ) / 2) ≤
          1 + X := by linarith only [hY_le_X]
      have h2 : 1 + X ≤ 2 * X := by linarith only [hX1]
      linarith only [h1, h2]
    have hlog2X : Real.log (2 * X) =
        (2 + (s : ℝ) * Real.logb 2 3 +
          Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) * Real.log 2 := by
      have hXpow_pos : 0 < (2 : ℝ) ^ (1 + (s : ℝ) * Real.logb 2 3 +
          Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      rw [hX_eq, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXpow_pos.ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      ring
    linarith only [hstep1, hlog2X]
  have hlogb_step : Real.logb 2 (Mj s j cMin u0) ≤
      (s : ℝ) + (2 + (s : ℝ) * Real.logb 2 3 +
        Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) := by
    have h := logb2_Mj_le (s := s) (j := j) hs0 hcMin hu0
    have hαeq : Real.pi * u0 * (2 : ℝ) ^ j * cMin = α := hαdef.symm
    rw [hαeq] at h
    have hdiv : Real.log (1 + 2 * (3 : ℝ) ^ s *
        ((s : ℝ) / (Real.exp 1 * α)) ^ ((s : ℝ) / 2)) / Real.log 2 ≤
        (2 + (s : ℝ) * Real.logb 2 3 +
          Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) := by
      rw [div_le_iff₀ hlog2pos]
      exact hlog_bound
    linarith only [h, hdiv]
  have hfinal : (s : ℝ) + (2 + (s : ℝ) * Real.logb 2 3 +
      Real.logb 2 (s : ℝ) * ((s : ℝ) / 2)) ≤
      (2 + Real.logb 2 3) * (s : ℝ) * (Real.logb 2 (s : ℝ) + 1) := by
    have hterm : 0 ≤ (3 / 2 + Real.logb 2 3) * (s : ℝ) * Real.logb 2 (s : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith only [hb_nn]) hs_nn)
        (by linarith only [hLs1])
    have hs2 : 0 ≤ (s : ℝ) - 2 := by linarith only [hs_real]
    nlinarith only [hterm, hs2]
  exact hlogb_step.trans hfinal
