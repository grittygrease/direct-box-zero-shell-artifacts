import Mathlib
import ConformalStripQuadrature.SinhContourQuadrature

open scoped BigOperators
open MeasureTheory Filter Topology Polynomial Complex

namespace ConformalStripQuadrature.Glue

open ConformalStripQuadrature.JacobiEllipticStrip
open ConformalStripQuadrature.SinhContourQuadrature

noncomputable section

private def Dfun (s θ : ℝ) : ℝ := 1 - (1 - s ^ 2) * Real.sin θ ^ 2

private lemma Dfun_pos {s θ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) : 0 < Dfun s θ := by
  unfold Dfun
  have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hcoef : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hle : (1 - s ^ 2) * Real.sin θ ^ 2 ≤ 1 - s ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hsin hcoef
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs0
  nlinarith

private lemma agmInt_one_eq (x : ℝ) :
    agmInt 1 x = ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (Dfun x θ))⁻¹ := by
  unfold agmInt
  congr 1
  funext θ
  have hsc := Real.sin_sq_add_cos_sq θ
  have hD : 1 ^ 2 * Real.cos θ ^ 2 + x ^ 2 * Real.sin θ ^ 2 = Dfun x θ := by
    unfold Dfun
    linear_combination hsc
  rw [hD]

private lemma hasDerivAt_agmInt_antideriv {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (θ : ℝ) :
    HasDerivAt (fun θ => (-1 * Real.cos θ) / Real.sqrt (Dfun s θ))
      (s ^ 2 * Real.sin θ / (Real.sqrt (Dfun s θ)) ^ 3) θ := by
  have hDpos : 0 < Dfun s θ := Dfun_pos hs0 hs1
  have hne : Real.sqrt (Dfun s θ) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  set S : ℝ := Real.sqrt (Dfun s θ) with hSdef
  have hSne : S ≠ 0 := hne
  have hsin2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    have h := (Real.hasDerivAt_sin θ).pow 2
    refine h.congr_deriv ?_
    norm_num
  have hDderiv : HasDerivAt (fun θ => Dfun s θ) (-(1 - s ^ 2) * (2 * Real.sin θ * Real.cos θ)) θ := by
    have h' : HasDerivAt (fun θ => (1 - s ^ 2) * Real.sin θ ^ 2)
        ((1 - s ^ 2) * (2 * Real.sin θ * Real.cos θ)) θ := hsin2.const_mul (1 - s ^ 2)
    have h2 := (hasDerivAt_const θ (1 : ℝ)).sub h'
    refine h2.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun θ => Real.sqrt (Dfun s θ))
      ((-(1 - s ^ 2) * (2 * Real.sin θ * Real.cos θ)) / (2 * Real.sqrt (Dfun s θ))) θ := by
    have h0 := (Real.hasDerivAt_sqrt (x := Dfun s θ) hDpos.ne').comp θ hDderiv
    refine h0.congr_deriv ?_
    rw [div_eq_mul_inv]
    ring
  have hnum : HasDerivAt (fun x : ℝ => (-1 : ℝ) * Real.cos x) (Real.sin θ) θ := by
    have h := (Real.hasDerivAt_cos θ).const_mul (-1 : ℝ)
    refine h.congr_deriv ?_
    ring
  have hdiv := hnum.div hsqrt hne
  refine hdiv.congr_deriv ?_
  set Dp : ℝ := (-(1 - s ^ 2) * (2 * Real.sin θ * Real.cos θ)) / (2 * S) with hDpdef
  have hDp : Dp = -(1 - s ^ 2) * Real.sin θ * Real.cos θ / S := by
    rw [hDpdef]; field_simp [hSne]
  have hS2 : S ^ 2 = Dfun s θ := Real.sq_sqrt hDpos.le
  have hmul : (Real.sin θ * S - (-1 * Real.cos θ) * Dp) * S = s ^ 2 * Real.sin θ := by
    rw [hDp]
    have hsc := Real.sin_sq_add_cos_sq θ
    have h1' : (Real.sin θ * S - (-1 * Real.cos θ) * (-(1 - s ^ 2) * Real.sin θ * Real.cos θ / S)) * S
        = Real.sin θ * S ^ 2 - (1 - s ^ 2) * Real.sin θ * Real.cos θ ^ 2 := by
      field_simp [hSne]
    rw [h1', hS2]
    unfold Dfun
    linear_combination (-(Real.sin θ) * (1 - s ^ 2)) * hsc
  have hgoal : ((Real.sin θ * S - (-1 * Real.cos θ) * Dp) / S ^ 2) =
      s ^ 2 * Real.sin θ / S ^ 3 := by
    rw [div_eq_div_iff (pow_ne_zero 2 hSne) (pow_ne_zero 3 hSne)]
    calc (Real.sin θ * S - (-1 * Real.cos θ) * Dp) * S ^ 3
        = ((Real.sin θ * S - (-1 * Real.cos θ) * Dp) * S) * S ^ 2 := by ring
      _ = (s ^ 2 * Real.sin θ) * S ^ 2 := by rw [hmul]
  exact hgoal

lemma integral_sq_sin_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s ^ 2 * (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3) ≤ 1 := by
  have hDpos : ∀ θ, 0 < Dfun s θ := fun θ => Dfun_pos hs0 hs1
  have hDcont : Continuous (fun θ => Dfun s θ) := by
    unfold Dfun
    exact continuous_const.sub ((continuous_const.sub continuous_const).mul (Real.continuous_sin.pow 2))
  have hsqrtD : Continuous (fun θ => Real.sqrt (Dfun s θ)) := Real.continuous_sqrt.comp hDcont
  have hsqrtne : ∀ θ, Real.sqrt (Dfun s θ) ≠ 0 := fun θ => (Real.sqrt_pos.mpr (hDpos θ)).ne'
  have hpowcont : Continuous (fun θ => (Real.sqrt (Dfun s θ)) ^ 3) := hsqrtD.pow 3
  have hIntEq : (∫ θ in (0 : ℝ)..(Real.pi / 2), s ^ 2 * Real.sin θ / (Real.sqrt (Dfun s θ)) ^ 3) = 1 := by
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun θ => (-1 * Real.cos θ) / Real.sqrt (Dfun s θ))
          (s ^ 2 * Real.sin θ / (Real.sqrt (Dfun s θ)) ^ 3) θ := by
      intro θ _; exact hasDerivAt_agmInt_antideriv hs0 hs1 θ
    have hcont : Continuous (fun θ : ℝ => s ^ 2 * Real.sin θ / (Real.sqrt (Dfun s θ)) ^ 3) :=
      (continuous_const.mul Real.continuous_sin).div hpowcont (fun θ => pow_ne_zero 3 (hsqrtne θ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (μ := volume) _ _)
    have h0 : (-1 * Real.cos (0 : ℝ)) / Real.sqrt (Dfun s 0) = -1 := by
      unfold Dfun; norm_num
    have hpi : (-1 * Real.cos (Real.pi / 2)) / Real.sqrt (Dfun s (Real.pi / 2)) = 0 := by
      rw [Real.cos_pi_div_two]; simp
    rw [hftc, hpi, h0]; ring
  have hconst : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      s ^ 2 * (Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3)) =
      s ^ 2 * (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3) := by
    rw [← intervalIntegral.integral_const_mul]
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      s ^ 2 * (Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3) ≤
        s ^ 2 * Real.sin θ / (Real.sqrt (Dfun s θ)) ^ 3 := by
    intro θ hθ
    have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsin1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hsin2 : Real.sin θ ^ 2 ≤ Real.sin θ := by nlinarith
    have hden : 0 < (Real.sqrt (Dfun s θ)) ^ 3 := pow_pos (Real.sqrt_pos.mpr (hDpos θ)) 3
    have h1 : Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3 ≤ Real.sin θ / (Real.sqrt (Dfun s θ)) ^ 3 :=
      div_le_div_of_nonneg_right hsin2 hden.le
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
    calc s ^ 2 * (Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3)
        ≤ s ^ 2 * (Real.sin θ / (Real.sqrt (Dfun s θ)) ^ 3) := h2
      _ = s ^ 2 * Real.sin θ / (Real.sqrt (Dfun s θ)) ^ 3 := by ring
  have hcontL : Continuous (fun θ : ℝ => s ^ 2 * (Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3)) :=
    continuous_const.mul ((Real.continuous_sin.pow 2).div hpowcont (fun θ => pow_ne_zero 3 (hsqrtne θ)))
  have hcontR : Continuous (fun θ : ℝ => s ^ 2 * Real.sin θ / (Real.sqrt (Dfun s θ)) ^ 3) :=
    (continuous_const.mul Real.continuous_sin).div hpowcont (fun θ => pow_ne_zero 3 (hsqrtne θ))
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith [Real.pi_pos] : (0:ℝ) ≤ Real.pi / 2)
    (hcontL.intervalIntegrable (μ := volume) _ _)
    (hcontR.intervalIntegrable (μ := volume) _ _) hpt
  have hfin : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      s ^ 2 * (Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3)) ≤ 1 := by
    calc (∫ θ in (0 : ℝ)..(Real.pi / 2), s ^ 2 * (Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3))
        ≤ (∫ θ in (0 : ℝ)..(Real.pi / 2), s ^ 2 * Real.sin θ / (Real.sqrt (Dfun s θ)) ^ 3) := hmono
      _ = 1 := hIntEq
  calc s ^ 2 * (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3)
      = (∫ θ in (0 : ℝ)..(Real.pi / 2),
          s ^ 2 * (Real.sin θ ^ 2 / (Real.sqrt (Dfun s θ)) ^ 3)) := hconst.symm
    _ ≤ 1 := hfin

private lemma hasDerivAt_Dfun (x θ : ℝ) :
    HasDerivAt (fun y : ℝ => Dfun y θ) (2 * x * Real.sin θ ^ 2) x := by
  have hDexpr : (fun y : ℝ => Dfun y θ) = fun y => (1 - Real.sin θ ^ 2) + y ^ 2 * Real.sin θ ^ 2 := by
    funext y; unfold Dfun; ring
  rw [hDexpr]
  have hq : HasDerivAt (fun y : ℝ => y ^ 2 * Real.sin θ ^ 2) (2 * x * Real.sin θ ^ 2) x := by
    have h := (hasDerivAt_pow 2 x).mul_const (Real.sin θ ^ 2)
    have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) * Real.sin θ ^ 2 = 2 * x * Real.sin θ ^ 2 := by
      norm_num
    rw [heq] at h
    exact h
  exact (hasDerivAt_const_add_iff (f := fun y : ℝ => y ^ 2 * Real.sin θ ^ 2) (1 - Real.sin θ ^ 2)).mpr hq

private lemma hasDerivAt_inv_sqrt_Dfun {x θ : ℝ} (hDpos : 0 < Dfun x θ) :
    HasDerivAt (fun y : ℝ => (Real.sqrt (Dfun y θ))⁻¹)
      (-(x * Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3)) x := by
  have hD := hasDerivAt_Dfun x θ
  have hs := hD.sqrt hDpos.ne'
  have hi := hs.inv (Real.sqrt_pos.mpr hDpos).ne'
  refine hi.congr_deriv ?_
  have hSne : Real.sqrt (Dfun x θ) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  field_simp [hSne]

private lemma hasDerivAt_agmInt_one {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    HasDerivAt (fun x => agmInt 1 x)
      (-(a * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 / (Real.sqrt (Dfun a θ)) ^ 3)) a := by
  let c : ℝ := (a / 2) ^ 2
  have hc : 0 < c := by positivity
  let ε : ℝ := min (a / 2) ((2 - a) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεa : ε ≤ a / 2 := min_le_left _ _
  have hε2 : ε ≤ (2 - a) / 2 := min_le_right _ _
  let U : Set ℝ := Set.Ioo (a - ε) (a + ε)
  have hU : U ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
  have hUpos : ∀ x ∈ U, 0 < x := by
    intro x hx
    have h1 : a / 2 ≤ a - ε := by linarith
    linarith [hx.1]
  have hU2 : ∀ x ∈ U, x < 2 := by
    intro x hx
    have h1 : a + ε ≤ (a + 2) / 2 := by linarith
    linarith [hx.2]
  have hDge : ∀ x ∈ U, ∀ θ, c ≤ Dfun x θ := by
    intro x hx θ
    have hx0 : 0 < x := hUpos x hx
    have hx2 : x < 2 := hU2 x hx
    have hxge : a / 2 < x := by linarith [hx.1, hεa]
    have hc1 : c < 1 := by
      dsimp only [c]
      have h1 : a / 2 < 1 := by linarith
      have h2 : 0 < a / 2 := by linarith
      calc (a / 2) ^ 2 = (a / 2) * (a / 2) := by ring
        _ < 1 * (a / 2) := mul_lt_mul_of_pos_right h1 h2
        _ < 1 * 1 := mul_lt_mul_of_pos_left h1 one_pos
        _ = 1 := by norm_num
    unfold Dfun
    by_cases hx1 : x ≤ 1
    · have hcoef : 0 ≤ 1 - x ^ 2 := by nlinarith
      have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have hmul : (1 - x ^ 2) * Real.sin θ ^ 2 ≤ 1 - x ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hsin hcoef
      have hx2le : (a / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hxge.le 2
      show (a / 2) ^ 2 ≤ 1 - (1 - x ^ 2) * Real.sin θ ^ 2
      linarith
    · have hx1' : 1 < x := lt_of_not_ge hx1
      have hprod : 0 ≤ (x ^ 2 - 1) * Real.sin θ ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg _)
      have hrew : 1 - (1 - x ^ 2) * Real.sin θ ^ 2 = 1 + (x ^ 2 - 1) * Real.sin θ ^ 2 := by ring
      show c ≤ 1 - (1 - x ^ 2) * Real.sin θ ^ 2
      linarith
  let F : ℝ → ℝ → ℝ := fun x θ => (Real.sqrt (Dfun x θ))⁻¹
  let F' : ℝ → ℝ → ℝ := fun x θ => -(x * Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hint_eq : ∀ f : ℝ → ℝ, (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) = ∫ θ, f θ ∂μ := by
    intro f
    rw [intervalIntegral.integral_of_le hle]
  have hF_eq : ∀ x : ℝ, agmInt 1 x = ∫ θ, F x θ ∂μ := by
    intro x
    rw [agmInt_one_eq]
    exact hint_eq _
  have hcontF : ∀ x ∈ U, Continuous (F x) := by
    intro x hx
    have hDcont : Continuous (fun θ => Dfun x θ) := by unfold Dfun; fun_prop
    exact (Real.continuous_sqrt.comp hDcont).inv₀
      (fun θ => (Real.sqrt_pos.mpr (lt_of_lt_of_le hc (hDge x hx θ))).ne')
  have hcontF' : ∀ x ∈ U, Continuous (F' x) := by
    intro x hx
    have hDcont : Continuous (fun θ => Dfun x θ) := by unfold Dfun; fun_prop
    have hsqrtD : Continuous (fun θ => Real.sqrt (Dfun x θ)) := Real.continuous_sqrt.comp hDcont
    have hpow : Continuous (fun θ => (Real.sqrt (Dfun x θ)) ^ 3) := hsqrtD.pow 3
    have hne : ∀ θ, (Real.sqrt (Dfun x θ)) ^ 3 ≠ 0 :=
      fun θ => pow_ne_zero 3 (Real.sqrt_pos.mpr (lt_of_lt_of_le hc (hDge x hx θ))).ne'
    have hcont1 : Continuous (fun θ => x * Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3) :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).div hpow hne
    exact hcont1.neg
  have hmem : a ∈ U := ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ x in 𝓝 a, AEStronglyMeasurable (F x) μ :=
    Filter.eventually_of_mem hU fun x hx => (hcontF x hx).aestronglyMeasurable
  have hF_int : Integrable (F a) μ := by
    have hii : IntervalIntegrable (F a) volume 0 (Real.pi / 2) :=
      (hcontF a hmem).intervalIntegrable (μ := volume) 0 (Real.pi / 2)
    have h2 : MeasureTheory.IntegrableOn (F a) (Set.Ioc (0 : ℝ) (Real.pi / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hii
    exact h2
  have hF'_meas : AEStronglyMeasurable (F' a) μ := (hcontF' a hmem).aestronglyMeasurable
  let bound : ℝ → ℝ := fun _ => 16 / a ^ 3
  have hbound : ∀ᵐ θ ∂μ, ∀ x ∈ U, ‖F' x θ‖ ≤ bound θ := by
    refine Filter.Eventually.of_forall fun θ x hx => ?_
    have hx0 : 0 < x := hUpos x hx
    have hx2 : x < 2 := hU2 x hx
    have hDpos : 0 < Dfun x θ := lt_of_lt_of_le hc (hDge x hx θ)
    have hSpos : 0 < Real.sqrt (Dfun x θ) := Real.sqrt_pos.mpr hDpos
    have hSge : a / 2 ≤ Real.sqrt (Dfun x θ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ a / 2)]
      exact Real.sqrt_le_sqrt (hDge x hx θ)
    have hS3 : (a / 2) ^ 3 ≤ (Real.sqrt (Dfun x θ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hSge 3
    have hsin : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    have hnum : 0 ≤ x * Real.sin θ ^ 2 := mul_nonneg hx0.le hsin
    have hdenpos : 0 < (Real.sqrt (Dfun x θ)) ^ 3 := pow_pos hSpos 3
    have habs : ‖F' x θ‖ = x * Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3 := by
      simp only [F', Real.norm_eq_abs, abs_neg]
      exact abs_of_nonneg (div_nonneg hnum hdenpos.le)
    have hstep1 : x * Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3 ≤
        x * Real.sin θ ^ 2 / (a / 2) ^ 3 :=
      div_le_div_of_nonneg_left hnum (pow_pos (by positivity) 3) hS3
    have hstep2 : x * Real.sin θ ^ 2 / (a / 2) ^ 3 ≤ x / (a / 2) ^ 3 := by
      have hsin1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have h1 : x * Real.sin θ ^ 2 ≤ x * 1 := mul_le_mul_of_nonneg_left hsin1 hx0.le
      have h2 := div_le_div_of_nonneg_right h1 (pow_nonneg (by positivity : (0:ℝ) ≤ a / 2) 3)
      simpa only [mul_one] using h2
    have hstep3 : x / (a / 2) ^ 3 ≤ 16 / a ^ 3 := by
      have h1 : x / (a / 2) ^ 3 ≤ 2 / (a / 2) ^ 3 :=
        div_le_div_of_nonneg_right (le_of_lt hx2) (pow_nonneg (by positivity) 3)
      have h2 : 2 / (a / 2) ^ 3 = 16 / a ^ 3 := by
        field_simp [ha0.ne']
        ring
      linarith
    show ‖F' x θ‖ ≤ 16 / a ^ 3
    rw [habs]
    exact le_trans (le_trans hstep1 hstep2) hstep3
  have hμfin : IsFiniteMeasure μ := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hBound_int : Integrable bound μ := by
    have h1 : Integrable (fun _ : ℝ => (16 : ℝ) / a ^ 3) μ :=
      MeasureTheory.integrable_const_iff.mpr (Or.inr hμfin)
    change Integrable (fun _ : ℝ => (16 : ℝ) / a ^ 3) μ
    exact h1
  have hdiff : ∀ᵐ θ ∂μ, ∀ x ∈ U, HasDerivAt (fun y => F y θ) (F' x θ) x := by
    refine Filter.Eventually.of_forall fun θ x hx => ?_
    exact hasDerivAt_inv_sqrt_Dfun (lt_of_lt_of_le hc (hDge x hx θ))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (bound := bound) (F := F) (F' := F') (x₀ := a) (s := U)
    hU hF_meas hF_int hF'_meas hbound hBound_int hdiff
  have hderiv := hmain.2
  have hfun : (fun x => ∫ θ, F x θ ∂μ) = (fun x => agmInt 1 x) := by
    funext x; exact (hF_eq x).symm
  rw [hfun] at hderiv
  have hval : (∫ θ, F' a θ ∂μ) = -(a * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ 2 / (Real.sqrt (Dfun a θ)) ^ 3) := by
    rw [← hint_eq (F' a)]
    have hfeq : (fun θ : ℝ => F' a θ) = fun θ => (-a) * (Real.sin θ ^ 2 / (Real.sqrt (Dfun a θ)) ^ 3) := by
      funext θ; simp only [F']; ring
    rw [hfeq, intervalIntegral.integral_const_mul]
    ring
  rw [hval] at hderiv
  exact hderiv

private lemma agmInt_one_one : agmInt 1 1 = Real.pi / 2 := by
  unfold agmInt
  have h : ∀ θ : ℝ, (Real.sqrt (1 ^ 2 * Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2))⁻¹ = 1 := by
    intro θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have h1 : 1 ^ 2 * Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2 = 1 := by
      linear_combination hsc
    rw [h1, Real.sqrt_one, inv_one]
  simp_rw [h]
  simp

private lemma tanh_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.tanh u := by
  rcases hu.lt_or_eq with h | h
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact (div_pos (Real.sinh_pos_iff.mpr h) (Real.cosh_pos u)).le
  · rw [← h, Real.tanh_zero]

private lemma one_sub_tanh_sq_eq (u : ℝ) :
    1 - Real.tanh u ^ 2 = (1 / Real.cosh u) ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hsq := Real.cosh_sq_sub_sinh_sq u
  field_simp [hc]
  nlinarith [hsq]

private lemma sqrt_one_sub_tanh_sq (u : ℝ) :
    Real.sqrt (1 - Real.tanh u ^ 2) = 1 / Real.cosh u := by
  rw [one_sub_tanh_sq_eq, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]

private lemma agmInt_one_add_log_monotoneOn :
    MonotoneOn (fun x => agmInt 1 x + Real.log x) (Set.Ioc (0 : ℝ) 1) := by
  have hconv : Convex ℝ (Set.Ioc (0 : ℝ) 1) := convex_Ioc 0 1
  have hcont_agm : ContinuousOn (fun x => agmInt 1 x) (Set.Ioc (0 : ℝ) 1) := by
    intro x hx
    exact (hasDerivAt_agmInt_one hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hcont_log : ContinuousOn Real.log (Set.Ioc (0 : ℝ) 1) :=
    Real.continuousOn_log.mono (fun x hx => by simpa using hx.1.ne')
  have hcont : ContinuousOn (fun x => agmInt 1 x + Real.log x) (Set.Ioc (0 : ℝ) 1) :=
    hcont_agm.add hcont_log
  have hdiff : DifferentiableOn ℝ (fun x => agmInt 1 x + Real.log x)
      (interior (Set.Ioc (0 : ℝ) 1)) := by
    intro x hx
    rw [interior_Ioc] at hx
    have hd1 := hasDerivAt_agmInt_one hx.1 (by linarith [hx.2])
    have hd2 := Real.hasDerivAt_log hx.1.ne'
    have hd : HasDerivAt (fun x => agmInt 1 x + Real.log x)
        (-(x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3) + x⁻¹) x := by
      convert hd1.add hd2 using 1
    exact hd.differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ioc (0 : ℝ) 1),
      0 ≤ deriv (fun x => agmInt 1 x + Real.log x) x := by
    intro x hx
    rw [interior_Ioc] at hx
    have hd1 := hasDerivAt_agmInt_one hx.1 (by linarith [hx.2])
    have hd2 := Real.hasDerivAt_log hx.1.ne'
    have hderiv : deriv (fun x => agmInt 1 x + Real.log x) x =
        -(x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3) + x⁻¹ := by
      convert (hd1.add hd2).deriv using 1
    rw [hderiv]
    have hI := integral_sq_sin_le_one hx.1 hx.2.le
    have hmul : x * (x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3) ≤ 1 := by
      have h2 : x * (x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3) =
          x ^ 2 * (∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3) := by ring
      rw [h2]; exact hI
    have h3 : 0 ≤ 1 - x * (x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3) := by linarith
    have h4 : -(x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3) + x⁻¹ =
        (1 - x * (x * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 / (Real.sqrt (Dfun x θ)) ^ 3)) / x := by
      field_simp [hx.1.ne']
      ring
    rw [h4]
    exact div_nonneg h3 hx.1.le
  exact monotoneOn_of_deriv_nonneg hconv hcont hdiff hnonneg

theorem ellipK_tanh_le {u : ℝ} (hu : 0 ≤ u) :
    ellipK (Real.tanh u) ≤ Real.pi / 2 + u := by
  rcases hu.lt_or_eq with hu0 | hu0
  · have hc1 : 1 < Real.cosh u := Real.one_lt_cosh.mpr hu0.ne'
    set a : ℝ := 1 / Real.cosh u with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 := by
      rw [ha, div_lt_one (Real.cosh_pos u)]
      exact hc1
    have hk0 : 0 ≤ Real.tanh u := tanh_nonneg hu
    have hk1 : Real.tanh u < 1 := Real.tanh_lt_one u
    have hsqrt : Real.sqrt (1 - Real.tanh u ^ 2) = a := by
      rw [one_sub_tanh_sq_eq, ha, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
    have hK : ellipK (Real.tanh u) = agmInt 1 a := by
      rw [ellipK_eq_agmInt hk0 hk1, hsqrt]
    have hmono : agmInt 1 a + Real.log a ≤ agmInt 1 1 + Real.log 1 :=
      agmInt_one_add_log_monotoneOn ⟨ha0, ha1.le⟩ ⟨one_pos, le_rfl⟩ ha1.le
    have hg1 : agmInt 1 1 + Real.log 1 = Real.pi / 2 := by
      rw [agmInt_one_one, Real.log_one]; ring
    have hlog : Real.log a = -Real.log (Real.cosh u) := by
      rw [ha, one_div, Real.log_inv]
    have hlogcosh : Real.log (Real.cosh u) ≤ u := by
      have h1 : Real.cosh u ≤ Real.exp u := by
        rw [Real.cosh_eq]
        have h2 : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos u, Real.exp_pos (-u)]
      calc Real.log (Real.cosh u) ≤ Real.log (Real.exp u) :=
            Real.log_le_log (Real.cosh_pos u) h1
        _ = u := Real.log_exp u
    rw [hK]
    have hb : agmInt 1 a + Real.log a ≤ Real.pi / 2 := by linarith
    rw [hlog] at hb
    linarith
  · subst hu0
    rw [Real.tanh_zero]
    have h0 : ellipK 0 = Real.pi / 2 := by
      unfold ellipK
      simp
    rw [h0]
    simp

theorem ellipK_tanh_scaled_le {L_t d : ℝ} (hL : 0 ≤ L_t) (hd : 1 ≤ d) :
    ellipK (Real.tanh (Real.pi * L_t / (8 * d))) ≤ 1.6 + 0.8 * L_t := by
  have hd0 : 0 < d := by linarith
  have hu0 : 0 ≤ Real.pi * L_t / (8 * d) := by positivity
  have h1 := ellipK_tanh_le hu0
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi / 2 ≤ 1.6 := by linarith
  have hcoef : Real.pi / (8 * d) ≤ 0.8 := by
    have h8 : (8 : ℝ) ≤ 8 * d := by linarith
    have h1 : Real.pi / (8 * d) ≤ Real.pi / 8 :=
      div_le_div_of_nonneg_left hpi_pos.le (by norm_num) h8
    have h2 : Real.pi / 8 ≤ 0.8 := by linarith
    linarith
  have hu_le : Real.pi * L_t / (8 * d) ≤ 0.8 * L_t := by
    have hEq : Real.pi * L_t / (8 * d) = (Real.pi / (8 * d)) * L_t := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hcoef hL
  linarith

private lemma cosh_ge_quart {x : ℝ} (hx : 0 ≤ x) :
    1 + x ^ 2 / 2 + x ^ 4 / 24 ≤ Real.cosh x := by
  have hsum := Real.hasSum_cosh x
  have hle := Summable.sum_le_tsum (f := fun n : ℕ => x ^ (2 * n) / ((2 * n).factorial : ℝ))
    (Finset.range 3) (fun i _ => by positivity) hsum.summable
  have hval : (∑ i ∈ Finset.range 3, x ^ (2 * i) / ((2 * i).factorial : ℝ)) =
      1 + x ^ 2 / 2 + x ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hval, hsum.tsum_eq] at hle
  exact hle

private lemma cosh_nine_pi_32_ge : (100 / 71 : ℝ) ≤ Real.cosh (9 * Real.pi / 32) := by
  have hx0 : 0 ≤ 9 * Real.pi / 32 := by positivity
  have hgt : (883 / 1000 : ℝ) ≤ 9 * Real.pi / 32 := by linarith [Real.pi_gt_d6]
  have hsq : (883 / 1000 : ℝ) ^ 2 ≤ (9 * Real.pi / 32) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hgt 2
  have hfour : (883 / 1000 : ℝ) ^ 4 ≤ (9 * Real.pi / 32) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hgt 4
  have h1 := cosh_ge_quart hx0
  have h2 : (100 / 71 : ℝ) ≤ 1 + (883 / 1000) ^ 2 / 2 + (883 / 1000) ^ 4 / 24 := by norm_num
  have h3 : 1 + (883 / 1000 : ℝ) ^ 2 / 2 + (883 / 1000) ^ 4 / 24 ≤
      1 + (9 * Real.pi / 32) ^ 2 / 2 + (9 * Real.pi / 32) ^ 4 / 24 := by linarith
  linarith

private lemma exp_sum_seven : (171 / 29 : ℝ) ≤ Real.exp (889 / 500) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (889 / 500 : ℝ)) (by norm_num) 7
  have hval : (171 / 29 : ℝ) ≤ ∑ i ∈ Finset.range 7, (889 / 500 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

private lemma artanh_71_100_le : Real.artanh (71 / 100 : ℝ) ≤ 0.889 := by
  have hmem : (71 / 100 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [Real.artanh_eq_half_log hmem]
  have hratio : (1 + (71 / 100 : ℝ)) / (1 - 71 / 100) = 171 / 29 := by norm_num
  rw [hratio]
  have hlog : Real.log (171 / 29 : ℝ) ≤ 889 / 500 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 171 / 29)]
    exact exp_sum_seven
  linarith

theorem pi_mul_ellipK'_div_le {u : ℝ} (hu : 9 * Real.pi / 32 ≤ u) :
    Real.pi * ellipK' (Real.tanh u) / (4 * ellipK (Real.tanh u)) ≤ 0.7911 := by
  have hx0 : 0 ≤ 9 * Real.pi / 32 := by positivity
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hc1 : 1 < Real.cosh u := Real.one_lt_cosh.mpr hu0.ne'
  set s : ℝ := 1 / Real.cosh u with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    rw [hs, div_lt_one (Real.cosh_pos u)]
    exact hc1
  set v : ℝ := Real.artanh s with hv
  have hv0 : 0 < v := by
    rw [hv]
    exact Real.artanh_pos ⟨hs0, hs1⟩
  have htanhv : Real.tanh v = s := by
    rw [hv]
    exact Real.tanh_artanh ⟨by linarith [hs0], hs1⟩
  have hsechv : 1 / Real.cosh v = Real.tanh u := by
    have h1 : 1 - Real.tanh v ^ 2 = (1 / Real.cosh v) ^ 2 := one_sub_tanh_sq_eq v
    have h2 : 1 - (1 / Real.cosh u) ^ 2 = Real.tanh u ^ 2 := by
      have h := one_sub_tanh_sq_eq u
      linarith
    have h3 : (1 / Real.cosh v) ^ 2 = Real.tanh u ^ 2 := by
      rw [← h1, htanhv, hs]
      exact h2
    have hpos1 : 0 < 1 / Real.cosh v := by positivity
    have hpos2 : 0 < Real.tanh u := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hu0) (Real.cosh_pos u)
    have hsq := sq_eq_sq_iff_eq_or_eq_neg.mp h3
    rcases hsq with h | h
    · exact h
    · linarith
  have hK' : ellipK' (Real.tanh u) = ellipK (Real.tanh v) := by
    rw [ellipK', sqrt_one_sub_tanh_sq, ← hs, ← htanhv]
  have hK : ellipK (Real.tanh u) = ellipK' (Real.tanh v) := by
    rw [ellipK', sqrt_one_sub_tanh_sq, ← hsechv]
  have hK_ne : ellipK (Real.tanh u) ≠ 0 :=
    (ellipK_pos (tanh_nonneg hu0.le) (Real.tanh_lt_one u)).ne'
  have hBpos : 0 < ellipK' (Real.tanh v) := by
    have h0 : 0 < Real.tanh v := by rwa [htanhv]
    exact ellipK'_pos h0 (Real.tanh_lt_one v)
  have hratio := ellipK_ratio_tanh_le hv0
  have hEq : Real.pi * ellipK' (Real.tanh u) / (4 * ellipK (Real.tanh u))
      = (Real.pi / 4) * (ellipK (Real.tanh v) / ellipK' (Real.tanh v)) := by
    rw [hK', hK]
    field_simp [hK_ne, hBpos.ne']
  have hcosh_ge : (100 / 71 : ℝ) ≤ Real.cosh u := by
    have h1 : Real.cosh (9 * Real.pi / 32) ≤ Real.cosh u := by
      rw [Real.cosh_le_cosh, abs_of_nonneg hx0, abs_of_nonneg (le_trans hx0 hu)]
      exact hu
    linarith [cosh_nine_pi_32_ge]
  have hsech_le : s ≤ 71 / 100 := by
    have h1 : 1 / Real.cosh u ≤ 1 / (100 / 71) :=
      one_div_le_one_div_of_le (by norm_num) hcosh_ge
    calc s = 1 / Real.cosh u := hs
      _ ≤ 1 / (100 / 71) := h1
      _ = 71 / 100 := by norm_num
  have hv_le : v ≤ 0.889 := by
    have h1 : v ≤ Real.artanh (71 / 100 : ℝ) := by
      rw [hv]
      exact Real.artanh_le_artanh (by linarith [hs0]) (by norm_num) hsech_le
    linarith [artanh_71_100_le]
  have hlog2 : Real.log 2 ≤ 0.6932 := by linarith [Real.log_two_lt_d9]
  calc Real.pi * ellipK' (Real.tanh u) / (4 * ellipK (Real.tanh u))
      = (Real.pi / 4) * (ellipK (Real.tanh v) / ellipK' (Real.tanh v)) := hEq
    _ ≤ (Real.pi / 4) * ((2 / Real.pi) * (v + Real.log 2)) := by
        exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (v + Real.log 2) / 2 := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ (0.889 + 0.6932) / 2 := by linarith
    _ = 0.7911 := by norm_num

theorem pi_mul_ellipK'_div_scaled_le {L_t d : ℝ} (hd : 0 < d)
    (hL : (9 / 4) * d ≤ L_t) :
    Real.pi * ellipK' (Real.tanh (Real.pi * L_t / (8 * d))) /
      (4 * ellipK (Real.tanh (Real.pi * L_t / (8 * d)))) ≤ 0.7911 := by
  have hu : 9 * Real.pi / 32 ≤ Real.pi * L_t / (8 * d) := by
    have h1 : Real.pi * ((9 / 4) * d) ≤ Real.pi * L_t :=
      mul_le_mul_of_nonneg_left hL Real.pi_pos.le
    have h2 : Real.pi * ((9 / 4) * d) / (8 * d) = 9 * Real.pi / 32 := by
      field_simp [hd.ne']
      ring
    have h3 : Real.pi * ((9 / 4) * d) / (8 * d) ≤ Real.pi * L_t / (8 * d) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith
  exact pi_mul_ellipK'_div_le hu

#print axioms ellipK_tanh_le
#print axioms ellipK_tanh_scaled_le
#print axioms pi_mul_ellipK'_div_le
#print axioms pi_mul_ellipK'_div_scaled_le

end

end ConformalStripQuadrature.Glue
