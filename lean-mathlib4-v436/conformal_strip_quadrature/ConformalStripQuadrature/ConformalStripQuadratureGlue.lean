import ConformalStripQuadrature.JacobiEllipticStrip
import ConformalStripQuadrature.JacobiSnBounds
import ConformalStripQuadrature.SinhContourQuadrature

open scoped BigOperators
open MeasureTheory Filter Topology Polynomial Complex

namespace ConformalStripQuadrature.Glue

open ConformalStripQuadrature.JacobiEllipticStrip
open ConformalStripQuadrature.JacobiSnBounds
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

theorem ellipK_tanh_scaled_le {L_t d : ℝ} (hL : 0 ≤ L_t)
    (hd : Real.pi / 6.4 ≤ d) :
    ellipK (Real.tanh (Real.pi * L_t / (8 * d))) ≤ 1.6 + 0.8 * L_t := by
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hu0 : 0 ≤ Real.pi * L_t / (8 * d) := by positivity
  have h1 := ellipK_tanh_le hu0
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi / 2 ≤ 1.6 := by linarith [Real.pi_lt_d2]
  have hcoef : Real.pi / (8 * d) ≤ 0.8 := by
    have hden : 8 * (Real.pi / 6.4) ≤ 8 * d :=
      mul_le_mul_of_nonneg_left hd (by norm_num)
    have hstep : Real.pi / (8 * d) ≤ Real.pi / (8 * (Real.pi / 6.4)) :=
      div_le_div_of_nonneg_left hpi_pos.le (by positivity) hden
    have hsimp : Real.pi / (8 * (Real.pi / 6.4)) = 0.8 := by
      field_simp [Real.pi_ne_zero]
      ring
    linarith
  have hu_le : Real.pi * L_t / (8 * d) ≤ 0.8 * L_t := by
    have hEq : Real.pi * L_t / (8 * d) = (Real.pi / (8 * d)) * L_t := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hcoef hL
  linarith

theorem ellipK_tanh_scaled_le_of_one_le {L_t d : ℝ} (hL : 0 ≤ L_t) (hd : 1 ≤ d) :
    ellipK (Real.tanh (Real.pi * L_t / (8 * d))) ≤ 1.6 + 0.8 * L_t :=
  ellipK_tanh_scaled_le hL (le_trans ((div_le_iff₀ (by norm_num : (0 : ℝ) < 6.4)).mpr (by linarith [Real.pi_lt_d2])) hd)

theorem ellipK_tanh_scaled_le_gap {L_t d : ℝ} (hL : 0 ≤ L_t)
    (hd : 0.494216 ≤ d ∧ d < 0.785398) :
    ellipK (Real.tanh (Real.pi * L_t / (8 * d))) ≤ 1.6 + 0.8 * L_t :=
  ellipK_tanh_scaled_le hL (le_trans ((div_le_iff₀ (by norm_num : (0 : ℝ) < 6.4)).mpr (by linarith [Real.pi_lt_d2])) hd.1)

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

/-- Sharpness witness: when `π L_t / (8 d) ≤ 1/2`, the ratio
`π K'(k) / (4 K(k))` is strictly greater than `0.7911`. Hence the positive lower
bound on `L_t / d` cannot be removed while keeping the `≤ 0.7911` bound. -/
theorem pi_mul_ellipK'_div_gt_of_small {L_t d : ℝ} (hd : 0 < d) (hL : 0 < L_t)
    (hsmall : Real.pi * L_t / (8 * d) ≤ 1 / 2) :
    0.7911 < Real.pi * ellipK' (Real.tanh (Real.pi * L_t / (8 * d))) /
      (4 * ellipK (Real.tanh (Real.pi * L_t / (8 * d)))) := by
  set u : ℝ := Real.pi * L_t / (8 * d) with hudef
  have hu0 : 0 < u := by
    rw [hudef]
    exact div_pos (mul_pos Real.pi_pos hL) (mul_pos (by norm_num) hd)
  have hsmall' : u ≤ 1 / 2 := by
    simpa [hudef] using hsmall
  set k : ℝ := Real.tanh u with hkdef
  have hk0 : 0 < k := by
    rw [hkdef, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hu0) (Real.cosh_pos _)
  have hk1 : k < 1 := by
    rw [hkdef]
    exact Real.tanh_lt_one _
  have hKpos : 0 < ellipK k := ellipK_pos hk0.le hk1
  have hK'pos : 0 < ellipK' k := ellipK'_pos hk0 hk1
  set C : ℝ := (2 / Real.pi) * (u + Real.log 2) with hC
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCpos : 0 < C := by
    rw [hC]
    exact mul_pos (div_pos (by norm_num) Real.pi_pos) (by linarith)
  have hratio : ellipK k / ellipK' k ≤ C := by
    rw [hkdef, hC]
    exact ellipK_ratio_tanh_le hu0
  have hAB : ellipK k ≤ C * ellipK' k := by
    have h := hratio
    rwa [div_le_iff₀ hK'pos] at h
  have hC_le : (1 : ℝ) / C ≤ ellipK' k / ellipK k := by
    rw [div_le_div_iff₀ hCpos hKpos]
    simpa [mul_comm] using hAB
  have hmul := mul_le_mul_of_nonneg_left hC_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)
  have hLHS : (Real.pi / 4) * (1 / C) = Real.pi ^ 2 / (8 * (u + Real.log 2)) := by
    rw [hC]
    field_simp [Real.pi_ne_zero]
    ring
  have hRHS : (Real.pi / 4) * (ellipK' k / ellipK k) =
      Real.pi * ellipK' k / (4 * ellipK k) := by
    field_simp [hKpos.ne']
  have hstep : Real.pi ^ 2 / (8 * (u + Real.log 2)) ≤
      Real.pi * ellipK' k / (4 * ellipK k) := by
    rwa [hLHS, hRHS] at hmul
  have hden_pos : 0 < 8 * (u + Real.log 2) := by positivity
  have hden_le : 8 * (u + Real.log 2) ≤ 8 * ((1 / 2) + 0.6932) := by
    have hlog2 : Real.log 2 ≤ 0.6932 := by linarith [Real.log_two_lt_d9]
    linarith
  have hbound : (0.7911 : ℝ) < Real.pi ^ 2 / (8 * (u + Real.log 2)) := by
    rw [lt_div_iff₀ hden_pos]
    have h1 : 0.7911 * (8 * (u + Real.log 2)) ≤ 0.7911 * (8 * ((1 / 2) + 0.6932)) :=
      mul_le_mul_of_nonneg_left hden_le (by norm_num)
    have h2 : (0.7911 : ℝ) * (8 * ((1 / 2) + 0.6932)) < 9 := by norm_num
    have h3 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    linarith
  linarith

theorem conformal_bernstein_ratio_bounds_gap {d L_t : ℝ}
    (hd : 0.494216 ≤ d ∧ d < 0.785398) (hL : (9 / 4) * d ≤ L_t) :
    let k := Real.tanh (Real.pi * L_t / (8 * d))
    0 < Real.pi ^ 2 * d / (Real.pi * L_t + 8 * d * Real.log 2) ∧
    Real.pi ^ 2 * d / (Real.pi * L_t + 8 * d * Real.log 2) ≤
      Real.pi * ellipK' k / (4 * ellipK k) ∧
    Real.pi * ellipK' k / (4 * ellipK k) ≤ 0.7911 := by
  dsimp only
  set k : ℝ := Real.tanh (Real.pi * L_t / (8 * d)) with hkdef
  have hd_pos : 0 < d := by linarith [hd.1]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L_t := by
    have h94 : 0 < (9 / 4 : ℝ) * d := mul_pos (by norm_num) hd_pos
    linarith
  have hu_pos : 0 < Real.pi * L_t / (8 * d) :=
    div_pos (mul_pos hpi_pos hL_pos) (mul_pos (by norm_num) hd_pos)
  have hk0 : 0 < k := by
    rw [hkdef, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hu_pos) (Real.cosh_pos _)
  have hk1 : k < 1 := by
    rw [hkdef]
    exact Real.tanh_lt_one _
  have hK_pos : 0 < ellipK k := ellipK_pos hk0.le hk1
  have hK'_pos : 0 < ellipK' k := ellipK'_pos hk0 hk1
  have h8d_pos : 0 < 8 * d := mul_pos (by norm_num) hd_pos
  have hden_pos : 0 < Real.pi * L_t + 8 * d * Real.log 2 :=
    add_pos (mul_pos hpi_pos hL_pos) (mul_pos h8d_pos hlog2_pos)
  have hnum_pos : 0 < Real.pi ^ 2 * d := mul_pos (pow_pos hpi_pos 2) hd_pos
  have hlow_pos : 0 < Real.pi ^ 2 * d / (Real.pi * L_t + 8 * d * Real.log 2) :=
    div_pos hnum_pos hden_pos
  have hlow : Real.pi ^ 2 * d / (Real.pi * L_t + 8 * d * Real.log 2) ≤
      Real.pi * ellipK' k / (4 * ellipK k) := by
    set u : ℝ := Real.pi * L_t / (8 * d) with hudef
    set C : ℝ := (2 / Real.pi) * (u + Real.log 2) with hCdef
    have hu_pos' : 0 < u := by simpa [hudef] using hu_pos
    have hCden_pos : 0 < u + Real.log 2 := add_pos hu_pos' hlog2_pos
    have hCden_expr : 0 < Real.pi * L_t / (8 * d) + Real.log 2 := by
      simpa [hudef] using hCden_pos
    have hCne : (2 / Real.pi) *
        (Real.pi * L_t / (8 * d) + Real.log 2) ≠ 0 :=
      mul_ne_zero (div_ne_zero (by norm_num) Real.pi_ne_zero) hCden_expr.ne'
    have hu_eq : k = Real.tanh u := by rw [hkdef, hudef]
    have hratio : ellipK k / ellipK' k ≤ C := by
      rw [hu_eq, hCdef]
      exact ellipK_ratio_tanh_le hu_pos'
    have hC_pos : 0 < C := by
      rw [hCdef]
      exact mul_pos (div_pos (by norm_num) hpi_pos) hCden_pos
    have hAB : ellipK k ≤ C * ellipK' k := by
      have h := hratio
      rwa [div_le_iff₀ hK'_pos] at h
    have hC_le : (1 : ℝ) / C ≤ ellipK' k / ellipK k := by
      rw [div_le_div_iff₀ hC_pos hK_pos]
      simpa [mul_comm] using hAB
    have hmul := mul_le_mul_of_nonneg_left hC_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)
    have hLHS : (Real.pi / 4) * (1 / C) =
        Real.pi ^ 2 * d / (Real.pi * L_t + 8 * d * Real.log 2) := by
      rw [hCdef, hudef]
      field_simp [Real.pi_ne_zero, hd_pos.ne', hCden_expr.ne', hCne, hden_pos.ne']
      norm_num
    have hRHS : (Real.pi / 4) * (ellipK' k / ellipK k) =
        Real.pi * ellipK' k / (4 * ellipK k) := by
      field_simp [hK_pos.ne']
    rwa [hLHS, hRHS] at hmul
  have hupper : Real.pi * ellipK' k / (4 * ellipK k) ≤ 0.7911 := by
    simpa [hkdef] using pi_mul_ellipK'_div_scaled_le hd_pos hL
  exact ⟨hlow_pos, hlow, hupper⟩

/-- Canonical analytic strip hypotheses for `jacobiSn k` on the open strip
`|Im w| < K'(k)`, together with the half-strip and full-strip boundary bounds
from `JacobiSnBounds`. -/
structure JacobiSnStripHyp (k : ℝ) : Prop where
  k_pos : 0 < k
  k_lt_one : k < 1
  differentiableOn_strip :
    DifferentiableOn ℂ (jacobiSn k) {w : ℂ | |w.im| < ellipK' k}
  half_strip_boundary_ge_tanh :
    ∀ x : ℝ,
      (1 < ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k / 2))‖ ∧
        Real.tanh |((x : ℂ) + Complex.I * (ellipK' k / 2)).re| ≤
          ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k / 2))‖ ∧
        Real.tanh |((x : ℂ) + Complex.I * (ellipK' k / 2)).re| <
          ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k / 2))‖) ∧
      (1 < ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k / 2))‖ ∧
        Real.tanh |((x : ℂ) - Complex.I * (ellipK' k / 2)).re| ≤
          ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k / 2))‖ ∧
        Real.tanh |((x : ℂ) - Complex.I * (ellipK' k / 2)).re| <
          ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k / 2))‖)
  full_strip_boundary_ge_tanh :
    ∀ x : ℝ, jacobiSn k (x : ℂ) ≠ 0 →
      (1 < ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k : ℂ))‖ ∧
        Real.tanh |((x : ℂ) + Complex.I * (ellipK' k : ℂ)).re| ≤
          ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k : ℂ))‖ ∧
        Real.tanh |((x : ℂ) + Complex.I * (ellipK' k : ℂ)).re| <
          ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k : ℂ))‖) ∧
      (1 < ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k : ℂ))‖ ∧
        Real.tanh |((x : ℂ) - Complex.I * (ellipK' k : ℂ)).re| ≤
          ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k : ℂ))‖ ∧
        Real.tanh |((x : ℂ) - Complex.I * (ellipK' k : ℂ)).re| <
          ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k : ℂ))‖)

theorem jacobiSnStripHyp_of_pos_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    JacobiSnStripHyp k :=
  ⟨hk0, hk1, jacobiSn_differentiableOn_strip hk0 hk1,
    jacobiSn_half_strip_boundary_ge_tanh hk0 hk1,
    jacobiSn_full_strip_boundary_ge_tanh hk0 hk1⟩

theorem jacobiSnStripHyp_gap {d L_t : ℝ}
    (hd : 0.494216 ≤ d ∧ d < 0.785398) (hL : 0 < L_t) :
    JacobiSnStripHyp (Real.tanh (Real.pi * L_t / (8 * d))) := by
  have hd_pos : 0 < d := by linarith [hd.1]
  have hL_pos : 0 < L_t := hL
  have hu_pos : 0 < Real.pi * L_t / (8 * d) :=
    div_pos (mul_pos Real.pi_pos hL_pos) (mul_pos (by norm_num) hd_pos)
  have hk0 : 0 < Real.tanh (Real.pi * L_t / (8 * d)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hu_pos) (Real.cosh_pos _)
  have hk1 : Real.tanh (Real.pi * L_t / (8 * d)) < 1 := Real.tanh_lt_one _
  exact jacobiSnStripHyp_of_pos_lt_one hk0 hk1

private lemma norm_jacobiSn_add_two_K_nat {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (w : ℂ)
    (n : ℕ) :
    ‖jacobiSn k (w + (n : ℂ) * (2 * (ellipK k : ℂ)))‖ = ‖jacobiSn k w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep : w + ((n + 1 : ℕ) : ℂ) * (2 * (ellipK k : ℂ)) =
          (w + (n : ℂ) * (2 * (ellipK k : ℂ))) + 2 * (ellipK k : ℂ) := by
        push_cast
        ring
      rw [hstep, jacobiSn_add_two_K hk0 hk1, norm_neg, ih]

private lemma norm_jacobiSn_add_two_K_int {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (w : ℂ)
    (m : ℤ) :
    ‖jacobiSn k (w + (m : ℂ) * (2 * (ellipK k : ℂ)))‖ = ‖jacobiSn k w‖ := by
  by_cases hm : 0 ≤ m
  · have hcast : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by
      exact_mod_cast (Int.toNat_of_nonneg hm)
    rw [← hcast]
    exact norm_jacobiSn_add_two_K_nat hk0 hk1 w m.toNat
  · have hmlt : m < 0 := lt_of_not_ge hm
    let n : ℕ := (-m).toNat
    have hn : (n : ℂ) = -(m : ℂ) := by
      have hni : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hni
    have hnat := norm_jacobiSn_add_two_K_nat hk0 hk1
      (w + (m : ℂ) * (2 * (ellipK k : ℂ))) n
    have hA : (w + (m : ℂ) * (2 * (ellipK k : ℂ))) +
        (n : ℂ) * (2 * (ellipK k : ℂ)) = w := by
      rw [hn]
      ring
    rw [hA] at hnat
    exact hnat.symm

private lemma exists_int_two_mul_reduce {K x : ℝ} (hK : 0 < K) :
    ∃ m : ℤ, 0 ≤ x + (m : ℝ) * (2 * K) ∧ x + (m : ℝ) * (2 * K) ≤ 2 * K := by
  set T : ℝ := 2 * K with hT
  have hTpos : 0 < T := by rw [hT]; linarith
  let m : ℤ := -⌊x / T⌋
  refine ⟨m, ?_, ?_⟩
  · have hfloor : (⌊x / T⌋ : ℝ) ≤ x / T := Int.floor_le (x / T)
    have hmul : (⌊x / T⌋ : ℝ) * T ≤ x := by
      have := mul_le_mul_of_nonneg_right hfloor hTpos.le
      rwa [div_mul_cancel₀ x hTpos.ne'] at this
    have hm : (m : ℝ) = -(⌊x / T⌋ : ℝ) := by simp [m]
    rw [hm]
    have hrw : x + (-(⌊x / T⌋ : ℝ)) * T = x - (⌊x / T⌋ : ℝ) * T := by ring
    rw [hrw]
    linarith
  · have hfloor : x / T < (⌊x / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / T)
    have hmul : x < ((⌊x / T⌋ : ℝ) + 1) * T := by
      have := mul_lt_mul_of_pos_right hfloor hTpos
      rwa [div_mul_cancel₀ x hTpos.ne'] at this
    have hm : (m : ℝ) = -(⌊x / T⌋ : ℝ) := by simp [m]
    rw [hm]
    have hrw : x + (-(⌊x / T⌋ : ℝ)) * T = x - (⌊x / T⌋ : ℝ) * T := by ring
    rw [hrw]
    nlinarith [hmul, hT]

private lemma isPreconnected_imag_abs_lt (K' : ℝ) :
    IsPreconnected {z : ℂ | |z.im| < K'} := by
  have hconv : Convex ℝ {z : ℂ | |z.im| < K'} := by
    intro x hx y hy a b ha hb hab
    change |x.im| < K' at hx
    change |y.im| < K' at hy
    change |(a • x + b • y).im| < K'
    have hlin : (a • x + b • y).im = a * x.im + b * y.im := by
      rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.mul_im]
      simp
    rw [hlin]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * K' + b * K' := by
          rcases eq_or_lt_of_le ha with ha0 | hapos
          · have hb1 : b = 1 := by linarith
            subst ha0
            subst hb1
            simp [hy]
          · have h1 : a * |x.im| < a * K' := mul_lt_mul_of_pos_left hx hapos
            have h2 : b * |y.im| ≤ b * K' := mul_le_mul_of_nonneg_left hy.le hb
            linarith
      _ = K' := by rw [← add_mul, hab, one_mul]
  exact hconv.isPreconnected

/-- Explicit `theta3(0,q)/theta2(0,q)` upper-bound constant for `jacobiSn k` on the
closed half-strip `|Im w| ≤ K'(k)/2`. -/
noncomputable def M_jacobiSn (k : ℝ) : ℝ :=
  (theta3 0 (nome k)).re / (theta2 0 (nome k)).re

lemma M_jacobiSn_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : 0 < M_jacobiSn k := by
  unfold M_jacobiSn
  have hq0 := (nome_mem_Ioo hk0 hk1).1
  have hq1 := (nome_mem_Ioo hk0 hk1).2
  exact div_pos (theta3_zero_pos hq0 hq1).1 (theta2_zero_pos hq0 hq1).1

lemma M_jacobiSn_gt_one {k : ℝ} (hstrip : JacobiSnStripHyp k) : 1 < M_jacobiSn k := by
  have hk0 := hstrip.k_pos
  have hk1 := hstrip.k_lt_one
  have hb := (hstrip.half_strip_boundary_ge_tanh 0).1.1
  have hn := (jacobiSn_half_strip_boundary_norm hk0 hk1 0).1
  change 1 < (theta3 0 (nome k)).re / (theta2 0 (nome k)).re
  linarith [hb, hn]

/-- Maximum-modulus bound for `jacobiSn k` on the closed half-strip
`|Im w| ≤ K'(k)/2`: `‖sn(w | k)‖ ≤ theta3(0,q)/theta2(0,q)`. -/
theorem jacobiSn_bound_on_half_strip {k : ℝ} (hstrip : JacobiSnStripHyp k) {w : ℂ}
    (hw : |w.im| ≤ ellipK' k / 2) :
    ‖jacobiSn k w‖ ≤ M_jacobiSn k := by
  have hk0 := hstrip.k_pos
  have hk1 := hstrip.k_lt_one
  have hKpos : 0 < ellipK k := ellipK_pos hk0.le hk1
  have hK'pos : 0 < ellipK' k := ellipK'_pos hk0 hk1
  set M : ℝ := M_jacobiSn k with hMdef
  have hMgt : 1 < M := M_jacobiSn_gt_one hstrip
  let S0 : Set ℂ := {z : ℂ | z.re ∈ Set.Icc 0 (2 * ellipK k) ∧ |z.im| ≤ ellipK' k / 2}
  have hS0_nonempty : S0.Nonempty := by
    refine ⟨0, ?_⟩
    constructor
    · simp [hKpos.le]
    · simp
      linarith [hK'pos]
  have hS0_closed : IsClosed S0 := by
    have h1 : IsClosed {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) (2 * ellipK k)} :=
      isClosed_Icc.preimage Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.im ∈ Set.Icc (-(ellipK' k / 2)) (ellipK' k / 2)} :=
      isClosed_Icc.preimage Complex.continuous_im
    have h12 : IsClosed ({z : ℂ | z.re ∈ Set.Icc (0 : ℝ) (2 * ellipK k)} ∩
        {z : ℂ | z.im ∈ Set.Icc (-(ellipK' k / 2)) (ellipK' k / 2)}) := h1.inter h2
    convert h12 using 1
    ext z
    simp [S0, abs_le]
  have hS0_bounded : Bornology.IsBounded S0 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨2 * ellipK k + ellipK' k / 2, ?_⟩
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |z.re| ≤ 2 * ellipK k := by
      rw [abs_of_nonneg hz.1.1]
      exact hz.1.2
    have him : |z.im| ≤ ellipK' k / 2 := hz.2
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 2 * ellipK k + ellipK' k / 2 := add_le_add hre him
  have hcompact : IsCompact S0 :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS0_closed, hS0_bounded⟩
  have hsub_strip : S0 ⊆ {z : ℂ | |z.im| < ellipK' k} := by
    intro z hz
    change |z.im| < ellipK' k
    have hhalf : ellipK' k / 2 < ellipK' k := by linarith
    linarith [hz.2]
  have hcont_norm : ContinuousOn (fun z : ℂ => ‖jacobiSn k z‖) S0 :=
    ((hstrip.differentiableOn_strip.mono hsub_strip).continuousOn).norm
  obtain ⟨z0, hz0S0, hz0max⟩ := hcompact.exists_isMaxOn hS0_nonempty hcont_norm
  have hbound_S0 : ∀ z ∈ S0, ‖jacobiSn k z‖ ≤ M := by
    intro z hz
    have hle := hz0max hz
    have hle' : ‖jacobiSn k z‖ ≤ ‖jacobiSn k z0‖ := hle
    by_contra hnot
    have hzgt : M < ‖jacobiSn k z0‖ := by
      have hgt : M < ‖jacobiSn k z‖ := not_le.mp hnot
      linarith [hle']
    have hz0_im_lt : |z0.im| < ellipK' k / 2 := by
      by_contra hge
      have hge' : ellipK' k / 2 ≤ |z0.im| := le_of_not_gt hge
      have him_eq : |z0.im| = ellipK' k / 2 := le_antisymm hz0S0.2 hge'
      have hboundary : ‖jacobiSn k z0‖ = M := by
        rcases (abs_eq (by positivity : (0 : ℝ) ≤ ellipK' k / 2)).mp him_eq with h | h
        · have hz_eq : z0 = (z0.re : ℂ) + Complex.I * (ellipK' k / 2) := by
            apply Complex.ext
            · simp
            · rw [Complex.add_im, Complex.mul_im]
              simp [h]
          rw [hz_eq]
          rw [hMdef]
          exact (jacobiSn_half_strip_boundary_norm hk0 hk1 z0.re).1
        · have hz_eq : z0 = (z0.re : ℂ) - Complex.I * (ellipK' k / 2) := by
            apply Complex.ext
            · simp
            · rw [Complex.sub_im, Complex.mul_im]
              simp [h]
          rw [hz_eq]
          rw [hMdef]
          exact (jacobiSn_half_strip_boundary_norm hk0 hk1 z0.re).2
      linarith
    let z1 : ℂ := if z0.re = 2 * ellipK k then z0 - 2 * (ellipK k : ℂ) else z0
    have hz1_re_nonneg : 0 ≤ z1.re := by
      dsimp [z1]
      split_ifs with h
      · simp [h]
      · exact hz0S0.1.1
    have hz1_re_lt : z1.re < 2 * ellipK k := by
      dsimp [z1]
      split_ifs with h
      · simp [h]
        linarith [hKpos]
      · exact lt_of_le_of_ne hz0S0.1.2 h
    have hz1_im : z1.im = z0.im := by
      dsimp [z1]
      split_ifs <;> simp
    have hz1_norm : ‖jacobiSn k z1‖ = ‖jacobiSn k z0‖ := by
      dsimp [z1]
      split_ifs with h
      · have hadd := jacobiSn_add_two_K hk0 hk1 (z0 - 2 * (ellipK k : ℂ))
        have hz0' : z0 - 2 * (ellipK k : ℂ) + 2 * (ellipK k : ℂ) = z0 := by ring
        rw [hz0'] at hadd
        rw [hadd, norm_neg]
      · rfl
    have hz1_im_lt : |z1.im| < ellipK' k / 2 := by
      rw [hz1_im]; exact hz0_im_lt
    let r : ℝ := min ((ellipK' k / 2 - |z1.im|) / 2) (2 * ellipK k - z1.re)
    have hr_pos : 0 < r := by
      have h1 : 0 < (ellipK' k / 2 - |z1.im|) / 2 := by linarith [hz1_im_lt]
      have h2 : 0 < 2 * ellipK k - z1.re := by linarith [hz1_re_lt]
      exact lt_min h1 h2
    have hr_le_im : r ≤ (ellipK' k / 2 - |z1.im|) / 2 := min_le_left _ _
    have hr_le_re : r ≤ 2 * ellipK k - z1.re := min_le_right _ _
    have hball_strip : Metric.ball z1 r ⊆ {u : ℂ | |u.im| < ellipK' k} := by
      intro u hu
      change |u.im| < ellipK' k
      have hdist : ‖u - z1‖ < r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu
      have him_diff : |u.im - z1.im| ≤ ‖u - z1‖ := Complex.abs_im_le_norm (u - z1)
      have him_le : |u.im| ≤ |z1.im| + |u.im - z1.im| := by
        have h := abs_add_le z1.im (u.im - z1.im)
        have heq : z1.im + (u.im - z1.im) = u.im := by ring
        rwa [heq] at h
      have h1 : |u.im| < |z1.im| + r := by linarith
      have h2 : |z1.im| + r ≤ (ellipK' k / 2 + |z1.im|) / 2 := by linarith [hr_le_im]
      have h3 : (ellipK' k / 2 + |z1.im|) / 2 < ellipK' k / 2 := by linarith [hz1_im_lt]
      have h4 : ellipK' k / 2 < ellipK' k := by linarith [hK'pos]
      linarith
    have hball_max : IsMaxOn (norm ∘ jacobiSn k) (Metric.ball z1 r) z1 := by
      intro u hu
      show ‖jacobiSn k u‖ ≤ ‖jacobiSn k z1‖
      have hdist : ‖u - z1‖ < r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu
      have him_diff : |u.im - z1.im| ≤ ‖u - z1‖ := Complex.abs_im_le_norm (u - z1)
      have him_le : |u.im| ≤ |z1.im| + |u.im - z1.im| := by
        have h := abs_add_le z1.im (u.im - z1.im)
        have heq : z1.im + (u.im - z1.im) = u.im := by ring
        rwa [heq] at h
      have hu_im_lt : |u.im| < ellipK' k / 2 := by
        have h1 : |u.im| < |z1.im| + r := by linarith
        have h2 : |z1.im| + r ≤ (ellipK' k / 2 + |z1.im|) / 2 := by linarith [hr_le_im]
        have h3 : (ellipK' k / 2 + |z1.im|) / 2 < ellipK' k / 2 := by linarith [hz1_im_lt]
        linarith
      have hre_diff : |u.re - z1.re| ≤ ‖u - z1‖ := Complex.abs_re_le_norm (u - z1)
      have hu_re_gt : -2 * ellipK k < u.re := by
        have h1 : |u.re - z1.re| < r := lt_of_le_of_lt hre_diff hdist
        have h2 : -(2 * ellipK k - z1.re) ≤ -r := by linarith [hr_le_re]
        have h3 : -(2 * ellipK k - z1.re) < u.re - z1.re := by
          have := (abs_lt.mp h1).1
          linarith
        linarith [hz1_re_nonneg]
      have hu_re_lt : u.re < 2 * ellipK k := by
        have h1 : |u.re - z1.re| < r := lt_of_le_of_lt hre_diff hdist
        have h2 : u.re - z1.re < r := (abs_lt.mp h1).2
        have h3 : u.re < z1.re + r := by linarith
        have h4 : z1.re + r ≤ 2 * ellipK k := by linarith [hr_le_re]
        linarith
      by_cases hu0 : 0 ≤ u.re
      · have huS0 : u ∈ S0 := ⟨⟨hu0, le_of_lt hu_re_lt⟩, le_of_lt hu_im_lt⟩
        have hle : ‖jacobiSn k u‖ ≤ ‖jacobiSn k z0‖ := hz0max huS0
        rw [hz1_norm]
        exact hle
      · have hu_neg : u.re < 0 := lt_of_not_ge hu0
        let u' : ℂ := u + 2 * (ellipK k : ℂ)
        have hu'S0 : u' ∈ S0 := by
          constructor
          · constructor
            · dsimp [u']
              simp
              linarith [hu_re_gt]
            · dsimp [u']
              simp
              linarith [hu_neg]
          · dsimp [u']
            simp
            exact le_of_lt hu_im_lt
        have hsn_u' : jacobiSn k u' = -jacobiSn k u := by
          dsimp [u']
          exact jacobiSn_add_two_K hk0 hk1 u
        have hle' : ‖jacobiSn k u'‖ ≤ ‖jacobiSn k z0‖ := hz0max hu'S0
        rw [hsn_u', norm_neg, ← hz1_norm] at hle'
        exact hle'
    have hball_connected : IsPreconnected (Metric.ball z1 r) := (convex_ball z1 r).isPreconnected
    have hball_diff : DifferentiableOn ℂ (jacobiSn k) (Metric.ball z1 r) :=
      hstrip.differentiableOn_strip.mono hball_strip
    have hconst_ball : Set.EqOn (jacobiSn k) (Function.const ℂ (jacobiSn k z1))
        (Metric.ball z1 r) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hball_connected Metric.isOpen_ball
        hball_diff (Metric.mem_ball_self hr_pos) hball_max
    have hS_open : IsOpen {z : ℂ | |z.im| < ellipK' k} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hS_conn : IsPreconnected {z : ℂ | |z.im| < ellipK' k} :=
      isPreconnected_imag_abs_lt (ellipK' k)
    have hS_analytic : AnalyticOnNhd ℂ (jacobiSn k) {z : ℂ | |z.im| < ellipK' k} :=
      hstrip.differentiableOn_strip.analyticOnNhd hS_open
    have hz1S : z1 ∈ {z : ℂ | |z.im| < ellipK' k} := by
      change |z1.im| < ellipK' k
      linarith [hz1_im_lt, hK'pos]
    have hevent : jacobiSn k =ᶠ[𝓝 z1] Function.const ℂ (jacobiSn k z1) := by
      filter_upwards [Metric.ball_mem_nhds z1 hr_pos] with u hu
      exact hconst_ball hu
    have hglobal : Set.EqOn (jacobiSn k) (Function.const ℂ (jacobiSn k z1))
        {z : ℂ | |z.im| < ellipK' k} :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hS_analytic
        analyticOnNhd_const hS_conn hz1S hevent
    have h0S : (0 : ℂ) ∈ {z : ℂ | |z.im| < ellipK' k} := by
      simp [hK'pos]
    have hbdryS : ((0 : ℂ) + Complex.I * (ellipK' k / 2)) ∈
        {z : ℂ | |z.im| < ellipK' k} := by
      change |((0 : ℂ) + Complex.I * (ellipK' k / 2)).im| < ellipK' k
      have hval : ((0 : ℂ) + Complex.I * (ellipK' k / 2)).im = ellipK' k / 2 := by simp
      rw [hval, abs_of_pos (by linarith [hK'pos])]
      linarith [hK'pos]
    have hzero : jacobiSn k 0 = 0 := jacobiSn_zero hk0 hk1
    have hval_bdry : jacobiSn k ((0 : ℂ) + Complex.I * (ellipK' k / 2)) = 0 := by
      have hb := hglobal hbdryS
      have h0 := hglobal h0S
      calc jacobiSn k ((0 : ℂ) + Complex.I * (ellipK' k / 2))
          = jacobiSn k z1 := hb
        _ = jacobiSn k 0 := h0.symm
        _ = 0 := hzero
    have hgt1 : 1 < ‖jacobiSn k ((0 : ℂ) + Complex.I * (ellipK' k / 2))‖ :=
      (hstrip.half_strip_boundary_ge_tanh 0).1.1
    rw [hval_bdry, norm_zero] at hgt1
    norm_num at hgt1
  obtain ⟨m, hm0, hmK⟩ := exists_int_two_mul_reduce (K := ellipK k) (x := w.re) hKpos
  let w' : ℂ := w + (m : ℂ) * (2 * (ellipK k : ℂ))
  have hw'_re : w'.re = w.re + (m : ℝ) * (2 * ellipK k) := by
    dsimp [w']
    simp
  have hw'_im : w'.im = w.im := by
    dsimp [w']
    simp
  have hw'S0 : w' ∈ S0 := by
    constructor
    · constructor
      · rw [hw'_re]; exact hm0
      · rw [hw'_re]; exact hmK
    · rw [hw'_im]; exact hw
  have hnormw' : ‖jacobiSn k w'‖ = ‖jacobiSn k w‖ := by
    dsimp [w']
    exact norm_jacobiSn_add_two_K_int hk0 hk1 w m
  rw [← hnormw']
  exact hbound_S0 w' hw'S0

/-- Non-constant scaled Jacobi-`sn` multiplier `u ↦ sn(c · u | k)`. -/
noncomputable def jacobiSnMul (k c : ℝ) : ℂ → ℂ := fun u => jacobiSn k ((c : ℂ) * u)

theorem jacobiSnMul_differentiableOn {k c : ℝ} (hstrip : JacobiSnStripHyp k)
    (hc0 : 0 < c) (hcK : c < ellipK' k) :
    DifferentiableOn ℂ (jacobiSnMul k c) {u : ℂ | |u.im| < 1} := by
  unfold jacobiSnMul
  have hlin : Differentiable ℂ (fun u : ℂ => (c : ℂ) * u) :=
    (differentiable_const (c : ℂ)).mul differentiable_id
  have hmap : Set.MapsTo (fun u : ℂ => (c : ℂ) * u) {u : ℂ | |u.im| < 1}
      {w : ℂ | |w.im| < ellipK' k} := by
    intro u hu
    change |u.im| < 1 at hu
    change |((c : ℂ) * u).im| < ellipK' k
    have him : ((c : ℂ) * u).im = c * u.im := by
      rw [Complex.mul_im]
      simp
    rw [him, abs_mul, abs_of_pos hc0]
    have h1 : c * |u.im| < c * 1 := mul_lt_mul_of_pos_left hu hc0
    rw [mul_one] at h1
    linarith
  have hcomp := hstrip.differentiableOn_strip.comp hlin.differentiableOn hmap
  exact hcomp

theorem jacobiSnMul_bound {k c : ℝ} (hstrip : JacobiSnStripHyp k)
    (hc0 : 0 < c) (hcK : c < ellipK' k) :
    ∀ u : ℂ, |u.im| ≤ 1 / 2 → ‖jacobiSnMul k c u‖ ≤ M_jacobiSn k := by
  intro u hu
  unfold jacobiSnMul
  apply jacobiSn_bound_on_half_strip hstrip
  have him : ((c : ℂ) * u).im = c * u.im := by
    rw [Complex.mul_im]
    simp
  rw [him, abs_mul, abs_of_pos hc0]
  have h1 : c * |u.im| ≤ c * (1 / 2) := mul_le_mul_of_nonneg_left hu hc0.le
  have h2 : c * (1 / 2) < ellipK' k / 2 := by linarith [hcK]
  linarith

/-- Canonical Gauss-Legendre hypotheses for `M_t` nodes and weights on
`(-1, 1)`, carrying the Jacobi-`sn` strip hypothesis. -/
structure JacobiSnGLHyp (k : ℝ) (M_t : ℕ) (x w : Fin M_t → ℝ) : Prop where
  strip : JacobiSnStripHyp k
  M_t_ge_ten : 10 ≤ M_t
  x_mono : StrictMono x
  x_mem : ∀ j : Fin M_t, x j ∈ Set.Ioo (-1 : ℝ) 1
  w_pos : ∀ j : Fin M_t, 0 < w j
  w_sum : ∑ j : Fin M_t, w j = 2
  x_exact : ∀ q : ℝ[X], q.natDegree < 2 * M_t →
    (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin M_t, w j * q.eval (x j)

theorem jacobiSnGLHyp_of_rule {k : ℝ} (hstrip : JacobiSnStripHyp k)
    {M_t : ℕ} (hMt : 10 ≤ M_t) {x w : Fin M_t → ℝ}
    (hx_mono : StrictMono x)
    (hx_mem : ∀ j : Fin M_t, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hw_pos : ∀ j : Fin M_t, 0 < w j)
    (hw_sum : ∑ j : Fin M_t, w j = 2)
    (hx_exact : ∀ q : ℝ[X], q.natDegree < 2 * M_t →
      (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin M_t, w j * q.eval (x j)) :
    JacobiSnGLHyp k M_t x w :=
  ⟨hstrip, hMt, hx_mono, hx_mem, hw_pos, hw_sum, hx_exact⟩

theorem exists_jacobiSnGLHyp_gap {d L_t : ℝ}
    (hd : 0.494216 ≤ d ∧ d < 0.785398) (hL : 0 < L_t)
    {M_t : ℕ} (hMt : 10 ≤ M_t) :
    ∃ x w : Fin M_t → ℝ,
      JacobiSnGLHyp (Real.tanh (Real.pi * L_t / (8 * d))) M_t x w := by
  obtain ⟨x, w, hx_mono, hx_mem, hw_pos, hw_sum, hx_exact, _hcheb⟩ :=
    exists_gaussLegendre_rule (by omega : 1 ≤ M_t)
  exact ⟨x, w, jacobiSnGLHyp_of_rule (jacobiSnStripHyp_gap hd hL) hMt
    hx_mono hx_mem hw_pos hw_sum hx_exact⟩

/-- Gauss–Legendre `sinh`-contour error bound with an arbitrary strip-holomorphic,
half-strip-bounded multiplier `h : ℂ → ℂ`, for `M_t ≥ 10` nodes. Uses the full
`ρ ^ (2 * M_t - 1)` decay from `gaussLegendre_sinh_contour_error_bound`. -/
theorem gl_err_of_Mt {k : ℝ} {M_t : ℕ} {U y z M_h : ℝ} {h : ℂ → ℂ}
    {x w : Fin M_t → ℝ}
    (hGL : JacobiSnGLHyp k M_t x w)
    (hU : 1 ≤ U) (hy : 0 < y) (hMh : 0 ≤ M_h)
    (hh : DifferentiableOn ℂ h {u : ℂ | |u.im| < 1})
    (hbd : ∀ u : ℂ, |u.im| ≤ 1 / 2 → ‖h u‖ ≤ M_h) :
    let ρ : ℝ := 1 / U + Real.sqrt (1 + 1 / U ^ 2)
    ‖(∫ u in Set.Ioi (0 : ℝ), sinhContourIntegrand y z h (u : ℂ)) -
      ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) *
        sinhContourIntegrand y z h (((U / 2) * (x j + 1) : ℝ) : ℂ)‖ ≤
      (4 * M_h / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
      (U / 2) * (64 / 15) *
        (2 * M_h * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
        ((ρ - 1) * ρ ^ (2 * M_t - 1)) := by
  exact gaussLegendre_sinh_contour_error_bound (M_t := M_t) hGL.M_t_ge_ten
    (U := U) (y := y) (z := z) (M_h := M_h) hU hy hMh hh hbd
    x w hGL.x_mem hGL.w_pos hGL.w_sum hGL.x_exact

/-- Backward-compatible specialization of `gl_err_of_Mt` for `h ≡ 1`, with the
weakened `ρ ^ 19` denominator. -/
theorem gl_err_of_Mt_one {k : ℝ} {M_t : ℕ} {U y z : ℝ} {x w : Fin M_t → ℝ}
    (hGL : JacobiSnGLHyp k M_t x w) (hU : 1 ≤ U) (hy : 0 < y) :
    let ρ : ℝ := 1 / U + Real.sqrt (1 + 1 / U ^ 2)
    ‖(∫ u in Set.Ioi (0 : ℝ), sinhContourIntegrand y z (fun _ => 1) (u : ℂ)) -
      ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) *
        sinhContourIntegrand y z (fun _ => 1) (((U / 2) * (x j + 1) : ℝ) : ℂ)‖ ≤
      (4 / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
      (U / 2) * (64 / 15) *
        (2 * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
        ((ρ - 1) * ρ ^ 19) := by
  exact gaussLegendre_sinh_contour_error_bound_ge_ten (U := U) (y := y) (z := z)
    hGL.M_t_ge_ten hU hy
    x w hGL.x_mem hGL.w_pos hGL.w_sum hGL.x_exact

theorem gl_err_of_Mt_gap {d L_t : ℝ}
    (hd : 0.494216 ≤ d ∧ d < 0.785398) (hL : 0 < L_t)
    {M_t : ℕ} (hMt : 10 ≤ M_t) {U y z M_h : ℝ} {h : ℂ → ℂ}
    (hU : 1 ≤ U) (hy : 0 < y) (hMh : 0 ≤ M_h)
    (hh : DifferentiableOn ℂ h {u : ℂ | |u.im| < 1})
    (hbd : ∀ u : ℂ, |u.im| ≤ 1 / 2 → ‖h u‖ ≤ M_h) :
    ∃ x w : Fin M_t → ℝ,
      JacobiSnGLHyp (Real.tanh (Real.pi * L_t / (8 * d))) M_t x w ∧
      (let ρ : ℝ := 1 / U + Real.sqrt (1 + 1 / U ^ 2);
       ‖(∫ u in Set.Ioi (0 : ℝ), sinhContourIntegrand y z h (u : ℂ)) -
        ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) *
          sinhContourIntegrand y z h (((U / 2) * (x j + 1) : ℝ) : ℂ)‖ ≤
        (4 * M_h / Real.pi) * Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
        (U / 2) * (64 / 15) *
          (2 * M_h * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
          ((ρ - 1) * ρ ^ (2 * M_t - 1))) := by
  obtain ⟨x, w, hGL⟩ := exists_jacobiSnGLHyp_gap hd hL hMt
  exact ⟨x, w, hGL, gl_err_of_Mt (z := z) hGL hU hy hMh hh hbd⟩

/-- Non-constant Jacobi-`sn`-coupled Gauss–Legendre error bound:
`h(u) = sn(c · u | k)` with `0 < c < K'(k)`, using the half-strip bound
`‖sn w‖ ≤ M_jacobiSn k` from `jacobiSn_bound_on_half_strip`. -/
theorem gl_err_of_Mt_jacobiSn {k : ℝ} {M_t : ℕ} {U y z c : ℝ} {x w : Fin M_t → ℝ}
    (hGL : JacobiSnGLHyp k M_t x w) (hc0 : 0 < c) (hcK : c < ellipK' k)
    (hU : 1 ≤ U) (hy : 0 < y) :
    let ρ : ℝ := 1 / U + Real.sqrt (1 + 1 / U ^ 2)
    ‖(∫ u in Set.Ioi (0 : ℝ), sinhContourIntegrand y z (jacobiSnMul k c) (u : ℂ)) -
      ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) *
        sinhContourIntegrand y z (jacobiSnMul k c)
          (((U / 2) * (x j + 1) : ℝ) : ℂ)‖ ≤
      (4 * M_jacobiSn k / Real.pi) *
          Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
      (U / 2) * (64 / 15) *
        (2 * M_jacobiSn k * Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
        ((ρ - 1) * ρ ^ (2 * M_t - 1)) := by
  exact gl_err_of_Mt (k := k) (M_t := M_t) (U := U) (y := y) (z := z)
    (M_h := M_jacobiSn k) (h := jacobiSnMul k c) hGL hU hy
    (M_jacobiSn_pos hGL.strip.k_pos hGL.strip.k_lt_one).le
    (jacobiSnMul_differentiableOn hGL.strip hc0 hcK)
    (jacobiSnMul_bound hGL.strip hc0 hcK)

theorem gl_err_of_Mt_jacobiSn_gap {d L_t : ℝ}
    (hd : 0.494216 ≤ d ∧ d < 0.785398) (hL : 0 < L_t)
    {M_t : ℕ} (hMt : 10 ≤ M_t) {U y z c : ℝ} (hU : 1 ≤ U) (hy : 0 < y)
    (hc0 : 0 < c)
    (hcK : c < ellipK' (Real.tanh (Real.pi * L_t / (8 * d)))) :
    ∃ x w : Fin M_t → ℝ,
      JacobiSnGLHyp (Real.tanh (Real.pi * L_t / (8 * d))) M_t x w ∧
      (let ρ : ℝ := 1 / U + Real.sqrt (1 + 1 / U ^ 2);
       ‖(∫ u in Set.Ioi (0 : ℝ),
            sinhContourIntegrand y z
              (jacobiSnMul (Real.tanh (Real.pi * L_t / (8 * d))) c) (u : ℂ)) -
          ((U / 2 : ℝ) : ℂ) * ∑ j : Fin M_t, (w j : ℂ) *
            sinhContourIntegrand y z
              (jacobiSnMul (Real.tanh (Real.pi * L_t / (8 * d))) c)
              (((U / 2) * (x j + 1) : ℝ) : ℂ)‖ ≤
        (4 * M_jacobiSn (Real.tanh (Real.pi * L_t / (8 * d))) / Real.pi) *
            Real.exp (-Real.pi * y ^ 2 * U ^ 2 - Real.pi * U) +
        (U / 2) * (64 / 15) *
          (2 * M_jacobiSn (Real.tanh (Real.pi * L_t / (8 * d))) *
            Real.exp (Real.pi * y ^ 2 / 4 + Real.pi * y * |z|)) /
          ((ρ - 1) * ρ ^ (2 * M_t - 1))) := by
  obtain ⟨x, w, hGL⟩ := exists_jacobiSnGLHyp_gap hd hL hMt
  exact ⟨x, w, hGL, gl_err_of_Mt_jacobiSn (z := z) hGL hc0 hcK hU hy⟩

end

end ConformalStripQuadrature.Glue
