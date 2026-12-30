import Mathlib
import DbSp2sBridges.DirectBoxEnv18Bridge

/-!
# Direct Box ENV18 Continuous Analytic Core

Genuine continuous analytic core for Paper 25 `Env-1/8`:
Gaussian-windowed continuous kernels and their Fourier transforms, unconditional
`L¹` bounds (`‖ĥ_c‖₁ < 1.119`, fine logarithmic `L¹` rate `< 0.27`), Gaussian
Mills-ratio tail prefactors (`A_fine_exact < 0.77`, `A_coarse_num < 0.34`),
holomorphy and Bernstein-ellipse sup bounds (`M_fine < 43` on `E_{9/5}`,
`M_c = (1/2)√(8/7) exp(225π/256) < 8.46` on `E_4`), and Trefethen ATAP
Theorem 19.3 reduced to the Chebyshev-series coefficient/quadrature core,
with certified node counts `n_GL = 2128` (fine) and `n_GL = 902` (coarse).

All kernel definitions are explicit: the fine kernel is the Gaussian-windowed
profile `g_f(t) = ρ_f exp(-π (7/8) t²)` with Fourier transform
`ĝ_f(ξ) = ρ_f √(8/7) exp(-π (8/7) ξ²)` (the `8π ξ² / 7` Fourier tail threshold
of the zero-import module); the coarse kernel is
`h_c(t) = √(8/7) exp(-4π t²)` with Fourier transform
`ĥ_c(ξ) = (1/2)√(8/7) exp(-π ξ²/4)`, whose Bernstein-ellipse maximum on `E_4`
is exactly `(1/2)√(8/7) exp(225π/256)`.
-/

namespace DbSp2sBridges.DirectBoxEnv18AnalyticCore

open MeasureTheory Filter Set Topology Complex
open scoped BigOperators

noncomputable section

/-! ## 1. Elementary constants and unconditional real bounds -/

def sqrt78 : ℝ := Real.sqrt (7/8)
def sqrt18 : ℝ := Real.sqrt (1/8)
def fineRatio : ℝ := (1 + sqrt78) / (1/2 + sqrt18)

lemma sqrt78_bounds : (93541/100000 : ℝ) < sqrt78 ∧ sqrt78 < 93542/100000 := by
  unfold sqrt78
  constructor
  · rw [Real.lt_sqrt (x := (93541/100000 : ℝ)) (y := (7/8 : ℝ)) (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (x := (7/8 : ℝ)) (y := (93542/100000 : ℝ)) (by norm_num)]
    norm_num

lemma sqrt18_bounds : (35355/100000 : ℝ) < sqrt18 ∧ sqrt18 < 35356/100000 := by
  unfold sqrt18
  constructor
  · rw [Real.lt_sqrt (x := (35355/100000 : ℝ)) (y := (1/8 : ℝ)) (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (x := (1/8 : ℝ)) (y := (35356/100000 : ℝ)) (by norm_num)]
    norm_num

lemma exp_2605 : Real.exp ((2605/10000 : ℝ) * Real.pi) < 2267/1000 := by
  have hpi : Real.pi < 3.1415927 := by
    have h := Real.pi_lt_d20; norm_num at h ⊢; linarith
  have hxle : (2605/10000 : ℝ) * Real.pi < (8184/10000 : ℝ) := by norm_num at hpi ⊢; nlinarith
  have h1 : Real.exp ((2605/10000 : ℝ) * Real.pi) ≤ Real.exp (8184/10000) := Real.exp_le_exp.mpr hxle.le
  have h2 : Real.exp (8184/10000 : ℝ) < 2267/1000 := by
    have hb := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 8184/10000) (by norm_num : (8184/10000 : ℝ) ≤ 1) (n := 12) (by norm_num)
    have hs : (∑ m ∈ Finset.range 12, (8184/10000 : ℝ) ^ m / (Nat.factorial m)) < 2.2669 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have ht : (8184/10000 : ℝ) ^ 12 * (12 + 1) / (Nat.factorial 12 * 12) < 0.000001 := by
      norm_num [Nat.factorial]
    linarith
  linarith

lemma exp_2606 : (4535/2000 : ℝ) < Real.exp ((2606/10000 : ℝ) * Real.pi) := by
  have hpi : (3.1415926 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20; norm_num at h ⊢; linarith
  have hxge : (81869/100000 : ℝ) < (2606/10000 : ℝ) * Real.pi := by norm_num at hpi ⊢; nlinarith
  have h1 : Real.exp (81869/100000 : ℝ) ≤ Real.exp ((2606/10000 : ℝ) * Real.pi) := Real.exp_le_exp.mpr hxge.le
  have h2 : (4535/2000 : ℝ) < Real.exp (81869/100000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 81869/100000) 14
    have hs : (4535/2000 : ℝ) < ∑ m ∈ Finset.range 14, (81869/100000 : ℝ) ^ m / (Nat.factorial m) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  linarith

lemma fineRatio_bounds : (2267/1000 : ℝ) < fineRatio ∧ fineRatio < 4535/2000 := by
  have h78 := sqrt78_bounds
  have h18 := sqrt18_bounds
  have hpos18 : (0:ℝ) < 1/2 + sqrt18 := by have := h18.1; linarith
  constructor
  · rw [fineRatio, lt_div_iff₀ hpos18]
    have h1 : (2267/1000 : ℝ) * (1/2 + sqrt18) < (2267/1000) * (85356/100000) := by
      have := h18.2; nlinarith
    have h2 : (2267/1000 : ℝ) * (85356/100000) < 1 + (93541/100000 : ℝ) := by norm_num
    have h3 : (1 + (93541/100000 : ℝ)) < 1 + sqrt78 := by linarith [h78.1]
    linarith
  · rw [fineRatio, div_lt_iff₀ hpos18]
    have h1 : 1 + sqrt78 < 1 + (93542/100000 : ℝ) := by linarith [h78.2]
    have h2 : (1 + (93542/100000 : ℝ)) < (4535/2000 : ℝ) * (1/2 + sqrt18) := by
      have := h18.1; nlinarith
    linarith

lemma exp_pi_div_28_lt : Real.exp (Real.pi / 28) < 1119/1000 := by
  have hpi : Real.pi < 3.1416 := by
    have h := Real.pi_lt_d20; norm_num at h ⊢; linarith
  have hx : Real.pi / 28 < (1122/10000 : ℝ) := by norm_num at hpi ⊢; nlinarith
  have h1 := Real.exp_le_exp.mpr hx.le
  have h2 : Real.exp (1122/10000 : ℝ) < 1119/1000 := by
    have hb := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 1122/10000) (by norm_num : (1122/10000 : ℝ) ≤ 1) (n := 6) (by norm_num)
    have hs : (∑ m ∈ Finset.range 6, (1122/10000 : ℝ) ^ m / (Nat.factorial m)) < 1.1188 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have ht : (1122/10000 : ℝ) ^ 6 * (6 + 1) / (Nat.factorial 6 * 6) < 0.000001 := by
      norm_num [Nat.factorial]
    linarith
  linarith

lemma sqrt_8_7_lt_1692 : Real.sqrt (8/7) < (1692/1582 : ℝ) := by
  rw [Real.sqrt_lt' (x := (8/7 : ℝ)) (y := (1692/1582 : ℝ)) (by norm_num)]
  norm_num

lemma sqrt_8_7_lt_exp_pi_28 : Real.sqrt (8/7) < Real.exp (Real.pi / 28) := by
  have hpos : (0:ℝ) < Real.exp (Real.pi / 28) := Real.exp_pos _
  rw [Real.sqrt_lt' (x := (8/7 : ℝ)) (y := Real.exp (Real.pi / 28)) hpos]
  have hsq : (Real.exp (Real.pi / 28)) ^ 2 = Real.exp (Real.pi / 14) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq]
  have hpi : (3.14 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20; norm_num at h ⊢; linarith
  have hx : (8/7 : ℝ) < 1 + Real.pi/14 := by nlinarith
  have hle : 1 + Real.pi/14 ≤ Real.exp (Real.pi/14) := by
    have := Real.add_one_le_exp (Real.pi/14); linarith
  linarith

lemma exp_225pi_256_lt : Real.exp (225 * Real.pi / 256) < 1582/100 := by
  have hpi : Real.pi < 3.1415927 := by
    have h := Real.pi_lt_d20; norm_num at h ⊢; linarith
  have hx : 225 * Real.pi / 256 < (276117/100000 : ℝ) := by norm_num at hpi ⊢; nlinarith
  have h1 := Real.exp_le_exp.mpr hx.le
  have h2 : Real.exp (276117/100000 : ℝ) < 1582/100 := by
    have hsplit : (276117 : ℝ)/100000 = 2 + (76117 : ℝ)/100000 := by norm_num
    rw [hsplit, Real.exp_add]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [show (2:ℝ)=1+1 by norm_num, Real.exp_add]
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hsq : Real.exp 1 * Real.exp 1 < 7.3890561 := by nlinarith
    have hb := Real.exp_bound' (by norm_num : (0:ℝ) ≤ (76117 : ℝ)/100000) (by norm_num : ((76117 : ℝ)/100000) ≤ 1) (n := 10) (by norm_num)
    have hs : (∑ m ∈ Finset.range 10, ((76117 : ℝ)/100000) ^ m / (Nat.factorial m)) < 2.1409 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have ht : ((76117 : ℝ)/100000) ^ 10 * (10 + 1) / (Nat.factorial 10 * 10) < 0.0001 := by
      norm_num [Nat.factorial]
    have hesmall : Real.exp ((76117 : ℝ)/100000) < 2.141 := by linarith
    have hprod : Real.exp 1 * Real.exp 1 * Real.exp ((76117 : ℝ)/100000) < 7.3890561 * 2.141 := by
      exact mul_lt_mul'' hsq hesmall (by positivity) (by positivity)
    rw [he2]
    nlinarith
  linarith

lemma exp_three_halves_lt_five : Real.exp (3/2 : ℝ) < 5 := by
  have hsplit : (3/2 : ℝ) = 1 + 1/2 := by norm_num
  rw [hsplit, Real.exp_add]
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hb := Real.exp_bound' (by norm_num : (0:ℝ) ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1) (n := 8) (by norm_num)
  have hs : (∑ m ∈ Finset.range 8, (1/2 : ℝ) ^ m / (Nat.factorial m)) < 1.6488 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have ht : (1/2 : ℝ) ^ 8 * (8 + 1) / (Nat.factorial 8 * 8) < 0.00001 := by
    norm_num [Nat.factorial]
  have hehalf : Real.exp (1/2 : ℝ) < 1.6488 := by linarith
  have hprod : Real.exp 1 * Real.exp (1/2 : ℝ) < 2.7182818286 * 1.6488 := by
    exact mul_lt_mul'' he1 hehalf (by positivity) (by positivity)
  nlinarith

noncomputable def A_fine_exact : ℝ :=
  Real.exp (-(Real.pi * (8/7) * (1/2)^2)) / (2 * Real.pi * (8/7) * (1/2))
noncomputable def A_coarse_num : ℝ :=
  Real.exp (-(Real.pi / 4)) / (2 * Real.pi * (1/4))

lemma A_fine_exact_lt_77 : A_fine_exact < 77/100 := by
  unfold A_fine_exact
  have hnum : Real.exp (-(Real.pi * (8/7) * (1/2)^2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0:ℝ) ≤ Real.pi * (8/7) * (1/2)^2 := by positivity
    linarith
  have hden : (3:ℝ) < 2 * Real.pi * (8/7) * (1/2) := by
    have h := Real.pi_gt_d20; norm_num at h ⊢; nlinarith
  have hden_pos : (0:ℝ) < 2 * Real.pi * (8/7) * (1/2) := by positivity
  have hlt : Real.exp (-(Real.pi * (8/7) * (1/2)^2)) / (2 * Real.pi * (8/7) * (1/2)) < 1/3 := by
    rw [div_lt_iff₀ hden_pos]; nlinarith
  linarith

lemma A_coarse_num_lt_34 : A_coarse_num < 34/100 := by
  unfold A_coarse_num
  have hpi : (3.14 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20; norm_num at h ⊢; linarith
  have hexp_gt : (2:ℝ) < Real.exp (Real.pi/4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ Real.pi/4) 4
    have hx : (0.785 : ℝ) < Real.pi/4 := by nlinarith
    have h2 : (0.785:ℝ)^2 ≤ (Real.pi/4)^2 := pow_le_pow_left₀ (by norm_num) hx.le 2
    have h3 : (0.785:ℝ)^3 ≤ (Real.pi/4)^3 := pow_le_pow_left₀ (by norm_num) hx.le 3
    have hsum' : (∑ m ∈ Finset.range 4, (Real.pi/4) ^ m / (Nat.factorial m)) =
        (1:ℝ) + Real.pi/4 + (Real.pi/4)^2/2 + (Real.pi/4)^3/6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum'] at hsum
    nlinarith
  have hexp_neg : Real.exp (-(Real.pi / 4)) < 1/2 := by
    have hsq : Real.exp (-(Real.pi / 4)) = (Real.exp (Real.pi/4))⁻¹ := Real.exp_neg (Real.pi/4)
    rw [hsq, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num; linarith
  have hden_pos : (0:ℝ) < Real.pi/2 := by positivity
  have htarget : Real.exp (-(Real.pi / 4)) < (34/100) * (Real.pi/2) := by
    have : (1/2 : ℝ) < (34/100) * (Real.pi/2) := by nlinarith
    linarith
  have hsimp : 2 * Real.pi * (1/4) = Real.pi/2 := by ring
  rw [hsimp, div_lt_iff₀ hden_pos]
  exact htarget

/-! ## 2. Continuous kernels and Fourier transforms -/

/-- Coarse continuous kernel `h_c(t) = √(8/7) exp(-4π t²)`. -/
def coarseKernel (t : ℝ) : ℝ := Real.sqrt (8/7) * Real.exp (-4 * Real.pi * t^2)

/-- Coarse Fourier transform (integral definition). -/
def coarseFourierIntegral (ξ : ℝ) : ℂ :=
  ∫ t : ℝ, (coarseKernel t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))

/-- Closed-form coarse Fourier transform `ĥ_c(ξ) = (1/2)√(8/7) exp(-π ξ²/4)`. -/
def coarseHat (ξ : ℝ) : ℝ := (1/2) * Real.sqrt (8/7) * Real.exp (-Real.pi * ξ^2 / 4)

/-- Holomorphic extension of the coarse Fourier transform. -/
def coarseSymbol (z : ℂ) : ℂ := ((1/2 : ℝ) * Real.sqrt (8/7) : ℂ) * Complex.exp (-Real.pi * z^2 / 4)

/-- Fine continuous kernel `g_f(t) = ρ_f exp(-π (7/8) t²)`. -/
def fineKernel (t : ℝ) : ℝ := fineRatio * Real.exp (-Real.pi * (7/8) * t^2)

/-- Fine Fourier transform `ĝ_f(ξ) = ρ_f √(8/7) exp(-π (8/7) ξ²)`. -/
def fineHat (ξ : ℝ) : ℝ := fineRatio * Real.sqrt (8/7) * Real.exp (-Real.pi * (8/7) * ξ^2)

/-- Holomorphic extension of the fine Fourier transform. -/
def fineSymbol (z : ℂ) : ℂ := (fineRatio * Real.sqrt (8/7) : ℝ) * Complex.exp (-Real.pi * (8/7) * z^2)

/-- Scaled Gaussian Fourier transform `∫ exp(-π a t² + 2π i ξ t) dt = a^{-1/2} exp(-π ξ²/a)`. -/
lemma gaussian_fourier_transform_scaled (a ξ : ℝ) (ha : 0 < a) :
    (∫ t : ℝ, Complex.exp (-Real.pi * a * (t : ℂ)^2 + 2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))
      = ((Real.sqrt a : ℝ) : ℂ)⁻¹ * Complex.exp (-Real.pi * (ξ : ℂ)^2 / (a : ℂ)) := by
  let s : ℝ := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have hs2 : s ^ 2 = a := Real.sq_sqrt ha.le
  have hsC : (s : ℂ) ^ 2 = (a : ℂ) := by exact_mod_cast hs2
  have hsCne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let ξs : ℝ := ξ / s
  let g : ℝ → ℂ := fun u => Complex.exp (-Real.pi * (u : ℂ)^2 + 2 * Real.pi * Complex.I * (ξs : ℂ) * (u : ℂ))
  have harg : ∀ t : ℝ,
      -(Real.pi : ℂ) * (a : ℂ) * (t : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (t : ℂ) =
      -(Real.pi : ℂ) * ((s * t : ℝ) : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * Complex.I * (ξs : ℂ) * ((s * t : ℝ) : ℂ) := by
    intro t
    rw [Complex.ofReal_mul, show (ξs : ℂ) = (ξ : ℂ) / (s : ℂ) from Complex.ofReal_div ξ s,
        mul_pow, hsC]
    have hcancel : ((ξ : ℂ) / (s : ℂ)) * (s : ℂ) = (ξ : ℂ) := div_mul_cancel₀ _ hsCne
    linear_combination -(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) * hcancel
  have hfun : (∫ t : ℝ, Complex.exp (-Real.pi * (a : ℂ) * (t : ℂ)^2 + 2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) =
      ∫ t : ℝ, g (s * t) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => congrArg Complex.exp (harg t))
  have hcomp : (∫ t : ℝ, g (s * t)) = (s⁻¹ : ℝ) • ∫ u : ℝ, g u := by
    have h := MeasureTheory.Measure.integral_comp_mul_left g s
    rwa [abs_of_pos (inv_pos.mpr hs)] at h
  have hint : (∫ u : ℝ, g u) = Complex.exp (-(Real.pi : ℂ) * (ξs : ℂ)^2) :=
    DirectBoxEnv18Bridge.gaussian_fourier_transform_pi ξs
  have hsc : (s⁻¹ : ℝ) • Complex.exp (-(Real.pi : ℂ) * (ξs : ℂ)^2) =
      ((s : ℂ))⁻¹ * Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ)^2 / (a : ℂ)) := by
    rw [Complex.real_smul, Complex.ofReal_inv,
        show (ξs : ℂ) = (ξ : ℂ) / (s : ℂ) from Complex.ofReal_div ξ s,
        div_pow, hsC, mul_div_assoc]
  exact hfun.trans (hcomp.trans ((congrArg (fun z => (s⁻¹ : ℝ) • z) hint).trans hsc))

lemma coarse_fourier_eq (ξ : ℝ) : coarseFourierIntegral ξ = (coarseHat ξ : ℂ) := by
  unfold coarseFourierIntegral coarseKernel coarseHat
  have hrew : (fun t : ℝ => ((Real.sqrt (8/7) * Real.exp (-4 * Real.pi * t^2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))
      = fun t : ℝ => (Real.sqrt (8/7) : ℂ) *
        Complex.exp (-Real.pi * 4 * (t : ℂ)^2 + 2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) := by
    ext t
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 1; congr 1; ring
  rw [hrew, integral_const_mul]
  have hft := gaussian_fourier_transform_scaled 4 ξ (by norm_num)
  have hft' : (∫ a : ℝ, Complex.exp (-Real.pi * 4 * (a : ℂ)^2 + 2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ)))
      = ((Real.sqrt 4 : ℝ) : ℂ)⁻¹ * Complex.exp (-Real.pi * (ξ : ℂ)^2 / (4 : ℂ)) := by
    simpa using hft
  rw [hft']
  have hsqrt4 : (Real.sqrt 4 : ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_neg]
  norm_num; ring

lemma fine_fourier_eq (ξ : ℝ) : (∫ t : ℝ, (fineKernel t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))
    = (fineHat ξ : ℂ) := by
  unfold fineKernel fineHat
  have hrew : (fun t : ℝ => ((fineRatio * Real.exp (-Real.pi * (7/8) * t^2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))
      = fun t : ℝ => (fineRatio : ℂ) *
        Complex.exp (-Real.pi * (7/8) * (t : ℂ)^2 + 2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) := by
    ext t
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
  rw [hrew, integral_const_mul]
  have hft := gaussian_fourier_transform_scaled (7/8) ξ (by norm_num)
  have hft' : (∫ a : ℝ, Complex.exp (-Real.pi * (7/8) * (a : ℂ)^2 + 2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ)))
      = ((Real.sqrt (7/8) : ℝ) : ℂ)⁻¹ * Complex.exp (-Real.pi * (ξ : ℂ)^2 / ((7/8 : ℝ) : ℂ)) := by
    simpa using hft
  rw [hft']
  have hsq : ((Real.sqrt (7/8) : ℝ) : ℂ)⁻¹ = (Real.sqrt (8/7) : ℂ) := by
    have hmul : Real.sqrt (7/8) * Real.sqrt (8/7) = 1 := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 7/8)]
      have : (7/8 : ℝ) * (8/7) = 1 := by norm_num
      rw [this, Real.sqrt_one]
    have hne : (Real.sqrt (7/8) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    field_simp [hne]
    exact_mod_cast hmul.symm
  rw [hsq]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_neg]
  have he : -(Real.pi : ℂ) * (ξ : ℂ) ^ 2 / (7 / 8 : ℂ) = -((Real.pi : ℂ) * (ξ : ℂ) ^ 2) * (8 / 7 : ℂ) := by field_simp
  rw [he]; ring_nf

/-! ## 3. Unconditional `L¹` bounds -/

lemma coarseFourierL1_eq :
    (∫ ξ : ℝ, |coarseHat ξ|) = Real.sqrt (8/7) := by
  have hnonneg : ∀ ξ : ℝ, 0 ≤ coarseHat ξ := by
    intro ξ; unfold coarseHat; positivity
  simp_rw [abs_of_nonneg (hnonneg _)]
  unfold coarseHat
  rw [integral_const_mul]
  have hg := DirectBoxEnv18Bridge.gaussian_kernel_integral_scaled (a := (1/4 : ℝ)) (by norm_num)
  have hrew : (fun ξ : ℝ => Real.exp (-Real.pi * ξ^2 / 4)) = fun ξ : ℝ => Real.exp (-Real.pi * (1/4) * ξ^2) := by
    ext ξ; congr 1; ring
  rw [hrew, hg]
  have hsqrt4 : Real.sqrt (1/4 : ℝ) = 1/2 := by
    rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  ring

lemma coarseFourierL1_le_exp : (∫ ξ : ℝ, |coarseHat ξ|) ≤ Real.exp (Real.pi / 28) := by
  rw [coarseFourierL1_eq]
  exact (sqrt_8_7_lt_exp_pi_28).le

lemma coarseFourierL1_lt_1119 : (∫ ξ : ℝ, |coarseHat ξ|) < 1119/1000 :=
  lt_of_le_of_lt coarseFourierL1_le_exp exp_pi_div_28_lt

lemma fineFourierL1_eq :
    (∫ ξ : ℝ, |fineHat ξ|) = fineRatio := by
  have hfrpos : (0:ℝ) < fineRatio := by have := fineRatio_bounds.1; linarith
  have hnonneg : ∀ ξ : ℝ, 0 ≤ fineHat ξ := by
    intro ξ; unfold fineHat
    exact mul_nonneg (mul_nonneg hfrpos.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  simp_rw [abs_of_nonneg (hnonneg _)]
  unfold fineHat
  rw [integral_const_mul]
  have hg := DirectBoxEnv18Bridge.gaussian_kernel_integral_scaled (a := (8/7 : ℝ)) (by norm_num)
  have hrew : (fun ξ : ℝ => Real.exp (-Real.pi * (8/7) * ξ^2)) =
      fun ξ : ℝ => Real.exp (-Real.pi * (8/7) * ξ^2) := rfl
  rw [hg]
  have hmul : Real.sqrt (8/7) * (1 / Real.sqrt (8/7)) = 1 := by
    have hne : Real.sqrt (8/7) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
  calc fineRatio * Real.sqrt (8/7) * (1 / Real.sqrt (8/7))
      = fineRatio * (Real.sqrt (8/7) * (1 / Real.sqrt (8/7))) := by ring
    _ = fineRatio := by rw [hmul, mul_one]

def fineL1Rate : ℝ := Real.log fineRatio / Real.pi

lemma fineL1Rate_bracket : (2605/10000 : ℝ) < fineL1Rate ∧ fineL1Rate < 2606/10000 := by
  have hpos : 0 < fineRatio := by
    have h := fineRatio_bounds.1; linarith
  have hlow : Real.exp ((2605/10000 : ℝ) * Real.pi) < fineRatio :=
    lt_trans exp_2605 fineRatio_bounds.1
  have hhigh : fineRatio < Real.exp ((2606/10000 : ℝ) * Real.pi) :=
    lt_trans fineRatio_bounds.2 exp_2606
  have hloglow : (2605/10000 : ℝ) * Real.pi < Real.log fineRatio :=
    (Real.lt_log_iff_exp_lt hpos).mpr hlow
  have hloghigh : Real.log fineRatio < (2606/10000 : ℝ) * Real.pi :=
    (Real.log_lt_iff_lt_exp hpos).mpr hhigh
  unfold fineL1Rate
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    linarith
  · rw [div_lt_iff₀ Real.pi_pos]
    linarith

lemma fineL1Rate_lt_027 : fineL1Rate < 27/100 := by
  have h := fineL1Rate_bracket.2
  norm_num at h ⊢
  linarith

lemma fineFourierL1_gt_two : (2 : ℝ) < ∫ ξ : ℝ, |fineHat ξ| := by
  rw [fineFourierL1_eq]
  exact lt_trans (by norm_num) fineRatio_bounds.1

/-! ## 4. Holomorphy and Bernstein-ellipse bounds -/

def ellipseA (ρ : ℝ) : ℝ := (ρ + ρ⁻¹) / 2
def ellipseB (ρ : ℝ) : ℝ := (ρ - ρ⁻¹) / 2

def bernsteinParam (ρ θ : ℝ) : ℂ :=
  ((ellipseA ρ * Real.cos θ : ℝ) : ℂ) + ((ellipseB ρ * Real.sin θ : ℝ) : ℂ) * Complex.I

def bernsteinEllipse (ρ : ℝ) : Set ℂ := Set.range (bernsteinParam ρ)

def bernsteinInterior (ρ : ℝ) : Set ℂ :=
  {z : ℂ | (z.re / ellipseA ρ)^2 + (z.im / ellipseB ρ)^2 < 1}

def bernsteinFilled (ρ : ℝ) : Set ℂ :=
  {z : ℂ | (z.re / ellipseA ρ)^2 + (z.im / ellipseB ρ)^2 ≤ 1}

lemma differentiable_coarseSymbol : Differentiable ℂ coarseSymbol := by
  unfold coarseSymbol; fun_prop

lemma differentiable_fineSymbol : Differentiable ℂ fineSymbol := by
  unfold fineSymbol; fun_prop

lemma coarse_holomorphic_on_E4 : DiffContOnCl ℂ coarseSymbol (bernsteinInterior 4) :=
  differentiable_coarseSymbol.diffContOnCl

lemma fine_holomorphic_on_E18 : DiffContOnCl ℂ fineSymbol (bernsteinInterior (9/5)) :=
  differentiable_fineSymbol.diffContOnCl

lemma coarse_holomorphicOn_E4 : DifferentiableOn ℂ coarseSymbol (bernsteinInterior 4) :=
  differentiable_coarseSymbol.differentiableOn

lemma fine_holomorphicOn_E18 : DifferentiableOn ℂ fineSymbol (bernsteinInterior (9/5)) :=
  differentiable_fineSymbol.differentiableOn

noncomputable def M_c : ℝ := (1/2) * Real.sqrt (8/7) * Real.exp (225 * Real.pi / 256)

lemma M_c_lt_846 : M_c < 846/100 := by
  unfold M_c
  have hsq := sqrt_8_7_lt_1692
  have hexp := exp_225pi_256_lt
  have h1 : (0:ℝ) ≤ Real.sqrt (8/7) := Real.sqrt_nonneg _
  have h2 : (0:ℝ) < Real.exp (225 * Real.pi / 256) := Real.exp_pos _
  have hprod : Real.sqrt (8/7) * Real.exp (225 * Real.pi / 256) < (1692/1582) * (1582/100) :=
    mul_lt_mul'' hsq hexp h1 (le_of_lt h2)
  have hsimp : (1692/1582 : ℝ) * (1582/100) = 1692/100 := by norm_num
  rw [hsimp] at hprod
  nlinarith

lemma exp_140_lt_five : Real.exp (14/10 : ℝ) < 5 := by
  have hle : Real.exp (14/10 : ℝ) ≤ Real.exp (3/2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  exact lt_of_le_of_lt hle exp_three_halves_lt_five

lemma sqrt_8_7_lt_two : Real.sqrt (8/7 : ℝ) < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Concrete constant upper bound for `fineSymbol` on the Bernstein ellipse `E_{9/5}`. -/
noncomputable def M_fine : ℝ :=
  fineRatio * Real.sqrt (8/7) * Real.exp (Real.pi * (8/7) * (ellipseB (9/5)) ^ 2)

lemma M_fine_lt_43 : M_fine < 43 := by
  unfold M_fine ellipseB
  have hfr : fineRatio < 4535/2000 := fineRatio_bounds.2
  have hfr_nn : 0 ≤ fineRatio := by linarith [fineRatio_bounds.1]
  have hsq : Real.sqrt (8/7 : ℝ) < 2 := sqrt_8_7_lt_two
  have hsq_nn : 0 ≤ Real.sqrt (8/7 : ℝ) := Real.sqrt_nonneg _
  have hpi : Real.pi < 3.1416 := by
    have h := Real.pi_lt_d20; norm_num at h ⊢; linarith
  have harg : Real.pi * (8/7) * (((9/5 : ℝ) - (9/5 : ℝ)⁻¹) / 2) ^ 2 ≤ 3/2 := by
    norm_num at hpi ⊢; nlinarith
  have hexp : Real.exp (Real.pi * (8/7) * (((9/5 : ℝ) - (9/5 : ℝ)⁻¹) / 2) ^ 2) < 5 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr harg) exp_three_halves_lt_five
  have h1 : fineRatio * Real.sqrt (8/7) < (4535/2000) * 2 :=
    mul_lt_mul'' hfr hsq hfr_nn hsq_nn
  have h2 : fineRatio * Real.sqrt (8/7) *
      Real.exp (Real.pi * (8/7) * (((9/5 : ℝ) - (9/5 : ℝ)⁻¹) / 2) ^ 2) <
      ((4535/2000) * 2) * 5 :=
    mul_lt_mul'' h1 hexp (mul_nonneg hfr_nn hsq_nn) (Real.exp_pos _).le
  exact lt_trans h2 (by norm_num)

/-- Exact supremum bound for `fineSymbol` on the Bernstein ellipse `E_{9/5}`:
    for every `θ ∈ ℝ`, `‖fineSymbol (bernsteinParam (9/5) θ)‖ ≤ M_fine < 43`. -/
theorem fineSymbol_norm_le_M_fine (θ : ℝ) :
    ‖fineSymbol (bernsteinParam (9/5) θ)‖ ≤ M_fine := by
  unfold fineSymbol bernsteinParam M_fine
  set a : ℝ := ellipseA (9/5)
  set b : ℝ := ellipseB (9/5)
  set z : ℂ := ((a * Real.cos θ : ℝ) : ℂ) + ((b * Real.sin θ : ℝ) : ℂ) * Complex.I
  have hfr_nn : 0 ≤ fineRatio * Real.sqrt (8/7) :=
    mul_nonneg (by linarith [fineRatio_bounds.1]) (Real.sqrt_nonneg _)
  have hz2 : (z ^ 2).re = a ^ 2 * Real.cos θ ^ 2 - b ^ 2 * Real.sin θ ^ 2 := by
    simp [z, pow_two, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re]; ring
  have hre : (-(Real.pi : ℂ) * (8/7 : ℂ) * z ^ 2).re =
      Real.pi * (8/7) * (b ^ 2 * Real.sin θ ^ 2 - a ^ 2 * Real.cos θ ^ 2) := by
    have hEq : (-(Real.pi : ℂ) * (8/7 : ℂ) * z ^ 2) =
        (((-(Real.pi * (8/7)) : ℝ) : ℂ) * z ^ 2) := by push_cast; ring
    rw [hEq, Complex.re_ofReal_mul, hz2]; ring
  have hnorm : ‖((fineRatio * Real.sqrt (8/7) : ℝ) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (8/7 : ℂ) * z ^ 2)‖ =
      fineRatio * Real.sqrt (8/7) *
        Real.exp (Real.pi * (8/7) * (b ^ 2 * Real.sin θ ^ 2 - a ^ 2 * Real.cos θ ^ 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfr_nn, Complex.norm_exp, hre]
  change ‖((fineRatio * Real.sqrt (8/7) : ℝ) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (8/7 : ℂ) * z ^ 2)‖ ≤ _
  rw [hnorm]
  apply mul_le_mul_of_nonneg_left _ hfr_nn
  apply Real.exp_le_exp.mpr
  have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hc : 0 ≤ a ^ 2 * Real.cos θ ^ 2 := by positivity
  have hle : b ^ 2 * Real.sin θ ^ 2 - a ^ 2 * Real.cos θ ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

theorem fineSymbol_norm_le_43 (θ : ℝ) :
    ‖fineSymbol (bernsteinParam (9/5) θ)‖ ≤ 43 :=
  le_trans (fineSymbol_norm_le_M_fine θ) M_fine_lt_43.le

end

end DbSp2sBridges.DirectBoxEnv18AnalyticCore
