import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

namespace RieszBlaschkeRay

open Complex Metric Set Filter MeasureTheory
open scoped BigOperators

/-! ## 1. Angular distance, `sinMin`, and `κ₁` constant -/

def angDist (θ ψ : ℝ) : ℝ :=
  |((θ - ψ) - 2 * Real.pi * ⌊(θ - ψ + Real.pi) / (2 * Real.pi)⌋)|

def sinMin (d : ℝ) : ℝ :=
  if d ≤ Real.pi / 2 then Real.sin d else 1

def kappa1 : ℝ := 1 - Real.log (Real.sin (1 / 12))

def A0 (α : ℝ) : ℝ := min 1 (2 * α)

lemma angDist_nonneg (θ ψ : ℝ) : 0 ≤ angDist θ ψ := abs_nonneg _

lemma angDist_le_pi (θ ψ : ℝ) : angDist θ ψ ≤ Real.pi := by
  unfold angDist
  set x := (θ - ψ + Real.pi) / (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo : -Real.pi ≤ (θ - ψ) - 2 * Real.pi * (⌊x⌋ : ℝ) := by
    have : 2 * Real.pi * (⌊x⌋ : ℝ) ≤ θ - ψ + Real.pi := by
      have := mul_le_mul_of_nonneg_left (Int.floor_le x) h2pi.le
      rwa [mul_div_cancel₀ _ h2pi.ne'] at this
    linarith
  have hhi : (θ - ψ) - 2 * Real.pi * (⌊x⌋ : ℝ) < Real.pi := by
    have : θ - ψ + Real.pi < 2 * Real.pi * ((⌊x⌋ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) h2pi
      rwa [mul_div_cancel₀ _ h2pi.ne'] at this
    linarith
  exact abs_le.mpr ⟨hlo, hhi.le⟩

lemma cos_angDist (θ ψ : ℝ) : Real.cos (angDist θ ψ) = Real.cos (θ - ψ) := by
  unfold angDist
  rw [Real.cos_abs]
  have hper := Real.cos_sub_int_mul_two_pi (θ - ψ) ⌊(θ - ψ + Real.pi) / (2 * Real.pi)⌋
  convert hper using 2; ring

lemma angDist_symm (a b : ℝ) : angDist a b = angDist b a := by
  have hcos : Real.cos (angDist a b) = Real.cos (angDist b a) := by
    rw [cos_angDist, cos_angDist, ← Real.cos_neg]; congr 1; ring
  exact Real.strictAntiOn_cos.injOn
    ⟨angDist_nonneg a b, angDist_le_pi a b⟩
    ⟨angDist_nonneg b a, angDist_le_pi b a⟩ hcos

lemma angDist_triangle (a b c : ℝ) : angDist a c ≤ angDist a b + angDist b c := by
  unfold angDist
  set k1 := ⌊(a - b + Real.pi) / (2 * Real.pi)⌋
  set k2 := ⌊(b - c + Real.pi) / (2 * Real.pi)⌋
  set k3 := ⌊(a - c + Real.pi) / (2 * Real.pi)⌋
  set r1 := (a - b) - 2 * Real.pi * (k1 : ℝ)
  set r2 := (b - c) - 2 * Real.pi * (k2 : ℝ)
  set r3 := (a - c) - 2 * Real.pi * (k3 : ℝ)
  have hr3_eq : r3 = (r1 + r2) - 2 * Real.pi * ((k3 - k1 - k2 : ℤ) : ℝ) := by
    simp only [r1, r2, r3, Int.cast_sub]; ring
  set d : ℤ := k3 - k1 - k2
  have hr3_le : |r3| ≤ Real.pi := angDist_le_pi a c
  have hr1_le : |r1| ≤ Real.pi := angDist_le_pi a b
  have hr2_le : |r2| ≤ Real.pi := angDist_le_pi b c
  by_cases hd : d = 0
  · rw [hr3_eq, hd, Int.cast_zero, mul_zero, sub_zero]
    exact abs_add_le r1 r2
  · by_cases hd1 : d = 1
    · have h : r3 = (r1 + r2) - 2 * Real.pi := by rw [hr3_eq, hd1]; norm_num
      rw [h, abs_of_nonpos (by linarith [(abs_le.mp hr1_le).2, (abs_le.mp hr2_le).2])]
      have h1 : 0 ≤ r1 + r2 - Real.pi := by linarith [(abs_le.mp hr3_le).1]
      linarith [(abs_le.mp hr1_le).2, (abs_le.mp hr2_le).2, le_abs_self r1, le_abs_self r2]
    · by_cases hdm1 : d = -1
      · have h : r3 = (r1 + r2) + 2 * Real.pi := by rw [hr3_eq, hdm1]; norm_num
        have hsum_le : r1 + r2 ≤ -Real.pi := by linarith [(abs_le.mp hr3_le).2]
        exact le_trans hr3_le (by linarith [neg_le_abs r1, neg_le_abs r2])
      · exfalso
        have habs_d : (2 : ℝ) ≤ |(d : ℝ)| := by
          have hz : (2 : ℤ) ≤ |d| := by
            rcases le_or_gt 0 d with h | h
            · rw [abs_of_nonneg h]; omega
            · rw [abs_of_neg h]; omega
          exact_mod_cast hz
        have htri : |2 * Real.pi * (d : ℝ)| ≤ |r1 + r2| + |r3| := by
          have : 2 * Real.pi * (d : ℝ) = (r1 + r2) - r3 := by linarith [hr3_eq]
          rw [this]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at htri
        have hsum := le_trans (abs_add_le r1 r2) (add_le_add hr1_le hr2_le)
        nlinarith [Real.pi_pos]

lemma sinMin_pos {d : ℝ} (hd0 : 0 < d) (_hd_pi : d ≤ Real.pi) : 0 < sinMin d := by
  unfold sinMin
  split_ifs with h
  · exact Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
  · exact one_pos

lemma sin_half_le_sinMin {d : ℝ} (hd0 : 0 ≤ d) (_hd_pi : d ≤ Real.pi) :
    Real.sin (d / 2) ≤ sinMin d := by
  unfold sinMin
  split_ifs with h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
  · exact Real.sin_le_one _

lemma sinMin_ge_two_div_pi {d : ℝ} (hd0 : 0 ≤ d) (hα : d ≤ Real.pi / 2) :
    (2 / Real.pi) * d ≤ sinMin d := by
  unfold sinMin
  rw [ite_eq_left hα]
  exact Real.mul_le_sin hd0 hα

lemma log_pi_add_three_halves_le_kappa1 :
    Real.log Real.pi + 3 / 2 ≤ kappa1 := by
  unfold kappa1
  have hsin_pos : 0 < Real.sin (1 / 12 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_d2])
  have hsin_le : Real.sin (1 / 12 : ℝ) ≤ 1 / 12 := Real.sin_le (by norm_num)
  have hprod_le : Real.pi * Real.sin (1 / 12 : ℝ) ≤ 1 / 3 := by
    have := Real.pi_lt_d2
    nlinarith
  have hlog_le : Real.log (Real.pi * Real.sin (1 / 12 : ℝ)) ≤ Real.log (1 / 3 : ℝ) :=
    Real.log_le_log (mul_pos Real.pi_pos hsin_pos) hprod_le
  have hlog3 : (1 / 2 : ℝ) ≤ Real.log 3 := by
    have h := Real.exp_one_lt_d9
    have he_lt : Real.exp (1 / 2 : ℝ) < 3 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 3 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) he_lt
    rw [Real.log_exp] at this
    exact this.le
  rw [Real.log_mul Real.pi_pos.ne' hsin_pos.ne'] at hlog_le
  rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog_le
  have h12 : (1 / 12 : ℝ) = 12⁻¹ := by norm_num
  rw [h12] at hlog_le ⊢
  linarith

lemma log_pi_div_two_alpha_le_kappa1 {α : ℝ} (hα0 : 0 < α) :
    Real.log (Real.pi / (2 * α)) + 3 / 2 ≤ kappa1 + Real.log (1 / A0 α) := by
  unfold A0
  by_cases h2α : 2 * α ≤ 1
  · rw [min_eq_right h2α]
    have hsplit : Real.log (Real.pi / (2 * α)) = Real.log Real.pi + Real.log (1 / (2 * α)) := by
      rw [← Real.log_mul Real.pi_pos.ne' (by positivity)]
      congr 1; ring
    rw [hsplit]
    linarith [log_pi_add_three_halves_le_kappa1]
  · push Not at h2α
    rw [min_eq_left h2α.le, div_one, Real.log_one, add_zero]
    have hle : Real.pi / (2 * α) ≤ Real.pi := div_le_self Real.pi_pos.le h2α.le
    have hlog := Real.log_le_log (by positivity) hle
    linarith [log_pi_add_three_halves_le_kappa1]

/-! ## 2. Sub-item (a): Möbius–Blaschke factor and sharp ray lower bound -/

def blaschkeFactor (ρ : ℝ) (a w : ℂ) : ℂ :=
  (ρ : ℂ) * (w - a) / ((ρ : ℂ) ^ 2 - starRingEnd ℂ a * w)

lemma blaschkeFactor_den_ne_zero {ρ : ℝ} (hρ : 0 < ρ) {a w : ℂ}
    (ha : ‖a‖ < ρ) (hw : ‖w‖ ≤ ρ) :
    (ρ : ℂ) ^ 2 - starRingEnd ℂ a * w ≠ 0 := by
  intro h
  have heq : (ρ : ℂ) ^ 2 = starRingEnd ℂ a * w := sub_eq_zero.mp h
  have hnorm := congrArg (‖·‖) heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le,
    norm_mul, Complex.norm_conj] at hnorm
  nlinarith [norm_nonneg a, norm_nonneg w]

lemma blaschkeFactor_at_zero {ρ : ℝ} (hρ : 0 < ρ) (a : ℂ) :
    ‖blaschkeFactor ρ a 0‖ = ‖a‖ / ρ := by
  unfold blaschkeFactor
  simp only [zero_sub, mul_zero, sub_zero, norm_div, norm_mul, norm_neg, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hρ.le]
  field_simp [hρ.ne']

lemma blaschkeFactor_norm_sq_diff {ρ : ℝ} (a w : ℂ) :
    ‖(ρ : ℂ) ^ 2 - starRingEnd ℂ a * w‖ ^ 2 - ρ ^ 2 * ‖w - a‖ ^ 2 =
    (ρ ^ 2 - ‖a‖ ^ 2) * (ρ ^ 2 - ‖w‖ ^ 2) := by
  have hrc : ((ρ : ℂ) ^ 2).re = ρ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hic : ((ρ : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hrc, hic]
  ring

lemma blaschkeFactor_norm_eq_one_on_sphere {ρ : ℝ} (hρ : 0 < ρ) {a z : ℂ}
    (ha : ‖a‖ < ρ) (hz : ‖z‖ = ρ) :
    ‖blaschkeFactor ρ a z‖ = 1 := by
  have hden := blaschkeFactor_den_ne_zero hρ ha hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hid := blaschkeFactor_norm_sq_diff (ρ := ρ) a z
  rw [hz, sub_self, mul_zero] at hid
  have hsq : ‖(ρ : ℂ) * (z - a)‖ ^ 2 = ‖(ρ : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma blaschkeFactor_norm_lt_one_on_ball {ρ : ℝ} (hρ : 0 < ρ) {a w : ℂ}
    (ha : ‖a‖ < ρ) (hw : ‖w‖ < ρ) :
    ‖blaschkeFactor ρ a w‖ < 1 := by
  have hden := blaschkeFactor_den_ne_zero hρ ha hw.le
  unfold blaschkeFactor
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have hid := blaschkeFactor_norm_sq_diff (ρ := ρ) a w
  have hpos : 0 < (ρ ^ 2 - ‖a‖ ^ 2) * (ρ ^ 2 - ‖w‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg w])
  have hsq : ‖(ρ : ℂ) * (w - a)‖ ^ 2 < ‖(ρ : ℂ) ^ 2 - starRingEnd ℂ a * w‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
  nlinarith [norm_nonneg ((ρ : ℂ) * (w - a)), norm_nonneg ((ρ : ℂ) ^ 2 - starRingEnd ℂ a * w)]

/-- **Sharp Möbius–Blaschke ray lower bound (`sinMin` form)**:
    for ANY `0 < ρ`, `0 ≤ s ≤ ρ`, `0 ≤ t`, `θ ψ : ℝ` with nonzero denominator,
    `(‖a‖ / ρ) * sinMin (angDist θ ψ) ≤ ‖blaschkeFactor ρ a w‖`
    where `a = s * exp(iψ)` and `w = t * exp(iθ)`. -/
theorem blaschke_ray_ge_sinMin {ρ s t θ ψ : ℝ}
    (hρ : 0 < ρ) (hs0 : 0 ≤ s) (hsρ : s ≤ ρ) (ht0 : 0 ≤ t)
    (hden_ne : (ρ : ℂ) ^ 2 -
      starRingEnd ℂ ((s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) *
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0) :
    let a : ℂ := (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)
    let w : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    (‖a‖ / ρ) * sinMin (angDist θ ψ) ≤ ‖blaschkeFactor ρ a w‖ := by
  intro a w
  have hna : ‖a‖ = s := by
    simp [a, Complex.norm_real, Real.norm_of_nonneg hs0, Complex.norm_exp_ofReal_mul_I]
  rw [hna]
  set δ := angDist θ ψ
  set c := Real.cos δ
  have hnum_sq : ‖(ρ : ℂ) * (w - a)‖ ^ 2 = ρ ^ 2 * (t ^ 2 + s ^ 2 - 2 * t * s * c) := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    congr 1
    rw [show c = Real.cos (θ - ψ) from cos_angDist θ ψ]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w, a, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    have hc1 := Real.cos_sub θ ψ
    have hs1 := Real.sin_sq_add_cos_sq θ
    have hs2 := Real.sin_sq_add_cos_sq ψ
    have heq : (t * Real.cos θ - s * Real.cos ψ) * (t * Real.cos θ - s * Real.cos ψ) +
        (t * Real.sin θ - s * Real.sin ψ) * (t * Real.sin θ - s * Real.sin ψ) =
        t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) +
          s ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) -
          2 * t * s * (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ) := by ring
    rw [heq, hs1, hs2, ← hc1]; ring
  have hden_sq : ‖(ρ : ℂ) ^ 2 - starRingEnd ℂ a * w‖ ^ 2 =
      ρ ^ 4 + s ^ 2 * t ^ 2 - 2 * ρ ^ 2 * s * t * c := by
    have hrc : ((ρ : ℂ) ^ 2).re = ρ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hic : ((ρ : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    rw [show c = Real.cos (θ - ψ) from cos_angDist θ ψ]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w, a, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      map_mul, Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, hrc, hic, zero_mul, sub_zero, add_zero]
    have hc1 := Real.cos_sub θ ψ
    have hs1 := Real.sin_sq_add_cos_sq θ
    have hs2 := Real.sin_sq_add_cos_sq ψ
    have heq :
        (ρ ^ 2 - (s * Real.cos ψ * (t * Real.cos θ) - s * -Real.sin ψ * (t * Real.sin θ))) *
        (ρ ^ 2 - (s * Real.cos ψ * (t * Real.cos θ) - s * -Real.sin ψ * (t * Real.sin θ))) +
        (0 - (s * Real.cos ψ * (t * Real.sin θ) + s * -Real.sin ψ * (t * Real.cos θ))) *
        (0 - (s * Real.cos ψ * (t * Real.sin θ) + s * -Real.sin ψ * (t * Real.cos θ))) =
        ρ ^ 4 + s ^ 2 * t ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) *
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
        2 * ρ ^ 2 * s * t * (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ) := by ring
    rw [heq, hs1, hs2, ← hc1]; ring
  have hden_pos : 0 < ρ ^ 4 + s ^ 2 * t ^ 2 - 2 * ρ ^ 2 * s * t * c := by
    rw [← hden_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
  have hcross : (s * sinMin δ) ^ 2 * (ρ ^ 4 + s ^ 2 * t ^ 2 - 2 * ρ ^ 2 * s * t * c) ≤
      ρ ^ 4 * (t ^ 2 + s ^ 2 - 2 * t * s * c) := by
    have hρ2s2 : 0 ≤ ρ ^ 2 - s ^ 2 := by nlinarith
    have h1mc2_nn : 0 ≤ 1 - c ^ 2 := by linarith [Real.cos_sq_le_one δ]
    unfold sinMin
    split_ifs with hδ
    · have hsin2 : Real.sin δ ^ 2 = 1 - c ^ 2 := by linarith [Real.sin_sq_add_cos_sq δ]
      rw [mul_pow, hsin2]
      set A := ρ ^ 4 - s ^ 4 * (1 - c ^ 2)
      have hA_nn : 0 ≤ A := by
        have hs4 : s ^ 4 ≤ ρ ^ 4 := pow_le_pow_left₀ hs0 hsρ 4
        have : s ^ 4 * (1 - c ^ 2) ≤ s ^ 4 * 1 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c]) (by positivity)
        linarith
      have hdiff_eq : ρ ^ 4 * (t ^ 2 + s ^ 2 - 2 * t * s * c) -
          s ^ 2 * (1 - c ^ 2) * (ρ ^ 4 + s ^ 2 * t ^ 2 - 2 * ρ ^ 2 * s * t * c) =
          A * t ^ 2 - 2 * ρ ^ 2 * s * c * (ρ ^ 2 - s ^ 2 * (1 - c ^ 2)) * t +
            ρ ^ 4 * s ^ 2 * c ^ 2 := by
        simp only [A]; ring
      suffices 0 ≤ A * t ^ 2 - 2 * ρ ^ 2 * s * c * (ρ ^ 2 - s ^ 2 * (1 - c ^ 2)) * t +
          ρ ^ 4 * s ^ 2 * c ^ 2 by linarith
      by_cases hA0 : A = 0
      · have hs_eq : s = ρ := by
          by_contra hne
          have hs_lt : s < ρ := lt_of_le_of_ne hsρ hne
          have h1 : s ^ 4 < ρ ^ 4 := pow_lt_pow_left₀ hs_lt hs0 (by norm_num)
          have h2 : s ^ 4 * (1 - c ^ 2) ≤ s ^ 4 * 1 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c]) (by positivity)
          linarith
        have hc0 : c = 0 := by
          have hA_simp : ρ ^ 4 * c ^ 2 = 0 := by
            have hA_eq : A = ρ ^ 4 * c ^ 2 := by simp only [A, hs_eq]; ring
            linarith
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hA_simp).resolve_left (pow_ne_zero 4 hρ.ne'))
        simp [hA0, hc0]
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hcomp : A * (A * t ^ 2 - 2 * ρ ^ 2 * s * c * (ρ ^ 2 - s ^ 2 * (1 - c ^ 2)) * t +
            ρ ^ 4 * s ^ 2 * c ^ 2) =
            (A * t - ρ ^ 2 * s * c * (ρ ^ 2 - s ^ 2 * (1 - c ^ 2))) ^ 2 +
            ρ ^ 4 * s ^ 4 * c ^ 2 * (1 - c ^ 2) * (2 * (ρ ^ 2 - s ^ 2) + s ^ 2 * c ^ 2) := by
          simp only [A]; ring
        have hrhs_nn : 0 ≤ (A * t - ρ ^ 2 * s * c * (ρ ^ 2 - s ^ 2 * (1 - c ^ 2))) ^ 2 +
            ρ ^ 4 * s ^ 4 * c ^ 2 * (1 - c ^ 2) * (2 * (ρ ^ 2 - s ^ 2) + s ^ 2 * c ^ 2) :=
          add_nonneg (sq_nonneg _)
            (mul_nonneg (by positivity) (by nlinarith [sq_nonneg s, sq_nonneg c]))
        nlinarith
    · rw [mul_one]
      have hcos_np : c ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge hδ)
          (le_trans (angDist_le_pi θ ψ) (by linarith [Real.pi_pos]))
      have hfact : ρ ^ 4 * (t ^ 2 + s ^ 2 - 2 * t * s * c) -
          s ^ 2 * (ρ ^ 4 + s ^ 2 * t ^ 2 - 2 * ρ ^ 2 * s * t * c) =
          (ρ ^ 2 - s ^ 2) * (t ^ 2 * (ρ ^ 2 + s ^ 2) + 2 * ρ ^ 2 * s * t * (-c)) := by ring
      have hpos_term : 0 ≤ t ^ 2 * (ρ ^ 2 + s ^ 2) + 2 * ρ ^ 2 * s * t * (-c) :=
        add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
      nlinarith
  have hsq : ((s / ρ) * sinMin δ) ^ 2 ≤ ‖blaschkeFactor ρ a w‖ ^ 2 := by
    unfold blaschkeFactor
    rw [norm_div, div_pow, hnum_sq, hden_sq, mul_pow, div_pow, div_mul_eq_mul_div, ← mul_pow,
      div_le_div_iff₀ (sq_pos_of_pos hρ) hden_pos]
    nlinarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Corollary (`sin(δ/2)` form)**:
    for ANY `0 < ρ`, `‖a‖ ≤ ρ`, `w = t * exp(iθ)` (`t ≥ 0`), `a = ‖a‖ * exp(iψ)`,
    with nonzero denominator: `(‖a‖ / ρ) * sin (angDist θ ψ / 2) ≤ ‖blaschkeFactor ρ a w‖`. -/
theorem blaschke_ray_ge_sin_half {ρ s t θ ψ : ℝ}
    (hρ : 0 < ρ) (hs0 : 0 ≤ s) (hsρ : s ≤ ρ) (ht0 : 0 ≤ t)
    (hden_ne : (ρ : ℂ) ^ 2 -
      starRingEnd ℂ ((s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) *
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0) :
    let a : ℂ := (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)
    let w : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    (‖a‖ / ρ) * Real.sin (angDist θ ψ / 2) ≤ ‖blaschkeFactor ρ a w‖ := by
  intro a w
  calc (‖a‖ / ρ) * Real.sin (angDist θ ψ / 2)
      ≤ (‖a‖ / ρ) * sinMin (angDist θ ψ) :=
        mul_le_mul_of_nonneg_left
          (sin_half_le_sinMin (angDist_nonneg θ ψ) (angDist_le_pi θ ψ))
          (div_nonneg (norm_nonneg a) hρ.le)
    _ ≤ ‖blaschkeFactor ρ a w‖ := blaschke_ray_ge_sinMin hρ hs0 hsρ ht0 hden_ne

/-- **Sharpness counterexample for `‖a‖ > ρ`**:
    whenever `0 < ρ < ‖a‖`, on `w = ρ` (i.e. `t = ρ`, `θ = 0`) with `ψ = π` (`δ = π`),
    `‖blaschkeFactor ρ a w‖ = 1 < (‖a‖ / ρ) * sin (π / 2)`. -/
theorem blaschke_outer_counterexample {ρ s : ℝ} (hρ : 0 < ρ) (hρs : ρ < s) :
    let a : ℂ := (s : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I)
    let w : ℂ := (ρ : ℂ)
    ‖blaschkeFactor ρ a w‖ = 1 ∧ 1 < (‖a‖ / ρ) * Real.sin (Real.pi / 2) := by
  intro a w
  have ha : a = -(s : ℂ) := by
    simp [a, Complex.exp_pi_mul_I]
  have hnorm_a : ‖a‖ = s := by
    rw [ha, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨?_, ?_⟩
  · unfold blaschkeFactor
    rw [ha]
    have hnum : (ρ : ℂ) * ((ρ : ℂ) - -(s : ℂ)) = ((ρ * (ρ + s) : ℝ) : ℂ) := by push_cast; ring
    have hden : (ρ : ℂ) ^ 2 - starRingEnd ℂ (-(s : ℂ)) * (ρ : ℂ) = ((ρ * (ρ + s) : ℝ) : ℂ) := by
      simp only [map_neg, Complex.conj_ofReal]; push_cast; ring
    rw [hnum, hden]
    have hne : ((ρ * (ρ + s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hρ (by linarith)).ne'
    rw [div_self hne, norm_one]
  · rw [hnorm_a, Real.sin_pi_div_two, mul_one, one_lt_div hρ]
    exact hρs

#print axioms blaschke_ray_ge_sinMin
#print axioms blaschke_ray_ge_sin_half
#print axioms blaschke_outer_counterexample
#print axioms log_pi_div_two_alpha_le_kappa1

end RieszBlaschkeRay
