import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section

namespace RieszBlaschkeRayFull

open Complex Metric Set Filter InnerProductSpace MeasureTheory
open scoped BigOperators

def angDist (θ ψ : ℝ) : ℝ :=
  |((θ - ψ) - 2 * Real.pi * ⌊(θ - ψ + Real.pi) / (2 * Real.pi)⌋)|

def sinMin (d : ℝ) : ℝ :=
  if d ≤ Real.pi / 2 then Real.sin d else 1

def kappa1 : ℝ := 1 - Real.log (Real.sin (1 / 12))

def A0 (α : ℝ) : ℝ := min 1 (2 * α)

def blaschkeFactor (ρ : ℝ) (a w : ℂ) : ℂ :=
  (ρ : ℂ) * (w - a) / ((ρ : ℂ) ^ 2 - starRingEnd ℂ a * w)

def F_bdry (r ρ : ℝ) : ℝ :=
  Real.log ((1 - ρ * r) / (ρ - r)) / Real.log (1 / ρ)

def C_f_disk_r (r R ρ α : ℝ) : ℝ :=
  max ((r + R) / (r - R))
    (max (1 + (kappa1 + Real.log (1 / A0 α)) / Real.log (r / ρ))
         (F_bdry (R / r) (ρ / r)))

def C_f_disk (R ρ α : ℝ) : ℝ :=
  max ((1 + R) / (1 - R))
    (max (1 + (kappa1 + Real.log (1 / A0 α)) / Real.log (1 / ρ))
         (Real.log ((1 - ρ * R) / (ρ - R)) / Real.log (1 / ρ)))

lemma angDist_nonneg (θ ψ : ℝ) : 0 ≤ angDist θ ψ := abs_nonneg _

lemma angDist_le_pi (θ ψ : ℝ) : angDist θ ψ ≤ Real.pi := by
  unfold angDist
  set x := (θ - ψ + Real.pi) / (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo : -Real.pi ≤ (θ - ψ) - 2 * Real.pi * (⌊x⌋ : ℝ) := by
    have := mul_le_mul_of_nonneg_left (Int.floor_le x) h2pi.le
    rw [mul_div_cancel₀ _ h2pi.ne'] at this; linarith
  have hhi : (θ - ψ) - 2 * Real.pi * (⌊x⌋ : ℝ) < Real.pi := by
    have := mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) h2pi
    rw [mul_div_cancel₀ _ h2pi.ne'] at this; linarith
  exact abs_le.mpr ⟨hlo, hhi.le⟩

lemma cos_angDist (θ ψ : ℝ) : Real.cos (angDist θ ψ) = Real.cos (θ - ψ) := by
  unfold angDist; rw [Real.cos_abs]
  have hper := Real.cos_sub_int_mul_two_pi (θ - ψ) ⌊(θ - ψ + Real.pi) / (2 * Real.pi)⌋
  convert hper using 2; ring

lemma angDist_symm (a b : ℝ) : angDist a b = angDist b a := by
  have hcos : Real.cos (angDist a b) = Real.cos (angDist b a) := by
    rw [cos_angDist, cos_angDist, ← Real.cos_neg]; congr 1; ring
  exact Real.strictAntiOn_cos.injOn
    ⟨angDist_nonneg a b, angDist_le_pi a b⟩ ⟨angDist_nonneg b a, angDist_le_pi b a⟩ hcos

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
  · rw [hr3_eq, hd, Int.cast_zero, mul_zero, sub_zero]; exact abs_add_le r1 r2
  · by_cases hd1 : d = 1
    · have h : r3 = (r1 + r2) - 2 * Real.pi := by rw [hr3_eq, hd1]; norm_num
      rw [h, abs_of_nonpos (by linarith [(abs_le.mp hr1_le).2, (abs_le.mp hr2_le).2])]
      linarith [(abs_le.mp hr1_le).2, (abs_le.mp hr2_le).2, le_abs_self r1, le_abs_self r2,
        (abs_le.mp hr3_le).1]
    · by_cases hdm1 : d = -1
      · have h : r3 = (r1 + r2) + 2 * Real.pi := by rw [hr3_eq, hdm1]; norm_num
        exact le_trans hr3_le (by linarith [neg_le_abs r1, neg_le_abs r2, (abs_le.mp hr3_le).2])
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
  unfold sinMin; split_ifs with h
  · exact Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
  · exact one_pos

lemma sinMin_ge_two_div_pi {d : ℝ} (hd0 : 0 ≤ d) (hα : d ≤ Real.pi / 2) :
    (2 / Real.pi) * d ≤ sinMin d := by
  unfold sinMin; rw [ite_eq_left hα]; exact Real.mul_le_sin hd0 hα

lemma log_inv_sinMin_le_fAlpha {α d : ℝ} (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (hd0 : 0 < d) (hd_pi : d ≤ Real.pi) :
    Real.log (1 / sinMin d) ≤
      Real.log (Real.pi / (2 * α)) + max 0 (Real.log (α / d)) := by
  by_cases hda : d < α
  · have hsm := sinMin_ge_two_div_pi hd0.le (le_of_lt (lt_trans hda hα_lt))
    have hinv : 1 / sinMin d ≤ Real.pi / (2 * d) := by
      rw [div_le_div_iff₀ (sinMin_pos hd0 hd_pi) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hsm Real.pi_pos.le
      have : (2 / Real.pi) * d * Real.pi = 2 * d := by field_simp [Real.pi_pos.ne']
      linarith
    have hlog := Real.log_le_log (div_pos one_pos (sinMin_pos hd0 hd_pi)) hinv
    have hsplit : Real.log (Real.pi / (2 * d)) =
        Real.log (Real.pi / (2 * α)) + Real.log (α / d) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [hα0.ne', hd0.ne']
    rw [hsplit] at hlog; linarith [le_max_right 0 (Real.log (α / d))]
  · push Not at hda
    have hinv : 1 / sinMin d ≤ Real.pi / (2 * α) := by
      by_cases hpi2 : d ≤ Real.pi / 2
      · have hsm := sinMin_ge_two_div_pi hd0.le hpi2
        rw [div_le_div_iff₀ (sinMin_pos hd0 hd_pi) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hsm Real.pi_pos.le
        have : (2 / Real.pi) * d * Real.pi = 2 * d := by field_simp [Real.pi_pos.ne']
        nlinarith
      · unfold sinMin; rw [ite_eq_right hpi2, div_one, one_le_div (by positivity)]; linarith
    have hlog := Real.log_le_log (div_pos one_pos (sinMin_pos hd0 hd_pi)) hinv
    linarith [le_max_left 0 (Real.log (α / d))]

lemma log_pi_add_three_halves_le_kappa1 :
    Real.log Real.pi + 3 / 2 ≤ kappa1 := by
  unfold kappa1
  have hsin_pos : 0 < Real.sin (1 / 12 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_d2])
  have hsin_le : Real.sin (1 / 12 : ℝ) ≤ 1 / 12 := Real.sin_le (by norm_num)
  have hprod_le : Real.pi * Real.sin (1 / 12 : ℝ) ≤ 1 / 3 := by
    have := Real.pi_lt_d2; nlinarith
  have hlog_le : Real.log (Real.pi * Real.sin (1 / 12 : ℝ)) ≤ Real.log (1 / 3 : ℝ) :=
    Real.log_le_log (mul_pos Real.pi_pos hsin_pos) hprod_le
  have hlog3 : (1 / 2 : ℝ) ≤ Real.log 3 := by
    have h := Real.exp_one_lt_d9
    have he_lt : Real.exp (1 / 2 : ℝ) < 3 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 3 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) he_lt
    rw [Real.log_exp] at this; exact this.le
  rw [Real.log_mul Real.pi_pos.ne' hsin_pos.ne'] at hlog_le
  rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog_le
  have h12 : (1 / 12 : ℝ) = 12⁻¹ := by norm_num
  rw [h12] at hlog_le ⊢; linarith

lemma log_pi_div_two_alpha_le_kappa1 {α : ℝ} (hα0 : 0 < α) :
    Real.log (Real.pi / (2 * α)) + 3 / 2 ≤ kappa1 + Real.log (1 / A0 α) := by
  unfold A0
  by_cases h2α : 2 * α ≤ 1
  · rw [min_eq_right h2α]
    have hsplit : Real.log (Real.pi / (2 * α)) = Real.log Real.pi + Real.log (1 / (2 * α)) := by
      rw [← Real.log_mul Real.pi_pos.ne' (by positivity)]; congr 1; ring
    rw [hsplit]; linarith [log_pi_add_three_halves_le_kappa1]
  · push Not at h2α
    rw [min_eq_left h2α.le, div_one, Real.log_one, add_zero]
    have hlog := Real.log_le_log (by positivity) (div_le_self Real.pi_pos.le h2α.le)
    linarith [log_pi_add_three_halves_le_kappa1]

lemma kappa1_add_log_A0_nonneg {α : ℝ} (hα0 : 0 < α) (hα_lt : α < Real.pi / 2) :
    0 ≤ kappa1 + Real.log (1 / A0 α) := by
  have h1 := log_pi_div_two_alpha_le_kappa1 hα0
  have h2 : 0 ≤ Real.log (Real.pi / (2 * α)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  linarith

lemma blaschkeFactor_den_ne_zero {r : ℝ} (hr : 0 < r) {a w : ℂ}
    (ha : ‖a‖ < r) (hw : ‖w‖ ≤ r) :
    (r : ℂ) ^ 2 - starRingEnd ℂ a * w ≠ 0 := by
  intro h
  have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h)
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
    norm_mul, Complex.norm_conj] at hnorm
  nlinarith [norm_nonneg a, norm_nonneg w]

lemma blaschkeFactor_norm_sq_diff {r : ℝ} (a w : ℂ) :
    ‖(r : ℂ) ^ 2 - starRingEnd ℂ a * w‖ ^ 2 - r ^ 2 * ‖w - a‖ ^ 2 =
    (r ^ 2 - ‖a‖ ^ 2) * (r ^ 2 - ‖w‖ ^ 2) := by
  have hrc : ((r : ℂ) ^ 2).re = r ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hic : ((r : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hrc, hic]
  ring

lemma blaschkeFactor_at_zero {r : ℝ} (hr : 0 < r) (a : ℂ) :
    ‖blaschkeFactor r a 0‖ = ‖a‖ / r := by
  unfold blaschkeFactor
  simp only [zero_sub, mul_zero, sub_zero, norm_div, norm_mul, norm_neg, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hr.le]
  field_simp [hr.ne']

lemma blaschkeFactor_norm_eq_one_on_sphere {r : ℝ} (hr : 0 < r) {a z : ℂ}
    (ha : ‖a‖ < r) (hz : ‖z‖ = r) :
    ‖blaschkeFactor r a z‖ = 1 := by
  have hden := blaschkeFactor_den_ne_zero hr ha hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hid := blaschkeFactor_norm_sq_diff (r := r) a z
  rw [hz, sub_self, mul_zero] at hid
  have hsq : ‖(r : ℂ) * (z - a)‖ ^ 2 = ‖(r : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma blaschke_ray_ge_sinMin {r s t θ ψ : ℝ}
    (hr : 0 < r) (hs0 : 0 ≤ s) (hsr : s ≤ r) (ht0 : 0 ≤ t)
    (hden_ne : (r : ℂ) ^ 2 -
      starRingEnd ℂ ((s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) *
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0) :
    let a : ℂ := (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)
    let w : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    (‖a‖ / r) * sinMin (angDist θ ψ) ≤ ‖blaschkeFactor r a w‖ := by
  intro a w
  have hna : ‖a‖ = s := by
    simp [a, Complex.norm_real, Real.norm_of_nonneg hs0, Complex.norm_exp_ofReal_mul_I]
  rw [hna]
  set δ := angDist θ ψ; set c := Real.cos δ
  have hnum_sq : ‖(r : ℂ) * (w - a)‖ ^ 2 = r ^ 2 * (t ^ 2 + s ^ 2 - 2 * t * s * c) := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]; congr 1
    rw [show c = Real.cos (θ - ψ) from cos_angDist θ ψ, Complex.sq_norm, Complex.normSq_apply]
    simp only [w, a, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    have hc1 := Real.cos_sub θ ψ
    have hs1 := Real.sin_sq_add_cos_sq θ; have hs2 := Real.sin_sq_add_cos_sq ψ
    have heq : (t * Real.cos θ - s * Real.cos ψ) * (t * Real.cos θ - s * Real.cos ψ) +
        (t * Real.sin θ - s * Real.sin ψ) * (t * Real.sin θ - s * Real.sin ψ) =
        t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + s ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) -
          2 * t * s * (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ) := by ring
    rw [heq, hs1, hs2, ← hc1]; ring
  have hden_sq : ‖(r : ℂ) ^ 2 - starRingEnd ℂ a * w‖ ^ 2 =
      r ^ 4 + s ^ 2 * t ^ 2 - 2 * r ^ 2 * s * t * c := by
    have hrc : ((r : ℂ) ^ 2).re = r ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hic : ((r : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    rw [show c = Real.cos (θ - ψ) from cos_angDist θ ψ, Complex.sq_norm, Complex.normSq_apply]
    simp only [w, a, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      map_mul, Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, hrc, hic, zero_mul, sub_zero, add_zero]
    have hc1 := Real.cos_sub θ ψ
    have hs1 := Real.sin_sq_add_cos_sq θ; have hs2 := Real.sin_sq_add_cos_sq ψ
    have heq :
        (r ^ 2 - (s * Real.cos ψ * (t * Real.cos θ) - s * -Real.sin ψ * (t * Real.sin θ))) *
        (r ^ 2 - (s * Real.cos ψ * (t * Real.cos θ) - s * -Real.sin ψ * (t * Real.sin θ))) +
        (0 - (s * Real.cos ψ * (t * Real.sin θ) + s * -Real.sin ψ * (t * Real.cos θ))) *
        (0 - (s * Real.cos ψ * (t * Real.sin θ) + s * -Real.sin ψ * (t * Real.cos θ))) =
        r ^ 4 + s ^ 2 * t ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) *
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
        2 * r ^ 2 * s * t * (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ) := by ring
    rw [heq, hs1, hs2, ← hc1]; ring
  have hden_pos : 0 < r ^ 4 + s ^ 2 * t ^ 2 - 2 * r ^ 2 * s * t * c := by
    rw [← hden_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
  have hcross : (s * sinMin δ) ^ 2 * (r ^ 4 + s ^ 2 * t ^ 2 - 2 * r ^ 2 * s * t * c) ≤
      r ^ 4 * (t ^ 2 + s ^ 2 - 2 * t * s * c) := by
    have hr2s2 : 0 ≤ r ^ 2 - s ^ 2 := by nlinarith
    have h1mc2_nn : 0 ≤ 1 - c ^ 2 := by linarith [Real.cos_sq_le_one δ]
    unfold sinMin; split_ifs with hδ
    · have hsin2 : Real.sin δ ^ 2 = 1 - c ^ 2 := by linarith [Real.sin_sq_add_cos_sq δ]
      rw [mul_pow, hsin2]
      set A := r ^ 4 - s ^ 4 * (1 - c ^ 2)
      have hA_nn : 0 ≤ A := by
        have hs4 : s ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hs0 hsr 4
        have : s ^ 4 * (1 - c ^ 2) ≤ s ^ 4 * 1 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c]) (by positivity)
        linarith
      have hdiff_eq : r ^ 4 * (t ^ 2 + s ^ 2 - 2 * t * s * c) -
          s ^ 2 * (1 - c ^ 2) * (r ^ 4 + s ^ 2 * t ^ 2 - 2 * r ^ 2 * s * t * c) =
          A * t ^ 2 - 2 * r ^ 2 * s * c * (r ^ 2 - s ^ 2 * (1 - c ^ 2)) * t +
            r ^ 4 * s ^ 2 * c ^ 2 := by simp only [A]; ring
      suffices 0 ≤ A * t ^ 2 - 2 * r ^ 2 * s * c * (r ^ 2 - s ^ 2 * (1 - c ^ 2)) * t +
          r ^ 4 * s ^ 2 * c ^ 2 by linarith
      by_cases hA0 : A = 0
      · have hs_eq : s = r := by
          by_contra hne
          have h1 : s ^ 4 < r ^ 4 := pow_lt_pow_left₀ (lt_of_le_of_ne hsr hne) hs0 (by norm_num)
          have h2 : s ^ 4 * (1 - c ^ 2) ≤ s ^ 4 * 1 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c]) (by positivity)
          linarith
        have hc0 : c = 0 := by
          have hA_eq : A = r ^ 4 * c ^ 2 := by simp only [A, hs_eq]; ring
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : r ^ 4 * c ^ 2 = 0)).resolve_left
            (pow_ne_zero 4 hr.ne'))
        simp [hA0, hc0]
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hcomp : A * (A * t ^ 2 - 2 * r ^ 2 * s * c * (r ^ 2 - s ^ 2 * (1 - c ^ 2)) * t +
            r ^ 4 * s ^ 2 * c ^ 2) =
            (A * t - r ^ 2 * s * c * (r ^ 2 - s ^ 2 * (1 - c ^ 2))) ^ 2 +
            r ^ 4 * s ^ 4 * c ^ 2 * (1 - c ^ 2) * (2 * (r ^ 2 - s ^ 2) + s ^ 2 * c ^ 2) := by
          simp only [A]; ring
        have hrhs_nn : 0 ≤ (A * t - r ^ 2 * s * c * (r ^ 2 - s ^ 2 * (1 - c ^ 2))) ^ 2 +
            r ^ 4 * s ^ 4 * c ^ 2 * (1 - c ^ 2) * (2 * (r ^ 2 - s ^ 2) + s ^ 2 * c ^ 2) :=
          add_nonneg (sq_nonneg _)
            (mul_nonneg (by positivity) (by nlinarith [sq_nonneg s, sq_nonneg c]))
        nlinarith
    · rw [mul_one]
      have hcos_np : c ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge hδ)
          (le_trans (angDist_le_pi θ ψ) (by linarith [Real.pi_pos]))
      have hfact : r ^ 4 * (t ^ 2 + s ^ 2 - 2 * t * s * c) -
          s ^ 2 * (r ^ 4 + s ^ 2 * t ^ 2 - 2 * r ^ 2 * s * t * c) =
          (r ^ 2 - s ^ 2) * (t ^ 2 * (r ^ 2 + s ^ 2) + 2 * r ^ 2 * s * t * (-c)) := by ring
      have hpos_term : 0 ≤ t ^ 2 * (r ^ 2 + s ^ 2) + 2 * r ^ 2 * s * t * (-c) :=
        add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
      nlinarith
  have hsq : ((s / r) * sinMin δ) ^ 2 ≤ ‖blaschkeFactor r a w‖ ^ 2 := by
    unfold blaschkeFactor
    rw [norm_div, div_pow, hnum_sq, hden_sq, mul_pow, div_pow, div_mul_eq_mul_div, ← mul_pow,
      div_le_div_iff₀ (sq_pos_of_pos hr) hden_pos]
    nlinarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

lemma log_inv_blaschke_inner_le {r t θ : ℝ} {a : ℂ}
    (hr : 0 < r) (ht0 : 0 ≤ t) (htr : t < r) (ha0 : a ≠ 0) (har : ‖a‖ < r)
    (hd_pos : 0 < angDist θ a.arg) :
    let w : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    Real.log (1 / ‖blaschkeFactor r a w‖) ≤
      Real.log (r / ‖a‖) + Real.log (1 / sinMin (angDist θ a.arg)) := by
  intro w
  have ha_eq : a = (‖a‖ : ℂ) * Complex.exp ((a.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I a).symm
  have hw_le : ‖w‖ ≤ r := by
    simp [w, Complex.norm_real, Real.norm_of_nonneg ht0, Complex.norm_exp_ofReal_mul_I, htr.le]
  have hden_ne : (r : ℂ) ^ 2 - starRingEnd ℂ a * w ≠ 0 :=
    blaschkeFactor_den_ne_zero hr har hw_le
  have hlb := blaschke_ray_ge_sinMin (r := r) (s := ‖a‖) (t := t) (θ := θ) (ψ := a.arg)
    hr (norm_nonneg a) har.le ht0 (by rwa [← ha_eq])
  simp only [← ha_eq] at hlb
  have hsm_pos : 0 < sinMin (angDist θ a.arg) := sinMin_pos hd_pos (angDist_le_pi _ _)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hlhs_pos : 0 < (‖a‖ / r) * sinMin (angDist θ a.arg) := by positivity
  have hinv_le : 1 / ‖blaschkeFactor r a w‖ ≤ (r / ‖a‖) * (1 / sinMin (angDist θ a.arg)) := by
    calc 1 / ‖blaschkeFactor r a w‖
        ≤ 1 / ((‖a‖ / r) * sinMin (angDist θ a.arg)) := one_div_le_one_div_of_le hlhs_pos hlb
      _ = (r / ‖a‖) * (1 / sinMin (angDist θ a.arg)) := by field_simp [hr.ne', ha_pos.ne', hsm_pos.ne']
  have hbf_pos : 0 < ‖blaschkeFactor r a w‖ := lt_of_lt_of_le hlhs_pos hlb
  have hlog := Real.log_le_log (div_pos one_pos hbf_pos) hinv_le
  rwa [Real.log_mul (by positivity) (by positivity)] at hlog

theorem F_bdry_antitoneOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AntitoneOn (F_bdry r) (Set.Ioo r 1) := by
  let g : ℝ → ℝ := fun ρ => Real.log ((1 - ρ * r) / (ρ - r))
  let h : ℝ → ℝ := fun ρ => Real.log (1 / ρ)
  let q : ℝ → ℝ := fun ρ => ρ * (1 - r ^ 2) / ((1 - ρ * r) * (ρ - r))
  have hpos_den : ∀ ρ ∈ Set.Ioo r 1, 0 < 1 - ρ * r ∧ 0 < ρ - r ∧ 0 < ρ := fun ρ hρ =>
    ⟨by nlinarith [hρ.1, hρ.2], by linarith [hρ.1], by linarith [hρ.1]⟩
  have hh_pos : ∀ ρ ∈ Set.Ioo r 1, 0 < h ρ := fun ρ hρ =>
    Real.log_pos ((one_lt_div (hpos_den ρ hρ).2.2).mpr hρ.2)
  have hg_deriv : ∀ ρ ∈ Set.Ioo r 1, HasDerivAt g (-q ρ * (1 / ρ)) ρ := by
    intro ρ hρ; obtain ⟨h1, h2, h3⟩ := hpos_den ρ hρ
    have hnum : HasDerivAt (fun x : ℝ => 1 - x * r) (-r) ρ := by
      convert (hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_id ρ).mul_const r) using 1
      · funext x; simp
      · ring
    have hden : HasDerivAt (fun x : ℝ => x - r) 1 ρ := (hasDerivAt_id ρ).sub_const r
    have hlog := (hnum.div hden h2.ne').log (div_pos h1 h2).ne'
    have heq : -q ρ * (1 / ρ) = (-r * (ρ - r) - (1 - ρ * r) * 1) / (ρ - r) ^ 2 /
        ((1 - ρ * r) / (ρ - r)) := by
      simp only [q]; field_simp [h1.ne', h2.ne', h3.ne']; ring
    rw [heq]; exact hlog
  have hh_deriv : ∀ ρ ∈ Set.Ioo r 1, HasDerivAt h (-(1 / ρ)) ρ := by
    intro ρ hρ; have h3 := (hpos_den ρ hρ).2.2
    convert ((hasDerivAt_inv h3.ne').log (inv_pos.mpr h3).ne') using 1
    · funext x; simp [h, one_div]
    · field_simp [h3.ne']
  have hq_anti : AntitoneOn q (Set.Ioo r 1) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ hle
    obtain ⟨a1, a2, a3⟩ := hpos_den ρ₁ hρ₁; obtain ⟨b1, b2, b3⟩ := hpos_den ρ₂ hρ₂
    have h1mr : 0 < 1 - r ^ 2 := by nlinarith
    simp only [q]; rw [div_le_div_iff₀ (mul_pos b1 b2) (mul_pos a1 a2)]
    have hdiff : (1 - ρ₂ * r) * (ρ₂ - r) / ρ₂ - (1 - ρ₁ * r) * (ρ₁ - r) / ρ₁ =
        r * (ρ₂ - ρ₁) * (1 - ρ₁ * ρ₂) / (ρ₁ * ρ₂) := by field_simp [a3.ne', b3.ne']; ring
    have hnn : 0 ≤ (1 - ρ₂ * r) * (ρ₂ - r) / ρ₂ - (1 - ρ₁ * r) * (ρ₁ - r) / ρ₁ := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (mul_nonneg hr0 (by linarith)) (by nlinarith [hρ₁.2, hρ₂.2]))
        (mul_pos a3 b3).le
    have hcross : (1 - ρ₁ * r) * (ρ₁ - r) * ρ₂ ≤ (1 - ρ₂ * r) * (ρ₂ - r) * ρ₁ := by
      have := mul_le_mul_of_nonneg_right (sub_nonneg.mp hnn) (mul_pos a3 b3).le
      have hc : ((1 - ρ₂ * r) * (ρ₂ - r) / ρ₂ - (1 - ρ₁ * r) * (ρ₁ - r) / ρ₁) * (ρ₁ * ρ₂) =
          (1 - ρ₂ * r) * (ρ₂ - r) * ρ₁ - (1 - ρ₁ * r) * (ρ₁ - r) * ρ₂ := by
        field_simp [a3.ne', b3.ne']
      linarith
    nlinarith
  have hbound_gh : ∀ ρ ∈ Set.Ioo r 1, g ρ ≤ q ρ * h ρ := by
    intro ρ hρ
    let φ : ℝ → ℝ := fun x => q ρ * h x - g x
    have hφ_deriv : ∀ x ∈ Set.Ioo r 1, HasDerivAt φ ((q x - q ρ) * (1 / x)) x := fun x hx => by
      convert ((hh_deriv x hx).const_mul (q ρ)).sub (hg_deriv x hx) using 1; ring
    have hφ_anti : AntitoneOn φ (Set.Ico ρ 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico ρ 1) ?_ ?_ ?_
      · intro x hx; exact (hφ_deriv x ⟨lt_of_lt_of_le hρ.1 hx.1, hx.2⟩).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Ico] at hx
        exact (hφ_deriv x ⟨lt_trans hρ.1 hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Ico] at hx
        have hxm : x ∈ Set.Ioo r 1 := ⟨lt_trans hρ.1 hx.1, hx.2⟩
        rw [(hφ_deriv x hxm).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hq_anti hρ hxm hx.1.le))
          (div_nonneg zero_le_one (hpos_den x hxm).2.2.le)
    have hφ_tend : Tendsto φ (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hg_tend : Tendsto g (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        have h1mr : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
        have hc : ContinuousAt g 1 :=
          ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
            (continuousAt_id.sub continuousAt_const) h1mr).log
            (by change (1 - 1 * r) / (1 - r) ≠ 0; rw [one_mul, div_self h1mr]; exact one_ne_zero)
        have hg1 : g 1 = 0 := by simp [g, div_self h1mr]
        simpa [hg1] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hh_tend : Tendsto h (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        have hc : ContinuousAt h 1 :=
          (continuousAt_const.div continuousAt_id one_ne_zero).log (by norm_num : (1 : ℝ) / 1 ≠ 0)
        have hh1 : h 1 = 0 := by simp [h]
        simpa [hh1] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hh_tend.const_mul (q ρ)).sub hg_tend
    have h0_le : 0 ≤ φ ρ := le_of_tendsto hφ_tend <|
      Filter.eventually_of_mem (Ioo_mem_nhdsLT hρ.2) fun x hx =>
        hφ_anti ⟨le_rfl, hρ.2⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
    simp only [φ] at h0_le; linarith
  refine antitoneOn_of_deriv_nonpos (convex_Ioo r 1) ?_ ?_ ?_
  · intro ρ hρ
    exact ((hg_deriv ρ hρ).div (hh_deriv ρ hρ) (hh_pos ρ hρ).ne').continuousAt.continuousWithinAt
  · intro ρ hρ; rw [interior_Ioo] at hρ
    exact ((hg_deriv ρ hρ).div (hh_deriv ρ hρ) (hh_pos ρ hρ).ne').differentiableAt.differentiableWithinAt
  · intro ρ hρ; rw [interior_Ioo] at hρ
    have hd := ((hg_deriv ρ hρ).div (hh_deriv ρ hρ) (hh_pos ρ hρ).ne').deriv
    change deriv (g / h) ρ ≤ 0; rw [hd]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h1 : (-q ρ * (1 / ρ)) * h ρ - g ρ * (-(1 / ρ)) = (1 / ρ) * (g ρ - q ρ * h ρ) := by ring
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (hpos_den ρ hρ).2.2.le)
      (sub_nonpos.mpr (hbound_gh ρ hρ))

lemma log_inv_blaschke_bdry_le {R r r₁ : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r) (hrr₁ : r < r₁)
    (hr₁R : r₁ < R) {z w : ℂ} (hz1 : r₁ ≤ ‖z‖) (hzR : ‖z‖ < R) (hw : ‖w‖ ≤ r) :
    Real.log (1 / ‖blaschkeFactor R z w‖) ≤
      F_bdry (r / R) (r₁ / R) * Real.log (R / ‖z‖) := by
  set ρ := ‖z‖ / R; set s := ‖w‖ / R
  have hρ_mem : ρ ∈ Set.Ioo (r / R) 1 :=
    ⟨div_lt_div_of_pos_right (lt_of_lt_of_le hrr₁ hz1) hR, (div_lt_one hR).mpr hzR⟩
  have hr₁_mem : r₁ / R ∈ Set.Ioo (r / R) 1 :=
    ⟨div_lt_div_of_pos_right hrr₁ hR, (div_lt_one hR).mpr hr₁R⟩
  have hanti := F_bdry_antitoneOn (div_nonneg hr0 hR.le) (lt_trans hr₁_mem.1 hr₁_mem.2)
    hr₁_mem hρ_mem (div_le_div_of_nonneg_right hz1 hR.le)
  have hden_ge : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le z w
  have hzw_pos : 0 < ‖z‖ - ‖w‖ := by linarith
  have hpos_zw : 0 < ‖w - z‖ := lt_of_lt_of_le hzw_pos hden_ge
  have hbf_eq : 1 / ‖blaschkeFactor R z w‖ =
      ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ := by
    unfold blaschkeFactor; rw [norm_div, one_div_div, norm_div]
  rw [hbf_eq]
  have hnorm_le : ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ ≤
      (1 - ρ * (r / R)) / (ρ - r / R) := by
    have hs_le : s ≤ r / R := div_le_div_of_nonneg_right hw hR.le
    have hsq : ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ ^ 2 ≤
        ((1 - ρ * s) / (ρ - s)) ^ 2 := by
      have hid := blaschkeFactor_norm_sq_diff (r := R) z w
      conv_lhs =>
        rw [norm_div, div_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
        rw [show ‖(R : ℂ) ^ 2 - starRingEnd ℂ z * w‖ ^ 2 =
            R ^ 2 * ‖w - z‖ ^ 2 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) by linarith]
      have h1 : (R ^ 2 * ‖w - z‖ ^ 2 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2)) /
          (R ^ 2 * ‖w - z‖ ^ 2) =
          1 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) / (R ^ 2 * ‖w - z‖ ^ 2) := by
        rw [add_div, div_self (mul_pos (sq_pos_of_pos hR) (sq_pos_of_pos hpos_zw)).ne']
      have h2 : ((1 - ρ * s) / (ρ - s)) ^ 2 =
          1 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) / (R ^ 2 * (‖z‖ - ‖w‖) ^ 2) := by
        simp only [ρ, s]; field_simp [hR.ne', hzw_pos.ne']; ring
      rw [h1, h2]; refine add_le_add_right ?_ 1
      refine div_le_div_of_nonneg_left (mul_nonneg (by nlinarith [norm_nonneg z])
        (by nlinarith [norm_nonneg w])) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hzw_pos.le hden_ge 2) (sq_nonneg R))
    have hstep1 : ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ ≤
        (1 - ρ * s) / (ρ - s) := by
      refine le_of_sq_le_sq hsq (div_nonneg ?_ (by linarith [hρ_mem.1]))
      have hs_lt : s < 1 := (div_lt_one hR).mpr (lt_of_le_of_lt hw (lt_trans hrr₁ hr₁R))
      nlinarith [hρ_mem.2, div_nonneg (norm_nonneg z) hR.le, div_nonneg (norm_nonneg w) hR.le]
    have hstep2 : (1 - ρ * s) / (ρ - s) ≤ (1 - ρ * (r / R)) / (ρ - r / R) := by
      rw [div_le_div_iff₀ (by linarith [hρ_mem.1]) (by linarith [hρ_mem.1])]
      have h1r2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ_mem.2, div_nonneg (norm_nonneg z) hR.le]
      have : (1 - ρ * (r / R)) * (ρ - s) - (1 - ρ * s) * (ρ - r / R) =
          (r / R - s) * (1 - ρ ^ 2) := by ring
      nlinarith
    exact le_trans hstep1 hstep2
  have hnorm_pos : 0 < ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ := by
    rw [norm_div, norm_mul]
    refine div_pos ?_ (mul_pos (by simpa [Complex.norm_real, abs_of_pos hR] using hR) hpos_zw)
    have hlt : ‖starRingEnd ℂ z * w‖ < R ^ 2 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg z, norm_nonneg w, lt_of_le_of_lt hw (lt_trans hrr₁ hr₁R)]
    have hge := norm_sub_norm_le ((R : ℂ) ^ 2) (starRingEnd ℂ z * w)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at hge; linarith
  have hlog_le := Real.log_le_log hnorm_pos hnorm_le
  have hρ_pos : 0 < ρ := div_pos (lt_of_lt_of_le (lt_of_le_of_lt hr0 hrr₁) hz1) hR
  have hlog_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ_pos).mpr hρ_mem.2)
  have hlog_eq : Real.log (R / ‖z‖) = Real.log (1 / ρ) := by
    congr 1; simp only [ρ]; field_simp [hR.ne', (lt_of_lt_of_le (lt_of_le_of_lt hr0 hrr₁) hz1).ne']
  rw [hlog_eq]
  calc Real.log ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖
      ≤ Real.log ((1 - ρ * (r / R)) / (ρ - r / R)) := hlog_le
    _ = F_bdry (r / R) ρ * Real.log (1 / ρ) := by unfold F_bdry; field_simp [hlog_pos.ne']
    _ ≤ F_bdry (r / R) (r₁ / R) * Real.log (1 / ρ) :=
        mul_le_mul_of_nonneg_right hanti hlog_pos.le

private lemma intervalIntegrable_max_log_div {α a b : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun t : ℝ => max 0 (Real.log (α / t))) volume a b := by
  have hdom : IntervalIntegrable (fun t : ℝ => |Real.log α| + |Real.log t|) volume a b :=
    intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_log'.norm.congr_ae
      (Filter.Eventually.of_forall fun _ => by simp [Real.norm_eq_abs]))
  refine hdom.mono_fun
    (Measurable.aestronglyMeasurable
      (measurable_const.max (Real.measurable_log.comp (measurable_const.div measurable_id))))
    (Filter.Eventually.of_forall fun t => ?_)
  change ‖max 0 (Real.log (α / t))‖ ≤ ‖|Real.log α| + |Real.log t|‖
  rw [Real.norm_of_nonneg (le_max_left 0 _),
    Real.norm_of_nonneg (by positivity : 0 ≤ |Real.log α| + |Real.log t|)]
  by_cases ht : t = 0
  · subst ht; simp [Real.log_zero]
  · rw [Real.log_div hα.ne' ht]
    exact max_le (by positivity) (le_trans (le_abs_self _) (abs_sub _ _))

private lemma midpoint_log_sum_le {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (M : ℕ) :
    ∑ p ∈ Finset.range M, max 0 (Real.log (α / (((p : ℝ) + 1 / 2) * δ))) ≤ α / δ := by
  have hterm : ∀ p : ℕ,
      δ * max 0 (Real.log (α / (((p : ℝ) + 1 / 2) * δ))) ≤
        ∫ t in ((p : ℝ) * δ)..(((p : ℝ) + 1) * δ), max 0 (Real.log (α / t)) := by
    intro p
    by_cases hzero : α ≤ ((p : ℝ) + 1 / 2) * δ
    · rw [max_eq_left (Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr hzero)),
        mul_zero]
      exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => le_max_left 0 _
    · push Not at hzero
      set m := ((p : ℝ) + 1 / 2) * δ
      have hm : 0 < m := by positivity
      rw [max_eq_right (Real.log_nonneg ((one_le_div hm).mpr hzero.le))]
      have hlin_int : (∫ t in ((p : ℝ) * δ)..(((p : ℝ) + 1) * δ),
          (Real.log (α / m) - (t - m) / m)) = δ * Real.log (α / m) := by
        have h1 : IntervalIntegrable (fun _ : ℝ => Real.log (α / m)) volume
            ((p : ℝ) * δ) (((p : ℝ) + 1) * δ) := intervalIntegrable_const
        have h2 : IntervalIntegrable (fun t : ℝ => (t - m) / m) volume
            ((p : ℝ) * δ) (((p : ℝ) + 1) * δ) :=
          ((continuous_id.sub continuous_const).div_const m).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
          intervalIntegral.integral_comp_sub_right (fun x : ℝ => x / m) m,
          intervalIntegral.integral_div, integral_id]
        simp only [smul_eq_mul, m]; ring
      rw [← hlin_int]
      refine intervalIntegral.integral_mono_ae_restrict (by linarith)
        ((continuous_const.sub ((continuous_id.sub continuous_const).div_const m)).intervalIntegrable _ _)
        (intervalIntegrable_max_log_div hα) ?_
      change ∀ᵐ t ∂volume.restrict (Set.Icc ((p : ℝ) * δ) (((p : ℝ) + 1) * δ)),
        Real.log (α / m) - (t - m) / m ≤ max 0 (Real.log (α / t))
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc, MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null ?_ (Real.volume_singleton (a := 0))
      intro t ht; simp only [Set.mem_ofPred_eq, not_imp, Set.mem_Icc] at ht
      obtain ⟨⟨htlo, _⟩, hnot⟩ := ht
      by_cases ht0 : t = 0
      · simp [ht0]
      · exfalso
        have htpos : 0 < t := lt_of_le_of_ne (le_trans (mul_nonneg (Nat.cast_nonneg p) hδ.le) htlo) (Ne.symm ht0)
        have h1 := Real.log_le_sub_one_of_pos (div_pos htpos hm)
        rw [Real.log_div htpos.ne' hm.ne'] at h1
        have hconv : Real.log (α / m) - (t - m) / m ≤ Real.log (α / t) := by
          rw [Real.log_div hα.ne' htpos.ne', Real.log_div hα.ne' hm.ne']
          have : t / m - 1 = (t - m) / m := by field_simp [hm.ne']
          linarith
        exact hnot (le_trans hconv (le_max_right 0 _))
  have htelescope : (∑ p ∈ Finset.range M,
      ∫ t in ((p : ℝ) * δ)..(((p : ℝ) + 1) * δ), max 0 (Real.log (α / t))) =
      ∫ t in (0 : ℝ)..((M : ℝ) * δ), max 0 (Real.log (α / t)) := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, ih,
          intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_max_log_div hα) (intervalIntegrable_max_log_div hα)]
        push_cast; rfl
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.range M) => hterm p
  rw [← Finset.mul_sum, htelescope] at hsum
  have hsplit : (∫ t in (0 : ℝ)..α, Real.log (α / t)) = α := by
    calc (∫ t in (0 : ℝ)..α, Real.log (α / t))
        = ∫ t in (0 : ℝ)..α, (Real.log α - Real.log t) :=
          intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by
            rw [Set.uIoc_of_le hα.le] at ht; exact Real.log_div hα.ne' (by linarith [ht.1]))
      _ = (∫ _ in (0 : ℝ)..α, Real.log α) - (∫ t in (0 : ℝ)..α, Real.log t) :=
          intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log'
      _ = α := by rw [intervalIntegral.integral_const, integral_log]; simp [smul_eq_mul]
  have hle_alpha : (∫ t in (0 : ℝ)..((M : ℝ) * δ), max 0 (Real.log (α / t))) ≤ α := by
    have hfirst : (∫ t in (0 : ℝ)..α, max 0 (Real.log (α / t))) = α := by
      conv_rhs => rw [← hsplit]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le hα.le] at ht
      exact max_eq_right (Real.log_nonneg ((one_le_div ht.1).mpr ht.2))
    by_cases hM : (M : ℝ) * δ ≤ α
    · calc (∫ t in (0 : ℝ)..((M : ℝ) * δ), max 0 (Real.log (α / t)))
          ≤ ∫ t in (0 : ℝ)..α, max 0 (Real.log (α / t)) :=
            intervalIntegral.integral_mono_interval le_rfl (by positivity) hM
              (Filter.Eventually.of_forall fun _ => le_max_left 0 _) (intervalIntegrable_max_log_div hα)
        _ = α := hfirst
    · push Not at hM
      have hsecond : (∫ t in α..((M : ℝ) * δ), max 0 (Real.log (α / t))) = 0 := by
        conv_rhs => rw [← intervalIntegral.integral_zero (μ := volume) (a := α) (b := (M : ℝ) * δ)]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
        rw [Set.uIoc_of_le hM.le] at ht
        exact max_eq_left (Real.log_nonpos (div_nonneg hα.le (by linarith [ht.1]))
          ((div_le_one (by linarith [ht.1])).mpr ht.1.le))
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_max_log_div hα) (intervalIntegrable_max_log_div hα),
          hfirst, hsecond, add_zero]
  exact (le_div_iff₀ hδ).mpr (by linarith)

theorem exists_good_ray_weighted_3Nmax_plus_1 {ι : Type*}
    {α : ℝ} (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (N_max : ℕ) (S : Finset ι) (m : ι → ℕ) (ψ : ι → ℝ)
    (hcard : ∑ u ∈ S, m u ≤ N_max)
    (hm_pos : ∀ u ∈ S, 1 ≤ m u) :
    ∃ j : Fin (3 * N_max + 1),
      let θ : ℝ := if N_max = 0 then 0 else -α + (j : ℝ) * (2 * α / (3 * (N_max : ℝ)))
      θ ∈ Set.Icc (-α) α ∧
      (∀ u ∈ S, 0 < angDist θ (ψ u)) ∧
      ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist θ (ψ u))) ≤
        (∑ u ∈ S, (m u : ℝ)) * (kappa1 + Real.log (1 / A0 α)) := by
  by_cases h0 : N_max = 0
  · subst h0
    have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have : 1 ≤ ∑ v ∈ S, m v := le_trans (hm_pos u hu) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu)
      omega
    subst hS_empty
    refine ⟨⟨0, by omega⟩, ?_, by simp, by simp⟩
    simp only [↓reduceIte, Set.mem_Icc]; exact ⟨by linarith, hα0.le⟩
  · have hN_pos : (0 : ℝ) < (N_max : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    set K := 3 * N_max + 1
    set δ : ℝ := 2 * α / (3 * (N_max : ℝ))
    have hδ_pos : 0 < δ := by positivity
    let θ : Fin K → ℝ := fun j => -α + (j : ℝ) * δ
    have hθ_mem : ∀ j : Fin K, θ j ∈ Set.Icc (-α) α := fun j => by
      refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg j.val) hδ_pos.le], ?_⟩
      have hj : (j : ℝ) ≤ 3 * (N_max : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
      have : (j : ℝ) * δ ≤ 2 * α := by
        calc (j : ℝ) * δ ≤ (3 * (N_max : ℝ)) * δ := mul_le_mul_of_nonneg_right hj hδ_pos.le
          _ = 2 * α := by simp only [δ]; field_simp [hN_pos.ne']
      linarith
    have hθ_sep : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → δ ≤ angDist (θ j₁) (θ j₂) := by
      intro j₁ j₂ hne
      have hdiff_le : |θ j₁ - θ j₂| ≤ 2 * α := by
        have h1 := hθ_mem j₁; have h2 := hθ_mem j₂
        exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hdiff_lt_pi : |θ j₁ - θ j₂| < Real.pi := lt_of_le_of_lt hdiff_le (by linarith)
      have hk0 : ⌊(θ j₁ - θ j₂ + Real.pi) / (2 * Real.pi)⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        exact ⟨div_nonneg (by linarith [(abs_lt.mp hdiff_lt_pi).1]) h2pi.le,
          (div_lt_one h2pi).mpr (by linarith [(abs_lt.mp hdiff_lt_pi).2])⟩
      unfold angDist; rw [hk0, Int.cast_zero, mul_zero, sub_zero]
      have hval : |θ j₁ - θ j₂| = |(j₁ : ℝ) - (j₂ : ℝ)| * δ := by
        simp only [θ]; rw [show -α + (j₁ : ℝ) * δ - (-α + (j₂ : ℝ) * δ) = ((j₁ : ℝ) - (j₂ : ℝ)) * δ by ring,
          abs_mul, abs_of_pos hδ_pos]
      rw [hval]
      have h1 : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
        have hne_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
        have hz : (1 : ℤ) ≤ |(j₁.val : ℤ) - (j₂.val : ℤ)| := by
          rcases lt_or_gt_of_ne hne_val with h | h
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        exact_mod_cast hz
      nlinarith
    let G : Finset (Fin K) := Finset.univ.filter fun j => ∀ u ∈ S, δ / 2 ≤ angDist (θ j) (ψ u)
    have hbad_card : ∀ u ∈ S,
        (Finset.univ.filter fun j : Fin K => angDist (θ j) (ψ u) < δ / 2).card ≤ 1 := by
      intro u _
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      by_contra hne
      linarith [angDist_triangle (θ j₁) (ψ u) (θ j₂), angDist_symm (ψ u) (θ j₂),
        hθ_sep j₁ j₂ hne, (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]
    have hS_card_le : S.card ≤ N_max := by
      calc S.card = ∑ _ ∈ S, 1 := by simp
        _ ≤ ∑ u ∈ S, m u := Finset.sum_le_sum hm_pos
        _ ≤ N_max := hcard
    have hG_card : 2 * N_max + 1 ≤ G.card := by
      have hcomp : Gᶜ ⊆ S.biUnion fun u =>
          Finset.univ.filter fun j : Fin K => angDist (θ j) (ψ u) < δ / 2 := by
        intro j hj
        simp only [Finset.mem_compl, G, Finset.mem_filter, Finset.mem_univ, true_and,
          not_forall, not_le] at hj
        rcases hj with ⟨u, hu, hlt⟩
        exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩
      have hbad : Gᶜ.card ≤ N_max :=
        le_trans (Finset.card_le_card hcomp) <|
          le_trans Finset.card_biUnion_le <|
            le_trans (Finset.sum_le_sum hbad_card) (by simpa using hS_card_le)
      have htot := Finset.card_add_card_compl G
      simp only [Fintype.card_fin] at htot; omega
    have hG_ne : G.Nonempty := Finset.card_pos.mp (by omega)
    have hsingle : ∀ u ∈ S,
        ∑ j ∈ G, max 0 (Real.log (α / angDist (θ j) (ψ u))) ≤ 3 * (N_max : ℝ) := by
      intro u hu
      let f : Fin K → ℝ := fun j => max 0 (Real.log (α / angDist (θ j) (ψ u)))
      let band : Fin K → ℕ := fun j => Nat.floor (angDist (θ j) (ψ u) / δ - 1 / 2)
      have hband_le : ∀ j ∈ G, ((band j : ℝ) + 1 / 2) * δ ≤ angDist (θ j) (ψ u) := by
        intro j hj
        have hdj : δ / 2 ≤ angDist (θ j) (ψ u) := (Finset.mem_filter.mp hj).2 u hu
        have hnn : 0 ≤ angDist (θ j) (ψ u) / δ - 1 / 2 := by
          have : (1 / 2 : ℝ) ≤ angDist (θ j) (ψ u) / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
          linarith
        have hfl := Nat.floor_le hnn
        have : (band j : ℝ) + 1 / 2 ≤ angDist (θ j) (ψ u) / δ := by linarith
        exact (le_div_iff₀ hδ_pos).mp this
      have hband_card : ∀ p : ℕ, (G.filter fun j => band j = p).card ≤ 2 := by
        intro p
        set B := G.filter fun j => band j = p
        let wrap : Fin K → ℝ := fun j =>
          (θ j - ψ u) - 2 * Real.pi * (⌊(θ j - ψ u + Real.pi) / (2 * Real.pi)⌋ : ℝ)
        have hwrap : ∀ j : Fin K, |wrap j| = angDist (θ j) (ψ u) := fun _ => rfl
        have hsame : ∀ j₁ ∈ B, ∀ j₂ ∈ B, j₁ ≠ j₂ →
            (0 ≤ wrap j₁ ∧ 0 ≤ wrap j₂) ∨ (wrap j₁ < 0 ∧ wrap j₂ < 0) → False := by
          intro j₁ hj₁ j₂ hj₂ hne hsign
          have h1_lo : ((p : ℝ) + 1 / 2) * δ ≤ |wrap j₁| := by
            have := hband_le j₁ (Finset.mem_filter.mp hj₁).1
            rwa [(Finset.mem_filter.mp hj₁).2] at this
          have h1_hi : |wrap j₁| < ((p : ℝ) + 3 / 2) * δ := by
            have hfl := Nat.lt_floor_add_one (angDist (θ j₁) (ψ u) / δ - 1 / 2)
            have hbd : (Nat.floor (angDist (θ j₁) (ψ u) / δ - 1 / 2) : ℝ) = (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hj₁).2
            have hlt : angDist (θ j₁) (ψ u) / δ < (p : ℝ) + 3 / 2 := by linarith
            rw [hwrap j₁]
            exact (div_lt_iff₀ hδ_pos).mp hlt
          have h2_lo : ((p : ℝ) + 1 / 2) * δ ≤ |wrap j₂| := by
            have := hband_le j₂ (Finset.mem_filter.mp hj₂).1
            rwa [(Finset.mem_filter.mp hj₂).2] at this
          have h2_hi : |wrap j₂| < ((p : ℝ) + 3 / 2) * δ := by
            have hfl := Nat.lt_floor_add_one (angDist (θ j₂) (ψ u) / δ - 1 / 2)
            have hbd : (Nat.floor (angDist (θ j₂) (ψ u) / δ - 1 / 2) : ℝ) = (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hj₂).2
            have hlt : angDist (θ j₂) (ψ u) / δ < (p : ℝ) + 3 / 2 := by linarith
            rw [hwrap j₂]
            exact (div_lt_iff₀ hδ_pos).mp hlt
          have hw_lt : |wrap j₁ - wrap j₂| < δ := by
            rcases hsign with ⟨s1, s2⟩ | ⟨s1, s2⟩
            · rw [abs_of_nonneg s1] at h1_lo h1_hi
              rw [abs_of_nonneg s2] at h2_lo h2_hi
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            · rw [abs_of_neg s1] at h1_lo h1_hi
              rw [abs_of_neg s2] at h2_lo h2_hi
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
          have hcong : angDist (θ j₁) (θ j₂) ≤ |wrap j₁ - wrap j₂| := by
            have hcos : Real.cos (θ j₁ - θ j₂) = Real.cos (wrap j₁ - wrap j₂) := by
              have hdiff : θ j₁ - θ j₂ = (wrap j₁ - wrap j₂) +
                  ((⌊(θ j₁ - ψ u + Real.pi) / (2 * Real.pi)⌋ -
                    ⌊(θ j₂ - ψ u + Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
                simp only [wrap, Int.cast_sub]; ring
              rw [hdiff, Real.cos_add_int_mul_two_pi]
            have h2 : |wrap j₁ - wrap j₂| ≤ Real.pi := by
              have hN1 : (1 : ℝ) ≤ 3 * (N_max : ℝ) := by
                have hNmax1 : (1 : ℝ) ≤ (N_max : ℝ) := by
                  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
                linarith
              have hδ_le : δ ≤ 2 * α := by
                simpa [δ] using div_le_self (by positivity : (0 : ℝ) ≤ 2 * α) hN1
              linarith
            have hcos2 : Real.cos (angDist (θ j₁) (θ j₂)) = Real.cos |wrap j₁ - wrap j₂| := by
              rw [cos_angDist, hcos, Real.cos_abs]
            exact (Real.strictAntiOn_cos.injOn
              ⟨angDist_nonneg _ _, angDist_le_pi _ _⟩ ⟨abs_nonneg _, h2⟩ hcos2).le
          linarith [hθ_sep j₁ j₂ hne]
        have hpos_le : (B.filter fun j => 0 ≤ wrap j).card ≤ 1 :=
          Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
            by_contra hne
            exact hsame j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hne
              (Or.inl ⟨(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2⟩)
        have hneg_le : (B.filter fun j => ¬ 0 ≤ wrap j).card ≤ 1 :=
          Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
            by_contra hne
            exact hsame j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hne
              (Or.inr ⟨not_le.mp (Finset.mem_filter.mp hj₁).2, not_le.mp (Finset.mem_filter.mp hj₂).2⟩)
        have hsplit := Finset.card_filter_add_card_filter_not (s := B) (p := fun j => 0 ≤ wrap j)
        omega
      calc ∑ j ∈ G, f j
          ≤ ∑ p ∈ G.image band, ∑ j ∈ G.filter (fun j => band j = p), f j := by
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => le_max_left 0 _)
              exact Finset.mem_biUnion.mpr ⟨band j, Finset.mem_image_of_mem _ hj,
                Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
            · intro p₁ _ p₂ _ hne
              refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => hne ?_
              rw [← (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]
        _ ≤ ∑ p ∈ G.image band, 2 * max 0 (Real.log (α / (((p : ℝ) + 1 / 2) * δ))) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hpt : ∀ j ∈ G.filter (fun j => band j = p),
                f j ≤ max 0 (Real.log (α / (((p : ℝ) + 1 / 2) * δ))) := by
              intro j hj
              have hjp := (Finset.mem_filter.mp hj).2
              have hlb := hband_le j (Finset.mem_filter.mp hj).1
              rw [hjp] at hlb
              exact max_le_max_left 0 (Real.log_le_log (div_pos hα0 (by
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2 u hu
                linarith)) (div_le_div_of_nonneg_left hα0.le (by positivity) hlb))
            calc ∑ j ∈ G.filter (fun j => band j = p), f j
                ≤ ∑ _ ∈ G.filter (fun j => band j = p),
                    max 0 (Real.log (α / (((p : ℝ) + 1 / 2) * δ))) := Finset.sum_le_sum hpt
              _ = ((G.filter (fun j => band j = p)).card : ℝ) *
                    max 0 (Real.log (α / (((p : ℝ) + 1 / 2) * δ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 2 * max 0 (Real.log (α / (((p : ℝ) + 1 / 2) * δ))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hband_card p) (le_max_left 0 _)
        _ ≤ 2 * ∑ p ∈ Finset.range ((G.image band).sup id + 1),
              max 0 (Real.log (α / (((p : ℝ) + 1 / 2) * δ))) := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => le_max_left 0 _)
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hp))
        _ ≤ 2 * (α / δ) := mul_le_mul_of_nonneg_left (midpoint_log_sum_le hα0 hδ_pos _) (by norm_num)
        _ = 3 * (N_max : ℝ) := by simp only [δ]; field_simp [hα0.ne', hN_pos.ne']
    have hwavg :
        ∑ j ∈ G, ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist (θ j) (ψ u))) ≤
        (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * (Real.log (Real.pi / (2 * α)) + 3 / 2)) := by
      set c := Real.log (Real.pi / (2 * α))
      have hstep1 :
          ∑ j ∈ G, ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist (θ j) (ψ u)))
          ≤ ∑ j ∈ G, ∑ u ∈ S, (m u : ℝ) *
              (c + max 0 (Real.log (α / angDist (θ j) (ψ u)))) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun u hu => ?_
        exact mul_le_mul_of_nonneg_left
          (log_inv_sinMin_le_fAlpha hα0 hα_lt
            (lt_of_lt_of_le (by positivity) ((Finset.mem_filter.mp hj).2 u hu))
            (angDist_le_pi _ _))
          (Nat.cast_nonneg (m u))
      have hstep2 :
          ∑ j ∈ G, ∑ u ∈ S, (m u : ℝ) *
              (c + max 0 (Real.log (α / angDist (θ j) (ψ u))))
          = (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * c) +
            ∑ u ∈ S, (m u : ℝ) * ∑ j ∈ G, max 0 (Real.log (α / angDist (θ j) (ψ u))) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hfirst : ∑ j ∈ G, ∑ u ∈ S, (m u : ℝ) * c =
            (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * c) := by
          simp_rw [← Finset.sum_mul]
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
        have hsecond : ∑ j ∈ G, ∑ u ∈ S, (m u : ℝ) * max 0 (Real.log (α / angDist (θ j) (ψ u))) =
            ∑ u ∈ S, (m u : ℝ) * ∑ j ∈ G, max 0 (Real.log (α / angDist (θ j) (ψ u))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
        rw [hfirst, hsecond]
      have hstep3 :
          (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * c) +
            ∑ u ∈ S, (m u : ℝ) * ∑ j ∈ G, max 0 (Real.log (α / angDist (θ j) (ψ u)))
          ≤ (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * c) +
            ∑ u ∈ S, (m u : ℝ) * (3 * (N_max : ℝ)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun u hu => ?_)
        exact mul_le_mul_of_nonneg_left (hsingle u hu) (Nat.cast_nonneg (m u))
      have hstep4 :
          (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * c) +
            ∑ u ∈ S, (m u : ℝ) * (3 * (N_max : ℝ))
          ≤ (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * c) +
            (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * (3 / 2)) := by
        refine add_le_add le_rfl ?_
        rw [← Finset.sum_mul]
        have hGc : 2 * (N_max : ℝ) + 1 ≤ (G.card : ℝ) := by
          exact_mod_cast (by omega : 2 * N_max + 1 ≤ G.card)
        have hm_nn : 0 ≤ ∑ u ∈ S, (m u : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have h3 : 3 * (N_max : ℝ) ≤ (G.card : ℝ) * (3 / 2) := by nlinarith
        calc (∑ u ∈ S, (m u : ℝ)) * (3 * (N_max : ℝ))
            ≤ (∑ u ∈ S, (m u : ℝ)) * ((G.card : ℝ) * (3 / 2)) :=
              mul_le_mul_of_nonneg_left h3 hm_nn
          _ = (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * (3 / 2)) := by ring
      have hstep5 :
          (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * c) +
            (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * (3 / 2))
          = (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * (c + 3 / 2)) := by ring
      exact le_trans (le_trans (le_trans hstep1 (le_of_eq hstep2)) hstep3)
        (le_trans hstep4 (le_of_eq hstep5))
    have havg_bound :
        ∑ j ∈ G, ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist (θ j) (ψ u))) ≤
        (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * (kappa1 + Real.log (1 / A0 α))) := by
      refine le_trans hwavg ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      linarith [log_pi_div_two_alpha_le_kappa1 hα0]
    obtain ⟨jstar, hjstar_mem, hjstar_le⟩ :
        ∃ j ∈ G, ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist (θ j) (ψ u))) ≤
          (∑ u ∈ S, (m u : ℝ)) * (kappa1 + Real.log (1 / A0 α)) := by
      by_contra h
      push Not at h
      have hsum_gt :
          (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * (kappa1 + Real.log (1 / A0 α))) <
          ∑ j ∈ G, ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist (θ j) (ψ u))) := by
        calc (G.card : ℝ) * ((∑ u ∈ S, (m u : ℝ)) * (kappa1 + Real.log (1 / A0 α)))
            = ∑ _ ∈ G, ((∑ u ∈ S, (m u : ℝ)) * (kappa1 + Real.log (1 / A0 α))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ j ∈ G, ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist (θ j) (ψ u))) :=
              Finset.sum_lt_sum_of_nonempty hG_ne h
      linarith [havg_bound]
    refine ⟨jstar, ?_, ?_, ?_⟩
    · simpa [h0, θ, δ] using hθ_mem jstar
    · intro u hu
      have hk : δ / 2 ≤ angDist (θ jstar) (ψ u) := (Finset.mem_filter.mp hjstar_mem).2 u hu
      have hpos : 0 < angDist (θ jstar) (ψ u) := lt_of_lt_of_le (by linarith : (0 : ℝ) < δ / 2) hk
      simpa [h0, θ, δ] using hpos
    · simpa [h0, θ, δ] using hjstar_le

lemma eqOn_of_codiscreteWithin_open_continuous {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f =ᶠ[Filter.codiscreteWithin U] g) : Set.EqOn f g U := by
  intro x hx
  by_contra hne
  have hcf : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hx)
  have hcg : ContinuousAt g x := hg.continuousAt (hU.mem_nhds hx)
  have hdiff : ContinuousAt (fun z : ℂ => f z - g z) x := hcf.sub hcg
  have hne' : f x - g x ≠ 0 := sub_ne_zero.mpr hne
  have hev : ∀ᶠ z in nhds x, f z - g z ≠ 0 := hdiff.eventually_ne hne'
  have hUev : ∀ᶠ z in nhds x, z ∈ U := hU.mem_nhds hx
  set C : Set ℂ := U \ {z : ℂ | f z = g z}
  have hWev : C ∈ nhdsWithin x ({x}ᶜ : Set ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (hev.and hUev)] with z hz
    exact ⟨hz.2, sub_ne_zero.mp hz.1⟩
  have hacc : AccPt x (𝓟 C) := by
    rw [accPt_iff_frequently, Filter.frequently_iff]
    intro V hV
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hWev
    obtain ⟨δ, hδ, hVsub⟩ := Metric.mem_nhds_iff.mp hV
    set r : ℝ := min δ ε / 2
    have hmin : 0 < min δ ε := lt_min hδ hε
    have hr : 0 < r := half_pos hmin
    have hrδ : r < δ := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
    have hrε : r < ε := lt_of_lt_of_le (half_lt_self hmin) (min_le_right _ _)
    have hyne : x + (r : ℂ) ≠ x := by
      intro h
      have h0 : (r : ℂ) = 0 := by
        have := congrArg (fun z : ℂ => z - x) h
        simpa using this
      exact (Complex.ofReal_ne_zero.mpr hr.ne') h0
    refine ⟨x + (r : ℂ), hVsub ?_, hyne, hsub ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact hrδ
    · refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact hrε
      · simp [hyne]
  exact (mem_codiscreteWithin_accPt.mp hfg x hx) hacc

/-- Exact **Harnack inequality** for `-log ‖q w‖` where `q` is analytic and zero-free
    on `closedBall 0 R` with `‖q‖ ≤ 1` on `sphere 0 R`. -/
theorem harnack_neg_log_norm {R : ℝ} (hR : 0 < R) {q : ℂ → ℂ}
    (hq_an : AnalyticOnNhd ℂ q (closedBall 0 R))
    (hq_ne : ∀ z ∈ closedBall 0 R, q z ≠ 0)
    (hq_le : ∀ z ∈ sphere 0 R, ‖q z‖ ≤ 1)
    {w : ℂ} (hw : w ∈ ball 0 R) :
    -Real.log ‖q w‖ ≤ ((R + ‖w‖) / (R - ‖w‖)) * (-Real.log ‖q 0‖) := by
  let u : ℂ → ℝ := fun z => -Real.log ‖q z‖
  have hu_harm : HarmonicOnNhd u (closedBall 0 R) :=
    fun z hz => ((hq_an z hz).harmonicAt_log_norm (hq_ne z hz)).neg
  have hu_nn : ∀ z ∈ sphere 0 R, 0 ≤ u z := fun z hz => by
    have hpos : 0 < ‖q z‖ := norm_pos_iff.mpr (hq_ne z (sphere_subset_closedBall hz))
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le (hq_le z hz))
  have hpois := hu_harm.circleAverage_re_herglotzRieszKernel_smul hw
  have hmv : Real.circleAverage u 0 R = u 0 :=
    (hu_harm.mono (by simp [abs_of_pos hR])).circleAverage_eq
  change u w ≤ ((R + ‖w‖) / (R - ‖w‖)) * u 0
  rw [← hpois, ← hmv]
  have hK_le : ∀ z ∈ sphere 0 R,
      (Complex.re ∘ herglotzRieszKernel 0 w) z ≤ (R + ‖w‖) / (R - ‖w‖) := by
    intro z hz
    have h := re_herglotzRieszKernel_le hz hw
    simpa [herglotzRieszKernel_def] using h
  have hcont_u : ContinuousOn u (sphere 0 R) :=
    (fun z hz => ((hq_an z (sphere_subset_closedBall hz)).continuousAt.norm.log
      (norm_ne_zero_iff.mpr (hq_ne z (sphere_subset_closedBall hz)))).neg.continuousWithinAt)
  have hcont_K : ContinuousOn (Complex.re ∘ herglotzRieszKernel 0 w) (sphere 0 R) := by
    intro z hz
    have hne : z - w ≠ 0 := by
      intro h
      have heq : z = w := sub_eq_zero.mp h
      rw [heq] at hz
      have h1 : ‖w‖ = R := by simpa using hz
      have h2 : ‖w‖ < R := by simpa using hw
      linarith
    have hca : ContinuousAt (fun ζ => ((ζ + w) / (ζ - w)).re) z :=
      Complex.continuous_re.continuousAt.comp
        (((continuousAt_id (x := z)).add (continuousAt_const (x := z) (y := w))).div
          ((continuousAt_id (x := z)).sub (continuousAt_const (x := z) (y := w))) hne)
    have hca' : ContinuousAt (Complex.re ∘ herglotzRieszKernel 0 w) z := by
      convert hca using 1
      funext ζ
      simp [Function.comp, herglotzRieszKernel_def]
    exact hca'.continuousWithinAt
  have hmono : Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • u) 0 R ≤
      Real.circleAverage (((R + ‖w‖) / (R - ‖w‖)) • u) 0 R := by
    have hCint : CircleIntegrable (((R + ‖w‖) / (R - ‖w‖)) • u) 0 R := by
      have hfun : (((R + ‖w‖) / (R - ‖w‖)) • u) =
          fun z : ℂ => ((R + ‖w‖) / (R - ‖w‖)) * u z := by
        funext z
        simp [Pi.smul_apply, smul_eq_mul]
      rw [hfun]
      exact (continuousOn_const.mul hcont_u).circleIntegrable hR.le
    refine Real.circleAverage_mono
      (by simpa [abs_of_pos hR] using (hcont_K.smul hcont_u).circleIntegrable hR.le)
      hCint ?_
    intro z hz
    have hz' : z ∈ sphere 0 R := by simpa [abs_of_pos hR] using hz
    exact mul_le_mul_of_nonneg_right (hK_le z hz') (hu_nn z hz')
  calc Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • u) 0 R
      ≤ Real.circleAverage (((R + ‖w‖) / (R - ‖w‖)) • u) 0 R := hmono
    _ = ((R + ‖w‖) / (R - ‖w‖)) * Real.circleAverage u 0 R :=
        by rw [Real.circleAverage_smul, smul_eq_mul]

private lemma divisor_ball_support_finite {f : ℂ → ℂ} {r : ℝ}
    (hr1 : r < 1) (hf : AnalyticOnNhd ℂ f (ball 0 1)) :
    (MeromorphicOn.divisor f (ball 0 r)).support.Finite := by
  let r' := (r + 1) / 2
  have hrr' : r < r' := by dsimp [r']; linarith [hr1]
  have hr'1 : r' < 1 := by dsimp [r']; linarith [hr1]
  have hsub : ball (0 : ℂ) r ⊆ closedBall (0 : ℂ) r' :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrr'.le)
  have hf' : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r') :=
    hf.mono (Metric.closedBall_subset_ball hr'1)
  have hD'fin : (MeromorphicOn.divisor f (closedBall (0 : ℂ) r')).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (ProperSpace.isCompact_closedBall (0 : ℂ) r')
  have hrestrict : (MeromorphicOn.divisor f (closedBall (0 : ℂ) r')).restrict hsub =
      MeromorphicOn.divisor f (ball (0 : ℂ) r) :=
    MeromorphicOn.divisor_restrict hf'.meromorphicOn hsub
  rw [← hrestrict]
  refine hD'fin.subset ?_
  intro u hu
  have huV : u ∈ ball (0 : ℂ) r := by
    by_contra h
    have hz : ((MeromorphicOn.divisor f (closedBall (0 : ℂ) r')).restrict hsub) u = 0 := by
      rw [Function.locallyFinsuppWithin.restrict_apply]
      simp [h]
    rw [Function.mem_support] at hu
    exact hu hz
  have hDu : (MeromorphicOn.divisor f (closedBall (0 : ℂ) r')) u ≠ 0 := by
    have := (Function.mem_support.mp hu)
    rw [Function.locallyFinsuppWithin.restrict_apply] at this
    simpa [huV] using this
  exact Function.mem_support.mpr hDu

lemma blaschke_zero_factorization {f : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf0 : f 0 ≠ 0) :
    ∃ (g : ℂ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ u ∈ Z, ‖u‖ < r) ∧
      (∀ u ∈ Z, 1 ≤ m u) ∧
      (∀ u, u ∉ Z → MeromorphicOn.divisor f (ball 0 r) u = 0) ∧
      (∀ u ∈ Z, (m u : ℤ) = MeromorphicOn.divisor f (ball 0 r) u) ∧
      AnalyticOnNhd ℂ g (ball 0 r) ∧
      (∀ z ∈ ball 0 r, g z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) r,
        f z = (∏ u ∈ Z, (blaschkeFactor r u z) ^ (m u)) *
          (g z * ∏ u ∈ Z, (((r : ℂ) ^ 2 - starRingEnd ℂ u * z) / (r : ℂ)) ^ (m u))) := by
  let D := MeromorphicOn.divisor f (ball 0 r)
  have hDfin : D.support.Finite := divisor_ball_support_finite hr1 hf_an
  let Z := hDfin.toFinset
  have hZmem : ∀ u : ℂ, u ∈ Z ↔ D u ≠ 0 := by
    intro u
    rw [show u ∈ Z ↔ u ∈ D.support from Set.Finite.mem_toFinset hDfin]
    exact Function.mem_support
  have hDnonneg : ∀ u, 0 ≤ D u := fun u =>
    (Function.locallyFinsuppWithin.le_def.mp
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (hf_an.mono (Metric.ball_subset_ball hr1.le)))) u
  have hZnorm : ∀ u ∈ Z, ‖u‖ < r := by
    intro u hu
    have hmem : u ∈ ball (0 : ℂ) r :=
      Function.locallyFinsuppWithin.supportWithinDomain D (Function.mem_support.mpr ((hZmem u).mp hu))
    simpa [mem_ball, dist_zero_right] using hmem
  have hZpos : ∀ u ∈ Z, 1 ≤ (D u).toNat := by
    intro u hu
    have hne : D u ≠ 0 := (hZmem u).mp hu
    have hge : 0 ≤ D u := hDnonneg u
    have hpos : 0 < D u := lt_of_le_of_ne hge (Ne.symm hne)
    have hcast : ((D u).toNat : ℤ) = D u := Int.toNat_of_nonneg hge
    omega
  have h_r_an : AnalyticOnNhd ℂ f (ball 0 r) := hf_an.mono (Metric.ball_subset_ball hr1.le)
  have h_mer : MeromorphicOn f (ball 0 r) := h_r_an.meromorphicOn
  have hord0 : meromorphicOrderAt f 0 ≠ ⊤ := by
    have h0_an : AnalyticAt ℂ f 0 := hf_an 0 (by simp)
    rw [h0_an.meromorphicOrderAt_eq]
    have hao : analyticOrderAt f 0 = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hf0)
    simp [hao]
  have h2 : ∀ u : (ball 0 r : Set ℂ), meromorphicOrderAt f ↑u ≠ ⊤ := by
    intro u
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected h_mer
      (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr0) u.2 hord0
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := MeromorphicOn.extract_zeros_poles h_mer h2 hDfin
  have hms : Function.mulSupport (fun u : ℂ => (fun x : ℂ => x - u) ^ (D u)) ⊆ D.support := by
    intro u hu
    by_contra hnot
    apply hu
    have hDu0 : D u = 0 := by
      by_contra hne
      exact hnot (Function.mem_support.mpr hne)
    simp [hDu0]
  have hfin_prod : Function.HasFiniteMulSupport
      (fun u : ℂ => (fun x : ℂ => x - u) ^ (D u)) := hDfin.subset hms
  have hprod_z : ∀ z : ℂ, (∏ᶠ u : ℂ, (z - u) ^ (D u)) =
      ∏ u ∈ Z, (z - u) ^ ((D u).toNat) := by
    intro z
    have hmsz : Function.mulSupport (fun u : ℂ => (z - u) ^ (D u)) ⊆ D.support := by
      intro u hu
      by_contra hnot
      apply hu
      have hDu0 : D u = 0 := by
        by_contra hne
        exact hnot (Function.mem_support.mpr hne)
      simp [hDu0]
    rw [finprod_eq_prod_of_mulSupport_subset_of_finite
      (fun u : ℂ => (z - u) ^ (D u)) hmsz hDfin]
    refine Finset.prod_congr rfl fun u hu => ?_
    have hDcast : D u = ((D u).toNat : ℤ) := (Int.toNat_of_nonneg (hDnonneg u)).symm
    rw [hDcast]
    exact zpow_natCast (z - u) ((D u).toNat)
  have hprod_fun : (fun z : ℂ => ∏ᶠ u : ℂ, (z - u) ^ (D u)) =
      fun z : ℂ => ∏ u ∈ Z, (z - u) ^ ((D u).toNat) := funext hprod_z
  have hcont_Z : Continuous (fun z : ℂ => ∏ u ∈ Z, (z - u) ^ ((D u).toNat)) := by
    classical
    refine Finset.induction_on Z ?_ ?_
    · simp only [Finset.prod_empty]; exact continuous_const
    · intro u Z' hu ih
      have h1 : (fun z : ℂ => ∏ v ∈ insert u Z', (z - v) ^ ((D v).toNat)) =
          fun z : ℂ => (z - u) ^ ((D u).toNat) * ∏ v ∈ Z', (z - v) ^ ((D v).toNat) := by
        funext z; rw [Finset.prod_insert hu]
      rw [h1]
      exact ((continuous_id.sub continuous_const).pow _).mul ih
  have hcont_prod : ContinuousOn (fun z : ℂ => ∏ᶠ u : ℂ, (z - u) ^ (D u)) (ball 0 r) := by
    rw [hprod_fun]
    exact hcont_Z.continuousOn
  have hfg_eqOn : Set.EqOn f
      (fun z : ℂ => (∏ᶠ u : ℂ, (z - u) ^ (D u)) * g z) (ball 0 r) := by
    refine eqOn_of_codiscreteWithin_open_continuous isOpen_ball h_r_an.continuousOn ?_ ?_
    · exact hcont_prod.mul hg_an.continuousOn
    · filter_upwards [hfg] with z hz
      have hDunfold : (∏ᶠ (u : ℂ),
          (fun x : ℂ => x - u) ^ (MeromorphicOn.divisor f (ball 0 r) u)) =
          (∏ᶠ (u : ℂ), (fun x : ℂ => x - u) ^ (D u)) := rfl
      have hz2 : f z = ((∏ᶠ (u : ℂ), (fun x : ℂ => x - u) ^ (D u)) z) * g z := by
        simpa [Pi.smul_apply, smul_eq_mul, hDunfold] using hz
      rw [finprod_apply hfin_prod z] at hz2
      exact hz2
  have hden_ne : ∀ z ∈ ball (0 : ℂ) r, ∀ u ∈ Z,
      (r : ℂ) ^ 2 - starRingEnd ℂ u * z ≠ 0 := by
    intro z hz u hu
    have hzu : ‖u‖ < r := hZnorm u hu
    have hzv : ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hz
    intro h
    have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      norm_mul, Complex.norm_conj] at hnorm
    nlinarith [norm_nonneg u, norm_nonneg z]
  have hdecomp : ∀ z ∈ ball (0 : ℂ) r,
      (∏ u ∈ Z, (z - u) ^ ((D u).toNat)) =
        (∏ u ∈ Z, (blaschkeFactor r u z) ^ ((D u).toNat)) *
        (∏ u ∈ Z, (((r : ℂ) ^ 2 - starRingEnd ℂ u * z) / (r : ℂ)) ^ ((D u).toNat)) := by
    intro z hz
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [← mul_pow]
    congr 1
    symm
    have hB : (r : ℂ) ^ 2 - starRingEnd ℂ u * z ≠ 0 := hden_ne z hz u hu
    have hC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    calc blaschkeFactor r u z * (((r : ℂ) ^ 2 - starRingEnd ℂ u * z) / (r : ℂ))
        = ((r : ℂ) * (z - u) / ((r : ℂ) ^ 2 - starRingEnd ℂ u * z)) *
            (((r : ℂ) ^ 2 - starRingEnd ℂ u * z) / (r : ℂ)) := by
          unfold blaschkeFactor; rfl
      _ = ((r : ℂ) * (z - u) * ((r : ℂ) ^ 2 - starRingEnd ℂ u * z)) /
            (((r : ℂ) ^ 2 - starRingEnd ℂ u * z) * (r : ℂ)) := by
          rw [div_mul_div_comm]
      _ = ((r : ℂ) * (z - u)) / (r : ℂ) := by
          rw [mul_comm ((r : ℂ) * (z - u)) ((r : ℂ) ^ 2 - starRingEnd ℂ u * z)]
          exact mul_div_mul_left ((r : ℂ) * (z - u)) (r : ℂ) hB
      _ = z - u := mul_div_cancel_left₀ (z - u) hC
  refine ⟨g, Z, fun u => (D u).toNat, hZnorm, hZpos, ?_, ?_, hg_an, ?_, ?_⟩
  · intro u hu
    by_contra h
    exact hu ((hZmem u).mpr h)
  · intro u hu
    exact Int.toNat_of_nonneg (hDnonneg u)
  · intro z hz
    exact hg_ne ⟨z, hz⟩
  · intro z hz
    have h1 : f z = (∏ᶠ u : ℂ, (z - u) ^ (D u)) * g z := hfg_eqOn hz
    rw [h1, hprod_z z, hdecomp z hz]
    ring

private lemma angDist_eq_zero_of_mul_exp {t θ : ℝ} {u : ℂ} (ht : 0 < t)
    (h : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = u) : angDist θ u.arg = 0 := by
  have hnorm := congrArg norm h
  have ht_eq : t = ‖u‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp_ofReal_mul_I] using hnorm
  have h1 : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      (‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I) := by
    rw [h, Complex.norm_mul_exp_arg_mul_I]
  have hcast : (t : ℂ) = (‖u‖ : ℂ) := by exact_mod_cast ht_eq
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp ((u.arg : ℂ) * Complex.I) := by
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne') (by simpa [hcast] using h1)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im] at him
  norm_num at him
  have hsub : θ - u.arg = (n : ℝ) * (2 * Real.pi) := by linarith
  have hcos : Real.cos (angDist θ u.arg) = 1 := by
    rw [cos_angDist]
    exact (Real.cos_eq_one_iff (θ - u.arg)).mpr ⟨n, hsub.symm⟩
  have h0 : Real.cos (angDist θ u.arg) = Real.cos 0 := by simpa using hcos
  exact Real.strictAntiOn_cos.injOn
    ⟨angDist_nonneg θ u.arg, angDist_le_pi θ u.arg⟩
    ⟨le_rfl, Real.pi_pos.le⟩ h0

private lemma F_bdry_nonneg {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρ1 : ρ < 1) :
    0 ≤ F_bdry r ρ := by
  unfold F_bdry
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr hrρ
  have hden : 0 < ρ - r := by linarith
  have hnum_nn : 0 ≤ (1 - ρ * r) / (ρ - r) - 1 := by
    rw [sub_nonneg, one_le_div hden]
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ1.le) (by linarith : (0 : ℝ) ≤ 1 + r)]
  have hratio : 1 ≤ (1 - ρ * r) / (ρ - r) := by linarith
  have hlogpos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ0).mpr hρ1)
  exact div_nonneg (Real.log_nonneg hratio) hlogpos.le

private lemma finite_zeros_closedBall {f : ℂ → ℂ} {b : ℝ}
    (hb1 : b < 1) (hf_an : AnalyticOnNhd ℂ f (ball 0 1)) (hf0 : f 0 ≠ 0) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) b ∧ f z = 0}.Finite := by
  have hU : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isPreconnected
  have hor := AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (U := ball (0 : ℂ) 1) hf_an hU
  have hnot : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1) := by
    intro h
    have := h (mem_ball_self (by norm_num : (0 : ℝ) < 1))
    simpa using hf0 this
  have hcod : {x : ℂ | f x ≠ 0} ∈ Filter.codiscreteWithin (ball (0 : ℂ) 1) :=
    hor.resolve_left hnot
  have hKsub : closedBall (0 : ℂ) b ⊆ ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hb1
  have hKcomp : IsCompact (closedBall (0 : ℂ) b) := ProperSpace.isCompact_closedBall 0 b
  have hcodK : {x : ℂ | f x ≠ 0} ∈ Filter.codiscreteWithin (closedBall (0 : ℂ) b) :=
    (Filter.codiscreteWithin_mono hKsub) hcod
  have hfin := IsCompact.finite_sdiff_of_mem_codiscreteWithin hKcomp hcodK
  convert hfin using 1
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_not]

private lemma exists_zero_free_radius {f : ℂ → ℂ} {r₀ : ℝ}
    (hr₀1 : r₀ < 1) (hf_an : AnalyticOnNhd ℂ f (ball 0 1)) (hf0 : f 0 ≠ 0) :
    ∀ ε > 0, ∃ r : ℝ, r₀ < r ∧ r < 1 ∧ 1 - r < ε ∧
      ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0 := by
  intro ε hε
  classical
  set a := max r₀ (1 - ε)
  have ha1 : a < 1 := max_lt hr₀1 (by linarith)
  set b := (a + 1) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hfin := finite_zeros_closedBall hb1 hf_an hf0
  let F : Finset ℝ := (hfin.image norm).toFinset
  have hFmem : ∀ x : ℝ, x ∈ F ↔ ∃ z : ℂ, z ∈ closedBall (0 : ℂ) b ∧ f z = 0 ∧ ‖z‖ = x := by
    intro x
    change x ∈ (hfin.image norm).toFinset ↔
      ∃ z : ℂ, z ∈ closedBall (0 : ℂ) b ∧ f z = 0 ∧ ‖z‖ = x
    rw [Set.Finite.mem_toFinset (hfin.image norm)]
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz.1, hz.2, rfl⟩
    · rintro ⟨z, hz1, hz2, rfl⟩; exact ⟨z, ⟨hz1, hz2⟩, rfl⟩
  let H := F.filter (fun r => r ∈ Set.Ioo a b)
  have hr_exists : ∃ r ∈ Set.Ioo a b, r ∉ F := by
    by_cases hH : H = ∅
    · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      intro hmem
      have hmemH : (a + b) / 2 ∈ H := Finset.mem_filter.mpr ⟨hmem, ⟨by linarith, by linarith⟩⟩
      rw [hH] at hmemH
      simp at hmemH
    · have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH
      set u := H.min' hHne
      have hu_mem : u ∈ H := Finset.min'_mem H hHne
      have hu_gt : a < u := (Finset.mem_filter.mp hu_mem).2.1
      have hu_lt : u < b := (Finset.mem_filter.mp hu_mem).2.2
      obtain ⟨r, har, hru⟩ := exists_between hu_gt
      refine ⟨r, ⟨har, lt_trans hru hu_lt⟩, ?_⟩
      intro hmem
      have hmemH : r ∈ H := Finset.mem_filter.mpr ⟨hmem, ⟨har, lt_trans hru hu_lt⟩⟩
      have hle : u ≤ r := Finset.min'_le H r hmemH
      linarith
  obtain ⟨r, hr_ab, hr_notF⟩ := hr_exists
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_max_left _ _) hr_ab.1
  · exact lt_trans hr_ab.2 hb1
  · have : 1 - ε ≤ a := le_max_right _ _
    linarith [hr_ab.1]
  · intro z hz hfz
    have hzn : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
    have hzb : z ∈ closedBall (0 : ℂ) b := by
      simp only [mem_closedBall, dist_zero_right, hzn]
      exact le_of_lt hr_ab.2
    exact hr_notF ((hFmem r).mpr ⟨z, hzb, hfz, hzn⟩)

private lemma analyticAt_finset_prod {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {z : ℂ}
    (hF : ∀ u ∈ s, AnalyticAt ℂ (F u) z) :
    AnalyticAt ℂ (fun w => ∏ u ∈ s, F u w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z)
  | @insert a s ha ih =>
      have h1 : AnalyticAt ℂ (F a) z := hF a (by simp [ha])
      have h2 : AnalyticAt ℂ (fun w => ∏ u ∈ s, F u w) z :=
        ih (fun u hu => hF u (by simp [hu]))
      have hprod : (fun w : ℂ => ∏ u ∈ insert a s, F u w) =
          fun w : ℂ => F a w * ∏ u ∈ s, F u w := by
        funext w
        rw [Finset.prod_insert ha]
      rw [hprod]
      exact h1.mul h2

private lemma C_f_disk_eq_at_one (R ρ α : ℝ) :
    C_f_disk R ρ α = C_f_disk_r 1 R ρ α := by
  unfold C_f_disk C_f_disk_r F_bdry
  norm_num

private lemma continuousAt_H_disk {R : ℝ} (hR1 : R < 1) :
    ContinuousAt (fun r : ℝ => (r + R) / (r - R)) 1 := by
  have h1R : (1 : ℝ) - R ≠ 0 := by linarith
  exact (continuousAt_id.add continuousAt_const).div
    (continuousAt_id.sub continuousAt_const) h1R

private lemma continuousAt_K_disk {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ContinuousAt (fun r : ℝ => 1 + (kappa1 + Real.log (1 / A0 α)) / Real.log (r / ρ)) 1 := by
  have h1 : ContinuousAt (fun r : ℝ => r / ρ) 1 :=
    continuousAt_id.div continuousAt_const hρ0.ne'
  have h2 : ContinuousAt (fun r : ℝ => Real.log (r / ρ)) 1 := by
    apply h1.log
    show 1 / ρ ≠ 0
    exact (one_div_pos.mpr hρ0).ne'
  have hlog1 : Real.log (1 / ρ) ≠ 0 :=
    (Real.log_pos ((one_lt_div hρ0).mpr hρ1)).ne'
  have h3 : ContinuousAt (fun r : ℝ =>
      (kappa1 + Real.log (1 / A0 α)) / Real.log (r / ρ)) 1 := by
    apply continuousAt_const.div h2
    change Real.log (1 / ρ) ≠ 0
    exact hlog1
  exact continuousAt_const.add h3

private lemma continuousAt_F_disk {R ρ : ℝ} (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1) :
    ContinuousAt (fun r : ℝ => F_bdry (R / r) (ρ / r)) 1 := by
  unfold F_bdry
  have hρ0 : 0 < ρ := lt_trans hR0 hRρ
  have hρdiv : ContinuousAt (fun r : ℝ => ρ / r) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hRdiv : ContinuousAt (fun r : ℝ => R / r) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hρ1ne : ρ / 1 ≠ 0 := by norm_num; linarith
  have hden1ne : ρ / 1 - R / 1 ≠ 0 := by norm_num; linarith
  have hnum1ne : 1 - ρ / 1 * (R / 1) ≠ 0 := by norm_num; nlinarith [hR0, hRρ, hρ1]
  have hquot1ne : (1 - ρ / 1 * (R / 1)) / (ρ / 1 - R / 1) ≠ 0 :=
    div_ne_zero hnum1ne hden1ne
  have hden : ContinuousAt (fun r : ℝ => ρ / r - R / r) 1 := hρdiv.sub hRdiv
  have hnum : ContinuousAt (fun r : ℝ => 1 - ρ / r * (R / r)) 1 :=
    continuousAt_const.sub (hρdiv.mul hRdiv)
  have hquot : ContinuousAt (fun r : ℝ => (1 - ρ / r * (R / r)) / (ρ / r - R / r)) 1 :=
    hnum.div hden hden1ne
  have hlogquot : ContinuousAt (fun r : ℝ =>
      Real.log ((1 - ρ / r * (R / r)) / (ρ / r - R / r))) 1 :=
    hquot.log hquot1ne
  have h1div : ContinuousAt (fun r : ℝ => 1 / (ρ / r)) 1 :=
    continuousAt_const.div hρdiv hρ1ne
  have hlogden : ContinuousAt (fun r : ℝ => Real.log (1 / (ρ / r))) 1 := by
    apply h1div.log
    have hval : (1 : ℝ) / (ρ / 1) = 1 / ρ := by rw [div_one]
    have hpos : 0 < 1 / ρ := one_div_pos.mpr hρ0
    rw [hval]
    exact hpos.ne'
  have hlogden_ne : Real.log (1 / (ρ / 1)) ≠ 0 := by
    have hval : (1 : ℝ) / (ρ / 1) = 1 / ρ := by rw [div_one]
    rw [hval]
    exact (Real.log_pos ((one_lt_div hρ0).mpr hρ1)).ne'
  exact hlogquot.div hlogden hlogden_ne

private lemma C_f_disk_r_eventually_le {R ρ α : ℝ}
    (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1) :
    ∀ ε > 0, ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1),
      C_f_disk_r r R ρ α ≤ C_f_disk R ρ α + ε := by
  intro ε hε
  have hR1 : R < 1 := lt_trans hRρ hρ1
  have hρ0 : 0 < ρ := lt_trans hR0 hRρ
  set H : ℝ → ℝ := fun r => (r + R) / (r - R)
  set K : ℝ → ℝ := fun r => 1 + (kappa1 + Real.log (1 / A0 α)) / Real.log (r / ρ)
  set F : ℝ → ℝ := fun r => F_bdry (R / r) (ρ / r)
  have hHc : ContinuousAt H 1 := continuousAt_H_disk hR1
  have hKc : ContinuousAt K 1 := continuousAt_K_disk hρ0 hρ1
  have hFc : ContinuousAt F 1 := continuousAt_F_disk hR0 hRρ hρ1
  have hHev : ∀ᶠ r in nhds (1 : ℝ), H r ≤ H 1 + ε := by
    filter_upwards [hHc.tendsto.eventually (Iio_mem_nhds (by linarith : H 1 < H 1 + ε))] with r hr
    exact le_of_lt hr
  have hKev : ∀ᶠ r in nhds (1 : ℝ), K r ≤ K 1 + ε := by
    filter_upwards [hKc.tendsto.eventually (Iio_mem_nhds (by linarith : K 1 < K 1 + ε))] with r hr
    exact le_of_lt hr
  have hFev : ∀ᶠ r in nhds (1 : ℝ), F r ≤ F 1 + ε := by
    filter_upwards [hFc.tendsto.eventually (Iio_mem_nhds (by linarith : F 1 < F 1 + ε))] with r hr
    exact le_of_lt hr
  have hCeq : C_f_disk R ρ α = C_f_disk_r 1 R ρ α := C_f_disk_eq_at_one R ρ α
  have hH0le : H 1 ≤ C_f_disk R ρ α := by
    rw [hCeq]
    change H 1 ≤ max (H 1) (max (K 1) (F 1))
    exact le_max_left _ _
  have hK0le : K 1 ≤ C_f_disk R ρ α := by
    rw [hCeq]
    change K 1 ≤ max (H 1) (max (K 1) (F 1))
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hF0le : F 1 ≤ C_f_disk R ρ α := by
    rw [hCeq]
    change F 1 ≤ max (H 1) (max (K 1) (F 1))
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hmax_le : max (H 1 + ε) (max (K 1 + ε) (F 1 + ε)) ≤ C_f_disk R ρ α + ε := by
    refine max_le ?_ (max_le ?_ ?_) <;> linarith
  filter_upwards [nhdsWithin_le_nhds hHev, nhdsWithin_le_nhds hKev, nhdsWithin_le_nhds hFev]
    with r h1 h2 h3
  change max (H r) (max (K r) (F r)) ≤ C_f_disk R ρ α + ε
  exact le_trans (max_le_max h1 (max_le_max h2 h3)) hmax_le

private lemma exists_delta_C_f_disk_r_le {R ρ α : ℝ}
    (hR0 : 0 < R) (hRρ : R < ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, 1 - δ < r → r < 1 → C_f_disk_r r R ρ α ≤ C_f_disk R ρ α + ε := by
  have hev := C_f_disk_r_eventually_le (α := α) hR0 hRρ hρ1 ε hε
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨η / 2, half_pos hη, fun r hr1 hr2 => ?_⟩
  apply hsub
  refine ⟨?_, ?_⟩
  · rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  · exact hr2

theorem disk_riesz_blaschke_harnack_at_r
    {f : ℂ → ℂ} {M A R ρ r α θ : ℝ}
    (S : Finset ℂ) (m : ℂ → ℕ)
    (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ) (hρr : ρ < r) (hr1 : r < 1)
    (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) (hf0_ge : A ≤ ‖f 0‖)
    (hzf : ∀ z ∈ sphere 0 r, f z ≠ 0)
    (hS_sub : ∀ u ∈ S, u ∈ closedBall (0 : ℂ) ρ)
    (hS_div : ∀ u ∈ closedBall (0 : ℂ) ρ,
      MeromorphicOn.divisor f (closedBall (0 : ℂ) ρ) u = if u ∈ S then (m u : ℤ) else 0)
    (hm_pos : ∀ u ∈ S, 1 ≤ m u)
    (hθ_sep : ∀ u ∈ S, 0 < angDist θ u.arg)
    (hθ_sum : ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist θ u.arg)) ≤
        (∑ u ∈ S, (m u : ℝ)) * (kappa1 + Real.log (1 / A0 α))) :
    ∀ t ∈ Set.Icc (0 : ℝ) R,
      f ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 ∧
      Real.log (M / ‖f ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ≤
        C_f_disk_r r R ρ α * Real.log (M / A) := by
  classical
  have hr0 : 0 < r := lt_trans hR0 (lt_trans hRρ hρr)
  have hρ0 : 0 < ρ := lt_trans hR0 hRρ
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hf0 : f 0 ≠ 0 := by
    intro h
    have := hf0_ge
    rw [h, norm_zero] at this
    linarith
  have h_r_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) r) :=
    hf_an.mono (Metric.ball_subset_ball hr1.le)
  have h_mer : MeromorphicOn f (ball (0 : ℂ) r) := h_r_an.meromorphicOn
  obtain ⟨g, Z, mZ, hZnorm, hZpos, hZout, hZcast, hg_an, hg_ne, hdecomp⟩ :=
    blaschke_zero_factorization hr0 hr1 hf_an hf0
  let P : ℂ → ℂ := fun z => ∏ u ∈ Z, (blaschkeFactor r u z) ^ (mZ u)
  let H : ℂ → ℂ := fun z => ∏ u ∈ Z, (((r : ℂ) ^ 2 - starRingEnd ℂ u * z) / (r : ℂ)) ^ (mZ u)
  let q : ℂ → ℂ := fun z => if z ∈ ball (0 : ℂ) r then g z * H z else f z / P z
  have hden_closed : ∀ z ∈ closedBall (0 : ℂ) r, ∀ u ∈ Z,
      (r : ℂ) ^ 2 - starRingEnd ℂ u * z ≠ 0 := by
    intro z hz u hu
    intro h
    have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      norm_mul, Complex.norm_conj] at hnorm
    have hzu : ‖u‖ < r := hZnorm u hu
    have hzv : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
    nlinarith [norm_nonneg u, norm_nonneg z]
  have hH_ne : ∀ z ∈ ball (0 : ℂ) r, H z ≠ 0 := by
    intro z hz
    simp only [H]
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    exact pow_ne_zero _ (div_ne_zero (hden_closed z (Metric.ball_subset_closedBall hz) u hu) hrne)
  have hB_ne_sphere : ∀ z ∈ sphere (0 : ℂ) r, ∀ u ∈ Z, blaschkeFactor r u z ≠ 0 := by
    intro z hz u hu
    have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
    unfold blaschkeFactor
    refine div_ne_zero (mul_ne_zero hrne (sub_ne_zero.mpr ?_))
      (hden_closed z (by simpa [mem_closedBall, dist_zero_right] using hzr.le) u hu)
    intro hzu
    have : ‖u‖ = r := by rw [← hzu, hzr]
    linarith [hZnorm u hu]
  have hP_ne_sphere : ∀ z ∈ sphere (0 : ℂ) r, P z ≠ 0 := by
    intro z hz
    simp only [P]
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    exact pow_ne_zero _ (hB_ne_sphere z hz u hu)
  have hP_norm_sphere : ∀ z ∈ sphere (0 : ℂ) r, ‖P z‖ = 1 := by
    intro z hz
    have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
    simp only [P]
    rw [norm_prod]
    refine Finset.prod_eq_one fun u hu => ?_
    rw [norm_pow, blaschkeFactor_norm_eq_one_on_sphere hr0 (hZnorm u hu) hzr, one_pow]
  have hB_an_closed : ∀ z ∈ closedBall (0 : ℂ) r, ∀ u ∈ Z,
      AnalyticAt ℂ (fun w => blaschkeFactor r u w) z := by
    intro z hz u hu
    unfold blaschkeFactor
    have hnum : AnalyticAt ℂ (fun w : ℂ => (r : ℂ) * (w - u)) z :=
      analyticAt_const.mul (analyticAt_id.sub (analyticAt_const (v := u)))
    have hden : AnalyticAt ℂ (fun w : ℂ => (r : ℂ) ^ 2 - starRingEnd ℂ u * w) z :=
      (analyticAt_const (v := (r : ℂ) ^ 2)).sub
        ((analyticAt_const (v := starRingEnd ℂ u)).mul analyticAt_id)
    exact hnum.div hden (hden_closed z hz u hu)
  have hP_an_closed : ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ P z := by
    intro z hz
    exact analyticAt_finset_prod Z (fun u hu => (hB_an_closed z hz u hu).pow (mZ u))
  have hH_an : ∀ z : ℂ, AnalyticAt ℂ H z := by
    intro z
    refine analyticAt_finset_prod Z (z := z) (fun u _ => ?_)
    have hbase : AnalyticAt ℂ
        (fun w : ℂ => ((r : ℂ) ^ 2 - starRingEnd ℂ u * w) / (r : ℂ)) z :=
      ((analyticAt_const (v := (r : ℂ) ^ 2)).sub
        ((analyticAt_const (v := starRingEnd ℂ u)).mul analyticAt_id)).div
        analyticAt_const hrne
    exact hbase.pow (mZ u)
  have hdecomp' : ∀ z ∈ ball (0 : ℂ) r, f z = P z * q z := by
    intro z hz
    have h := hdecomp z hz
    have hq : q z = g z * H z := by
      dsimp only [q]
      rw [ite_eq_left hz]
    rw [hq]
    exact h
  have hP0_le : ‖P 0‖ ≤ 1 := by
    have hnorm : ‖P 0‖ = ∏ u ∈ Z, (‖u‖ / r) ^ (mZ u) := by
      simp only [P]
      rw [norm_prod]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [norm_pow, blaschkeFactor_at_zero hr0 u]
    rw [hnorm]
    have hprod_le : ∀ S ⊆ Z, ∏ u ∈ S, (‖u‖ / r) ^ (mZ u) ≤ 1 := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
          rw [Finset.prod_insert ha]
          have haZ : a ∈ Z := hS (Finset.mem_insert_self a S)
          have hSZ : S ⊆ Z := fun v hv => hS (Finset.mem_insert_of_mem hv)
          have ha0 : 0 ≤ ‖a‖ / r := div_nonneg (norm_nonneg a) hr0.le
          have ha1 : ‖a‖ / r ≤ 1 := (div_le_one hr0).mpr (le_of_lt (hZnorm a haZ))
          have hpow1 : (‖a‖ / r) ^ (mZ a) ≤ 1 := pow_le_one₀ ha0 ha1
          have hprod0 : 0 ≤ ∏ v ∈ S, (‖v‖ / r) ^ (mZ v) :=
            Finset.prod_nonneg fun v _ => pow_nonneg (div_nonneg (norm_nonneg v) hr0.le) _
          calc (‖a‖ / r) ^ (mZ a) * ∏ v ∈ S, (‖v‖ / r) ^ (mZ v)
              ≤ 1 * ∏ v ∈ S, (‖v‖ / r) ^ (mZ v) :=
                mul_le_mul_of_nonneg_right hpow1 hprod0
            _ = ∏ v ∈ S, (‖v‖ / r) ^ (mZ v) := one_mul _
            _ ≤ 1 := ih hSZ
    exact hprod_le Z (fun _ h => h)
  have hD_zero : MeromorphicOn.divisor f (ball (0 : ℂ) r) 0 = 0 := by
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply h_r_an h0mem]
    have hao : analyticOrderAt f 0 = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hf0)
    simp [hao]
  have hZ_ne0 : ∀ u ∈ Z, u ≠ 0 := by
    intro u hu huz
    have hmne : (mZ u : ℤ) ≠ 0 := by
      have := hZpos u hu; omega
    have hDne : MeromorphicOn.divisor f (ball (0 : ℂ) r) u ≠ 0 := by
      rw [← hZcast u hu]; exact hmne
    rw [huz] at hDne
    exact hDne hD_zero
  have hP0_ne : P 0 ≠ 0 := by
    simp only [P]
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    refine pow_ne_zero _ ?_
    have hnorm : ‖blaschkeFactor r u 0‖ = ‖u‖ / r := blaschkeFactor_at_zero hr0 u
    have hposu : 0 < ‖u‖ := norm_pos_iff.mpr (hZ_ne0 u hu)
    rw [← norm_pos_iff, hnorm]
    exact div_pos hposu hr0
  have hP0_log : Real.log (1 / ‖P 0‖) =
      ∑ u ∈ Z, (mZ u : ℝ) * Real.log (r / ‖u‖) := by
    have hnorm : ‖P 0‖ = ∏ u ∈ Z, (‖u‖ / r) ^ (mZ u) := by
      simp only [P]
      rw [norm_prod]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [norm_pow, blaschkeFactor_at_zero hr0 u]
    have hprod_ne : ∀ u ∈ Z, (‖u‖ / r) ^ (mZ u) ≠ 0 := fun u hu =>
      pow_ne_zero _ (div_ne_zero (norm_ne_zero_iff.mpr (hZ_ne0 u hu)) hr0.ne')
    rw [hnorm, one_div, Real.log_inv, Real.log_prod hprod_ne, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Real.log_pow]
    have hposu : 0 < ‖u‖ := norm_pos_iff.mpr (hZ_ne0 u hu)
    have hlog : Real.log (‖u‖ / r) = -Real.log (r / ‖u‖) := by
      rw [Real.log_div hposu.ne' hr0.ne', Real.log_div hr0.ne' hposu.ne']; ring
    rw [hlog]; ring
  have hD_restrict : ∀ u ∈ closedBall (0 : ℂ) ρ,
      MeromorphicOn.divisor f (ball (0 : ℂ) r) u =
        MeromorphicOn.divisor f (closedBall (0 : ℂ) ρ) u := by
    intro u hu
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) r := Metric.closedBall_subset_ball hρr
    have h := congrArg (fun E => E u) (MeromorphicOn.divisor_restrict h_mer hsub)
    rw [Function.locallyFinsuppWithin.restrict_apply] at h
    simpa [hu] using h
  have hZin_eq : Z.filter (fun u => ‖u‖ ≤ ρ) = S := by
    ext u
    constructor
    · intro hu
      have huZ : u ∈ Z := (Finset.mem_filter.mp hu).1
      have hun : ‖u‖ ≤ ρ := (Finset.mem_filter.mp hu).2
      have huc : u ∈ closedBall (0 : ℂ) ρ := by
        simpa [mem_closedBall, dist_zero_right] using hun
      have hDne : MeromorphicOn.divisor f (ball (0 : ℂ) r) u ≠ 0 := by
        have hm : (mZ u : ℤ) ≠ 0 := by
          have := hZpos u huZ; omega
        rw [← hZcast u huZ]; exact hm
      have hDρne : MeromorphicOn.divisor f (closedBall (0 : ℂ) ρ) u ≠ 0 := by
        rw [← hD_restrict u huc]; exact hDne
      by_contra huS
      have hzero := hS_div u huc
      rw [ite_eq_right huS] at hzero
      exact hDρne hzero
    · intro huS
      have huc : u ∈ closedBall (0 : ℂ) ρ := hS_sub u huS
      have huZ : u ∈ Z := by
        by_contra huZ
        have hzero : MeromorphicOn.divisor f (ball (0 : ℂ) r) u = 0 := hZout u huZ
        have hDρ : MeromorphicOn.divisor f (closedBall (0 : ℂ) ρ) u = (m u : ℤ) := by
          have := hS_div u huc
          rw [ite_eq_left huS] at this
          exact this
        have hm : (m u : ℤ) ≠ 0 := by
          have := hm_pos u huS; omega
        rw [hD_restrict u huc, hDρ] at hzero
        exact hm hzero
      exact Finset.mem_filter.mpr ⟨huZ, by
        simpa [mem_closedBall, dist_zero_right] using huc⟩
  have hZin_weight : ∀ u ∈ S, mZ u = m u := by
    intro u huS
    have huc : u ∈ closedBall (0 : ℂ) ρ := hS_sub u huS
    have huZ : u ∈ Z := by
      have huZf : u ∈ Z.filter (fun u => ‖u‖ ≤ ρ) := by rw [hZin_eq]; exact huS
      exact (Finset.mem_filter.mp huZf).1
    have hDρ : MeromorphicOn.divisor f (closedBall (0 : ℂ) ρ) u = (m u : ℤ) := by
      have := hS_div u huc
      rw [ite_eq_left huS] at this
      exact this
    have hcast : (mZ u : ℤ) = (m u : ℤ) := by
      rw [hZcast u huZ, hD_restrict u huc, hDρ]
    exact_mod_cast hcast
  have hS_ne0 : ∀ u ∈ S, u ≠ 0 := by
    intro u huS
    have huZf : u ∈ Z.filter (fun u => ‖u‖ ≤ ρ) := by rw [hZin_eq]; exact huS
    exact hZ_ne0 u (Finset.mem_filter.mp huZf).1
  have hS_norm_lt : ∀ u ∈ S, ‖u‖ < r := by
    intro u huS
    have huc : u ∈ closedBall (0 : ℂ) ρ := hS_sub u huS
    have hun : ‖u‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using huc
    exact lt_of_le_of_lt hun hρr
  have hq_ne_ball : ∀ z ∈ ball (0 : ℂ) r, q z ≠ 0 := by
    intro z hz
    have h1 : q z = g z * H z := by
      dsimp only [q]
      rw [ite_eq_left hz]
    rw [h1]
    exact mul_ne_zero (hg_ne z hz) (hH_ne z hz)
  have hq_ne_closed : ∀ z ∈ closedBall (0 : ℂ) r, q z ≠ 0 := by
    intro z hz
    by_cases hzb : z ∈ ball (0 : ℂ) r
    · exact hq_ne_ball z hzb
    · have hzsphere : z ∈ sphere (0 : ℂ) r := by
        have hmem : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
        have hnot : ¬ ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hzb
        simp only [mem_sphere, dist_zero_right]
        exact le_antisymm hmem (le_of_not_gt hnot)
      have hq_eq : q z = f z / P z := by
        dsimp only [q]
        rw [ite_eq_right hzb]
      rw [hq_eq]
      exact div_ne_zero (hzf z hzsphere) (hP_ne_sphere z hzsphere)
  have hq_an : AnalyticOnNhd ℂ q (closedBall (0 : ℂ) r) := by
    intro z hz
    by_cases hzb : z ∈ ball (0 : ℂ) r
    · have hev : q =ᶠ[nhds z] (fun w => g w * H w) := by
        filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
        dsimp only [q]
        rw [ite_eq_left hw]
      exact ((hg_an z hzb).mul (hH_an z)).congr hev.symm
    · have hzsphere : z ∈ sphere (0 : ℂ) r := by
        have hmem : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
        have hnot : ¬ ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hzb
        simp only [mem_sphere, dist_zero_right]
        exact le_antisymm hmem (le_of_not_gt hnot)
      have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hzsphere
      have hf_an_z : AnalyticAt ℂ f z := hf_an z (by
        simp only [mem_ball, dist_zero_right]
        rw [hzr]; exact hr1)
      have hP_an_z : AnalyticAt ℂ P z := hP_an_closed z hz
      have hPz : P z ≠ 0 := hP_ne_sphere z hzsphere
      have hevP : ∀ᶠ w in nhds z, P w ≠ 0 := hP_an_z.continuousAt.eventually_ne hPz
      have hev : q =ᶠ[nhds z] (fun w => f w / P w) := by
        filter_upwards [hevP] with w hwP
        by_cases hwb : w ∈ ball (0 : ℂ) r
        · have hfw : f w = P w * q w := hdecomp' w hwb
          have : f w / P w = q w := by
            rw [hfw, mul_div_cancel_left₀ (q w) hwP]
          exact this.symm
        · dsimp only [q]
          rw [ite_eq_right hwb]
      exact (hf_an_z.div hP_an_z hPz).congr hev.symm
  have hq_le_sphere : ∀ z ∈ sphere (0 : ℂ) r, ‖q z‖ ≤ M := by
    intro z hz
    have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
    have hzb : z ∉ ball (0 : ℂ) r := by
      intro h
      have h1 : ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using h
      linarith
    have hq_eq : q z = f z / P z := by
      dsimp only [q]
      rw [ite_eq_right hzb]
    rw [hq_eq, norm_div, hP_norm_sphere z hz]
    have hfz_le : ‖f z‖ ≤ M := hf_le z (by
      simp only [mem_ball, dist_zero_right]
      rw [hzr]; exact hr1)
    rw [div_one]
    exact hfz_le
  have hq0_lower : A ≤ ‖q 0‖ := by
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
    have hf0_eq : f 0 = P 0 * q 0 := hdecomp' 0 h0b
    have hnorm : ‖f 0‖ = ‖P 0‖ * ‖q 0‖ := by rw [hf0_eq, norm_mul]
    nlinarith [hf0_ge, hP0_le, norm_nonneg (P 0), norm_nonneg (q 0), hnorm]
  have hq0_le_M : ‖q 0‖ ≤ M := by
    have hdiff : DiffContOnCl ℂ q (ball (0 : ℂ) r) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact hq_an.differentiableOn
    have hfront : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖q z‖ ≤ M := by
      intro z hz
      rw [frontier_ball (0 : ℂ) hr0.ne'] at hz
      exact hq_le_sphere z hz
    have hzmem : (0 : ℂ) ∈ closure (ball (0 : ℂ) r) := by
      rw [closure_ball (0 : ℂ) hr0.ne']
      simp [mem_closedBall, hr0.le]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hdiff hfront hzmem
  have hq0_pos : 0 < ‖q 0‖ :=
    norm_pos_iff.mpr (hq_ne_closed 0 (by rw [mem_closedBall, dist_self]; exact hr0.le))
  have hq0_log_le : Real.log (M / ‖q 0‖) ≤ Real.log (M / A) :=
    Real.log_le_log (div_pos hM hq0_pos) (div_le_div_of_nonneg_left hM.le hA hq0_lower)
  have hq0_log_nonneg : 0 ≤ Real.log (M / ‖q 0‖) :=
    Real.log_nonneg ((one_le_div hq0_pos).mpr hq0_le_M)
  have hq_an_div : AnalyticOnNhd ℂ (fun z => q z / M) (closedBall (0 : ℂ) r) :=
    hq_an.div_const
  have hq_div_ne : ∀ z ∈ closedBall (0 : ℂ) r, q z / M ≠ 0 := by
    intro z hz
    exact div_ne_zero (hq_ne_closed z hz) (Complex.ofReal_ne_zero.mpr hM.ne')
  have hq_div_le : ∀ z ∈ sphere (0 : ℂ) r, ‖q z / M‖ ≤ 1 := by
    intro z hz
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le,
      div_le_one hM]
    exact hq_le_sphere z hz
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have htR : t ≤ R := ht.2
  have ht_r : t < r := lt_of_le_of_lt htR (lt_trans hRρ hρr)
  let w : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = t := by
    simp [w, Complex.norm_real, Real.norm_of_nonneg ht0, Complex.norm_exp_ofReal_mul_I]
  have hw_ball : w ∈ ball (0 : ℂ) r := by
    simp only [mem_ball, dist_zero_right, hw_norm]
    exact ht_r
  have hw_R : ‖w‖ ≤ R := by rw [hw_norm]; exact htR
  have hHarn := harnack_neg_log_norm (R := r) hr0 hq_an_div hq_div_ne hq_div_le hw_ball
  have hqw_pos : 0 < ‖q w‖ :=
    norm_pos_iff.mpr (hq_ne_closed w (Metric.ball_subset_closedBall hw_ball))
  have hlogqw_eq : -Real.log ‖q w / M‖ = Real.log (M / ‖q w‖) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le,
      Real.log_div hqw_pos.ne' hM.ne', Real.log_div hM.ne' hqw_pos.ne']
    ring
  have hlogq0_eq : -Real.log ‖q 0 / M‖ = Real.log (M / ‖q 0‖) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le,
      Real.log_div hq0_pos.ne' hM.ne', Real.log_div hM.ne' hq0_pos.ne']
    ring
  have hlogq_le : Real.log (M / ‖q w‖) ≤ ((r + R) / (r - R)) * Real.log (M / ‖q 0‖) := by
    have h2 : -Real.log ‖(fun z : ℂ => q z / M) w‖ = Real.log (M / ‖q w‖) := hlogqw_eq
    have h3 : -Real.log ‖(fun z : ℂ => q z / M) 0‖ = Real.log (M / ‖q 0‖) := hlogq0_eq
    have h1 : Real.log (M / ‖q w‖) ≤
        ((r + ‖w‖) / (r - ‖w‖)) * Real.log (M / ‖q 0‖) := by
      calc Real.log (M / ‖q w‖) = -Real.log ‖(fun z : ℂ => q z / M) w‖ := h2.symm
        _ ≤ ((r + ‖w‖) / (r - ‖w‖)) * (-Real.log ‖(fun z : ℂ => q z / M) 0‖) := hHarn
        _ = ((r + ‖w‖) / (r - ‖w‖)) * Real.log (M / ‖q 0‖) := by rw [h3]
    have hfac : (r + ‖w‖) / (r - ‖w‖) ≤ (r + R) / (r - R) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [hw_R, norm_nonneg w, hr0]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hfac hq0_log_nonneg)
  have hB_ne_w : ∀ u ∈ Z, blaschkeFactor r u w ≠ 0 := by
    intro u hu
    have hdenw : (r : ℂ) ^ 2 - starRingEnd ℂ u * w ≠ 0 :=
      hden_closed w (Metric.ball_subset_closedBall hw_ball) u hu
    unfold blaschkeFactor
    refine div_ne_zero (mul_ne_zero hrne (sub_ne_zero.mpr ?_)) hdenw
    intro hwu
    by_cases hun : ‖u‖ ≤ ρ
    · have huS : u ∈ S := by
        have hfilt : u ∈ Z.filter (fun u => ‖u‖ ≤ ρ) := Finset.mem_filter.mpr ⟨hu, hun⟩
        rwa [hZin_eq] at hfilt
      have htpos : 0 < t := by
        have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr (by rw [hwu]; exact hZ_ne0 u hu)
        rwa [hw_norm] at hwpos
      have hw_eq : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = u := by
        change w = u; exact hwu
      have hang := angDist_eq_zero_of_mul_exp htpos hw_eq
      have hsep := hθ_sep u huS
      rw [hang] at hsep
      exact lt_irrefl 0 hsep
    · have hu_gt : ρ < ‖u‖ := not_le.mp hun
      have hlt : ‖w‖ < ‖u‖ := by rw [hw_norm]; linarith
      rw [hwu] at hlt
      exact lt_irrefl _ hlt
  have hPw_ne : P w ≠ 0 := by
    simp only [P]
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    exact pow_ne_zero _ (hB_ne_w u hu)
  have hf_w_eq : f w = P w * q w := hdecomp' w hw_ball
  have hf_w_ne : f w ≠ 0 := by
    rw [hf_w_eq]
    exact mul_ne_zero hPw_ne (hq_ne_ball w hw_ball)
  have hP_log_w : Real.log (1 / ‖P w‖) =
      ∑ u ∈ Z, (mZ u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) := by
    have hnorm : ‖P w‖ = ∏ u ∈ Z, ‖blaschkeFactor r u w‖ ^ (mZ u) := by
      simp only [P]
      rw [norm_prod]
      exact Finset.prod_congr rfl fun u _ => by rw [norm_pow]
    have hprod_ne : ∀ u ∈ Z, ‖blaschkeFactor r u w‖ ^ (mZ u) ≠ 0 :=
      fun u hu => pow_ne_zero _ (norm_ne_zero_iff.mpr (hB_ne_w u hu))
    rw [hnorm, one_div, Real.log_inv, Real.log_prod hprod_ne, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Real.log_pow, one_div, Real.log_inv]
    ring
  have hlogf_eq : Real.log (M / ‖f w‖) =
      Real.log (M / ‖q w‖) + ∑ u ∈ Z, (mZ u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) := by
    have hPw_pos : 0 < ‖P w‖ := norm_pos_iff.mpr hPw_ne
    have h1 : M / ‖f w‖ = (M / ‖q w‖) * (1 / ‖P w‖) := by
      rw [hf_w_eq, norm_mul]
      field_simp [hPw_pos.ne', hqw_pos.ne', hM.ne']
    rw [h1, Real.log_mul (div_pos hM hqw_pos).ne' (one_div_pos.mpr hPw_pos).ne', hP_log_w]
  let K : ℝ := (kappa1 + Real.log (1 / A0 α)) / Real.log (r / ρ)
  let Fb : ℝ := F_bdry (R / r) (ρ / r)
  let Tin : ℝ := ∑ u ∈ S, (m u : ℝ) * Real.log (r / ‖u‖)
  let Zout : Finset ℂ := Z.filter (fun u => ¬ ‖u‖ ≤ ρ)
  let Tout : ℝ := ∑ u ∈ Zout, (mZ u : ℝ) * Real.log (r / ‖u‖)
  have hlog_rρ_pos : 0 < Real.log (r / ρ) :=
    Real.log_pos ((one_lt_div hρ0).mpr hρr)
  have hinner : ∑ u ∈ S, (m u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) ≤
      (1 + K) * Tin := by
    have h1 : ∑ u ∈ S, (m u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) ≤
        ∑ u ∈ S, (m u : ℝ) * (Real.log (r / ‖u‖) +
          Real.log (1 / sinMin (angDist θ u.arg))) := by
      refine Finset.sum_le_sum fun u hu => ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (m u))
      have h := log_inv_blaschke_inner_le (r := r) (t := t) (θ := θ) (a := u)
        hr0 ht0 ht_r (hS_ne0 u hu) (hS_norm_lt u hu) (hθ_sep u hu)
      simpa [w] using h
    have hsplit : ∑ u ∈ S, (m u : ℝ) * (Real.log (r / ‖u‖) +
          Real.log (1 / sinMin (angDist θ u.arg))) =
        Tin + ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist θ u.arg)) := by
      simp only [Tin, mul_add, Finset.sum_add_distrib]
    have hsum_log : (∑ u ∈ S, (m u : ℝ)) * Real.log (r / ρ) ≤ Tin := by
      simp only [Tin]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu => ?_
      have huc : u ∈ closedBall (0 : ℂ) ρ := hS_sub u hu
      have hun : ‖u‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using huc
      have hposu : 0 < ‖u‖ := norm_pos_iff.mpr (hS_ne0 u hu)
      have hlog_le : Real.log (r / ρ) ≤ Real.log (r / ‖u‖) :=
        Real.log_le_log (div_pos hr0 hρ0) (div_le_div_of_nonneg_left hr0.le hposu hun)
      exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
    have hC_nonneg : 0 ≤ kappa1 + Real.log (1 / A0 α) := kappa1_add_log_A0_nonneg hα0 hα_lt
    have hK_nonneg : 0 ≤ K := div_nonneg hC_nonneg hlog_rρ_pos.le
    have hsin_le : ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist θ u.arg)) ≤ K * Tin := by
      calc ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist θ u.arg))
          ≤ (∑ u ∈ S, (m u : ℝ)) * (kappa1 + Real.log (1 / A0 α)) := hθ_sum
        _ = K * ((∑ u ∈ S, (m u : ℝ)) * Real.log (r / ρ)) := by
              simp only [K]; field_simp [hlog_rρ_pos.ne']
        _ ≤ K * Tin := mul_le_mul_of_nonneg_left hsum_log hK_nonneg
    have h1' : ∑ u ∈ S, (m u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) ≤
        Tin + ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist θ u.arg)) := by
      rw [← hsplit]; exact h1
    calc ∑ u ∈ S, (m u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖)
        ≤ Tin + ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist θ u.arg)) := h1'
      _ ≤ Tin + K * Tin := add_le_add le_rfl hsin_le
      _ = (1 + K) * Tin := by ring
  have houter : ∑ u ∈ Zout, (mZ u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) ≤
      Fb * Tout := by
    have hterm : ∀ u ∈ Zout, (mZ u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) ≤
        (mZ u : ℝ) * (Fb * Real.log (r / ‖u‖)) := by
      intro u hu
      have huZ : u ∈ Z := (Finset.mem_filter.mp hu).1
      have hu_gt : ρ < ‖u‖ := not_le.mp (Finset.mem_filter.mp hu).2
      have hu_lt : ‖u‖ < r := hZnorm u huZ
      have hbd : Real.log (1 / ‖blaschkeFactor r u w‖) ≤
          Fb * Real.log (r / ‖u‖) :=
        log_inv_blaschke_bdry_le (R := r) (r := R) (r₁ := ρ) (z := u) (w := w)
          hr0 hR0.le hRρ hρr hu_gt.le hu_lt hw_R
      exact mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)
    calc ∑ u ∈ Zout, (mZ u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖)
        ≤ ∑ u ∈ Zout, (mZ u : ℝ) * (Fb * Real.log (r / ‖u‖)) := Finset.sum_le_sum hterm
      _ = Fb * Tout := by
            simp only [Tout]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => by ring
  have hZsum_le : ∑ u ∈ Z, (mZ u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) ≤
      (1 + K) * Tin + Fb * Tout := by
    have hsplitZ : ∑ u ∈ Z, (mZ u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) =
        ∑ u ∈ S, (m u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) +
          ∑ u ∈ Zout, (mZ u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖) := by
      let fsum : ℂ → ℝ := fun u => (mZ u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖)
      have h := Finset.sum_filter_add_sum_filter_not (s := Z)
        (p := fun u => ‖u‖ ≤ ρ) (f := fsum)
      rw [← h]
      congr 1
      · rw [hZin_eq]
        exact Finset.sum_congr rfl fun u hu => by simp [fsum, hZin_weight u hu]
    rw [hsplitZ]
    exact add_le_add hinner houter
  have hTinTout : Tin + Tout = ∑ u ∈ Z, (mZ u : ℝ) * Real.log (r / ‖u‖) := by
    let fsum : ℂ → ℝ := fun u => (mZ u : ℝ) * Real.log (r / ‖u‖)
    have h := Finset.sum_filter_add_sum_filter_not (s := Z)
      (p := fun u => ‖u‖ ≤ ρ) (f := fsum)
    rw [← h]
    congr 1
    · simp only [Tin]
      rw [hZin_eq]
      exact Finset.sum_congr rfl fun u hu => by simp [fsum, hZin_weight u hu]
  have hV_eq : Real.log (M / ‖f 0‖) =
      Real.log (M / ‖q 0‖) + (Tin + Tout) := by
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
    have hf0_eq : f 0 = P 0 * q 0 := hdecomp' 0 h0b
    have hP0_pos : 0 < ‖P 0‖ := norm_pos_iff.mpr hP0_ne
    have hnorm : ‖f 0‖ = ‖P 0‖ * ‖q 0‖ := by rw [hf0_eq, norm_mul]
    have hdiv : M / ‖f 0‖ = (M / ‖q 0‖) * (1 / ‖P 0‖) := by
      rw [hnorm]
      field_simp [hP0_pos.ne', hq0_pos.ne', hM.ne']
    rw [hdiv, Real.log_mul (div_pos hM hq0_pos).ne' (one_div_pos.mpr hP0_pos).ne',
      hTinTout, hP0_log]
  have hV_le : Real.log (M / ‖f 0‖) ≤ Real.log (M / A) := by
    have hf0pos : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0
    exact Real.log_le_log (div_pos hM hf0pos) (div_le_div_of_nonneg_left hM.le hA hf0_ge)
  have hTin_nonneg : 0 ≤ Tin := by
    simp only [Tin]
    refine Finset.sum_nonneg fun u hu => mul_nonneg (Nat.cast_nonneg _) ?_
    have hposu : 0 < ‖u‖ := norm_pos_iff.mpr (hS_ne0 u hu)
    exact Real.log_nonneg ((one_le_div hposu).mpr (le_of_lt (hS_norm_lt u hu)))
  have hTout_nonneg : 0 ≤ Tout := by
    simp only [Tout]
    refine Finset.sum_nonneg fun u hu => mul_nonneg (Nat.cast_nonneg _) ?_
    have huZ : u ∈ Z := (Finset.mem_filter.mp hu).1
    have hposu : 0 < ‖u‖ := norm_pos_iff.mpr (hZ_ne0 u huZ)
    exact Real.log_nonneg ((one_le_div hposu).mpr (le_of_lt (hZnorm u huZ)))
  have hFb_nonneg : 0 ≤ Fb :=
    F_bdry_nonneg (div_nonneg hR0.le hr0.le) (div_lt_div_of_pos_right hRρ hr0)
      ((div_lt_one hr0).mpr hρr)
  have hC_nonneg : 0 ≤ C_f_disk_r r R ρ α := by
    have hH_nonneg : 0 ≤ (r + R) / (r - R) :=
      div_nonneg (by linarith) (by linarith)
    exact le_trans hH_nonneg (le_max_left _ _)
  have hH_le_C : (r + R) / (r - R) ≤ C_f_disk_r r R ρ α := by
    unfold C_f_disk_r
    exact le_max_left _ _
  have hK_le_C : 1 + K ≤ C_f_disk_r r R ρ α := by
    unfold C_f_disk_r
    simp only [K]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hFb_le_C : Fb ≤ C_f_disk_r r R ρ α := by
    unfold C_f_disk_r
    simp only [Fb]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hmain : Real.log (M / ‖f w‖) ≤ C_f_disk_r r R ρ α * Real.log (M / A) := by
    rw [hlogf_eq]
    calc Real.log (M / ‖q w‖) + ∑ u ∈ Z, (mZ u : ℝ) * Real.log (1 / ‖blaschkeFactor r u w‖)
        ≤ ((r + R) / (r - R)) * Real.log (M / ‖q 0‖) + ((1 + K) * Tin + Fb * Tout) :=
          add_le_add hlogq_le hZsum_le
      _ = ((r + R) / (r - R)) * Real.log (M / ‖q 0‖) + (1 + K) * Tin + Fb * Tout := by ring
      _ ≤ C_f_disk_r r R ρ α * Real.log (M / ‖q 0‖) +
            C_f_disk_r r R ρ α * Tin + C_f_disk_r r R ρ α * Tout := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_right hH_le_C hq0_log_nonneg
          · exact mul_le_mul_of_nonneg_right hK_le_C hTin_nonneg
          · exact mul_le_mul_of_nonneg_right hFb_le_C hTout_nonneg
      _ = C_f_disk_r r R ρ α * (Real.log (M / ‖q 0‖) + Tin + Tout) := by ring
      _ = C_f_disk_r r R ρ α * Real.log (M / ‖f 0‖) := by
            have hsum : Real.log (M / ‖q 0‖) + Tin + Tout = Real.log (M / ‖f 0‖) := by
              linarith [hV_eq]
            rw [hsum]
      _ ≤ C_f_disk_r r R ρ α * Real.log (M / A) :=
            mul_le_mul_of_nonneg_left hV_le hC_nonneg
  exact ⟨hf_w_ne, hmain⟩

theorem disk_riesz_blaschke_harnack_ray
    {f : ℂ → ℂ} {M A R ρ α : ℝ}
    (N_max : ℕ) (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ)
    (hρ1 : ρ < 1) (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) (hf0_ge : A ≤ ‖f 0‖)
    (hzeros : (∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 ρ) u) ≤ (N_max : ℤ)) :
    ∃ j : Fin (3 * N_max + 1),
      let θ : ℝ := if N_max = 0 then 0 else -α + (j : ℝ) * (2 * α / (3 * (N_max : ℝ)))
      let w : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      θ ∈ Set.Icc (-α) α ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        f ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 ∧
        Real.log (M / ‖f ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ≤
          C_f_disk R ρ α * Real.log (M / A)) ∧
      f w ≠ 0 ∧ Real.log (M / ‖f w‖) ≤ C_f_disk R ρ α * Real.log (M / A) := by
  classical
  have hρ0 : 0 < ρ := lt_trans hR0 hRρ
  have hf0 : f 0 ≠ 0 := by
    intro h
    have := hf0_ge
    rw [h, norm_zero] at this
    linarith
  have hW_nonneg : 0 ≤ Real.log (M / A) := by
    have hAM : A ≤ M := by
      have h0 : ‖f 0‖ ≤ M := hf_le 0 (by simp)
      linarith
    exact Real.log_nonneg ((one_le_div hA).mpr hAM)
  let Dρ := MeromorphicOn.divisor f (closedBall (0 : ℂ) ρ)
  have hDρfin : Dρ.support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (ProperSpace.isCompact_closedBall (0 : ℂ) ρ)
  let S := hDρfin.toFinset
  let m : ℂ → ℕ := fun u => (Dρ u).toNat
  have hSmem : ∀ u : ℂ, u ∈ S ↔ Dρ u ≠ 0 := by
    intro u
    rw [show u ∈ S ↔ u ∈ Dρ.support from Set.Finite.mem_toFinset hDρfin]
    exact Function.mem_support
  have hDρnn : ∀ u, 0 ≤ Dρ u := fun u =>
    (Function.locallyFinsuppWithin.le_def.mp
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (hf_an.mono (Metric.closedBall_subset_ball hρ1)))) u
  have hSsub : ∀ u ∈ S, u ∈ closedBall (0 : ℂ) ρ := by
    intro u hu
    exact Function.locallyFinsuppWithin.supportWithinDomain Dρ
      (Function.mem_support.mpr ((hSmem u).mp hu))
  have hmpos : ∀ u ∈ S, 1 ≤ m u := by
    intro u hu
    have hne : Dρ u ≠ 0 := (hSmem u).mp hu
    have hge : 0 ≤ Dρ u := hDρnn u
    have hpos : 0 < Dρ u := lt_of_le_of_ne hge (Ne.symm hne)
    have hcast : (m u : ℤ) = Dρ u := Int.toNat_of_nonneg hge
    omega
  have hSdiv : ∀ u ∈ closedBall (0 : ℂ) ρ,
      Dρ u = if u ∈ S then (m u : ℤ) else 0 := by
    intro u hu
    by_cases huS : u ∈ S
    · rw [ite_eq_left huS]
      exact (Int.toNat_of_nonneg (hDρnn u)).symm
    · rw [ite_eq_right huS]
      by_contra hne
      exact huS ((hSmem u).mpr hne)
  have hsum_cast : (∑ᶠ u, Dρ u) = ∑ u ∈ S, Dρ u := by
    refine finsum_eq_sum_of_support_subset (fun u : ℂ => Dρ u) ?_
    intro u hu
    exact (hSmem u).mpr (Function.mem_support.mp hu)
  have hcard : ∑ u ∈ S, m u ≤ N_max := by
    have hsumInt : ((∑ u ∈ S, m u : ℕ) : ℤ) ≤ (N_max : ℤ) := by
      rw [Nat.cast_sum]
      have hcast : ∑ u ∈ S, (m u : ℤ) = ∑ u ∈ S, Dρ u :=
        Finset.sum_congr rfl fun u hu => Int.toNat_of_nonneg (hDρnn u)
      rw [hcast, ← hsum_cast]
      exact hzeros
    exact_mod_cast hsumInt
  obtain ⟨j, hθ_mem_raw, hθ_sep_raw, hθ_sum_raw⟩ :=
    exists_good_ray_weighted_3Nmax_plus_1 hα0 hα_lt N_max S m (fun u => u.arg) hcard hmpos
  let θ : ℝ := if N_max = 0 then 0 else -α + (j : ℝ) * (2 * α / (3 * (N_max : ℝ)))
  have hθ_mem : θ ∈ Set.Icc (-α) α := by simpa [θ] using hθ_mem_raw
  have hθ_sep : ∀ u ∈ S, 0 < angDist θ u.arg := by simpa [θ] using hθ_sep_raw
  have hθ_sum : ∑ u ∈ S, (m u : ℝ) * Real.log (1 / sinMin (angDist θ u.arg)) ≤
      (∑ u ∈ S, (m u : ℝ)) * (kappa1 + Real.log (1 / A0 α)) := by
    simpa [θ] using hθ_sum_raw
  refine ⟨j, ?_⟩
  have hforall : ∀ t ∈ Set.Icc (0 : ℝ) R,
      f ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 ∧
      Real.log (M / ‖f ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ≤
        C_f_disk R ρ α * Real.log (M / A) := by
    intro t ht
    obtain ⟨r₁, hr₁_gt, hr₁_lt, -, hr₁_zf⟩ :=
      exists_zero_free_radius (f := f) (r₀ := ρ) hρ1 hf_an hf0 1 one_pos
    have hat₁ := disk_riesz_blaschke_harnack_at_r (f := f) (M := M) (A := A) (R := R)
      (ρ := ρ) (r := r₁) (α := α) (θ := θ) S m hM hA hR0 hRρ hr₁_gt hr₁_lt hα0 hα_lt
      hf_an hf_le hf0_ge hr₁_zf hSsub hSdiv hmpos hθ_sep hθ_sum
    refine ⟨(hat₁ t ht).1, ?_⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set ε' : ℝ := ε / (Real.log (M / A) + 1)
    have hε' : 0 < ε' := div_pos hε (by linarith)
    obtain ⟨δ, hδ, hδle⟩ := exists_delta_C_f_disk_r_le (α := α) hR0 hRρ hρ1 hε'
    obtain ⟨r, hr_gt, hr_lt, hr_close, hrzf⟩ :=
      exists_zero_free_radius (f := f) (r₀ := ρ) hρ1 hf_an hf0 δ hδ
    have hr1 : 1 - δ < r := by linarith
    have hCle := hδle r hr1 hr_lt
    have hat := disk_riesz_blaschke_harnack_at_r (f := f) (M := M) (A := A) (R := R)
      (ρ := ρ) (r := r) (α := α) (θ := θ) S m hM hA hR0 hRρ hr_gt hr_lt hα0 hα_lt
      hf_an hf_le hf0_ge hrzf hSsub hSdiv hmpos hθ_sep hθ_sum
    have hb := (hat t ht).2
    have hmul : C_f_disk_r r R ρ α * Real.log (M / A) ≤
        (C_f_disk R ρ α + ε') * Real.log (M / A) :=
      mul_le_mul_of_nonneg_right hCle hW_nonneg
    have herr : ε' * Real.log (M / A) ≤ ε := by
      simp only [ε']
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [hW_nonneg, hε]
    linarith
  have hw := hforall R ⟨hR0.le, le_rfl⟩
  exact ⟨hθ_mem, hforall, hw.1, hw.2⟩

#print axioms exists_good_ray_weighted_3Nmax_plus_1
#print axioms harnack_neg_log_norm
#print axioms disk_riesz_blaschke_harnack_at_r
#print axioms disk_riesz_blaschke_harnack_ray

end RieszBlaschkeRayFull
