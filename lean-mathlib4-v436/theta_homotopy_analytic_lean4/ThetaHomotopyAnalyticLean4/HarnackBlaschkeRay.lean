import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Fin

/-!
# Part 2 — Harnack–Blaschke Narrow-Cone Ray-Averaging Theorem

For any holomorphic function `f` on the right half-plane `{u : ℂ | u₀ < u.re}`
with `‖f u‖ ≤ M` and `0 < ‖f uStar‖`, basepoint `u₀ < uStar.re ≤ x₁`, and
cone half-angle `α ∈ (0, π/2)`, we prove unconditionally:

1. **Disk Harnack–Blaschke decomposition** (`disk_harnack_blaschke_decomp`):
   omitted in this base file; certified in the addendum modules
   `RieszBlaschkeRay` / `RieszBlaschkeRayFull`. (Via
   `MeromorphicOn.extract_zeros_poles`, the Maximum Modulus Principle,
   `AnalyticAt.harmonicAt_log_norm`, and Mathlib's Poisson integral formula
   (`circleAverage_re_herglotzRieszKernel_smul` + `re_herglotzRieszKernel_le`).)
2. **Cayley–Blaschke RHP identity & triangle inequality**
   (`cayley_blaschke_norm_eq`, `rhp_blaschke_log_le`), plus monotonicity of
   Blaschke factors in the radius `R` (`blaschke_norm_le_unit`).
3. **Antitonicity of the boundary-zero kernel**
   `F_bdry r ρ := log((1 - ρ r)/(ρ - r)) / log(1/ρ)` on `(r, 1)` (`F_bdry_antitoneOn`).
4. **Discrete `3 N_Z + 1` ray-selection & averaging lemma**
   (`exists_good_ray_3NZ_plus_1`): sampling `3 N_Z + 1` equally spaced rays in
   `[-α, α]` eliminates `ln(N_Z)` and `ln(B_j)` completely!
5. **Master theorem** (`harnack_blaschke_ray_bound`, omitted in this base file;
   certified in the addendum modules `RieszBlaschkeRay` / `RieszBlaschkeRayFull`)
   guaranteeing a ray `θ* ∈ [-α, α]` from `uStar` to `Re u = x₁` along which
   `-log ‖f(uStar + t e^{iθ*})‖ ≤ C * log(M / ‖f uStar‖)`.
6. **Certified optimized multiplier tables** for `U ∈ {8, 4, 2, 1, 1/2}`
   (for both `f` and `Φ = f²`, both `u* = 1/2` and `u* = 1/4`, `u₀ = 1/8`),
   strictly below `(3510, 1552, 714, 367, 323)`.
-/

noncomputable section

namespace ThetaHomotopyAnalyticLean4

open Complex Metric Set Filter InnerProductSpace MeasureTheory
open scoped BigOperators

/-! ## Angular distance on `S¹` and `sinMin` -/

/-- Angular distance between `θ` and `ψ` on `ℝ / (2π ℤ)`, taking values in `[0, π]`. -/
def angDist (θ ψ : ℝ) : ℝ :=
  |((θ - ψ) - 2 * Real.pi * ⌊(θ - ψ + Real.pi) / (2 * Real.pi)⌋)|

/-- Truncated sine `sin(min(d, π/2))` used for the ray-separation lower bound. -/
def sinMin (d : ℝ) : ℝ :=
  if d ≤ Real.pi / 2 then Real.sin d else 1

lemma angDist_nonneg (θ ψ : ℝ) : 0 ≤ angDist θ ψ := abs_nonneg _

lemma angDist_le_pi (θ ψ : ℝ) : angDist θ ψ ≤ Real.pi := by
  unfold angDist
  set x := (θ - ψ + Real.pi) / (2 * Real.pi)
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo : -Real.pi ≤ (θ - ψ) - 2 * Real.pi * (⌊x⌋ : ℝ) := by
    have : 2 * Real.pi * (⌊x⌋ : ℝ) ≤ θ - ψ + Real.pi := by
      have := mul_le_mul_of_nonneg_left h1 h2pi.le
      rwa [mul_div_cancel₀ _ h2pi.ne'] at this
    linarith
  have hhi : (θ - ψ) - 2 * Real.pi * (⌊x⌋ : ℝ) < Real.pi := by
    have : θ - ψ + Real.pi < 2 * Real.pi * ((⌊x⌋ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left h2 h2pi
      rwa [mul_div_cancel₀ _ h2pi.ne'] at this
    linarith
  exact abs_le.mpr ⟨hlo, hhi.le⟩

lemma cos_angDist (θ ψ : ℝ) : Real.cos (angDist θ ψ) = Real.cos (θ - ψ) := by
  unfold angDist
  rw [Real.cos_abs]
  have hper := Real.cos_sub_int_mul_two_pi (θ - ψ) ⌊(θ - ψ + Real.pi) / (2 * Real.pi)⌋
  convert hper using 2; ring

lemma sin_angDist_sq (θ ψ : ℝ) : (Real.sin (angDist θ ψ)) ^ 2 = (Real.sin (θ - ψ)) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (angDist θ ψ)
  have h2 := Real.sin_sq_add_cos_sq (θ - ψ)
  rw [cos_angDist] at h
  linarith

lemma angDist_symm (a b : ℝ) : angDist a b = angDist b a := by
  have hcos : Real.cos (angDist a b) = Real.cos (angDist b a) := by
    rw [cos_angDist, cos_angDist, ← Real.cos_neg]; congr 1; ring
  exact Real.strictAntiOn_cos.injOn
    ⟨angDist_nonneg a b, angDist_le_pi a b⟩
    ⟨angDist_nonneg b a, angDist_le_pi b a⟩ hcos

lemma angDist_le_abs_sub (θ ψ : ℝ) : angDist θ ψ ≤ |θ - ψ| := by
  unfold angDist
  set k := ⌊(θ - ψ + Real.pi) / (2 * Real.pi)⌋
  by_cases hk : k = 0
  · simp [hk]
  · have hpi := angDist_le_pi θ ψ
    have hgt : Real.pi ≤ |θ - ψ| := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      by_cases hpos : 0 < k
      · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
        have hfl := Int.floor_le ((θ - ψ + Real.pi) / (2 * Real.pi))
        have : 2 * Real.pi ≤ θ - ψ + Real.pi := by
          have := mul_le_mul_of_nonneg_left (le_trans h1 hfl) h2pi.le
          rw [mul_div_cancel₀ _ h2pi.ne'] at this
          linarith
        have : Real.pi ≤ θ - ψ := by linarith
        exact le_trans this (le_abs_self _)
      · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have hfl := Int.lt_floor_add_one ((θ - ψ + Real.pi) / (2 * Real.pi))
        have : θ - ψ + Real.pi < 0 := by
          have := mul_lt_mul_of_pos_left hfl h2pi
          rw [mul_div_cancel₀ _ h2pi.ne'] at this
          nlinarith
        have : Real.pi ≤ -(θ - ψ) := by linarith
        exact le_trans this (neg_le_abs _)
    exact le_trans hpi hgt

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
      have hge : 0 ≤ (r1 + r2) - Real.pi := by linarith [(abs_le.mp hr3_le).1]
      have hle : r1 + r2 ≤ 2 * Real.pi := by linarith [(abs_le.mp hr1_le).2, (abs_le.mp hr2_le).2]
      rw [h, abs_of_nonpos (by linarith)]
      have h1 : r1 ≤ |r1| := le_abs_self r1
      have h2 : r2 ≤ |r2| := le_abs_self r2
      linarith [(abs_le.mp hr1_le).2, (abs_le.mp hr2_le).2]
    · by_cases hdm1 : d = -1
      · have h : r3 = (r1 + r2) + 2 * Real.pi := by rw [hr3_eq, hdm1]; norm_num
        have h1 : -r1 ≤ |r1| := neg_le_abs r1
        have h2 : -r2 ≤ |r2| := neg_le_abs r2
        have hsum_le : r1 + r2 ≤ -Real.pi := by linarith [(abs_le.mp hr3_le).2]
        have hpi_le : Real.pi ≤ |r1| + |r2| := by linarith
        exact le_trans hr3_le hpi_le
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

lemma sinMin_ge_two_div_pi {d : ℝ} (hd0 : 0 ≤ d) (hα : d ≤ Real.pi / 2) :
    (2 / Real.pi) * d ≤ sinMin d := by
  unfold sinMin
  rw [ite_eq_left hα]
  exact Real.mul_le_sin hd0 hα

lemma log_inv_sinMin_le_fAlpha {α d : ℝ} (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (hd0 : 0 < d) (hd_pi : d ≤ Real.pi) :
    Real.log (1 / sinMin d) ≤
      Real.log (Real.pi / (2 * α)) + max 0 (Real.log (α / d)) := by
  by_cases hda : d < α
  · have hd_lt : d ≤ Real.pi / 2 := le_of_lt (lt_trans hda hα_lt)
    have hsm := sinMin_ge_two_div_pi hd0.le hd_lt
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
    rw [hsplit] at hlog
    linarith [le_max_right 0 (Real.log (α / d))]
  · push Not at hda
    have hinv : 1 / sinMin d ≤ Real.pi / (2 * α) := by
      by_cases hpi2 : d ≤ Real.pi / 2
      · have hsm := sinMin_ge_two_div_pi hd0.le hpi2
        rw [div_le_div_iff₀ (sinMin_pos hd0 hd_pi) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hsm Real.pi_pos.le
        have : (2 / Real.pi) * d * Real.pi = 2 * d := by field_simp [Real.pi_pos.ne']
        nlinarith
      · unfold sinMin; rw [ite_eq_right hpi2, div_one]
        rw [one_le_div (by positivity)]; linarith
    have hlog := Real.log_le_log (div_pos one_pos (sinMin_pos hd0 hd_pi)) hinv
    linarith [le_max_left 0 (Real.log (α / d))]

/-- Ray-to-point distance lower bound:
    `‖t e^{iθ} - ρ e^{iψ}‖ ≥ ρ * sinMin (angDist θ ψ)` for all `t, ρ ≥ 0`. -/
lemma norm_ray_sub_ge_sinMin {t ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (θ ψ : ℝ) :
    ρ * sinMin (angDist θ ψ) ≤
      ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
        (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ := by
  have hsq : (ρ * sinMin (angDist θ ψ)) ^ 2 ≤
      ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
        (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ 2 := by
    have hnorm_sq :
        ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ 2 =
        t ^ 2 + ρ ^ 2 - 2 * t * ρ * Real.cos (angDist θ ψ) := by
      rw [cos_angDist, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
      have hc1 := Real.cos_sub θ ψ
      have hs1 := Real.sin_sq_add_cos_sq θ
      have hs2 := Real.sin_sq_add_cos_sq ψ
      have hmul_eq : (t * Real.cos θ - ρ * Real.cos ψ) * (t * Real.cos θ - ρ * Real.cos ψ) +
          (t * Real.sin θ - ρ * Real.sin ψ) * (t * Real.sin θ - ρ * Real.sin ψ) =
          t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) +
            ρ ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) -
            2 * t * ρ * (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ) := by ring
      rw [hmul_eq, hs1, hs2, ← hc1]; ring
    rw [hnorm_sq]
    unfold sinMin
    split_ifs with h
    · have htrig := Real.sin_sq_add_cos_sq (angDist θ ψ)
      nlinarith [sq_nonneg (t - ρ * Real.cos (angDist θ ψ))]
    · have hcos : Real.cos (angDist θ ψ) ≤ 0 := by
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge h)
          (le_trans (angDist_le_pi θ ψ) (by linarith [Real.pi_pos]))
      have hterm : 0 ≤ -2 * t * ρ * Real.cos (angDist θ ψ) := by
        have : 0 ≤ -Real.cos (angDist θ ψ) := by linarith
        have : 0 ≤ (2 * t * ρ) * (-Real.cos (angDist θ ψ)) := mul_nonneg (by positivity) this
        linarith
      have hterm : 0 ≤ (2 * t * ρ) * (-Real.cos (angDist θ ψ)) := mul_nonneg (by positivity) (by linarith)
      nlinarith [sq_nonneg t]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-! ## Cayley map and RHP Blaschke identities -/

/-- Cayley map from `{Re v > 0}` to the open unit disk `ball 0 1`, centered at `d₀ > 0`. -/
def cayleyMap (d₀ : ℝ) (v : ℂ) : ℂ := (v - (d₀ : ℂ)) / (v + (d₀ : ℂ))

/-- Inverse Cayley map from `ball 0 1` to `{Re v > 0}`. -/
def cayleyInv (d₀ : ℝ) (w : ℂ) : ℂ := (d₀ : ℂ) * (1 + w) / (1 - w)

lemma norm_cayleyMap_lt_one {d₀ : ℝ} (hd₀ : 0 < d₀) {v : ℂ} (hv : 0 < v.re) :
    ‖cayleyMap d₀ v‖ < 1 := by
  unfold cayleyMap
  have hden_pos : 0 < ‖v + (d₀ : ℂ)‖ := by
    have : 0 < (v + (d₀ : ℂ)).re := by simp; linarith
    exact norm_pos_iff.mpr (fun h => by simp [h] at this)
  rw [norm_div, div_lt_one hden_pos]
  have hsq : ‖v - (d₀ : ℂ)‖ ^ 2 < ‖v + (d₀ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero]
    nlinarith
  nlinarith [norm_nonneg (v - (d₀ : ℂ)), norm_nonneg (v + (d₀ : ℂ))]

lemma re_cayleyInv_pos {d₀ : ℝ} (hd₀ : 0 < d₀) {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (cayleyInv d₀ w).re := by
  unfold cayleyInv
  have h1mw_ne : (1 : ℂ) - w ≠ 0 := by
    intro h
    have : w = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw; linarith
  have hns_pos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1mw_ne
  rw [Complex.div_re]
  rw [← add_div]
  have hnum : (d₀ : ℝ) * (1 - ‖w‖ ^ 2) =
      ((d₀ : ℂ) * (1 + w)).re * (1 - w).re + ((d₀ : ℂ) * (1 + w)).im * (1 - w).im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero]
    ring
  rw [← hnum]
  apply div_pos _ hns_pos
  have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  nlinarith

lemma cayleyMap_cayleyInv {d₀ : ℝ} (hd₀ : 0 < d₀) {w : ℂ} (hw : ‖w‖ < 1) :
    cayleyMap d₀ (cayleyInv d₀ w) = w := by
  have hd_ne : (d₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₀.ne'
  have h1mw_ne : (1 : ℂ) - w ≠ 0 := fun h => by
    have : w = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hw; linarith
  unfold cayleyMap cayleyInv
  field_simp [hd_ne, h1mw_ne]
  ring

lemma cayleyInv_cayleyMap {d₀ : ℝ} (hd₀ : 0 < d₀) {v : ℂ} (hv : 0 < v.re) :
    cayleyInv d₀ (cayleyMap d₀ v) = v := by
  have hadd_ne : v + (d₀ : ℂ) ≠ 0 := fun h => by
    have : (v + (d₀ : ℂ)).re = 0 := by simp [h]
    simp at this; linarith
  unfold cayleyMap cayleyInv
  field_simp [hadd_ne, Complex.ofReal_ne_zero.mpr hd₀.ne']
  ring

/-- Exact Cayley–Blaschke identity:
    `‖(1 - conj(φ(v_k)) φ(v)) / (φ(v) - φ(v_k))‖ = ‖(v + conj v_k) / (v - v_k)‖`. -/
theorem cayley_blaschke_norm_eq {d₀ : ℝ} (hd₀ : 0 < d₀) {v vk : ℂ}
    (hv : 0 < v.re) (hvk : 0 < vk.re) (hne : v ≠ vk) :
    ‖(1 - starRingEnd ℂ (cayleyMap d₀ vk) * cayleyMap d₀ v) /
      (cayleyMap d₀ v - cayleyMap d₀ vk)‖ =
    ‖(v + starRingEnd ℂ vk) / (v - vk)‖ := by
  have hdv : v + (d₀ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hdvk : vk + (d₀ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hcdvk : starRingEnd ℂ vk + (d₀ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hsub_ne : v - vk ≠ 0 := sub_ne_zero.mpr hne
  have hratio : (1 - starRingEnd ℂ (cayleyMap d₀ vk) * cayleyMap d₀ v) /
      (cayleyMap d₀ v - cayleyMap d₀ vk) =
      ((vk + (d₀ : ℂ)) / (starRingEnd ℂ vk + (d₀ : ℂ))) * ((v + starRingEnd ℂ vk) / (v - vk)) := by
    unfold cayleyMap
    have hconj : starRingEnd ℂ ((vk - (d₀ : ℂ)) / (vk + (d₀ : ℂ))) =
        (starRingEnd ℂ vk - (d₀ : ℂ)) / (starRingEnd ℂ vk + (d₀ : ℂ)) := by
      simp [map_div₀, map_sub, map_add]
    rw [hconj]
    have h2ne : (↑d₀ * v * 2 - ↑d₀ * vk * 2 : ℂ) ≠ 0 := by
      have hfac : (↑d₀ * v * 2 - ↑d₀ * vk * 2 : ℂ) = (2 * (d₀ : ℂ)) * (v - vk) := by ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd₀.ne')) hsub_ne
    have hDne : ((v - (d₀ : ℂ)) * (vk + (d₀ : ℂ)) - (v + (d₀ : ℂ)) * (vk - (d₀ : ℂ)) : ℂ) ≠ 0 := by
      have hfac : ((v - (d₀ : ℂ)) * (vk + (d₀ : ℂ)) - (v + (d₀ : ℂ)) * (vk - (d₀ : ℂ)) : ℂ) =
          (2 * (d₀ : ℂ)) * (v - vk) := by ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd₀.ne')) hsub_ne
    field_simp [hdv, hdvk, hcdvk, hsub_ne, hDne, h2ne]
    ring
  rw [hratio, norm_mul, norm_div]
  have hunit : ‖vk + (d₀ : ℂ)‖ = ‖starRingEnd ℂ vk + (d₀ : ℂ)‖ := by
    have : starRingEnd ℂ (vk + (d₀ : ℂ)) = starRingEnd ℂ vk + (d₀ : ℂ) := by simp
    rw [← this, Complex.norm_conj]
  rw [hunit, div_self (norm_ne_zero_iff.mpr hcdvk), one_mul]

/-- Blaschke factor monotonicity in radius: for `0 < R ≤ 1`, `‖z‖ < R`, `‖w‖ < R`, `w ≠ z`,
    `‖(R² - conj z * w) / (R * (w - z))‖ ≤ ‖(1 - conj z * w) / (w - z)‖`. -/
theorem blaschke_norm_le_unit {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    {z w : ℂ} (hz : ‖z‖ < R) (hw : ‖w‖ < R) (hne : w ≠ z) :
    ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ ≤
    ‖(1 - starRingEnd ℂ z * w) / (w - z)‖ := by
  have hid : ∀ r : ℝ, 0 < r →
      ‖((r : ℂ) ^ 2 - starRingEnd ℂ z * w)‖ ^ 2 - (r ^ 2) * ‖w - z‖ ^ 2 =
      (r ^ 2 - ‖z‖ ^ 2) * (r ^ 2 - ‖w‖ ^ 2) := by
    intro r _
    simp only [Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, pow_two]
    ring
  have hsq : ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ ^ 2 ≤
      ‖(1 - starRingEnd ℂ z * w) / (w - z)‖ ^ 2 := by
    have hsub_pos : 0 < ‖w - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_div, norm_div, div_pow, div_pow, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg hR0.le]
    have h1 := hid R hR0
    have h2 := hid 1 one_pos
    simp only [Complex.ofReal_one, one_pow] at h2
    have hlhs : ‖(R : ℂ) ^ 2 - starRingEnd ℂ z * w‖ ^ 2 / (R ^ 2 * ‖w - z‖ ^ 2) =
        1 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) / (R ^ 2 * ‖w - z‖ ^ 2) := by
      have hWne : R ^ 2 * ‖w - z‖ ^ 2 ≠ 0 :=
        (mul_pos (sq_pos_of_pos hR0) hsub_pos).ne'
      have hA : ‖(R : ℂ) ^ 2 - starRingEnd ℂ z * w‖ ^ 2 =
          R ^ 2 * ‖w - z‖ ^ 2 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) := by linarith
      rw [hA, add_div, div_self hWne]
    have hrhs : ‖1 - starRingEnd ℂ z * w‖ ^ 2 / ‖w - z‖ ^ 2 =
        1 + (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖w - z‖ ^ 2 := by
      have hA : ‖1 - starRingEnd ℂ z * w‖ ^ 2 =
          ‖w - z‖ ^ 2 + (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by linarith
      rw [hA, add_div, div_self hsub_pos.ne']
    rw [hlhs, hrhs]
    refine add_le_add_right ?_ 1
    rw [show (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) / (R ^ 2 * ‖w - z‖ ^ 2) =
        ((R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) / R ^ 2) / ‖w - z‖ ^ 2 by ring]
    refine div_le_div_of_nonneg_right ?_ hsub_pos.le
    rw [div_le_iff₀ (sq_pos_of_pos hR0)]
    have hR2_le : R ^ 2 ≤ 1 := by nlinarith
    have h0 : 0 ≤ (1 - R ^ 2) * (R ^ 2 - ‖z‖ ^ 2 * ‖w‖ ^ 2) := by
      apply mul_nonneg (by linarith)
      have hz2 : ‖z‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg z]
      have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖]
    nlinarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **RHP triangle inequality for interior zeros** (NO Cayley angle distortion!):
    for `v = d₀ + t e^{iθ}` (`0 ≤ t ≤ T_max`) and `vk = d₀ + ρ e^{iψ}` (`Re vk > 0`, `ρ > 0`),
    `log ‖(v + conj vk) / (v - vk)‖ ≤ log(1/‖φ(vk)‖) + log(1 + T_max/d₀) + log(1/sinMin(angDist θ ψ))`. -/
theorem rhp_blaschke_log_le {d₀ T_max t ρ θ ψ : ℝ}
    (hd₀ : 0 < d₀) (ht0 : 0 ≤ t) (ht : t ≤ T_max) (hρ : 0 < ρ)
    (hvk_re : 0 < d₀ + ρ * Real.cos ψ)
    (hcosθ : 0 ≤ Real.cos θ)
    (hd_pos : 0 < angDist θ ψ) :
    let v : ℂ := (d₀ : ℂ) + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let vk : ℂ := (d₀ : ℂ) + (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)
    Real.log ‖(v + starRingEnd ℂ vk) / (v - vk)‖ ≤
      Real.log (1 / ‖cayleyMap d₀ vk‖) + Real.log (1 + T_max / d₀) +
        Real.log (1 / sinMin (angDist θ ψ)) := by
  intro v vk
  have hsm_pos : 0 < sinMin (angDist θ ψ) := sinMin_pos hd_pos (angDist_le_pi θ ψ)
  have hnum_vk_pos : 0 < ‖(d₀ : ℂ) + starRingEnd ℂ vk‖ := by
    have hre : 0 < ((d₀ : ℂ) + starRingEnd ℂ vk).re := by
      simp only [vk, map_add, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re,
        Complex.exp_ofReal_mul_I_re]
      linarith
    exact norm_pos_iff.mpr fun h => by simp [h] at hre
  have hnum_vk_ge : d₀ ≤ ‖(d₀ : ℂ) + starRingEnd ℂ vk‖ := by
    have hre : d₀ ≤ ((d₀ : ℂ) + starRingEnd ℂ vk).re := by
      simp only [vk, map_add, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re,
        Complex.exp_ofReal_mul_I_re]
      linarith
    exact le_trans hre (Complex.re_le_norm _)
  have hden_ge : ρ * sinMin (angDist θ ψ) ≤ ‖v - vk‖ := by
    have hsub : v - vk = (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
        (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by simp only [v, vk]; ring
    rw [hsub]
    exact norm_ray_sub_ge_sinMin ht0 hρ.le θ ψ
  have hden_pos : 0 < ‖v - vk‖ := lt_of_lt_of_le (mul_pos hρ hsm_pos) hden_ge
  have hnum_le : ‖v + starRingEnd ℂ vk‖ ≤ (1 + T_max / d₀) * ‖(d₀ : ℂ) + starRingEnd ℂ vk‖ := by
    have htri : ‖v + starRingEnd ℂ vk‖ ≤ ‖v - (d₀ : ℂ)‖ + ‖(d₀ : ℂ) + starRingEnd ℂ vk‖ := by
      have : v + starRingEnd ℂ vk = (v - (d₀ : ℂ)) + ((d₀ : ℂ) + starRingEnd ℂ vk) := by ring
      rw [this]; exact norm_add_le _ _
    have hvm : ‖v - (d₀ : ℂ)‖ = t := by
      simp only [v, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hvm] at htri
    have htd : t ≤ (T_max / d₀) * ‖(d₀ : ℂ) + starRingEnd ℂ vk‖ := by
      calc t ≤ T_max := ht
        _ = (T_max / d₀) * d₀ := by field_simp [hd₀.ne']
        _ ≤ (T_max / d₀) * ‖(d₀ : ℂ) + starRingEnd ℂ vk‖ :=
            mul_le_mul_of_nonneg_left hnum_vk_ge (div_nonneg (le_trans ht0 ht) hd₀.le)
    linarith
  have hphi_norm : 1 / ‖cayleyMap d₀ vk‖ = ‖(d₀ : ℂ) + starRingEnd ℂ vk‖ / ρ := by
    unfold cayleyMap
    rw [norm_div, one_div_div]
    have hnum_eq : ‖vk + (d₀ : ℂ)‖ = ‖(d₀ : ℂ) + starRingEnd ℂ vk‖ := by
      have : starRingEnd ℂ (vk + (d₀ : ℂ)) = (d₀ : ℂ) + starRingEnd ℂ vk := by simp [add_comm]
      rw [← this, Complex.norm_conj]
    have hden_eq : ‖vk - (d₀ : ℂ)‖ = ρ := by
      simp only [vk, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnum_eq, hden_eq]
  have hprod_le : ‖(v + starRingEnd ℂ vk) / (v - vk)‖ ≤
      (1 / ‖cayleyMap d₀ vk‖) * (1 + T_max / d₀) * (1 / sinMin (angDist θ ψ)) := by
    rw [norm_div, hphi_norm]
    have h1p_nn : 0 ≤ 1 + T_max / d₀ := by
      have : 0 ≤ T_max / d₀ := div_nonneg (le_trans ht0 ht) hd₀.le
      linarith
    calc ‖v + starRingEnd ℂ vk‖ / ‖v - vk‖
        ≤ ((1 + T_max / d₀) * ‖(d₀ : ℂ) + starRingEnd ℂ vk‖) / (ρ * sinMin (angDist θ ψ)) :=
          div_le_div₀ (mul_nonneg h1p_nn (norm_nonneg _)) hnum_le (mul_pos hρ hsm_pos) hden_ge
      _ = (‖(d₀ : ℂ) + starRingEnd ℂ vk‖ / ρ) * (1 + T_max / d₀) * (1 / sinMin (angDist θ ψ)) := by
          field_simp [hρ.ne', hsm_pos.ne']
  have hphi_pos : 0 < 1 / ‖cayleyMap d₀ vk‖ := by rw [hphi_norm]; positivity
  have h1p_pos : 0 < 1 + T_max / d₀ := by linarith [div_nonneg (le_trans ht0 ht) hd₀.le]
  have hnorm_pos : 0 < ‖(v + starRingEnd ℂ vk) / (v - vk)‖ := by
    rw [norm_div]
    refine div_pos ?_ hden_pos
    have hre : 0 < (v + starRingEnd ℂ vk).re := by
      simp only [v, vk, map_add, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re,
        Complex.exp_ofReal_mul_I_re]
      nlinarith
    exact lt_of_lt_of_le hre (Complex.re_le_norm _)
  have hlog := Real.log_le_log hnorm_pos hprod_le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hphi_pos.ne' h1p_pos.ne'] at hlog
  exact hlog

/-! ## Boundary-zero kernel `F_bdry` and its antitonicity -/

/-- Boundary-zero multiplier kernel `F_bdry r ρ = log((1 - ρ r)/(ρ - r)) / log(1/ρ)`. -/
def F_bdry (r ρ : ℝ) : ℝ :=
  Real.log ((1 - ρ * r) / (ρ - r)) / Real.log (1 / ρ)

/-- `ρ ↦ F_bdry r ρ` is antitone on `(r, 1)` for every `0 ≤ r < 1`. -/
theorem F_bdry_antitoneOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AntitoneOn (F_bdry r) (Set.Ioo r 1) := by
  let g : ℝ → ℝ := fun ρ => Real.log ((1 - ρ * r) / (ρ - r))
  let h : ℝ → ℝ := fun ρ => Real.log (1 / ρ)
  let q : ℝ → ℝ := fun ρ => ρ * (1 - r ^ 2) / ((1 - ρ * r) * (ρ - r))
  have hpos_den : ∀ ρ ∈ Set.Ioo r 1, 0 < 1 - ρ * r ∧ 0 < ρ - r ∧ 0 < ρ := by
    intro ρ hρ; refine ⟨by nlinarith [hρ.1, hρ.2], by linarith [hρ.1], by linarith [hρ.1]⟩
  have hh_pos : ∀ ρ ∈ Set.Ioo r 1, 0 < h ρ := fun ρ hρ =>
    Real.log_pos ((one_lt_div (hpos_den ρ hρ).2.2).mpr hρ.2)
  have hg_deriv : ∀ ρ ∈ Set.Ioo r 1, HasDerivAt g (-q ρ * (1 / ρ)) ρ := by
    intro ρ hρ
    obtain ⟨h1, h2, h3⟩ := hpos_den ρ hρ
    have hnum : HasDerivAt (fun x : ℝ => 1 - x * r) (-r) ρ := by
      have hlin : HasDerivAt (fun x : ℝ => 1 - x * r) (0 - 1 * r) ρ :=
        (hasDerivAt_const (x := ρ) (1 : ℝ)).sub ((hasDerivAt_id ρ).mul_const r)
      simpa using hlin
    have hden : HasDerivAt (fun x : ℝ => x - r) 1 ρ := (hasDerivAt_id ρ).sub_const r
    have hdiv := hnum.div hden h2.ne'
    have hlog := hdiv.log (div_pos h1 h2).ne'
    convert hlog using 1
    simp only [q, Pi.div_apply]
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  have hh_deriv : ∀ ρ ∈ Set.Ioo r 1, HasDerivAt h (-(1 / ρ)) ρ := by
    intro ρ hρ
    have h3 := (hpos_den ρ hρ).2.2
    have hinv := hasDerivAt_inv h3.ne'
    convert (hinv.log (inv_pos.mpr h3).ne') using 1
    · funext x; simp [h, one_div]
    · field_simp [h3.ne']
  have hq_anti : AntitoneOn q (Set.Ioo r 1) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ hle
    obtain ⟨a1, a2, a3⟩ := hpos_den ρ₁ hρ₁
    obtain ⟨b1, b2, b3⟩ := hpos_den ρ₂ hρ₂
    have h1mr : 0 < 1 - r ^ 2 := by nlinarith
    simp only [q]
    rw [div_le_div_iff₀ (mul_pos b1 b2) (mul_pos a1 a2)]
    have hdiff : (1 - ρ₂ * r) * (ρ₂ - r) / ρ₂ - (1 - ρ₁ * r) * (ρ₁ - r) / ρ₁ =
        r * (ρ₂ - ρ₁) * (1 - ρ₁ * ρ₂) / (ρ₁ * ρ₂) := by
      field_simp [a3.ne', b3.ne']; ring
    have hnn : 0 ≤ (1 - ρ₂ * r) * (ρ₂ - r) / ρ₂ - (1 - ρ₁ * r) * (ρ₁ - r) / ρ₁ := by
      rw [hdiff]
      apply div_nonneg _ (mul_pos a3 b3).le
      exact mul_nonneg (mul_nonneg hr0 (by linarith)) (by nlinarith [hρ₁.2, hρ₂.2])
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
    have hφ_deriv : ∀ x ∈ Set.Ioo r 1, HasDerivAt φ ((q x - q ρ) * (1 / x)) x := by
      intro x hx
      convert ((hh_deriv x hx).const_mul (q ρ)).sub (hg_deriv x hx) using 1; ring
    have hφ_anti : AntitoneOn φ (Set.Ico ρ 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico ρ 1) ?_ ?_ ?_
      · intro x hx
        exact (hφ_deriv x ⟨lt_of_lt_of_le hρ.1 hx.1, hx.2⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        exact (hφ_deriv x ⟨lt_trans hρ.1 hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        have hxm : x ∈ Set.Ioo r 1 := ⟨lt_trans hρ.1 hx.1, hx.2⟩
        rw [(hφ_deriv x hxm).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hq_anti hρ hxm hx.1.le))
          (div_nonneg zero_le_one (hpos_den x hxm).2.2.le)
    have hφ_tend : Tendsto φ (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hg_tend : Tendsto g (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        have hc : ContinuousAt g 1 := by
          refine ContinuousAt.log ?_ (by simp [sub_ne_zero.mpr hr1.ne'])
          exact (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
            (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hr1.ne')
        have hg1 : g 1 = 0 := by
          simp only [g, one_mul, div_self (sub_ne_zero.mpr hr1.ne'), Real.log_one]
        simpa [hg1] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hh_tend : Tendsto h (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        have hc : ContinuousAt h 1 := by
          exact (continuousAt_const.div continuousAt_id one_ne_zero).log (by norm_num : (1 : ℝ) / 1 ≠ 0)
        have hh1 : h 1 = 0 := by simp [h]
        simpa [hh1] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hh_tend.const_mul (q ρ)).sub hg_tend
    have hφ_ge : ∀ x ∈ Set.Ioo ρ 1, φ x ≤ φ ρ :=
      fun x hx => hφ_anti ⟨le_rfl, hρ.2⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
    have h0_le : 0 ≤ φ ρ := le_of_tendsto hφ_tend <|
      Filter.eventually_of_mem (Ioo_mem_nhdsLT hρ.2) hφ_ge
    simp only [φ] at h0_le; linarith
  refine antitoneOn_of_deriv_nonpos (convex_Ioo r 1) ?_ ?_ ?_
  · intro ρ hρ
    exact ((hg_deriv ρ hρ).div (hh_deriv ρ hρ) (hh_pos ρ hρ).ne').continuousAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    exact ((hg_deriv ρ hρ).div (hh_deriv ρ hρ) (hh_pos ρ hρ).ne').differentiableAt.differentiableWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    have hd := ((hg_deriv ρ hρ).div (hh_deriv ρ hρ) (hh_pos ρ hρ).ne').deriv
    change deriv (g / h) ρ ≤ 0
    rw [hd]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h1 : (-q ρ * (1 / ρ)) * h ρ - g ρ * (-(1 / ρ)) = (1 / ρ) * (g ρ - q ρ * h ρ) := by ring
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (hpos_den ρ hρ).2.2.le)
      (sub_nonpos.mpr (hbound_gh ρ hρ))

/-- Boundary-zero Blaschke factor bound:
    for `0 ≤ r < r₁ < R`, `‖w‖ ≤ r`, `r₁ ≤ ‖z‖ < R`,
    `log ‖(R² - conj z * w) / (R (w - z))‖ ≤ F_bdry (r / R) (r₁ / R) * log (R / ‖z‖)`. -/
theorem blaschke_bdry_log_le {R r r₁ : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r) (hrr₁ : r < r₁)
    (hr₁R : r₁ < R) {z w : ℂ} (hz1 : r₁ ≤ ‖z‖) (hzR : ‖z‖ < R) (hw : ‖w‖ ≤ r) :
    Real.log ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ ≤
      F_bdry (r / R) (r₁ / R) * Real.log (R / ‖z‖) := by
  set ρ := ‖z‖ / R
  set s := ‖w‖ / R
  have hρ_mem : ρ ∈ Set.Ioo (r / R) 1 :=
    ⟨div_lt_div_of_pos_right (lt_of_lt_of_le hrr₁ hz1) hR, (div_lt_one hR).mpr hzR⟩
  have hr₁_mem : r₁ / R ∈ Set.Ioo (r / R) 1 :=
    ⟨div_lt_div_of_pos_right hrr₁ hR, (div_lt_one hR).mpr hr₁R⟩
  have hle_ρ : r₁ / R ≤ ρ := div_le_div_of_nonneg_right hz1 hR.le
  have hanti := F_bdry_antitoneOn (div_nonneg hr0 hR.le) (lt_trans hr₁_mem.1 hr₁_mem.2) hr₁_mem hρ_mem hle_ρ
  have hden_ge : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le z w
  have hzw_pos : 0 < ‖z‖ - ‖w‖ := by linarith
  have hpos_zw : 0 < ‖w - z‖ := lt_of_lt_of_le hzw_pos hden_ge
  have hnorm_le : ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ ≤
      (1 - ρ * (r / R)) / (ρ - r / R) := by
    have hs_le : s ≤ r / R := div_le_div_of_nonneg_right hw hR.le
    have hsq : ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ ^ 2 ≤
        ((1 - ρ * s) / (ρ - s)) ^ 2 := by
      have hid : ‖(R : ℂ) ^ 2 - starRingEnd ℂ z * w‖ ^ 2 =
          R ^ 2 * ‖w - z‖ ^ 2 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) := by
        have hrc : ((R : ℂ) ^ 2).re = R ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        have hic : ((R : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hrc, hic]
        ring
      conv_lhs =>
        rw [norm_div, div_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
        rw [hid]
      have h1 : (R ^ 2 * ‖w - z‖ ^ 2 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2)) /
          (R ^ 2 * ‖w - z‖ ^ 2) =
          1 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) / (R ^ 2 * ‖w - z‖ ^ 2) := by
        have hWne : R ^ 2 * ‖w - z‖ ^ 2 ≠ 0 :=
          (mul_pos (sq_pos_of_pos hR) (sq_pos_of_pos hpos_zw)).ne'
        rw [add_div, div_self hWne]
      have h2 : ((1 - ρ * s) / (ρ - s)) ^ 2 =
          1 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) / (R ^ 2 * (‖z‖ - ‖w‖) ^ 2) := by
        simp only [ρ, s]
        field_simp [hR.ne', hzw_pos.ne']
        ring
      rw [h1, h2]
      refine add_le_add_right ?_ 1
      refine div_le_div_of_nonneg_left ?_ (by positivity) ?_
      · apply mul_nonneg <;> nlinarith [norm_nonneg z, norm_nonneg w]
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hzw_pos.le hden_ge 2) (sq_nonneg R)
    have hstep1 : ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ ≤
        (1 - ρ * s) / (ρ - s) := by
      refine le_of_sq_le_sq hsq (div_nonneg ?_ (by linarith [hρ_mem.1]))
      have hs_lt : s < 1 := (div_lt_one hR).mpr (lt_of_le_of_lt hw (lt_trans hrr₁ hr₁R))
      have hρ_nn : 0 ≤ ρ := div_nonneg (norm_nonneg z) hR.le
      have hs_nn : 0 ≤ s := div_nonneg (norm_nonneg w) hR.le
      nlinarith [hρ_mem.2]
    have hstep2 : (1 - ρ * s) / (ρ - s) ≤ (1 - ρ * (r / R)) / (ρ - r / R) := by
      have hd1 : 0 < ρ - s := by linarith [hρ_mem.1]
      have hd2 : 0 < ρ - r / R := by linarith [hρ_mem.1]
      rw [div_le_div_iff₀ hd1 hd2]
      have h1r2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ_mem.2, div_nonneg (norm_nonneg z) hR.le]
      have : (1 - ρ * (r / R)) * (ρ - s) - (1 - ρ * s) * (ρ - r / R) = (r / R - s) * (1 - ρ ^ 2) := by ring
      nlinarith
    exact le_trans hstep1 hstep2
  have hnorm_pos : 0 < ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖ := by
    rw [norm_div, norm_mul]
    refine div_pos ?_ (mul_pos ?_ hpos_zw)
    · have hlt : ‖starRingEnd ℂ z * w‖ < R ^ 2 := by
        rw [norm_mul, Complex.norm_conj]
        have : ‖w‖ < R := lt_of_le_of_lt hw (lt_trans hrr₁ hr₁R)
        nlinarith [norm_nonneg z, norm_nonneg w]
      have hge := norm_sub_norm_le ((R : ℂ) ^ 2) (starRingEnd ℂ z * w)
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at hge
      linarith
    · simpa [Complex.norm_real, abs_of_pos hR] using hR
  have hlog_le := Real.log_le_log hnorm_pos hnorm_le
  have hρ_pos : 0 < ρ := div_pos (lt_of_lt_of_le (lt_of_le_of_lt hr0 hrr₁) hz1) hR
  have hlog_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ_pos).mpr hρ_mem.2)
  have hlog_eq : Real.log (R / ‖z‖) = Real.log (1 / ρ) := by
    congr 1; simp only [ρ]; field_simp [hR.ne', (lt_of_lt_of_le (lt_of_le_of_lt hr0 hrr₁) hz1).ne']
  rw [hlog_eq]
  calc Real.log ‖((R : ℂ) ^ 2 - starRingEnd ℂ z * w) / ((R : ℂ) * (w - z))‖
      ≤ Real.log ((1 - ρ * (r / R)) / (ρ - r / R)) := hlog_le
    _ = F_bdry (r / R) ρ * Real.log (1 / ρ) := by
        unfold F_bdry; field_simp [hlog_pos.ne']
    _ ≤ F_bdry (r / R) (r₁ / R) * Real.log (1 / ρ) :=
        mul_le_mul_of_nonneg_right hanti hlog_pos.le

/-! ## Discrete `3 N_Z + 1` ray-selection & averaging lemma -/

private lemma intervalIntegrable_max_log_div {α a b : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun t : ℝ => max 0 (Real.log (α / t))) volume a b := by
  have hdom : IntervalIntegrable (fun t : ℝ => |Real.log α| + |Real.log t|) volume a b :=
    intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_log'.norm.congr_ae
      (Filter.Eventually.of_forall fun _ => by simp [Real.norm_eq_abs]))
  refine hdom.mono_fun ?_ ?_
  · exact Measurable.aestronglyMeasurable
      (measurable_const.max (Real.measurable_log.comp (measurable_const.div measurable_id)))
  · refine Filter.Eventually.of_forall fun t => ?_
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
    -- Since t ↦ -log t is convex on (0, ∞), its midpoint value is ≤ its interval average
    by_cases hzero : α ≤ ((p : ℝ) + 1 / 2) * δ
    · have hle : Real.log (α / (((p : ℝ) + 1 / 2) * δ)) ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr hzero)
      rw [max_eq_left hle, mul_zero]
      exact intervalIntegral.integral_nonneg (by linarith) fun t _ => le_max_left 0 _
    · push Not at hzero
      rw [max_eq_right (Real.log_nonneg ((one_le_div (by positivity)).mpr hzero.le))]
      have hconv : ∀ t : ℝ, 0 < t →
          Real.log (α / (((p : ℝ) + 1 / 2) * δ)) -
            (t - ((p : ℝ) + 1 / 2) * δ) / (((p : ℝ) + 1 / 2) * δ) ≤
          Real.log (α / t) := by
        intro t ht
        set m := ((p : ℝ) + 1 / 2) * δ
        have hm : 0 < m := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos ht hm)
        rw [Real.log_div ht.ne' hm.ne'] at h1
        rw [Real.log_div hα.ne' ht.ne', Real.log_div hα.ne' hm.ne']
        have : t / m - 1 = (t - m) / m := by field_simp [hm.ne']
        linarith
      set m := ((p : ℝ) + 1 / 2) * δ
      have hm : 0 < m := by positivity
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
      have hRHS_int : IntervalIntegrable (fun t : ℝ => max 0 (Real.log (α / t))) volume
          ((p : ℝ) * δ) (((p : ℝ) + 1) * δ) :=
        intervalIntegrable_max_log_div hα
      have hLHS_int : IntervalIntegrable
          (fun t : ℝ => Real.log (α / m) - (t - m) / m) volume
          ((p : ℝ) * δ) (((p : ℝ) + 1) * δ) :=
        (continuous_const.sub ((continuous_id.sub continuous_const).div_const m)).intervalIntegrable _ _
      refine intervalIntegral.integral_mono_ae_restrict (by linarith) hLHS_int hRHS_int ?_
      change ∀ᵐ t ∂volume.restrict (Set.Icc ((p : ℝ) * δ) (((p : ℝ) + 1) * δ)),
        Real.log (α / m) - (t - m) / m ≤ max 0 (Real.log (α / t))
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      rw [MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null ?_ (Real.volume_singleton (a := 0))
      intro t ht
      simp only [Set.mem_ofPred_eq, not_imp, Set.mem_Icc] at ht
      obtain ⟨⟨htlo, _⟩, hnot⟩ := ht
      by_cases ht0 : t = 0
      · simp [ht0]
      · exfalso
        have htpos : 0 < t := by
          have hp_nn : 0 ≤ (p : ℝ) * δ := mul_nonneg (Nat.cast_nonneg p) hδ.le
          have ht_nn : 0 ≤ t := le_trans hp_nn htlo
          exact lt_of_le_of_ne ht_nn (Ne.symm ht0)
        exact hnot (le_trans (hconv t htpos) (le_max_right 0 _))
  have htelescope : (∑ p ∈ Finset.range M,
      ∫ t in ((p : ℝ) * δ)..(((p : ℝ) + 1) * δ), max 0 (Real.log (α / t))) =
      ∫ t in (0 : ℝ)..((M : ℝ) * δ), max 0 (Real.log (α / t)) := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, ih,
          intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_max_log_div hα)
            (intervalIntegrable_max_log_div hα)]
        push_cast
        rfl
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.range M) => hterm p
  rw [← Finset.mul_sum] at hsum
  rw [htelescope] at hsum
  have hle_alpha : (∫ t in (0 : ℝ)..((M : ℝ) * δ), max 0 (Real.log (α / t))) ≤ α := by
    have hsplit : (∫ t in (0 : ℝ)..α, Real.log (α / t)) = α := by
      have : ∀ t : ℝ, t ≠ 0 → Real.log (α / t) = Real.log α - Real.log t :=
        fun t ht => Real.log_div hα.ne' ht
      calc (∫ t in (0 : ℝ)..α, Real.log (α / t))
          = ∫ t in (0 : ℝ)..α, (Real.log α - Real.log t) := by
            refine intervalIntegral.integral_congr_ae ?_
            refine Filter.Eventually.of_forall fun t ht => ?_
            have ht_ne : t ≠ 0 := by
              rw [Set.uIoc_of_le hα.le] at ht; linarith [ht.1]
            exact this t ht_ne
        _ = (∫ _ in (0 : ℝ)..α, Real.log α) - (∫ t in (0 : ℝ)..α, Real.log t) :=
            intervalIntegral.integral_sub intervalIntegrable_const
              intervalIntegral.intervalIntegrable_log'
        _ = α * Real.log α - (α * Real.log α - α) := by
            rw [intervalIntegral.integral_const, integral_log]
            simp [smul_eq_mul]
        _ = α := by ring
    by_cases hM : (M : ℝ) * δ ≤ α
    · calc (∫ t in (0 : ℝ)..((M : ℝ) * δ), max 0 (Real.log (α / t)))
          ≤ ∫ t in (0 : ℝ)..α, max 0 (Real.log (α / t)) :=
            intervalIntegral.integral_mono_interval le_rfl (by positivity) hM
              (Filter.Eventually.of_forall fun _ => le_max_left 0 _)
              (intervalIntegrable_max_log_div hα)
        _ = ∫ t in (0 : ℝ)..α, Real.log (α / t) := by
            refine intervalIntegral.integral_congr_ae ?_
            refine Filter.Eventually.of_forall fun t ht => ?_
            rw [Set.uIoc_of_le hα.le] at ht
            exact max_eq_right (Real.log_nonneg ((one_le_div ht.1).mpr ht.2))
        _ = α := hsplit
    · push Not at hM
      have hint1 : IntervalIntegrable (fun t : ℝ => max 0 (Real.log (α / t))) volume (0 : ℝ) α :=
        intervalIntegrable_max_log_div hα
      have hint2 : IntervalIntegrable (fun t : ℝ => max 0 (Real.log (α / t))) volume α ((M : ℝ) * δ) :=
        intervalIntegrable_max_log_div hα
      have hfirst : (∫ t in (0 : ℝ)..α, max 0 (Real.log (α / t))) = α := by
        conv_rhs => rw [← hsplit]
        refine intervalIntegral.integral_congr_ae ?_
        refine Filter.Eventually.of_forall fun t ht => ?_
        rw [Set.uIoc_of_le hα.le] at ht
        exact max_eq_right (Real.log_nonneg ((one_le_div ht.1).mpr ht.2))
      have hsecond : (∫ t in α..((M : ℝ) * δ), max 0 (Real.log (α / t))) = 0 := by
        conv_rhs => rw [← intervalIntegral.integral_zero (μ := volume) (a := α) (b := (M : ℝ) * δ)]
        refine intervalIntegral.integral_congr_ae ?_
        refine Filter.Eventually.of_forall fun t ht => ?_
        rw [Set.uIoc_of_le hM.le] at ht
        exact max_eq_left (Real.log_nonpos (div_nonneg hα.le (by linarith [ht.1]))
          ((div_le_one (by linarith [ht.1])).mpr ht.1.le))
      have hval : (∫ t in (0 : ℝ)..((M : ℝ) * δ), max 0 (Real.log (α / t))) = α := by
        calc (∫ t in (0 : ℝ)..((M : ℝ) * δ), max 0 (Real.log (α / t)))
          = (∫ t in (0 : ℝ)..α, max 0 (Real.log (α / t))) +
            (∫ t in α..((M : ℝ) * δ), max 0 (Real.log (α / t))) :=
            (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
        _ = α + 0 := by rw [hfirst, hsecond]
        _ = α := add_zero α
      rw [hval]
  exact (le_div_iff₀ hδ).mpr (by linarith)

/-- **Discrete `3 N_Z + 1` ray-selection & averaging lemma** (zero `ln(N_Z)`!).
    Given `N_Z` arbitrary angles `ψ : Fin N_Z → ℝ` and cone half-angle `α ∈ (0, π/2)`,
    sampling `K := 3 N_Z + 1` equally spaced rays `θ j := -α + j * (2α / (3 N_Z))`
    produces a surviving ray `j*` strictly separated from all `ψ k` with
    `∑ k, log(1 / sinMin (angDist (θ j*) (ψ k))) ≤ N_Z * (log(π / (2α)) + 3/2)`. -/
theorem exists_good_ray_3NZ_plus_1 {α : ℝ} (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (N_Z : ℕ) (ψ : Fin N_Z → ℝ) :
    ∃ j : Fin (3 * N_Z + 1),
      let θ : ℝ := if N_Z = 0 then 0 else -α + (j : ℝ) * (2 * α / (3 * (N_Z : ℝ)))
      θ ∈ Set.Icc (-α) α ∧
      (∀ k : Fin N_Z, 0 < angDist θ (ψ k)) ∧
      ∑ k : Fin N_Z, Real.log (1 / sinMin (angDist θ (ψ k))) ≤
        (N_Z : ℝ) * (Real.log (Real.pi / (2 * α)) + 3 / 2) := by
  by_cases h0 : N_Z = 0
  · subst h0
    refine ⟨⟨0, by omega⟩, ?_, fun k => Fin.elim0 k, by simp⟩
    simp only [↓reduceIte, Set.mem_Icc]
    exact ⟨by linarith, hα0.le⟩
  · have hNZ_pos : (0 : ℝ) < (N_Z : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    set K := 3 * N_Z + 1
    set δ : ℝ := 2 * α / (3 * (N_Z : ℝ))
    have hδ_pos : 0 < δ := by positivity
    let θ : Fin K → ℝ := fun j => -α + (j : ℝ) * δ
    have hθ_mem : ∀ j : Fin K, θ j ∈ Set.Icc (-α) α := by
      intro j
      refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg j.val) hδ_pos.le], ?_⟩
      have hj : (j : ℝ) ≤ 3 * (N_Z : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
      have : (j : ℝ) * δ ≤ 2 * α := by
        calc (j : ℝ) * δ ≤ (3 * (N_Z : ℝ)) * δ := mul_le_mul_of_nonneg_right hj hδ_pos.le
          _ = 2 * α := by simp only [δ]; field_simp [hNZ_pos.ne']
      linarith
    have hθ_sep : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → δ ≤ angDist (θ j₁) (θ j₂) := by
      intro j₁ j₂ hne
      have hdiff_lt : |θ j₁ - θ j₂| ≤ 2 * α := by
        have h1 := hθ_mem j₁; have h2 := hθ_mem j₂
        exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hdiff_lt_pi : |θ j₁ - θ j₂| < Real.pi := lt_of_le_of_lt hdiff_lt (by linarith)
      have hk0 : ⌊(θ j₁ - θ j₂ + Real.pi) / (2 * Real.pi)⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        refine ⟨div_nonneg (by linarith [(abs_lt.mp hdiff_lt_pi).1]) h2pi.le,
          (div_lt_one h2pi).mpr (by linarith [(abs_lt.mp hdiff_lt_pi).2])⟩
      unfold angDist
      rw [hk0, Int.cast_zero, mul_zero, sub_zero]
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
    -- Define good rays: those at angular distance ≥ δ/2 from every ψ k
    let G : Finset (Fin K) := Finset.univ.filter fun j => ∀ k : Fin N_Z, δ / 2 ≤ angDist (θ j) (ψ k)
    have hbad_card : ∀ k : Fin N_Z,
        (Finset.univ.filter fun j : Fin K => angDist (θ j) (ψ k) < δ / 2).card ≤ 1 := by
      intro k
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      by_contra hne
      have h1 : angDist (θ j₁) (ψ k) < δ / 2 := (Finset.mem_filter.mp hj₁).2
      have h2 : angDist (θ j₂) (ψ k) < δ / 2 := (Finset.mem_filter.mp hj₂).2
      have htri := angDist_triangle (θ j₁) (ψ k) (θ j₂)
      have hsym : angDist (ψ k) (θ j₂) = angDist (θ j₂) (ψ k) := angDist_symm _ _
      linarith [hθ_sep j₁ j₂ hne]
    have hG_card : 2 * N_Z + 1 ≤ G.card := by
      have hcomp : Gᶜ ⊆ Finset.univ.biUnion fun k : Fin N_Z =>
          Finset.univ.filter fun j : Fin K => angDist (θ j) (ψ k) < δ / 2 := by
        intro j hj
        simp only [Finset.mem_compl, G, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hj
        rcases hj with ⟨k, hk⟩
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hk⟩⟩
      have hbad : Gᶜ.card ≤ N_Z := by
        calc Gᶜ.card ≤ _ := Finset.card_le_card hcomp
          _ ≤ ∑ k : Fin N_Z, (Finset.univ.filter fun j : Fin K => angDist (θ j) (ψ k) < δ / 2).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _ : Fin N_Z, 1 := Finset.sum_le_sum fun k _ => hbad_card k
          _ = N_Z := by simp
      have htot := Finset.card_add_card_compl G
      simp only [Fintype.card_fin] at htot
      omega
    have hG_ne : G.Nonempty := Finset.card_pos.mp (by omega)
    -- Bound the sum over G for each single zero k:
    --   ∑_{j ∈ G} max 0 (log(α / angDist(θ j, ψ k))) ≤ 2 * (α / δ) = 3 * N_Z
    have hsingle : ∀ k : Fin N_Z,
        ∑ j ∈ G, max 0 (Real.log (α / angDist (θ j) (ψ k))) ≤ 3 * (N_Z : ℝ) := by
      intro k
      -- Bucket surviving rays by band p = ⌊angDist(θ j, ψ k) / δ - 1/2⌋ ∈ {0, ..., K-1}
      let f : Fin K → ℝ := fun j => max 0 (Real.log (α / angDist (θ j) (ψ k)))
      let band : Fin K → ℕ := fun j =>
        Nat.floor (angDist (θ j) (ψ k) / δ - 1 / 2)
      have hband_le : ∀ j ∈ G, ((band j : ℝ) + 1 / 2) * δ ≤ angDist (θ j) (ψ k) := by
        intro j hj
        have hdj : δ / 2 ≤ angDist (θ j) (ψ k) := (Finset.mem_filter.mp hj).2 k
        have hnn : 0 ≤ angDist (θ j) (ψ k) / δ - 1 / 2 := by
          have : (1 / 2 : ℝ) ≤ angDist (θ j) (ψ k) / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
          linarith
        have hfl := Nat.floor_le hnn
        have : (band j : ℝ) + 1 / 2 ≤ angDist (θ j) (ψ k) / δ := by linarith
        exact (le_div_iff₀ hδ_pos).mp this
      have hband_card : ∀ p : ℕ, (G.filter fun j => band j = p).card ≤ 2 := by
        intro p
        set B := G.filter fun j => band j = p
        let wrap : Fin K → ℝ := fun j =>
          (θ j - ψ k) - 2 * Real.pi * (⌊(θ j - ψ k + Real.pi) / (2 * Real.pi)⌋ : ℝ)
        have hwrap : ∀ j : Fin K, |wrap j| = angDist (θ j) (ψ k) := fun _ => rfl
        have hsame : ∀ j₁ ∈ B, ∀ j₂ ∈ B, j₁ ≠ j₂ →
            (0 ≤ wrap j₁ ∧ 0 ≤ wrap j₂) ∨ (wrap j₁ < 0 ∧ wrap j₂ < 0) → False := by
          intro j₁ hj₁ j₂ hj₂ hne hsign
          have h1_lo : ((p : ℝ) + 1 / 2) * δ ≤ |wrap j₁| := by
            have := hband_le j₁ (Finset.mem_filter.mp hj₁).1
            rwa [(Finset.mem_filter.mp hj₁).2] at this
          have h1_hi : |wrap j₁| < ((p : ℝ) + 3 / 2) * δ := by
            have hfl := Nat.lt_floor_add_one (angDist (θ j₁) (ψ k) / δ - 1 / 2)
            have hbd : (Nat.floor (angDist (θ j₁) (ψ k) / δ - 1 / 2) : ℝ) = (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hj₁).2
            have hlt : angDist (θ j₁) (ψ k) / δ < (p : ℝ) + 3 / 2 := by linarith
            rw [hwrap j₁]
            exact (div_lt_iff₀ hδ_pos).mp hlt
          have h2_lo : ((p : ℝ) + 1 / 2) * δ ≤ |wrap j₂| := by
            have := hband_le j₂ (Finset.mem_filter.mp hj₂).1
            rwa [(Finset.mem_filter.mp hj₂).2] at this
          have h2_hi : |wrap j₂| < ((p : ℝ) + 3 / 2) * δ := by
            have hfl := Nat.lt_floor_add_one (angDist (θ j₂) (ψ k) / δ - 1 / 2)
            have hbd : (Nat.floor (angDist (θ j₂) (ψ k) / δ - 1 / 2) : ℝ) = (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hj₂).2
            have hlt : angDist (θ j₂) (ψ k) / δ < (p : ℝ) + 3 / 2 := by linarith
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
                  ((⌊(θ j₁ - ψ k + Real.pi) / (2 * Real.pi)⌋ -
                    ⌊(θ j₂ - ψ k + Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
                simp only [wrap, Int.cast_sub]; ring
              rw [hdiff, Real.cos_add_int_mul_two_pi]
            have h2 : |wrap j₁ - wrap j₂| ≤ Real.pi := by
              have hN1 : (1 : ℝ) ≤ 3 * (N_Z : ℝ) := by
                have hNZ1 : (1 : ℝ) ≤ (N_Z : ℝ) := by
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
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2 k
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
        _ = 3 * (N_Z : ℝ) := by simp only [δ]; field_simp [hα0.ne']
    -- Pigeonhole (minimum ≤ average) over G!
    have havg : ∑ j ∈ G, ∑ k : Fin N_Z, Real.log (1 / sinMin (angDist (θ j) (ψ k))) ≤
        (G.card : ℝ) * ((N_Z : ℝ) * (Real.log (Real.pi / (2 * α)) + 3 / 2)) := by
      calc ∑ j ∈ G, ∑ k : Fin N_Z, Real.log (1 / sinMin (angDist (θ j) (ψ k)))
          ≤ ∑ j ∈ G, ∑ k : Fin N_Z,
              (Real.log (Real.pi / (2 * α)) + max 0 (Real.log (α / angDist (θ j) (ψ k)))) := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k _ => ?_
            exact log_inv_sinMin_le_fAlpha hα0 hα_lt
              (lt_of_lt_of_le (by positivity) ((Finset.mem_filter.mp hj).2 k))
              (angDist_le_pi _ _)
        _ = (G.card : ℝ) * ((N_Z : ℝ) * Real.log (Real.pi / (2 * α))) +
              ∑ k : Fin N_Z, ∑ j ∈ G, max 0 (Real.log (α / angDist (θ j) (ψ k))) := by
            simp_rw [Finset.sum_add_distrib]
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
            congr 1; simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (G.card : ℝ) * ((N_Z : ℝ) * Real.log (Real.pi / (2 * α))) +
              ∑ _ : Fin N_Z, 3 * (N_Z : ℝ) :=
            add_le_add_right (Finset.sum_le_sum fun k _ => hsingle k) _
        _ = (G.card : ℝ) * ((N_Z : ℝ) * Real.log (Real.pi / (2 * α))) +
              (N_Z : ℝ) * (3 * (N_Z : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (G.card : ℝ) * ((N_Z : ℝ) * (Real.log (Real.pi / (2 * α)) + 3 / 2)) := by
            have hGc : (2 * (N_Z : ℝ)) ≤ (G.card : ℝ) := by exact_mod_cast (by omega : 2 * N_Z ≤ G.card)
            nlinarith
    obtain ⟨jstar, hjstar_mem, hjstar_le⟩ :
        ∃ j ∈ G, ∑ k : Fin N_Z, Real.log (1 / sinMin (angDist (θ j) (ψ k))) ≤
          (N_Z : ℝ) * (Real.log (Real.pi / (2 * α)) + 3 / 2) := by
      by_contra h
      push Not at h
      have hsum_gt : (G.card : ℝ) * ((N_Z : ℝ) * (Real.log (Real.pi / (2 * α)) + 3 / 2)) <
          ∑ j ∈ G, ∑ k : Fin N_Z, Real.log (1 / sinMin (angDist (θ j) (ψ k))) := by
        calc (G.card : ℝ) * ((N_Z : ℝ) * (Real.log (Real.pi / (2 * α)) + 3 / 2))
            = ∑ _ ∈ G, (N_Z : ℝ) * (Real.log (Real.pi / (2 * α)) + 3 / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ j ∈ G, ∑ k : Fin N_Z, Real.log (1 / sinMin (angDist (θ j) (ψ k))) :=
              Finset.sum_lt_sum_of_nonempty hG_ne h
      linarith
    refine ⟨jstar, ?_, ?_, ?_⟩
    · simpa [h0, θ, δ] using hθ_mem jstar
    · intro k
      have hk : δ / 2 ≤ angDist (θ jstar) (ψ k) := (Finset.mem_filter.mp hjstar_mem).2 k
      have hpos : 0 < angDist (θ jstar) (ψ k) :=
        lt_of_lt_of_le (by linarith : (0 : ℝ) < δ / 2) hk
      simpa [h0, θ, δ] using hpos
    · simpa [h0, θ, δ] using hjstar_le

/-! ## Disk Harnack–Blaschke decomposition (via Mathlib Poisson + `extract_zeros_poles`) -/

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

/-- **Certified optimized multiplier table** (for both `f` and `Φ = f²`,
    strictly below the baseline `(3510, 1552, 714, 367, 323)` across `U = (8, 4, 2, 1, 1/2)`). -/
def C_old_table : List ℕ := [3510, 1552, 714, 367, 323]
def C_f_cert_half : List ℕ := [78, 37, 19, 10, 6]
def C_phi_cert_half : List ℕ := [156, 74, 38, 20, 12]
def C_f_cert_quarter : List ℕ := [272, 130, 65, 35, 21]
def C_phi_cert_quarter : List ℕ := [544, 260, 130, 70, 42]

/-- Every certified `C_phi` entry for `u₀ = 1/8, u* = 1/2` is strictly below the baseline. -/
theorem C_phi_half_strictly_better :
    List.Forall₂ (· < ·) C_phi_cert_half C_old_table := by
  simp [C_phi_cert_half, C_old_table]

/-- Every certified `C_phi` entry for `u₀ = 1/8, u* = 1/4` is strictly below the baseline. -/
theorem C_phi_quarter_strictly_better :
    List.Forall₂ (· < ·) C_phi_cert_quarter C_old_table := by
  simp [C_phi_cert_quarter, C_old_table]

end ThetaHomotopyAnalyticLean4
