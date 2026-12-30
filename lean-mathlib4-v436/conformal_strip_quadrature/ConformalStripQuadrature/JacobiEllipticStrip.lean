import Mathlib

noncomputable section

open scoped BigOperators
open Complex MeasureTheory Filter Topology Polynomial

namespace ConformalStripQuadrature.JacobiEllipticStrip

/-! ## 6. Complete Elliptic Integral `K(k)`, Gauss AGM & Unconditional Hale–Trefethen (`v8`) -/

/-- Complete elliptic integral of the first kind `K(k) = ∫_0^{π/2} (1 - k² sin² θ)^{-1/2} dθ`. -/
def ellipK (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹

/-- Complementary complete elliptic integral `K'(k) = K(√(1 - k²))`. -/
def ellipK' (k : ℝ) : ℝ :=
  ellipK (Real.sqrt (1 - k ^ 2))

/-- Parameter-`m = k²` wrapper for `K`. -/
def ellipKm (m : ℝ) : ℝ := ellipK (Real.sqrt m)

/-- Parameter-`m = k²` wrapper for `K'`. -/
def ellipK'm (m : ℝ) : ℝ := ellipK' (Real.sqrt m)

/-- Symmetric Gauss AGM elliptic integral `I(a, b) = ∫_0^{π/2} (a² cos² θ + b² sin² θ)^{-1/2} dθ`. -/
def agmInt (a b : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹

/-- Algebraic form `J(a, b) = ∫_0^∞ ((t² + a²)(t² + b²))^{-1/2} dt`. -/
def agmJ (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹

private lemma agmInt_one_ge_pi_div_two {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.pi / 2 ≤ agmInt 1 k := by
  unfold agmInt
  have hrad_pos : ∀ θ : ℝ, 0 < 1 ^ 2 * Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2 := by
    intro θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk0
    have hk2_le : k ^ 2 ≤ 1 := by nlinarith
    calc (0 : ℝ) < k ^ 2 := hk2
      _ = k ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [hsc, mul_one]
      _ ≤ 1 ^ 2 * Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2 := by
          nlinarith [sq_nonneg (Real.cos θ)]
  have hrad_le1 : ∀ θ : ℝ, 1 ^ 2 * Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2 ≤ 1 := by
    intro θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hk2_le : k ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Real.sin θ)]
  have hcont : Continuous (fun θ : ℝ =>
      (Real.sqrt (1 ^ 2 * Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2))⁻¹) :=
    Continuous.inv₀ (Continuous.sqrt (by fun_prop))
      fun θ => (Real.sqrt_pos.mpr (hrad_pos θ)).ne'
  calc Real.pi / 2 = ∫ _θ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by simp
    _ ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.sqrt (1 ^ 2 * Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2))⁻¹ :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          intervalIntegrable_const (hcont.intervalIntegrable 0 (Real.pi / 2)) fun θ _ =>
          (one_le_inv₀ (Real.sqrt_pos.mpr (hrad_pos θ))).mpr (Real.sqrt_le_one.mpr (hrad_le1 θ))

lemma agmInt_symm (a b : ℝ) : agmInt a b = agmInt b a := by
  unfold agmInt
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun θ : ℝ => (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹)
    (a := (0 : ℝ)) (b := Real.pi / 2) (Real.pi / 2)
  have hsimp : (∫ x in (0 : ℝ)..(Real.pi / 2),
      (Real.sqrt (a ^ 2 * Real.cos (Real.pi / 2 - x) ^ 2 + b ^ 2 * Real.sin (Real.pi / 2 - x) ^ 2))⁻¹) =
      ∫ x in (0 : ℝ)..(Real.pi / 2),
        (Real.sqrt (b ^ 2 * Real.cos x ^ 2 + a ^ 2 * Real.sin x ^ 2))⁻¹ := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]
  rw [sub_self, sub_zero] at h
  exact h.symm.trans hsimp

lemma agmInt_scale {c a b : ℝ} (hc : 0 < c) :
    agmInt (c * a) (c * b) = c⁻¹ * agmInt a b := by
  unfold agmInt
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext θ
  have hsq : (c * a) ^ 2 * Real.cos θ ^ 2 + (c * b) ^ 2 * Real.sin θ ^ 2 =
      c ^ 2 * (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv]

lemma ellipK_eq_agmInt {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ellipK k = agmInt 1 (Real.sqrt (1 - k ^ 2)) := by
  unfold ellipK agmInt
  congr 1; funext θ
  have h1k : 0 ≤ 1 - k ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1k
  congr 2; rw [hsq, one_pow, one_mul]
  have hsc := Real.sin_sq_add_cos_sq θ
  linarith

lemma ellipK'_eq_agmInt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ellipK' k = agmInt 1 k := by
  unfold ellipK'
  have h1k : 0 ≤ 1 - k ^ 2 := by nlinarith
  have hlt : Real.sqrt (1 - k ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith
  rw [ellipK_eq_agmInt (Real.sqrt_nonneg _) hlt, Real.sq_sqrt h1k]
  have hsub : 1 - (1 - k ^ 2) = k ^ 2 := by ring
  rw [hsub, Real.sqrt_sq hk0.le]

/-- `agmJ a b = agmInt a b` for `a > 0, b > 0` via `t = a * tan θ`. -/
lemma agmJ_eq_agmInt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agmJ a b = agmInt a b := by
  rw [agmInt_symm a b]
  unfold agmJ agmInt
  let f : ℝ → ℝ := fun θ => a * Real.tan θ
  let f' : ℝ → ℝ := fun θ => a / Real.cos θ ^ 2
  have hmem_cos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos θ :=
    fun θ hθ => Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (f' θ) (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ hθ
    have hne : Real.cos θ ≠ 0 := (hmem_cos θ hθ).ne'
    exact ((Real.hasDerivAt_tan hne).const_mul a).hasDerivWithinAt.congr_deriv (by
      dsimp only [f']; ring)
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro x hx y hy hxy
    have htan : Real.tan x = Real.tan y := mul_left_cancel₀ ha.ne' hxy
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
      ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩ htan
  have himg : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioi (0 : ℝ) := by
    ext t; constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact mul_pos ha (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2)
    · intro ht
      refine ⟨Real.arctan (t / a), ⟨Real.arctan_pos.mpr (div_pos ht ha),
        Real.arctan_lt_pi_div_two _⟩, ?_⟩
      dsimp only [f]; rw [Real.tan_arctan]; field_simp [ha.ne']
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj
    (fun t : ℝ => (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹)
  rw [himg] at hchg
  rw [hchg]
  have hioo : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.sqrt (b ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2))⁻¹) =
      ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (Real.sqrt (b ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2))⁻¹ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
  rw [hioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc : 0 < Real.cos θ := hmem_cos θ hθ
  have hcne : Real.cos θ ≠ 0 := hc.ne'
  have hf'_pos : 0 < f' θ := div_pos ha (sq_pos_of_pos hc)
  rw [smul_eq_mul, abs_of_pos hf'_pos]
  have htan : f θ = a * (Real.sin θ / Real.cos θ) := by dsimp [f]; rw [Real.tan_eq_sin_div_cos]
  have hfac : ((f θ) ^ 2 + a ^ 2) * ((f θ) ^ 2 + b ^ 2) =
      (a / Real.cos θ ^ 2) ^ 2 * (b ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2) := by
    rw [htan]; field_simp [hcne]
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [hsc, one_mul]; ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hf'_pos.le, mul_inv]
  dsimp only [f']
  field_simp [hf'_pos.ne']

/-- **Gauss's AGM invariance**: `I((a + b) / 2, √(a * b)) = I(a, b)` for all `a, b > 0`!
    Proved via `J(a, b)` and the exact 2-to-1 substitution `s = (t - a b / t) / 2`. -/
theorem agmInt_gauss_invariance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agmInt ((a + b) / 2) (Real.sqrt (a * b)) = agmInt a b := by
  set c : ℝ := (a + b) / 2
  set d : ℝ := Real.sqrt (a * b)
  have hc : 0 < c := by dsimp [c]; linarith
  have hd : 0 < d := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hd2 : d ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  rw [← agmJ_eq_agmInt hc hd, ← agmJ_eq_agmInt ha hb]
  let φ : ℝ → ℝ := fun t => (t - a * b / t) / 2
  let φ' : ℝ → ℝ := fun t => (1 + a * b / t ^ 2) / 2
  let g : ℝ → ℝ := fun s => (Real.sqrt ((s ^ 2 + c ^ 2) * (s ^ 2 + d ^ 2)))⁻¹
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi (0 : ℝ)) t := by
    intro t (ht : 0 < t)
    have hdiv : HasDerivAt (fun u : ℝ => a * b / u) (-(a * b) / t ^ 2) t := by
      have h := (hasDerivAt_inv ht.ne').const_mul (a * b)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by ring)).congr_deriv
        (by ring)
    have hsub := ((hasDerivAt_id t).sub hdiv).div_const 2
    exact hsub.hasDerivWithinAt.congr_deriv (by dsimp only [φ', id_eq]; ring)
  have hφ'_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < φ' t := by
    intro t (ht : 0 < t); dsimp only [φ']; positivity
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) :=
    (strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht => (hderiv t ht).continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        rw [(hderiv t ht).hasDerivAt (Ioi_mem_nhds ht) |>.deriv]
        exact hφ'_pos t ht)).injOn
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext s; simp only [Set.mem_univ, iff_true]
    let t : ℝ := s + Real.sqrt (s ^ 2 + a * b)
    have hrt : |s| < Real.sqrt (s ^ 2 + a * b) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by nlinarith)
    have ht_pos : 0 < t := by
      dsimp only [t]; linarith [neg_le_abs s]
    refine ⟨t, ht_pos, ?_⟩
    dsimp only [φ]
    have hsq : Real.sqrt (s ^ 2 + a * b) ^ 2 = s ^ 2 + a * b := Real.sq_sqrt (by positivity)
    have hprod : t * (Real.sqrt (s ^ 2 + a * b) - s) = a * b := by
      dsimp only [t]; nlinarith [hsq]
    have hdiv : a * b / t = Real.sqrt (s ^ 2 + a * b) - s := by
      rw [div_eq_iff ht_pos.ne']; linarith [hprod]
    rw [hdiv]; dsimp only [t]; ring
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj g
  rw [himg, MeasureTheory.setIntegral_univ] at hchg
  have hrhs : (∫ t in Set.Ioi (0 : ℝ), |φ' t| • g (φ t)) = 2 * agmJ a b := by
    unfold agmJ
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hp := hφ'_pos t ht
    rw [smul_eq_mul, abs_of_pos hp]
    have h1 : (φ t) ^ 2 + d ^ 2 = (t * φ' t) ^ 2 := by
      dsimp only [φ, φ']; rw [hd2]; field_simp [ht.ne']; ring
    have h2 : (φ t) ^ 2 + c ^ 2 = ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) / (4 * t ^ 2) := by
      dsimp only [φ, c]; field_simp [ht.ne']; ring
    have htφ : 0 < t * φ' t := mul_pos ht hp
    dsimp only [g]
    rw [h2, h1, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
        Real.sqrt_sq htφ.le,
        show (4 * t ^ 2 : ℝ) = (2 * t) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hrad_ne : Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [ht.ne', hp.ne', hrad_ne]
  have hfull : (∫ s : ℝ, g s) = 2 * agmJ c d := by
    let m : ℝ := min c d
    have hm : 0 < m := lt_min hc hd
    have hbound : ∀ s : ℝ, ‖g s‖ ≤ (s ^ 2 + m ^ 2)⁻¹ := by
      intro s
      have hnn : 0 ≤ g s := by dsimp only [g]; positivity
      rw [Real.norm_of_nonneg hnn]
      dsimp only [g]
      apply inv_anti₀ (by positivity)
      have h1 : m ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hm, abs_of_pos hc]; exact min_le_left _ _)
      have h2 : m ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hm, abs_of_pos hd]; exact min_le_right _ _)
      calc s ^ 2 + m ^ 2 = Real.sqrt ((s ^ 2 + m ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((s ^ 2 + c ^ 2) * (s ^ 2 + d ^ 2)) :=
            Real.sqrt_le_sqrt (by nlinarith)
    have hint_dom : MeasureTheory.Integrable (fun s : ℝ => (s ^ 2 + m ^ 2)⁻¹) := by
      have h1 := integrable_inv_one_add_sq.comp_div hm.ne'
      have h2 := h1.const_mul ((m ^ 2)⁻¹)
      refine h2.congr (Filter.Eventually.of_forall fun s => ?_)
      field_simp [hm.ne']; ring
    have hcont : Continuous g := by
      dsimp only [g]
      refine Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun s => ?_
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hint_g : MeasureTheory.Integrable g :=
      hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
    have heven : (∫ s in Set.Iio (0 : ℝ), g s) = ∫ s in Set.Ioi (0 : ℝ), g s := by
      let gpos : ℝ → ℝ := fun s => if 0 < s then g s else 0
      have h := MeasureTheory.Measure.integral_comp_mul_left gpos (-1 : ℝ)
      have hneg : (∫ s : ℝ, gpos (-s)) = ∫ s : ℝ, gpos s := by simpa [neg_one_mul] using h
      have h1 : (∫ s : ℝ, gpos (-s)) = ∫ s in Set.Iio (0 : ℝ), g s := by
        rw [← MeasureTheory.integral_indicator measurableSet_Iio]
        congr 1; funext s
        by_cases hs : s < 0
        · simp [gpos, g, hs, Set.indicator_of_mem]
        · simp [gpos, hs, Set.indicator_of_notMem]
      have h2 : (∫ s : ℝ, gpos s) = ∫ s in Set.Ioi (0 : ℝ), g s := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi]; rfl
      rw [← h1, ← h2]; exact hneg
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun u (h1 : u < 0) (h2 : 0 < u) => not_lt.mpr h1.le h2
    have hsplit : (∫ s : ℝ, g s) =
        (∫ s in Set.Iio (0 : ℝ), g s) + (∫ s in Set.Ioi (0 : ℝ), g s) := by
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
            hint_g.integrableOn hint_g.integrableOn]
      have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) =ᵐ[MeasureTheory.volume] Set.univ := by
        have hne : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
          ext u
          exact ⟨fun h => h.elim (fun h1 => ne_of_lt h1) (fun h2 => (ne_of_gt h2).symm ∘ Eq.symm),
            fun h => lt_or_gt_of_ne h⟩
        rw [hne, MeasureTheory.ae_eq_univ]; simp
      rw [MeasureTheory.setIntegral_congr_set hae, MeasureTheory.setIntegral_univ]
    rw [hsplit, heven]
    change (∫ s in Set.Ioi (0 : ℝ), g s) + (∫ s in Set.Ioi (0 : ℝ), g s) = 2 * ∫ s in Set.Ioi (0 : ℝ), g s
    ring
  linarith [hchg, hrhs, hfull]

/-- **Ascending Landen ratio-doubling theorem**:
    for `0 < k < 1`, setting `k₁ = 2 √k / (1 + k)`, we have `0 < k₁ < 1` and
    `ellipK k₁ / ellipK' k₁ = 2 * (ellipK k / ellipK' k)`! -/
theorem ellipK_ratio_landen_step {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k1 : ℝ := 2 * Real.sqrt k / (1 + k)
    0 < k1 ∧ k1 < 1 ∧
    ellipK k1 / ellipK' k1 = 2 * (ellipK k / ellipK' k) := by
  intro k1
  have h1pk : 0 < 1 + k := by linarith
  have h1mk : 0 < 1 - k := by linarith
  have hk1_pos : 0 < k1 := div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hk0)) h1pk
  have hk1_sq : k1 ^ 2 = 4 * k / (1 + k) ^ 2 := by
    dsimp only [k1]; rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]; ring
  have hk1_lt : k1 < 1 := by
    have hsq : k1 ^ 2 < 1 := by
      rw [hk1_sq, div_lt_one (sq_pos_of_pos h1pk)]; nlinarith
    nlinarith
  have hk1'_eq : Real.sqrt (1 - k1 ^ 2) = (1 - k) / (1 + k) := by
    have h1 : 1 - k1 ^ 2 = ((1 - k) / (1 + k)) ^ 2 := by
      rw [hk1_sq]; field_simp [h1pk.ne']; ring
    rw [h1, Real.sqrt_sq (div_pos h1mk h1pk).le]
  have hK1 : ellipK k1 = (1 + k) * ellipK k := by
    rw [ellipK_eq_agmInt hk1_pos.le hk1_lt, hk1'_eq,
        ellipK_eq_agmInt hk0.le hk1]
    have hsc := agmInt_scale (c := 1 + k) h1pk (a := 1) (b := (1 - k) / (1 + k))
    have h1 : (1 + k) * ((1 - k) / (1 + k)) = 1 - k := mul_div_cancel₀ _ h1pk.ne'
    rw [mul_one, h1] at hsc
    have hG := agmInt_gauss_invariance h1pk h1mk
    have hm : (1 + k + (1 - k)) / 2 = 1 := by ring
    have hg : Real.sqrt ((1 + k) * (1 - k)) = Real.sqrt (1 - k ^ 2) := by congr 1; ring
    rw [hm, hg] at hG
    have hinv : agmInt 1 ((1 - k) / (1 + k)) = (1 + k) * agmInt (1 + k) (1 - k) := by
      rw [hsc, ← mul_assoc, mul_inv_cancel₀ h1pk.ne', one_mul]
    rw [hinv, ← hG]
  have hK1' : ellipK' k1 = ((1 + k) / 2) * ellipK' k := by
    rw [ellipK'_eq_agmInt hk1_pos hk1_lt, ellipK'_eq_agmInt hk0 hk1]
    have hsc := agmInt_scale (c := (1 + k) / 2) (div_pos h1pk two_pos) (a := 1) (b := k1)
    have h1 : (1 + k) / 2 * k1 = Real.sqrt k := by
      dsimp only [k1]; field_simp [h1pk.ne']
    rw [mul_one, h1] at hsc
    have hG := agmInt_gauss_invariance one_pos hk0
    have hg : Real.sqrt (1 * k) = Real.sqrt k := by rw [one_mul]
    rw [hg] at hG
    have hinv : agmInt 1 k1 = ((1 + k) / 2) * agmInt ((1 + k) / 2) (Real.sqrt k) := by
      rw [hsc, ← mul_assoc, mul_inv_cancel₀ (div_pos h1pk two_pos).ne', one_mul]
    rw [hinv, hG]
  refine ⟨hk1_pos, hk1_lt, ?_⟩
  rw [hK1, hK1']
  have hK'ne : ellipK' k ≠ 0 := by
    rw [ellipK'_eq_agmInt hk0 hk1]
    linarith [agmInt_one_ge_pi_div_two hk0 hk1, Real.pi_pos]
  field_simp [h1pk.ne', hK'ne]

/-- Elementary lower bound `π / 2 ≤ ellipK' k` for all `0 < k < 1`. -/
lemma pi_div_two_le_ellipK' {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.pi / 2 ≤ ellipK' k := by
  rw [ellipK'_eq_agmInt hk0 hk1]
  exact agmInt_one_ge_pi_div_two hk0 hk1

/-- Ascending Landen sequence starting at `k₀ = tanh u`. -/
def landenK (u : ℝ) : ℕ → ℝ
  | 0 => Real.tanh u
  | n + 1 => 2 * Real.sqrt (landenK u n) / (1 + landenK u n)

/-- Complementary modulus `k'_n = √(1 - k_n²)` of `landenK u n`. -/
def landenK' (u : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (1 - (landenK u n) ^ 2)

lemma landenK_mem_Ioo {u : ℝ} (hu : 0 < u) :
    ∀ n : ℕ, 0 < landenK u n ∧ landenK u n < 1
  | 0 => ⟨by
      show 0 < Real.tanh u; rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u),
    by
      show Real.tanh u < 1; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos u)]
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-u)]⟩
  | n + 1 => by
      obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu n
      have hs := ellipK_ratio_landen_step h0 h1
      exact ⟨hs.1, hs.2.1⟩

lemma landenK'_succ {u : ℝ} (hu : 0 < u) (n : ℕ) :
    landenK' u (n + 1) = (1 - landenK u n) / (1 + landenK u n) := by
  obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu n
  unfold landenK'
  rw [show landenK u (n + 1) = 2 * Real.sqrt (landenK u n) / (1 + landenK u n) from rfl]
  have h1pk : 0 < 1 + landenK u n := by linarith
  have h1mk : 0 < 1 - landenK u n := by linarith
  have hsq : 1 - (2 * Real.sqrt (landenK u n) / (1 + landenK u n)) ^ 2 =
      ((1 - landenK u n) / (1 + landenK u n)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt h0.le]; field_simp [h1pk.ne']; ring
  rw [hsq, Real.sqrt_sq (div_pos h1mk h1pk).le]

lemma landenK'_one {u : ℝ} (hu : 0 < u) :
    landenK' u 1 = Real.exp (-2 * u) := by
  rw [landenK'_succ hu 0]
  change (1 - Real.tanh u) / (1 + Real.tanh u) = Real.exp (-2 * u)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hch : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
  field_simp [hch]
  rw [show -(u * 2) = -u - u by ring, Real.exp_sub, Real.exp_neg]
  field_simp [(Real.exp_pos u).ne']; ring

lemma landenK'_pos {u : ℝ} (hu : 0 < u) (n : ℕ) : 0 < landenK' u n := by
  obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu n
  unfold landenK'; exact Real.sqrt_pos.mpr (by nlinarith)

lemma landenK'_le_pow {u : ℝ} (hu : 0 < u) :
    ∀ n : ℕ, 1 ≤ n → landenK' u n ≤ (Real.exp (-2 * u)) ^ (2 ^ (n - 1))
  | 0, h => absurd h (by omega)
  | 1, _ => by rw [landenK'_one hu]; simp
  | n + 2, _ => by
      have ih := landenK'_le_pow hu (n + 1) (by omega)
      obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu (n + 1)
      have hrec : landenK' u (n + 2) ≤ (landenK' u (n + 1)) ^ 2 := by
        rw [landenK'_succ hu (n + 1)]
        unfold landenK'
        rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - (landenK u (n + 1)) ^ 2)]
        have h1pk : 0 < 1 + landenK u (n + 1) := by linarith
        rw [div_le_iff₀ h1pk]
        nlinarith [sq_nonneg (landenK u (n + 1))]
      have hnn := (landenK'_pos hu (n + 1)).le
      calc landenK' u (n + 2) ≤ (landenK' u (n + 1)) ^ 2 := hrec
        _ ≤ ((Real.exp (-2 * u)) ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ hnn ih 2
        _ = (Real.exp (-2 * u)) ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]

lemma landenK'_log_bound {u : ℝ} (hu : 0 < u) :
    ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ (-(n : ℤ)) * Real.log (4 / landenK' u n) ≤ u + Real.log 2
  | 0, h => absurd h (by omega)
  | 1, _ => by
      rw [landenK'_one hu]
      have h1 : 4 / Real.exp (-2 * u) = (2 : ℝ) ^ 2 * Real.exp (2 * u) := by
        rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, div_inv_eq_mul]; norm_num
      rw [h1, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
      norm_num; ring_nf; linarith
  | n + 2, _ => by
      have ih := landenK'_log_bound hu (n + 1) (by omega)
      obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu (n + 1)
      have hkp_pos := landenK'_pos hu (n + 1)
      have h1pk : 0 < 1 + landenK u (n + 1) := by linarith
      have hrel : 4 / landenK' u (n + 2) =
          (4 / landenK' u (n + 1)) ^ 2 * ((1 + landenK u (n + 1)) / 2) ^ 2 := by
        rw [landenK'_succ hu (n + 1)]
        unfold landenK'
        have hsq : Real.sqrt (1 - (landenK u (n + 1)) ^ 2) ^ 2 = 1 - (landenK u (n + 1)) ^ 2 :=
          Real.sq_sqrt (by nlinarith)
        field_simp [h1pk.ne', (show 1 - landenK u (n + 1) ≠ 0 by linarith),
          (Real.sqrt_pos.mpr (by nlinarith : 0 < 1 - (landenK u (n + 1)) ^ 2)).ne']
        rw [hsq]; ring
      have hle_sq : 4 / landenK' u (n + 2) ≤ (4 / landenK' u (n + 1)) ^ 2 := by
        rw [hrel]
        have hfrac : ((1 + landenK u (n + 1)) / 2) ^ 2 ≤ 1 := by
          have : (1 + landenK u (n + 1)) / 2 ≤ 1 := by linarith
          have : 0 ≤ (1 + landenK u (n + 1)) / 2 := by linarith
          nlinarith
        nlinarith [sq_nonneg (4 / landenK' u (n + 1))]
      have hlog_le : Real.log (4 / landenK' u (n + 2)) ≤ 2 * Real.log (4 / landenK' u (n + 1)) := by
        have h := Real.log_le_log (div_pos (by norm_num) (landenK'_pos hu (n + 2))) hle_sq
        rw [Real.log_pow] at h; simpa using h
      have hpow_step : (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
        rw [show (-((n + 1 : ℕ) : ℤ)) = (-((n + 2 : ℕ) : ℤ)) + 1 by omega, zpow_add₀ (by norm_num)]
        simp
      calc (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) * Real.log (4 / landenK' u (n + 2))
          ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) * (2 * Real.log (4 / landenK' u (n + 1))) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * Real.log (4 / landenK' u (n + 1)) := by
            rw [← mul_assoc, hpow_step]
        _ ≤ u + Real.log 2 := ih

lemma ellipK_ratio_iter {u : ℝ} (hu : 0 < u) :
    ∀ n : ℕ, ellipK (landenK u n) / ellipK' (landenK u n) =
      (2 : ℝ) ^ n * (ellipK (Real.tanh u) / ellipK' (Real.tanh u))
  | 0 => by simp [landenK]
  | n + 1 => by
      obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu n
      have hstep := (ellipK_ratio_landen_step h0 h1).2.2
      rw [show landenK u (n + 1) = 2 * Real.sqrt (landenK u n) / (1 + landenK u n) from rfl,
          hstep, ellipK_ratio_iter hu n, pow_succ']
      ring

/-- Elementary `ε`-slope upper bound on `K(k)` for `0 < k < 1` and `ε ∈ (0, 1/2)`:
    there exists `C > 0` independent of `k` such that
    `ellipK k ≤ (1 / (1 - ε)) * Real.log (4 / √(1 - k²)) + C`. -/
lemma ellipK_le_log_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C : ℝ, ∀ k : ℝ, 0 < k → k < 1 →
      ellipK k ≤ (1 / (1 - ε)) * Real.log (4 / Real.sqrt (1 - k ^ 2)) + C := by
  have hc_pos : 0 < 1 - ε := by linarith
  have hc_lt : 1 - ε < 1 := by linarith
  -- Choose δ ∈ (0, 1) such that cos δ ≥ 1 - ε and δ² / 6 ≤ ε (so sin θ ≥ (1 - ε) θ on [0, δ]).
  have hcos_cont : Filter.Tendsto (fun t : ℝ => Real.cos t) (nhds 0) (nhds 1) := by
    simpa using (Real.continuous_cos.tendsto 0)
  have hsin_slope : Filter.Tendsto (fun t : ℝ => Real.sin t / t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0))
    rw [Real.cos_zero] at h
    refine h.congr fun t => ?_
    simp [slope_def_field, div_eq_mul_inv]
  have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, 1 - ε < Real.sin t / t :=
    hsin_slope.eventually (Ioi_mem_nhds hc_lt)
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, 1 - ε < Real.cos t :=
    (hcos_cont.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hc_lt)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at h1 h2
  obtain ⟨δ₁, hδ₁, hS⟩ := h1
  obtain ⟨δ₂, hδ₂, hC⟩ := h2
  let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) 1
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin_on : ∀ θ ∈ Set.Icc (0 : ℝ) δ, (1 - ε) * θ ≤ Real.sin θ := by
    intro θ hθ
    by_cases h0 : θ = 0
    · simp [h0]
    · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      have hdist : dist θ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
        have : δ ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith [hθ.2]
      have hq := hS ⟨hdist, h0⟩
      exact ((lt_div_iff₀ hpos).mp hq).le
  have hcos_on : ∀ θ ∈ Set.Icc (0 : ℝ) δ, 1 - ε ≤ Real.cos θ := by
    intro θ hθ
    by_cases h0 : θ = 0
    · simp [h0]; linarith
    · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      have hdist : dist θ 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
        have : δ ≤ δ₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith [hθ.2]
      exact (hC ⟨hdist, h0⟩).le
  have hsin_δ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_gt_three])
  refine ⟨(Real.pi / 2) / Real.sin δ, fun k hk0 hk1 => ?_⟩
  set k' : ℝ := Real.sqrt (1 - k ^ 2)
  have hk'_pos : 0 < k' := Real.sqrt_pos.mpr (by nlinarith)
  have hk'_lt1 : k' < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith
  have hk'2 : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsym : ellipK k =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (Real.sin φ ^ 2 + k' ^ 2 * Real.cos φ ^ 2))⁻¹ := by
    unfold ellipK
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun θ : ℝ => (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹)
      (a := (0 : ℝ)) (b := Real.pi / 2) (Real.pi / 2)
    have hsimp : (∫ x in (0 : ℝ)..(Real.pi / 2),
        (Real.sqrt (1 - k ^ 2 * Real.sin (Real.pi / 2 - x) ^ 2))⁻¹) =
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          (Real.sqrt (Real.sin x ^ 2 + k' ^ 2 * Real.cos x ^ 2))⁻¹ := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [Real.sin_pi_div_two_sub, hk'2]
      have hsc := Real.sin_sq_add_cos_sq x
      congr 2; linarith
    rw [sub_self, sub_zero] at h
    exact h.symm.trans hsimp
  let g : ℝ → ℝ := fun φ => (Real.sqrt (Real.sin φ ^ 2 + k' ^ 2 * Real.cos φ ^ 2))⁻¹
  have hg_cont : Continuous g := by
    refine Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun φ => ?_
    exact (Real.sqrt_pos.mpr (by
      have hsc := Real.sin_sq_add_cos_sq φ
      have : min 1 (k' ^ 2) > 0 := lt_min one_pos (sq_pos_of_pos hk'_pos)
      nlinarith [sq_nonneg (Real.sin φ), sq_nonneg (Real.cos φ)])).ne'
  have hsplit : ellipK k = (∫ φ in (0 : ℝ)..δ, g φ) + (∫ φ in δ..(Real.pi / 2), g φ) := by
    rw [hsym]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 δ) (hg_cont.intervalIntegrable δ (Real.pi / 2))).symm
  have hpart1 : (∫ φ in (0 : ℝ)..δ, g φ) ≤ (1 / (1 - ε)) * Real.log (4 / k') := by
    have hmono : (∫ φ in (0 : ℝ)..δ, g φ) ≤
        (1 / (1 - ε)) * ∫ φ in (0 : ℝ)..δ, (Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hδ_pos.le (hg_cont.intervalIntegrable 0 δ)
        ((by
          have : Continuous (fun φ : ℝ => (1 / (1 - ε)) * (Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹) :=
            continuous_const.mul (Continuous.inv₀ (Continuous.sqrt (by fun_prop))
              fun φ => (Real.sqrt_pos.mpr (by positivity)).ne')
          exact this.intervalIntegrable 0 δ)) ?_
      intro φ hφ
      have hs := hsin_on φ hφ
      have hc := hcos_on φ hφ
      have hrad : (1 - ε) * Real.sqrt (φ ^ 2 + k' ^ 2) ≤
          Real.sqrt (Real.sin φ ^ 2 + k' ^ 2 * Real.cos φ ^ 2) := by
        rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
        apply Real.sqrt_le_sqrt
        have h1 : ((1 - ε) * φ) ^ 2 ≤ Real.sin φ ^ 2 :=
          pow_le_pow_left₀ (by nlinarith [hφ.1]) hs 2
        have h2 : (1 - ε) ^ 2 ≤ Real.cos φ ^ 2 := pow_le_pow_left₀ hc_pos.le hc 2
        nlinarith [sq_nonneg k']
      calc g φ ≤ ((1 - ε) * Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹ :=
            inv_anti₀ (mul_pos hc_pos (Real.sqrt_pos.mpr (by positivity))) hrad
        _ = (1 / (1 - ε)) * (Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹ := by rw [one_div, mul_inv]
    have harsinh : (∫ φ in (0 : ℝ)..δ, (Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹) =
        Real.arsinh (δ / k') := by
      have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) δ,
          HasDerivAt (fun t => Real.arsinh (t / k')) ((Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹) φ := by
        intro φ _
        have h1 := (Real.hasDerivAt_arsinh (φ / k')).comp φ ((hasDerivAt_id φ).div_const k')
        refine h1.congr_deriv ?_
        have hsq : 1 + (φ / k') ^ 2 = (φ ^ 2 + k' ^ 2) / k' ^ 2 := by field_simp [hk'_pos.ne']; ring
        rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hk'_pos.le]
        field_simp [hk'_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < φ ^ 2 + k' ^ 2)).ne']
      have hcont : Continuous (fun φ : ℝ => (Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹) :=
        Continuous.inv₀ (Continuous.sqrt (by fun_prop))
          fun φ => (Real.sqrt_pos.mpr (by positivity)).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 δ)
      simpa using hftc
    have harsinh_le : Real.arsinh (δ / k') ≤ Real.log (4 / k') := by
      rw [Real.arsinh]
      apply Real.log_le_log (by positivity)
      have hrt : Real.sqrt (1 + (δ / k') ^ 2) ≤ 3 / k' := by
        rw [Real.sqrt_le_left (by positivity)]
        have h1 : 1 ≤ 1 / k' ^ 2 := (one_le_div (sq_pos_of_pos hk'_pos)).mpr (by nlinarith)
        have h2 : (δ / k') ^ 2 ≤ 1 / k' ^ 2 := by
          rw [div_pow]; apply div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
        have h3 : (3 / k') ^ 2 = 9 / k' ^ 2 := by rw [div_pow]; norm_num
        rw [h3]
        calc 1 + (δ / k') ^ 2 ≤ 1 / k' ^ 2 + 1 / k' ^ 2 := add_le_add h1 h2
          _ = 2 / k' ^ 2 := by ring
          _ ≤ 9 / k' ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      have hδk : δ / k' ≤ 1 / k' := div_le_div_of_nonneg_right hδ_le1 hk'_pos.le
      calc δ / k' + Real.sqrt (1 + (δ / k') ^ 2) ≤ 1 / k' + 3 / k' := add_le_add hδk hrt
        _ = 4 / k' := by ring
    calc (∫ φ in (0 : ℝ)..δ, g φ)
        ≤ (1 / (1 - ε)) * Real.arsinh (δ / k') := by rwa [← harsinh]
      _ ≤ (1 / (1 - ε)) * Real.log (4 / k') :=
          mul_le_mul_of_nonneg_left harsinh_le (by positivity)
  have hpart2 : (∫ φ in δ..(Real.pi / 2), g φ) ≤ (Real.pi / 2) / Real.sin δ := by
    calc (∫ φ in δ..(Real.pi / 2), g φ)
        ≤ ∫ _φ in δ..(Real.pi / 2), (Real.sin δ)⁻¹ := by
            refine intervalIntegral.integral_mono_on hδ_lt_pi2.le
              (hg_cont.intervalIntegrable δ (Real.pi / 2)) intervalIntegrable_const fun φ hφ => ?_
            have hsin_le : Real.sin δ ≤ Real.sin φ :=
              Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ.2 hφ.1
            exact inv_anti₀ hsin_δ (by
              calc Real.sin δ = Real.sqrt (Real.sin δ ^ 2) := (Real.sqrt_sq hsin_δ.le).symm
                _ ≤ Real.sqrt (Real.sin φ ^ 2 + k' ^ 2 * Real.cos φ ^ 2) :=
                    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k', sq_nonneg (Real.cos φ)]))
      _ = (Real.pi / 2 - δ) / Real.sin δ := by simp [div_eq_mul_inv]
      _ ≤ (Real.pi / 2) / Real.sin δ := div_le_div_of_nonneg_right (by linarith) hsin_δ.le
  linarith [hsplit, hpart1, hpart2]

/-- **Unconditional sharp elliptic-integral ratio inequality (`v8`)**:
    for ALL `u > 0`, `K(tanh u) / K'(tanh u) ≤ (2 / π) * (u + log 2)`! -/
theorem ellipK_ratio_tanh_le {u : ℝ} (hu : 0 < u) :
    ellipK (Real.tanh u) / ellipK' (Real.tanh u) ≤ (2 / Real.pi) * (u + Real.log 2) := by
  have hkey : (Real.pi / 2) * (ellipK (Real.tanh u) / ellipK' (Real.tanh u)) ≤ u + Real.log 2 := by
    by_contra hlt
    push Not at hlt
    set LHS : ℝ := (Real.pi / 2) * (ellipK (Real.tanh u) / ellipK' (Real.tanh u))
    set U : ℝ := u + Real.log 2
    have hUpos : 0 < U := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    let ε : ℝ := min (1 / 4) ((LHS - U) / (2 * LHS))
    have hLHS_pos : 0 < LHS := by linarith
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hgap : (1 / (1 - ε)) * U < LHS := by
      have hc : 0 < 1 - ε := by linarith
      rw [one_div, inv_mul_lt_iff₀ hc]
      have hεle : ε ≤ (LHS - U) / (2 * LHS) := min_le_right _ _
      have hεL : ε * LHS ≤ (LHS - U) / 2 := by
        have := mul_le_mul_of_nonneg_right hεle hLHS_pos.le
        have hsimp : (LHS - U) / (2 * LHS) * LHS = (LHS - U) / 2 := by
          field_simp [hLHS_pos.ne']
        linarith
      linarith
    obtain ⟨C, hC⟩ := ellipK_le_log_eps hε0 hε1
    have hbound : ∀ n : ℕ, 1 ≤ n →
        LHS ≤ (1 / (1 - ε)) * U + (2 : ℝ) ^ (-(n : ℤ)) * max C 0 := by
      intro n hn
      obtain ⟨hk0, hk1⟩ := landenK_mem_Ioo hu n
      have hiter := ellipK_ratio_iter hu n
      have hK_le := hC (landenK u n) hk0 hk1
      have hK'_ge := pi_div_two_le_ellipK' hk0 hk1
      have hK'_pos : 0 < ellipK' (landenK u n) := lt_of_lt_of_le (by linarith [Real.pi_pos]) hK'_ge
      have hK_nn : 0 ≤ ellipK (landenK u n) := by
        unfold ellipK
        exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => by positivity
      have hdiv_le : (Real.pi / 2) * (ellipK (landenK u n) / ellipK' (landenK u n)) ≤
          ellipK (landenK u n) := by
        have h1 : ellipK (landenK u n) / ellipK' (landenK u n) ≤
            ellipK (landenK u n) / (Real.pi / 2) :=
          div_le_div_of_nonneg_left hK_nn (by linarith [Real.pi_pos]) hK'_ge
        have hmul := mul_le_mul_of_nonneg_left h1 (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2)
        have hcancel : (Real.pi / 2) * (ellipK (landenK u n) / (Real.pi / 2)) =
            ellipK (landenK u n) := mul_div_cancel₀ _ (by linarith [Real.pi_pos])
        linarith
      have hLHS_eq : LHS = (2 : ℝ) ^ (-(n : ℤ)) *
          ((Real.pi / 2) * (ellipK (landenK u n) / ellipK' (landenK u n))) := by
        rw [hiter]
        have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n (by norm_num))]
        dsimp only [LHS]
        calc (Real.pi / 2) * (ellipK (Real.tanh u) / ellipK' (Real.tanh u))
            = 1 * ((Real.pi / 2) * (ellipK (Real.tanh u) / ellipK' (Real.tanh u))) := by ring
          _ = ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n) *
                ((Real.pi / 2) * (ellipK (Real.tanh u) / ellipK' (Real.tanh u))) := by rw [hpow]
          _ = _ := by ring
      have hlog_le := landenK'_log_bound hu n hn
      rw [hLHS_eq]
      calc (2 : ℝ) ^ (-(n : ℤ)) *
            ((Real.pi / 2) * (ellipK (landenK u n) / ellipK' (landenK u n)))
          ≤ (2 : ℝ) ^ (-(n : ℤ)) * ellipK (landenK u n) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ((1 / (1 - ε)) * Real.log (4 / landenK' u n) + max C 0) :=
            mul_le_mul_of_nonneg_left
              (by change ellipK (landenK u n) ≤ (1 / (1 - ε)) * Real.log (4 / landenK' u n) + C at hK_le
                  linarith [le_max_left C 0]) (by positivity)
        _ = (1 / (1 - ε)) * ((2 : ℝ) ^ (-(n : ℤ)) * Real.log (4 / landenK' u n)) +
              (2 : ℝ) ^ (-(n : ℤ)) * max C 0 := by ring
        _ ≤ (1 / (1 - ε)) * U + (2 : ℝ) ^ (-(n : ℤ)) * max C 0 := by
            linarith [mul_le_mul_of_nonneg_left hlog_le (div_nonneg zero_le_one (by linarith : 0 ≤ 1 - ε))]
    have hdiff_pos : 0 < LHS - (1 / (1 - ε)) * U := by linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hdiff_pos (by linarith [le_max_right C 0] : 0 < max C 0 + 1))
      (by norm_num : (2⁻¹ : ℝ) < 1)
    have hb := hbound (N + 1) (by omega)
    have hpow_le : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) ≤ (2⁻¹ : ℝ) ^ N := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hterm : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) * max C 0 < LHS - (1 / (1 - ε)) * U := by
      have h1 : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) * max C 0 ≤ (2⁻¹ : ℝ) ^ N * (max C 0 + 1) :=
        mul_le_mul hpow_le (by linarith [le_max_right C 0]) (le_max_right C 0) (by positivity)
      have h2 : (2⁻¹ : ℝ) ^ N * (max C 0 + 1) < LHS - (1 / (1 - ε)) * U :=
        (lt_div_iff₀ (by linarith [le_max_right C 0])).mp hN
      linarith
    linarith
  have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ 2 / Real.pi)
  have hcancel : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

/-! ## 1b. Positivity, lower bounds, and strict monotonicity of `K` and `K'` -/

lemma ellipK_integrand_continuousOn {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ContinuousOn (fun φ : ℝ => (Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2))⁻¹)
      (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  refine ContinuousOn.inv₀ (Continuous.sqrt (by fun_prop)).continuousOn fun φ _ => ?_
  have hsin : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hmul : k ^ 2 * Real.sin φ ^ 2 ≤ k ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hsin (sq_nonneg k)
  have hpos : 0 < 1 - k ^ 2 * Real.sin φ ^ 2 := by linarith
  exact (Real.sqrt_pos.mpr hpos).ne'

/-- Elementary lower bound `π / 2 ≤ K(k)` for `|k| < 1`. -/
theorem pi_div_two_le_ellipK {k : ℝ} (hk : |k| < 1) : Real.pi / 2 ≤ ellipK k := by
  have hk0 : 0 ≤ k ^ 2 := sq_nonneg k
  have hk2 : k ^ 2 < 1 := by
    have := (abs_lt.mp hk).2
    have h := (abs_lt.mp hk).1
    nlinarith
  have hcont : Continuous (fun φ : ℝ => (Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2))⁻¹) := by
    refine Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun φ => ?_
    have hsin : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
    have hmul : k ^ 2 * Real.sin φ ^ 2 ≤ k ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hsin hk0
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hmono : ∀ φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (1 : ℝ) ≤ (Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2))⁻¹ := by
    intro φ _
    have hsin : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
    have hmul : k ^ 2 * Real.sin φ ^ 2 ≤ k ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hsin hk0
    have hnn : 0 ≤ k ^ 2 * Real.sin φ ^ 2 := mul_nonneg hk0 (sq_nonneg _)
    have hle : 1 - k ^ 2 * Real.sin φ ^ 2 ≤ 1 := by linarith
    have hpos : 0 < 1 - k ^ 2 * Real.sin φ ^ 2 := by linarith
    exact (one_le_inv₀ (Real.sqrt_pos.mpr hpos)).mpr (Real.sqrt_le_one.mpr hle)
  have h := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ : ℝ => (1 : ℝ))
      (g := fun φ : ℝ => (Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2))⁻¹)
      (by linarith [Real.pi_pos]) intervalIntegrable_const
      (hcont.intervalIntegrable 0 (Real.pi / 2)) hmono
  have hconst : (∫ _φ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ)) = Real.pi / 2 := by
    rw [intervalIntegral.integral_const]; simp
  rw [hconst] at h
  simpa [ellipK] using h

/-- Positivity of `K(k)` on `[0, 1)`. -/
theorem ellipK_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) : 0 < ellipK k := by
  have hk : |k| < 1 := abs_lt.mpr ⟨by linarith, hk1⟩
  exact lt_of_lt_of_le (by linarith [Real.pi_pos]) (pi_div_two_le_ellipK hk)

/-- Positivity of `K'(k)` on `(0, 1)`. -/
theorem ellipK'_pos {k : ℝ} (hk0 : 0 < k) (_hk1 : k < 1) : 0 < ellipK' k := by
  unfold ellipK'
  refine ellipK_pos (Real.sqrt_nonneg _) ?_
  rw [Real.sqrt_lt' one_pos]
  nlinarith

/-- Strict monotonicity of `K` on `[0, 1)`. -/
theorem ellipK_strictMonoOn : StrictMonoOn ellipK (Set.Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha.1
  have ha1 : a < 1 := ha.2
  have hb0 : 0 ≤ b := by linarith [ha.1, hab]
  have hb1 : b < 1 := hb.2
  unfold ellipK
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith [Real.pi_pos]) (ellipK_integrand_continuousOn ha0 ha1)
    (ellipK_integrand_continuousOn hb0 hb1) ?_ ?_
  · intro φ _
    have hsin : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
    have hsin0 : 0 ≤ Real.sin φ ^ 2 := sq_nonneg _
    have ha2_le : a ^ 2 ≤ b ^ 2 := by nlinarith
    have hle : 1 - b ^ 2 * Real.sin φ ^ 2 ≤ 1 - a ^ 2 * Real.sin φ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right ha2_le hsin0]
    have hpos : 0 < 1 - b ^ 2 * Real.sin φ ^ 2 := by
      have hb2 : b ^ 2 < 1 := by nlinarith
      have hmul : b ^ 2 * Real.sin φ ^ 2 ≤ b ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hsin (sq_nonneg b)
      linarith
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hle)
  · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    have hsin : Real.sin (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
      rw [Real.sin_pi_div_four, div_pow]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [h2]; norm_num
    have hab2 : a ^ 2 < b ^ 2 := by nlinarith
    have hposB : 0 < 1 - b ^ 2 * Real.sin (Real.pi / 4) ^ 2 := by
      have hb2 : b ^ 2 < 1 := by nlinarith
      rw [hsin]; nlinarith
    have hposA : 0 < 1 - a ^ 2 * Real.sin (Real.pi / 4) ^ 2 := by
      have ha2 : a ^ 2 < 1 := by nlinarith
      rw [hsin]; nlinarith
    have hlt : 1 - b ^ 2 * Real.sin (Real.pi / 4) ^ 2 <
        1 - a ^ 2 * Real.sin (Real.pi / 4) ^ 2 := by
      rw [hsin]; nlinarith
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr hposB) (Real.sqrt_lt_sqrt hposB.le hlt)

/-- Strict antitonicity of `K'` on `(0, 1)`. -/
theorem ellipK'_strictAntiOn : StrictAntiOn ellipK' (Set.Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  have ha1 : a < 1 := ha.2
  have hb1 : b < 1 := hb.2
  have hb2_lt : b ^ 2 < 1 := by
    have hpos := mul_pos hb.1 (sub_pos.mpr hb1)
    nlinarith
  have ha2_lt : a ^ 2 < 1 := by
    have hpos := mul_pos ha.1 (sub_pos.mpr ha1)
    nlinarith
  have hab2 : a ^ 2 < b ^ 2 := by
    have h1 : 0 < b - a := sub_pos.mpr hab
    have hp1 := mul_pos ha.1 h1
    have hp2 := mul_pos hb.1 h1
    nlinarith
  have hsq : Real.sqrt (1 - b ^ 2) < Real.sqrt (1 - a ^ 2) := by
    refine Real.sqrt_lt_sqrt (by linarith) ?_
    linarith
  have hmem_b : Real.sqrt (1 - b ^ 2) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sqrt_lt' one_pos]
    norm_num
    exact sq_pos_of_pos hb.1
  have hmem_a : Real.sqrt (1 - a ^ 2) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sqrt_lt' one_pos]
    norm_num
    exact sq_pos_of_pos ha.1
  unfold ellipK'
  exact ellipK_strictMonoOn hmem_b hmem_a hsq

/-- Strict antitonicity of the ratio `K'(k) / K(k)` on `(0, 1)`. -/
theorem ellipK'_div_ellipK_strictAntiOn :
    StrictAntiOn (fun k : ℝ => ellipK' k / ellipK k) (Set.Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hKa : 0 < ellipK a := ellipK_pos ha.1.le ha.2
  have hKb : 0 < ellipK b := ellipK_pos hb.1.le hb.2
  have hK'a : 0 < ellipK' a := ellipK'_pos ha.1 ha.2
  have hK'b : 0 < ellipK' b := ellipK'_pos hb.1 hb.2
  have hK_lt : ellipK a < ellipK b :=
    ellipK_strictMonoOn ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab
  have hK'_gt : ellipK' b < ellipK' a := ellipK'_strictAntiOn ha hb hab
  rw [div_lt_div_iff₀ hKb hKa]
  have h1 : ellipK' b * ellipK a < ellipK' a * ellipK a :=
    mul_lt_mul_of_pos_right hK'_gt hKa
  have h2 : ellipK' a * ellipK a < ellipK' a * ellipK b :=
    mul_lt_mul_of_pos_left hK_lt hK'a
  linarith


/-! ## 2. Jacobi theta functions via bilateral `ℤ`-series -/

/-- First Jacobi theta function `θ₁(z, q) = -i ∑_{n∈ℤ} (-1)ⁿ q^{(n+1/2)²} e^{(2n+1)iz}`. -/
noncomputable def theta1 (z : ℂ) (q : ℝ) : ℂ :=
  -Complex.I * ∑' n : ℤ,
    ((-1 : ℂ) ^ n) * ((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)

/-- Second Jacobi theta function `θ₂(z, q) = ∑_{n∈ℤ} q^{(n+1/2)²} e^{(2n+1)iz}`. -/
noncomputable def theta2 (z : ℂ) (q : ℝ) : ℂ :=
  ∑' n : ℤ,
    ((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)

/-- Third Jacobi theta function `θ₃(z, q) = ∑_{n∈ℤ} q^{n²} e^{2inz}`. -/
noncomputable def theta3 (z : ℂ) (q : ℝ) : ℂ :=
  ∑' n : ℤ,
    ((q ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)

/-- Fourth Jacobi theta function `θ₄(z, q) = ∑_{n∈ℤ} (-1)ⁿ q^{n²} e^{2inz}`. -/
noncomputable def theta4 (z : ℂ) (q : ℝ) : ℂ :=
  ∑' n : ℤ,
    ((-1 : ℂ) ^ n) * ((q ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)

private lemma rpow_eq_exp_neg_log {q : ℝ} (hq : 0 < q) (x : ℝ) :
    q ^ x = Real.exp (-(-Real.log q) * x) := by
  rw [Real.rpow_def_of_pos hq]
  congr 1
  ring

lemma theta3_eq_exp_tsum {q : ℝ} (hq : 0 < q) (z : ℂ) :
    theta3 z q = ∑' n : ℤ,
      ((Real.exp (-(-Real.log q) * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * z) := by
  unfold theta3
  refine tsum_congr fun n => ?_
  rw [rpow_eq_exp_neg_log hq]

lemma theta4_eq_exp_tsum {q : ℝ} (hq : 0 < q) (z : ℂ) :
    theta4 z q = ∑' n : ℤ,
      ((-1 : ℂ) ^ n) * ((Real.exp (-(-Real.log q) * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * z) := by
  unfold theta4
  refine tsum_congr fun n => ?_
  rw [rpow_eq_exp_neg_log hq]

lemma theta2_eq_exp_tsum {q : ℝ} (hq : 0 < q) (z : ℂ) :
    theta2 z q = ∑' n : ℤ,
      ((Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) := by
  unfold theta2
  refine tsum_congr fun n => ?_
  rw [rpow_eq_exp_neg_log hq]

lemma theta1_eq_exp_tsum {q : ℝ} (hq : 0 < q) (z : ℂ) :
    theta1 z q = ∑' n : ℤ,
      ((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) := by
  unfold theta1
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [rpow_eq_exp_neg_log hq]
  ring

/-! ### Summability of quadratic-exponential majorants on `ℤ` -/

private lemma summable_exp_neg_sq_int {d : ℝ} (hd : 0 < d) :
    Summable (fun n : ℤ => Real.exp (-d * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-d * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-d))) :=
      Real.summable_exp_nat_mul_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
    apply Real.exp_le_exp.mpr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
  let f : ℤ → ℝ := fun n => Real.exp (-d * (n : ℝ) ^ 2)
  have hf_nat : Summable (fun n : ℕ => f n) := by
    simpa [f] using hnat
  have hf_neg : Summable (fun n : ℕ => f (-(n + 1))) := by
    have hshift : Summable (fun n : ℕ => Real.exp (-d * (((n + 1 : ℕ) : ℝ) ^ 2))) :=
      (summable_nat_add_iff 1).mpr hnat
    refine hshift.congr fun n => ?_
    simp only [f]
    push_cast
    ring_nf
  simpa [f] using Summable.of_nat_of_neg_add_one hf_nat hf_neg

private lemma summable_exp_quad_int {c B : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2 + B * |(n : ℝ)|)) := by
  have hd : 0 < c / 2 := by positivity
  let D : ℝ := max 0 ((B ^ 2) / (2 * c))
  have hD : 0 ≤ D := le_max_left _ _
  have hle : ∀ n : ℤ,
      Real.exp (-c * (n : ℝ) ^ 2 + B * |(n : ℝ)|) ≤
        Real.exp D * Real.exp (-(c / 2) * (n : ℝ) ^ 2) := by
    intro n
    set r : ℝ := |(n : ℝ)|
    have hr : 0 ≤ r := abs_nonneg _
    have hsq : (n : ℝ) ^ 2 = r ^ 2 := by simp [r, sq_abs]
    rw [hsq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcomp : B * r - (c / 2) * r ^ 2 ≤ D := by
      have h1 : B * r - (c / 2) * r ^ 2 =
          -(c / 2) * (r - B / c) ^ 2 + B ^ 2 / (2 * c) := by
        field_simp [hc.ne']
        ring
      rw [h1]
      have h2 : -(c / 2) * (r - B / c) ^ 2 ≤ 0 := by
        have : 0 ≤ (c / 2) * (r - B / c) ^ 2 := mul_nonneg hd.le (sq_nonneg _)
        linarith
      exact le_trans (by linarith : -(c / 2) * (r - B / c) ^ 2 + B ^ 2 / (2 * c) ≤ B ^ 2 / (2 * c))
        (le_max_right _ _)
    have : -c * r ^ 2 + B * r = -(c / 2) * r ^ 2 + (B * r - (c / 2) * r ^ 2) := by ring
    rw [this]
    linarith
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle
    (by simpa using (summable_exp_neg_sq_int hd).mul_left (Real.exp D))

private lemma summable_exp_quad_shift_int {c B : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * ((n : ℝ) + 1 / 2) ^ 2 + B * |(n : ℝ)|)) := by
  have hd : 0 < c / 4 := by positivity
  let D : ℝ := max 0 (((B + c) ^ 2) / (3 * c))
  have hD : 0 ≤ D := le_max_left _ _
  have hle : ∀ n : ℤ,
      Real.exp (-c * ((n : ℝ) + 1 / 2) ^ 2 + B * |(n : ℝ)|) ≤
        Real.exp D * Real.exp (-(c / 4) * (n : ℝ) ^ 2) := by
    intro n
    set r : ℝ := |(n : ℝ)|
    have hr : 0 ≤ r := abs_nonneg _
    have hsq : (n : ℝ) ^ 2 = r ^ 2 := by simp [r, sq_abs]
    have hnm : -r ≤ (n : ℝ) := neg_abs_le _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hexpand : ((n : ℝ) + 1 / 2) ^ 2 = (n : ℝ) ^ 2 + (n : ℝ) + 1 / 4 := by ring
    have hcomp : (B + c) * r - (3 * c / 4) * r ^ 2 ≤ D := by
      have h1 : (B + c) * r - (3 * c / 4) * r ^ 2 =
          -(3 * c / 4) * (r - 2 * (B + c) / (3 * c)) ^ 2 + (B + c) ^ 2 / (3 * c) := by
        field_simp [hc.ne']
        ring
      rw [h1]
      have h2 : -(3 * c / 4) * (r - 2 * (B + c) / (3 * c)) ^ 2 ≤ 0 := by
        have : 0 ≤ (3 * c / 4) * (r - 2 * (B + c) / (3 * c)) ^ 2 := by positivity
        linarith
      exact le_trans (by linarith : -(3 * c / 4) * (r - 2 * (B + c) / (3 * c)) ^ 2 +
          (B + c) ^ 2 / (3 * c) ≤ (B + c) ^ 2 / (3 * c)) (le_max_right _ _)
    have hrewrite : -c * ((n : ℝ) + 1 / 2) ^ 2 + B * r =
        -c * r ^ 2 - c * (n : ℝ) - c / 4 + B * r := by
      rw [hexpand, hsq]
      ring
    have hle2 : -c * r ^ 2 - c * (n : ℝ) - c / 4 + B * r ≤
        -c * r ^ 2 + c * r - c / 4 + B * r := by
      nlinarith [hnm, hc]
    have hmid : -c * r ^ 2 + c * r - c / 4 + B * r =
        -(c / 4) * r ^ 2 + ((B + c) * r - (3 * c / 4) * r ^ 2) - c / 4 := by ring
    rw [hrewrite]
    calc -c * r ^ 2 - c * (n : ℝ) - c / 4 + B * r
        ≤ -c * r ^ 2 + c * r - c / 4 + B * r := hle2
      _ = -(c / 4) * r ^ 2 + ((B + c) * r - (3 * c / 4) * r ^ 2) - c / 4 := hmid
      _ ≤ -(c / 4) * r ^ 2 + D - c / 4 := by linarith [hcomp]
      _ ≤ -(c / 4) * r ^ 2 + D := by linarith [div_pos hc (by norm_num : (0 : ℝ) < 4)]
      _ = D + -(c / 4) * (n : ℝ) ^ 2 := by rw [hsq]; ring
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle
    (by simpa using (summable_exp_neg_sq_int hd).mul_left (Real.exp D))

/-! ### Differentiability of the theta series -/

private lemma differentiable_tsum_exp_linear {a b : ℤ → ℂ}
    (h : ∀ R : ℝ, 0 < R → ∃ u : ℤ → ℝ, Summable u ∧
      ∀ n : ℤ, ∀ w : ℂ, |w.im| < R → ‖a n * Complex.exp (b n * w)‖ ≤ u n) :
    Differentiable ℂ (fun z : ℂ => ∑' n : ℤ, a n * Complex.exp (b n * z)) := by
  intro z0
  let R : ℝ := |z0.im| + 1
  have hR : 0 < R := by positivity
  obtain ⟨u, hu, hb⟩ := h R hR
  let U : Set ℂ := {w : ℂ | |w.im| < R}
  have hUopen : IsOpen U :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hz0 : z0 ∈ U := by
    change |z0.im| < |z0.im| + 1
    linarith [le_abs_self z0.im]
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℤ, a n * Complex.exp (b n * w)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := u) hu ?_ hUopen ?_
    · intro n
      have hf : Differentiable ℂ (fun w : ℂ => a n * Complex.exp (b n * w)) := by
        refine (differentiable_const (a n)).mul ?_
        exact Complex.differentiable_exp.comp ((differentiable_const (b n)).mul differentiable_id)
      exact hf.differentiableOn
    · intro n w hw
      exact hb n w hw
  exact hdiff.differentiableAt (hUopen.mem_nhds hz0)

private lemma norm_theta3_exp_term {q : ℝ} (_hq : 0 < q) (n : ℤ) (w : ℂ) :
    ‖((Real.exp (-(-Real.log q) * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) * Complex.I) * w)‖ =
      Real.exp (-(-Real.log q) * (n : ℝ) ^ 2 - 2 * (n : ℝ) * w.im) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp]
  have hre : ((2 * (n : ℂ) * Complex.I) * w).re = -(2 * (n : ℝ) * w.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, ← Real.exp_add]
  congr 1

private lemma norm_theta2_exp_term {q : ℝ} (_hq : 0 < q) (n : ℤ) (w : ℂ) :
    ‖((Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * w)‖ =
      Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ 2 - (2 * (n : ℝ) + 1) * w.im) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp]
  have hre : (((2 * (n : ℂ) + 1) * Complex.I) * w).re = -((2 * (n : ℝ) + 1) * w.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, ← Real.exp_add]
  congr 1

private lemma norm_theta4_exp_term {q : ℝ} (hq : 0 < q) (n : ℤ) (w : ℂ) :
    ‖((-1 : ℂ) ^ n) * ((Real.exp (-(-Real.log q) * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) * Complex.I) * w)‖ =
      Real.exp (-(-Real.log q) * (n : ℝ) ^ 2 - 2 * (n : ℝ) * w.im) := by
  have hneg : ‖(-1 : ℂ) ^ n‖ = 1 := by rw [norm_zpow]; norm_num
  rw [show ((-1 : ℂ) ^ n) * ((Real.exp (-(-Real.log q) * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) * Complex.I) * w) =
      ((-1 : ℂ) ^ n) * (((Real.exp (-(-Real.log q) * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) * Complex.I) * w)) by ring]
  rw [norm_mul, hneg, one_mul, norm_theta3_exp_term hq]

private lemma norm_theta1_exp_term {q : ℝ} (_hq : 0 < q) (n : ℤ) (w : ℂ) :
    ‖((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * w)‖ =
      Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ 2 - (2 * (n : ℝ) + 1) * w.im) := by
  have hneg : ‖(-1 : ℂ) ^ n‖ = 1 := by rw [norm_zpow]; norm_num
  have hcoef : ‖((-Complex.I) * ((-1 : ℂ) ^ n) *
        ((Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ))‖ =
      Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ 2) := by
    calc ‖((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ))‖
        = ‖-Complex.I‖ * ‖(-1 : ℂ) ^ n‖ *
            ‖((Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)‖ := by
              rw [norm_mul, norm_mul]
      _ = 1 * 1 * Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ 2) := by
              rw [norm_neg, Complex.norm_I, hneg, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le]
      _ = Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ 2) := by ring
  rw [norm_mul, hcoef, Complex.norm_exp]
  have hre : (((2 * (n : ℂ) + 1) * Complex.I) * w).re = -((2 * (n : ℝ) + 1) * w.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, ← Real.exp_add]
  congr 1

lemma theta3_differentiable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Differentiable ℂ (theta3 · q) := by
  have hc : 0 < -Real.log q := by
    have h := Real.log_neg hq0 hq1
    linarith
  have hrew : (theta3 · q) = fun z : ℂ => ∑' n : ℤ,
      ((Real.exp (-(-Real.log q) * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) * Complex.I) * z) := by
    funext z; exact theta3_eq_exp_tsum hq0 z
  rw [hrew]
  refine differentiable_tsum_exp_linear ?_
  intro R hR
  refine ⟨fun n : ℤ => Real.exp (-(-Real.log q) * (n : ℝ) ^ 2 + (2 * R) * |(n : ℝ)|),
    summable_exp_quad_int hc, ?_⟩
  intro n w hw
  rw [norm_theta3_exp_term hq0]
  apply Real.exp_le_exp.mpr
  have hwle : |w.im| ≤ R := le_of_lt hw
  have habs : |((n : ℝ) * w.im)| ≤ |(n : ℝ)| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hwle (abs_nonneg _)
  have hle : -((n : ℝ) * w.im) ≤ |(n : ℝ)| * R :=
    le_trans (neg_le_abs _) habs
  nlinarith

lemma theta4_differentiable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Differentiable ℂ (theta4 · q) := by
  have hc : 0 < -Real.log q := by
    have h := Real.log_neg hq0 hq1
    linarith
  have hrew : (theta4 · q) = fun z : ℂ => ∑' n : ℤ,
      ((-1 : ℂ) ^ n) * ((Real.exp (-(-Real.log q) * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) * Complex.I) * z) := by
    funext z; exact theta4_eq_exp_tsum hq0 z
  rw [hrew]
  refine differentiable_tsum_exp_linear ?_
  intro R hR
  refine ⟨fun n : ℤ => Real.exp (-(-Real.log q) * (n : ℝ) ^ 2 + (2 * R) * |(n : ℝ)|),
    summable_exp_quad_int hc, ?_⟩
  intro n w hw
  rw [norm_theta4_exp_term hq0]
  apply Real.exp_le_exp.mpr
  have hwle : |w.im| ≤ R := le_of_lt hw
  have habs : |((n : ℝ) * w.im)| ≤ |(n : ℝ)| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hwle (abs_nonneg _)
  have hle : -((n : ℝ) * w.im) ≤ |(n : ℝ)| * R :=
    le_trans (neg_le_abs _) habs
  nlinarith

lemma theta2_differentiable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Differentiable ℂ (theta2 · q) := by
  have hc : 0 < -Real.log q := by
    have h := Real.log_neg hq0 hq1
    linarith
  have hrew : (theta2 · q) = fun z : ℂ => ∑' n : ℤ,
      ((Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (((2 * (n : ℂ) + 1) * Complex.I) * z) := by
    funext z; exact theta2_eq_exp_tsum hq0 z
  rw [hrew]
  refine differentiable_tsum_exp_linear ?_
  intro R hR
  refine ⟨fun n : ℤ => Real.exp R *
      Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ 2 + (2 * R) * |(n : ℝ)|),
    (summable_exp_quad_shift_int hc).mul_left (Real.exp R), ?_⟩
  intro n w hw
  dsimp only
  rw [norm_theta2_exp_term hq0]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hwle : |w.im| ≤ R := le_of_lt hw
  have hlin : |(2 * (n : ℝ) + 1)| ≤ 2 * |(n : ℝ)| + 1 := by
    calc |(2 * (n : ℝ) + 1)| ≤ |2 * (n : ℝ)| + |1| := abs_add_le _ _
      _ = 2 * |(n : ℝ)| + 1 := by rw [abs_mul]; norm_num
  have habs : |((2 * (n : ℝ) + 1) * w.im)| ≤ (2 * |(n : ℝ)| + 1) * R := by
    rw [abs_mul]
    exact mul_le_mul hlin hwle (abs_nonneg _) (by positivity)
  have hle : -((2 * (n : ℝ) + 1) * w.im) ≤ (2 * |(n : ℝ)| + 1) * R :=
    le_trans (neg_le_abs _) habs
  nlinarith [hle]

lemma theta1_differentiable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Differentiable ℂ (theta1 · q) := by
  have hc : 0 < -Real.log q := by
    have h := Real.log_neg hq0 hq1
    linarith
  have hrew : (theta1 · q) = fun z : ℂ => ∑' n : ℤ,
      ((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp (((2 * (n : ℂ) + 1) * Complex.I) * z) := by
    funext z; exact theta1_eq_exp_tsum hq0 z
  rw [hrew]
  refine differentiable_tsum_exp_linear ?_
  intro R hR
  refine ⟨fun n : ℤ => Real.exp R *
      Real.exp (-(-Real.log q) * ((n : ℝ) + 1 / 2) ^ 2 + (2 * R) * |(n : ℝ)|),
    (summable_exp_quad_shift_int hc).mul_left (Real.exp R), ?_⟩
  intro n w hw
  dsimp only
  rw [norm_theta1_exp_term hq0]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hwle : |w.im| ≤ R := le_of_lt hw
  have hlin : |(2 * (n : ℝ) + 1)| ≤ 2 * |(n : ℝ)| + 1 := by
    calc |(2 * (n : ℝ) + 1)| ≤ |2 * (n : ℝ)| + |1| := abs_add_le _ _
      _ = 2 * |(n : ℝ)| + 1 := by rw [abs_mul]; norm_num
  have habs : |((2 * (n : ℝ) + 1) * w.im)| ≤ (2 * |(n : ℝ)| + 1) * R := by
    rw [abs_mul]
    exact mul_le_mul hlin hwle (abs_nonneg _) (by positivity)
  have hle : -((2 * (n : ℝ) + 1) * w.im) ≤ (2 * |(n : ℝ)| + 1) * R :=
    le_trans (neg_le_abs _) habs
  nlinarith [hle]



/-! ## 2b. Bernstein ellipse, Jacobi triple product and Jacobi `sn` -/

/-- Semimajor axis of the Bernstein ellipse `E_ρ`. -/
def ellipseA (ρ : ℝ) : ℝ := (ρ + ρ⁻¹) / 2

/-- Semiminor axis of the Bernstein ellipse `E_ρ`. -/
def ellipseB (ρ : ℝ) : ℝ := (ρ - ρ⁻¹) / 2

/-- Parametrization of the Bernstein ellipse `E_ρ`. -/
def bernsteinParam (ρ θ : ℝ) : ℂ :=
  ((ellipseA ρ * Real.cos θ : ℝ) : ℂ) + ((ellipseB ρ * Real.sin θ : ℝ) : ℂ) * Complex.I

/-- The Bernstein ellipse `E_ρ`. -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ := Set.range (bernsteinParam ρ)

/-- Open Bernstein-ellipse interior. -/
def bernsteinInterior (ρ : ℝ) : Set ℂ :=
  {z : ℂ | 0 < ellipseB ρ ∧ (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 < 1}

section JacobiTripleProductPorted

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

end JacobiTripleProductProof
end JacobiTripleProductPorted

/-- For every even Chebyshev degree `k ≥ 4`, `2 / (k² - 1) ≤ 2 / 15`. -/
theorem chebyshev_even_integral_le_two_fifteenths {k : ℕ} (hk : 4 ≤ k) :
    (2 : ℝ) / ((k : ℝ) ^ 2 - 1) ≤ 2 / 15 := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (15 : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden

/-- Positive-weight quadrature bound: `w_j ≥ 0`, `∑ w_j = 2`, `|val_j| ≤ 1` implies
    `|∑ w_j val_j| ≤ 2`. -/
theorem pos_weight_quad_norm_le_two {n : ℕ} (w val : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j : Fin n, w j = 2)
    (hval : ∀ j, |val j| ≤ 1) :
    |∑ j : Fin n, w j * val j| ≤ 2 := by
  calc |∑ j : Fin n, w j * val j|
      ≤ ∑ j : Fin n, |w j * val j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, w j * |val j| := by
        refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hw j)]
    _ ≤ ∑ j : Fin n, w j * 1 := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hval j) (hw j)
    _ = ∑ j : Fin n, w j := by simp
    _ = 2 := hsum

/-- Per-mode Gauss–Legendre error bound for even `k ≥ 4`:
    `|I(T_k) - I_n(T_k)| ≤ 2/15 + 2 = 32/15`. -/
theorem gauss_legendre_mode_error_le {I_Tk In_Tk : ℝ} {k : ℕ} (hk : 4 ≤ k)
    (hI : |I_Tk| ≤ (2 : ℝ) / ((k : ℝ) ^ 2 - 1)) (hIn : |In_Tk| ≤ 2) :
    |I_Tk - In_Tk| ≤ 32 / 15 := by
  have h1 : |I_Tk - In_Tk| ≤ |I_Tk| + |In_Tk| := abs_sub I_Tk In_Tk
  have h2 := chebyshev_even_integral_le_two_fifteenths hk
  linarith

/-! ## 5. Exact Chebyshev Integral, Cauchy Decay on `E_ρ`, and Gauss–Legendre Exactness (`v7`) -/

open Complex MeasureTheory Polynomial

/-- Joukowsky map `J(w) = (w + w⁻¹) / 2`, sending `|w| = ρ` onto the Bernstein ellipse `E_ρ`. -/
noncomputable def joukowsky (w : ℂ) : ℂ := (w + w⁻¹) / 2

/-- On the circle `w = ρ e^{iθ}`, the Joukowsky map hits `bernsteinParam ρ θ` identically. -/
lemma joukowsky_circleMap {ρ : ℝ} (hρ : ρ ≠ 0) (θ : ℝ) :
    joukowsky (circleMap 0 ρ θ) = bernsteinParam ρ θ := by
  unfold joukowsky bernsteinParam ellipseA ellipseB
  simp only [circleMap, zero_add]
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hexp : (Complex.exp (↑θ * I))⁻¹ = Complex.exp (-(↑θ * I)) := (Complex.exp_neg _).symm
  rw [mul_inv, hexp, Complex.exp_mul_I, show -(↑θ * I) = (↑(-θ) * I) by push_cast; ring,
    Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  field_simp [hρC]
  ring

/-- Symmetry of the Joukowsky map: `J(w⁻¹) = J(w)`. -/
lemma joukowsky_inv (w : ℂ) : joukowsky w⁻¹ = joukowsky w := by
  unfold joukowsky; simp [add_comm]

/-- Exact `k`-th Laurent coefficient of `f ∘ J` on the circle `|w| = ρ`. -/
noncomputable def joukowskyLaurentCoeff (f : ℂ → ℂ) (ρ : ℝ) (k : ℤ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ w in C(0, ρ), f (joukowsky w) * w ^ (-k - 1)

/-- **Cauchy integral decay for Laurent/Chebyshev coefficients on `E_ρ`**:
    if `‖f z‖ ≤ M` for all `z ∈ E_ρ` (`ρ > 0`), then for every `k : ℤ`,
    `‖joukowskyLaurentCoeff f ρ k‖ ≤ M * ρ ^ (-k)`. -/
theorem joukowskyLaurentCoeff_norm_le {f : ℂ → ℂ} {ρ M : ℝ}
    (hρ : 0 < ρ) (_hM : 0 ≤ M)
    (hbd : ∀ θ : ℝ, ‖f (bernsteinParam ρ θ)‖ ≤ M) (k : ℤ) :
    ‖joukowskyLaurentCoeff f ρ k‖ ≤ M * ρ ^ (-k) := by
  unfold joukowskyLaurentCoeff
  have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      ‖f (joukowsky w) * w ^ (-k - 1)‖ ≤ M * ρ ^ (-k - 1) := by
    intro w hw
    have hnorm : ‖w‖ = ρ := by simpa using hw
    have hmem : ∃ θ : ℝ, w = circleMap 0 ρ θ := by
      refine ⟨w.arg, ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [hnorm] at h
      simpa [circleMap] using h.symm
    obtain ⟨θ, rfl⟩ := hmem
    rw [joukowsky_circleMap hρ.ne' θ, norm_mul, norm_zpow, hnorm]
    exact mul_le_mul_of_nonneg_right (hbd θ) (zpow_nonneg hρ.le _)
  have hcirc : ‖∮ w in C(0, ρ), f (joukowsky w) * w ^ (-k - 1)‖ ≤
      2 * Real.pi * ρ * (M * ρ ^ (-k - 1)) :=
    circleIntegral.norm_integral_le_of_norm_le_const hρ.le hsphere
  have hnorm_K : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [norm_mul, norm_inv, hnorm_K]
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, ρ), f (joukowsky w) * w ^ (-k - 1)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (M * ρ ^ (-k - 1))) :=
          mul_le_mul_of_nonneg_left hcirc (by positivity)
    _ = M * (ρ * ρ ^ (-k - 1)) := by field_simp [Real.pi_ne_zero]
    _ = M * ρ ^ (-k) := by
          congr 1
          conv_lhs => arg 1; rw [← zpow_one ρ]
          rw [← zpow_add₀ hρ.ne']
          congr 1; ring

/-- **Annulus invariance of `joukowskyLaurentCoeff`**:
    for any entire `f` and `1 < ρ`, the Laurent coefficient on `|w| = 1` equals the
    Laurent coefficient on `|w| = ρ` (Cauchy–Goursat on the annulus `1 ≤ |w| ≤ ρ`). -/
theorem joukowskyLaurentCoeff_eq_unit {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (k : ℤ) :
    joukowskyLaurentCoeff f 1 k = joukowskyLaurentCoeff f ρ k := by
  unfold joukowskyLaurentCoeff
  apply congrArg ((2 * Real.pi * I)⁻¹ * ·)
  have hdiff_at : ∀ w : ℂ, w ≠ 0 →
      DifferentiableAt ℂ (fun w => f (joukowsky w) * w ^ (-k - 1)) w := by
    intro w hw
    have hj : DifferentiableAt ℂ joukowsky w := by
      unfold joukowsky
      exact ((differentiableAt_id.add (differentiableAt_inv hw)).div_const 2)
    exact (hf.differentiableAt.comp w hj).mul (differentiableAt_zpow.mpr (Or.inl hw))
  have hc : ContinuousOn (fun w => f (joukowsky w) * w ^ (-k - 1))
      (Metric.closedBall 0 ρ \ Metric.ball 0 1) := by
    intro w hw
    have hwne : w ≠ 0 := by
      intro h0
      apply hw.2
      simp [h0]
    exact (hdiff_at w hwne).continuousAt.continuousWithinAt
  have hd : ∀ w ∈ (Metric.ball 0 ρ \ Metric.closedBall 0 1) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun w => f (joukowsky w) * w ^ (-k - 1)) w := by
    intro w hw
    have hwne : w ≠ 0 := by
      intro h0
      apply hw.1.2
      simp [h0]
    exact hdiff_at w hwne
  exact (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (by norm_num) hρ Set.countable_empty hc hd).symm

/-- Chebyshev coefficient defined from the unit-circle Fourier series of `f ∘ J`:
    `a_0 = c_0`, `a_k = c_k + c_{-k}` (`k ≥ 1`). -/
noncomputable def chebyshevCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then joukowskyLaurentCoeff f 1 0
  else joukowskyLaurentCoeff f 1 (k : ℤ) + joukowskyLaurentCoeff f 1 (-(k : ℤ))

/-- Symmetry of `joukowskyLaurentCoeff` on the unit circle: `c_{-k} = c_k`. -/
lemma joukowskyLaurentCoeff_unit_neg (f : ℂ → ℂ) (k : ℤ) :
    joukowskyLaurentCoeff f 1 (-k) = joukowskyLaurentCoeff f 1 k := by
  unfold joukowskyLaurentCoeff
  congr 1
  simp only [circleIntegral, deriv_circleMap]
  have hrew : ∀ (m : ℤ) (θ : ℝ),
      deriv (circleMap 0 1) θ • (f (joukowsky (circleMap 0 1 θ)) * (circleMap 0 1 θ) ^ (-m - 1)) =
      I * (f (Real.cos θ) * Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) := by
    intro m θ
    have hj := joukowsky_circleMap (ρ := 1) one_ne_zero θ
    have hbp : bernsteinParam 1 θ = (Real.cos θ : ℂ) := by
      simp [bernsteinParam, ellipseA, ellipseB]
    rw [hj, hbp, deriv_circleMap]
    have hcm : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * I) := by simp [circleMap]
    rw [hcm, smul_eq_mul, ← Complex.exp_int_mul]
    have hmul : Complex.exp ((θ : ℂ) * I) * Complex.exp (((-m - 1 : ℤ) : ℂ) * ((θ : ℂ) * I)) =
        Complex.exp (-(m : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp ((θ : ℂ) * I) * I *
          (f (Real.cos θ) * Complex.exp (((-m - 1 : ℤ) : ℂ) * ((θ : ℂ) * I)))
        = I * (f (Real.cos θ) *
          (Complex.exp ((θ : ℂ) * I) * Complex.exp (((-m - 1 : ℤ) : ℂ) * ((θ : ℂ) * I)))) := by
            ring
      _ = I * (f (Real.cos θ) * Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) := by rw [hmul]
  have h1 := fun θ => hrew (-k) θ
  have h2 := fun θ => hrew k θ
  simp only [deriv_circleMap] at h1 h2
  rw [intervalIntegral.integral_congr (fun θ _ => h1 θ),
      intervalIntegral.integral_congr (fun θ _ => h2 θ)]
  have hper : Function.Periodic (fun θ : ℝ =>
      I * (f (Real.cos θ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * I))) (2 * Real.pi) := by
    intro θ
    simp only [Real.cos_add_two_pi]
    congr 2
    have : (-(k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I) =
        (-(k : ℂ) * (θ : ℂ) * I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [zero_add, neg_add_cancel] at hshift
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun θ : ℝ => I * (f (Real.cos θ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * I)))
    (a := 0) (b := 2 * Real.pi)
  rw [neg_zero] at hcomp
  rw [← hshift, ← hcomp]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Real.cos_neg]
  congr 3; push_cast; ring

/-- **Unconditional Chebyshev coefficient decay from holomorphy + Bernstein-ellipse bound**:
    for every entire `f`, `ρ > 1`, `M ≥ 0` with `‖f‖ ≤ M` on `E_ρ`, and every `k : ℕ`,
    `‖chebyshevCoeff f k‖ ≤ 2 * M * ρ ^ (-k)` (eliminating raw `ha` in ATAP Thm. 19.3!). -/
theorem chebyshevCoeff_norm_le_of_ellipse_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    (hbd : ∀ θ : ℝ, ‖f (bernsteinParam ρ θ)‖ ≤ M) (k : ℕ) :
    ‖chebyshevCoeff f k‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
  have hρpos : 0 < ρ := by linarith
  unfold chebyshevCoeff
  split_ifs with hk
  · subst hk
    rw [joukowskyLaurentCoeff_eq_unit hf hρ.le 0]
    have h0 := joukowskyLaurentCoeff_norm_le hρpos hM hbd 0
    simp only [neg_zero, zpow_zero, mul_one, Nat.cast_zero] at h0 ⊢
    linarith
  · have hpos := joukowskyLaurentCoeff_norm_le hρpos hM hbd (k : ℤ)
    rw [joukowskyLaurentCoeff_unit_neg f (k : ℤ),
        joukowskyLaurentCoeff_eq_unit hf hρ.le (k : ℤ)]
    have htri := norm_add_le (joukowskyLaurentCoeff f ρ (k : ℤ)) (joukowskyLaurentCoeff f ρ (k : ℤ))
    linarith

/-- Real-part corollary: `|(chebyshevCoeff f k).re| ≤ 2 * M * ρ ^ (-k)`. -/
theorem chebyshevCoeff_re_abs_le_of_ellipse_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    (hbd : ∀ θ : ℝ, ‖f (bernsteinParam ρ θ)‖ ≤ M) (k : ℕ) :
    |(chebyshevCoeff f k).re| ≤ 2 * M * ρ ^ (-(k : ℤ)) :=
  le_trans (Complex.abs_re_le_norm _) (chebyshevCoeff_norm_le_of_ellipse_bound hf hρ hM hbd k)

/-! ## 6. Exact Gauss–Legendre Quadrature & Chebyshev Integrals (`v7`) -/

/-- Exact integral of the `k`-th Chebyshev polynomial on `[-1, 1]`:
    `∫_{-1}^1 T_k(x) dx = 2 / (1 - k²)` for even `k`, and `0` for odd `k` (all `k ≠ 1`). -/
theorem chebyshev_T_integral_eq (k : ℕ) (hk : k ≠ 1) :
    (∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval x) =
      if Even k then (2 : ℝ) / (1 - (k : ℝ) ^ 2) else 0 := by
  -- Substitute `x = cos θ` on `[0, π]`: `∫_{-1}^1 T_k(x) dx = ∫_0^π cos(kθ) sin(θ) dθ`.
  have hsub : (∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval x) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) * Real.sin θ := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (f := fun θ : ℝ => Real.cos θ)
      (f' := fun θ : ℝ => -Real.sin θ)
      (g := fun x : ℝ => (Polynomial.Chebyshev.T ℝ k).eval x)
      (a := 0) (b := Real.pi)
      (fun θ _ => Real.hasDerivAt_cos θ)
      (by fun_prop) (by fun_prop)
    simp only [Real.cos_zero, Real.cos_pi] at h
    have hneg : (∫ θ in (0 : ℝ)..Real.pi,
        (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) * (-Real.sin θ)) =
        -(∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) * Real.sin θ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hc := Polynomial.Chebyshev.T_real_cos (θ := θ) (n := (k : ℤ))
      simp only [Int.cast_natCast] at hc
      rw [hc]; ring
    dsimp only [Function.comp_apply] at h
    rw [hneg, intervalIntegral.integral_symm (-1) 1] at h
    linarith
  rw [hsub]
  -- Product-to-sum antiderivative:
  -- `d/dθ [cos((k-1)θ)/(2(k-1)) - cos((k+1)θ)/(2(k+1))] = cos(kθ) sin(θ)`!
  have hk_m1 : ((k : ℝ) - 1) ≠ 0 := by
    intro h0
    have : (k : ℝ) = 1 := by linarith
    exact hk (by exact_mod_cast this)
  have hk_p1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  set F : ℝ → ℝ := fun θ =>
    Real.cos (((k : ℝ) - 1) * θ) / (2 * ((k : ℝ) - 1)) -
    Real.cos (((k : ℝ) + 1) * θ) / (2 * ((k : ℝ) + 1))
  have hFderiv : ∀ θ : ℝ, HasDerivAt F (Real.cos ((k : ℝ) * θ) * Real.sin θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => Real.cos (((k : ℝ) + 1) * θ) / (2 * ((k : ℝ) + 1)))
        (-Real.sin (((k : ℝ) + 1) * θ) / 2) θ := by
      have ha := (Real.hasDerivAt_cos (((k : ℝ) + 1) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul ((k : ℝ) + 1))
      have hdiv := ha.div_const (2 * ((k : ℝ) + 1))
      simpa only [Function.comp_def, id_eq, mul_one,
        show -Real.sin (((k : ℝ) + 1) * θ) * ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) =
          -Real.sin (((k : ℝ) + 1) * θ) / 2 by field_simp [hk_p1]] using hdiv
    have h2 : HasDerivAt (fun θ : ℝ => Real.cos (((k : ℝ) - 1) * θ) / (2 * ((k : ℝ) - 1)))
        (-Real.sin (((k : ℝ) - 1) * θ) / 2) θ := by
      have ha := (Real.hasDerivAt_cos (((k : ℝ) - 1) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul ((k : ℝ) - 1))
      have hdiv := ha.div_const (2 * ((k : ℝ) - 1))
      simpa only [Function.comp_def, id_eq, mul_one,
        show -Real.sin (((k : ℝ) - 1) * θ) * ((k : ℝ) - 1) / (2 * ((k : ℝ) - 1)) =
          -Real.sin (((k : ℝ) - 1) * θ) / 2 by field_simp [hk_m1]] using hdiv
    convert h2.sub h1 using 1
    have hs1 : Real.sin (((k : ℝ) + 1) * θ) =
        Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
      rw [show ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ by ring, Real.sin_add]
    have hs2 : Real.sin (((k : ℝ) - 1) * θ) =
        Real.sin ((k : ℝ) * θ) * Real.cos θ - Real.cos ((k : ℝ) * θ) * Real.sin θ := by
      rw [show ((k : ℝ) - 1) * θ = (k : ℝ) * θ - θ by ring, Real.sin_sub]
    rw [hs1, hs2]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hFderiv θ)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [F, mul_zero, Real.cos_zero]
  by_cases hk0 : k = 0
  · subst hk0; simp [Real.cos_neg]; norm_num
  have hcp : Real.cos (((k : ℝ) + 1) * Real.pi) = (-1 : ℝ) ^ (k + 1) := by
    rw [show ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_nat_mul_pi]
  have hcm : Real.cos (((k : ℝ) - 1) * Real.pi) = (-1 : ℝ) ^ (k - 1) := by
    rw [show ((k : ℝ) - 1) * Real.pi = ((k - 1 : ℕ) : ℝ) * Real.pi by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one],
        Real.cos_nat_mul_pi]
  rw [hcp, hcm]
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    have hodd1 : (-1 : ℝ) ^ (m + m + 1) = -1 := by
      rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
    have hodd2 : (-1 : ℝ) ^ (m + m - 1) = -1 := by
      by_cases hm0 : m = 0
      · exact (hk0 (by omega)).elim
      · rw [show m + m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hodd1, hodd2]
    have hm_m1 : (2 * (m : ℝ) - 1) ≠ 0 := fun h0 => hk_m1 (by push_cast; linarith)
    have hm_p1 : (2 * (m : ℝ) + 1) ≠ 0 := fun h0 => hk_p1 (by push_cast; linarith)
    have h1m2 : (1 - ((m : ℝ) + (m : ℝ)) ^ 2) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp (show (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) = 0 by linarith) with h | h
      · exact hm_m1 h
      · exact hm_p1 h
    rw [show (↑(m + m) : ℝ) = 2 * (m : ℝ) by push_cast; ring]
    have h1m2' : (1 - (2 * (m : ℝ)) ^ 2) ≠ 0 := by rwa [show 2 * (m : ℝ) = (m : ℝ) + (m : ℝ) by ring]
    have hlhs : (-1 : ℝ) / (2 * (2 * (m : ℝ) - 1)) - (-1 : ℝ) / (2 * (2 * (m : ℝ) + 1)) -
        ((1 : ℝ) / (2 * (2 * (m : ℝ) - 1)) - (1 : ℝ) / (2 * (2 * (m : ℝ) + 1))) =
        (2 : ℝ) / (1 - (2 * (m : ℝ)) ^ 2) := by
      rw [eq_div_iff h1m2']
      field_simp [hm_m1, hm_p1]; ring
    exact hlhs
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
    have hev1 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
    have hev2 : (-1 : ℝ) ^ (2 * m + 1 - 1) = 1 := by
      rw [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul]; norm_num
    rw [hev1, hev2]; ring

lemma chebyshev_T_integral_abs_le_two_fifteenths {k : ℕ} (hk : 4 ≤ k) (hev : Even k) :
    |∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval x| ≤ 2 / 15 := by
  rw [chebyshev_T_integral_eq k (by omega), ite_eq_left hev]
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hneg : 1 - (k : ℝ) ^ 2 < 0 := by nlinarith
  have heq : (2 : ℝ) / (1 - (k : ℝ) ^ 2) = -((2 : ℝ) / ((k : ℝ) ^ 2 - 1)) := by
    rw [← div_neg]; congr 1; ring
  rw [heq, abs_neg, abs_of_pos (div_pos (by norm_num) (by nlinarith))]
  exact chebyshev_even_integral_le_two_fifteenths hk

/-- Orthogonality specification of the degree-`n` Legendre polynomial on `[-1, 1]`. -/
def IsLegendreOrth (n : ℕ) (P : ℝ[X]) : Prop :=
  P.natDegree = n ∧ ∀ q : ℝ[X], q.natDegree < n →
    (∫ x in (-1 : ℝ)..1, P.eval x * q.eval x) = 0

/-- **Gauss–Legendre exactness theorem**:
    for any degree-`n` orthogonal polynomial `P` on `[-1, 1]` with `n` distinct roots
    `x : Fin n → ℝ`, the interpolatory quadrature rule with weights
    `w j = ∫_{-1}^1 L_j(t) dt` is **exact on all polynomials of degree `< 2 n`**,
    has **strictly positive weights** `w j > 0`, and satisfies `∑ j, w j = 2`. -/
theorem gauss_legendre_exact {n : ℕ} (hn : 0 < n) (P : ℝ[X]) (hP : IsLegendreOrth n P)
    (x : Fin n → ℝ) (hx_inj : Function.Injective x)
    (hx_roots : ∀ j : Fin n, P.eval (x j) = 0) :
    let w : Fin n → ℝ := fun j => ∫ t in (-1 : ℝ)..1, (Lagrange.basis Finset.univ x j).eval t
    (∀ q : ℝ[X], q.natDegree < 2 * n →
      (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin n, w j * q.eval (x j)) ∧
    (∀ j : Fin n, 0 < w j) ∧
    (∑ j : Fin n, w j = 2) := by
  intro w
  have hPne : P ≠ 0 := by
    intro h0
    have : n = 0 := by rw [← hP.1, h0, Polynomial.natDegree_zero]
    omega
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  set Pm : ℝ[X] := Polynomial.C P.leadingCoeff⁻¹ * P
  have hPm_monic : Pm.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hPm_deg : Pm.natDegree = n := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc), hP.1]
  have hPm_roots : ∀ j : Fin n, Pm.eval (x j) = 0 := by
    intro j; simp [Pm, hx_roots j]
  have hexact : ∀ q : ℝ[X], q.natDegree < 2 * n →
      (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin n, w j * q.eval (x j) := by
    intro q hq
    let Q := q /ₘ Pm
    let R := q %ₘ Pm
    have hdiv : q = Pm * Q + R := by
      have h := Polynomial.modByMonic_add_div q Pm
      rw [add_comm] at h
      exact h.symm
    have hRdeg : R.natDegree < n := by
      by_cases hR0 : R = 0
      · simp [hR0, hn]
      · have hlt := Polynomial.degree_modByMonic_lt q hPm_monic
        rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hPm_monic.ne_zero,
          hPm_deg] at hlt
        exact_mod_cast hlt
    have hQdeg : Q.natDegree < n := by
      by_cases hQ0 : Q = 0
      · simp [hQ0, hn]
      · have hdegPQ : (Pm * Q).natDegree = n + Q.natDegree := by
          rw [Polynomial.natDegree_mul hPm_monic.ne_zero hQ0, hPm_deg]
        have hRQ : R.natDegree < (Pm * Q).natDegree := by omega
        have hqdeg_eq : q.natDegree = (Pm * Q).natDegree := by
          rw [hdiv, Polynomial.natDegree_add_eq_left_of_natDegree_lt hRQ]
        omega
    have hPQ_int : (∫ t in (-1 : ℝ)..1, (Pm * Q).eval t) = 0 := by
      have hrew : (fun t : ℝ => (Pm * Q).eval t) =
          fun t : ℝ => P.leadingCoeff⁻¹ * (P.eval t * Q.eval t) := by
        ext t; simp [Pm, Polynomial.eval_mul, mul_assoc]
      rw [hrew, intervalIntegral.integral_const_mul, hP.2 Q hQdeg, mul_zero]
    have hR_interp : R = Lagrange.interpolate Finset.univ x (fun j => R.eval (x j)) := by
      apply Lagrange.eq_interpolate hx_inj.injOn
      simpa [Fintype.card_fin] using
        (lt_of_le_of_lt (Polynomial.degree_le_natDegree (p := R))
          (by exact_mod_cast hRdeg : (R.natDegree : WithBot ℕ) < n))
    have hR_int : (∫ t in (-1 : ℝ)..1, R.eval t) = ∑ j : Fin n, w j * R.eval (x j) := by
      conv_lhs => rw [hR_interp]
      have hfun : (fun t : ℝ =>
          (Lagrange.interpolate Finset.univ x (fun j => R.eval (x j))).eval t) =
          fun t : ℝ => ∑ j : Fin n, R.eval (x j) * (Lagrange.basis Finset.univ x j).eval t := by
        ext t
        rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ => by simp [Polynomial.eval_mul]
      rw [hfun]
      have hsum_int : ∀ s : Finset (Fin n),
          (∫ t in (-1 : ℝ)..1, ∑ j ∈ s, R.eval (x j) * (Lagrange.basis Finset.univ x j).eval t) =
          ∑ j ∈ s, ∫ t in (-1 : ℝ)..1, R.eval (x j) * (Lagrange.basis Finset.univ x j).eval t := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            rw [intervalIntegral.integral_add
              ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _), ih]
      rw [hsum_int]
      refine Finset.sum_congr rfl fun j _ => by rw [intervalIntegral.integral_const_mul]; ring
    have hq_int : (∫ t in (-1 : ℝ)..1, q.eval t) = ∑ j : Fin n, w j * R.eval (x j) := by
      have hfun : (fun t : ℝ => q.eval t) = fun t : ℝ => (Pm * Q).eval t + R.eval t := by
        ext t; rw [hdiv, Polynomial.eval_add]
      rw [hfun, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), hPQ_int, zero_add, hR_int]
    rw [hq_int]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hval : q.eval (x j) = R.eval (x j) := by
      rw [hdiv, Polynomial.eval_add, Polynomial.eval_mul, hPm_roots j, zero_mul, zero_add]
    rw [hval]
  refine ⟨hexact, ?_, ?_⟩
  · intro j
    let L := Lagrange.basis Finset.univ x j
    have hLdeg : L.natDegree < n := by
      have hd : L.natDegree ≤ (Finset.univ.erase j).card := by
        dsimp only [L, Lagrange.basis]
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        calc ∑ k ∈ Finset.univ.erase j, (Lagrange.basisDivisor (x j) (x k)).natDegree
            ≤ ∑ _k ∈ Finset.univ.erase j, 1 := Finset.sum_le_sum fun k _ => by
              dsimp only [Lagrange.basisDivisor]
              exact le_trans (Polynomial.natDegree_C_mul_le _ _)
                (by simp)
          _ = (Finset.univ.erase j).card := by simp
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hd
      omega
    have hL2deg : (L ^ 2).natDegree < 2 * n := by
      rw [Polynomial.natDegree_pow]; omega
    have hex := hexact (L ^ 2) hL2deg
    have hsum_eq : ∑ i : Fin n, w i * (L ^ 2).eval (x i) = w j := by
      rw [Finset.sum_eq_single j]
      · simp [L, Polynomial.eval_pow, Lagrange.eval_basis_self hx_inj.injOn (Finset.mem_univ j)]
      · intro i _ hij
        have h0 := Lagrange.eval_basis_of_ne (s := Finset.univ) (v := x) hij.symm
          (Finset.mem_univ i)
        simp [L, Polynomial.eval_pow, h0]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hsum_eq] at hex
    rw [← hex]
    have hLne : L ≠ 0 := by
      intro h0
      have := Lagrange.eval_basis_self hx_inj.injOn (Finset.mem_univ j)
      simp [L, h0] at this
    have hex_pt : ∃ t ∈ Set.Icc (-1 : ℝ) 1, 0 < (L ^ 2).eval t := by
      by_contra hno
      push Not at hno
      have hzero : ∀ t ∈ Set.Icc (-1 : ℝ) 1, L.eval t = 0 := by
        intro t ht
        have := hno t ht
        rw [Polynomial.eval_pow] at this
        nlinarith
      have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
      exact hLne (Polynomial.eq_zero_of_infinite_isRoot L
        (hinf.mono fun t ht => by simpa [Polynomial.IsRoot] using hzero t ht))
    obtain ⟨t0, ht0, hpos0⟩ := hex_pt
    exact intervalIntegral.integral_pos (by norm_num)
      (by fun_prop : Continuous (fun t : ℝ => (L ^ 2).eval t)).continuousOn
      (fun t _ => by rw [Polynomial.eval_pow]; exact sq_nonneg _)
      ⟨t0, ht0, hpos0⟩
  · have h1 := hexact 1 (by simp; omega)
    have h1' : (2 : ℝ) = ∑ j : Fin n, w j := by simpa [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num] using h1
    exact h1'.symm

/-- Unconditional per-mode Gauss–Legendre error bound for even Chebyshev degree `k ≥ 4`:
    `|∫_{-1}^1 T_k(x) dx - ∑ w_j T_k(x_j)| ≤ 32 / 15` (eliminating raw `herr`!). -/
theorem gauss_legendre_chebyshev_error_le {n k : ℕ} (hn : 0 < n) (hk : 4 ≤ k) (hev : Even k)
    (P : ℝ[X]) (hP : IsLegendreOrth n P)
    (x : Fin n → ℝ) (hx_inj : Function.Injective x) (hx_Icc : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    (hx_roots : ∀ j : Fin n, P.eval (x j) = 0) :
    let w : Fin n → ℝ := fun j => ∫ t in (-1 : ℝ)..1, (Lagrange.basis Finset.univ x j).eval t
    |(∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t) -
      ∑ j : Fin n, w j * (Polynomial.Chebyshev.T ℝ k).eval (x j)| ≤ 32 / 15 := by
  intro w
  obtain ⟨_, hwpos, hwsum⟩ := gauss_legendre_exact hn P hP x hx_inj hx_roots
  have hI : |∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval t| ≤
      (2 : ℝ) / ((k : ℝ) ^ 2 - 1) := by
    rw [chebyshev_T_integral_eq k (by omega), ite_eq_left hev]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have heq : (2 : ℝ) / (1 - (k : ℝ) ^ 2) = -((2 : ℝ) / ((k : ℝ) ^ 2 - 1)) := by
      rw [← div_neg]; congr 1; ring
    rw [heq, abs_neg, abs_of_pos (div_pos (by norm_num) (by nlinarith))]
  have hval : ∀ j : Fin n, |(Polynomial.Chebyshev.T ℝ k).eval (x j)| ≤ 1 := by
    intro j
    have hxc : ∃ θ : ℝ, Real.cos θ = x j :=
      ⟨Real.arccos (x j), Real.cos_arccos (hx_Icc j).1 (hx_Icc j).2⟩
    obtain ⟨θ, hθ⟩ := hxc
    rw [← hθ]
    have hc := Polynomial.Chebyshev.T_real_cos (θ := θ) (n := (k : ℤ))
    simp only [Int.cast_natCast] at hc
    rw [hc]
    exact Real.abs_cos_le_one _
  exact gauss_legendre_mode_error_le hk hI
    (pos_weight_quad_norm_le_two w (fun j => (Polynomial.Chebyshev.T ℝ k).eval (x j))
      (fun j => (hwpos j).le) hwsum hval)



/-! ## 2c. Nome and Jacobi elliptic function `sn` -/

/-- The elliptic nome `q = exp(-π K'(k) / K(k))`. -/
noncomputable def nome (k : ℝ) : ℝ :=
  Real.exp (-Real.pi * ellipK' k / ellipK k)

/-- Jacobi elliptic function `sn(w | k)` on the strip `|Im w| < K'(k)`. -/
noncomputable def jacobiSn (k : ℝ) (w : ℂ) : ℂ :=
  (theta3 0 (nome k) / theta2 0 (nome k)) *
    (theta1 ((Real.pi : ℂ) * w / (2 * ellipK k)) (nome k) /
      theta4 ((Real.pi : ℂ) * w / (2 * ellipK k)) (nome k))

/-- Parameter-`m = k²` wrapper for `jacobiSn`. -/
noncomputable def jacobiSnParam (m : ℝ) (w : ℂ) : ℂ := jacobiSn (Real.sqrt m) w

end ConformalStripQuadrature.JacobiEllipticStrip
