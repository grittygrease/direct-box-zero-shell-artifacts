import Mathlib

noncomputable section

namespace ConformalStripQuadrature.DiscreteGaussianBox

open Real MeasureTheory intervalIntegral Filter
open scoped Topology BigOperators Matrix

/-! ## Basic structures and definitions -/

structure GaussianAtom where
  w : ℂ
  y : ℝ
  c : ℝ
  xi : ℝ

def evalAtom (a : GaussianAtom) (z : ℤ) : ℂ :=
  a.w * Complex.exp (-(Real.pi : ℂ) * (a.y : ℂ) * ((z : ℂ) - (a.c : ℂ)) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (a.xi : ℂ) * ((z : ℂ) - (a.c : ℂ)))

def evalAtoms (atoms : List GaussianAtom) (z : ℤ) : ℂ :=
  (atoms.map (fun a => evalAtom a z)).sum

def boxIndicator (B : ℕ) (z : ℤ) : ℂ :=
  if 0 ≤ z ∧ z < (B : ℤ) then 1 else 0

def boxWeight (B : ℕ) (z : ℤ) : ℝ :=
  (1 + |(z : ℝ)| / (B : ℝ)) ^ 4

/-! ## Exact rational enclosures of `π` and `log 2` -/

theorem pi_bounds :
    (31415 / 10000 : ℝ) < Real.pi ∧ Real.pi < 31416 / 10000 := by
  constructor
  · have h : (3.1415 : ℝ) = 31415 / 10000 := by norm_num
    linarith [Real.pi_gt_d4]
  · have h : (3.1416 : ℝ) = 31416 / 10000 := by norm_num
    linarith [Real.pi_lt_d4]

theorem log2_bounds :
    (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 1000000 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-! ## Exact Gaussian moments on `(0, ∞)` -/

theorem gaussian_moment_zero :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * x ^ 2) = 1 / 2 := by
  have h := integral_gaussian_Ioi Real.pi
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  rw [div_self hpi, Real.sqrt_one] at h
  norm_num at h ⊢
  exact h

private lemma integrableOn_pow_mul_gaussian_Ioi (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-Real.pi * x ^ 2)) (Set.Ioi (0 : ℝ)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := Real.pi) Real.pi_pos (s := (k : ℝ)) hk
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x _
  simp [Real.rpow_natCast]

private lemma hasDerivAt_gaussian_antideriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => -(1 / (2 * Real.pi)) * Real.exp (-Real.pi * y ^ 2))
      (x * Real.exp (-Real.pi * x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -Real.pi * y ^ 2) (-2 * Real.pi * x) x := by
    have hp := (hasDerivAt_pow 2 x).const_mul (-Real.pi)
    have heq : (-Real.pi) * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) = -2 * Real.pi * x := by
      norm_num
      ring
    rw [heq] at hp
    exact hp
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-Real.pi * y ^ 2))
      (Real.exp (-Real.pi * x ^ 2) * (-2 * Real.pi * x)) x :=
    (Real.hasDerivAt_exp _).comp x h1
  have h3 := h2.const_mul (-(1 / (2 * Real.pi)))
  have hval : (-(1 / (2 * Real.pi))) * (Real.exp (-Real.pi * x ^ 2) * (-2 * Real.pi * x)) =
      x * Real.exp (-Real.pi * x ^ 2) := by
    field_simp [ne_of_gt Real.pi_pos]
  exact h3.congr_deriv hval

private lemma gaussian_moment_one_aux :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * x ^ 2) = 1 / (2 * Real.pi) := by
  let f : ℝ → ℝ := fun x => -(1 / (2 * Real.pi)) * Real.exp (-Real.pi * x ^ 2)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (x * Real.exp (-Real.pi * x ^ 2)) x := by
    intro x _
    exact hasDerivAt_gaussian_antideriv x
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-Real.pi * x ^ 2)) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_pow_mul_gaussian_Ioi 1
    simpa [pow_one] using h
  have hcont : ContinuousWithinAt f (Set.Ici (0 : ℝ)) 0 := by
    have hcf : Continuous f := by fun_prop
    exact hcf.continuousWithinAt
  have htend : Tendsto f atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ => Real.exp (-Real.pi * x ^ 2)) atTop (𝓝 0) := by
      have hbase0 : Tendsto (fun x : ℝ => |x| ^ (((0 : ℕ) : ℝ)) * Real.exp (-Real.pi * x ^ 2))
          atTop (𝓝 0) :=
        (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact Real.pi_pos ((0 : ℕ) : ℝ)).mono_left
          atTop_le_cocompact
      refine hbase0.congr' ?_
      filter_upwards with x
      simp
    have := hbase.const_mul (-(1 / (2 * Real.pi)))
    simpa [f] using this
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0) hcont hderiv hint htend
  rw [h]
  simp [f]

theorem gaussian_moment_one :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * x ^ 2) = 1 / (2 * Real.pi) :=
  gaussian_moment_one_aux

private lemma deriv_gaussian_combination_pointwise {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    (((k - 1 : ℕ) : ℝ) * x ^ (k - 2)) * (-(1 / (2 * Real.pi)) * Real.exp (-Real.pi * x ^ 2)) +
      x ^ (k - 1) * (x * Real.exp (-Real.pi * x ^ 2)) =
    x ^ k * Real.exp (-Real.pi * x ^ 2) -
      (((k - 1 : ℕ) : ℝ) / (2 * Real.pi)) * (x ^ (k - 2) * Real.exp (-Real.pi * x ^ 2)) := by
  have hpow : x ^ k = x * x ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  rw [hpow]
  field_simp [ne_of_gt Real.pi_pos]
  ring_nf

private lemma gaussian_moment_recur {k : ℕ} (hk : 2 ≤ k) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-Real.pi * x ^ 2) =
      ((k - 1 : ℕ) : ℝ) / (2 * Real.pi) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (k - 2) * Real.exp (-Real.pi * x ^ 2) := by
  let u : ℝ → ℝ := fun x => x ^ (k - 1)
  let u' : ℝ → ℝ := fun x => ((k - 1 : ℕ) : ℝ) * x ^ (k - 2)
  let v : ℝ → ℝ := fun x => -(1 / (2 * Real.pi)) * Real.exp (-Real.pi * x ^ 2)
  let v' : ℝ → ℝ := fun x => x * Real.exp (-Real.pi * x ^ 2)
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' x) x := by
    intro x _
    have h := hasDerivAt_pow (k - 1) x
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at h
    simpa [u, u'] using h
  have hv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
    intro x _
    exact hasDerivAt_gaussian_antideriv x
  have h_int_k : IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-Real.pi * x ^ 2)) (Set.Ioi 0) :=
    integrableOn_pow_mul_gaussian_Ioi k
  have h_int_km2 : IntegrableOn (fun x : ℝ => x ^ (k - 2) * Real.exp (-Real.pi * x ^ 2))
      (Set.Ioi 0) := integrableOn_pow_mul_gaussian_Ioi (k - 2)
  have huv : IntegrableOn (fun x : ℝ => u' x * v x + u x * v' x) (Set.Ioi 0) := by
    have hcomb : IntegrableOn
        (fun x : ℝ => x ^ k * Real.exp (-Real.pi * x ^ 2) -
          (((k - 1 : ℕ) : ℝ) / (2 * Real.pi)) * (x ^ (k - 2) * Real.exp (-Real.pi * x ^ 2)))
        (Set.Ioi 0) := by
      exact h_int_k.sub (h_int_km2.const_mul _)
    refine hcomb.congr_fun ?_ measurableSet_Ioi
    intro x _
    simp only [u', v, u, v']
    exact (deriv_gaussian_combination_pointwise hk x).symm
  have h_zero : Tendsto (fun x : ℝ => u x * v x) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ => u x * v x) := by
      have : Continuous u := by fun_prop
      have : Continuous v := by fun_prop
      fun_prop
    have h0 : u 0 * v 0 = 0 := by
      simp [u, show k - 1 ≠ 0 by omega]
    have ht : Tendsto (fun x : ℝ => u x * v x) (𝓝[>] (0 : ℝ)) (𝓝 (u 0 * v 0)) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
    simpa [h0] using ht
  have h_infty : Tendsto (fun x : ℝ => u x * v x) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ => |x| ^ (((k - 1 : ℕ) : ℝ)) * Real.exp (-Real.pi * x ^ 2))
        atTop (𝓝 0) :=
      (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact Real.pi_pos ((k - 1 : ℕ) : ℝ)).mono_left
        atTop_le_cocompact
    have hmul := hbase.const_mul (-(1 / (2 * Real.pi)))
    have heq : ∀ᶠ x : ℝ in atTop, u x * v x = -(1 / (2 * Real.pi)) *
        (|x| ^ (((k - 1 : ℕ) : ℝ)) * Real.exp (-Real.pi * x ^ 2)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have habs : |x| = x := abs_of_nonneg hx
      simp only [u, v, habs, Real.rpow_natCast]
      ring
    refine (hmul.congr' ?_).trans_eq (by simp)
    filter_upwards [heq] with x hx
    exact hx.symm
  have h := integral_Ioi_deriv_mul_eq_sub (a := 0) (a' := 0) (b' := 0)
    hu hv huv h_zero h_infty
  have hsub_int : ∫ x in Set.Ioi (0 : ℝ), (u' x * v x + u x * v' x) =
      (∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-Real.pi * x ^ 2)) -
      (((k - 1 : ℕ) : ℝ) / (2 * Real.pi)) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (k - 2) * Real.exp (-Real.pi * x ^ 2) := by
    have heq : ∫ x in Set.Ioi (0 : ℝ), (u' x * v x + u x * v' x) =
        ∫ x in Set.Ioi (0 : ℝ),
          (x ^ k * Real.exp (-Real.pi * x ^ 2) -
            (((k - 1 : ℕ) : ℝ) / (2 * Real.pi)) *
              (x ^ (k - 2) * Real.exp (-Real.pi * x ^ 2))) := by
      congr 1
      funext x
      simp only [u', v, u, v']
      exact deriv_gaussian_combination_pointwise hk x
    rw [heq]
    rw [MeasureTheory.integral_sub h_int_k (h_int_km2.const_mul _)]
    rw [MeasureTheory.integral_const_mul]
  rw [hsub_int] at h
  linarith

theorem gaussian_moment_two :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-Real.pi * x ^ 2) = 1 / (4 * Real.pi) := by
  have h := gaussian_moment_recur (k := 2) (by norm_num)
  have h0 := gaussian_moment_zero
  have h1 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1] at h
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 - 2) * Real.exp (-Real.pi * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * x ^ 2) := by
    simp
  rw [h2] at h
  rw [h, h0]
  field_simp [ne_of_gt Real.pi_pos]
  norm_num

theorem gaussian_moment_three :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-Real.pi * x ^ 2) = 1 / (2 * Real.pi ^ 2) := by
  have h := gaussian_moment_recur (k := 3) (by norm_num)
  have h1 := gaussian_moment_one
  have hc : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [hc] at h
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x ^ (3 - 2) * Real.exp (-Real.pi * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * x ^ 2) := by
    simp
  rw [h2] at h
  rw [h, h1]
  field_simp [ne_of_gt Real.pi_pos]

theorem gaussian_moment_four :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-Real.pi * x ^ 2) = 3 / (8 * Real.pi ^ 2) := by
  have h := gaussian_moment_recur (k := 4) (by norm_num)
  have h2 := gaussian_moment_two
  have hc : ((4 - 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [hc] at h
  have h3 : ∫ x in Set.Ioi (0 : ℝ), x ^ (4 - 2) * Real.exp (-Real.pi * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-Real.pi * x ^ 2) := rfl
  rw [h3] at h
  rw [h, h2]
  field_simp [ne_of_gt Real.pi_pos]
  norm_num

theorem gaussian_moment_eval :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * x ^ 2) = 1 / 2) ∧
    (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * x ^ 2) = 1 / (2 * Real.pi)) ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-Real.pi * x ^ 2) = 1 / (4 * Real.pi)) ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-Real.pi * x ^ 2) = 1 / (2 * Real.pi ^ 2)) ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-Real.pi * x ^ 2) = 3 / (8 * Real.pi ^ 2)) :=
  ⟨gaussian_moment_zero, gaussian_moment_one, gaussian_moment_two,
    gaussian_moment_three, gaussian_moment_four⟩

/-! ## Integrability and full-line integral of the weighted Gaussian -/

private lemma measurePreserving_neg_real :
    MeasurePreserving (fun x : ℝ => -x) volume volume := by
  refine ⟨?_, ?_⟩
  · exact measurable_neg
  · have h := Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)
    simpa only [neg_one_mul, abs_inv, abs_neg, abs_one, inv_one, ENNReal.ofReal_one,
      one_smul] using h

private lemma integrable_pow_mul_gaussian_K (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-Real.pi * x ^ 2)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := Real.pi) Real.pi_pos (s := (k : ℝ)) hk
  refine h.congr ?_
  filter_upwards with x
  simp [Real.rpow_natCast]

private lemma integrable_one_add_pow_four_gaussian :
    Integrable (fun x : ℝ => (1 + x ^ 4) * Real.exp (-Real.pi * x ^ 2)) := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-Real.pi * x ^ 2)) :=
    integrable_exp_neg_mul_sq Real.pi_pos
  have h4 := integrable_pow_mul_gaussian_K 4
  have hadd := h0.add h4
  refine hadd.congr ?_
  filter_upwards with x
  simp only [Pi.add_apply]
  ring

private lemma weight_pow_bound (x : ℝ) : (1 + |x|) ^ 4 ≤ 8 * (1 + x ^ 4) := by
  have hx : 0 ≤ |x| := abs_nonneg x
  have hfac : 8 * (1 + |x| ^ 4) - (1 + |x|) ^ 4 =
      (|x| - 1) ^ 2 * (7 * |x| ^ 2 + 10 * |x| + 7) := by ring
  have hnonneg : 0 ≤ (|x| - 1) ^ 2 * (7 * |x| ^ 2 + 10 * |x| + 7) := by
    have h1 : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 7 * |x| ^ 2 + 10 * |x| + 7 := by nlinarith [hx, sq_nonneg |x|]
    positivity
  have hpow : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  linarith

private lemma integrable_weighted_gaussian :
    Integrable (fun x : ℝ => (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2)) := by
  have hmaj : Integrable (fun x : ℝ => 8 * ((1 + x ^ 4) * Real.exp (-Real.pi * x ^ 2))) :=
    integrable_one_add_pow_four_gaussian.const_mul 8
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2)) volume := by
    have : Continuous (fun x : ℝ => (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2)) := by fun_prop
    exact this.aestronglyMeasurable
  refine hmaj.mono' hmeas ?_
  filter_upwards with x
  have hle : (1 + |x|) ^ 4 ≤ 8 * (1 + x ^ 4) := weight_pow_bound x
  have hexp : 0 ≤ Real.exp (-Real.pi * x ^ 2) := Real.exp_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2)
        ≤ (8 * (1 + x ^ 4)) * Real.exp (-Real.pi * x ^ 2) :=
          mul_le_mul_of_nonneg_right hle hexp
    _ = 8 * ((1 + x ^ 4) * Real.exp (-Real.pi * x ^ 2)) := by ring

private lemma integral_Iic_zero_eq_Ioi_weighted :
    ∫ x in Set.Iic (0 : ℝ), (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2) := by
  let f : ℝ → ℝ := fun x => (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2)
  have h := integral_comp_neg_Iic (c := (0 : ℝ)) (f := f)
  simp only [neg_zero] at h
  have heven : ∀ x : ℝ, f (-x) = f x := by
    intro x
    simp only [f, abs_neg, neg_sq]
  rw [show ∫ x in Set.Iic (0 : ℝ), f (-x) = ∫ x in Set.Iic (0 : ℝ), f x by
    congr 1; funext x; exact heven x] at h
  exact h

private lemma integrableOn_Iic_weighted :
    IntegrableOn (fun x : ℝ => (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2)) (Set.Iic 0) := by
  let f : ℝ → ℝ := fun x => (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2)
  have hIoi : IntegrableOn f (Set.Ioi (0 : ℝ)) := integrable_weighted_gaussian.integrableOn
  have hneg : IntegrableOn (f ∘ fun x : ℝ => -x) (Set.Ioi (0 : ℝ)) := by
    refine hIoi.congr_fun ?_ measurableSet_Ioi
    intro x _
    show f x = f (-x)
    simp only [f, abs_neg, neg_sq]
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := measurePreserving_neg_real
  have himg : IntegrableOn f ((fun x : ℝ => -x) '' Set.Ioi (0 : ℝ)) :=
    (hmp.integrableOn_image (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f)).mpr hneg
  have hset : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    rw [Set.image_neg_eq_neg, Set.neg_Ioi, neg_zero]
  rw [hset] at himg
  exact (integrableOn_Iic_iff_integrableOn_Iio (f := f) (b := (0 : ℝ))).mpr himg

private lemma integral_linear_combination_gaussian :
    ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-Real.pi * x ^ 2) =
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * x ^ 2)) +
      4 * (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * x ^ 2)) +
      6 * (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-Real.pi * x ^ 2)) +
      4 * (∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-Real.pi * x ^ 2)) +
      (∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-Real.pi * x ^ 2)) := by
  let E : ℝ → ℝ := fun x => Real.exp (-Real.pi * x ^ 2)
  let term : Fin 5 → ℝ → ℝ :=
    ![fun x => E x,
      fun x => 4 * (x * E x),
      fun x => 6 * (x ^ 2 * E x),
      fun x => 4 * (x ^ 3 * E x),
      fun x => x ^ 4 * E x]
  have hE : IntegrableOn E (Set.Ioi 0) :=
    (integrableOn_pow_mul_gaussian_Ioi 0).congr_fun (by intro x _; simp [E]) measurableSet_Ioi
  have h1 := integrableOn_pow_mul_gaussian_Ioi 1
  have h2 := integrableOn_pow_mul_gaussian_Ioi 2
  have h3 := integrableOn_pow_mul_gaussian_Ioi 3
  have h4 := integrableOn_pow_mul_gaussian_Ioi 4
  have hterm_int : ∀ i ∈ (Finset.univ : Finset (Fin 5)), IntegrableOn (term i) (Set.Ioi 0) := by
    intro i _
    fin_cases i
    · exact hE
    · show IntegrableOn (fun x : ℝ => 4 * (x * Real.exp (-Real.pi * x ^ 2))) (Set.Ioi 0)
      have h1' : IntegrableOn (fun x : ℝ => x * Real.exp (-Real.pi * x ^ 2)) (Set.Ioi 0) := by
        simpa only [pow_one] using h1
      exact h1'.const_mul 4
    · show IntegrableOn (fun x : ℝ => 6 * (x ^ 2 * Real.exp (-Real.pi * x ^ 2))) (Set.Ioi 0)
      exact h2.const_mul 6
    · show IntegrableOn (fun x : ℝ => 4 * (x ^ 3 * Real.exp (-Real.pi * x ^ 2))) (Set.Ioi 0)
      exact h3.const_mul 4
    · show IntegrableOn (fun x : ℝ => x ^ 4 * Real.exp (-Real.pi * x ^ 2)) (Set.Ioi 0)
      exact h4
  have hsum_fun : ∀ x : ℝ, (∑ i : Fin 5, term i x) = (1 + x) ^ 4 * E x := by
    intro x
    simp only [Fin.sum_univ_five]
    change E x + 4 * (x * E x) + 6 * (x ^ 2 * E x) + 4 * (x ^ 3 * E x) + x ^ 4 * E x =
      (1 + x) ^ 4 * E x
    ring
  have hfun_eq : (fun x : ℝ => (1 + x) ^ 4 * Real.exp (-Real.pi * x ^ 2)) =
      fun x : ℝ => ∑ i : Fin 5, term i x := by
    funext x
    rw [hsum_fun x]
  rw [hfun_eq]
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ) (f := term) (hf := hterm_int)]
  rw [Fin.sum_univ_five]
  simp only [term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e0 : ∫ x in Set.Ioi (0 : ℝ), E x = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * x ^ 2) := rfl
  have e1 : ∫ x in Set.Ioi (0 : ℝ), 4 * (x * E x) =
      4 * ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * x ^ 2) := by
    rw [MeasureTheory.integral_const_mul]
  have e2 : ∫ x in Set.Ioi (0 : ℝ), 6 * (x ^ 2 * E x) =
      6 * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-Real.pi * x ^ 2) := by
    rw [MeasureTheory.integral_const_mul]
  have e3 : ∫ x in Set.Ioi (0 : ℝ), 4 * (x ^ 3 * E x) =
      4 * ∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-Real.pi * x ^ 2) := by
    rw [MeasureTheory.integral_const_mul]
  have e4 : ∫ x in Set.Ioi (0 : ℝ), x ^ 4 * E x =
      ∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-Real.pi * x ^ 2) := rfl
  rw [e0, e1, e2, e3, e4]

theorem weighted_gaussian_integral_bound :
    ∫ x : ℝ, (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2) ≤ 4 := by
  let f : ℝ → ℝ := fun x => (1 + |x|) ^ 4 * Real.exp (-Real.pi * x ^ 2)
  have hIoi : IntegrableOn f (Set.Ioi (0 : ℝ)) := integrable_weighted_gaussian.integrableOn
  have hIic : IntegrableOn f (Set.Iic (0 : ℝ)) := integrableOn_Iic_weighted
  have hsplit := integral_Iic_add_Ioi (b := (0 : ℝ)) hIic hIoi
  have heq : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    simpa [f] using integral_Iic_zero_eq_Ioi_weighted
  have hfull : ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [← hsplit, heq]
    ring
  have hhalf : ∫ x in Set.Ioi (0 : ℝ), f x ≤ 2 := by
    have heq_on : Set.EqOn f (fun x : ℝ => (1 + x) ^ 4 * Real.exp (-Real.pi * x ^ 2))
        (Set.Ioi (0 : ℝ)) := by
      intro x hx
      have hx0 : 0 < x := hx
      simp [f, abs_of_pos hx0]
    have hconv : ∫ x in Set.Ioi (0 : ℝ), f x =
        ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-Real.pi * x ^ 2) :=
      integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi heq_on)
    rw [hconv, integral_linear_combination_gaussian]
    rw [gaussian_moment_zero, gaussian_moment_one, gaussian_moment_two,
      gaussian_moment_three, gaussian_moment_four]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by
      nlinarith [show (3 : ℝ) < Real.pi by linarith [pi_bounds.1]]
    have h1 : 4 * (1 / (2 * Real.pi)) = 2 / Real.pi := by
      field_simp [ne_of_gt hpi_pos]
      norm_num
    have h2 : 6 * (1 / (4 * Real.pi)) = 3 / (2 * Real.pi) := by
      field_simp [ne_of_gt hpi_pos]
      norm_num
    have h3 : 4 * (1 / (2 * Real.pi ^ 2)) = 2 / Real.pi ^ 2 := by
      field_simp [ne_of_gt hpi_pos]
      norm_num
    rw [h1, h2, h3]
    have hb1 : 2 / Real.pi ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hpi_pos (by norm_num)]
      nlinarith
    have hb2 : 3 / (2 * Real.pi) ≤ 3 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hb3 : 2 / Real.pi ^ 2 ≤ 2 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hpi2]
    have hb4 : 3 / (8 * Real.pi ^ 2) ≤ 3 / 72 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hpi2]
    linarith
  rw [hfull]
  linarith

/-! ## Weighted discrete Gaussian tail bound -/

private lemma exp_twelve_pi_ge_thirtytwo : (32 : ℝ) ≤ Real.exp (12 * Real.pi) := by
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [pi_bounds.1]
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : (12 : ℝ) ≤ 12 * Real.pi := by nlinarith
  have h2 : Real.exp 12 ≤ Real.exp (12 * Real.pi) := Real.exp_le_exp.mpr h1
  have h3 : Real.exp 12 = (Real.exp 1) ^ 12 := by
    have h := Real.exp_nat_mul (1 : ℝ) 12
    have h12 : ((12 : ℕ) : ℝ) * 1 = 12 := by norm_num
    rwa [h12] at h
  have hpow : (32 : ℝ) ≤ (Real.exp 1) ^ 12 := by
    have h2' : (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := by
      exact pow_le_pow_left₀ (a := (2 : ℝ)) (by norm_num) he1.le 12
    norm_num at h2' ⊢
    linarith
  calc
    (32 : ℝ) ≤ (Real.exp 1) ^ 12 := hpow
    _ = Real.exp 12 := h3.symm
    _ ≤ Real.exp (12 * Real.pi) := h2

theorem weighted_gaussian_tail_bound_two {K : ℝ} (hK : 2 ≤ K) :
    (Summable fun n : ℕ => (n + 1 : ℝ) ^ 4 * Real.exp (-Real.pi * ((n + 1 : ℝ) * K) ^ 2)) ∧
    ∑' n : ℕ, (n + 1 : ℝ) ^ 4 * Real.exp (-Real.pi * ((n + 1 : ℝ) * K) ^ 2) ≤
      2 * Real.exp (-Real.pi * K ^ 2) := by
  let a : ℕ → ℝ := fun n => (n : ℝ) + 1
  let E : ℕ → ℝ := fun n => Real.exp (-Real.pi * (a n * K) ^ 2)
  let t : ℕ → ℝ := fun n => (a n) ^ 4 * E n
  change (Summable t) ∧ ∑' n : ℕ, t n ≤ 2 * Real.exp (-Real.pi * K ^ 2)
  have hE_nonneg : ∀ n : ℕ, 0 ≤ E n := fun n => Real.exp_nonneg _
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [a]
    linarith
  have ht_nonneg : ∀ n : ℕ, 0 ≤ t n := by
    intro n
    exact mul_nonneg (pow_nonneg (ha_nonneg n) 4) (hE_nonneg n)
  have hexp_small : (16 : ℝ) * Real.exp (-(12 * Real.pi)) ≤ 1 / 2 := by
    have h := exp_twelve_pi_ge_thirtytwo
    have hpos : 0 < Real.exp (12 * Real.pi) := Real.exp_pos _
    have hinv : Real.exp (-(12 * Real.pi)) = (Real.exp (12 * Real.pi))⁻¹ := by
      rw [Real.exp_neg]
    rw [hinv]
    have : (Real.exp (12 * Real.pi))⁻¹ ≤ (32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
    linarith
  have hK2 : (4 : ℝ) ≤ K ^ 2 := by nlinarith
  have hKpos : 0 ≤ K := by linarith
  have hstep : ∀ n : ℕ, t (n + 1) ≤ (1 / 2) * t n := by
    intro n
    have ha1 : 1 ≤ a n := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      simp only [a]
      linarith
    have ha_succ : a (n + 1) = a n + 1 := by
      simp only [a]
      push_cast
      ring
    have hpow : (a (n + 1)) ^ 4 ≤ 16 * (a n) ^ 4 := by
      rw [ha_succ]
      have hle : a n + 1 ≤ 2 * a n := by linarith
      calc
        (a n + 1) ^ 4 ≤ (2 * a n) ^ 4 := pow_le_pow_left₀ (by linarith) hle 4
        _ = 16 * (a n) ^ 4 := by ring
    have hprod : (12 : ℝ) ≤ (2 * a n + 1) * K ^ 2 := by
      have h2a : (3 : ℝ) ≤ 2 * a n + 1 := by linarith
      have h := mul_le_mul h2a hK2 (by norm_num : (0 : ℝ) ≤ 4) (by linarith)
      norm_num at h ⊢
      exact h
    have hpi_prod : 12 * Real.pi ≤ Real.pi * ((2 * a n + 1) * K ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hprod (le_of_lt Real.pi_pos)
      simpa [mul_comm] using h
    have hE_succ : E (n + 1) = E n * Real.exp (-(Real.pi * ((2 * a n + 1) * K ^ 2))) := by
      simp only [E]
      have harg : -Real.pi * (a (n + 1) * K) ^ 2 =
          -Real.pi * (a n * K) ^ 2 + (-(Real.pi * ((2 * a n + 1) * K ^ 2))) := by
        rw [ha_succ]
        ring
      rw [harg, Real.exp_add]
    have hsmall : Real.exp (-(Real.pi * ((2 * a n + 1) * K ^ 2))) ≤ Real.exp (-(12 * Real.pi)) := by
      apply Real.exp_le_exp.mpr
      linarith [hpi_prod]
    calc
      t (n + 1) = (a (n + 1)) ^ 4 * (E n * Real.exp (-(Real.pi * ((2 * a n + 1) * K ^ 2)))) := by
        simp only [t, hE_succ]
      _ = ((a (n + 1)) ^ 4 * E n) * Real.exp (-(Real.pi * ((2 * a n + 1) * K ^ 2))) := by ring
      _ ≤ ((16 * (a n) ^ 4) * E n) * Real.exp (-(12 * Real.pi)) := by
            have hleft : (a (n + 1)) ^ 4 * E n ≤ (16 * (a n) ^ 4) * E n :=
              mul_le_mul_of_nonneg_right hpow (hE_nonneg n)
            exact mul_le_mul hleft hsmall (Real.exp_nonneg _)
              (mul_nonneg (by positivity) (hE_nonneg n))
      _ = (16 * Real.exp (-(12 * Real.pi))) * ((a n) ^ 4 * E n) := by ring
      _ ≤ (1 / 2) * ((a n) ^ 4 * E n) :=
            mul_le_mul_of_nonneg_right hexp_small
              (mul_nonneg (by positivity) (hE_nonneg n))
  have hbound_pow : ∀ n : ℕ, t n ≤ (1 / 2) ^ n * t 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          t (n + 1) ≤ (1 / 2) * t n := hstep n
          _ ≤ (1 / 2) * ((1 / 2) ^ n * t 0) := by gcongr
          _ = (1 / 2) ^ (n + 1) * t 0 := by ring
  have hgeom : Summable (fun n : ℕ => (1 / 2) ^ n * t 0) := by
    have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_abs_lt_one (by norm_num)
    exact hg.mul_right (t 0)
  have ht_sum : Summable t :=
    Summable.of_nonneg_of_le (fun n => ht_nonneg n) (fun n => hbound_pow n) hgeom
  refine ⟨ht_sum, ?_⟩
  have hle := ht_sum.tsum_le_tsum (fun n => hbound_pow n) hgeom
  have hgeom_sum : ∑' n : ℕ, (1 / 2) ^ n * t 0 = 2 * t 0 := by
    rw [tsum_mul_right]
    rw [tsum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)]
    norm_num
  have ht0 : t 0 = Real.exp (-Real.pi * K ^ 2) := by
    simp only [t, E, a]
    norm_num
  calc
    ∑' n : ℕ, t n ≤ ∑' n : ℕ, (1 / 2) ^ n * t 0 := hle
    _ = 2 * t 0 := hgeom_sum
    _ = 2 * Real.exp (-Real.pi * K ^ 2) := by rw [ht0]

theorem weighted_gaussian_tail_bound {K : ℝ} (hK : 2 ≤ K) :
    ∑' n : ℕ, (n + 1 : ℝ) ^ 4 * Real.exp (-Real.pi * ((n + 1 : ℝ) * K) ^ 2) ≤
      4 * Real.exp (-Real.pi * K ^ 2) := by
  have h := weighted_gaussian_tail_bound_two hK
  have hexp : 0 ≤ Real.exp (-Real.pi * K ^ 2) := Real.exp_nonneg _
  linarith [h.2]

/-! ## Exact 1D discrete Fourier Gaussian-delta representation -/

def deltaAtoms (m : ℤ) (K : ℕ) : List GaussianAtom :=
  (List.range K).map (fun (j : ℕ) => ⟨(((1 : ℝ) / (K : ℝ)) : ℂ), 1, (m : ℝ), (j : ℝ) / (K : ℝ)⟩)

private lemma list_sum_map_range {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp [add_comm]

private lemma list_map_map_general {α β γ : Type*} (g : β → γ) (f : α → β) (l : List α) :
    (l.map f).map g = l.map (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]

private lemma evalAtoms_flatMap {α : Type*} (l : List α) (f : α → List GaussianAtom) (z : ℤ) :
    evalAtoms (l.flatMap f) z = (l.map (fun a => evalAtoms (f a) z)).sum := by
  unfold evalAtoms
  induction l with
  | nil => simp
  | cons a l ih =>
      have hmap : (List.flatMap f (a :: l)).map (fun a => evalAtom a z) =
          ((f a).map (fun a => evalAtom a z)) ++
            ((l.flatMap f).map (fun a => evalAtom a z)) := by
        rw [List.flatMap_cons, List.map_append]
      rw [hmap, List.sum_append, ih]
      simp

private lemma evalAtom_deltaAtoms_formula {m : ℤ} {K : ℕ} (hK : 0 < K) (z : ℤ) (j : ℕ) :
    evalAtom (⟨(((1 : ℝ) / (K : ℝ)) : ℂ), 1, (m : ℝ), (j : ℝ) / (K : ℝ)⟩ : GaussianAtom) z =
      (((1 : ℝ) / (K : ℝ)) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (((z - m : ℤ) : ℂ)) ^ 2) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((z - m : ℤ) : ℂ)) / (K : ℂ))) ^ j := by
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hK)
  unfold evalAtom
  push_cast
  rw [← Complex.exp_nat_mul]
  conv_rhs =>
    rw [mul_assoc]
    rw [← Complex.exp_add]
  have harg :
      -(Real.pi : ℂ) * 1 * ((z : ℂ) - (m : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) / (K : ℂ)) * ((z : ℂ) - (m : ℂ)) =
        -(Real.pi : ℂ) * ((z : ℂ) - (m : ℂ)) ^ 2 +
          (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((z : ℂ) - (m : ℂ)) / (K : ℂ)) := by
    simp only [div_eq_mul_inv]
    ring
  rw [harg]

private lemma delta_exp_ratio_eq_one_iff {m : ℤ} {K : ℕ} (hK : 0 < K) (z : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((z - m : ℤ) : ℂ)) / (K : ℂ)) = 1 ↔
      (K : ℤ) ∣ (z - m) := by
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hK)
  have hKz : (K : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hK)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hn' : (2 * (Real.pi : ℂ) * Complex.I) * (((z - m : ℤ) : ℂ) / (K : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
      calc
        (2 * (Real.pi : ℂ) * Complex.I) * (((z - m : ℤ) : ℂ) / (K : ℂ))
            = (2 * (Real.pi : ℂ) * Complex.I * ((z - m : ℤ) : ℂ)) / (K : ℂ) := by
              field_simp [hKc]
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
    have hdiv : ((z - m : ℤ) : ℂ) / (K : ℂ) = (n : ℂ) := mul_left_cancel₀ h2pi hn'
    have hw : ((z - m : ℤ) : ℂ) = (n : ℂ) * (K : ℂ) := by
      rw [← div_mul_cancel₀ ((z - m : ℤ) : ℂ) hKc, hdiv]
    have hw_int : ((z - m : ℤ) : ℂ) = ((n * (K : ℤ) : ℤ) : ℂ) := by
      rw [hw]
      push_cast
      ring
    have hd : z - m = n * (K : ℤ) := by
      exact_mod_cast hw_int
    exact ⟨n, by rw [hd]; ring⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hw : ((z - m : ℤ) : ℂ) = (K : ℂ) * (n : ℂ) := by
      rw [show z - m = (K : ℤ) * n from hn]
      push_cast
      ring
    rw [hw]
    field_simp [hKc]

theorem discrete_fourier_delta_eval {m : ℤ} {K : ℕ} (hK : 1 ≤ K) (z : ℤ) :
    evalAtoms (deltaAtoms m K) z =
      if (K : ℤ) ∣ (z - m) then
        (Real.exp (-Real.pi * ((z - m : ℤ) : ℝ) ^ 2) : ℂ)
      else 0 := by
  have hKpos : 0 < K := by omega
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hKpos)
  let w : ℂ := ((z - m : ℤ) : ℂ)
  let E : ℂ := Complex.exp (-(Real.pi : ℂ) * w ^ 2)
  let q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w / (K : ℂ))
  have hmap : (deltaAtoms m K).map (fun a => evalAtom a z) =
      (List.range K).map (fun (j : ℕ) => evalAtom
        (⟨(((1 : ℝ) / (K : ℝ)) : ℂ), 1, (m : ℝ), (j : ℝ) / (K : ℝ)⟩ : GaussianAtom) z) := by
    unfold deltaAtoms
    exact list_map_map_general (fun a => evalAtom a z)
      (fun (j : ℕ) => ⟨(((1 : ℝ) / (K : ℝ)) : ℂ), 1, (m : ℝ), (j : ℝ) / (K : ℝ)⟩) (List.range K)
  have hterm : ∀ j ∈ Finset.range K,
      evalAtom (⟨(((1 : ℝ) / (K : ℝ)) : ℂ), 1, (m : ℝ), (j : ℝ) / (K : ℝ)⟩ : GaussianAtom) z =
        (((1 : ℝ) / (K : ℝ)) : ℂ) * E * q ^ j := by
    intro j _
    rw [evalAtom_deltaAtoms_formula hKpos z j]
  have hsum : evalAtoms (deltaAtoms m K) z =
      (((1 : ℝ) / (K : ℝ)) : ℂ) * E * ∑ j ∈ Finset.range K, q ^ j := by
    unfold evalAtoms
    rw [hmap, list_sum_map_range]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.mul_sum]
  have hqK : q ^ K = 1 := by
    simp only [q]
    rw [← Complex.exp_nat_mul]
    have harg : (K : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * w / (K : ℂ)) =
        ((z - m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [show w = ((z - m : ℤ) : ℂ) from rfl]
      field_simp [hKc]
    rw [harg]
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Complex.exp_int_mul_two_pi_mul_I (z - m))
  have hgeom : (∑ j ∈ Finset.range K, q ^ j) = if q = 1 then (K : ℂ) else 0 := by
    by_cases hq : q = 1
    · simp [hq]
    · have hg := geom_sum_eq hq K
      rw [hg, hqK]
      simp [hq]
  have hE : E = (Real.exp (-Real.pi * ((z - m : ℤ) : ℝ) ^ 2) : ℂ) := by
    simp only [E, w]
    have hwreal : ((z - m : ℤ) : ℂ) = ((((z - m : ℤ) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hwreal]
    rw [show -(Real.pi : ℂ) * ((((z - m : ℤ) : ℝ)) : ℂ) ^ 2 =
        ((-Real.pi * ((z - m : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_exp _).symm
  have hdiv := delta_exp_ratio_eq_one_iff (m := m) hKpos z
  rw [hsum, hgeom]
  by_cases hd : (K : ℤ) ∣ (z - m)
  · have hq1 : q = 1 := hdiv.mpr hd
    rw [hE]
    simp only [hq1, hd, ite_true]
    field_simp [hKc]
    norm_num
  · have hq1 : q ≠ 1 := fun h => hd (hdiv.mp h)
    simp [hq1, hd]

theorem discrete_fourier_delta_eval_self {m : ℤ} {K : ℕ} (hK : 1 ≤ K) :
    evalAtoms (deltaAtoms m K) m = 1 := by
  rw [discrete_fourier_delta_eval hK m]
  simp

theorem discrete_fourier_delta_eval_off {m : ℤ} {K : ℕ} (hK : 1 ≤ K) {z : ℤ}
    (hnd : ¬ (K : ℤ) ∣ (z - m)) :
    evalAtoms (deltaAtoms m K) z = 0 := by
  rw [discrete_fourier_delta_eval hK z]
  simp [hnd]

theorem discrete_fourier_delta_eval_shift {m : ℤ} {K : ℕ} (hK : 1 ≤ K) (n : ℤ) :
    ‖evalAtoms (deltaAtoms m K) (m + n * (K : ℤ))‖ =
      Real.exp (-Real.pi * ((n : ℝ) * (K : ℝ)) ^ 2) := by
  have hd : (K : ℤ) ∣ (m + n * (K : ℤ) - m) := ⟨n, by ring⟩
  rw [discrete_fourier_delta_eval hK]
  simp only [hd, ite_true]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  congr 1
  push_cast
  ring

/-! ## Weighted ℓ¹ error of the discrete Fourier delta -/

private lemma norm_deltaAtoms_error {m : ℤ} {K : ℕ} (hK : 1 ≤ K) (z : ℤ) :
    ‖evalAtoms (deltaAtoms m K) z - (if z = m then (1 : ℂ) else 0)‖ =
      if (K : ℤ) ∣ (z - m) ∧ z ≠ m then
        Real.exp (-Real.pi * ((z - m : ℤ) : ℝ) ^ 2)
      else 0 := by
  by_cases hzm : z = m
  · subst hzm
    simp [discrete_fourier_delta_eval_self hK]
  · by_cases hd : (K : ℤ) ∣ (z - m)
    · rw [discrete_fourier_delta_eval hK z]
      have hcond : (K : ℤ) ∣ (z - m) ∧ z ≠ m := ⟨hd, hzm⟩
      rw [ite_eq_left hd, ite_eq_left hcond, ite_eq_right hzm, sub_zero]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    · rw [discrete_fourier_delta_eval hK z]
      have hcond : ¬ ((K : ℤ) ∣ (z - m) ∧ z ≠ m) := fun h => hd h.1
      rw [ite_eq_right hd, ite_eq_right hcond, ite_eq_right hzm]
      simp

private lemma boxWeight_nonneg (B : ℕ) (z : ℤ) : 0 ≤ boxWeight B z := by
  unfold boxWeight
  positivity

private lemma boxWeight_shift_le_general {B : ℕ} (hB : 16 ≤ B) (m : ℤ) {K : ℕ} {n : ℤ}
    (hn : n ≠ 0) :
    boxWeight B (m + n * (K : ℤ)) ≤
      |(n : ℝ)| ^ 4 * (1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ)) ^ 4 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have h := Int.one_le_abs hn
    have hcast : ((|n| : ℤ) : ℝ) = |(n : ℝ)| := Int.cast_abs
    rw [← hcast]
    exact_mod_cast h
  have hcast : (((m + n * (K : ℤ)) : ℤ) : ℝ) = (m : ℝ) + (n : ℝ) * (K : ℝ) := by
    push_cast
    ring
  have habs : |(((m + n * (K : ℤ)) : ℤ) : ℝ)| ≤ |(m : ℝ)| + |(n : ℝ)| * (K : ℝ) := by
    rw [hcast]
    calc
      |(m : ℝ) + (n : ℝ) * (K : ℝ)| ≤ |(m : ℝ)| + |(n : ℝ) * (K : ℝ)| := abs_add_le _ _
      _ = |(m : ℝ)| + |(n : ℝ)| * (K : ℝ) := by
            rw [abs_mul, abs_of_nonneg hK0]
  have hmain : 1 + |(((m + n * (K : ℤ)) : ℤ) : ℝ)| / (B : ℝ) ≤
      |(n : ℝ)| * (1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ)) := by
    have hL : 1 + |(((m + n * (K : ℤ)) : ℤ) : ℝ)| / (B : ℝ) ≤
        1 + (|(m : ℝ)| + |(n : ℝ)| * (K : ℝ)) / (B : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right habs (le_of_lt hBpos)
      linarith
    have hR : 1 + (|(m : ℝ)| + |(n : ℝ)| * (K : ℝ)) / (B : ℝ) ≤
        |(n : ℝ)| * (1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ)) := by
      have hbase : (B : ℝ) + |(m : ℝ)| ≤
          |(n : ℝ)| * (B : ℝ) + |(n : ℝ)| * |(m : ℝ)| := by
        have hsub : 0 ≤ (|(n : ℝ)| - 1) * ((B : ℝ) + |(m : ℝ)|) :=
          mul_nonneg (sub_nonneg.mpr hn1) (by positivity)
        nlinarith
      have hnum : (B : ℝ) + |(m : ℝ)| + |(n : ℝ)| * (K : ℝ) ≤
          |(n : ℝ)| * (B : ℝ) + |(n : ℝ)| * |(m : ℝ)| + |(n : ℝ)| * (K : ℝ) := by
        linarith
      have hlhs : 1 + (|(m : ℝ)| + |(n : ℝ)| * (K : ℝ)) / (B : ℝ) =
          ((B : ℝ) + |(m : ℝ)| + |(n : ℝ)| * (K : ℝ)) / (B : ℝ) := by
        field_simp [ne_of_gt hBpos]
        ring
      have hrhs : |(n : ℝ)| * (1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ)) =
          (|(n : ℝ)| * (B : ℝ) + |(n : ℝ)| * |(m : ℝ)| + |(n : ℝ)| * (K : ℝ)) /
            (B : ℝ) := by
        field_simp [ne_of_gt hBpos]
      rw [hlhs, hrhs, div_le_div_iff_of_pos_right hBpos]
      exact hnum
    exact le_trans hL hR
  calc
    boxWeight B (m + n * (K : ℤ)) =
        (1 + |(((m + n * (K : ℤ)) : ℤ) : ℝ)| / (B : ℝ)) ^ 4 := rfl
    _ ≤ (|(n : ℝ)| * (1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hmain 4
    _ = |(n : ℝ)| ^ 4 * (1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ)) ^ 4 := by ring

private def deltaGridWeighted (B : ℕ) (m : ℤ) (K : ℕ) : ℤ → ℝ :=
  fun n => if n = 0 then 0 else
    boxWeight B (m + n * (K : ℤ)) * Real.exp (-Real.pi * ((n : ℝ) * (K : ℝ)) ^ 2)

private lemma deltaGridWeighted_summable_and_bound {B : ℕ} (hB : 16 ≤ B) (m : ℤ)
    {K : ℕ} (hK : 2 ≤ K) :
    Summable (deltaGridWeighted B m K) ∧
    ∑' n : ℤ, deltaGridWeighted B m K n ≤
      8 * (1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ)) ^ 4 *
        Real.exp (-Real.pi * (K : ℝ) ^ 2) := by
  let Kℝ : ℝ := (K : ℝ)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hKℝ : (2 : ℝ) ≤ Kℝ := by
    dsimp [Kℝ]
    exact_mod_cast hK
  let C : ℝ := 1 + |(m : ℝ)| / (B : ℝ) + Kℝ / (B : ℝ)
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ |(m : ℝ)| / (B : ℝ) := div_nonneg (abs_nonneg _) (le_of_lt hBpos)
    have h2 : 0 ≤ Kℝ / (B : ℝ) := div_nonneg (by linarith) (le_of_lt hBpos)
    linarith
  let G : ℤ → ℝ := fun n => |(n : ℝ)| ^ 4 * Real.exp (-Real.pi * ((n : ℝ) * Kℝ) ^ 2)
  let f : ℕ → ℝ := fun n =>
    ((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) * Kℝ) ^ 2)
  have hf_sum : Summable f := by
    simpa [f, Kℝ] using (weighted_gaussian_tail_bound_two hKℝ).1
  have hf_bound : ∑' n : ℕ, f n ≤ 2 * Real.exp (-Real.pi * Kℝ ^ 2) := by
    simpa [f, Kℝ] using (weighted_gaussian_tail_bound_two hKℝ).2
  have hGsucc : ∀ n : ℕ, G ((n : ℤ) + 1) = f n := by
    intro n
    dsimp [G, f]
    have hcast : ((((n : ℤ) + 1 : ℤ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, abs_of_nonneg (by positivity)]
  have hGneg : ∀ n : ℕ, G (-((n : ℤ) + 1)) = f n := by
    intro n
    dsimp [G, f]
    have hcast : (((-((n : ℤ) + 1) : ℤ) : ℝ)) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hexp : (-((n + 1 : ℕ) : ℝ) * Kℝ) ^ 2 = (((n + 1 : ℕ) : ℝ) * Kℝ) ^ 2 := by ring
    rw [hcast, abs_neg, abs_of_nonneg (by positivity), hexp]
  have hG0 : G 0 = 0 := by simp [G]
  have hGadd : Summable (fun n : ℕ => G ((n : ℤ) + 1)) := by
    have hfeq : (fun n : ℕ => G ((n : ℤ) + 1)) = f := funext hGsucc
    rw [hfeq]
    exact hf_sum
  have hGnegSum : Summable (fun n : ℕ => G (-((n : ℤ) + 1))) := by
    have hfeq : (fun n : ℕ => G (-((n : ℤ) + 1))) = f := funext hGneg
    rw [hfeq]
    exact hf_sum
  have hGtsum : ∑' n : ℤ, G n = 2 * ∑' n : ℕ, f n := by
    have hsplit := tsum_of_add_one_of_neg_add_one hGadd hGnegSum
    have h1 : (∑' n : ℕ, G ((n : ℤ) + 1)) = ∑' n : ℕ, f n := tsum_congr hGsucc
    have h2 : (∑' n : ℕ, G (-((n : ℤ) + 1))) = ∑' n : ℕ, f n := tsum_congr hGneg
    rw [hsplit, h1, h2, hG0]
    ring
  have hGsum : Summable G := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · have htail : Summable (fun n : ℕ => G ((n + 1 : ℕ) : ℤ)) := by
        convert hGadd using 1
        funext n
        push_cast
        ring
      exact (summable_nat_add_iff 1).mp htail
    · have htail : Summable (fun n : ℕ => G (-((n + 1 : ℕ) : ℤ))) := by
        convert hGnegSum using 1
        funext n
        push_cast
        ring
      exact (summable_nat_add_iff 1).mp htail
  have hle : ∀ n : ℤ, deltaGridWeighted B m K n ≤ C ^ 4 * G n := by
    intro n
    by_cases hn : n = 0
    · simp [deltaGridWeighted, hn, G]
    · simp only [deltaGridWeighted, hn, ite_false]
      have hbw := boxWeight_shift_le_general hB m (K := K) hn
      have hbw' : boxWeight B (m + n * (K : ℤ)) ≤ |(n : ℝ)| ^ 4 * C ^ 4 := by
        simpa [C, Kℝ] using hbw
      have hexp_nonneg : 0 ≤ Real.exp (-Real.pi * ((n : ℝ) * (K : ℝ)) ^ 2) :=
        Real.exp_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hbw' hexp_nonneg
      have h2 : |(n : ℝ)| ^ 4 * C ^ 4 * Real.exp (-Real.pi * ((n : ℝ) * (K : ℝ)) ^ 2) =
          C ^ 4 * G n := by
        dsimp [G, Kℝ]
        ring
      calc
        boxWeight B (m + n * (K : ℤ)) * Real.exp (-Real.pi * ((n : ℝ) * (K : ℝ)) ^ 2)
            ≤ (|(n : ℝ)| ^ 4 * C ^ 4) *
                Real.exp (-Real.pi * ((n : ℝ) * (K : ℝ)) ^ 2) := h1
        _ = C ^ 4 * G n := h2
  have hGmul : Summable (fun n : ℤ => C ^ 4 * G n) := hGsum.mul_left (C ^ 4)
  have hgrid_sum : Summable (deltaGridWeighted B m K) := by
    refine Summable.of_nonneg_of_le ?_ (fun n => hle n) hGmul
    intro n
    by_cases hn : n = 0
    · simp [deltaGridWeighted, hn]
    · simp only [deltaGridWeighted, hn, ite_false]
      exact mul_nonneg (boxWeight_nonneg B _) (Real.exp_nonneg _)
  constructor
  · exact hgrid_sum
  · calc
      ∑' n : ℤ, deltaGridWeighted B m K n
          ≤ ∑' n : ℤ, C ^ 4 * G n :=
            Summable.tsum_le_tsum hle hgrid_sum hGmul
      _ = C ^ 4 * ∑' n : ℤ, G n := by rw [tsum_mul_left]
      _ = C ^ 4 * (2 * ∑' n : ℕ, f n) := by rw [hGtsum]
      _ ≤ C ^ 4 * (2 * (2 * Real.exp (-Real.pi * Kℝ ^ 2))) := by
            gcongr
      _ = 4 * C ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2) := by
            dsimp [Kℝ]
            ring
      _ ≤ 8 * C ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2) := by
            have hC4 : 0 ≤ C ^ 4 := pow_nonneg hCnonneg 4
            have hexp : 0 ≤ Real.exp (-Real.pi * (K : ℝ) ^ 2) := Real.exp_nonneg _
            have hprod : 0 ≤ C ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2) :=
              mul_nonneg hC4 hexp
            nlinarith

private def deltaErrorWeighted (B : ℕ) (m : ℤ) (K : ℕ) : ℤ → ℝ :=
  fun z => boxWeight B z *
    ‖evalAtoms (deltaAtoms m K) z - (if z = m then (1 : ℂ) else 0)‖

private lemma deltaErrorWeighted_eq_grid {B : ℕ} (hB : 16 ≤ B) {m : ℤ}
    {K : ℕ} (hK : 2 ≤ K) :
    Summable (deltaErrorWeighted B m K) ∧
    ∑' z : ℤ, deltaErrorWeighted B m K z = ∑' n : ℤ, deltaGridWeighted B m K n := by
  have hK1 : 1 ≤ K := by omega
  have hKz : (K : ℤ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  let S : Set ℤ := {z : ℤ | ∃ n : ℤ, z = m + n * (K : ℤ)}
  have hsupp : Function.support (deltaErrorWeighted B m K) ⊆ S := by
    intro z hz
    by_contra hnot
    have hzm : z ≠ m := by
      intro h
      apply hnot
      exact ⟨0, by rw [h]; ring⟩
    have hnd : ¬ (K : ℤ) ∣ (z - m) := by
      intro hd
      rcases hd with ⟨q, hq⟩
      apply hnot
      have hz' : z = m + (K : ℤ) * q := by linarith
      exact ⟨q, by rw [hz']; ring⟩
    have hzero : deltaErrorWeighted B m K z = 0 := by
      unfold deltaErrorWeighted
      rw [norm_deltaAtoms_error hK1 z]
      simp [hnd, hzm]
    exact hz hzero
  let φ : ℤ → S := fun n => ⟨m + n * (K : ℤ), ⟨n, rfl⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro n1 n2 h
    have hval : m + n1 * (K : ℤ) = m + n2 * (K : ℤ) := congrArg Subtype.val h
    have hmul : n1 * (K : ℤ) = n2 * (K : ℤ) := by linarith
    exact mul_right_cancel₀ hKz hmul
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨z, n, hz⟩
    refine ⟨n, ?_⟩
    apply Subtype.ext
    show m + n * (K : ℤ) = z
    exact hz.symm
  let e : ℤ ≃ S := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hcompose : ∀ n : ℤ, deltaErrorWeighted B m K (e n) = deltaGridWeighted B m K n := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hval : (e 0 : ℤ) = m := by
        show m + (0 : ℤ) * (K : ℤ) = m
        simp
      have hself : evalAtoms (deltaAtoms m K) m = 1 := discrete_fourier_delta_eval_self hK1
      unfold deltaErrorWeighted deltaGridWeighted
      rw [hval]
      simp [hself]
    · have hval : (e n : ℤ) = m + n * (K : ℤ) := rfl
      have hne : (e n : ℤ) ≠ m := by
        rw [hval]
        intro h
        have hmul : n * (K : ℤ) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hn0 | hK0
        · exact hn hn0
        · exact hKz hK0
      have hd : (K : ℤ) ∣ ((e n : ℤ) - m) := by
        refine ⟨n, ?_⟩
        rw [hval]
        ring
      have hdelta : (((e n : ℤ) - m : ℤ) : ℝ) = (n : ℝ) * (K : ℝ) := by
        rw [hval]
        push_cast
        ring
      have hcond : (K : ℤ) ∣ ((e n : ℤ) - m) ∧ (e n : ℤ) ≠ m := ⟨hd, hne⟩
      unfold deltaErrorWeighted deltaGridWeighted
      rw [norm_deltaAtoms_error hK1 (e n), ite_eq_left hcond, ite_eq_right hn]
      rw [hdelta, hval]
  have hgrid := deltaGridWeighted_summable_and_bound hB m hK
  have hsum_eq : ∑' z : ℤ, deltaErrorWeighted B m K z =
      ∑' n : ℤ, deltaGridWeighted B m K n := by
    calc
      ∑' z : ℤ, deltaErrorWeighted B m K z
          = ∑' z : S, deltaErrorWeighted B m K z :=
            (tsum_subtype_eq_of_support_subset hsupp).symm
      _ = ∑' n : ℤ, deltaErrorWeighted B m K (e n) :=
            (Equiv.tsum_eq e (fun z : S => deltaErrorWeighted B m K (z : ℤ))).symm
      _ = ∑' n : ℤ, deltaGridWeighted B m K n := tsum_congr hcompose
  have hSsum : Summable (fun z : S => deltaErrorWeighted B m K z) := by
    have hcomp' : (fun z : S => deltaErrorWeighted B m K (z : ℤ)) ∘ e =
        deltaGridWeighted B m K := by
      funext n
      exact hcompose n
    have hcomp_sum' : Summable ((fun z : S => deltaErrorWeighted B m K (z : ℤ)) ∘ e) := by
      rw [hcomp']
      exact hgrid.1
    exact (Equiv.summable_iff e (f := fun z : S => deltaErrorWeighted B m K (z : ℤ))).mp
      hcomp_sum'
  have hsum : Summable (deltaErrorWeighted B m K) := by
    have hHas : HasSum (fun z : S => deltaErrorWeighted B m K z)
        (∑' z : S, deltaErrorWeighted B m K z) := hSsum.hasSum
    have hHas' : HasSum (deltaErrorWeighted B m K)
        (∑' z : S, deltaErrorWeighted B m K z) :=
      (hasSum_subtype_iff_of_support_subset hsupp).mp hHas
    exact hHas'.summable
  exact ⟨hsum, hsum_eq⟩

theorem discrete_fourier_delta_weighted_l1_summable {B : ℕ} (hB : 16 ≤ B)
    {m : ℤ} (hm0 : 0 ≤ m) (hmB : m < (B : ℤ)) {K : ℕ} (hK : 2 ≤ K) :
    Summable (fun z : ℤ => boxWeight B z *
      ‖evalAtoms (deltaAtoms m K) z - (if z = m then (1 : ℂ) else 0)‖) :=
  have _ := hm0
  have _ := hmB
  (deltaErrorWeighted_eq_grid hB (m := m) hK).1

theorem discrete_fourier_delta_weighted_l1_error_sharp {B : ℕ} (hB : 16 ≤ B)
    {m : ℤ} (hm0 : 0 ≤ m) (hmB : m < (B : ℤ)) {K : ℕ} (hK : 2 ≤ K) :
    ∑' z : ℤ, boxWeight B z *
      ‖evalAtoms (deltaAtoms m K) z - (if z = m then (1 : ℂ) else 0)‖ ≤
      512 * (1 + (K : ℝ) / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2) := by
  have hgen := (deltaErrorWeighted_eq_grid hB (m := m) hK).2
  have hgrid := (deltaGridWeighted_summable_and_bound hB m hK).2
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hm0r : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
  have hmBr : (m : ℝ) < (B : ℝ) := by exact_mod_cast hmB
  have hCB : 1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ) ≤
      2 * (1 + (K : ℝ) / (B : ℝ)) := by
    have habs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg hm0r
    rw [habs]
    have hdiv : (m : ℝ) / (B : ℝ) ≤ 1 := by
      rw [div_le_one hBpos]
      exact le_of_lt hmBr
    have hKdiv : 0 ≤ (K : ℝ) / (B : ℝ) :=
      div_nonneg (Nat.cast_nonneg K) (le_of_lt hBpos)
    nlinarith
  have hCnonneg : 0 ≤ 1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ) := by
    have h1 : 0 ≤ |(m : ℝ)| / (B : ℝ) := div_nonneg (abs_nonneg _) (le_of_lt hBpos)
    have h2 : 0 ≤ (K : ℝ) / (B : ℝ) :=
      div_nonneg (Nat.cast_nonneg K) (le_of_lt hBpos)
    linarith
  have hpow : (1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ)) ^ 4 ≤
      16 * (1 + (K : ℝ) / (B : ℝ)) ^ 4 := by
    calc
      (1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ)) ^ 4
          ≤ (2 * (1 + (K : ℝ) / (B : ℝ))) ^ 4 :=
            pow_le_pow_left₀ hCnonneg hCB 4
      _ = 16 * (1 + (K : ℝ) / (B : ℝ)) ^ 4 := by ring
  have hexp_nonneg : 0 ≤ Real.exp (-Real.pi * (K : ℝ) ^ 2) := Real.exp_nonneg _
  calc
    ∑' z : ℤ, boxWeight B z *
        ‖evalAtoms (deltaAtoms m K) z - (if z = m then (1 : ℂ) else 0)‖
        = ∑' n : ℤ, deltaGridWeighted B m K n := hgen
    _ ≤ 8 * (1 + |(m : ℝ)| / (B : ℝ) + (K : ℝ) / (B : ℝ)) ^ 4 *
          Real.exp (-Real.pi * (K : ℝ) ^ 2) := hgrid
    _ ≤ 8 * (16 * (1 + (K : ℝ) / (B : ℝ)) ^ 4) *
          Real.exp (-Real.pi * (K : ℝ) ^ 2) := by gcongr
    _ = 128 * (1 + (K : ℝ) / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2) := by ring
    _ ≤ 512 * (1 + (K : ℝ) / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2) := by
          have hbase : 0 ≤ 1 + (K : ℝ) / (B : ℝ) := by
            have hdiv : 0 ≤ (K : ℝ) / (B : ℝ) :=
              div_nonneg (Nat.cast_nonneg K) (le_of_lt hBpos)
            linarith
          have hX : 0 ≤ (1 + (K : ℝ) / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2) :=
            mul_nonneg (pow_nonneg hbase 4) (Real.exp_nonneg _)
          nlinarith

private lemma eight_mul_pow_four_le_exp (K : ℕ) (hK : 2 ≤ K) :
    8 * (K : ℝ) ^ 4 ≤ Real.exp ((Real.pi / 2) * (K : ℝ) ^ 2) := by
  by_cases hK3 : 3 ≤ K
  · have hK3r : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
    have hx_nonneg : 0 ≤ (Real.pi / 2) * (K : ℝ) ^ 2 := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 5
    have hterm : (4 : ℕ) ∈ Finset.range 5 := by norm_num
    have hnonneg : ∀ i ∈ Finset.range 5,
        0 ≤ ((Real.pi / 2) * (K : ℝ) ^ 2) ^ i / (i.factorial : ℝ) := by
      intro i _
      positivity
    have hx4 : ((Real.pi / 2) * (K : ℝ) ^ 2) ^ 4 / ((4 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 5, ((Real.pi / 2) * (K : ℝ) ^ 2) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum hnonneg hterm
    have hfact : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    have hpi3 : (3 : ℝ) < Real.pi := by linarith [pi_bounds.1]
    have hx_ge : (3 / 2 : ℝ) * (K : ℝ) ^ 2 ≤ (Real.pi / 2) * (K : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (K : ℝ)]
    have hxpow : ((3 / 2 : ℝ) * (K : ℝ) ^ 2) ^ 4 / 24 ≤
        ((Real.pi / 2) * (K : ℝ) ^ 2) ^ 4 / 24 := by
      gcongr
    have hK4 : (81 : ℝ) ≤ (K : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hK3r 4
      norm_num at this ⊢
      exact this
    have hfinal : 8 * (K : ℝ) ^ 4 ≤ ((3 / 2 : ℝ) * (K : ℝ) ^ 2) ^ 4 / 24 := by
      have hK4nonneg : 0 ≤ (K : ℝ) ^ 4 := by positivity
      have hrhs : ((3 / 2 : ℝ) * (K : ℝ) ^ 2) ^ 4 / 24 =
          (81 / 384 : ℝ) * ((K : ℝ) ^ 4) ^ 2 := by ring
      rw [hrhs]
      have hmul : (81 : ℝ) * (K : ℝ) ^ 4 ≤ (K : ℝ) ^ 4 * (K : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right hK4 hK4nonneg
      have hmul2 : (81 / 384 : ℝ) * (81 * (K : ℝ) ^ 4) ≤
          (81 / 384 : ℝ) * ((K : ℝ) ^ 4 * (K : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
      have hcoef : (8 : ℝ) * (K : ℝ) ^ 4 ≤ (81 / 384 : ℝ) * (81 * (K : ℝ) ^ 4) := by
        have hc : (8 : ℝ) ≤ (81 / 384 : ℝ) * 81 := by norm_num
        nlinarith [hK4nonneg]
      calc
        8 * (K : ℝ) ^ 4 ≤ (81 / 384 : ℝ) * (81 * (K : ℝ) ^ 4) := hcoef
        _ ≤ (81 / 384 : ℝ) * ((K : ℝ) ^ 4 * (K : ℝ) ^ 4) := hmul2
        _ = (81 / 384 : ℝ) * ((K : ℝ) ^ 4) ^ 2 := by ring
    calc
      8 * (K : ℝ) ^ 4 ≤ ((3 / 2 : ℝ) * (K : ℝ) ^ 2) ^ 4 / 24 := hfinal
      _ ≤ ((Real.pi / 2) * (K : ℝ) ^ 2) ^ 4 / 24 := hxpow
      _ ≤ ∑ i ∈ Finset.range 5, ((Real.pi / 2) * (K : ℝ) ^ 2) ^ i / (i.factorial : ℝ) := by
            rw [hfact] at hx4
            exact hx4
      _ ≤ Real.exp ((Real.pi / 2) * (K : ℝ) ^ 2) := hsum
  · have hK2 : K = 2 := by omega
    subst hK2
    have hpi3 : (3 : ℝ) < Real.pi := by linarith [pi_bounds.1]
    have hexp6 : Real.exp 6 ≤ Real.exp ((Real.pi / 2) * ((2 : ℕ) : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      norm_num
      linarith
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h27 6
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      have h := Real.exp_nat_mul (1 : ℝ) 6
      have harg : ((6 : ℕ) : ℝ) * 1 = 6 := by norm_num
      rw [harg] at h
      exact h
    have h27pow : (128 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
    calc
      8 * (((2 : ℕ) : ℝ)) ^ 4 = 128 := by norm_num
      _ ≤ (2.7 : ℝ) ^ 6 := h27pow
      _ ≤ (Real.exp 1) ^ 6 := hpow
      _ = Real.exp 6 := h6.symm
      _ ≤ Real.exp ((Real.pi / 2) * ((2 : ℕ) : ℝ) ^ 2) := hexp6

private lemma one_add_div_pow_four_mul_exp_le {B : ℕ} (hB : 16 ≤ B) {K : ℕ} (hK : 2 ≤ K) :
    (1 + (K : ℝ) / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2) ≤
      2 * Real.exp (-(Real.pi / 2) * (K : ℝ) ^ 2) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := by linarith
  have hB16 : (16 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hmain : (1 + (K : ℝ) / (B : ℝ)) ^ 4 ≤
      2 * Real.exp ((Real.pi / 2) * (K : ℝ) ^ 2) := by
    have hle2K : 1 + (K : ℝ) / (B : ℝ) ≤ 2 * (K : ℝ) := by
      have hdiv : (K : ℝ) / (B : ℝ) ≤ (K : ℝ) / 16 := by
        apply div_le_div_of_nonneg_left hK0 (by norm_num) hB16
      have h2 : 1 ≤ (K : ℝ) / 2 := by linarith
      nlinarith
    calc
      (1 + (K : ℝ) / (B : ℝ)) ^ 4 ≤ (2 * (K : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hle2K 4
      _ = 16 * (K : ℝ) ^ 4 := by ring
      _ ≤ 2 * Real.exp ((Real.pi / 2) * (K : ℝ) ^ 2) := by
            have h := eight_mul_pow_four_le_exp K hK
            linarith
  let E : ℝ := Real.exp (-(Real.pi / 2) * (K : ℝ) ^ 2)
  have hEpos : 0 < E := Real.exp_pos _
  have hEE : Real.exp (-Real.pi * (K : ℝ) ^ 2) = E * E := by
    dsimp [E]
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : Real.exp ((Real.pi / 2) * (K : ℝ) ^ 2) * E = 1 := by
    dsimp [E]
    rw [← Real.exp_add]
    have hsum0 : (Real.pi / 2) * (K : ℝ) ^ 2 + (-(Real.pi / 2)) * (K : ℝ) ^ 2 = 0 := by ring
    rw [hsum0, Real.exp_zero]
  calc
    (1 + (K : ℝ) / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2)
        = (1 + (K : ℝ) / (B : ℝ)) ^ 4 * (E * E) := by rw [hEE]
    _ ≤ (2 * Real.exp ((Real.pi / 2) * (K : ℝ) ^ 2)) * (E * E) := by
          exact mul_le_mul_of_nonneg_right hmain
            (mul_nonneg (le_of_lt hEpos) (le_of_lt hEpos))
    _ = 2 * (Real.exp ((Real.pi / 2) * (K : ℝ) ^ 2) * E) * E := by ring
    _ = 2 * E := by rw [hprod]; ring

theorem discrete_fourier_delta_weighted_l1_error {B : ℕ} (hB : 16 ≤ B)
    {m : ℤ} (hm0 : 0 ≤ m) (hmB : m < (B : ℤ)) {K : ℕ} (hK : 2 ≤ K) :
    ∑' z : ℤ, boxWeight B z *
      ‖evalAtoms (deltaAtoms m K) z - (if z = m then (1 : ℂ) else 0)‖ ≤
      1024 * Real.exp (-(Real.pi / 2) * (K : ℝ) ^ 2) := by
  have hsharp := discrete_fourier_delta_weighted_l1_error_sharp hB hm0 hmB hK
  have hfactor := one_add_div_pow_four_mul_exp_le hB hK
  have h512 : 512 * (1 + (K : ℝ) / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2) ≤
      512 * (2 * Real.exp (-(Real.pi / 2) * (K : ℝ) ^ 2)) := by
    calc
      512 * (1 + (K : ℝ) / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2)
          = 512 * ((1 + (K : ℝ) / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2)) := by ring
      _ ≤ 512 * (2 * Real.exp (-(Real.pi / 2) * (K : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hfactor (by norm_num)
  calc
    ∑' z : ℤ, boxWeight B z *
        ‖evalAtoms (deltaAtoms m K) z - (if z = m then (1 : ℂ) else 0)‖
        ≤ 512 * (1 + (K : ℝ) / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * (K : ℝ) ^ 2) := hsharp
    _ ≤ 512 * (2 * Real.exp (-(Real.pi / 2) * (K : ℝ) ^ 2)) := h512
    _ = 1024 * Real.exp (-(Real.pi / 2) * (K : ℝ) ^ 2) := by ring

/-! ## Explicit finite box atom list -/

def K_period (B : ℕ) (ε : ℝ) : ℕ :=
  max 2 (Nat.ceil (Real.sqrt (Real.log (2048 * (B : ℝ) / ε)))) + 1

def boxAtoms (B : ℕ) (ε : ℝ) : List GaussianAtom :=
  (List.range B).flatMap (fun m => deltaAtoms (m : ℤ) (K_period B ε))

theorem boxAtoms_y_bounds {B : ℕ} (hB : 16 ≤ B) {ε : ℝ} :
    ∀ a ∈ boxAtoms B ε, 1 / (B : ℝ) ^ 2 ≤ a.y ∧ a.y ≤ 1 := by
  intro a ha
  simp only [boxAtoms, List.mem_flatMap, List.mem_range, deltaAtoms, List.mem_map] at ha
  rcases ha with ⟨m, hm, j, hj, rfl⟩
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hB2 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  constructor
  · show 1 / (B : ℝ) ^ 2 ≤ 1
    exact (div_le_one (by positivity)).mpr hB2
  · show (1 : ℝ) ≤ 1
    exact le_rfl

theorem boxAtoms_length (B : ℕ) (ε : ℝ) :
    (boxAtoms B ε).length = B * K_period B ε := by
  unfold boxAtoms
  rw [List.length_flatMap]
  have hconst : ∀ a : ℤ, (deltaAtoms a (K_period B ε)).length = K_period B ε := by
    intro a
    simp [deltaAtoms]
  rw [List.map_congr_left (fun a _ => hconst a)]
  simp

/-! ## Weighted ℓ¹ approximation by the explicit box atoms -/

private lemma evalAtoms_boxAtoms (B : ℕ) (ε : ℝ) (z : ℤ) :
    evalAtoms (boxAtoms B ε) z =
      ∑ m ∈ Finset.range B, evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z := by
  unfold boxAtoms
  change evalAtoms (List.flatMap (fun m : ℤ => deltaAtoms m (K_period B ε))
    (List.flatMap (fun a : ℕ => [ (a : ℤ) ]) (List.range B))) z = _
  have hlist : List.flatMap (fun a : ℕ => [ (a : ℤ) ]) (List.range B) =
      List.map (fun a : ℕ => (a : ℤ)) (List.range B) := by
    induction List.range B with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, ih]
  rw [hlist]
  rw [List.flatMap_map]
  rw [evalAtoms_flatMap, list_sum_map_range]

private lemma boxIndicator_eq_sum_range (B : ℕ) (z : ℤ) :
    boxIndicator B z =
      ∑ m ∈ Finset.range B, (if z = (m : ℤ) then (1 : ℂ) else 0) := by
  by_cases hz : 0 ≤ z ∧ z < (B : ℤ)
  · have h0 : 0 ≤ z := hz.1
    have hlt : z.toNat < B := by
      have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg h0
      omega
    rw [Finset.sum_eq_single z.toNat]
    · have hzcast : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
      rw [ite_eq_left hzcast, boxIndicator, ite_eq_left hz]
    · intro m hm hne
      have hmne : z ≠ (m : ℤ) := by
        intro h
        apply hne
        have hmz : (m : ℤ) = (z.toNat : ℤ) := by
          rw [← h, Int.toNat_of_nonneg h0]
        exact_mod_cast hmz
      rw [ite_eq_right hmne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot
  · have hzero : ∀ m ∈ Finset.range B, z ≠ (m : ℤ) := by
      intro m hm hzm
      apply hz
      have hm0 : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
      have hmB : (m : ℤ) < (B : ℤ) := by exact_mod_cast Finset.mem_range.mp hm
      constructor <;> omega
    rw [Finset.sum_eq_zero]
    · rw [boxIndicator, ite_eq_right hz]
    · intro m hm
      rw [ite_eq_right (hzero m hm)]

private lemma evalAtoms_boxAtoms_sub_indicator (B : ℕ) (ε : ℝ) (z : ℤ) :
    evalAtoms (boxAtoms B ε) z - boxIndicator B z =
      ∑ m ∈ Finset.range B,
        (evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0)) := by
  rw [evalAtoms_boxAtoms, boxIndicator_eq_sum_range]
  exact (Finset.sum_sub_distrib _ _).symm

private lemma summable_finset_sum_aux {ι β : Type*} (s : Finset ι) {f : ι → β → ℝ}
    (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun b => ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact summable_zero
  | insert a s ha ih =>
      have ha_sum : Summable (f a) := hf a (by simp)
      have hs_sum : Summable (fun b => ∑ i ∈ s, f i b) :=
        ih (fun i hi => hf i (by simp [hi]))
      have hsum := ha_sum.add hs_sum
      refine hsum.congr ?_
      intro b
      rw [Finset.sum_insert ha]

theorem boxAtoms_weighted_l1_summable {B : ℕ} (hB : 16 ≤ B) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Summable (fun z : ℤ => boxWeight B z *
      ‖evalAtoms (boxAtoms B ε) z - boxIndicator B z‖) := by
  have _ := hε0
  have _ := hε1
  have hK : 2 ≤ K_period B ε := by
    have hmax : 2 ≤ max 2 (Nat.ceil (Real.sqrt (Real.log (2048 * (B : ℝ) / ε)))) :=
      le_max_left _ _
    unfold K_period
    omega
  have hsumm : ∀ m ∈ Finset.range B,
      Summable (fun z : ℤ => boxWeight B z *
        ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0)‖) := by
    intro m hm
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
    have hmB : (m : ℤ) < (B : ℤ) := by exact_mod_cast Finset.mem_range.mp hm
    exact discrete_fourier_delta_weighted_l1_summable hB hm0 hmB hK
  have hmaj : Summable (fun z : ℤ => ∑ m ∈ Finset.range B, boxWeight B z *
      ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
        (if z = (m : ℤ) then (1 : ℂ) else 0)‖) :=
    summable_finset_sum_aux (Finset.range B) hsumm
  refine Summable.of_nonneg_of_le ?_ ?_ hmaj
  · intro z
    exact mul_nonneg (boxWeight_nonneg B z) (norm_nonneg _)
  · intro z
    have hdiff := evalAtoms_boxAtoms_sub_indicator B ε z
    have htri : ‖∑ m ∈ Finset.range B,
        (evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0))‖ ≤
        ∑ m ∈ Finset.range B,
          ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
            (if z = (m : ℤ) then (1 : ℂ) else 0)‖ := by
      exact norm_sum_le _ _
    calc
      boxWeight B z * ‖evalAtoms (boxAtoms B ε) z - boxIndicator B z‖
          = boxWeight B z * ‖∑ m ∈ Finset.range B,
              (evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
                (if z = (m : ℤ) then (1 : ℂ) else 0))‖ := by rw [hdiff]
      _ ≤ boxWeight B z * ∑ m ∈ Finset.range B,
            ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
              (if z = (m : ℤ) then (1 : ℂ) else 0)‖ :=
            mul_le_mul_of_nonneg_left htri (boxWeight_nonneg B z)
      _ = ∑ m ∈ Finset.range B, boxWeight B z *
            ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
              (if z = (m : ℤ) then (1 : ℂ) else 0)‖ := by rw [Finset.mul_sum]

private lemma K_period_error_le {B : ℕ} (hB : 16 ≤ B) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    1024 * (B : ℝ) * Real.exp (-(Real.pi / 2) * (K_period B ε : ℝ) ^ 2) ≤ ε := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hB16 : (16 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hnumpos : 0 < 2048 * (B : ℝ) := mul_pos (by norm_num) hBpos
  have hargpos : 0 < 2048 * (B : ℝ) / ε := div_pos hnumpos hε0
  have hinv : (1 : ℝ) ≤ (1 : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have harg_gt_one : (1 : ℝ) < 2048 * (B : ℝ) / ε := by
    have h2 : 2048 * (B : ℝ) ≤ 2048 * (B : ℝ) / ε := by
      calc
        2048 * (B : ℝ) = (2048 * (B : ℝ)) * 1 := by ring
        _ ≤ (2048 * (B : ℝ)) * (1 / ε) :=
              mul_le_mul_of_nonneg_left hinv (le_of_lt hnumpos)
        _ = 2048 * (B : ℝ) / ε := by ring
    have h3 : (2048 : ℝ) ≤ 2048 * (B : ℝ) := by
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by linarith
      nlinarith
    linarith
  have hlogpos : 0 < Real.log (2048 * (B : ℝ) / ε) := Real.log_pos harg_gt_one
  let r : ℝ := Real.sqrt (Real.log (2048 * (B : ℝ) / ε))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hK_eq : K_period B ε = max 2 (Nat.ceil r) + 1 := rfl
  have hK_cast : (K_period B ε : ℝ) = ((max 2 (Nat.ceil r) : ℕ) : ℝ) + 1 := by
    rw [hK_eq]
    push_cast
    ring
  have hr_lt_K : r < (K_period B ε : ℝ) := by
    have h1 : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
    have h2 : (Nat.ceil r : ℝ) ≤ ((max 2 (Nat.ceil r) : ℕ) : ℝ) := by
      exact_mod_cast (le_max_right (2 : ℕ) (Nat.ceil r))
    have h3 : ((max 2 (Nat.ceil r) : ℕ) : ℝ) < (K_period B ε : ℝ) := by
      rw [hK_cast]
      linarith
    linarith
  have hlog_lt_K2 : Real.log (2048 * (B : ℝ) / ε) < (K_period B ε : ℝ) ^ 2 := by
    have hr2 : r ^ 2 = Real.log (2048 * (B : ℝ) / ε) := by
      dsimp [r]
      exact Real.sq_sqrt (le_of_lt hlogpos)
    have hKpos : 0 ≤ (K_period B ε : ℝ) := Nat.cast_nonneg _
    have hsq : r ^ 2 < (K_period B ε : ℝ) ^ 2 := by
      have hpos : 0 < ((K_period B ε : ℝ) - r) * ((K_period B ε : ℝ) + r) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
    linarith
  have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [pi_bounds.1]
  have hlog_lt : Real.log (2048 * (B : ℝ) / ε) <
      (Real.pi / 2) * (K_period B ε : ℝ) ^ 2 := by
    have h1 : Real.log (2048 * (B : ℝ) / ε) <
        (Real.pi / 2) * Real.log (2048 * (B : ℝ) / ε) := by
      nlinarith
    have h2 : (Real.pi / 2) * Real.log (2048 * (B : ℝ) / ε) ≤
        (Real.pi / 2) * (K_period B ε : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog_lt_K2)
        (le_of_lt (by linarith [Real.pi_pos]))
    linarith
  let E : ℝ := Real.exp ((Real.pi / 2) * (K_period B ε : ℝ) ^ 2)
  have hEpos : 0 < E := Real.exp_pos _
  have hexp_gt : 2048 * (B : ℝ) / ε < E := by
    dsimp [E]
    rw [← Real.exp_log hargpos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hE_mul : 2048 * (B : ℝ) < E * ε := (div_lt_iff₀ hε0).mp hexp_gt
  have h3 : 1024 * (B : ℝ) ≤ E * ε := by nlinarith [hBpos]
  have hneg : Real.exp (-(Real.pi / 2) * (K_period B ε : ℝ) ^ 2) = E⁻¹ := by
    dsimp [E]
    rw [← Real.exp_neg]
    congr 1
    ring
  calc
    1024 * (B : ℝ) * Real.exp (-(Real.pi / 2) * (K_period B ε : ℝ) ^ 2)
        = 1024 * (B : ℝ) * E⁻¹ := by rw [hneg]
    _ = (1024 * (B : ℝ)) / E := by ring
    _ ≤ (E * ε) / E := div_le_div_of_nonneg_right h3 (le_of_lt hEpos)
    _ = ε := by field_simp [ne_of_gt hEpos]

theorem explicit_1d_gaussian_box_weighted_l1 {B : ℕ} (hB : 16 ≤ B)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∑' z : ℤ, (1 + |(z : ℝ)| / (B : ℝ)) ^ 4 *
      ‖evalAtoms (boxAtoms B ε) z - boxIndicator B z‖ ≤ ε := by
  have hK : 2 ≤ K_period B ε := by
    have hmax : 2 ≤ max 2 (Nat.ceil (Real.sqrt (Real.log (2048 * (B : ℝ) / ε)))) :=
      le_max_left _ _
    unfold K_period
    omega
  have hsumm_delta : ∀ m ∈ Finset.range B,
      Summable (fun z : ℤ => boxWeight B z *
        ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0)‖) := by
    intro m hm
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
    have hmB : (m : ℤ) < (B : ℤ) := by exact_mod_cast Finset.mem_range.mp hm
    exact discrete_fourier_delta_weighted_l1_summable hB hm0 hmB hK
  have hmaj_sum : Summable (fun z : ℤ => ∑ m ∈ Finset.range B, boxWeight B z *
      ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
        (if z = (m : ℤ) then (1 : ℂ) else 0)‖) :=
    summable_finset_sum_aux (Finset.range B) hsumm_delta
  have hg_sum : Summable (fun z : ℤ => boxWeight B z *
      ‖evalAtoms (boxAtoms B ε) z - boxIndicator B z‖) :=
    boxAtoms_weighted_l1_summable hB hε0 hε1
  have hle : ∀ z : ℤ, boxWeight B z *
      ‖evalAtoms (boxAtoms B ε) z - boxIndicator B z‖ ≤
      ∑ m ∈ Finset.range B, boxWeight B z *
        ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0)‖ := by
    intro z
    have hdiff := evalAtoms_boxAtoms_sub_indicator B ε z
    have htri : ‖∑ m ∈ Finset.range B,
        (evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0))‖ ≤
        ∑ m ∈ Finset.range B,
          ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
            (if z = (m : ℤ) then (1 : ℂ) else 0)‖ :=
      norm_sum_le _ _
    calc
      boxWeight B z * ‖evalAtoms (boxAtoms B ε) z - boxIndicator B z‖
          = boxWeight B z * ‖∑ m ∈ Finset.range B,
              (evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
                (if z = (m : ℤ) then (1 : ℂ) else 0))‖ := by rw [hdiff]
      _ ≤ boxWeight B z * ∑ m ∈ Finset.range B,
            ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
              (if z = (m : ℤ) then (1 : ℂ) else 0)‖ :=
            mul_le_mul_of_nonneg_left htri (boxWeight_nonneg B z)
      _ = ∑ m ∈ Finset.range B, boxWeight B z *
            ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
              (if z = (m : ℤ) then (1 : ℂ) else 0)‖ := by rw [Finset.mul_sum]
  have htsum_le := Summable.tsum_le_tsum hle hg_sum hmaj_sum
  have hinter : ∑' z : ℤ, ∑ m ∈ Finset.range B, boxWeight B z *
        ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0)‖ =
      ∑ m ∈ Finset.range B, ∑' z : ℤ, boxWeight B z *
        ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0)‖ := by
    exact Summable.tsum_finsetSum (s := Finset.range B)
      (f := fun (m : ℕ) (z : ℤ) => boxWeight B z *
        ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0)‖) hsumm_delta
  have hinner : ∀ m ∈ Finset.range B,
      ∑' z : ℤ, boxWeight B z *
        ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0)‖ ≤
      1024 * Real.exp (-(Real.pi / 2) * (K_period B ε : ℝ) ^ 2) := by
    intro m hm
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
    have hmB : (m : ℤ) < (B : ℤ) := by exact_mod_cast Finset.mem_range.mp hm
    exact discrete_fourier_delta_weighted_l1_error hB hm0 hmB hK
  have hsum_bound : ∑ m ∈ Finset.range B,
      ∑' z : ℤ, boxWeight B z *
        ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
          (if z = (m : ℤ) then (1 : ℂ) else 0)‖ ≤
      1024 * (B : ℝ) * Real.exp (-(Real.pi / 2) * (K_period B ε : ℝ) ^ 2) := by
    calc
      ∑ m ∈ Finset.range B,
          ∑' z : ℤ, boxWeight B z *
            ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
              (if z = (m : ℤ) then (1 : ℂ) else 0)‖
          ≤ ∑ m ∈ Finset.range B,
              1024 * Real.exp (-(Real.pi / 2) * (K_period B ε : ℝ) ^ 2) :=
            Finset.sum_le_sum hinner
      _ = (B : ℝ) * (1024 * Real.exp (-(Real.pi / 2) * (K_period B ε : ℝ) ^ 2)) := by
            simp
      _ = 1024 * (B : ℝ) * Real.exp (-(Real.pi / 2) * (K_period B ε : ℝ) ^ 2) := by ring
  have hε_bound := K_period_error_le hB hε0 hε1
  calc
    ∑' z : ℤ, boxWeight B z *
        ‖evalAtoms (boxAtoms B ε) z - boxIndicator B z‖
        ≤ ∑' z : ℤ, ∑ m ∈ Finset.range B, boxWeight B z *
            ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
              (if z = (m : ℤ) then (1 : ℂ) else 0)‖ := htsum_le
    _ = ∑ m ∈ Finset.range B, ∑' z : ℤ, boxWeight B z *
          ‖evalAtoms (deltaAtoms (m : ℤ) (K_period B ε)) z -
            (if z = (m : ℤ) then (1 : ℂ) else 0)‖ := hinter
    _ ≤ 1024 * (B : ℝ) * Real.exp (-(Real.pi / 2) * (K_period B ε : ℝ) ^ 2) := hsum_bound
    _ ≤ ε := hε_bound

/-! ## Smooth box and heat kernel definitions -/

def smoothBox (B : ℕ) (s x : ℝ) : ℝ :=
  ∫ t in (-1 / 2 : ℝ)..((B : ℝ) - 1 / 2), Real.sqrt s * Real.exp (-Real.pi * s * (x - t) ^ 2)

def heatKernel (u v : ℝ) : ℝ :=
  (v / 2) * Real.exp (u / 2) * Real.exp (-Real.pi * Real.exp u * v ^ 2)

def modHeatKernel (η u v : ℝ) : ℂ :=
  (1 / (8 * (Real.pi : ℂ) * Complex.I * (η : ℂ))) *
    (Complex.exp (-(Real.pi : ℂ) * (Real.exp u : ℂ) * (v : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * (Real.exp (u / 2) : ℂ) * (v : ℂ)) -
      Complex.exp (-(Real.pi : ℂ) * (Real.exp u : ℂ) * (v : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * (Real.exp (u / 2) : ℂ) * (v : ℂ)))

/-! ## Heat-equation identity for the smooth box -/

private lemma hasDerivAt_gaussian_scale_u {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun u : ℝ => (u / (2 * Real.sqrt s)) * Real.exp (-Real.pi * s * u ^ 2))
      ((1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * u ^ 2) *
        Real.exp (-Real.pi * s * u ^ 2)) u := by
  have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
  have h1 : HasDerivAt (fun u : ℝ => u / (2 * Real.sqrt s)) (1 / (2 * Real.sqrt s)) u := by
    simpa using (hasDerivAt_id u).div_const (2 * Real.sqrt s)
  have h2 : HasDerivAt (fun u : ℝ => -Real.pi * s * u ^ 2) ((-Real.pi * s) * (2 * u)) u := by
    have h := (hasDerivAt_pow 2 u).const_mul (-Real.pi * s)
    simpa [mul_assoc] using h
  have h3 : HasDerivAt (fun u : ℝ => Real.exp (-Real.pi * s * u ^ 2))
      (Real.exp (-Real.pi * s * u ^ 2) * ((-Real.pi * s) * (2 * u))) u :=
    h2.exp
  have h4 := h1.mul h3
  convert h4 using 1
  have hexp_ne : Real.exp (-Real.pi * s * u ^ 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hsqrt_ne, hexp_ne]
  rw [hsq]
  ring

private lemma hasDerivAt_gaussian_scale {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt s * Real.exp (-Real.pi * s * u ^ 2))
      (deriv (fun u : ℝ => (u / (2 * Real.sqrt s)) * Real.exp (-Real.pi * s * u ^ 2)) u) s := by
  rw [(hasDerivAt_gaussian_scale_u hs u).deriv]
  have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
  have h1 : HasDerivAt (fun s : ℝ => Real.sqrt s) (1 / (2 * Real.sqrt s)) s :=
    Real.hasDerivAt_sqrt (ne_of_gt hs)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-Real.pi * s * u ^ 2))
      (Real.exp (-Real.pi * s * u ^ 2) * (-Real.pi * u ^ 2)) s := by
    have hpoly : HasDerivAt (fun s : ℝ => -Real.pi * s * u ^ 2) (-Real.pi * u ^ 2) s := by
      have h := (hasDerivAt_id s).const_mul (-Real.pi * u ^ 2)
      convert h using 1
      · funext y
        dsimp
        ring
      · ring
    exact hpoly.exp
  have h3 := h1.mul h2
  convert h3 using 1
  have hexp_ne : Real.exp (-Real.pi * s * u ^ 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hsqrt_ne, hexp_ne]
  rw [hsq]
  ring

private lemma hasDerivAt_gaussian_t {s : ℝ} (hs : 0 < s) (x t : ℝ) :
    HasDerivAt (fun t : ℝ => ((t - x) / (2 * Real.sqrt s)) * Real.exp (-Real.pi * s * (x - t) ^ 2))
      ((1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2) *
        Real.exp (-Real.pi * s * (x - t) ^ 2)) t := by
  have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
  have h1 : HasDerivAt (fun t : ℝ => (t - x) / (2 * Real.sqrt s)) (1 / (2 * Real.sqrt s)) t := by
    have h := ((hasDerivAt_id t).sub_const x).div_const (2 * Real.sqrt s)
    simpa only [id] using h
  have hinner : HasDerivAt (fun t : ℝ => x - t) (-1) t := by
    have h := (hasDerivAt_const t x).sub (hasDerivAt_id t)
    convert h using 1
    · funext y; rfl
    · ring
  have hsqderiv : HasDerivAt (fun t : ℝ => (x - t) ^ 2) (2 * (x - t) * (-1)) t := by
    have h := hinner.pow 2
    convert h using 1
    ring
  have hpoly : HasDerivAt (fun t : ℝ => -Real.pi * s * (x - t) ^ 2)
      (-Real.pi * s * (2 * (x - t) * (-1))) t := hsqderiv.const_mul (-Real.pi * s)
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (-Real.pi * s * (x - t) ^ 2))
      (Real.exp (-Real.pi * s * (x - t) ^ 2) * (-Real.pi * s * (2 * (x - t) * (-1)))) t :=
    hpoly.exp
  have h4 := h1.mul h3
  convert h4 using 1
  have hexp_ne : Real.exp (-Real.pi * s * (x - t) ^ 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hsqrt_ne, hexp_ne]
  rw [hsq]
  ring

private def boxGaussian (x : ℝ) (s t : ℝ) : ℝ :=
  Real.sqrt s * Real.exp (-Real.pi * s * (x - t) ^ 2)

private def boxGaussianDeriv (x : ℝ) (s t : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2) *
    Real.exp (-Real.pi * s * (x - t) ^ 2)

private lemma hasDerivAt_boxGaussian {s : ℝ} (hs : 0 < s) (x t : ℝ) :
    HasDerivAt (fun s : ℝ => boxGaussian x s t) (boxGaussianDeriv x s t) s := by
  have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
  have h1 : HasDerivAt (fun s : ℝ => Real.sqrt s) (1 / (2 * Real.sqrt s)) s :=
    Real.hasDerivAt_sqrt (ne_of_gt hs)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-Real.pi * s * (x - t) ^ 2))
      (Real.exp (-Real.pi * s * (x - t) ^ 2) * (-Real.pi * (x - t) ^ 2)) s := by
    have hpoly : HasDerivAt (fun s : ℝ => -Real.pi * s * (x - t) ^ 2) (-Real.pi * (x - t) ^ 2) s := by
      have h := (hasDerivAt_id s).const_mul (-Real.pi * (x - t) ^ 2)
      convert h using 1
      · funext y
        dsimp
        ring
      · ring
    exact hpoly.exp
  have h3 : HasDerivAt (fun s' : ℝ => Real.sqrt s' * Real.exp (-Real.pi * s' * (x - t) ^ 2))
      ((1 / (2 * Real.sqrt s)) * Real.exp (-Real.pi * s * (x - t) ^ 2) +
        Real.sqrt s * (Real.exp (-Real.pi * s * (x - t) ^ 2) * (-Real.pi * (x - t) ^ 2))) s :=
    h1.mul h2
  have hexp_ne : Real.exp (-Real.pi * s * (x - t) ^ 2) ≠ 0 := Real.exp_ne_zero _
  have hderiv_eq :
      (1 / (2 * Real.sqrt s)) * Real.exp (-Real.pi * s * (x - t) ^ 2) +
        Real.sqrt s * (Real.exp (-Real.pi * s * (x - t) ^ 2) * (-Real.pi * (x - t) ^ 2)) =
      boxGaussianDeriv x s t := by
    unfold boxGaussianDeriv
    field_simp [hsqrt_ne, hexp_ne]
    rw [hsq]
    ring
  have h3' : HasDerivAt (fun s' : ℝ => boxGaussian x s' t) (boxGaussianDeriv x s t) s := by
    have hfun : (fun s' : ℝ => Real.sqrt s' * Real.exp (-Real.pi * s' * (x - t) ^ 2)) =
        fun s' : ℝ => boxGaussian x s' t := by
      funext s'
      rfl
    rw [← hfun]
    exact h3.congr_deriv hderiv_eq
  exact h3'

private lemma boxGaussianDeriv_bound (B : ℕ) (x : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∀ t ∈ Set.Ioc (-1 / 2 : ℝ) ((B : ℝ) - 1 / 2),
      ∀ s ∈ Set.Ioo (s₀ / 2) (2 * s₀),
      ‖boxGaussianDeriv x s t‖ ≤
        1 / (2 * Real.sqrt (s₀ / 2)) +
          Real.pi * Real.sqrt (2 * s₀) *
            (max |x - (-1 / 2 : ℝ)| |x - ((B : ℝ) - 1 / 2)|) ^ 2 := by
  intro t ht s hs
  let l : ℝ := -1 / 2
  let r : ℝ := (B : ℝ) - 1 / 2
  let M : ℝ := max |x - l| |x - r|
  change ‖boxGaussianDeriv x s t‖ ≤
    1 / (2 * Real.sqrt (s₀ / 2)) + Real.pi * Real.sqrt (2 * s₀) * M ^ 2
  unfold boxGaussianDeriv
  have ht_lr : l < t ∧ t ≤ r := ht
  have hs_pos : 0 < s := by linarith [hs.1, hs₀]
  have hsqrt_le : Real.sqrt s ≤ Real.sqrt (2 * s₀) := Real.sqrt_le_sqrt (le_of_lt hs.2)
  have hsqrt_ge : Real.sqrt (s₀ / 2) ≤ Real.sqrt s := Real.sqrt_le_sqrt (le_of_lt hs.1)
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hxt : |x - t| ≤ M := by
    apply abs_le.mpr
    constructor
    · have htr : t ≤ r := ht_lr.2
      have h1 : t - x ≤ r - x := by linarith
      have h2 : r - x ≤ |x - r| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have h3 : |x - r| ≤ M := le_max_right _ _
      linarith
    · have htl : l ≤ t := le_of_lt ht_lr.1
      have h1 : x - t ≤ x - l := by linarith
      have h2 : x - l ≤ |x - l| := le_abs_self _
      have h3 : |x - l| ≤ M := le_max_left _ _
      linarith
  have hxt2 : (x - t) ^ 2 ≤ M ^ 2 := by
    have h1 : |x - t| ^ 2 ≤ M ^ 2 := by
      nlinarith [hxt, abs_nonneg (x - t), hM_nonneg]
    simpa [sq_abs] using h1
  have hexp_le_one : Real.exp (-Real.pi * s * (x - t) ^ 2) ≤ 1 := by
    have hnonneg : 0 ≤ Real.pi * s * (x - t) ^ 2 := by positivity
    calc
      Real.exp (-Real.pi * s * (x - t) ^ 2) ≤ Real.exp 0 := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = 1 := Real.exp_zero
  have hinv_le : 1 / (2 * Real.sqrt s) ≤ 1 / (2 * Real.sqrt (s₀ / 2)) := by
    have hpos : 0 < 2 * Real.sqrt (s₀ / 2) := by
      have : 0 < Real.sqrt (s₀ / 2) := Real.sqrt_pos_of_pos (by linarith)
      positivity
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith [hsqrt_ge]
  have hterm_le : Real.pi * Real.sqrt s * (x - t) ^ 2 ≤
      Real.pi * Real.sqrt (2 * s₀) * M ^ 2 := by
    have h1 : Real.sqrt s * (x - t) ^ 2 ≤ Real.sqrt (2 * s₀) * M ^ 2 := by
      apply mul_le_mul hsqrt_le hxt2 (sq_nonneg _) (Real.sqrt_nonneg _)
    calc
      Real.pi * Real.sqrt s * (x - t) ^ 2 = Real.pi * (Real.sqrt s * (x - t) ^ 2) := by ring
      _ ≤ Real.pi * (Real.sqrt (2 * s₀) * M ^ 2) :=
        mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      _ = Real.pi * Real.sqrt (2 * s₀) * M ^ 2 := by ring
  have hA : 0 ≤ 1 / (2 * Real.sqrt s) := by positivity
  have hBterm : 0 ≤ Real.pi * Real.sqrt s * (x - t) ^ 2 := by positivity
  have hsum : |1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2| ≤
      1 / (2 * Real.sqrt (s₀ / 2)) + Real.pi * Real.sqrt (2 * s₀) * M ^ 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  calc
    ‖(1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2) *
        Real.exp (-Real.pi * s * (x - t) ^ 2)‖
        = |1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2| *
            Real.exp (-Real.pi * s * (x - t) ^ 2) := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ |1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2| * 1 :=
          mul_le_mul_of_nonneg_left hexp_le_one (abs_nonneg _)
    _ = |1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2| := mul_one _
    _ ≤ 1 / (2 * Real.sqrt (s₀ / 2)) + Real.pi * Real.sqrt (2 * s₀) * M ^ 2 := hsum

private lemma smoothBox_eq_integral_Ioc (B : ℕ) (x s : ℝ) :
    smoothBox B s x = ∫ t in Set.Ioc (-1 / 2 : ℝ) ((B : ℝ) - 1 / 2),
      boxGaussian x s t := by
  have hlr : (-1 / 2 : ℝ) ≤ (B : ℝ) - 1 / 2 := by
    have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    linarith
  rw [smoothBox, ← intervalIntegral.integral_of_le hlr]
  rfl

private lemma continuous_boxGaussian (x s : ℝ) : Continuous (boxGaussian x s) := by
  unfold boxGaussian
  fun_prop

private lemma continuous_boxGaussianDeriv (x s : ℝ) : Continuous (boxGaussianDeriv x s) := by
  unfold boxGaussianDeriv
  fun_prop

private lemma smoothBox_boundary_deriv_value (B : ℕ) (x : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    (∫ t in Set.Ioc (-1 / 2 : ℝ) ((B : ℝ) - 1 / 2), boxGaussianDeriv x s₀ t) =
    (x + 1 / 2) / (2 * Real.sqrt s₀) * Real.exp (-Real.pi * s₀ * (x + 1 / 2) ^ 2) +
       (((B : ℝ) - 1 / 2 - x) / (2 * Real.sqrt s₀) *
          Real.exp (-Real.pi * s₀ * (x - ((B : ℝ) - 1 / 2)) ^ 2)) := by
  let l : ℝ := -1 / 2
  let r : ℝ := (B : ℝ) - 1 / 2
  have hlr : l ≤ r := by
    dsimp [l, r]
    have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    linarith
  let G : ℝ → ℝ := fun t =>
    ((t - x) / (2 * Real.sqrt s₀)) * Real.exp (-Real.pi * s₀ * (x - t) ^ 2)
  have hF'_eq : (∫ t in Set.Ioc l r, boxGaussianDeriv x s₀ t) = G r - G l := by
    rw [← intervalIntegral.integral_of_le hlr]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro t _ht
      simpa [G, boxGaussianDeriv] using hasDerivAt_gaussian_t hs₀ x t
    · exact Continuous.intervalIntegrable (continuous_boxGaussianDeriv x s₀) l r
  have hGrGl : G r - G l =
      ((x + 1 / 2) / (2 * Real.sqrt s₀) * Real.exp (-Real.pi * s₀ * (x + 1 / 2) ^ 2) +
       (((B : ℝ) - 1 / 2 - x) / (2 * Real.sqrt s₀) *
          Real.exp (-Real.pi * s₀ * (x - ((B : ℝ) - 1 / 2)) ^ 2))) := by
    dsimp [G, l, r]
    have hBx : (B : ℝ) - 1 / 2 - x = -(x - ((B : ℝ) - 1 / 2)) := by ring
    have hlx : (-1 / 2 : ℝ) - x = -(x + 1 / 2) := by ring
    rw [hBx, hlx]
    ring_nf
  change (∫ t in Set.Ioc l r, boxGaussianDeriv x s₀ t) = _
  rw [hF'_eq, hGrGl]

/-! ## Complex-modulated heat kernel approximations -/

theorem modHeatKernel_eq_sin (η u v : ℝ) :
    modHeatKernel η u v =
      ((Real.sin (2 * Real.pi * η * Real.exp (u / 2) * v) /
          (2 * Real.pi * η * Real.exp (u / 2) * v) : ℝ) : ℂ) *
        (heatKernel u v : ℂ) := by
  by_cases hη : η = 0
  · simp [modHeatKernel, hη]
  · by_cases hv : v = 0
    · simp [modHeatKernel, heatKernel, hv]
    · let θ : ℝ := 2 * Real.pi * η * Real.exp (u / 2) * v
      have hθne : θ ≠ 0 := by
        dsimp [θ]
        exact mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero
              (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero) hη)
            (Real.exp_ne_zero _))
          hv
      let T : ℂ := -((Real.pi * Real.exp u * v ^ 2 : ℝ) : ℂ)
      let S : ℂ := (θ : ℂ) * Complex.I
      have hSexp : Complex.exp S = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        dsimp [S]
        rw [Complex.exp_ofReal_mul_I]
      have hSnegexp : Complex.exp (-S) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        have harg : -S = ((-θ : ℝ) : ℂ) * Complex.I := by
          dsimp [S]
          push_cast
          ring
        rw [harg, Complex.exp_ofReal_mul_I]
        rw [Real.cos_neg, Real.sin_neg]
        push_cast
        ring
      have hdiff : Complex.exp (T + S) - Complex.exp (T - S) =
          Complex.exp T * (2 * (Real.sin θ : ℂ) * Complex.I) := by
        have h1 : Complex.exp (T + S) = Complex.exp T * Complex.exp S := Complex.exp_add T S
        have h2 : Complex.exp (T - S) = Complex.exp T * Complex.exp (-S) := by
          rw [sub_eq_add_neg, Complex.exp_add]
        rw [h1, h2, hSexp, hSnegexp]
        ring
      have hmod : modHeatKernel η u v =
          ((Real.sin θ / (4 * Real.pi * η) *
            Real.exp (-Real.pi * Real.exp u * v ^ 2) : ℝ) : ℂ) := by
        unfold modHeatKernel
        have harg1 : -(Real.pi : ℂ) * (Real.exp u : ℂ) * (v : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * (Real.exp (u / 2) : ℂ) * (v : ℂ) =
            T + S := by
          dsimp [T, S, θ]
          push_cast
          ring
        have harg2 : -(Real.pi : ℂ) * (Real.exp u : ℂ) * (v : ℂ) ^ 2 -
            2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * (Real.exp (u / 2) : ℂ) * (v : ℂ) =
            T - S := by
          dsimp [T, S, θ]
          push_cast
          ring
        rw [harg1, harg2, hdiff]
        have hTexp : Complex.exp T =
            (Real.exp (-Real.pi * Real.exp u * v ^ 2) : ℂ) := by
          dsimp [T]
          rw [show -((Real.pi * Real.exp u * v ^ 2 : ℝ) : ℂ) =
              ((-(Real.pi * Real.exp u * v ^ 2) : ℝ) : ℂ) by push_cast; ring]
          rw [← Complex.ofReal_exp]
          congr 1
          ring_nf
        rw [hTexp]
        have hcast : ((Real.sin θ / (4 * Real.pi * η) *
            Real.exp (-Real.pi * Real.exp u * v ^ 2) : ℝ) : ℂ) =
            (Real.sin θ : ℂ) / (4 * (Real.pi : ℂ) * (η : ℂ)) *
              (Real.exp (-Real.pi * Real.exp u * v ^ 2) : ℂ) := by
          push_cast
          ring
        rw [hcast]
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hpi, hηc, hI]
        ring
      have hreal : (Real.sin θ / θ) * heatKernel u v =
          (Real.sin θ / (4 * Real.pi * η)) *
            Real.exp (-Real.pi * Real.exp u * v ^ 2) := by
        have hθdef : θ = 2 * Real.pi * η * Real.exp (u / 2) * v := rfl
        unfold heatKernel
        rw [hθdef]
        have hA : Real.exp (u / 2) ≠ 0 := Real.exp_ne_zero _
        field_simp [hθne, hη, hv, Real.pi_ne_zero, hA]
        ring
      calc
        modHeatKernel η u v =
            ((Real.sin θ / (4 * Real.pi * η) *
              Real.exp (-Real.pi * Real.exp u * v ^ 2) : ℝ) : ℂ) := hmod
        _ = ((Real.sin θ / θ * heatKernel u v : ℝ) : ℂ) := by rw [← hreal]
        _ = ((Real.sin θ / θ : ℝ) : ℂ) * (heatKernel u v : ℂ) := by
              push_cast
              ring

theorem modHeatKernel_weighted_error {η : ℝ} (hη : 0 < η) (u v : ℝ) :
    ‖modHeatKernel η u v - (heatKernel u v : ℂ)‖ ≤
      (Real.pi ^ 2 / 3) * η ^ 2 * Real.exp ((3 / 2 : ℝ) * u) * |v| ^ 3 *
        Real.exp (-Real.pi * Real.exp u * v ^ 2) := by
  by_cases hv : v = 0
  · subst hv
    simp [modHeatKernel, heatKernel]
  · let θ : ℝ := 2 * Real.pi * η * Real.exp (u / 2) * v
    have hθne : θ ≠ 0 := by
      dsimp [θ]
      exact mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero) (ne_of_gt hη))
          (Real.exp_ne_zero _))
        hv
    have hdiff : modHeatKernel η u v - (heatKernel u v : ℂ) =
        ((Real.sin θ / θ - 1 : ℝ) : ℂ) * (heatKernel u v : ℂ) := by
      rw [modHeatKernel_eq_sin η u v]
      dsimp [θ]
      push_cast
      ring
    rw [hdiff, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hsin : |Real.sin θ / θ - 1| ≤ |θ| ^ 2 / 6 := by
      have h1 : Real.sin θ / θ - 1 = (Real.sin θ - θ) / θ := by
        field_simp [hθne]
      rw [h1, abs_div]
      have h2 : |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := by
        simpa [abs_sub_comm] using Real.abs_sub_sin_le θ
      have hθabs : |θ| ≠ 0 := abs_ne_zero.mpr hθne
      calc
        |Real.sin θ - θ| / |θ| ≤ (|θ| ^ 3 / 6) / |θ| :=
          div_le_div_of_nonneg_right h2 (abs_nonneg _)
        _ = |θ| ^ 2 / 6 := by
          field_simp [hθabs]
    have hheat : |heatKernel u v| =
        |v| / 2 * Real.exp (u / 2) * Real.exp (-Real.pi * Real.exp u * v ^ 2) := by
      unfold heatKernel
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hθabs : |θ| = 2 * Real.pi * η * Real.exp (u / 2) * |v| := by
      dsimp [θ]
      have h2pi : 0 < 2 * Real.pi := by positivity
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos h2pi, abs_of_pos hη,
        abs_of_pos (Real.exp_pos _)]
    have hθ2 : |θ| ^ 2 = 4 * Real.pi ^ 2 * η ^ 2 * Real.exp u * v ^ 2 := by
      rw [hθabs]
      have hexp2 : Real.exp (u / 2) ^ 2 = Real.exp u := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      calc
        (2 * Real.pi * η * Real.exp (u / 2) * |v|) ^ 2
            = (2 * Real.pi * η) ^ 2 * Real.exp (u / 2) ^ 2 * |v| ^ 2 := by ring
        _ = (2 * Real.pi * η) ^ 2 * Real.exp u * v ^ 2 := by rw [hexp2, sq_abs v]
        _ = 4 * Real.pi ^ 2 * η ^ 2 * Real.exp u * v ^ 2 := by ring
    calc
      |Real.sin θ / θ - 1| * |heatKernel u v|
          ≤ (|θ| ^ 2 / 6) * |heatKernel u v| :=
            mul_le_mul_of_nonneg_right hsin (abs_nonneg _)
      _ = ((4 * Real.pi ^ 2 * η ^ 2 * Real.exp u * v ^ 2) / 6) *
            (|v| / 2 * Real.exp (u / 2) *
              Real.exp (-Real.pi * Real.exp u * v ^ 2)) := by
            rw [hθ2, hheat]
      _ = (Real.pi ^ 2 / 3) * η ^ 2 * Real.exp ((3 / 2 : ℝ) * u) * |v| ^ 3 *
            Real.exp (-Real.pi * Real.exp u * v ^ 2) := by
            have hexp3 : Real.exp u * Real.exp (u / 2) = Real.exp ((3 / 2 : ℝ) * u) := by
              rw [← Real.exp_add]
              congr 1
              ring
            have hv3 : v ^ 2 * |v| = |v| ^ 3 := by
              rw [← sq_abs v]
              ring
            rw [← hv3, ← hexp3]
            ring

/-! ## Gaussian change of variables and heat identity -/

theorem smoothBox_eq_gaussian_interval {B : ℕ} (s x : ℝ) (hs : 0 < s) :
    smoothBox B s x =
      ∫ v in (Real.sqrt s * (x - (B : ℝ) + 1 / 2))..(Real.sqrt s * (x + 1 / 2)),
        Real.exp (-Real.pi * v ^ 2) := by
  let f : ℝ → ℝ := fun v => Real.exp (-Real.pi * v ^ 2)
  have h := intervalIntegral.mul_integral_comp_sub_mul
    (f := f) (a := (-1 / 2 : ℝ)) (b := (B : ℝ) - 1 / 2)
    (c := Real.sqrt s) (d := Real.sqrt s * x)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
  have hleft : smoothBox B s x =
      Real.sqrt s * ∫ t in (-1 / 2 : ℝ)..((B : ℝ) - 1 / 2),
        f (Real.sqrt s * x - Real.sqrt s * t) := by
    unfold smoothBox
    refine (intervalIntegral.integral_const_mul (Real.sqrt s)
      (fun t : ℝ => Real.exp (-Real.pi * s * (x - t) ^ 2))).trans ?_
    have hEq : (fun t : ℝ => Real.exp (-Real.pi * s * (x - t) ^ 2)) =
        (fun t : ℝ => f (Real.sqrt s * x - Real.sqrt s * t)) := by
      funext t
      dsimp [f]
      rw [show Real.sqrt s * x - Real.sqrt s * t = Real.sqrt s * (x - t) by ring]
      rw [mul_pow, hsq]
      ring_nf
    rw [hEq]
  rw [hleft, h]
  change (∫ v in Real.sqrt s * x - Real.sqrt s * ((B : ℝ) - 1 / 2)..
      Real.sqrt s * x - Real.sqrt s * (-1 / 2), f v) =
    ∫ v in Real.sqrt s * (x - (B : ℝ) + 1 / 2)..Real.sqrt s * (x + 1 / 2), f v
  rw [show Real.sqrt s * x - Real.sqrt s * ((B : ℝ) - 1 / 2) =
      Real.sqrt s * (x - (B : ℝ) + 1 / 2) by ring,
    show Real.sqrt s * x - Real.sqrt s * (-1 / 2) =
      Real.sqrt s * (x + 1 / 2) by ring]

private lemma exp_neg_two_log_eq_inv_sq {B : ℕ} (hB : 0 < B) :
    Real.exp (-2 * Real.log (B : ℝ)) = 1 / (B : ℝ) ^ 2 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have h2 : Real.exp (2 * Real.log (B : ℝ)) = (B : ℝ) ^ 2 := by
    rw [show 2 * Real.log (B : ℝ) = Real.log ((B : ℝ) ^ 2) by
      rw [Real.log_pow]
      norm_num]
    exact Real.exp_log (by positivity)
  rw [show -2 * Real.log (B : ℝ) = -(2 * Real.log (B : ℝ)) by ring,
    Real.exp_neg, h2, one_div]

private lemma sqrt_exp_eq (u : ℝ) : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp]
  ring_nf

private lemma hasDerivAt_exp_half (u : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (u / 2)) (Real.exp (u / 2) / 2) u := by
  have hlin : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) u := by
    simpa using (hasDerivAt_id u).div_const 2
  have hcomp : HasDerivAt (fun u : ℝ => Real.exp (u / 2))
      (Real.exp (u / 2) * (1 / 2)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (u / 2)).comp u hlin
  simpa [div_eq_mul_inv] using hcomp

private lemma hasDerivAt_gaussianCDF (r : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ v in (0 : ℝ)..r, Real.exp (-Real.pi * v ^ 2))
      (Real.exp (-Real.pi * r ^ 2)) r := by
  have hcont : Continuous (fun v : ℝ => Real.exp (-Real.pi * v ^ 2)) := by fun_prop
  have hint : IntervalIntegrable (fun v : ℝ => Real.exp (-Real.pi * v ^ 2)) volume 0 r :=
    hcont.intervalIntegrable 0 r
  have hmeas : StronglyMeasurableAtFilter (fun v : ℝ => Real.exp (-Real.pi * v ^ 2))
      (𝓝 r) volume := hcont.stronglyMeasurableAtFilter volume (𝓝 r)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont.continuousAt

private lemma gaussian_deriv_term_eq_heatKernel (u c : ℝ) :
    Real.exp (-Real.pi * (Real.exp (u / 2) * c) ^ 2) *
        (Real.exp (u / 2) / 2 * c) = heatKernel u c := by
  have hexp2 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have harg : -Real.pi * (Real.exp (u / 2) * c) ^ 2 =
      -Real.pi * Real.exp u * c ^ 2 := by
    rw [mul_pow, hexp2]
    ring
  rw [harg]
  unfold heatKernel
  ring

private lemma hasDerivAt_smoothBox_exp {B : ℕ} (x u : ℝ) :
    HasDerivAt (fun u : ℝ => smoothBox B (Real.exp u) x)
      (heatKernel u (x + 1 / 2) - heatKernel u (x - (B : ℝ) + 1 / 2)) u := by
  let F : ℝ → ℝ := fun r => ∫ v in (0 : ℝ)..r, Real.exp (-Real.pi * v ^ 2)
  let c1 : ℝ := x + 1 / 2
  let c2 : ℝ := x - (B : ℝ) + 1 / 2
  have hcont : Continuous (fun v : ℝ => Real.exp (-Real.pi * v ^ 2)) := by fun_prop
  have hbox : ∀ u' : ℝ, smoothBox B (Real.exp u') x =
      F (Real.exp (u' / 2) * c1) - F (Real.exp (u' / 2) * c2) := by
    intro u'
    have hs : 0 < Real.exp u' := Real.exp_pos u'
    rw [smoothBox_eq_gaussian_interval (B := B) (x := x) (s := Real.exp u') hs]
    rw [sqrt_exp_eq u']
    have hF : F (Real.exp (u' / 2) * c1) - F (Real.exp (u' / 2) * c2) =
        ∫ v in (Real.exp (u' / 2) * c2)..(Real.exp (u' / 2) * c1),
          Real.exp (-Real.pi * v ^ 2) := by
      dsimp [F]
      exact intervalIntegral.integral_interval_sub_left
        (f := fun v : ℝ => Real.exp (-Real.pi * v ^ 2))
        (a := (0 : ℝ)) (b := Real.exp (u' / 2) * c1) (c := Real.exp (u' / 2) * c2)
        (hcont.intervalIntegrable 0 _) (hcont.intervalIntegrable 0 _)
    rw [hF]
  have hderiv : ∀ u' : ℝ, HasDerivAt (fun u' : ℝ => smoothBox B (Real.exp u') x)
      (Real.exp (-Real.pi * (Real.exp (u' / 2) * c1) ^ 2) *
          (Real.exp (u' / 2) / 2 * c1) -
        Real.exp (-Real.pi * (Real.exp (u' / 2) * c2) ^ 2) *
          (Real.exp (u' / 2) / 2 * c2)) u' := by
    intro u'
    have hfun : (fun u' : ℝ => smoothBox B (Real.exp u') x) =
        fun u' => F (Real.exp (u' / 2) * c1) - F (Real.exp (u' / 2) * c2) := funext hbox
    rw [hfun]
    have hb1 := (hasDerivAt_exp_half u').mul_const c1
    have hb2 := (hasDerivAt_exp_half u').mul_const c2
    have h1 := (hasDerivAt_gaussianCDF (Real.exp (u' / 2) * c1)).comp u' hb1
    have h2 := (hasDerivAt_gaussianCDF (Real.exp (u' / 2) * c2)).comp u' hb2
    exact h1.sub h2
  refine (hderiv u).congr_deriv ?_
  dsimp [c1, c2]
  rw [← gaussian_deriv_term_eq_heatKernel u (x + 1 / 2),
    ← gaussian_deriv_term_eq_heatKernel u (x - (B : ℝ) + 1 / 2)]

theorem smoothBox_heat_identity {B : ℕ} (hB : 0 < B) (x : ℝ) :
    smoothBox B 1 x - smoothBox B (1 / (B : ℝ) ^ 2) x =
      ∫ u in (-2 * Real.log (B : ℝ))..0,
        (heatKernel u (x + 1 / 2) - heatKernel u (x - (B : ℝ) + 1 / 2)) := by
  have hcont : Continuous (fun u : ℝ =>
      heatKernel u (x + 1 / 2) - heatKernel u (x - (B : ℝ) + 1 / 2)) := by
    unfold heatKernel
    fun_prop
  have hderiv : ∀ u ∈ Set.uIcc (-2 * Real.log (B : ℝ)) 0,
      HasDerivAt (fun u : ℝ => smoothBox B (Real.exp u) x)
        (heatKernel u (x + 1 / 2) - heatKernel u (x - (B : ℝ) + 1 / 2)) u := by
    intro u _
    exact hasDerivAt_smoothBox_exp x u
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -2 * Real.log (B : ℝ)) (b := 0) hderiv (hcont.intervalIntegrable _ _)
  have hneg := exp_neg_two_log_eq_inv_sq hB
  calc
    smoothBox B 1 x - smoothBox B (1 / (B : ℝ) ^ 2) x
        = smoothBox B (Real.exp 0) x -
            smoothBox B (Real.exp (-2 * Real.log (B : ℝ))) x := by
          rw [Real.exp_zero, hneg]
    _ = (fun u : ℝ => smoothBox B (Real.exp u) x) 0 -
          (fun u : ℝ => smoothBox B (Real.exp u) x) (-2 * Real.log (B : ℝ)) := rfl
    _ = ∫ u in (-2 * Real.log (B : ℝ))..0,
          (heatKernel u (x + 1 / 2) - heatKernel u (x - (B : ℝ) + 1 / 2)) := hftc.symm

/-! ## Pointwise one-scale smooth box bounds -/

private lemma integral_gaussian_density :
    ∫ v : ℝ, Real.exp (-Real.pi * v ^ 2) = 1 := by
  have h := integral_gaussian Real.pi
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  rw [div_self hpi, Real.sqrt_one] at h
  exact h

private lemma smoothBox_one_nonneg (B : ℕ) (x : ℝ) :
    0 ≤ smoothBox B 1 x := by
  rw [smoothBox_eq_gaussian_interval (B := B) (x := x) (s := 1) (by norm_num)]
  simp only [Real.sqrt_one, one_mul]
  apply intervalIntegral.integral_nonneg
  · have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    linarith
  · intro v _
    exact Real.exp_nonneg _

private lemma gaussian_tail_moment_one {d : ℝ} (_hd : 0 ≤ d) :
    ∫ v in Set.Ioi d, v * Real.exp (-Real.pi * v ^ 2) =
      Real.exp (-Real.pi * d ^ 2) / (2 * Real.pi) := by
  let F : ℝ → ℝ := fun v => -(1 / (2 * Real.pi)) * Real.exp (-Real.pi * v ^ 2)
  have hderiv : ∀ v ∈ Set.Ici d, HasDerivAt F (v * Real.exp (-Real.pi * v ^ 2)) v := by
    intro v _
    exact hasDerivAt_gaussian_antideriv v
  have hint : IntegrableOn (fun v : ℝ => v * Real.exp (-Real.pi * v ^ 2)) (Set.Ioi d) := by
    have h := integrable_pow_mul_gaussian_K 1
    simpa [pow_one] using h.integrableOn
  have hbase : Tendsto (fun v : ℝ => Real.exp (-Real.pi * v ^ 2)) atTop (𝓝 0) := by
    have hbase0 : Tendsto
        (fun v : ℝ => |v| ^ (((0 : ℕ) : ℝ)) * Real.exp (-Real.pi * v ^ 2))
        atTop (𝓝 0) :=
      (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact Real.pi_pos
        ((0 : ℕ) : ℝ)).mono_left atTop_le_cocompact
    refine hbase0.congr' ?_
    filter_upwards with v
    simp
  have htend : Tendsto F atTop (𝓝 0) := by
    have := hbase.const_mul (-(1 / (2 * Real.pi)))
    simpa [F] using this
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (a := d) hderiv hint htend
  rw [h]
  dsimp [F]
  field_simp [ne_of_gt Real.pi_pos]
  ring

private lemma gaussian_tail_Ioi_le_exp {d : ℝ} (hd : 1 / 2 ≤ d) :
    ∫ v in Set.Ioi d, Real.exp (-Real.pi * v ^ 2) ≤ Real.exp (-Real.pi * d ^ 2) := by
  have hdpos : 0 < d := by linarith
  have hIntExp : Integrable (fun v : ℝ => Real.exp (-Real.pi * v ^ 2)) :=
    integrable_exp_neg_mul_sq Real.pi_pos
  have hIntMoment : Integrable (fun v : ℝ => v * Real.exp (-Real.pi * v ^ 2)) := by
    have h := integrable_pow_mul_gaussian_K 1
    simpa [pow_one] using h
  have hintL : IntegrableOn (fun v : ℝ => Real.exp (-Real.pi * v ^ 2)) (Set.Ioi d) :=
    hIntExp.integrableOn
  have hintR : IntegrableOn
      (fun v : ℝ => (1 / d) * (v * Real.exp (-Real.pi * v ^ 2))) (Set.Ioi d) :=
    (hIntMoment.const_mul (1 / d)).integrableOn
  have hmono : ∫ v in Set.Ioi d, Real.exp (-Real.pi * v ^ 2) ≤
      ∫ v in Set.Ioi d, (1 / d) * (v * Real.exp (-Real.pi * v ^ 2)) := by
    apply MeasureTheory.setIntegral_mono_on hintL hintR measurableSet_Ioi
    intro v hv
    have hvgt : d < v := hv
    have hcoef : (1 : ℝ) ≤ (1 / d) * v := by
      rw [one_div, inv_mul_eq_div]
      exact (one_le_div hdpos).mpr (le_of_lt hvgt)
    calc
      Real.exp (-Real.pi * v ^ 2) = 1 * Real.exp (-Real.pi * v ^ 2) := by ring
      _ ≤ ((1 / d) * v) * Real.exp (-Real.pi * v ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
      _ = (1 / d) * (v * Real.exp (-Real.pi * v ^ 2)) := by ring
  have hval : ∫ v in Set.Ioi d, (1 / d) * (v * Real.exp (-Real.pi * v ^ 2)) =
      (1 / d) * (Real.exp (-Real.pi * d ^ 2) / (2 * Real.pi)) := by
    rw [MeasureTheory.integral_const_mul, gaussian_tail_moment_one (le_of_lt hdpos)]
  have hEpos : 0 < Real.exp (-Real.pi * d ^ 2) := Real.exp_pos _
  have hden : (1 : ℝ) ≤ 2 * Real.pi * d := by
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [hd]
  calc
    ∫ v in Set.Ioi d, Real.exp (-Real.pi * v ^ 2)
        ≤ ∫ v in Set.Ioi d, (1 / d) * (v * Real.exp (-Real.pi * v ^ 2)) := hmono
    _ = (1 / d) * (Real.exp (-Real.pi * d ^ 2) / (2 * Real.pi)) := hval
    _ = Real.exp (-Real.pi * d ^ 2) / (2 * Real.pi * d) := by
          field_simp [hdpos.ne', Real.pi_ne_zero]
    _ ≤ Real.exp (-Real.pi * d ^ 2) := by
          have hpos : 0 < 2 * Real.pi * d := by positivity
          rw [div_le_iff₀ hpos]
          nlinarith [hEpos, hden]

private lemma smoothBox_one_neg_bound (B : ℕ) (z : ℤ) (hz : z < 0) :
    0 ≤ smoothBox B 1 (z : ℝ) ∧
      smoothBox B 1 (z : ℝ) ≤ Real.exp (-Real.pi * ((z : ℝ) + 1 / 2) ^ 2) := by
  constructor
  · exact smoothBox_one_nonneg B (z : ℝ)
  · rw [smoothBox_eq_gaussian_interval (B := B) (x := (z : ℝ)) (s := 1) (by norm_num)]
    simp only [Real.sqrt_one, one_mul]
    let f : ℝ → ℝ := fun v => Real.exp (-Real.pi * v ^ 2)
    let a : ℝ := (z : ℝ) - (B : ℝ) + 1 / 2
    let b : ℝ := (z : ℝ) + 1 / 2
    have hzle : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    have hbneg : b < 0 := by dsimp [b]; linarith
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hcont : Continuous f := by dsimp [f]; fun_prop
    have hInt : Integrable f := by
      dsimp [f]
      exact integrable_exp_neg_mul_sq Real.pi_pos
    have hcomp : ∫ v in a..b, f v = ∫ v in -b..-a, f v := by
      have h := intervalIntegral.integral_comp_neg (f := f) (a := a) (b := b)
      simpa [f, neg_sq] using h
    let d : ℝ := -b
    have hd : 1 / 2 ≤ d := by dsimp [d, b]; linarith
    have hd_le : d ≤ -a := by dsimp [d, a, b]; linarith
    have hIntIoi : IntegrableOn f (Set.Ioi (-a)) := hInt.integrableOn
    have hsplit := intervalIntegral.integral_interval_add_Ioi' (f := f)
      (hcont.intervalIntegrable d (-a)) hIntIoi
    have htail_nonneg : 0 ≤ ∫ v in Set.Ioi (-a), f v :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun v _ => Real.exp_nonneg _)
    have hle : ∫ v in d..(-a), f v ≤ ∫ v in Set.Ioi d, f v := by
      linarith [hsplit, htail_nonneg]
    have hbound : ∫ v in Set.Ioi d, f v ≤ Real.exp (-Real.pi * d ^ 2) := by
      dsimp [f]
      exact gaussian_tail_Ioi_le_exp hd
    calc
      ∫ v in a..b, f v = ∫ v in -b..-a, f v := hcomp
      _ = ∫ v in d..(-a), f v := rfl
      _ ≤ ∫ v in Set.Ioi d, f v := hle
      _ ≤ Real.exp (-Real.pi * d ^ 2) := hbound
      _ = Real.exp (-Real.pi * ((z : ℝ) + 1 / 2) ^ 2) := by
            congr 1
            dsimp [d, b]
            ring

private lemma smoothBox_one_ge_B_bound (B : ℕ) (z : ℤ) (hz : (B : ℤ) ≤ z) :
    0 ≤ smoothBox B 1 (z : ℝ) ∧
      smoothBox B 1 (z : ℝ) ≤
        Real.exp (-Real.pi * ((z : ℝ) - (B : ℝ) + 1 / 2) ^ 2) := by
  constructor
  · exact smoothBox_one_nonneg B (z : ℝ)
  · rw [smoothBox_eq_gaussian_interval (B := B) (x := (z : ℝ)) (s := 1) (by norm_num)]
    simp only [Real.sqrt_one, one_mul]
    let f : ℝ → ℝ := fun v => Real.exp (-Real.pi * v ^ 2)
    let a : ℝ := (z : ℝ) - (B : ℝ) + 1 / 2
    let b : ℝ := (z : ℝ) + 1 / 2
    have hzB : (B : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have ha : 1 / 2 ≤ a := by dsimp [a]; linarith
    have hcont : Continuous f := by dsimp [f]; fun_prop
    have hInt : Integrable f := by
      dsimp [f]
      exact integrable_exp_neg_mul_sq Real.pi_pos
    have hsplit := intervalIntegral.integral_interval_add_Ioi' (f := f)
      (hcont.intervalIntegrable a b) (hInt.integrableOn (s := Set.Ioi b))
    have htail_nonneg : 0 ≤ ∫ v in Set.Ioi b, f v :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun v _ => Real.exp_nonneg _)
    have hle : ∫ v in a..b, f v ≤ ∫ v in Set.Ioi a, f v := by linarith
    have hbound : ∫ v in Set.Ioi a, f v ≤ Real.exp (-Real.pi * a ^ 2) := by
      dsimp [f]
      exact gaussian_tail_Ioi_le_exp ha
    calc
      ∫ v in a..b, f v ≤ ∫ v in Set.Ioi a, f v := hle
      _ ≤ Real.exp (-Real.pi * a ^ 2) := hbound
      _ = Real.exp (-Real.pi * ((z : ℝ) - (B : ℝ) + 1 / 2) ^ 2) := rfl

private lemma smoothBox_one_interior_bound {B : ℕ} (hB : 2 ≤ B) (z : ℤ)
    (hz0 : 0 ≤ z) (hzB : z < B) :
    |smoothBox B 1 (z : ℝ) - 1| ≤
      Real.exp (-Real.pi * ((z : ℝ) + 1 / 2) ^ 2) +
        Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (z : ℝ)) ^ 2) := by
  rw [smoothBox_eq_gaussian_interval (B := B) (x := (z : ℝ)) (s := 1) (by norm_num)]
  simp only [Real.sqrt_one, one_mul]
  let f : ℝ → ℝ := fun v => Real.exp (-Real.pi * v ^ 2)
  let a : ℝ := (z : ℝ) - (B : ℝ) + 1 / 2
  let b : ℝ := (z : ℝ) + 1 / 2
  have hz0r : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
  have hzB' : (z : ℝ) ≤ (B : ℝ) - 1 := by
    have h : z ≤ (B : ℤ) - 1 := by omega
    have h' : (z : ℝ) ≤ ((B : ℤ) - 1 : ℤ) := by exact_mod_cast h
    norm_num at h'
    exact h'
  have hB2r : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have ha_neg : a < 0 := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hdL : 1 / 2 ≤ -a := by dsimp [a]; linarith
  have hdR : 1 / 2 ≤ b := by dsimp [b]; linarith
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hInt : Integrable f := by
    dsimp [f]
    exact integrable_exp_neg_mul_sq Real.pi_pos
  have hIntIic_a : IntegrableOn f (Set.Iic a) := hInt.integrableOn
  have hIntIoi_a : IntegrableOn f (Set.Ioi a) := hInt.integrableOn
  have hIntIoi_b : IntegrableOn f (Set.Ioi b) := hInt.integrableOn
  have hsplit_Iic := intervalIntegral.integral_Iic_add_Ioi (f := f) (b := a)
    hIntIic_a hIntIoi_a
  have hsplit_ab := intervalIntegral.integral_interval_add_Ioi (f := f) (a := a) (b := b)
    hIntIoi_a hIntIoi_b
  have htotal : ∫ v : ℝ, f v = 1 := by
    dsimp [f]
    exact integral_gaussian_density
  have hone_minus : 1 - (∫ v in a..b, f v) =
      (∫ v in Set.Iic a, f v) + (∫ v in Set.Ioi b, f v) := by
    linarith [hsplit_Iic, hsplit_ab, htotal]
  have hleft_eq : ∫ v in Set.Iic a, f v = ∫ v in Set.Ioi (-a), f v := by
    have hcomp := integral_comp_neg_Iic (c := a) (f := f)
    simpa [f, neg_sq] using hcomp
  have hleft_bound : ∫ v in Set.Iic a, f v ≤ Real.exp (-Real.pi * (-a) ^ 2) := by
    rw [hleft_eq]
    dsimp [f]
    exact gaussian_tail_Ioi_le_exp hdL
  have hright_bound : ∫ v in Set.Ioi b, f v ≤ Real.exp (-Real.pi * b ^ 2) := by
    dsimp [f]
    exact gaussian_tail_Ioi_le_exp hdR
  have htail_nonneg : 0 ≤
      (∫ v in Set.Iic a, f v) + (∫ v in Set.Ioi b, f v) := by
    apply add_nonneg
    · exact MeasureTheory.setIntegral_nonneg measurableSet_Iic (fun v _ => Real.exp_nonneg _)
    · exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun v _ => Real.exp_nonneg _)
  have hsub_nonneg : 0 ≤ 1 - (∫ v in a..b, f v) := by
    rw [hone_minus]
    exact htail_nonneg
  have habs : |(∫ v in a..b, f v) - 1| =
      1 - (∫ v in a..b, f v) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs, hone_minus]
  have hleft_form : Real.exp (-Real.pi * (-a) ^ 2) =
      Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (z : ℝ)) ^ 2) := by
    congr 1
    dsimp [a]
    ring
  have hright_form : Real.exp (-Real.pi * b ^ 2) =
      Real.exp (-Real.pi * ((z : ℝ) + 1 / 2) ^ 2) := by
    congr 1
  rw [hleft_form] at hleft_bound
  rw [hright_form] at hright_bound
  have hsum := add_le_add hleft_bound hright_bound
  simpa [add_comm] using hsum

private lemma smoothBox_one_le_one (B : ℕ) (z : ℤ) :
    smoothBox B 1 (z : ℝ) ≤ 1 := by
  rw [smoothBox_eq_gaussian_interval (B := B) (x := (z : ℝ)) (s := 1) (by norm_num)]
  simp only [Real.sqrt_one, one_mul]
  let f : ℝ → ℝ := fun v => Real.exp (-Real.pi * v ^ 2)
  let a : ℝ := (z : ℝ) - (B : ℝ) + 1 / 2
  let b : ℝ := (z : ℝ) + 1 / 2
  have hab : a ≤ b := by
    dsimp [a, b]
    have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    linarith
  rw [intervalIntegral.integral_of_le hab]
  have hsubset : Set.Ioc a b ≤ᵐ[volume] Set.univ :=
    Filter.Eventually.of_forall (fun v _ => Set.mem_univ v)
  have hmono := MeasureTheory.setIntegral_mono_set
    (f := f) (s := Set.Ioc a b) (t := Set.univ) (μ := volume)
    ((integrable_exp_neg_mul_sq Real.pi_pos).integrableOn)
    (Filter.Eventually.of_forall (fun v => Real.exp_nonneg _)) hsubset
  have htotal : ∫ v : ℝ, f v = 1 := by
    dsimp [f]
    exact integral_gaussian_density
  rw [MeasureTheory.setIntegral_univ] at hmono
  rwa [htotal] at hmono

private lemma smoothBox_one_pointwise_error (B : ℕ) (hB : 2 ≤ B) (z : ℤ) :
    |smoothBox B 1 (z : ℝ) - (if 0 ≤ z ∧ z < (B : ℤ) then (1 : ℝ) else 0)| ≤
      Real.exp (-Real.pi * ((z : ℝ) + 1 / 2) ^ 2) +
        Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (z : ℝ)) ^ 2) := by
  by_cases hz0 : z < 0
  · have hb := smoothBox_one_neg_bound B z hz0
    have hcond : ¬ (0 ≤ z ∧ z < (B : ℤ)) := by omega
    rw [ite_eq_right hcond, sub_zero, abs_of_nonneg hb.1]
    have hexp : 0 ≤ Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (z : ℝ)) ^ 2) :=
      Real.exp_nonneg _
    linarith [hb.2]
  · by_cases hzB : (B : ℤ) ≤ z
    · have hb := smoothBox_one_ge_B_bound B z hzB
      have hcond : ¬ (0 ≤ z ∧ z < (B : ℤ)) := by omega
      rw [ite_eq_right hcond, sub_zero, abs_of_nonneg hb.1]
      have hsquare : ((z : ℝ) - (B : ℝ) + 1 / 2) ^ 2 =
          ((B : ℝ) - 1 / 2 - (z : ℝ)) ^ 2 := by ring
      have hexp : 0 ≤ Real.exp (-Real.pi * ((z : ℝ) + 1 / 2) ^ 2) := Real.exp_nonneg _
      rw [hsquare] at hb
      linarith [hb.2]
    · have hz0' : 0 ≤ z := by omega
      have hzB' : z < B := by omega
      have hcond : 0 ≤ z ∧ z < (B : ℤ) := ⟨hz0', hzB'⟩
      rw [ite_eq_left hcond]
      exact smoothBox_one_interior_bound hB z hz0' hzB'

private lemma smoothBox_one_mem_Icc (B : ℕ) (_hB : 2 ≤ B) (z : ℤ) :
    0 ≤ smoothBox B 1 (z : ℝ) ∧ smoothBox B 1 (z : ℝ) ≤ 1 :=
  ⟨smoothBox_one_nonneg B (z : ℝ), smoothBox_one_le_one B z⟩

private lemma boxIndicator_sub_smoothBox_norm_le_one {B : ℕ} (hB : 2 ≤ B) (m : ℤ) :
    ‖boxIndicator B m - (smoothBox B 1 (m : ℝ) : ℂ)‖ ≤ 1 := by
  have hmem := smoothBox_one_mem_Icc B hB m
  unfold boxIndicator
  by_cases hcond : 0 ≤ m ∧ m < (B : ℤ)
  · rw [ite_eq_left hcond]
    have h1 : (1 : ℂ) - (smoothBox B 1 (m : ℝ) : ℂ) =
        ((1 - smoothBox B 1 (m : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hmem.2])]
    linarith [hmem.1]
  · rw [ite_eq_right hcond]
    have h1 : (0 : ℂ) - (smoothBox B 1 (m : ℝ) : ℂ) =
        ((-smoothBox B 1 (m : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hmem.1]
    exact hmem.2

/-! ## Endpoint tail weighted `ℓ¹` estimate -/

private lemma thirtytwo_le_exp_four_pi : (32 : ℝ) ≤ Real.exp (4 * Real.pi) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h12 : (12 : ℝ) ≤ 4 * Real.pi := by linarith
  have hmono : Real.exp 12 ≤ Real.exp (4 * Real.pi) := Real.exp_le_exp.mpr h12
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 :=
    pow_le_pow_left₀ (by norm_num) he1.le 12
  have h12eq : Real.exp 12 = (Real.exp 1) ^ 12 := by
    have h := Real.exp_nat_mul (1 : ℝ) 12
    have harg : ((12 : ℕ) : ℝ) * 1 = 12 := by norm_num
    rw [harg] at h
    exact h
  have h32 : (32 : ℝ) ≤ (Real.exp 1) ^ 12 := by
    have h4096 : (2 : ℝ) ^ 12 = 4096 := by norm_num
    rw [h4096] at hpow
    norm_num at hpow ⊢
    linarith
  calc
    (32 : ℝ) ≤ (Real.exp 1) ^ 12 := h32
    _ = Real.exp 12 := h12eq.symm
    _ ≤ Real.exp (4 * Real.pi) := hmono

private lemma exp_neg_four_pi_le_inv32 :
    Real.exp (-(4 * Real.pi)) ≤ 1 / 32 := by
  have h := thirtytwo_le_exp_four_pi
  have hpos : 0 < Real.exp (4 * Real.pi) := Real.exp_pos _
  rw [Real.exp_neg]
  have hinv : (Real.exp (4 * Real.pi))⁻¹ ≤ (32 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h
  simpa [one_div] using hinv

private lemma summable_of_step_half {f : ℕ → ℝ} (hnonneg : ∀ n, 0 ≤ f n)
    (hstep : ∀ n, f (n + 1) ≤ (1 / 2) * f n) :
    Summable f ∧ ∑' n : ℕ, f n ≤ 2 * f 0 := by
  have hbound : ∀ n : ℕ, f n ≤ (1 / 2 : ℝ) ^ n * f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          f (n + 1) ≤ (1 / 2) * f n := hstep n
          _ ≤ (1 / 2) * ((1 / 2) ^ n * f 0) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2) ^ (n + 1) * f 0 := by ring
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * f 0) := by
    have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_abs_lt_one (by norm_num)
    exact hg.mul_right (f 0)
  have hsum : Summable f :=
    Summable.of_nonneg_of_le hnonneg hbound hgeom
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hbound hgeom
  have hgsum : ∑' n : ℕ, (1 / 2 : ℝ) ^ n * f 0 = 2 * f 0 := by
    rw [tsum_mul_right, tsum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)]
    norm_num
  rwa [hgsum] at hle

private lemma sum_range_le_two_mul_of_step_half {f : ℕ → ℝ} (hnonneg : ∀ n, 0 ≤ f n)
    (hstep : ∀ n, f (n + 1) ≤ (1 / 2) * f n) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n ≤ 2 * f 0 := by
  have h := summable_of_step_half hnonneg hstep
  have hle := h.1.sum_le_tsum (Finset.range N) (fun n _ => hnonneg n)
  exact le_trans hle h.2

private lemma tsum_eq_tsum_shift_of_zero {f : ℕ → ℝ} {k : ℕ}
    (hf0 : ∀ n < k, f n = 0) (hshift : Summable (fun n : ℕ => f (n + k))) :
    ∑' n : ℕ, f n = ∑' n : ℕ, f (n + k) := by
  have hzero : ∑ i ∈ Finset.range k, f i = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    exact hf0 i (Finset.mem_range.mp hi)
  have hleft : HasSum (fun n : ℕ => f (n + k))
      ((∑' n : ℕ, f (n + k)) - ∑ i ∈ Finset.range k, f i) := by
    simpa [hzero] using hshift.hasSum
  have hright : HasSum f (∑' n : ℕ, f (n + k)) := (hasSum_nat_add_iff' k).mp hleft
  exact hright.tsum_eq

private lemma shifted_gaussian_step_le_inv32 {c : ℝ} (hc : 3 / 2 ≤ c) (n : ℕ) :
    Real.exp (-Real.pi * (c + ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
      (1 / 32) * Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) := by
  have hx : (3 / 2 : ℝ) ≤ c + (n : ℝ) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hdiff : (c + ((n + 1 : ℕ) : ℝ)) ^ 2 - (c + (n : ℝ)) ^ 2 =
      2 * (c + (n : ℝ)) + 1 := by
    push_cast
    ring
  have hsquare : (c + ((n + 1 : ℕ) : ℝ)) ^ 2 =
      (c + (n : ℝ)) ^ 2 + (2 * (c + (n : ℝ)) + 1) := by
    rw [← hdiff]
    ring
  have hge : (4 : ℝ) ≤ 2 * (c + (n : ℝ)) + 1 := by linarith
  have hpi_ge : 4 * Real.pi ≤ Real.pi * (2 * (c + (n : ℝ)) + 1) := by
    nlinarith [Real.pi_pos, hge]
  have harg : -Real.pi * (c + ((n + 1 : ℕ) : ℝ)) ^ 2 =
      -Real.pi * (c + (n : ℝ)) ^ 2 - Real.pi * (2 * (c + (n : ℝ)) + 1) := by
    rw [hsquare]
    ring
  have hle_arg : -Real.pi * (c + ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
      -Real.pi * (c + (n : ℝ)) ^ 2 + -(4 * Real.pi) := by
    rw [harg]
    linarith
  have hExp := Real.exp_le_exp.mpr hle_arg
  rw [Real.exp_add] at hExp
  have hexp4 := exp_neg_four_pi_le_inv32
  calc
    Real.exp (-Real.pi * (c + ((n + 1 : ℕ) : ℝ)) ^ 2)
        ≤ Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) * Real.exp (-(4 * Real.pi)) := hExp
    _ ≤ Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) * (1 / 32) :=
          mul_le_mul_of_nonneg_left hexp4 (Real.exp_nonneg _)
    _ = (1 / 32) * Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) := by ring

private lemma summable_shifted_gaussian_nat {c : ℝ} (hc : 3 / 2 ≤ c) :
    Summable (fun n : ℕ => Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2)) ∧
    ∑' n : ℕ, Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) ≤
      2 * Real.exp (-Real.pi * c ^ 2) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) :=
    fun _ => Real.exp_nonneg _
  have hstep : ∀ n : ℕ,
      Real.exp (-Real.pi * (c + ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
        (1 / 2) * Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) := by
    intro n
    have h := shifted_gaussian_step_le_inv32 hc n
    have hp : 0 ≤ Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) := Real.exp_nonneg _
    linarith
  simpa using summable_of_step_half hnonneg hstep

private lemma weighted_shifted_gaussian_step_half {B : ℕ} (hB : 1 ≤ B)
    {A c : ℝ} (hA : 1 ≤ A) (hc : 3 / 2 ≤ c) (n : ℕ) :
    (A + ((n + 1 : ℕ) : ℝ) / (B : ℝ)) ^ 4 *
        Real.exp (-Real.pi * (c + ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
      (1 / 2) * ((A + (n : ℝ) / (B : ℝ)) ^ 4 *
        Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hnn : 0 ≤ (n : ℝ) / (B : ℝ) := by positivity
  have hbase_nonneg : 0 ≤ A + (n : ℝ) / (B : ℝ) := by linarith
  have hle : A + ((n + 1 : ℕ) : ℝ) / (B : ℝ) ≤
      2 * (A + (n : ℝ) / (B : ℝ)) := by
    have hcast : ((n + 1 : ℕ) : ℝ) / (B : ℝ) =
        (n : ℝ) / (B : ℝ) + 1 / (B : ℝ) := by
      push_cast
      field_simp [hBpos.ne']
    rw [hcast]
    have hB1r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hfrac : (1 : ℝ) / (B : ℝ) ≤ 1 := (div_le_one hBpos).mpr hB1r
    linarith
  have hnew_nonneg : 0 ≤ A + ((n + 1 : ℕ) : ℝ) / (B : ℝ) := by
    have : 0 ≤ ((n + 1 : ℕ) : ℝ) / (B : ℝ) := by positivity
    linarith
  have hweight : (A + ((n + 1 : ℕ) : ℝ) / (B : ℝ)) ^ 4 ≤
      16 * (A + (n : ℝ) / (B : ℝ)) ^ 4 := by
    calc
      (A + ((n + 1 : ℕ) : ℝ) / (B : ℝ)) ^ 4
          ≤ (2 * (A + (n : ℝ) / (B : ℝ))) ^ 4 :=
            pow_le_pow_left₀ hnew_nonneg hle 4
      _ = 16 * (A + (n : ℝ) / (B : ℝ)) ^ 4 := by ring
  have hexp := shifted_gaussian_step_le_inv32 hc n
  have hW_nonneg : 0 ≤ (A + (n : ℝ) / (B : ℝ)) ^ 4 := pow_nonneg hbase_nonneg 4
  have hE_nonneg : 0 ≤ Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) := Real.exp_nonneg _
  have hEnew_nonneg : 0 ≤ Real.exp (-Real.pi * (c + ((n + 1 : ℕ) : ℝ)) ^ 2) :=
    Real.exp_nonneg _
  calc
    (A + ((n + 1 : ℕ) : ℝ) / (B : ℝ)) ^ 4 *
        Real.exp (-Real.pi * (c + ((n + 1 : ℕ) : ℝ)) ^ 2)
        ≤ (16 * (A + (n : ℝ) / (B : ℝ)) ^ 4) *
            Real.exp (-Real.pi * (c + ((n + 1 : ℕ) : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hweight hEnew_nonneg
    _ ≤ (16 * (A + (n : ℝ) / (B : ℝ)) ^ 4) *
          ((1 / 32) * Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (1 / 2) * ((A + (n : ℝ) / (B : ℝ)) ^ 4 *
          Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2)) := by ring

private lemma summable_weighted_shifted_gaussian_nat {B : ℕ} (hB : 16 ≤ B)
    {A c : ℝ} (hA : 1 ≤ A) (hc : 3 / 2 ≤ c) :
    Summable (fun n : ℕ => (A + (n : ℝ) / (B : ℝ)) ^ 4 *
      Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2)) ∧
    ∑' n : ℕ, (A + (n : ℝ) / (B : ℝ)) ^ 4 *
      Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) ≤
      2 * (A ^ 4 * Real.exp (-Real.pi * c ^ 2)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hnonneg : ∀ n : ℕ, 0 ≤ (A + (n : ℝ) / (B : ℝ)) ^ 4 *
      Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2) := by
    intro n
    have hnn : 0 ≤ (n : ℝ) / (B : ℝ) := by positivity
    exact mul_nonneg (pow_nonneg (by linarith : 0 ≤ A + (n : ℝ) / (B : ℝ)) 4)
      (Real.exp_nonneg _)
  have hstep : ∀ n : ℕ,
      (A + ((n + 1 : ℕ) : ℝ) / (B : ℝ)) ^ 4 *
          Real.exp (-Real.pi * (c + ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
        (1 / 2) * ((A + (n : ℝ) / (B : ℝ)) ^ 4 *
          Real.exp (-Real.pi * (c + (n : ℝ)) ^ 2)) := by
    intro n
    exact weighted_shifted_gaussian_step_half (by omega : 1 ≤ B) hA hc n
  have h := summable_of_step_half hnonneg hstep
  refine ⟨h.1, ?_⟩
  have h0 : (A + ((0 : ℕ) : ℝ) / (B : ℝ)) ^ 4 *
      Real.exp (-Real.pi * (c + ((0 : ℕ) : ℝ)) ^ 2) =
      A ^ 4 * Real.exp (-Real.pi * c ^ 2) := by simp
  have hle := h.2
  rwa [h0] at hle

private lemma sum_Icc_nat_eq_sum_range (a b : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc a b, f n = ∑ m ∈ Finset.range (b + 1 - a), f (a + m) := by
  by_cases hab : a ≤ b
  · have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
  · have hIcc : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    have hzero : b + 1 - a = 0 := by omega
    simp [hIcc, hzero]

def endpointRange (B : ℕ) (K : ℕ) : Finset ℤ :=
  Finset.Icc (-(K : ℤ)) (K : ℤ) ∪
    Finset.Icc ((B : ℤ) - 1 - (K : ℤ)) ((B : ℤ) - 1 + (K : ℤ))

private def smoothBoxTailFun (B : ℕ) (K : ℕ) (z : ℤ) : ℝ :=
  if z ∈ endpointRange B K then 0 else
    boxWeight B z *
      |smoothBox B 1 (z : ℝ) - (if 0 ≤ z ∧ z < (B : ℤ) then (1 : ℝ) else 0)|

private lemma smoothBoxTailFun_nonneg (B K : ℕ) (z : ℤ) :
    0 ≤ smoothBoxTailFun B K z := by
  dsimp [smoothBoxTailFun]
  by_cases hz : z ∈ endpointRange B K
  · rw [ite_eq_left hz]
  · rw [ite_eq_right hz]
    exact mul_nonneg (boxWeight_nonneg B z) (abs_nonneg _)

private lemma exp_neg_pi_sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-Real.pi * b ^ 2) ≤ Real.exp (-Real.pi * a ^ 2) := by
  apply Real.exp_le_exp.mpr
  have hsq : a ^ 2 ≤ b ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by linarith)]
  nlinarith [Real.pi_pos, hsq]

private lemma boxWeight_nat_eq (B n : ℕ) :
    boxWeight B (n : ℤ) = (1 + (n : ℝ) / (B : ℝ)) ^ 4 := by
  unfold boxWeight
  have hcast : (((n : ℤ) : ℝ)) = (n : ℝ) := by push_cast; ring
  rw [hcast, abs_of_nonneg (by positivity)]

private lemma boxWeight_neg_succ (B n : ℕ) :
    boxWeight B (-((n : ℤ) + 1)) = (1 + ((n : ℝ) + 1) / (B : ℝ)) ^ 4 := by
  unfold boxWeight
  have hzr : (((-((n : ℤ) + 1) : ℤ) : ℝ)) = -((n : ℝ) + 1) := by push_cast; ring
  rw [hzr, abs_neg, abs_of_nonneg (by positivity)]

private lemma weighted_shifted_tail_le {B : ℕ} (hB : 16 ≤ B)
    {A C c : ℝ} (hA : 1 ≤ A) (hc : 3 / 2 ≤ c) (hC : A ^ 4 ≤ C) :
    Summable (fun m : ℕ => (A + (m : ℝ) / (B : ℝ)) ^ 4 *
      Real.exp (-Real.pi * (c + (m : ℝ)) ^ 2)) ∧
    ∑' m : ℕ, (A + (m : ℝ) / (B : ℝ)) ^ 4 *
      Real.exp (-Real.pi * (c + (m : ℝ)) ^ 2) ≤
      (2 * C) * Real.exp (-Real.pi * c ^ 2) := by
  have h := summable_weighted_shifted_gaussian_nat hB hA hc
  refine ⟨h.1, ?_⟩
  calc
    ∑' m : ℕ, (A + (m : ℝ) / (B : ℝ)) ^ 4 *
        Real.exp (-Real.pi * (c + (m : ℝ)) ^ 2)
        ≤ 2 * (A ^ 4 * Real.exp (-Real.pi * c ^ 2)) := h.2
    _ = 2 * A ^ 4 * Real.exp (-Real.pi * c ^ 2) := by ring
    _ ≤ 2 * C * Real.exp (-Real.pi * c ^ 2) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

private lemma sum_range_gaussian_le {c : ℝ} (hc : 3 / 2 ≤ c) (len : ℕ) :
    ∑ m ∈ Finset.range len, Real.exp (-Real.pi * (c + (m : ℝ)) ^ 2) ≤
      2 * Real.exp (-Real.pi * c ^ 2) := by
  have hstep : ∀ m : ℕ,
      Real.exp (-Real.pi * (c + ((m + 1 : ℕ) : ℝ)) ^ 2) ≤
        (1 / 2) * Real.exp (-Real.pi * (c + (m : ℝ)) ^ 2) := by
    intro m
    have h := shifted_gaussian_step_le_inv32 hc m
    have hp := Real.exp_nonneg (-Real.pi * (c + (m : ℝ)) ^ 2)
    linarith
  have hnonneg : ∀ m : ℕ, 0 ≤ Real.exp (-Real.pi * (c + (m : ℝ)) ^ 2) :=
    fun _ => Real.exp_nonneg _
  have h := sum_range_le_two_mul_of_step_half hnonneg hstep len
  calc
    ∑ m ∈ Finset.range len, Real.exp (-Real.pi * (c + (m : ℝ)) ^ 2)
        ≤ 2 * Real.exp (-Real.pi * (c + ((0 : ℕ) : ℝ)) ^ 2) := h
    _ = 2 * Real.exp (-Real.pi * c ^ 2) := by
          have h0 : c + ((0 : ℕ) : ℝ) = c := by norm_num
          rw [h0]

private lemma sum_Icc_symmetric_gaussian_le {B K : ℕ} (hKB : 2 * K + 2 ≤ B) :
    ∑ n ∈ Finset.Icc (K + 1) (B - 2 - K),
      (Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) +
       Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (n : ℝ)) ^ 2)) ≤
      4 * Real.exp (-Real.pi * ((K : ℝ) + 3 / 2) ^ 2) := by
  let len : ℕ := B - 2 - 2 * K
  let cG : ℝ := (K : ℝ) + 3 / 2
  have hcG : (3 / 2 : ℝ) ≤ cG := by
    have hKpos : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    dsimp [cG]; linarith
  have hlen_cast : (len : ℝ) = (B : ℝ) - 2 - 2 * (K : ℝ) := by
    have hnat : len + (2 + 2 * K) = B := by dsimp [len]; omega
    have hreal : (len : ℝ) + (2 + 2 * (K : ℝ)) = (B : ℝ) := by exact_mod_cast hnat
    linarith
  let Gnat : ℕ → ℝ := fun m => Real.exp (-Real.pi * (cG + (m : ℝ)) ^ 2)
  let Hmid : ℕ → ℝ := fun m =>
    Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (((K + 1 + m : ℕ) : ℝ))) ^ 2)
  have hsplit : ∀ m : ℕ,
      (Real.exp (-Real.pi * (((K + 1 + m : ℕ) : ℝ) + 1 / 2) ^ 2) +
       Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - ((K + 1 + m : ℕ) : ℝ)) ^ 2)) =
      Gnat m + Hmid m := by
    intro m
    have h1 : Real.exp (-Real.pi * (((K + 1 + m : ℕ) : ℝ) + 1 / 2) ^ 2) =
        Gnat m := by
      dsimp [Gnat, cG]
      congr 1
      push_cast
      ring
    have h2 : Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - ((K + 1 + m : ℕ) : ℝ)) ^ 2) =
        Hmid m := rfl
    rw [h1, h2]
  have hsum_eq : ∑ n ∈ Finset.Icc (K + 1) (B - 2 - K),
      (Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) +
       Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (n : ℝ)) ^ 2)) =
      ∑ m ∈ Finset.range len, (Gnat m + Hmid m) := by
    rw [sum_Icc_nat_eq_sum_range (K + 1) (B - 2 - K) (fun n =>
      Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) +
        Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (n : ℝ)) ^ 2))]
    have hlen_eq : (B - 2 - K) + 1 - (K + 1) = len := by dsimp [len]; omega
    rw [hlen_eq]
    exact Finset.sum_congr rfl (fun m _ => hsplit m)
  have hH_reflect : ∑ m ∈ Finset.range len, Hmid m =
      ∑ m ∈ Finset.range len, Gnat (len - 1 - m) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmlt : m < len := Finset.mem_range.mp hm
    have hle1 : m ≤ len - 1 := by omega
    have hcast_sub : ((len - 1 - m : ℕ) : ℝ) = (len : ℝ) - 1 - (m : ℝ) := by
      rw [Nat.cast_sub hle1]
      rw [Nat.cast_sub (by omega : 1 ≤ len)]
      norm_num
    have harg : (B : ℝ) - 1 / 2 - (((K + 1 + m : ℕ) : ℝ)) =
        cG + ((len - 1 - m : ℕ) : ℝ) := by
      push_cast
      rw [hcast_sub, hlen_cast]
      dsimp [cG]
      ring
    dsimp [Hmid, Gnat]
    rw [harg]
  rw [hsum_eq, Finset.sum_add_distrib, hH_reflect, ← Finset.sum_add_distrib]
  have hdouble : ∑ m ∈ Finset.range len, (Gnat m + Gnat (len - 1 - m)) =
      2 * ∑ m ∈ Finset.range len, Gnat m := by
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect Gnat len]
    ring
  rw [hdouble]
  have hGsum : ∑ m ∈ Finset.range len, Gnat m ≤ 2 * Real.exp (-Real.pi * cG ^ 2) := by
    simpa [Gnat] using sum_range_gaussian_le hcG len
  calc
    2 * ∑ m ∈ Finset.range len, Gnat m
        ≤ 2 * (2 * Real.exp (-Real.pi * cG ^ 2)) :=
          mul_le_mul_of_nonneg_left hGsum (by norm_num)
    _ = 4 * Real.exp (-Real.pi * cG ^ 2) := by ring
    _ = 4 * Real.exp (-Real.pi * ((K : ℝ) + 3 / 2) ^ 2) := rfl

private lemma smoothBoxTail_neg_pointwise_le {B K : ℕ} (hB : 0 < B)
    (hKB : 2 * K + 2 ≤ B) (n : ℕ) (hKle : K ≤ n) :
    smoothBoxTailFun B K (-((n : ℤ) + 1)) ≤
      (1 + ((K + 1 : ℕ) : ℝ) / (B : ℝ) + ((n - K : ℕ) : ℝ) / (B : ℝ)) ^ 4 *
        Real.exp (-Real.pi * (((K : ℝ) + 1 / 2) + ((n - K : ℕ) : ℝ)) ^ 2) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  let m : ℕ := n - K
  let z : ℤ := -((n : ℤ) + 1)
  have hzneg : z < 0 := by dsimp [z]; omega
  have hKle' : (K : ℤ) ≤ (n : ℤ) := by exact_mod_cast hKle
  have hKB' : 2 * (K : ℤ) + 2 ≤ (B : ℤ) := by exact_mod_cast hKB
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
  have hK0 : (0 : ℤ) ≤ (K : ℤ) := by exact_mod_cast Nat.zero_le K
  have hz_out : z ∉ endpointRange B K := by
    intro h
    simp only [endpointRange, Finset.mem_union, Finset.mem_Icc] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h1' : -(K : ℤ) ≤ -((n : ℤ) + 1) := by simpa [z] using h1
      omega
    · have h1' : (B : ℤ) - 1 - (K : ℤ) ≤ -((n : ℤ) + 1) := by simpa [z] using h1
      omega
  have hb := smoothBox_one_neg_bound B z hzneg
  have hcond : ¬ (0 ≤ z ∧ z < (B : ℤ)) := by
    intro hc
    have := hc.1
    omega
  have hweq : boxWeight B z =
      (1 + ((K + 1 : ℕ) : ℝ) / (B : ℝ) + (m : ℝ) / (B : ℝ)) ^ 4 := by
    dsimp [z]
    rw [boxWeight_neg_succ B n]
    have hn_real : (n : ℝ) = (K : ℝ) + (m : ℝ) := by
      exact_mod_cast (by dsimp [m]; omega : n = K + m)
    rw [hn_real]
    push_cast
    field_simp [hBpos.ne']
    ring
  have hexp_eq : Real.exp (-Real.pi * ((z : ℝ) + 1 / 2) ^ 2) =
      Real.exp (-Real.pi * (((K : ℝ) + 1 / 2) + (m : ℝ)) ^ 2) := by
    congr 1
    have hzr : (z : ℝ) = -((n : ℝ) + 1) := by dsimp [z]; push_cast; ring
    have hn_real : (n : ℝ) = (K : ℝ) + (m : ℝ) := by
      exact_mod_cast (by dsimp [m]; omega : n = K + m)
    rw [hzr, hn_real]
    ring
  calc
    smoothBoxTailFun B K (-((n : ℤ) + 1)) =
        boxWeight B z * smoothBox B 1 (z : ℝ) := by
      change smoothBoxTailFun B K z = boxWeight B z * smoothBox B 1 (z : ℝ)
      dsimp [smoothBoxTailFun]
      rw [ite_eq_right hz_out]
      rw [ite_eq_right hcond, sub_zero, abs_of_nonneg hb.1]
    _ ≤ boxWeight B z * Real.exp (-Real.pi * ((z : ℝ) + 1 / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hb.2 (boxWeight_nonneg B z)
    _ = (1 + ((K + 1 : ℕ) : ℝ) / (B : ℝ) + (m : ℝ) / (B : ℝ)) ^ 4 *
          Real.exp (-Real.pi * (((K : ℝ) + 1 / 2) + (m : ℝ)) ^ 2) := by
        rw [hweq, hexp_eq]
    _ = (1 + ((K + 1 : ℕ) : ℝ) / (B : ℝ) + ((n - K : ℕ) : ℝ) / (B : ℝ)) ^ 4 *
          Real.exp (-Real.pi * (((K : ℝ) + 1 / 2) + ((n - K : ℕ) : ℝ)) ^ 2) := rfl

private lemma smoothBoxTail_neg_sum_le {B : ℕ} (hB : 16 ≤ B)
    {K : ℕ} (hK : 1 ≤ K) (hKB : 2 * K + 2 ≤ B) :
    Summable (fun n : ℕ => smoothBoxTailFun B K (-((n : ℤ) + 1))) ∧
    ∑' n : ℕ, smoothBoxTailFun B K (-((n : ℤ) + 1)) ≤
      (81 / 8) * Real.exp (-Real.pi * ((K : ℝ) + 1 / 2) ^ 2) := by
  let t : ℝ := Real.exp (-Real.pi * ((K : ℝ) + 1 / 2) ^ 2)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hc : (3 / 2 : ℝ) ≤ (K : ℝ) + 1 / 2 := by
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  let AL : ℝ := 1 + ((K + 1 : ℕ) : ℝ) / (B : ℝ)
  have hAL : 1 ≤ AL := by
    dsimp [AL]
    have hnn : 0 ≤ ((K + 1 : ℕ) : ℝ) / (B : ℝ) := by positivity
    linarith
  have hAL_le : AL ≤ 3 / 2 := by
    have hdiv : ((K + 1 : ℕ) : ℝ) / (B : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hBpos]
      have h2 : 2 * ((K + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast (show 2 * (K + 1) ≤ B by omega)
      linarith
    dsimp [AL]; linarith
  have hAL4 : AL ^ 4 ≤ 81 / 16 := by
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ AL) hAL_le 4
    norm_num at hpow
    simpa using hpow
  let Lm : ℕ → ℝ := fun m =>
    (AL + (m : ℝ) / (B : ℝ)) ^ 4 *
      Real.exp (-Real.pi * (((K : ℝ) + 1 / 2) + (m : ℝ)) ^ 2)
  have hL := weighted_shifted_tail_le hB hAL hc hAL4
  have hL_summable : Summable Lm := by simpa [Lm] using hL.1
  have hL_tsum : ∑' m : ℕ, Lm m ≤ (81 / 8) * t := by
    calc
      ∑' m : ℕ, Lm m ≤ (2 * (81 / 16 : ℝ)) * t := by simpa [Lm, t] using hL.2
      _ = (81 / 8) * t := by norm_num
  let negF : ℕ → ℝ := fun n => smoothBoxTailFun B K (-((n : ℤ) + 1))
  let negMaj : ℕ → ℝ := fun n => if K ≤ n then Lm (n - K) else 0
  have hneg_bound : ∀ n : ℕ, negF n ≤ negMaj n := by
    intro n
    by_cases hn : n < K
    · have hmem : (-((n : ℤ) + 1)) ∈ endpointRange B K := by
        simp only [endpointRange, Finset.mem_union, Finset.mem_Icc]
        left
        have h1 : (n : ℤ) + 1 ≤ (K : ℤ) := by
          exact_mod_cast (show n + 1 ≤ K by omega)
        have h2 : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
        constructor <;> omega
      have hKnot : ¬ K ≤ n := by omega
      dsimp [negF, negMaj, smoothBoxTailFun]
      rw [ite_eq_left hmem, ite_eq_right hKnot]
    · have hKle : K ≤ n := by omega
      let m : ℕ := n - K
      have hpt := smoothBoxTail_neg_pointwise_le (by omega : 0 < B) hKB n hKle
      have hcalc : negF n ≤ Lm m := by
        simpa [negF, Lm, AL, m] using hpt
      dsimp [negMaj]
      rw [ite_eq_left hKle]
      exact hcalc
  have hnegMaj_summable : Summable negMaj := by
    have hshift : Summable (fun m : ℕ => negMaj (m + K)) := by
      have heq : (fun m : ℕ => negMaj (m + K)) = Lm := by
        funext m
        dsimp [negMaj]
        rw [ite_eq_left (Nat.le_add_left K m)]
        congr 1
        omega
      rw [heq]
      exact hL_summable
    exact (summable_nat_add_iff K).mp hshift
  have hneg_summable : Summable negF :=
    Summable.of_nonneg_of_le (fun n => smoothBoxTailFun_nonneg B K _)
      hneg_bound hnegMaj_summable
  refine ⟨hneg_summable, ?_⟩
  have hnegMaj_tsum : ∑' n : ℕ, negMaj n = ∑' m : ℕ, Lm m := by
    have hzero : ∀ n < K, negMaj n = 0 := by
      intro n hn
      dsimp [negMaj]
      exact ite_eq_right (by omega : ¬ K ≤ n)
    have hshift_summ : Summable (fun m : ℕ => negMaj (m + K)) :=
      (summable_nat_add_iff K).mpr hnegMaj_summable
    calc
      ∑' n : ℕ, negMaj n = ∑' n : ℕ, negMaj (n + K) :=
        tsum_eq_tsum_shift_of_zero hzero hshift_summ
      _ = ∑' m : ℕ, Lm m := by
            apply tsum_congr
            intro m
            dsimp [negMaj]
            rw [ite_eq_left (Nat.le_add_left K m)]
            congr 1
            omega
  have hle := Summable.tsum_le_tsum hneg_bound hneg_summable hnegMaj_summable
  rw [hnegMaj_tsum] at hle
  exact le_trans hle hL_tsum

private lemma smoothBoxTail_right_pointwise_le {B K : ℕ} (hB : 0 < B)
    (_hKB : 2 * K + 2 ≤ B) (m : ℕ) (hKle : K ≤ m) :
    smoothBoxTailFun B K ((B + m : ℕ) : ℤ) ≤
      (2 + (K : ℝ) / (B : ℝ) + ((m - K : ℕ) : ℝ) / (B : ℝ)) ^ 4 *
        Real.exp (-Real.pi * (((K : ℝ) + 1 / 2) + ((m - K : ℕ) : ℝ)) ^ 2) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  let j : ℕ := m - K
  let z : ℤ := ((B + m : ℕ) : ℤ)
  have hz_geB : (B : ℤ) ≤ z := by
    dsimp [z]
    exact_mod_cast (show B ≤ B + m by omega)
  have hz_out : z ∉ endpointRange B K := by
    intro h
    simp only [endpointRange, Finset.mem_union, Finset.mem_Icc] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · have h2' : ((B + m : ℕ) : ℤ) ≤ (K : ℤ) := by simpa [z] using h2
      have h2'' : B + m ≤ K := by exact_mod_cast h2'
      omega
    · have h2' : ((B + m : ℕ) : ℤ) ≤ ((B - 1 + K : ℕ) : ℤ) := by
        have hcast : ((B : ℤ) - 1 + (K : ℤ)) = ((B - 1 + K : ℕ) : ℤ) := by
          have : 1 ≤ B := by omega
          omega
        simpa [z, hcast] using h2
      have h2'' : B + m ≤ B - 1 + K := by exact_mod_cast h2'
      omega
  have hb := smoothBox_one_ge_B_bound B z hz_geB
  have hcond : ¬ (0 ≤ z ∧ z < (B : ℤ)) := by
    intro hc
    have := hc.2
    have := hz_geB
    omega
  have hweq : boxWeight B z =
      (2 + (K : ℝ) / (B : ℝ) + (j : ℝ) / (B : ℝ)) ^ 4 := by
    change boxWeight B ((B + m : ℕ) : ℤ) =
      (2 + (K : ℝ) / (B : ℝ) + (j : ℝ) / (B : ℝ)) ^ 4
    rw [boxWeight_nat_eq B (B + m)]
    have hreal : ((B + m : ℕ) : ℝ) = (B : ℝ) + (K : ℝ) + (j : ℝ) := by
      have hnat : B + m = B + K + j := by dsimp [j]; omega
      rw [hnat]
      push_cast
      ring
    rw [hreal]
    field_simp [hBpos.ne']
    ring
  have hexp_eq : Real.exp (-Real.pi * ((z : ℝ) - (B : ℝ) + 1 / 2) ^ 2) =
      Real.exp (-Real.pi * (((K : ℝ) + 1 / 2) + (j : ℝ)) ^ 2) := by
    congr 1
    have hzr : (z : ℝ) = (B : ℝ) + (K : ℝ) + (j : ℝ) := by
      have hnat : B + m = B + K + j := by dsimp [j]; omega
      have hreal : ((B + m : ℕ) : ℝ) = (B : ℝ) + (K : ℝ) + (j : ℝ) := by
        rw [hnat]
        push_cast
        ring
      calc
        (z : ℝ) = ((B + m : ℕ) : ℝ) := by
          dsimp [z]
          simp
        _ = (B : ℝ) + (K : ℝ) + (j : ℝ) := hreal
    rw [hzr]
    ring
  calc
    smoothBoxTailFun B K ((B + m : ℕ) : ℤ) =
        boxWeight B z * smoothBox B 1 (z : ℝ) := by
      change smoothBoxTailFun B K z = boxWeight B z * smoothBox B 1 (z : ℝ)
      dsimp [smoothBoxTailFun]
      rw [ite_eq_right hz_out]
      rw [ite_eq_right hcond, sub_zero, abs_of_nonneg hb.1]
    _ ≤ boxWeight B z * Real.exp (-Real.pi * ((z : ℝ) - (B : ℝ) + 1 / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hb.2 (boxWeight_nonneg B z)
    _ = (2 + (K : ℝ) / (B : ℝ) + (j : ℝ) / (B : ℝ)) ^ 4 *
          Real.exp (-Real.pi * (((K : ℝ) + 1 / 2) + (j : ℝ)) ^ 2) := by
        rw [hweq, hexp_eq]
    _ = (2 + (K : ℝ) / (B : ℝ) + ((m - K : ℕ) : ℝ) / (B : ℝ)) ^ 4 *
          Real.exp (-Real.pi * (((K : ℝ) + 1 / 2) + ((m - K : ℕ) : ℝ)) ^ 2) := rfl

private lemma smoothBoxTail_right_sum_le {B : ℕ} (hB : 16 ≤ B)
    {K : ℕ} (hK : 1 ≤ K) (hKB : 2 * K + 2 ≤ B) :
    Summable (fun n : ℕ =>
      if (B : ℕ) ≤ n then smoothBoxTailFun B K (n : ℤ) else 0) ∧
    ∑' n : ℕ,
      (if (B : ℕ) ≤ n then smoothBoxTailFun B K (n : ℤ) else 0) ≤
      (625 / 8) * Real.exp (-Real.pi * ((K : ℝ) + 1 / 2) ^ 2) := by
  let t : ℝ := Real.exp (-Real.pi * ((K : ℝ) + 1 / 2) ^ 2)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hc : (3 / 2 : ℝ) ≤ (K : ℝ) + 1 / 2 := by
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  let AR : ℝ := 2 + (K : ℝ) / (B : ℝ)
  have hAR : 1 ≤ AR := by
    dsimp [AR]
    have hnn : 0 ≤ (K : ℝ) / (B : ℝ) := by positivity
    linarith
  have hAR_le : AR ≤ 5 / 2 := by
    have hdiv : (K : ℝ) / (B : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hBpos]
      have h2 : 2 * (K : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast (show 2 * K ≤ B by omega)
      linarith
    dsimp [AR]; linarith
  have hAR4 : AR ^ 4 ≤ 625 / 16 := by
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ AR) hAR_le 4
    norm_num at hpow
    simpa using hpow
  let Rm : ℕ → ℝ := fun m =>
    (AR + (m : ℝ) / (B : ℝ)) ^ 4 *
      Real.exp (-Real.pi * (((K : ℝ) + 1 / 2) + (m : ℝ)) ^ 2)
  have hR := weighted_shifted_tail_le hB hAR hc hAR4
  have hR_summable : Summable Rm := by simpa [Rm] using hR.1
  have hR_tsum : ∑' m : ℕ, Rm m ≤ (625 / 8) * t := by
    calc
      ∑' m : ℕ, Rm m ≤ (2 * (625 / 16 : ℝ)) * t := by simpa [Rm, t] using hR.2
      _ = (625 / 8) * t := by norm_num
  let rightF : ℕ → ℝ := fun n =>
    if (B : ℕ) ≤ n then smoothBoxTailFun B K (n : ℤ) else 0
  let RshiftF : ℕ → ℝ := fun m => smoothBoxTailFun B K ((B + m : ℕ) : ℤ)
  let rightMaj : ℕ → ℝ := fun m => if K ≤ m then Rm (m - K) else 0
  have hshift_eq_rightF : ∀ m : ℕ, rightF (m + B) = RshiftF m := by
    intro m
    dsimp [rightF, RshiftF]
    rw [ite_eq_left (Nat.le_add_left B m)]
    congr 1
    omega
  have hbound : ∀ m : ℕ, RshiftF m ≤ rightMaj m := by
    intro m
    by_cases hmK : m < K
    · have hmem : ((B + m : ℕ) : ℤ) ∈ endpointRange B K := by
        simp only [endpointRange, Finset.mem_union, Finset.mem_Icc]
        right
        have hlow : B - 1 - K ≤ B + m := by omega
        have hup : B + m ≤ B - 1 + K := by omega
        constructor
        · have hcast : ((B : ℤ) - 1 - (K : ℤ)) = ((B - 1 - K : ℕ) : ℤ) := by
            have : K + 1 ≤ B := by omega
            omega
          rw [hcast]; exact_mod_cast hlow
        · have hcast : ((B : ℤ) - 1 + (K : ℤ)) = ((B - 1 + K : ℕ) : ℤ) := by
            have : 1 ≤ B := by omega
            omega
          rw [hcast]; exact_mod_cast hup
      have hmem2 : ((B : ℤ) + (m : ℤ)) ∈ endpointRange B K := by exact hmem
      have hKnot : ¬ K ≤ m := by omega
      dsimp [RshiftF, rightMaj, smoothBoxTailFun]
      rw [ite_eq_left hmem2, ite_eq_right hKnot]
    · have hmKle : K ≤ m := by omega
      let j : ℕ := m - K
      have hpt := smoothBoxTail_right_pointwise_le (by omega : 0 < B) hKB m hmKle
      have hcalc : RshiftF m ≤ Rm j := by
        simpa [RshiftF, Rm, AR, j] using hpt
      dsimp [rightMaj]
      rw [ite_eq_left hmKle]
      exact hcalc
  have hrightMaj_summable : Summable rightMaj := by
    have hshift : Summable (fun j : ℕ => rightMaj (j + K)) := by
      have heq : (fun j : ℕ => rightMaj (j + K)) = Rm := by
        funext j
        dsimp [rightMaj]
        rw [ite_eq_left (Nat.le_add_left K j)]
        congr 1
        omega
      rw [heq]
      exact hR_summable
    exact (summable_nat_add_iff K).mp hshift
  have hRshift_summable : Summable RshiftF :=
    Summable.of_nonneg_of_le (fun m => smoothBoxTailFun_nonneg B K _)
      hbound hrightMaj_summable
  have hRshift_tsum : ∑' m : ℕ, RshiftF m ≤ (625 / 8) * t := by
    have hle := Summable.tsum_le_tsum hbound hRshift_summable hrightMaj_summable
    have hMaj_tsum : ∑' m : ℕ, rightMaj m = ∑' j : ℕ, Rm j := by
      have hzero : ∀ m < K, rightMaj m = 0 := by
        intro m hm
        dsimp [rightMaj]
        exact ite_eq_right (by omega : ¬ K ≤ m)
      have hshift_summ : Summable (fun j : ℕ => rightMaj (j + K)) :=
        (summable_nat_add_iff K).mpr hrightMaj_summable
      calc
        ∑' m : ℕ, rightMaj m = ∑' m : ℕ, rightMaj (m + K) :=
          tsum_eq_tsum_shift_of_zero hzero hshift_summ
        _ = ∑' j : ℕ, Rm j := by
              apply tsum_congr
              intro j
              dsimp [rightMaj]
              rw [ite_eq_left (Nat.le_add_left K j)]
              congr 1
              omega
    rw [hMaj_tsum] at hle
    exact le_trans hle hR_tsum
  have hright_summable : Summable rightF := by
    have hshift_summ : Summable (fun m : ℕ => rightF (m + B)) := by
      have heq : (fun m : ℕ => rightF (m + B)) = RshiftF := by
        funext m; exact hshift_eq_rightF m
      rw [heq]; exact hRshift_summable
    exact (summable_nat_add_iff B).mp hshift_summ
  refine ⟨hright_summable, ?_⟩
  have htsum_eq : ∑' n : ℕ, rightF n = ∑' m : ℕ, RshiftF m := by
    have hzero : ∀ n < B, rightF n = 0 := by
      intro n hn
      dsimp [rightF]
      exact ite_eq_right (by omega : ¬ (B : ℕ) ≤ n)
    have hshift_summ : Summable (fun m : ℕ => rightF (m + B)) :=
      (summable_nat_add_iff B).mpr hright_summable
    calc
      ∑' n : ℕ, rightF n = ∑' n : ℕ, rightF (n + B) :=
        tsum_eq_tsum_shift_of_zero hzero hshift_summ
      _ = ∑' m : ℕ, RshiftF m := by
            apply tsum_congr
            intro m
            exact hshift_eq_rightF m
  rw [htsum_eq]
  exact hRshift_tsum

private lemma smoothBoxTail_interior_pointwise_le {B K : ℕ} (hB : 2 ≤ B)
    (hKB : 2 * K + 2 ≤ B) (n : ℕ) (hnK : K < n) (hnB : n < B - 1 - K) :
    smoothBoxTailFun B K (n : ℤ) ≤
      16 * (Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) +
        Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (n : ℝ)) ^ 2)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hnB' : n < B := by omega
  let z : ℤ := (n : ℤ)
  have hz_out : z ∉ endpointRange B K := by
    intro h
    simp only [endpointRange, Finset.mem_union, Finset.mem_Icc] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · have hzK : (K : ℤ) < z := by dsimp [z]; exact_mod_cast hnK
      omega
    · have hzB : z < (B : ℤ) - 1 - (K : ℤ) := by
        have hcast : ((B : ℤ) - 1 - (K : ℤ)) = ((B - 1 - K : ℕ) : ℤ) := by
          have : K + 1 ≤ B := by omega
          omega
        rw [hcast]
        dsimp [z]
        exact_mod_cast hnB
      omega
  have hcond : 0 ≤ z ∧ z < (B : ℤ) := by
    constructor
    · dsimp [z]; exact_mod_cast Nat.zero_le n
    · dsimp [z]; exact_mod_cast hnB'
  have hcast : (z : ℝ) = (n : ℝ) := by dsimp [z]; push_cast; ring
  have hb := smoothBox_one_interior_bound hB z hcond.1 hcond.2
  rw [hcast] at hb
  have hweight : boxWeight B z ≤ 16 := by
    rw [boxWeight_nat_eq B n]
    have hle : 1 + (n : ℝ) / (B : ℝ) ≤ 2 := by
      have hnB'' : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast (le_of_lt hnB')
      have hdiv : (n : ℝ) / (B : ℝ) ≤ 1 := (div_le_one hBpos).mpr hnB''
      linarith
    have hbase : 0 ≤ 1 + (n : ℝ) / (B : ℝ) := by positivity
    calc
      (1 + (n : ℝ) / (B : ℝ)) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ hbase hle 4
      _ ≤ 16 := by norm_num
  calc
    smoothBoxTailFun B K (n : ℤ) =
        boxWeight B z * |smoothBox B 1 (z : ℝ) - (1 : ℝ)| := by
      change smoothBoxTailFun B K z = _
      dsimp [smoothBoxTailFun]
      rw [ite_eq_right hz_out]
      rw [ite_eq_left hcond]
    _ ≤ boxWeight B z *
        (Real.exp (-Real.pi * ((z : ℝ) + 1 / 2) ^ 2) +
         Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (z : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hb (boxWeight_nonneg B z)
    _ ≤ 16 * (Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) +
         Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (n : ℝ)) ^ 2)) := by
          rw [hcast]
          have hE : 0 ≤ Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) +
              Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (n : ℝ)) ^ 2) := by positivity
          exact mul_le_mul_of_nonneg_right hweight hE

private lemma smoothBoxTail_interior_sum_le {B : ℕ} (hB : 16 ≤ B)
    {K : ℕ} (hKB : 2 * K + 2 ≤ B) :
    ∑ n ∈ Finset.range B, smoothBoxTailFun B K (n : ℤ) ≤
      64 * Real.exp (-Real.pi * ((K : ℝ) + 1 / 2) ^ 2) := by
  let t : ℝ := Real.exp (-Real.pi * ((K : ℝ) + 1 / 2) ^ 2)
  have hsubset : Finset.Icc (K + 1) (B - 2 - K) ⊆ Finset.range B := by
    intro n hn
    rw [Finset.mem_range]
    have h := (Finset.mem_Icc.mp hn).2
    omega
  have hzero : ∀ n ∈ Finset.range B, n ∉ Finset.Icc (K + 1) (B - 2 - K) →
      smoothBoxTailFun B K (n : ℤ) = 0 := by
    intro n hn hnot
    have hnB : n < B := Finset.mem_range.mp hn
    by_cases hlow : n ≤ K
    · have hmem : (n : ℤ) ∈ endpointRange B K := by
        simp only [endpointRange, Finset.mem_union, Finset.mem_Icc]
        left
        have h0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
        have hK0 : (0 : ℤ) ≤ (K : ℤ) := by exact_mod_cast Nat.zero_le K
        have hle : (n : ℤ) ≤ (K : ℤ) := by exact_mod_cast hlow
        exact ⟨by omega, hle⟩
      dsimp [smoothBoxTailFun]
      exact ite_eq_left hmem
    · have hlow' : K + 1 ≤ n := by omega
      have hhigh : n > B - 2 - K := by
        by_contra hle
        exact hnot (Finset.mem_Icc.mpr ⟨hlow', by omega⟩)
      have hmem : (n : ℤ) ∈ endpointRange B K := by
        simp only [endpointRange, Finset.mem_union, Finset.mem_Icc]
        right
        have hlow_nat : B - 1 - K ≤ n := by omega
        have hup_nat : n ≤ B - 1 + K := by omega
        constructor
        · have hcast : ((B : ℤ) - 1 - (K : ℤ)) = ((B - 1 - K : ℕ) : ℤ) := by
            have : K + 1 ≤ B := by omega
            omega
          rw [hcast]; exact_mod_cast hlow_nat
        · have hcast : ((B : ℤ) - 1 + (K : ℤ)) = ((B - 1 + K : ℕ) : ℤ) := by
            have : 1 ≤ B := by omega
            omega
          rw [hcast]; exact_mod_cast hup_nat
      dsimp [smoothBoxTailFun]
      exact ite_eq_left hmem
  have hsum_subset : ∑ n ∈ Finset.range B, smoothBoxTailFun B K (n : ℤ) =
      ∑ n ∈ Finset.Icc (K + 1) (B - 2 - K), smoothBoxTailFun B K (n : ℤ) := by
    symm
    exact Finset.sum_subset hsubset hzero
  rw [hsum_subset]
  have hpoint : ∀ n ∈ Finset.Icc (K + 1) (B - 2 - K),
      smoothBoxTailFun B K (n : ℤ) ≤
        16 * (Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) +
          Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (n : ℝ)) ^ 2)) := by
    intro n hn
    have h := Finset.mem_Icc.mp hn
    exact smoothBoxTail_interior_pointwise_le (by omega : 2 ≤ B) hKB n
      (by omega : K < n) (by omega : n < B - 1 - K)
  have hsum_le := Finset.sum_le_sum (fun n hn => hpoint n hn)
  have hmul : ∑ n ∈ Finset.Icc (K + 1) (B - 2 - K),
      16 * (Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) +
        Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (n : ℝ)) ^ 2)) =
      16 * ∑ n ∈ Finset.Icc (K + 1) (B - 2 - K),
        (Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) +
          Real.exp (-Real.pi * ((B : ℝ) - 1 / 2 - (n : ℝ)) ^ 2)) := by
    rw [Finset.mul_sum]
  rw [hmul] at hsum_le
  have hsym := sum_Icc_symmetric_gaussian_le (B := B) (K := K) hKB
  have hsum_bounded := mul_le_mul_of_nonneg_left hsym (by norm_num : (0 : ℝ) ≤ 16)
  have hchain : ∑ n ∈ Finset.Icc (K + 1) (B - 2 - K),
        smoothBoxTailFun B K (n : ℤ) ≤
      16 * (4 * Real.exp (-Real.pi * ((K : ℝ) + 3 / 2) ^ 2)) := le_trans hsum_le hsum_bounded
  have hKpos : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hexp := exp_neg_pi_sq_mono (by linarith : 0 ≤ (K : ℝ) + 1 / 2)
    (by linarith : (K : ℝ) + 1 / 2 ≤ (K : ℝ) + 3 / 2)
  have hfinal : 16 * (4 * Real.exp (-Real.pi * ((K : ℝ) + 3 / 2) ^ 2)) ≤
      64 * t := by
    calc
      16 * (4 * Real.exp (-Real.pi * ((K : ℝ) + 3 / 2) ^ 2))
          = 64 * Real.exp (-Real.pi * ((K : ℝ) + 3 / 2) ^ 2) := by ring
      _ ≤ 64 * t := mul_le_mul_of_nonneg_left hexp (by norm_num)
  refine le_trans hchain ?_
  simpa [t] using hfinal

theorem smoothBox_one_endpoint_tail_weighted_l1 {B : ℕ} (hB : 16 ≤ B)
    {K : ℕ} (hK : 1 ≤ K) (hKB : 2 * K + 2 ≤ B) :
    ∑' z : ℤ,
      (if z ∈ endpointRange B K then 0 else
        boxWeight B z *
          |smoothBox B 1 (z : ℝ) - (if 0 ≤ z ∧ z < (B : ℤ) then (1 : ℝ) else 0)|)
    ≤ 256 * Real.exp (-Real.pi * ((K : ℝ) + 1 / 2) ^ 2) := by
  change ∑' z : ℤ, smoothBoxTailFun B K z ≤ _
  let t : ℝ := Real.exp (-Real.pi * ((K : ℝ) + 1 / 2) ^ 2)
  let f : ℤ → ℝ := smoothBoxTailFun B K
  have hneg := smoothBoxTail_neg_sum_le hB hK hKB
  have hright := smoothBoxTail_right_sum_le hB hK hKB
  have hint := smoothBoxTail_interior_sum_le hB hKB
  have hneg_sum : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
    simpa [f] using hneg.1
  let rightF : ℕ → ℝ := fun n => if (B : ℕ) ≤ n then f (n : ℤ) else 0
  have hright_sum : Summable rightF := by
    simpa [rightF, f] using hright.1
  have hfin_sum : Summable (fun n : ℕ => if n < B then f (n : ℤ) else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range B) ?_
    intro n hn
    have hnot : ¬ n < B := by
      intro hlt
      exact hn (Finset.mem_range.mpr hlt)
    simp [hnot]
  have hnat_sum : Summable (fun n : ℕ => f (n : ℤ)) := by
    refine Summable.of_nonneg_of_le (fun n => smoothBoxTailFun_nonneg B K _) ?_
      (hfin_sum.add hright_sum)
    intro n
    by_cases hn : n < B
    · have hnot : ¬ (B : ℕ) ≤ n := by omega
      dsimp [rightF]
      rw [ite_eq_left hn, ite_eq_right hnot]
      linarith
    · have hBle : (B : ℕ) ≤ n := by omega
      dsimp [rightF]
      rw [ite_eq_right hn, ite_eq_left hBle]
      linarith
  have hdecomp := tsum_of_nat_of_neg_add_one hnat_sum hneg_sum
  have hsplit : ∑' n : ℕ, f (n : ℤ) =
      (∑ n ∈ Finset.range B, f (n : ℤ)) + ∑' m : ℕ, f (((B + m : ℕ) : ℤ)) := by
    have hhas := (hasSum_nat_add_iff' B).mpr hnat_sum.hasSum
    have hhas' : HasSum (fun m : ℕ => f (((B + m : ℕ) : ℤ)))
        ((∑' n : ℕ, f (n : ℤ)) - ∑ i ∈ Finset.range B, f (i : ℤ)) := by
      simpa [Nat.add_comm] using hhas
    have hsub := hhas'.tsum_eq
    linarith
  have hright_shift_eq : ∑' n : ℕ, rightF n =
      ∑' m : ℕ, f (((B + m : ℕ) : ℤ)) := by
    have hzero : ∀ n < B, rightF n = 0 := by
      intro n hn
      dsimp [rightF]
      exact ite_eq_right (by omega : ¬ (B : ℕ) ≤ n)
    have hshift_summ : Summable (fun m : ℕ => rightF (m + B)) :=
      (summable_nat_add_iff B).mpr hright_sum
    calc
      ∑' n : ℕ, rightF n = ∑' n : ℕ, rightF (n + B) :=
        tsum_eq_tsum_shift_of_zero hzero hshift_summ
      _ = ∑' m : ℕ, f (((B + m : ℕ) : ℤ)) := by
            apply tsum_congr
            intro m
            dsimp [rightF]
            rw [ite_eq_left (Nat.le_add_left B m)]
            congr 1
            omega
  have hright_tsum : ∑' m : ℕ, f (((B + m : ℕ) : ℤ)) ≤ (625 / 8) * t := by
    rw [← hright_shift_eq]
    simpa [rightF, f, t] using hright.2
  have htotal :
      ∑' z : ℤ, f z =
        (∑ n ∈ Finset.range B, f (n : ℤ)) +
          (∑' m : ℕ, f (((B + m : ℕ) : ℤ))) +
            ∑' n : ℕ, f (-((n : ℤ) + 1)) := by
    rw [hdecomp, hsplit]
  calc
    ∑' z : ℤ, smoothBoxTailFun B K z
        = (∑ n ∈ Finset.range B, f (n : ℤ)) +
            (∑' m : ℕ, f (((B + m : ℕ) : ℤ))) +
              ∑' n : ℕ, f (-((n : ℤ) + 1)) := by simpa [f] using htotal
    _ ≤ (64 * t) + (625 / 8) * t + (81 / 8) * t := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · simpa [f, t] using hint
          · exact hright_tsum
          · simpa [f, t] using hneg.2
    _ ≤ 256 * t := by
          have ht : 0 ≤ t := Real.exp_nonneg _
          nlinarith
    _ = 256 * Real.exp (-Real.pi * ((K : ℝ) + 1 / 2) ^ 2) := rfl

/-! ## Composite quadrature atoms -/

private def scaleAtoms (c : ℂ) (l : List GaussianAtom) : List GaussianAtom :=
  l.map (fun a => { a with w := c * a.w })

private def coarseAtoms (B : ℕ) (nodes : List (ℝ × ℝ)) : List GaussianAtom :=
  nodes.map (fun p => ⟨((p.2 / (B : ℝ) : ℝ) : ℂ), 1 / (B : ℝ) ^ 2, p.1, 0⟩)

private def fineAtomFour (B : ℕ) (η u wu : ℝ) : List GaussianAtom :=
  let K : ℂ := 1 / (8 * (Real.pi : ℂ) * Complex.I * (η : ℂ))
  let y : ℝ := Real.exp u
  let e : ℝ := η * Real.exp (u / 2)
  let cR : ℝ := (B : ℝ) - 1 / 2
  [⟨(wu : ℂ) * K, y, -1 / 2, e⟩,
   ⟨-((wu : ℂ) * K), y, -1 / 2, -e⟩,
   ⟨-((wu : ℂ) * K), y, cR, e⟩,
   ⟨(wu : ℂ) * K, y, cR, -e⟩]

private def fineAtoms (B : ℕ) (η : ℝ) (nodes : List (ℝ × ℝ)) : List GaussianAtom :=
  nodes.flatMap (fun p => fineAtomFour B η p.1 p.2)

private def endpointAtoms (B K_F K_end : ℕ) : List GaussianAtom :=
  (endpointRange B K_end).toList.flatMap
    (fun m => scaleAtoms (boxIndicator B m - (smoothBox B 1 (m : ℝ) : ℂ))
      (deltaAtoms m K_F))

def compositeQuadAtoms (B : ℕ) (coarseNodes fineNodes : List (ℝ × ℝ))
    (η : ℝ) (K_F K_end : ℕ) : List GaussianAtom :=
  coarseAtoms B coarseNodes ++ fineAtoms B η fineNodes ++ endpointAtoms B K_F K_end

private lemma evalAtoms_append (l₁ l₂ : List GaussianAtom) (z : ℤ) :
    evalAtoms (l₁ ++ l₂) z = evalAtoms l₁ z + evalAtoms l₂ z := by
  simp [evalAtoms, List.map_append, List.sum_append]

theorem compositeQuadAtoms_y_bounds {B : ℕ} (hB : 0 < B)
    (coarseNodes fineNodes : List (ℝ × ℝ)) (η : ℝ) (K_F K_end : ℕ)
    (hfine : ∀ p ∈ fineNodes, -2 * Real.log (B : ℝ) ≤ p.1 ∧ p.1 ≤ 0) :
    ∀ a ∈ compositeQuadAtoms B coarseNodes fineNodes η K_F K_end,
      1 / (B : ℝ) ^ 2 ≤ a.y ∧ a.y ≤ 1 := by
  intro a ha
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hB2 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  simp only [compositeQuadAtoms, List.mem_append] at ha
  rcases ha with (ha | ha) | ha
  · simp only [coarseAtoms, List.mem_map] at ha
    rcases ha with ⟨p, hp, rfl⟩
    exact ⟨le_rfl, (div_le_one (by positivity)).mpr hB2⟩
  · simp only [fineAtoms, List.mem_flatMap] at ha
    rcases ha with ⟨p, hp, ha4⟩
    have hy : a.y = Real.exp p.1 := by
      simp only [fineAtomFour, List.mem_cons] at ha4
      rcases ha4 with rfl | rfl | rfl | rfl | hnil
      · rfl
      · rfl
      · rfl
      · rfl
      · exact (List.not_mem_nil hnil).elim
    rw [hy]
    have hp' := hfine p hp
    have hlow : 1 / (B : ℝ) ^ 2 ≤ Real.exp p.1 := by
      rw [← exp_neg_two_log_eq_inv_sq hB]
      exact Real.exp_le_exp.mpr hp'.1
    have hup : Real.exp p.1 ≤ 1 := by
      have := Real.exp_le_exp.mpr hp'.2
      simpa using this
    exact ⟨hlow, hup⟩
  · simp only [endpointAtoms, List.mem_flatMap] at ha
    rcases ha with ⟨m, hm, ha⟩
    simp only [scaleAtoms, List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩
    simp only [deltaAtoms, List.mem_map] at hb
    rcases hb with ⟨j, hj, rfl⟩
    exact ⟨(div_le_one (by positivity)).mpr hB2, le_rfl⟩

private def fineHeatEval (B : ℕ) (nodes : List (ℝ × ℝ)) (z : ℤ) : ℂ :=
  (nodes.map (fun p => (p.2 : ℂ) *
    ((heatKernel p.1 ((z : ℝ) + 1 / 2) -
      heatKernel p.1 ((z : ℝ) - (B : ℝ) + 1 / 2) : ℝ) : ℂ))).sum

private def fineIntegralEval (B : ℕ) (z : ℤ) : ℂ :=
  ((∫ u in (-2 * Real.log (B : ℝ))..0,
    (heatKernel u ((z : ℝ) + 1 / 2) -
      heatKernel u ((z : ℝ) - (B : ℝ) + 1 / 2)) : ℝ) : ℂ)

private def endpointIdeal (B K_end : ℕ) (z : ℤ) : ℂ :=
  if z ∈ endpointRange B K_end then
    boxIndicator B z - (smoothBox B 1 (z : ℝ) : ℂ) else 0

private lemma norm_smoothBox_sub_boxIndicator (B : ℕ) (z : ℤ) :
    ‖(smoothBox B 1 (z : ℝ) : ℂ) - boxIndicator B z‖ =
      |smoothBox B 1 (z : ℝ) - (if 0 ≤ z ∧ z < (B : ℤ) then (1 : ℝ) else 0)| := by
  by_cases hc : 0 ≤ z ∧ z < (B : ℤ)
  · have hcast : boxIndicator B z = (1 : ℂ) := by
      simp [boxIndicator, hc]
    rw [hcast]
    have hsub : (smoothBox B 1 (z : ℝ) : ℂ) - 1 =
        ((smoothBox B 1 (z : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, ite_eq_left hc]
  · have hcast : boxIndicator B z = 0 := by
      simp [boxIndicator, hc]
    rw [hcast, sub_zero, Complex.norm_real, Real.norm_eq_abs, ite_eq_right hc]
    simp

private lemma norm_five_add_le (a b c d e : ℂ) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_add_le (a + b + c + d) e
  have h2 := norm_add_le (a + b + c) d
  have h3 := norm_add_le (a + b) c
  have h4 := norm_add_le a b
  linarith

private lemma weighted_norm_five_le {w : ℝ} (hw : 0 ≤ w) (a b c d e : ℂ) {s : ℝ}
    (hs : w * ‖e‖ ≤ s) :
    w * ‖a + b + c + d + e‖ ≤ w * ‖a‖ + w * ‖b‖ + w * ‖c‖ + w * ‖d‖ + s := by
  have h1 := norm_five_add_le a b c d e
  calc
    w * ‖a + b + c + d + e‖
        ≤ w * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖) :=
          mul_le_mul_of_nonneg_left h1 hw
    _ = w * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) + w * ‖e‖ := by ring
    _ ≤ w * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) + s := by linarith
    _ = w * ‖a‖ + w * ‖b‖ + w * ‖c‖ + w * ‖d‖ + s := by ring

private lemma summable_five_add {f1 f2 f3 f4 f5 : ℤ → ℝ}
    (h1 : Summable f1) (h2 : Summable f2) (h3 : Summable f3)
    (h4 : Summable f4) (h5 : Summable f5) :
    Summable (fun z : ℤ => f1 z + f2 z + f3 z + f4 z + f5 z) :=
  (((h1.add h2).add h3).add h4).add h5

private lemma tsum_five_add_eq {f1 f2 f3 f4 f5 : ℤ → ℝ}
    (h1 : Summable f1) (h2 : Summable f2) (h3 : Summable f3)
    (h4 : Summable f4) (h5 : Summable f5) :
    ∑' z : ℤ, (f1 z + f2 z + f3 z + f4 z + f5 z) =
      (∑' z : ℤ, f1 z) + (∑' z : ℤ, f2 z) + (∑' z : ℤ, f3 z) +
        (∑' z : ℤ, f4 z) + (∑' z : ℤ, f5 z) := by
  have h12 : Summable (fun z : ℤ => f1 z + f2 z) := h1.add h2
  have h123 : Summable (fun z : ℤ => f1 z + f2 z + f3 z) := h12.add h3
  have h1234 : Summable (fun z : ℤ => f1 z + f2 z + f3 z + f4 z) := h123.add h4
  calc
    ∑' z : ℤ, (f1 z + f2 z + f3 z + f4 z + f5 z)
        = ∑' z : ℤ, ((f1 z + f2 z + f3 z + f4 z) + f5 z) := rfl
    _ = (∑' z : ℤ, (f1 z + f2 z + f3 z + f4 z)) + ∑' z : ℤ, f5 z :=
          Summable.tsum_add h1234 h5
    _ = ((∑' z : ℤ, (f1 z + f2 z + f3 z)) + ∑' z : ℤ, f4 z) + ∑' z : ℤ, f5 z := by
          rw [Summable.tsum_add h123 h4]
    _ = (((∑' z : ℤ, (f1 z + f2 z)) + ∑' z : ℤ, f3 z) + ∑' z : ℤ, f4 z) +
          ∑' z : ℤ, f5 z := by
          rw [Summable.tsum_add h12 h3]
    _ = ((((∑' z : ℤ, f1 z) + ∑' z : ℤ, f2 z) + ∑' z : ℤ, f3 z) +
          ∑' z : ℤ, f4 z) + ∑' z : ℤ, f5 z := by
          rw [Summable.tsum_add h1 h2]

private lemma weighted_tsum_le_five {w : ℤ → ℝ} (hw : ∀ z, 0 ≤ w z)
    (f : ℤ → ℂ) {t1 t2 t3 t4 t5 : ℤ → ℝ}
    (hpoint : ∀ z : ℤ, w z * ‖f z‖ ≤ t1 z + t2 z + t3 z + t4 z + t5 z)
    (h1 : Summable t1) (h2 : Summable t2) (h3 : Summable t3)
    (h4 : Summable t4) (h5 : Summable t5) :
    Summable (fun z : ℤ => w z * ‖f z‖) ∧
    ∑' z : ℤ, w z * ‖f z‖ ≤
      (∑' z : ℤ, t1 z) + (∑' z : ℤ, t2 z) + (∑' z : ℤ, t3 z) +
        (∑' z : ℤ, t4 z) + (∑' z : ℤ, t5 z) := by
  have hG : Summable (fun z : ℤ => t1 z + t2 z + t3 z + t4 z + t5 z) :=
    summable_five_add h1 h2 h3 h4 h5
  have hF : Summable (fun z : ℤ => w z * ‖f z‖) :=
    Summable.of_nonneg_of_le
      (fun z => mul_nonneg (hw z) (norm_nonneg (f z))) hpoint hG
  refine ⟨hF, ?_⟩
  have hle := Summable.tsum_le_tsum hpoint hF hG
  rw [tsum_five_add_eq h1 h2 h3 h4 h5] at hle
  exact hle

private lemma evalAtoms_composite_decomp {B : ℕ} (hB : 0 < B)
    (coarseNodes fineNodes : List (ℝ × ℝ)) (η : ℝ) (K_F K_end : ℕ) (z : ℤ) :
    evalAtoms (compositeQuadAtoms B coarseNodes fineNodes η K_F K_end) z - boxIndicator B z =
      (evalAtoms (coarseAtoms B coarseNodes) z -
        (smoothBox B (1 / (B : ℝ) ^ 2) (z : ℝ) : ℂ)) +
      (evalAtoms (fineAtoms B η fineNodes) z - fineHeatEval B fineNodes z) +
      (fineHeatEval B fineNodes z - fineIntegralEval B z) +
      (evalAtoms (endpointAtoms B K_F K_end) z - endpointIdeal B K_end z) +
      (if z ∈ endpointRange B K_end then 0 else
        ((smoothBox B 1 (z : ℝ) : ℂ) - boxIndicator B z)) := by
  have hheat := congrArg (fun t : ℝ => (t : ℂ))
    (smoothBox_heat_identity hB (z : ℝ))
  push_cast at hheat
  have hheatC : (smoothBox B 1 (z : ℝ) : ℂ) =
      (smoothBox B (1 / (B : ℝ) ^ 2) (z : ℝ) : ℂ) + fineIntegralEval B z := by
    unfold fineIntegralEval
    rw [← hheat]
    ring
  have hcomb : evalAtoms (compositeQuadAtoms B coarseNodes fineNodes η K_F K_end) z =
      evalAtoms (coarseAtoms B coarseNodes) z +
        evalAtoms (fineAtoms B η fineNodes) z +
        evalAtoms (endpointAtoms B K_F K_end) z := by
    unfold compositeQuadAtoms
    rw [evalAtoms_append, evalAtoms_append]
  rw [hcomb]
  dsimp [endpointIdeal]
  by_cases hmem : z ∈ endpointRange B K_end
  · rw [ite_eq_left hmem, ite_eq_left hmem, hheatC]
    ring
  · rw [ite_eq_right hmem, ite_eq_right hmem, hheatC]
    ring

theorem gaussLegendre_composite_box_error
    {B : ℕ} (hB : 16 ≤ B) {K_end : ℕ} (hKend : 1 ≤ K_end)
    (hKB : 2 * K_end + 2 ≤ B) {K_F : ℕ} {η : ℝ} (hη : 0 < η)
    (coarseNodes fineNodes : List (ℝ × ℝ))
    (hfine : ∀ p ∈ fineNodes, -2 * Real.log (B : ℝ) ≤ p.1 ∧ p.1 ≤ 0)
    {E_coarse E_fine E_mod E_fourier E_end : ℝ}
    (hcoarse_sum : Summable (fun z : ℤ => boxWeight B z *
      ‖evalAtoms (coarseAtoms B coarseNodes) z -
        (smoothBox B (1 / (B : ℝ) ^ 2) (z : ℝ) : ℂ)‖))
    (hcoarse : (∑' z : ℤ, boxWeight B z *
      ‖evalAtoms (coarseAtoms B coarseNodes) z -
        (smoothBox B (1 / (B : ℝ) ^ 2) (z : ℝ) : ℂ)‖) ≤ E_coarse)
    (hfine_sum : Summable (fun z : ℤ => boxWeight B z *
      ‖fineHeatEval B fineNodes z - fineIntegralEval B z‖))
    (hfine_err : (∑' z : ℤ, boxWeight B z *
      ‖fineHeatEval B fineNodes z - fineIntegralEval B z‖) ≤ E_fine)
    (hmod_sum : Summable (fun z : ℤ => boxWeight B z *
      ‖evalAtoms (fineAtoms B η fineNodes) z - fineHeatEval B fineNodes z‖))
    (hmod : (∑' z : ℤ, boxWeight B z *
      ‖evalAtoms (fineAtoms B η fineNodes) z - fineHeatEval B fineNodes z‖) ≤ E_mod)
    (hend_sum : Summable (fun z : ℤ => boxWeight B z *
      ‖evalAtoms (endpointAtoms B K_F K_end) z - endpointIdeal B K_end z‖))
    (hend : (∑' z : ℤ, boxWeight B z *
      ‖evalAtoms (endpointAtoms B K_F K_end) z - endpointIdeal B K_end z‖) ≤ E_fourier)
    (htail_sum : Summable (fun z : ℤ =>
      if z ∈ endpointRange B K_end then 0 else
        boxWeight B z *
          |smoothBox B 1 (z : ℝ) - (if 0 ≤ z ∧ z < (B : ℤ) then (1 : ℝ) else 0)|))
    (hE_end : 256 * Real.exp (-Real.pi * ((K_end : ℝ) + 1 / 2) ^ 2) ≤ E_end) :
    (∑' z : ℤ, boxWeight B z *
      ‖evalAtoms (compositeQuadAtoms B coarseNodes fineNodes η K_F K_end) z -
        boxIndicator B z‖) ≤
      E_coarse + E_fine + E_mod + E_end + E_fourier := by
  have hBpos : 0 < B := by omega
  have _ := hfine
  have _hmod_pw := modHeatKernel_weighted_error hη
  let co : ℤ → ℂ := fun z =>
    evalAtoms (coarseAtoms B coarseNodes) z -
      (smoothBox B (1 / (B : ℝ) ^ 2) (z : ℝ) : ℂ)
  let mo : ℤ → ℂ := fun z =>
    evalAtoms (fineAtoms B η fineNodes) z - fineHeatEval B fineNodes z
  let fq : ℤ → ℂ := fun z =>
    fineHeatEval B fineNodes z - fineIntegralEval B z
  let en : ℤ → ℂ := fun z =>
    evalAtoms (endpointAtoms B K_F K_end) z - endpointIdeal B K_end z
  let ta : ℤ → ℂ := fun z =>
    if z ∈ endpointRange B K_end then 0 else
      ((smoothBox B 1 (z : ℝ) : ℂ) - boxIndicator B z)
  let t1 : ℤ → ℝ := fun z => boxWeight B z * ‖co z‖
  let t2 : ℤ → ℝ := fun z => boxWeight B z * ‖mo z‖
  let t3 : ℤ → ℝ := fun z => boxWeight B z * ‖fq z‖
  let t4 : ℤ → ℝ := fun z => boxWeight B z * ‖en z‖
  let t5 : ℤ → ℝ := fun z =>
    if z ∈ endpointRange B K_end then 0 else
      boxWeight B z *
        |smoothBox B 1 (z : ℝ) - (if 0 ≤ z ∧ z < (B : ℤ) then (1 : ℝ) else 0)|
  have hdecomp : ∀ z : ℤ,
      evalAtoms (compositeQuadAtoms B coarseNodes fineNodes η K_F K_end) z -
        boxIndicator B z = co z + mo z + fq z + en z + ta z := by
    intro z
    simpa [co, mo, fq, en, ta] using
      evalAtoms_composite_decomp hBpos coarseNodes fineNodes η K_F K_end z
  have ht1_sum : Summable t1 := by simpa [t1, co] using hcoarse_sum
  have ht2_sum : Summable t2 := by simpa [t2, mo] using hmod_sum
  have ht3_sum : Summable t3 := by simpa [t3, fq] using hfine_sum
  have ht4_sum : Summable t4 := by simpa [t4, en] using hend_sum
  have ht5_sum : Summable t5 := by simpa [t5] using htail_sum
  have hpoint : ∀ z : ℤ,
      boxWeight B z *
        ‖evalAtoms (compositeQuadAtoms B coarseNodes fineNodes η K_F K_end) z -
          boxIndicator B z‖ ≤ t1 z + t2 z + t3 z + t4 z + t5 z := by
    intro z
    rw [hdecomp z]
    have hta_w : boxWeight B z * ‖ta z‖ ≤ t5 z := by
      dsimp [t5]
      by_cases hmem : z ∈ endpointRange B K_end
      · have hta0 : ta z = 0 := by
          dsimp [ta]
          exact ite_eq_left hmem
        have hrhs0 : (if z ∈ endpointRange B K_end then (0 : ℝ) else
            boxWeight B z *
              |smoothBox B 1 (z : ℝ) - (if 0 ≤ z ∧ z < (B : ℤ) then (1 : ℝ) else 0)|) = 0 :=
          ite_eq_left hmem
        rw [hta0, hrhs0]
        simp
      · have hta0 : ta z = ((smoothBox B 1 (z : ℝ) : ℂ) - boxIndicator B z) := by
          dsimp [ta]
          exact ite_eq_right hmem
        have hrhs : (if z ∈ endpointRange B K_end then (0 : ℝ) else
            boxWeight B z *
              |smoothBox B 1 (z : ℝ) - (if 0 ≤ z ∧ z < (B : ℤ) then (1 : ℝ) else 0)|) =
            boxWeight B z *
              |smoothBox B 1 (z : ℝ) - (if 0 ≤ z ∧ z < (B : ℤ) then (1 : ℝ) else 0)| :=
          ite_eq_right hmem
        rw [hta0, hrhs, norm_smoothBox_sub_boxIndicator]
    calc
      boxWeight B z * ‖co z + mo z + fq z + en z + ta z‖
          ≤ boxWeight B z * ‖co z‖ + boxWeight B z * ‖mo z‖ +
              boxWeight B z * ‖fq z‖ + boxWeight B z * ‖en z‖ + t5 z :=
            weighted_norm_five_le (boxWeight_nonneg B z) (co z) (mo z) (fq z) (en z) (ta z) hta_w
      _ = t1 z + t2 z + t3 z + t4 z + t5 z := rfl
  have hres := weighted_tsum_le_five (fun z => boxWeight_nonneg B z)
    (fun z => evalAtoms (compositeQuadAtoms B coarseNodes fineNodes η K_F K_end) z -
      boxIndicator B z) hpoint ht1_sum ht2_sum ht3_sum ht4_sum ht5_sum
  have hbounds :
      (∑' z : ℤ, t1 z) + (∑' z : ℤ, t2 z) + (∑' z : ℤ, t3 z) +
          (∑' z : ℤ, t4 z) + (∑' z : ℤ, t5 z) ≤
        E_coarse + E_mod + E_fine + E_fourier + E_end := by
    have h1 : ∑' z : ℤ, t1 z ≤ E_coarse := by simpa [t1, co] using hcoarse
    have h2 : ∑' z : ℤ, t2 z ≤ E_mod := by simpa [t2, mo] using hmod
    have h3 : ∑' z : ℤ, t3 z ≤ E_fine := by simpa [t3, fq] using hfine_err
    have h4 : ∑' z : ℤ, t4 z ≤ E_fourier := by simpa [t4, en] using hend
    have h5 : ∑' z : ℤ, t5 z ≤ E_end := by
      have htail_le := smoothBox_one_endpoint_tail_weighted_l1 hB hKend hKB
      exact le_trans htail_le hE_end
    linarith
  calc
    (∑' z : ℤ, boxWeight B z *
      ‖evalAtoms (compositeQuadAtoms B coarseNodes fineNodes η K_F K_end) z -
        boxIndicator B z‖)
        ≤ (∑' z : ℤ, t1 z) + (∑' z : ℤ, t2 z) + (∑' z : ℤ, t3 z) +
            (∑' z : ℤ, t4 z) + (∑' z : ℤ, t5 z) := hres.2
    _ ≤ E_coarse + E_mod + E_fine + E_fourier + E_end := hbounds
    _ = E_coarse + E_fine + E_mod + E_end + E_fourier := by ring

end ConformalStripQuadrature.DiscreteGaussianBox
