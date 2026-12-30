import Mathlib

open scoped BigOperators
open MeasureTheory

namespace ExactGaussianSmallY

/-! ## Basic properties of the periodized Gaussian -/

private noncomputable def pg1 (y θ : ℝ) : ℝ :=
  ∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)

private lemma norm_exp_add_I_mul (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) + Complex.I * (b : ℂ))‖ = Real.exp a := by
  rw [Complex.norm_exp]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

private lemma re_exp_add_I_mul (a b : ℝ) :
    (Complex.exp ((a : ℂ) + Complex.I * (b : ℂ))).re = Real.exp a * Real.cos b := by
  rw [Complex.exp_re]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

private lemma summable_exp_neg_sq_int {c : ℝ} (hc : c < 0) :
    Summable (fun n : ℤ => Real.exp (c * (n : ℝ) ^ 2)) := by
  have hnat_le : ∀ n : ℕ, (n : ℝ) ≤ ((n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one h1
      have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg hn0 (by linarith)
      nlinarith [hprod]
  have hpos : Summable (fun n : ℕ => Real.exp (c * (((n : ℤ) : ℝ) ^ 2))) := by
    have h := Real.summable_exp_nat_mul_of_ge (c := c) hc
      (f := fun n : ℕ => (n : ℝ) ^ 2) hnat_le
    simpa using h
  have hneg : Summable (fun n : ℕ => Real.exp (c * (((-(n : ℤ)) : ℝ) ^ 2))) := by
    simpa [Int.cast_neg, Int.cast_natCast, neg_sq] using
      (Real.summable_exp_nat_mul_of_ge (c := c) hc
        (f := fun n : ℕ => (n : ℝ) ^ 2) hnat_le)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hpos, by simpa using hneg⟩

private lemma pg1_poisson_cos {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    pg1 y θ =
      ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n : ℝ) * θ) := by
  dsimp [pg1]
  let b : ℂ := -((θ : ℂ) * Complex.I)
  have htheta := Complex.tsum_exp_neg_quadratic (a := (y : ℂ)) (by simpa using hy) b
  have hIb : Complex.I * b = (θ : ℂ) := by
    dsimp [b]
    calc Complex.I * (-((θ : ℂ) * Complex.I))
        = -((θ : ℂ) * (Complex.I * Complex.I)) := by ring
      _ = -((θ : ℂ) * (-1)) := by rw [Complex.I_mul_I]
      _ = (θ : ℂ) := by ring
  have hterm : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2)
        = (Real.exp (-Real.pi * (θ + (n : ℝ)) ^ 2 / y) : ℂ) := by
    intro n
    rw [hIb]
    have harg : -(Real.pi : ℂ) / (y : ℂ) * ((n : ℂ) + (θ : ℂ)) ^ 2
        = ((-Real.pi * (θ + (n : ℝ)) ^ 2 / y : ℝ) : ℂ) := by
      push_cast
      field_simp [hy.ne']
      ring
    rw [harg]
    exact (Complex.ofReal_exp _).symm
  have hsqrt : (1 : ℂ) / (y : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt y : ℂ)⁻¹) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow hy.le, ← Real.sqrt_eq_rpow, one_div]
  have hmulcast : ((Real.sqrt y : ℂ)⁻¹) *
      ((∑' n : ℤ, Real.exp (-Real.pi * (θ + (n : ℝ)) ^ 2 / y) : ℝ) : ℂ)
      = (((Real.sqrt y)⁻¹) * ∑' n : ℤ, Real.exp (-Real.pi * (θ + (n : ℝ)) ^ 2 / y) : ℝ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
  have hper : ((Real.sqrt y)⁻¹) * (∑' n : ℤ, Real.exp (-Real.pi * (θ + (n : ℝ)) ^ 2 / y))
      = ∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y) := by
    rw [tsum_mul_left]
  have hrhs : 1 / (y : ℂ) ^ (1 / 2 : ℂ) *
      ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2)
      = ((∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y) : ℝ) : ℂ) := by
    rw [tsum_congr hterm, hsqrt]
    rw [← Complex.ofReal_tsum]
    rw [hmulcast, hper]
  have hcast : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * b * (n : ℂ))) =
      ((∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y) : ℝ) : ℂ) :=
    htheta.trans hrhs
  let f : ℤ → ℂ := fun n => Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * b * (n : ℂ))
  have hterm_eq : ∀ n : ℤ, f n = Complex.exp (((-Real.pi * y * (n : ℝ) ^ 2 : ℝ) : ℂ) +
      Complex.I * (((-2 * Real.pi * (n : ℝ) * θ : ℝ)) : ℂ)) := by
    intro n
    dsimp [f, b]
    have h1 : -(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * (-((θ : ℂ) * Complex.I)) * (n : ℂ)
        = (((-Real.pi * y * (n : ℝ) ^ 2 : ℝ) : ℂ) +
          Complex.I * (((-2 * Real.pi * (n : ℝ) * θ : ℝ)) : ℂ)) := by
      push_cast
      ring
    rw [h1]
  have hnorm : ∀ n : ℤ, ‖f n‖ = Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := by
    intro n
    rw [hterm_eq n, norm_exp_add_I_mul]
  have hsumm_g : Summable (fun n : ℤ => Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) :=
    summable_exp_neg_sq_int (c := -Real.pi * y)
      (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy)
  have hsumm : Summable f :=
    Summable.of_norm_bounded hsumm_g (fun n => le_of_eq (hnorm n))
  have hre : ∀ n : ℤ, (f n).re =
      Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * Real.cos (2 * Real.pi * (n : ℝ) * θ) := by
    intro n
    rw [hterm_eq n, re_exp_add_I_mul]
    rw [show (-2 * Real.pi * (n : ℝ) * θ) = -(2 * Real.pi * (n : ℝ) * θ) by ring, Real.cos_neg]
  have htsum_re : (∑' n : ℤ, (f n).re) =
      ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n : ℝ) * θ) := by
    apply tsum_congr
    intro n
    exact hre n
  have hfinal : (∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y))
      = (∑' n : ℤ, (f n).re) := by
    have h := congrArg Complex.re hcast
    rw [Complex.re_tsum hsumm, Complex.ofReal_re] at h
    exact h.symm
  rw [hfinal, htsum_re]

private lemma tsum_int_shift (f : ℤ → ℝ) (k : ℤ) :
    (∑' m : ℤ, f (m + k)) = ∑' m : ℤ, f m := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun m => m + k
      invFun := fun m => m - k
      left_inv := by intro m; ring
      right_inv := by intro m; ring }
  simpa [e] using Equiv.tsum_eq e f

private lemma pg1_nonneg {y : ℝ} (_hy : 0 < y) (θ : ℝ) : 0 ≤ pg1 y θ := by
  dsimp [pg1]
  exact tsum_nonneg fun m =>
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg y)) (Real.exp_pos _).le

private lemma pg1_even (y θ : ℝ) : pg1 y (-θ) = pg1 y θ := by
  dsimp [pg1]
  let e : ℤ ≃ ℤ :=
    { toFun := fun m => -m
      invFun := fun m => -m
      left_inv := by intro m; ring
      right_inv := by intro m; ring }
  let f : ℤ → ℝ := fun m => (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * ((-θ) + (m : ℝ)) ^ 2 / y)
  have h := (Equiv.tsum_eq e f).symm
  calc
    (∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (-θ + (m : ℝ)) ^ 2 / y))
        = ∑' m : ℤ, f m := rfl
    _ = ∑' m : ℤ, f (e m) := h
    _ = ∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y) := by
          apply tsum_congr
          intro m
          dsimp [f, e]
          congr 1
          congr 1
          have harg : (-θ + ((-m : ℤ) : ℝ)) = -(θ + (m : ℝ)) := by push_cast; ring
          rw [harg, neg_sq]

private lemma pg1_period (y θ : ℝ) : pg1 y (θ + 1) = pg1 y θ := by
  dsimp [pg1]
  let f : ℤ → ℝ := fun m =>
    (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)
  have hshift : (∑' m : ℤ, f (m + 1)) = ∑' m : ℤ, f m := tsum_int_shift f 1
  rw [← hshift]
  apply tsum_congr
  intro m
  dsimp [f]
  congr 1
  congr 1
  push_cast
  ring

private noncomputable def sawtooth (ξ θ : ℝ) : ℝ :=
  θ - ξ - (⌊θ - ξ + 1 / 2⌋ : ℝ)

private lemma abs_sawtooth_le_half (ξ θ : ℝ) : |sawtooth ξ θ| ≤ (1 / 2 : ℝ) := by
  unfold sawtooth
  have h1 : (⌊θ - ξ + 1 / 2⌋ : ℝ) ≤ θ - ξ + 1 / 2 := Int.floor_le _
  have h2 : θ - ξ + 1 / 2 < (⌊θ - ξ + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

private lemma pg1_shift (y ξ θ : ℝ) :
    pg1 y (θ - ξ) = pg1 y (sawtooth ξ θ) := by
  let k : ℤ := ⌊θ - ξ + 1 / 2⌋
  let f : ℤ → ℝ := fun m =>
    (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y)
  have hshift : (∑' m : ℤ, f m) = ∑' m : ℤ, f (m - k) := by
    have h := (tsum_int_shift f (-k)).symm
    have hfun : (fun m : ℤ => f (m + -k)) = (fun m : ℤ => f (m - k)) := by
      funext m
      rw [sub_eq_add_neg]
    rw [hfun] at h
    exact h
  have h1 : pg1 y (θ - ξ) =
      ∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y) := rfl
  have h2 : pg1 y (sawtooth ξ θ) =
      ∑' m : ℤ, (Real.sqrt y)⁻¹ *
        Real.exp (-Real.pi * (θ - ξ - (k : ℝ) + (m : ℝ)) ^ 2 / y) := by
    dsimp [pg1, sawtooth, k]
  rw [h1, h2, hshift]
  apply tsum_congr
  intro m
  dsimp [f]
  congr 1
  congr 1
  push_cast
  ring

private lemma measurable_pg1 (y : ℝ) : Measurable (pg1 y) := by
  unfold pg1
  apply Measurable.tsum
  intro m
  measurability

private lemma continuous_pg1 {y : ℝ} (hy : 0 < y) : Continuous (pg1 y) := by
  have hfun : pg1 y = fun θ : ℝ =>
      ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n : ℝ) * θ) := by
    funext θ
    exact pg1_poisson_cos hy θ
  rw [hfun]
  have hu : Summable (fun n : ℤ => Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) :=
    summable_exp_neg_sq_int (c := -Real.pi * y)
      (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy)
  refine continuous_tsum ?_ hu ?_
  · intro n
    exact continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  · intro n θ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos : |Real.cos (2 * Real.pi * (n : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    have h := mul_le_mul_of_nonneg_left hcos (Real.exp_pos (-Real.pi * y * (n : ℝ) ^ 2)).le
    simpa using h

private lemma summable_abs_mul_exp_neg_sq {c : ℝ} (hc : c < 0) :
    Summable (fun n : ℤ => |(n : ℝ)| * Real.exp (c * (n : ℝ) ^ 2)) := by
  let d : ℝ := -c
  have hd : 0 < d := by dsimp [d]; linarith
  let C : ℝ := 1 + 2 / d
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hc2 : c / 2 < 0 := by linarith
  have hg : Summable (fun n : ℤ => Real.exp ((c / 2) * (n : ℝ) ^ 2)) :=
    summable_exp_neg_sq_int hc2
  refine Summable.of_nonneg_of_le (fun n => ?_) ?_ (hg.mul_left C)
  · exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  · intro n
    let t : ℝ := |(n : ℝ)|
    let u : ℝ := (d / 2) * t ^ 2
    have ht0 : 0 ≤ t := abs_nonneg _
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have htle : t ≤ 1 + t ^ 2 := by
      have := sq_nonneg (t - 1 / 2)
      nlinarith
    have hu_le : u ≤ Real.exp u := by
      have := Real.add_one_le_exp u
      linarith
    have ht2 : t ^ 2 ≤ (2 / d) * Real.exp u := by
      have hEq : (2 / d) * u = t ^ 2 := by
        dsimp [u]
        field_simp [hd.ne']
      rw [← hEq]
      exact mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ 2 / d)
    have h3 : (1 + t ^ 2) * Real.exp (-u) ≤ 1 + 2 / d := by
      have hle : 1 + t ^ 2 ≤ 1 + (2 / d) * Real.exp u := by linarith [ht2]
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-u)).le
      have he : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hneg : Real.exp (-u) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith [hu0])
      calc
        (1 + t ^ 2) * Real.exp (-u)
            ≤ (1 + (2 / d) * Real.exp u) * Real.exp (-u) := hmul
        _ = Real.exp (-u) + (2 / d) * (Real.exp u * Real.exp (-u)) := by ring
        _ = Real.exp (-u) + 2 / d := by rw [he]; ring
        _ ≤ 1 + 2 / d := by linarith [hneg]
    have h_exp : Real.exp (c * t ^ 2) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [u, d]
      ring
    have h_exp2 : Real.exp ((c / 2) * t ^ 2) = Real.exp (-u) := by
      congr 1
      dsimp [u, d]
      ring
    have hsq : t ^ 2 = (n : ℝ) ^ 2 := by
      dsimp [t]
      rw [sq_abs]
    change t * Real.exp (c * (n : ℝ) ^ 2) ≤ C * Real.exp ((c / 2) * (n : ℝ) ^ 2)
    rw [← hsq]
    have hstep1 : t * Real.exp (c * t ^ 2) = (t * Real.exp (-u)) * Real.exp (-u) := by
      rw [h_exp]
      ring
    have hstep2 : t * Real.exp (-u) ≤ (1 + t ^ 2) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right htle (Real.exp_pos (-u)).le
    have hstep3 : (t * Real.exp (-u)) * Real.exp (-u) ≤
        ((1 + t ^ 2) * Real.exp (-u)) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos (-u)).le
    have hstep4 : ((1 + t ^ 2) * Real.exp (-u)) * Real.exp (-u) ≤
        (1 + 2 / d) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-u)).le
    have hstep5 : (1 + 2 / d) * Real.exp (-u) =
        C * Real.exp ((c / 2) * t ^ 2) := by
      rw [h_exp2]
    rw [hstep1]
    exact le_trans hstep3 (le_trans hstep4 (le_of_eq hstep5))

private lemma hasDerivAt_pg1_fourier {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    HasDerivAt (pg1 y)
      (∑' n : ℤ, -(2 * Real.pi * (n : ℝ)) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.sin (2 * Real.pi * (n : ℝ) * θ)) θ := by
  have hfun : pg1 y = fun θ : ℝ =>
      ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n : ℝ) * θ) := by
    funext z
    exact pg1_poisson_cos hy z
  rw [hfun]
  let F : ℤ → ℝ → ℝ := fun n z =>
    Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * Real.cos (2 * Real.pi * (n : ℝ) * z)
  let F' : ℤ → ℝ → ℝ := fun n z =>
    -(2 * Real.pi * (n : ℝ)) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
      Real.sin (2 * Real.pi * (n : ℝ) * z)
  have hF : ∀ n z, HasDerivAt (F n) (F' n z) z := by
    intro n z
    let a : ℝ := 2 * Real.pi * (n : ℝ)
    have hlin : HasDerivAt (fun z : ℝ => a * z) a z := by
      simpa using (hasDerivAt_id z).const_mul a
    have hcos : HasDerivAt (fun z : ℝ => Real.cos (a * z)) (-Real.sin (a * z) * a) z :=
      hlin.cos
    have hmul := hcos.const_mul (Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
    have hder_eq : Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * (-Real.sin (a * z) * a) =
        F' n z := by
      dsimp [F', a]
      ring
    rw [← hder_eq]
    simpa [F, a] using hmul
  let u : ℤ → ℝ := fun n =>
    (2 * Real.pi) * (|(n : ℝ)| * Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
  have hu : Summable u := by
    have hbase : Summable (fun n : ℤ =>
        |(n : ℝ)| * Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) :=
      summable_abs_mul_exp_neg_sq (c := -Real.pi * y)
        (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy)
    exact hbase.mul_left (2 * Real.pi)
  have hF'_bound : ∀ n z, ‖F' n z‖ ≤ u n := by
    intro n z
    have hsin := Real.abs_sin_le_one (2 * Real.pi * (n : ℝ) * z)
    have hcoef_nn : 0 ≤ 2 * Real.pi * |(n : ℝ)| := by positivity
    have hexp_pos : 0 < Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := Real.exp_pos _
    calc
      ‖F' n z‖ = |(-(2 * Real.pi * (n : ℝ))) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
          Real.sin (2 * Real.pi * (n : ℝ) * z)| := by
            dsimp [F']
      _ = (2 * Real.pi * |(n : ℝ)|) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
          |Real.sin (2 * Real.pi * (n : ℝ) * z)| := by
            rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hexp_pos,
              abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      _ ≤ (2 * Real.pi * |(n : ℝ)|) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * 1 := by
            exact mul_le_mul_of_nonneg_left hsin (mul_nonneg hcoef_nn hexp_pos.le)
      _ = u n := by
            dsimp [u]
            ring
  have hsumm_vals : Summable (fun n : ℤ => F n θ) := by
    have hbase : Summable (fun n : ℤ => Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) :=
      summable_exp_neg_sq_int (c := -Real.pi * y)
        (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy)
    refine Summable.of_norm_bounded hbase ?_
    intro n
    have hcos := Real.abs_cos_le_one (2 * Real.pi * (n : ℝ) * θ)
    have hexp_pos : 0 < Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := Real.exp_pos _
    calc
      ‖F n θ‖ = |Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * (n : ℝ) * θ)| := by
            dsimp [F]
      _ = Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
          |Real.cos (2 * Real.pi * (n : ℝ) * θ)| := by
            rw [abs_mul, abs_of_pos hexp_pos]
      _ ≤ Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hcos hexp_pos.le
      _ = Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := by ring
  have hres := hasDerivAt_tsum (u := u) (g := F) (g' := F') (y₀ := θ)
    hu hF hF'_bound hsumm_vals θ
  simpa [F, F'] using hres

private lemma spatial_exp_bound {y z : ℝ} (hy : 0 < y) (hz0 : 0 < z) (hz1 : z < 1 / 2)
    (m : ℤ) :
    Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) ≤
      Real.exp (Real.pi / (4 * y)) *
        Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2) := by
  have hpi_y : 0 < Real.pi / y := div_pos Real.pi_pos hy
  have hsq : (z + (m : ℝ)) ^ 2 =
      (m : ℝ) ^ 2 / 2 - z ^ 2 + (1 / 2) * ((m : ℝ) + 2 * z) ^ 2 := by ring
  have hzsq : z ^ 2 ≤ 1 / 4 := by nlinarith [hz0, hz1]
  have hnon : 0 ≤ (1 / 2) * ((m : ℝ) + 2 * z) ^ 2 := by positivity
  have hge : (m : ℝ) ^ 2 / 2 - 1 / 4 ≤ (z + (m : ℝ)) ^ 2 := by
    rw [hsq]
    nlinarith [hzsq, hnon]
  have harg : -Real.pi * (z + (m : ℝ)) ^ 2 / y ≤
      Real.pi / (4 * y) + (-(Real.pi / (2 * y))) * (m : ℝ) ^ 2 := by
    have h1 : (Real.pi / y) * ((m : ℝ) ^ 2 / 2 - 1 / 4) ≤
        (Real.pi / y) * (z + (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hge hpi_y.le
    have h2 : -Real.pi * (z + (m : ℝ)) ^ 2 / y =
        -((Real.pi / y) * (z + (m : ℝ)) ^ 2) := by
      field_simp [hy.ne']
    have h3 : Real.pi / (4 * y) + (-(Real.pi / (2 * y))) * (m : ℝ) ^ 2 =
        (Real.pi / y) * ((1 / 4 : ℝ) - (m : ℝ) ^ 2 / 2) := by
      field_simp [hy.ne']
      ring
    linarith
  calc
    Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)
        ≤ Real.exp (Real.pi / (4 * y) + (-(Real.pi / (2 * y))) * (m : ℝ) ^ 2) :=
          Real.exp_le_exp.mpr harg
    _ = Real.exp (Real.pi / (4 * y)) *
          Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2) := Real.exp_add _ _


private lemma hasDerivAt_gaussianTerm {y : ℝ} (m : ℤ) (z : ℝ) :
    HasDerivAt
      (fun z : ℝ => (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))
      ((Real.sqrt y)⁻¹ * (-(2 * Real.pi * (z + (m : ℝ)) / y) *
        Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))) z := by
  have hlin : HasDerivAt (fun z : ℝ => z + (m : ℝ)) 1 z := by
    simpa using (hasDerivAt_id z).add_const (m : ℝ)
  have hsq : HasDerivAt (fun z : ℝ => (z + (m : ℝ)) ^ 2) (2 * (z + (m : ℝ))) z := by
    have h := hlin.pow 2
    have hfun : ((fun z : ℝ => z + (m : ℝ)) ^ 2) = fun z : ℝ => (z + (m : ℝ)) ^ 2 := by
      funext z
      simp
    rw [hfun] at h
    simpa using h
  have harg0 : HasDerivAt (fun z : ℝ => (-Real.pi / y) * (z + (m : ℝ)) ^ 2)
      ((-Real.pi / y) * (2 * (z + (m : ℝ)))) z :=
    hsq.const_mul (-Real.pi / y)
  have harg_fun : (fun z : ℝ => (-Real.pi / y) * (z + (m : ℝ)) ^ 2) =
      fun z : ℝ => -Real.pi * (z + (m : ℝ)) ^ 2 / y := by
    funext z
    ring
  rw [harg_fun] at harg0
  have hexp0' := (harg0.exp).const_mul ((Real.sqrt y)⁻¹)
  have hder_eq : (Real.sqrt y)⁻¹ *
      (Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) *
        ((-Real.pi / y) * (2 * (z + (m : ℝ))))) =
      (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (z + (m : ℝ)) / y) *
        Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)) := by
    ring
  rw [hder_eq] at hexp0'
  exact hexp0'

private lemma norm_spatial_deriv_term {y z : ℝ} (hy : 0 < y) (m : ℤ) :
    ‖(Real.sqrt y)⁻¹ * (-(2 * Real.pi * (z + (m : ℝ)) / y) *
      Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))‖ =
    (Real.sqrt y)⁻¹ * (2 * Real.pi / y) * |z + (m : ℝ)| *
      Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) := by
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  change |(Real.sqrt y)⁻¹ * (-(2 * Real.pi * (z + (m : ℝ)) / y) *
      Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))| =
    (Real.sqrt y)⁻¹ * (2 * Real.pi / y) * |z + (m : ℝ)| *
      Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
  rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hy]
  ring

private lemma spatial_deriv_abs_le {y z : ℝ} (hy : 0 < y) (hz0 : 0 < z) (hz1 : z < 1 / 2)
    (m : ℤ) :
    |z + (m : ℝ)| * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) ≤
      (|(m : ℝ)| + 1 / 2) * (Real.exp (Real.pi / (4 * y)) *
        Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2)) := by
  have habs_le : |z + (m : ℝ)| ≤ |(m : ℝ)| + 1 / 2 := by
    rw [abs_le]
    constructor
    · have hm : -(m : ℝ) ≤ |(m : ℝ)| := neg_le_abs _
      linarith
    · have hm : (m : ℝ) ≤ |(m : ℝ)| := le_abs_self _
      linarith
  have hexp_le := spatial_exp_bound hy hz0 hz1 m
  calc
    |z + (m : ℝ)| * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)
        ≤ (|(m : ℝ)| + 1 / 2) * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) :=
          mul_le_mul_of_nonneg_right habs_le (Real.exp_pos _).le
    _ ≤ (|(m : ℝ)| + 1 / 2) * (Real.exp (Real.pi / (4 * y)) *
          Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma summable_spatial_values {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℤ =>
      (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * ((1 / 4 : ℝ) + (m : ℝ)) ^ 2 / y)) := by
  let c : ℝ := -(Real.pi / (2 * y))
  have hc : c < 0 := by
    dsimp [c]
    have : 0 < Real.pi / (2 * y) := div_pos Real.pi_pos (by linarith)
    linarith
  have hexp_summable : Summable (fun m : ℤ => Real.exp (c * (m : ℝ) ^ 2)) :=
    summable_exp_neg_sq_int hc
  have hbase := hexp_summable.mul_left ((Real.sqrt y)⁻¹ * Real.exp (Real.pi / (4 * y)))
  refine Summable.of_norm_bounded hbase ?_
  intro m
  have hz0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hz1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hexp_le := spatial_exp_bound hy hz0 hz1 m
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  change |(Real.sqrt y)⁻¹ * Real.exp (-Real.pi * ((1 / 4 : ℝ) + (m : ℝ)) ^ 2 / y)| ≤
    ((Real.sqrt y)⁻¹ * Real.exp (Real.pi / (4 * y))) * Real.exp (c * (m : ℝ) ^ 2)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos), abs_of_pos (Real.exp_pos _)]
  calc
    (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * ((1 / 4 : ℝ) + (m : ℝ)) ^ 2 / y)
        ≤ (Real.sqrt y)⁻¹ * (Real.exp (Real.pi / (4 * y)) *
            Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hsqrt_pos.le)
    _ = (Real.sqrt y)⁻¹ * Real.exp (Real.pi / (4 * y)) *
          Real.exp (c * (m : ℝ) ^ 2) := by
          dsimp [c]
          ring_nf

private lemma summable_spatial_deriv_bound {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℤ =>
      (Real.sqrt y)⁻¹ * (2 * Real.pi / y) * (|(m : ℝ)| + 1 / 2) *
        (Real.exp (Real.pi / (4 * y)) *
          Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2))) := by
  let c : ℝ := -(Real.pi / (2 * y))
  have hc : c < 0 := by
    dsimp [c]
    have : 0 < Real.pi / (2 * y) := div_pos Real.pi_pos (by linarith)
    linarith
  have hexp : Summable (fun m : ℤ => Real.exp (c * (m : ℝ) ^ 2)) :=
    summable_exp_neg_sq_int hc
  have habs : Summable (fun m : ℤ => |(m : ℝ)| * Real.exp (c * (m : ℝ) ^ 2)) :=
    summable_abs_mul_exp_neg_sq hc
  have hsum_base : Summable (fun m : ℤ => (|(m : ℝ)| + 1 / 2) * Real.exp (c * (m : ℝ) ^ 2)) := by
    have h1 := habs.add (hexp.mul_left (1 / 2))
    have hEq : (fun m : ℤ => (|(m : ℝ)| + 1 / 2) * Real.exp (c * (m : ℝ) ^ 2)) =
        fun m : ℤ => |(m : ℝ)| * Real.exp (c * (m : ℝ) ^ 2) +
          (1 / 2) * Real.exp (c * (m : ℝ) ^ 2) := by
      funext m
      ring
    rw [hEq]
    exact h1
  have hconst := hsum_base.mul_left
    ((Real.sqrt y)⁻¹ * (2 * Real.pi / y) * Real.exp (Real.pi / (4 * y)))
  change Summable (fun m : ℤ =>
    (Real.sqrt y)⁻¹ * (2 * Real.pi / y) * (|(m : ℝ)| + 1 / 2) *
      (Real.exp (Real.pi / (4 * y)) * Real.exp (c * (m : ℝ) ^ 2)))
  have hEq2 : (fun m : ℤ =>
      (Real.sqrt y)⁻¹ * (2 * Real.pi / y) * (|(m : ℝ)| + 1 / 2) *
        (Real.exp (Real.pi / (4 * y)) * Real.exp (c * (m : ℝ) ^ 2))) =
      fun m : ℤ =>
        ((Real.sqrt y)⁻¹ * (2 * Real.pi / y) * Real.exp (Real.pi / (4 * y))) *
          ((|(m : ℝ)| + 1 / 2) * Real.exp (c * (m : ℝ) ^ 2)) := by
    funext m
    ring
  rw [hEq2]
  exact hconst

private lemma hasDerivAt_pg1_spatial {y : ℝ} (hy : 0 < y) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1 / 2) :
    HasDerivAt (pg1 y)
      (∑' m : ℤ, (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (x + (m : ℝ)) / y) *
        Real.exp (-Real.pi * (x + (m : ℝ)) ^ 2 / y))) x := by
  let t : Set ℝ := Set.Ioo (0 : ℝ) (1 / 2)
  let G : ℤ → ℝ → ℝ := fun m z =>
    (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)
  let G' : ℤ → ℝ → ℝ := fun m z =>
    (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (z + (m : ℝ)) / y) *
      Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))
  let u : ℤ → ℝ := fun m =>
    (Real.sqrt y)⁻¹ * (2 * Real.pi / y) * (|(m : ℝ)| + 1 / 2) *
      (Real.exp (Real.pi / (4 * y)) *
        Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2))
  have hu : Summable u := summable_spatial_deriv_bound hy
  have hG : ∀ m z, z ∈ t → HasDerivAt (G m) (G' m z) z := by
    intro m z _
    exact hasDerivAt_gaussianTerm m z
  have hG'_bound : ∀ m z, z ∈ t → ‖G' m z‖ ≤ u m := by
    intro m z hz
    have hz0 : 0 < z := hz.1
    have hz1 : z < 1 / 2 := hz.2
    have hnorm : ‖G' m z‖ = (Real.sqrt y)⁻¹ * (2 * Real.pi / y) *
        |z + (m : ℝ)| * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y) := by
      simpa [G'] using norm_spatial_deriv_term hy m
    have h2 := spatial_deriv_abs_le hy hz0 hz1 m
    rw [hnorm]
    calc
      (Real.sqrt y)⁻¹ * (2 * Real.pi / y) *
          |z + (m : ℝ)| * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)
          = (Real.sqrt y)⁻¹ * (2 * Real.pi / y) *
              (|z + (m : ℝ)| * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y)) := by ring
      _ ≤ (Real.sqrt y)⁻¹ * (2 * Real.pi / y) *
              ((|(m : ℝ)| + 1 / 2) * (Real.exp (Real.pi / (4 * y)) *
                Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2))) := by
            apply mul_le_mul_of_nonneg_left h2
            have : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
            positivity
      _ = u m := by
            dsimp [u]
            ring
  have hG0 : Summable (fun m : ℤ => G m (1 / 4)) := by
    simpa [G] using summable_spatial_values hy
  have hres := hasDerivAt_tsum_of_isPreconnected (u := u) (g := G) (g' := G')
    (t := t) (y₀ := (1 / 4 : ℝ)) hu isOpen_Ioo (isPreconnected_Ioo)
    hG hG'_bound (by constructor <;> norm_num) hG0 (by constructor <;> [exact hx0; exact hx1])
  change HasDerivAt (fun z : ℝ => ∑' m : ℤ,
      (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (z + (m : ℝ)) ^ 2 / y))
    (∑' m : ℤ, (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (x + (m : ℝ)) / y) *
      Real.exp (-Real.pi * (x + (m : ℝ)) ^ 2 / y))) x at hres ⊢
  exact hres

private lemma pi_y_ge_three_fifths {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    (3 / 5 : ℝ) ≤ Real.pi * y := by
  have hy0 : 0 ≤ y := by linarith
  have h1 : (3 / 5 : ℝ) ≤ 3 * y := by linarith
  have h2 : 3 * y ≤ Real.pi * y := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hy0
  linarith

private lemma exp_neg_nine_fifths_le : Real.exp (-(9 / 5 : ℝ)) ≤ (2 / 11 : ℝ) := by
  have hsum : (11 / 2 : ℝ) ≤
      ∑ i ∈ Finset.range 5, (9 / 5 : ℝ) ^ i / ((i.factorial : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hexp : (11 / 2 : ℝ) ≤ Real.exp (9 / 5) :=
    le_trans hsum (Real.sum_le_exp_of_nonneg (by norm_num) 5)
  rw [Real.exp_neg]
  have h := (inv_le_inv₀ (Real.exp_pos (9 / 5 : ℝ)) (by norm_num : (0 : ℝ) < 11 / 2)).mpr hexp
  simpa using h

private lemma exp_neg_24_fifths_le : Real.exp (-(24 / 5 : ℝ)) ≤ (1 / 90 : ℝ) := by
  have hsum : (90 : ℝ) ≤
      ∑ i ∈ Finset.range 7, (24 / 5 : ℝ) ^ i / ((i.factorial : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hexp : (90 : ℝ) ≤ Real.exp (24 / 5) :=
    le_trans hsum (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  rw [Real.exp_neg]
  have h := (inv_le_inv₀ (Real.exp_pos (24 / 5 : ℝ)) (by norm_num : (0 : ℝ) < 90)).mpr hexp
  simpa using h

private lemma exp_neg_nine_le : Real.exp (-(9 : ℝ)) ≤ (1 / 800 : ℝ) := by
  have hsum : (800 : ℝ) ≤
      ∑ i ∈ Finset.range 6, (9 : ℝ) ^ i / ((i.factorial : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hexp : (800 : ℝ) ≤ Real.exp 9 :=
    le_trans hsum (Real.sum_le_exp_of_nonneg (by norm_num) 6)
  rw [Real.exp_neg]
  have h := (inv_le_inv₀ (Real.exp_pos (9 : ℝ)) (by norm_num : (0 : ℝ) < 800)).mpr hexp
  simpa using h

private lemma exp_neg_nat_le_half_pow (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    norm_num at this ⊢
    linarith
  have h2n : (2 : ℝ) ^ n ≤ Real.exp ((n : ℝ)) := by
    calc
      (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
      _ = Real.exp ((n : ℝ)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            norm_num
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  rw [Real.exp_neg, one_div, inv_pow]
  exact (inv_le_inv₀ (Real.exp_pos _) hpos).mpr h2n

private noncomputable def fourierTailTerm (y : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 2) ^ 2 * Real.exp (-Real.pi * y * (((k : ℝ) + 2) ^ 2 - 1))

private lemma fourierTailTerm_nonneg (y : ℝ) (k : ℕ) : 0 ≤ fourierTailTerm y k := by
  dsimp [fourierTailTerm]
  positivity

private lemma fourierTailTerm_zero {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    fourierTailTerm y 0 ≤ (8 / 11 : ℝ) := by
  have hpi := pi_y_ge_three_fifths hy
  have harg : (9 / 5 : ℝ) ≤ Real.pi * y * 3 := by
    have h := mul_le_mul_of_nonneg_left hpi (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  have hexp : Real.exp (-(Real.pi * y * 3)) ≤ Real.exp (-(9 / 5 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hle : Real.exp (-(Real.pi * y * 3)) ≤ (2 / 11 : ℝ) :=
    le_trans hexp exp_neg_nine_fifths_le
  dsimp [fourierTailTerm]
  norm_num
  calc
    (4 : ℝ) * Real.exp (-(Real.pi * y * 3)) ≤ 4 * (2 / 11) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = 8 / 11 := by norm_num

private lemma fourierTailTerm_one {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    fourierTailTerm y 1 ≤ (1 / 10 : ℝ) := by
  have hpi := pi_y_ge_three_fifths hy
  have harg : (24 / 5 : ℝ) ≤ Real.pi * y * 8 := by
    have h := mul_le_mul_of_nonneg_left hpi (by norm_num : (0 : ℝ) ≤ 8)
    linarith
  have hexp : Real.exp (-(Real.pi * y * 8)) ≤ Real.exp (-(24 / 5 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hle : Real.exp (-(Real.pi * y * 8)) ≤ (1 / 90 : ℝ) :=
    le_trans hexp exp_neg_24_fifths_le
  dsimp [fourierTailTerm]
  norm_num
  calc
    (9 : ℝ) * Real.exp (-(Real.pi * y * 8)) ≤ 9 * (1 / 90) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = 1 / 10 := by norm_num

private lemma fourierTailTerm_two {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    fourierTailTerm y 2 ≤ (1 / 50 : ℝ) := by
  have hpi := pi_y_ge_three_fifths hy
  have harg : (9 : ℝ) ≤ Real.pi * y * 15 := by
    have h := mul_le_mul_of_nonneg_left hpi (by norm_num : (0 : ℝ) ≤ 15)
    linarith
  have hexp : Real.exp (-(Real.pi * y * 15)) ≤ Real.exp (-(9 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hle : Real.exp (-(Real.pi * y * 15)) ≤ (1 / 800 : ℝ) :=
    le_trans hexp exp_neg_nine_le
  dsimp [fourierTailTerm]
  norm_num
  calc
    (16 : ℝ) * Real.exp (-(Real.pi * y * 15)) ≤ 16 * (1 / 800) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = 1 / 50 := by norm_num

private lemma fourierTailTerm_ge_three {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) {k : ℕ} (hk : 3 ≤ k) :
    fourierTailTerm y k ≤ (1 / 2 : ℝ) ^ (k + 2) := by
  let N : ℝ := (k : ℝ) + 2
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; linarith
  have hN0 : 0 ≤ N := by linarith
  have hpi := pi_y_ge_three_fifths hy
  have h24 : (24 : ℝ) ≤ N ^ 2 := by nlinarith
  have hN2_exp : N ^ 2 ≤ Real.exp N := by
    have hfac := Real.pow_div_factorial_le_exp (x := N) hN0 4
    have hf4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
    rw [hf4] at hfac
    have hN4 : N ^ 2 ≤ N ^ 4 / 24 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
      nlinarith [sq_nonneg (N ^ 2)]
    exact le_trans hN4 hfac
  have hline : (2 * N) ≤ (3 / 5 : ℝ) * (N ^ 2 - 1) := by
    have hsq : 0 ≤ (N - 5) ^ 2 := sq_nonneg _
    nlinarith
  have hcN : 2 * N ≤ (Real.pi * y) * (N ^ 2 - 1) := by
    have hN2m1 : 0 ≤ N ^ 2 - 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpi hN2m1
    linarith
  have hN_le : N ≤ (Real.pi * y) * (N ^ 2 - 1) - N := by linarith
  have hexp_le : Real.exp N ≤ Real.exp ((Real.pi * y) * (N ^ 2 - 1) - N) :=
    Real.exp_le_exp.mpr hN_le
  have hN2_exp2 : N ^ 2 ≤ Real.exp ((Real.pi * y) * (N ^ 2 - 1) - N) :=
    le_trans hN2_exp hexp_le
  have hstep : N ^ 2 * Real.exp (-(Real.pi * y) * (N ^ 2 - 1)) ≤ Real.exp (-N) := by
    calc
      N ^ 2 * Real.exp (-(Real.pi * y) * (N ^ 2 - 1))
          ≤ Real.exp ((Real.pi * y) * (N ^ 2 - 1) - N) *
              Real.exp (-(Real.pi * y) * (N ^ 2 - 1)) := by
                exact mul_le_mul_of_nonneg_right hN2_exp2 (Real.exp_pos _).le
      _ = Real.exp (-N) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hhalf := exp_neg_nat_le_half_pow (k + 2)
  have hNcast : N = ((k + 2 : ℕ) : ℝ) := by dsimp [N]; push_cast; ring
  have hfin : Real.exp (-N) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
    rw [hNcast]
    exact hhalf
  have hsym : -(Real.pi * y) * (N ^ 2 - 1) = -Real.pi * y * (N ^ 2 - 1) := by ring
  dsimp [fourierTailTerm]
  rw [← hsym]
  exact le_trans hstep hfin

private lemma fourierTailTerm_le_geom {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) (k : ℕ) :
    fourierTailTerm y k ≤ 16 * (1 / 2 : ℝ) ^ k := by
  by_cases h0 : k = 0
  · subst k
    have := fourierTailTerm_zero hy
    norm_num
    linarith
  · by_cases h1 : k = 1
    · subst k
      have := fourierTailTerm_one hy
      norm_num
      linarith
    · by_cases h2 : k = 2
      · subst k
        have := fourierTailTerm_two hy
        norm_num
        linarith
      · have hk : 3 ≤ k := by omega
        have h := fourierTailTerm_ge_three hy hk
        refine le_trans h ?_
        have hpow : (1 / 2 : ℝ) ^ (k + 2) ≤ 16 * (1 / 2 : ℝ) ^ k := by
          rw [pow_add]
          have hpos : 0 < (1 / 2 : ℝ) ^ k := by positivity
          nlinarith
        exact hpow

private lemma summable_fourierTailTerm {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    Summable (fourierTailTerm y) := by
  have hg : Summable (fun k : ℕ => 16 * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (16 : ℝ)
  refine Summable.of_nonneg_of_le (fourierTailTerm_nonneg y) ?_ hg
  intro k
  exact fourierTailTerm_le_geom hy k

private lemma fourierTail_bound {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) :
    (∑' k : ℕ, fourierTailTerm y k) ≤ 1 := by
  let m := fourierTailTerm y
  have hm_summ : Summable m := summable_fourierTailTerm hy
  have hsplit := Summable.sum_add_tsum_nat_add (f := m) (k := 3) hm_summ
  have htail : (∑' i : ℕ, m (i + 3)) ≤ (1 / 16 : ℝ) := by
    have hterm : ∀ i : ℕ, m (i + 3) ≤ (1 / 2 : ℝ) ^ (i + 5) := by
      intro i
      have h := fourierTailTerm_ge_three hy (by omega : 3 ≤ i + 3)
      have hexp : i + 3 + 2 = i + 5 := by omega
      simpa [m, hexp] using h
    have hm_shift : Summable (fun i : ℕ => m (i + 3)) :=
      hm_summ.comp_injective (fun i j h => by omega)
    have hg_shift : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 5)) := by
      have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ 5)
      convert h using 1
      funext i
      rw [pow_add]
      ring
    have hle := Summable.tsum_le_tsum hterm hm_shift hg_shift
    have hgeom : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 5)) = (1 / 16 : ℝ) := by
      calc
        (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 5))
            = ∑' i : ℕ, (1 / 2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ i := by
                apply tsum_congr
                intro i
                rw [pow_add]
                ring
        _ = (1 / 2 : ℝ) ^ 5 * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by rw [tsum_mul_left]
        _ = (1 / 2 : ℝ) ^ 5 * (1 - 1 / 2 : ℝ)⁻¹ := by
                rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 1 / 16 := by norm_num
    rw [hgeom] at hle
    exact hle
  have hfin : (∑ i ∈ Finset.range 3, m i) ≤ (8 / 11 + 1 / 10 + 1 / 50 : ℝ) := by
    have hsum_eq : (∑ i ∈ Finset.range 3, m i) = m 0 + m 1 + m 2 := by
      simp [Finset.sum_range_succ, add_assoc]
    rw [hsum_eq]
    have h0 := fourierTailTerm_zero hy
    have h1 := fourierTailTerm_one hy
    have h2 := fourierTailTerm_two hy
    dsimp [m]
    linarith
  change (∑' k : ℕ, m k) ≤ 1
  rw [← hsplit]
  calc
    (∑ i ∈ Finset.range 3, m i) + (∑' i : ℕ, m (i + 3))
        ≤ (8 / 11 + 1 / 10 + 1 / 50 : ℝ) + (1 / 16 : ℝ) :=
          add_le_add hfin htail
    _ ≤ 1 := by norm_num

/-! ## Monotonicity of the 1D periodized Gaussian on `[0, 1/2]` -/

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {a b : ℝ}
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x)
    (hsign : ∀ x ∈ Set.Ioo a b, g x ≤ 0) : AntitoneOn f (Set.Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
  · intro x hx
    have hx' : x ∈ Set.Ioo a b := by simpa [interior_Icc] using hx
    exact (hderiv x hx').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo a b := by simpa [interior_Icc] using hx
    rw [(hderiv x hx').deriv]
    exact hsign x hx'

private lemma summable_spatial_base {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℤ => (|(m : ℝ)| + 1 / 2) *
      (Real.exp (Real.pi / (4 * y)) * Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2))) := by
  let c : ℝ := -(Real.pi / (2 * y))
  have hc : c < 0 := by
    dsimp [c]
    have : 0 < Real.pi / (2 * y) := div_pos Real.pi_pos (by linarith)
    linarith
  have hexp : Summable (fun m : ℤ => Real.exp (c * (m : ℝ) ^ 2)) :=
    summable_exp_neg_sq_int hc
  have habs : Summable (fun m : ℤ => |(m : ℝ)| * Real.exp (c * (m : ℝ) ^ 2)) :=
    summable_abs_mul_exp_neg_sq hc
  have hsum_base : Summable (fun m : ℤ => (|(m : ℝ)| + 1 / 2) * Real.exp (c * (m : ℝ) ^ 2)) := by
    have h1 := habs.add (hexp.mul_left (1 / 2))
    have hEq : (fun m : ℤ => (|(m : ℝ)| + 1 / 2) * Real.exp (c * (m : ℝ) ^ 2)) =
        fun m : ℤ => |(m : ℝ)| * Real.exp (c * (m : ℝ) ^ 2) +
          (1 / 2) * Real.exp (c * (m : ℝ) ^ 2) := by
      funext m
      ring
    rw [hEq]
    exact h1
  have hconst := hsum_base.mul_left (Real.exp (Real.pi / (4 * y)))
  have hEq2 : (fun m : ℤ => Real.exp (Real.pi / (4 * y)) *
        ((|(m : ℝ)| + 1 / 2) * Real.exp (c * (m : ℝ) ^ 2))) =
      fun m : ℤ => (|(m : ℝ)| + 1 / 2) *
        (Real.exp (Real.pi / (4 * y)) * Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2)) := by
    funext m
    dsimp [c]
    ring
  rw [hEq2] at hconst
  exact hconst

private lemma summable_spatial_H {y : ℝ} (hy : 0 < y) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Summable (fun m : ℤ => (θ + (m : ℝ)) * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)) := by
  refine Summable.of_norm_bounded (summable_spatial_base hy) ?_
  intro m
  have h := spatial_deriv_abs_le hy hθ0 hθ1 m
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact h

private lemma summable_spatial_exp_bound {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℤ => Real.exp (Real.pi / (4 * y)) *
      Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2)) := by
  have hc : -(Real.pi / (2 * y)) < 0 := by
    have : 0 < Real.pi / (2 * y) := div_pos Real.pi_pos (by linarith)
    linarith
  exact (summable_exp_neg_sq_int hc).mul_left (Real.exp (Real.pi / (4 * y)))

private lemma summable_pg1_spatial {y : ℝ} (hy : 0 < y) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Summable (fun m : ℤ => (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)) := by
  have hsqrt : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  refine Summable.of_norm_bounded
    ((summable_spatial_exp_bound hy).mul_left ((Real.sqrt y)⁻¹)) ?_
  intro m
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hsqrt), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (spatial_exp_bound hy hθ0 hθ1 m) (inv_nonneg.mpr hsqrt.le)

private lemma summable_pg1_zero {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℤ => (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (m : ℝ) ^ 2 / y)) := by
  have hc : -Real.pi / y < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hy
  have hbase : Summable (fun m : ℤ => Real.exp ((-Real.pi / y) * (m : ℝ) ^ 2)) :=
    summable_exp_neg_sq_int hc
  have hconst : Summable (fun m : ℤ => (Real.sqrt y)⁻¹ * Real.exp ((-Real.pi / y) * (m : ℝ) ^ 2)) :=
    hbase.mul_left ((Real.sqrt y)⁻¹)
  have hEq : (fun m : ℤ => (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (m : ℝ) ^ 2 / y)) =
      fun m : ℤ => (Real.sqrt y)⁻¹ * Real.exp ((-Real.pi / y) * (m : ℝ) ^ 2) := by
    funext m
    congr 1
    congr 1
    ring
  rw [hEq]
  exact hconst

private lemma summable_fourier_deriv {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    Summable (fun n : ℤ => -(2 * Real.pi * (n : ℝ)) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
      Real.sin (2 * Real.pi * (n : ℝ) * θ)) := by
  have hc : -Real.pi * y < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hy
  have hbase : Summable (fun n : ℤ =>
      (2 * Real.pi) * (|(n : ℝ)| * Real.exp ((-Real.pi * y) * (n : ℝ) ^ 2))) :=
    (summable_abs_mul_exp_neg_sq hc).mul_left (2 * Real.pi)
  refine Summable.of_norm_bounded hbase ?_
  intro n
  rw [Real.norm_eq_abs]
  have hexp_pos : 0 < Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := Real.exp_pos _
  calc
    |(-(2 * Real.pi * (n : ℝ))) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.sin (2 * Real.pi * (n : ℝ) * θ)|
        = (2 * Real.pi) * |(n : ℝ)| * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
            |Real.sin (2 * Real.pi * (n : ℝ) * θ)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hexp_pos,
            abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ (2 * Real.pi) * |(n : ℝ)| * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) * 1 := by
          exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = (2 * Real.pi) * (|(n : ℝ)| * Real.exp ((-Real.pi * y) * (n : ℝ) ^ 2)) := by ring

private lemma abs_sin_nat_mul_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < Real.pi) (k : ℕ) :
    |Real.sin (((k + 1 : ℕ) : ℝ) * u)| ≤ ((k + 1 : ℕ) : ℝ) * Real.sin u := by
  induction k with
  | zero =>
      have h1 : (((0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h1, one_mul, one_mul, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu0 hu1)]
  | succ k ih =>
      have hsinu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hu1
      have harg : ((((k + 1) + 1 : ℕ) : ℝ)) * u = ((k + 1 : ℕ) : ℝ) * u + u := by
        push_cast
        ring
      rw [harg, Real.sin_add]
      calc
        |Real.sin (((k + 1 : ℕ) : ℝ) * u) * Real.cos u +
            Real.cos (((k + 1 : ℕ) : ℝ) * u) * Real.sin u|
            ≤ |Real.sin (((k + 1 : ℕ) : ℝ) * u) * Real.cos u| +
                |Real.cos (((k + 1 : ℕ) : ℝ) * u) * Real.sin u| := abs_add_le _ _
        _ = |Real.sin (((k + 1 : ℕ) : ℝ) * u)| * |Real.cos u| +
                |Real.cos (((k + 1 : ℕ) : ℝ) * u)| * |Real.sin u| := by rw [abs_mul, abs_mul]
        _ ≤ (((k + 1 : ℕ) : ℝ) * Real.sin u) * 1 + 1 * |Real.sin u| := by
              have h1 : |Real.sin (((k + 1 : ℕ) : ℝ) * u)| * |Real.cos u| ≤
                  (((k + 1 : ℕ) : ℝ) * Real.sin u) * 1 :=
                mul_le_mul ih (Real.abs_cos_le_one _) (abs_nonneg _)
                  (mul_nonneg (by positivity) hsinu.le)
              have h2 : |Real.cos (((k + 1 : ℕ) : ℝ) * u)| * |Real.sin u| ≤ 1 * |Real.sin u| :=
                mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
              exact add_le_add h1 h2
        _ = (((k + 1 + 1 : ℕ) : ℝ)) * Real.sin u := by
              rw [abs_of_pos hsinu]
              push_cast
              ring

private lemma deriv_pg1_nonpos_fourier {y : ℝ} (hy : (1 / 5 : ℝ) ≤ y) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    deriv (pg1 y) θ ≤ 0 := by
  have hy0 : 0 < y := by linarith
  rw [(hasDerivAt_pg1_fourier hy0 θ).deriv]
  let f : ℤ → ℝ := fun n =>
    -(2 * Real.pi * (n : ℝ)) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
      Real.sin (2 * Real.pi * (n : ℝ) * θ)
  change (∑' n : ℤ, f n) ≤ 0
  have hf_summ : Summable f := summable_fourier_deriv hy0 θ
  have hnat := (summable_int_iff_summable_nat_and_neg.mp hf_summ).1
  have hneg := (summable_int_iff_summable_nat_and_neg.mp hf_summ).2
  have hf1 : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    hnat.comp_injective (i := Nat.succ) Nat.succ_injective
  have hf2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
    have hcomp : Summable (fun n : ℕ => f (-(((n + 1 : ℕ) : ℤ)))) :=
      hneg.comp_injective (i := Nat.succ) Nat.succ_injective
    have hfun : (fun n : ℕ => f (-(((n + 1 : ℕ) : ℤ)))) =
        fun n : ℕ => f (-((n : ℤ) + 1)) := by
      funext n
      simp
    rwa [hfun] at hcomp
  have hsymm : ∀ n : ℕ, f (-((n : ℤ) + 1)) = f ((n : ℤ) + 1) := by
    intro n
    dsimp [f]
    simp only [Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast]
    rw [neg_sq]
    have harg : 2 * Real.pi * -((n : ℝ) + 1) * θ = -(2 * Real.pi * ((n : ℝ) + 1) * θ) := by ring
    rw [harg, Real.sin_neg]
    ring
  have htsum_eq := tsum_of_add_one_of_neg_add_one (f := f) hf1 hf2
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  have hneg_eq : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f ((n : ℤ) + 1) :=
    tsum_congr hsymm
  rw [hf0, hneg_eq] at htsum_eq
  have hD_eq : (∑' n : ℤ, f n) = 2 * ∑' n : ℕ, f ((n : ℤ) + 1) := by
    rw [htsum_eq]
    ring
  let A : ℕ → ℝ := fun n =>
    ((n : ℝ) + 1) * Real.exp (-Real.pi * y * ((n : ℝ) + 1) ^ 2) *
      Real.sin (2 * Real.pi * ((n : ℝ) + 1) * θ)
  have hf_eq_A : ∀ n : ℕ, f ((n : ℤ) + 1) = -(2 * Real.pi) * A n := by
    intro n
    dsimp [f, A]
    push_cast
    ring
  have hA_summ : Summable A := by
    have h := hf1.mul_left (-(2 * Real.pi)⁻¹)
    have hEq : (fun n : ℕ => -(2 * Real.pi)⁻¹ * f ((n : ℤ) + 1)) = A := by
      funext n
      rw [hf_eq_A n]
      field_simp [Real.pi_ne_zero]
    rwa [hEq] at h
  let u : ℝ := 2 * Real.pi * θ
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu1 : u < Real.pi := by dsimp [u]; nlinarith [Real.pi_pos, hθ1]
  have hsinu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hu1
  have hA0 : A 0 = Real.exp (-Real.pi * y) * Real.sin u := by
    dsimp [A, u]
    norm_num
  have hA_succ : ∀ n : ℕ, A (n + 1) =
      ((n : ℝ) + 2) * Real.exp (-Real.pi * y * ((n : ℝ) + 2) ^ 2) *
        Real.sin (((n : ℝ) + 2) * u) := by
    intro n
    dsimp [A]
    push_cast
    have h1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    have h2 : 2 * Real.pi * ((n : ℝ) + 2) * θ = ((n : ℝ) + 2) * u := by
      dsimp [u]; ring
    rw [h1, h2]
  have hA_abs : ∀ n : ℕ, |A (n + 1)| ≤
      Real.exp (-Real.pi * y) * fourierTailTerm y n * Real.sin u := by
    intro n
    have hnonneg : 0 ≤ ((n : ℝ) + 2) * Real.exp (-Real.pi * y * ((n : ℝ) + 2) ^ 2) := by
      positivity
    have hsin := abs_sin_nat_mul_le hu0 hu1 (n + 1)
    have hcast : (((n + 1 : ℕ) + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hsin
    calc
      |A (n + 1)| = ((n : ℝ) + 2) * Real.exp (-Real.pi * y * ((n : ℝ) + 2) ^ 2) *
          |Real.sin (((n : ℝ) + 2) * u)| := by
            rw [hA_succ n, abs_mul, abs_of_nonneg hnonneg]
      _ ≤ ((n : ℝ) + 2) * Real.exp (-Real.pi * y * ((n : ℝ) + 2) ^ 2) *
          (((n : ℝ) + 2) * Real.sin u) :=
            mul_le_mul_of_nonneg_left hsin hnonneg
      _ = Real.exp (-Real.pi * y) * fourierTailTerm y n * Real.sin u := by
            dsimp [fourierTailTerm]
            have hexp : Real.exp (-Real.pi * y * ((n : ℝ) + 2) ^ 2) =
                Real.exp (-Real.pi * y) *
                  Real.exp (-Real.pi * y * (((n : ℝ) + 2) ^ 2 - 1)) := by
              rw [← Real.exp_add]
              congr 1
              ring
            rw [hexp]
            ring
  have hA_tail_summ : Summable (fun n : ℕ =>
      Real.exp (-Real.pi * y) * fourierTailTerm y n * Real.sin u) := by
    have h := (summable_fourierTailTerm hy).mul_left (Real.exp (-Real.pi * y) * Real.sin u)
    have hEq : (fun n : ℕ => (Real.exp (-Real.pi * y) * Real.sin u) * fourierTailTerm y n) =
        fun n : ℕ => Real.exp (-Real.pi * y) * fourierTailTerm y n * Real.sin u := by
      funext n
      ring
    rwa [hEq] at h
  have hA1_summ : Summable (fun n : ℕ => A (n + 1)) :=
    hA_summ.comp_injective (i := Nat.succ) Nat.succ_injective
  have hA_split : (∑' n : ℕ, A n) = A 0 + ∑' n : ℕ, A (n + 1) := by
    have h := Summable.sum_add_tsum_nat_add (f := A) (k := 1) hA_summ
    simpa using h.symm
  have hsum_abs_le : (∑' n : ℕ, |A (n + 1)|) ≤ Real.exp (-Real.pi * y) * Real.sin u := by
    have hsum_abs : Summable (fun n : ℕ => |A (n + 1)|) := hA1_summ.abs
    have hle_abs := Summable.tsum_le_tsum hA_abs hsum_abs hA_tail_summ
    have htail_tsum : (∑' n : ℕ, Real.exp (-Real.pi * y) * fourierTailTerm y n * Real.sin u) =
        Real.exp (-Real.pi * y) * Real.sin u * (∑' n : ℕ, fourierTailTerm y n) := by
      have hEq : (fun n : ℕ => Real.exp (-Real.pi * y) * fourierTailTerm y n * Real.sin u) =
          fun n : ℕ => (Real.exp (-Real.pi * y) * Real.sin u) * fourierTailTerm y n := by
        funext n
        ring
      rw [hEq, tsum_mul_left]
    have htail_le : Real.exp (-Real.pi * y) * Real.sin u * (∑' n : ℕ, fourierTailTerm y n) ≤
        Real.exp (-Real.pi * y) * Real.sin u * 1 := by
      apply mul_le_mul_of_nonneg_left (fourierTail_bound hy)
      exact mul_nonneg (Real.exp_pos _).le hsinu.le
    calc
      (∑' n : ℕ, |A (n + 1)|)
          ≤ ∑' n : ℕ, Real.exp (-Real.pi * y) * fourierTailTerm y n * Real.sin u := hle_abs
      _ = Real.exp (-Real.pi * y) * Real.sin u * (∑' n : ℕ, fourierTailTerm y n) := htail_tsum
      _ ≤ Real.exp (-Real.pi * y) * Real.sin u * 1 := htail_le
      _ = Real.exp (-Real.pi * y) * Real.sin u := by ring
  have hA1_lower : -(Real.exp (-Real.pi * y) * Real.sin u) ≤ ∑' n : ℕ, A (n + 1) := by
    have hsum_abs : Summable (fun n : ℕ => |A (n + 1)|) := hA1_summ.abs
    have hneg_summ : Summable (fun n : ℕ => -|A (n + 1)|) := hsum_abs.neg
    have hterm : ∀ n : ℕ, -|A (n + 1)| ≤ A (n + 1) := fun n => neg_abs_le _
    have hle := Summable.tsum_le_tsum hterm hneg_summ hA1_summ
    have htsum_neg : (∑' n : ℕ, -|A (n + 1)|) = -(∑' n : ℕ, |A (n + 1)|) := by
      rw [tsum_neg]
    rw [htsum_neg] at hle
    linarith
  have hS_nonneg : 0 ≤ ∑' n : ℕ, A n := by
    rw [hA_split]
    linarith
  have hsum_f : (∑' n : ℤ, f n) = -(4 * Real.pi) * ∑' n : ℕ, A n := by
    rw [hD_eq]
    have htsum_A : (∑' n : ℕ, f ((n : ℤ) + 1)) = -(2 * Real.pi) * ∑' n : ℕ, A n := by
      have hEq : (fun n : ℕ => f ((n : ℤ) + 1)) = fun n : ℕ => -(2 * Real.pi) * A n :=
        funext hf_eq_A
      rw [hEq, tsum_mul_left]
    rw [htsum_A]
    ring
  rw [hsum_f]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hS_nonneg

private lemma hasDerivAt_G (y u : ℝ) :
    HasDerivAt (fun u : ℝ => u * Real.exp (-Real.pi * u ^ 2 / y))
      ((1 - 2 * Real.pi * u ^ 2 / y) * Real.exp (-Real.pi * u ^ 2 / y)) u := by
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have harg : HasDerivAt (fun u : ℝ => -Real.pi * u ^ 2 / y)
      (-Real.pi * (2 * u) / y) u := by
    simpa using ((hsq.const_mul (-Real.pi)).div_const y)
  have hexp := harg.exp
  have hmul := (hasDerivAt_id u).mul hexp
  have hder_eq : (1 * Real.exp (-Real.pi * u ^ 2 / y) +
      u * (Real.exp (-Real.pi * u ^ 2 / y) * (-Real.pi * (2 * u) / y))) =
      (1 - 2 * Real.pi * u ^ 2 / y) * Real.exp (-Real.pi * u ^ 2 / y) := by
    ring
  rw [← hder_eq]
  exact hmul

private lemma G_antitone {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5) :
    AntitoneOn (fun u : ℝ => u * Real.exp (-Real.pi * u ^ 2 / y)) (Set.Ici (1 / 5)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact (continuous_id.mul (Real.continuous_exp.comp (by continuity))).continuousOn
  · intro u hu
    rw [interior_Ici] at hu
    exact (hasDerivAt_G y u).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    rw [(hasDerivAt_G y u).deriv]
    have hu_ge : (1 / 5 : ℝ) < u := hu
    have hyinv : (5 : ℝ) < y⁻¹ := by
      have h := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 5) hy0).mpr hy1
      norm_num at h
      exact h
    have hu2 : (1 / 25 : ℝ) < u ^ 2 := by nlinarith
    have hdiv : (1 / 5 : ℝ) < u ^ 2 / y := by
      rw [div_eq_mul_inv]
      have h1 : (1 / 25 : ℝ) * 5 < u ^ 2 * 5 :=
        mul_lt_mul_of_pos_right hu2 (by norm_num)
      have h2 : u ^ 2 * 5 < u ^ 2 * y⁻¹ :=
        mul_lt_mul_of_pos_left hyinv (by positivity)
      calc (1 / 5 : ℝ) = (1 / 25 : ℝ) * 5 := by norm_num
        _ < u ^ 2 * 5 := h1
        _ < u ^ 2 * y⁻¹ := h2
    have harg : (1 : ℝ) < 2 * Real.pi * u ^ 2 / y := by
      have h1 : 2 * Real.pi * u ^ 2 / y = 2 * Real.pi * (u ^ 2 / y) := by
        field_simp [hy0.ne']
      rw [h1]
      have h2 : (3 : ℝ) * (1 / 5) < Real.pi * (1 / 5) :=
        mul_lt_mul_of_pos_right Real.pi_gt_three (by norm_num)
      have h3 : Real.pi * (1 / 5) < Real.pi * (u ^ 2 / y) :=
        mul_lt_mul_of_pos_left hdiv Real.pi_pos
      nlinarith [h2, h3]
    have hexp_pos : 0 < Real.exp (-Real.pi * u ^ 2 / y) := Real.exp_pos _
    have : 1 - 2 * Real.pi * u ^ 2 / y ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg this hexp_pos.le

private lemma deriv_pg1_nonpos_spatial_large_theta {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hθ_ge : (1 / 5 : ℝ) ≤ θ) :
    deriv (pg1 y) θ ≤ 0 := by
  have hG_anti := G_antitone hy0 hy1
  let H : ℤ → ℝ := fun m =>
    (θ + (m : ℝ)) * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)
  have hH_summ : Summable H := summable_spatial_H hy0 hθ0 hθ1
  have hnat := (summable_int_iff_summable_nat_and_neg.mp hH_summ).1
  have hneg := (summable_int_iff_summable_nat_and_neg.mp hH_summ).2
  have hH_neg_summ : Summable (fun k : ℕ => H (-((k : ℤ) + 1))) := by
    have hcomp : Summable (fun k : ℕ => H (-(((k + 1 : ℕ) : ℤ)))) :=
      hneg.comp_injective (i := Nat.succ) Nat.succ_injective
    have hfun : (fun k : ℕ => H (-(((k + 1 : ℕ) : ℤ)))) =
        fun k : ℕ => H (-((k : ℤ) + 1)) := by
      funext k
      simp
    rwa [hfun] at hcomp
  have hsum_eq : (∑' m : ℤ, (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (θ + (m : ℝ)) / y) *
      Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y))) =
      -((Real.sqrt y)⁻¹ * (2 * Real.pi / y)) * ∑' m : ℤ, H m := by
    have hterm : ∀ m : ℤ, (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (θ + (m : ℝ)) / y) *
        Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)) =
        -((Real.sqrt y)⁻¹ * (2 * Real.pi / y)) * H m := by
      intro m
      dsimp [H]
      ring
    rw [tsum_congr hterm, tsum_mul_left]
  rw [(hasDerivAt_pg1_spatial hy0 hθ0 hθ1).deriv, hsum_eq]
  have htsum_eq := tsum_of_nat_of_neg_add_one (f := H) hnat hH_neg_summ
  have hpair : (∑' m : ℤ, H m) = ∑' k : ℕ, (H (k : ℤ) + H (-((k : ℤ) + 1))) := by
    rw [htsum_eq, ← hnat.tsum_add hH_neg_summ]
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ H (k : ℤ) + H (-((k : ℤ) + 1)) := by
    intro k
    have h1 : H (k : ℤ) = ((k : ℝ) + θ) * Real.exp (-Real.pi * ((k : ℝ) + θ) ^ 2 / y) := by
      dsimp [H]
      push_cast
      rw [show θ + (k : ℝ) = (k : ℝ) + θ by ring]
    have h2 : H (-((k : ℤ) + 1)) =
        -(((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) := by
      dsimp [H]
      push_cast
      have harg : θ + -((k : ℝ) + 1) = -((k : ℝ) + 1 - θ) := by ring
      rw [harg, neg_sq]
      ring
    rw [h1, h2]
    have hm1 : (1 / 5 : ℝ) ≤ (k : ℝ) + θ := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith
    have hm2 : (1 / 5 : ℝ) ≤ (k : ℝ) + 1 - θ := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith
    have hm3 : (k : ℝ) + θ ≤ (k : ℝ) + 1 - θ := by linarith
    have hle := hG_anti hm1 hm2 hm3
    dsimp at hle
    linarith
  have hsum_nonneg : 0 ≤ ∑' k : ℕ, (H (k : ℤ) + H (-((k : ℤ) + 1))) :=
    tsum_nonneg hterm_nonneg
  rw [hpair]
  have hc_nonneg : -((Real.sqrt y)⁻¹ * (2 * Real.pi / y)) ≤ 0 := by
    have hsqrt : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have hc : 0 < (Real.sqrt y)⁻¹ * (2 * Real.pi / y) := by positivity
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg hc_nonneg hsum_nonneg

private lemma spatial_pair_bound {y θ : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5)
    (hθ0 : 0 < θ) (hθ_le : θ ≤ 1 / 5) (k : ℕ) :
    (((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) -
      ((k : ℝ) + 1 + θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 + θ) ^ 2 / y)) ≤
    (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) *
      (Real.exp (-2 * (Real.pi / (5 * y)))) ^ (k + 1) := by
  let t : ℝ := Real.pi / (5 * y)
  let r : ℝ := Real.exp (-2 * t)
  have ht : (3 : ℝ) < Real.pi / (5 * y) := by
    have hyinv : (5 : ℝ) < y⁻¹ := by
      have h := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 5) hy0).mpr hy1
      norm_num at h
      exact h
    have h1 : Real.pi / (5 * y) = (Real.pi / 5) * y⁻¹ := by field_simp [hy0.ne']
    rw [h1]
    have hpi5 : (3 / 5 : ℝ) < Real.pi / 5 := by linarith [Real.pi_gt_three]
    nlinarith [hpi5, hyinv, Real.pi_pos]
  have ht3 : 3 < t := ht
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hr_le : r ≤ 1 / 64 := by
    have h6 : (64 : ℝ) ≤ Real.exp 6 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        norm_num at this ⊢
        linarith
      have hpow : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) h2 6
      have hexp6 : (Real.exp 1) ^ 6 = Real.exp 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hle : r ≤ Real.exp (-6) := by
      dsimp [r]
      exact Real.exp_le_exp.mpr (by linarith : -2 * t ≤ -6)
    have hinv : Real.exp (-6) = (Real.exp 6)⁻¹ := by rw [Real.exp_neg]
    rw [hinv] at hle
    calc r ≤ (Real.exp 6)⁻¹ := hle
      _ ≤ (64 : ℝ)⁻¹ := (inv_le_inv₀ (Real.exp_pos 6) (by norm_num)).mpr h6
      _ = 1 / 64 := by norm_num
  have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hm : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hθpos : 0 < θ := hθ0
  have hexp_neg4 : Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (by positivity))
  have hexp_neg4_pos : 0 ≤ Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y)) :=
    (Real.exp_pos _).le
  have hGdiff : (((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) -
      ((k : ℝ) + 1 + θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 + θ) ^ 2 / y)) ≤
      (((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) *
        (1 - Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y))) := by
    have hE : Real.exp (-Real.pi * ((k : ℝ) + 1 + θ) ^ 2 / y) =
        Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) *
          Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hy0.ne']
      ring
    rw [hE]
    have hle1 : ((k : ℝ) + 1 - θ) - ((k : ℝ) + 1 + θ) *
        Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y)) ≤
        ((k : ℝ) + 1 - θ) - ((k : ℝ) + 1 - θ) *
          Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y)) := by
      nlinarith [hexp_neg4_pos, hθpos]
    have hle2 := mul_le_mul_of_nonneg_left hle1
      (Real.exp_pos (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)).le
    calc
      ((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) -
          ((k : ℝ) + 1 + θ) * (Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) *
            Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y)))
          = Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) *
              (((k : ℝ) + 1 - θ) - ((k : ℝ) + 1 + θ) *
                Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y))) := by ring
      _ ≤ Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) *
              (((k : ℝ) + 1 - θ) - ((k : ℝ) + 1 - θ) *
                Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y))) := hle2
      _ = ((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) *
            (1 - Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y))) := by ring
  have h1 : 1 - Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y)) ≤
      4 * Real.pi * ((k : ℝ) + 1) * θ / y := by
    have := Real.add_one_le_exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y))
    linarith
  have hstep1 : (((k : ℝ) + 1 - θ) *
      Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) *
      (4 * Real.pi * ((k : ℝ) + 1) * θ / y) ≤
      (((k : ℝ) + 1) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) *
      (4 * Real.pi * ((k : ℝ) + 1) * θ / y) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hstep2 : (((k : ℝ) + 1) *
      Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) *
      (4 * Real.pi * ((k : ℝ) + 1) * θ / y) =
      θ * Real.exp (-Real.pi * θ ^ 2 / y) *
        ((4 * Real.pi * ((k : ℝ) + 1) ^ 2 / y) *
          Real.exp (-Real.pi * (((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2) / y)) := by
    have hEs : Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) =
        Real.exp (-Real.pi * θ ^ 2 / y) *
          Real.exp (-Real.pi * (((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2) / y) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hy0.ne']
      ring
    rw [hEs]
    ring
  have hge2 : ((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2 ≥ (3 / 5 : ℝ) * ((k : ℝ) + 1) ^ 2 := by
    have h5 : 5 * θ ≤ (k : ℝ) + 1 := by linarith
    have hdiff : ((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2 - (3 / 5 : ℝ) * ((k : ℝ) + 1) ^ 2 =
        (2 / 5 : ℝ) * (((k : ℝ) + 1) * (((k : ℝ) + 1) - 5 * θ)) := by ring
    have hmul : 0 ≤ (((k : ℝ) + 1) * (((k : ℝ) + 1) - 5 * θ)) := by
      apply mul_nonneg (by positivity)
      linarith
    nlinarith [hdiff, hmul]
  have hexp_ge : Real.exp (-Real.pi * (((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2) / y) ≤
      Real.exp (-(3 * Real.pi * ((k : ℝ) + 1) ^ 2 / (5 * y))) := by
    apply Real.exp_le_exp.mpr
    have hpiy : 0 < Real.pi / y := by positivity
    have hmul := mul_le_mul_of_nonneg_left hge2 hpiy.le
    have hEq1 : -Real.pi * (((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2) / y =
        -((Real.pi / y) * (((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2)) := by
      field_simp [hy0.ne']
    have hEq2 : -(3 * Real.pi * ((k : ℝ) + 1) ^ 2 / (5 * y)) =
        -((Real.pi / y) * ((3 / 5) * ((k : ℝ) + 1) ^ 2)) := by
      field_simp [hy0.ne']
    linarith
  have hcm : (4 * Real.pi * ((k : ℝ) + 1) ^ 2 / y) *
      Real.exp (-Real.pi * (((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2) / y) ≤
      20 * r ^ (k + 1) := by
    have hbound1 := mul_le_mul_of_nonneg_left hexp_ge
      (by positivity : 0 ≤ 4 * Real.pi * ((k : ℝ) + 1) ^ 2 / y)
    have hEq_t : 4 * Real.pi * ((k : ℝ) + 1) ^ 2 / y =
        20 * (((k : ℝ) + 1) ^ 2 * t) := by
      dsimp [t]; field_simp [hy0.ne']; ring
    have hEq_e : -(3 * Real.pi * ((k : ℝ) + 1) ^ 2 / (5 * y)) =
        -3 * (((k : ℝ) + 1) ^ 2 * t) := by
      dsimp [t]; field_simp [hy0.ne']
    have hbound2 : (4 * Real.pi * ((k : ℝ) + 1) ^ 2 / y) *
        Real.exp (-Real.pi * (((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2) / y) ≤
        20 * ((((k : ℝ) + 1) ^ 2 * t) * Real.exp (-3 * (((k : ℝ) + 1) ^ 2 * t))) := by
      calc (4 * Real.pi * ((k : ℝ) + 1) ^ 2 / y) *
            Real.exp (-Real.pi * (((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2) / y)
          ≤ (4 * Real.pi * ((k : ℝ) + 1) ^ 2 / y) *
            Real.exp (-(3 * Real.pi * ((k : ℝ) + 1) ^ 2 / (5 * y))) := hbound1
        _ = 20 * ((((k : ℝ) + 1) ^ 2 * t) *
            Real.exp (-3 * (((k : ℝ) + 1) ^ 2 * t))) := by
              rw [hEq_t, hEq_e]; ring
    have hgeom_bound : (((k : ℝ) + 1) ^ 2 * t) *
        Real.exp (-(((k : ℝ) + 1) ^ 2 * t)) ≤ 1 := by
      have hexp_le1 : (((k : ℝ) + 1) ^ 2 * t) ≤
          Real.exp (((k : ℝ) + 1) ^ 2 * t) := by
        have := Real.add_one_le_exp (((k : ℝ) + 1) ^ 2 * t)
        linarith
      have hposE := Real.exp_pos (((k : ℝ) + 1) ^ 2 * t)
      have hmul_eq : (((k : ℝ) + 1) ^ 2 * t) *
          Real.exp (-(((k : ℝ) + 1) ^ 2 * t)) =
          (((k : ℝ) + 1) ^ 2 * t) / Real.exp (((k : ℝ) + 1) ^ 2 * t) := by
        rw [Real.exp_neg, div_eq_mul_inv]
      rw [hmul_eq, div_le_one hposE]
      exact hexp_le1
    have hle_m : -2 * (((k : ℝ) + 1) ^ 2 * t) ≤ -2 * (((k : ℝ) + 1) * t) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [ht3]
    have hexp_m : Real.exp (-2 * (((k : ℝ) + 1) ^ 2 * t)) ≤
        Real.exp (-2 * (((k : ℝ) + 1) * t)) := Real.exp_le_exp.mpr hle_m
    have hrt : Real.exp (-2 * (((k : ℝ) + 1) * t)) = r ^ (k + 1) := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc
      (4 * Real.pi * ((k : ℝ) + 1) ^ 2 / y) *
          Real.exp (-Real.pi * (((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2) / y)
          ≤ 20 * ((((k : ℝ) + 1) ^ 2 * t) *
              Real.exp (-3 * (((k : ℝ) + 1) ^ 2 * t))) := hbound2
      _ = 20 * (((((k : ℝ) + 1) ^ 2 * t) *
            Real.exp (-(((k : ℝ) + 1) ^ 2 * t))) *
            Real.exp (-2 * (((k : ℝ) + 1) ^ 2 * t))) := by
              rw [show -3 * (((k : ℝ) + 1) ^ 2 * t) =
                -(((k : ℝ) + 1) ^ 2 * t) + -2 * (((k : ℝ) + 1) ^ 2 * t) by ring,
                Real.exp_add]
              ring
      _ ≤ 20 * ((1 : ℝ) * Real.exp (-2 * (((k : ℝ) + 1) * t))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul hgeom_bound hexp_m (Real.exp_pos _).le (by norm_num)
      _ = 20 * r ^ (k + 1) := by rw [hrt]; ring
  calc
    (((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y) -
        ((k : ℝ) + 1 + θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 + θ) ^ 2 / y))
        ≤ (((k : ℝ) + 1 - θ) *
            Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) *
            (1 - Real.exp (-(4 * Real.pi * ((k : ℝ) + 1) * θ / y))) := hGdiff
    _ ≤ (((k : ℝ) + 1 - θ) *
            Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) *
            (4 * Real.pi * ((k : ℝ) + 1) * θ / y) := by
              apply mul_le_mul_of_nonneg_left h1
              apply mul_nonneg _ (Real.exp_pos _).le
              have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
              linarith
    _ ≤ (((k : ℝ) + 1) *
            Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) *
            (4 * Real.pi * ((k : ℝ) + 1) * θ / y) := hstep1
    _ = θ * Real.exp (-Real.pi * θ ^ 2 / y) *
            ((4 * Real.pi * ((k : ℝ) + 1) ^ 2 / y) *
              Real.exp (-Real.pi * (((k : ℝ) + 1 - θ) ^ 2 - θ ^ 2) / y)) := hstep2
    _ ≤ θ * Real.exp (-Real.pi * θ ^ 2 / y) * (20 * r ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hcm (by positivity)
    _ = (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) *
          (Real.exp (-2 * (Real.pi / (5 * y)))) ^ (k + 1) := by
          dsimp [r, t]; ring

private lemma deriv_pg1_nonpos_spatial_small_theta {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hθ_le : θ ≤ 1 / 5) :
    deriv (pg1 y) θ ≤ 0 := by
  have hG_anti := G_antitone hy0 hy1
  let H : ℤ → ℝ := fun m =>
    (θ + (m : ℝ)) * Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)
  have hH_summ : Summable H := summable_spatial_H hy0 hθ0 hθ1
  have hnat := (summable_int_iff_summable_nat_and_neg.mp hH_summ).1
  have hneg := (summable_int_iff_summable_nat_and_neg.mp hH_summ).2
  have hH_neg_summ : Summable (fun k : ℕ => H (-((k : ℤ) + 1))) := by
    have hcomp : Summable (fun k : ℕ => H (-(((k + 1 : ℕ) : ℤ)))) :=
      hneg.comp_injective (i := Nat.succ) Nat.succ_injective
    have hfun : (fun k : ℕ => H (-(((k + 1 : ℕ) : ℤ)))) =
        fun k : ℕ => H (-((k : ℤ) + 1)) := by
      funext k
      simp
    rwa [hfun] at hcomp
  have hH1_summ : Summable (fun k : ℕ => H ((k : ℤ) + 1)) :=
    hnat.comp_injective (i := Nat.succ) Nat.succ_injective
  have hsum_eq : (∑' m : ℤ, (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (θ + (m : ℝ)) / y) *
      Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y))) =
      -((Real.sqrt y)⁻¹ * (2 * Real.pi / y)) * ∑' m : ℤ, H m := by
    have hterm : ∀ m : ℤ, (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (θ + (m : ℝ)) / y) *
        Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y)) =
        -((Real.sqrt y)⁻¹ * (2 * Real.pi / y)) * H m := by
      intro m
      dsimp [H]
      ring
    rw [tsum_congr hterm, tsum_mul_left]
  rw [(hasDerivAt_pg1_spatial hy0 hθ0 hθ1).deriv, hsum_eq]
  have htsum_eq := tsum_of_add_one_of_neg_add_one (f := H) hH1_summ hH_neg_summ
  let S : ℕ → ℝ := fun k =>
    (((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * (((k : ℝ) + 1 - θ)) ^ 2 / y)) -
    (((k : ℝ) + 1 + θ) * Real.exp (-Real.pi * (((k : ℝ) + 1 + θ)) ^ 2 / y))
  have hpair_eq : ∀ k : ℕ, H ((k : ℤ) + 1) + H (-((k : ℤ) + 1)) = -(S k) := by
    intro k
    have h1 : H ((k : ℤ) + 1) =
        ((k : ℝ) + 1 + θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 + θ) ^ 2 / y) := by
      dsimp [H]
      push_cast
      congr 1
      · ring
      · congr 1
        ring
    have h2 : H (-((k : ℤ) + 1)) =
        -(((k : ℝ) + 1 - θ) * Real.exp (-Real.pi * ((k : ℝ) + 1 - θ) ^ 2 / y)) := by
      dsimp [H]
      push_cast
      have harg : θ + -((k : ℝ) + 1) = -((k : ℝ) + 1 - θ) := by ring
      rw [harg, neg_sq]
      ring
    rw [h1, h2]
    dsimp [S]
    ring
  have hH0 : H 0 = θ * Real.exp (-Real.pi * θ ^ 2 / y) := by
    dsimp [H]
    norm_num
  have htsum_H : (∑' m : ℤ, H m) =
      θ * Real.exp (-Real.pi * θ ^ 2 / y) - ∑' k : ℕ, S k := by
    rw [htsum_eq, hH0]
    have hadd : (∑' k : ℕ, H ((k : ℤ) + 1)) + (∑' k : ℕ, H (-((k : ℤ) + 1))) =
        ∑' k : ℕ, (H ((k : ℤ) + 1) + H (-((k : ℤ) + 1))) :=
      (Summable.tsum_add hH1_summ hH_neg_summ).symm
    have hsum1 : (∑' k : ℕ, (H ((k : ℤ) + 1) + H (-((k : ℤ) + 1)))) =
        ∑' k : ℕ, -(S k) := tsum_congr hpair_eq
    have hcombined : (∑' k : ℕ, H ((k : ℤ) + 1)) + (∑' k : ℕ, H (-((k : ℤ) + 1))) =
        -(∑' k : ℕ, S k) := by
      rw [hadd, hsum1, tsum_neg]
    calc
      (∑' k : ℕ, H ((k : ℤ) + 1)) + θ * Real.exp (-Real.pi * θ ^ 2 / y) +
          (∑' k : ℕ, H (-((k : ℤ) + 1)))
          = ((∑' k : ℕ, H ((k : ℤ) + 1)) + (∑' k : ℕ, H (-((k : ℤ) + 1)))) +
              θ * Real.exp (-Real.pi * θ ^ 2 / y) := by ring
      _ = -(∑' k : ℕ, S k) + θ * Real.exp (-Real.pi * θ ^ 2 / y) := by rw [hcombined]
      _ = θ * Real.exp (-Real.pi * θ ^ 2 / y) - ∑' k : ℕ, S k := by ring
  have hθ_lt5 : (5 : ℝ) * θ ≤ 1 := by linarith
  have hS_le : ∀ k : ℕ, S k ≤
      (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) *
        (Real.exp (-2 * (Real.pi / (5 * y)))) ^ (k + 1) := by
    intro k
    simpa [S] using spatial_pair_bound hy0 hy1 hθ0 hθ_le k
  have hS_nonneg : ∀ k : ℕ, 0 ≤ S k := by
    intro k
    have hm1 : (1 / 5 : ℝ) ≤ (k : ℝ) + 1 - θ := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith
    have hm2 : (1 / 5 : ℝ) ≤ (k : ℝ) + 1 + θ := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith
    have hm3 : (k : ℝ) + 1 - θ ≤ (k : ℝ) + 1 + θ := by linarith
    have hle := hG_anti hm1 hm2 hm3
    dsimp [S]
    dsimp at hle
    linarith
  let r : ℝ := Real.exp (-2 * (Real.pi / (5 * y)))
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    have hpos : 0 < Real.pi / (5 * y) := by positivity
    exact Real.exp_lt_exp.mpr (by linarith)
  have hr_le : r ≤ 1 / 64 := by
    have ht : (3 : ℝ) < Real.pi / (5 * y) := by
      have hyinv : (5 : ℝ) < y⁻¹ := by
        have h := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 5) hy0).mpr hy1
        norm_num at h
        exact h
      have h1 : Real.pi / (5 * y) = (Real.pi / 5) * y⁻¹ := by field_simp [hy0.ne']
      rw [h1]
      have hpi5 : (3 / 5 : ℝ) < Real.pi / 5 := by linarith [Real.pi_gt_three]
      nlinarith [hpi5, hyinv, Real.pi_pos]
    have h6 : (64 : ℝ) ≤ Real.exp 6 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        norm_num at this ⊢
        linarith
      have hpow : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) h2 6
      have hexp6 : (Real.exp 1) ^ 6 = Real.exp 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hle : r ≤ Real.exp (-6) := by
      dsimp [r]
      exact Real.exp_le_exp.mpr (by linarith : -2 * (Real.pi / (5 * y)) ≤ -6)
    have hinv : Real.exp (-6) = (Real.exp 6)⁻¹ := by rw [Real.exp_neg]
    rw [hinv] at hle
    calc r ≤ (Real.exp 6)⁻¹ := hle
      _ ≤ (64 : ℝ)⁻¹ := (inv_le_inv₀ (Real.exp_pos 6) (by norm_num)).mpr h6
      _ = 1 / 64 := by norm_num
  have hB_summ : Summable (fun k : ℕ =>
      (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) * r ^ (k + 1)) := by
    have hg : Summable (fun k : ℕ => r ^ (k + 1)) := by
      have h := (summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left r
      have hEq : (fun k : ℕ => r * r ^ k) = fun k : ℕ => r ^ (k + 1) := by
        funext k
        rw [pow_succ']
      rwa [hEq] at h
    exact hg.mul_left _
  have hS_summ : Summable S :=
    Summable.of_nonneg_of_le (f := fun k : ℕ =>
      (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) * r ^ (k + 1))
      hS_nonneg (fun k => by simpa [r] using hS_le k) hB_summ
  have hS_bound : (∑' k : ℕ, S k) ≤ θ * Real.exp (-Real.pi * θ ^ 2 / y) := by
    have hS_le' : ∀ k : ℕ, S k ≤
        (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) * r ^ (k + 1) := by
      intro k
      simpa [r] using hS_le k
    have hle := Summable.tsum_le_tsum hS_le' hS_summ hB_summ
    have hsum_B : (∑' k : ℕ, (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) * r ^ (k + 1)) =
        θ * Real.exp (-Real.pi * θ ^ 2 / y) * (20 * (r * (1 - r)⁻¹)) := by
      have hsum_r : (∑' k : ℕ, r ^ (k + 1)) = r * (1 - r)⁻¹ := by
        have h_eq : (fun k : ℕ => r ^ (k + 1)) = fun k : ℕ => r * r ^ k := by
          funext k
          rw [pow_succ']
        rw [h_eq, tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt1]
      rw [tsum_mul_left, hsum_r]
      ring
    have h20 : 20 * (r * (1 - r)⁻¹) ≤ 1 := by
      have h1mr : (63 / 64 : ℝ) ≤ 1 - r := by linarith
      have h1mr_pos : (0 : ℝ) < 63 / 64 := by norm_num
      have hinv : (1 - r)⁻¹ ≤ 64 / 63 := by
        have h := inv_anti₀ h1mr_pos h1mr
        norm_num at h
        exact h
      have hr_inv_nn : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
      have hratio : r * (1 - r)⁻¹ ≤ 1 / 63 := by
        calc r * (1 - r)⁻¹ ≤ (1 / 64) * (64 / 63) :=
              mul_le_mul hr_le hinv hr_inv_nn (by norm_num)
          _ = 1 / 63 := by norm_num
      nlinarith [hratio]
    calc
      (∑' k : ℕ, S k)
          ≤ ∑' k : ℕ, (θ * Real.exp (-Real.pi * θ ^ 2 / y) * 20) * r ^ (k + 1) := hle
      _ = θ * Real.exp (-Real.pi * θ ^ 2 / y) * (20 * (r * (1 - r)⁻¹)) := hsum_B
      _ ≤ θ * Real.exp (-Real.pi * θ ^ 2 / y) * 1 := by
            apply mul_le_mul_of_nonneg_left h20
            positivity
      _ = θ * Real.exp (-Real.pi * θ ^ 2 / y) := by ring
  have hsum_H_nonneg : 0 ≤ ∑' m : ℤ, H m := by
    rw [htsum_H]
    linarith
  have hc_nonneg : -((Real.sqrt y)⁻¹ * (2 * Real.pi / y)) ≤ 0 := by
    have hsqrt : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have hc : 0 < (Real.sqrt y)⁻¹ * (2 * Real.pi / y) := by positivity
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg hc_nonneg hsum_H_nonneg

private lemma deriv_pg1_nonpos_spatial {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 5)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    deriv (pg1 y) θ ≤ 0 := by
  by_cases hθ_ge : (1 / 5 : ℝ) ≤ θ
  · exact deriv_pg1_nonpos_spatial_large_theta hy0 hy1 hθ0 hθ1 hθ_ge
  · exact deriv_pg1_nonpos_spatial_small_theta hy0 hy1 hθ0 hθ1 (le_of_not_ge hθ_ge)

theorem periodicGaussian1D_antitone_Icc {y : ℝ} (hy : 0 < y) :
    AntitoneOn (fun θ : ℝ => ∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + m) ^ 2 / y))
      (Set.Icc 0 (1 / 2)) := by
  by_cases hy_ge : (1 / 5 : ℝ) ≤ y
  · let g : ℝ → ℝ := fun θ =>
      ∑' n : ℤ, -(2 * Real.pi * (n : ℝ)) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.sin (2 * Real.pi * (n : ℝ) * θ)
    apply antitoneOn_Icc_of_hasDerivAt_nonpos (a := 0) (b := 1 / 2) (g := g)
      (continuous_pg1 hy).continuousOn
    · intro θ _
      exact hasDerivAt_pg1_fourier hy θ
    · intro θ hθ
      have h := deriv_pg1_nonpos_fourier hy_ge hθ.1 hθ.2
      rw [(hasDerivAt_pg1_fourier hy θ).deriv] at h
      simpa [g] using h
  · have hy_lt : y < 1 / 5 := lt_of_not_ge hy_ge
    let g : ℝ → ℝ := fun θ =>
      ∑' m : ℤ, (Real.sqrt y)⁻¹ * (-(2 * Real.pi * (θ + (m : ℝ)) / y) *
        Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y))
    apply antitoneOn_Icc_of_hasDerivAt_nonpos (a := 0) (b := 1 / 2) (g := g)
      (continuous_pg1 hy).continuousOn
    · intro θ hθ
      exact hasDerivAt_pg1_spatial hy hθ.1 hθ.2
    · intro θ hθ
      have h := deriv_pg1_nonpos_spatial hy hy_lt hθ.1 hθ.2
      rw [(hasDerivAt_pg1_spatial hy hθ.1 hθ.2).deriv] at h
      simpa [g] using h

/-! ## Bathtub rearrangement for weighted `L^p` integrals -/

private lemma intervalIntegrable_abs_rpow_of_nonneg {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume 0 a := by
  have hpow : IntervalIntegrable (fun x : ℝ => x ^ s) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hs
  refine hpow.congr_uIoo ?_
  intro x hx
  have hxpos : 0 < x := by
    have h := hx.1
    rwa [min_eq_left ha] at h
  change x ^ s = |x| ^ s
  rw [abs_of_pos hxpos]

private lemma intervalIntegrable_abs_rpow_neg {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume (-a) 0 := by
  have h0a := intervalIntegrable_abs_rpow_of_nonneg (s := s) (a := a) hs ha
  have href : IntervalIntegrable (fun x : ℝ => |x| ^ s) volume 0 (-a) := by
    have h := (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => |x| ^ s)
      (a := 0) (b := a)).mp h0a
    simpa using h
  exact IntervalIntegrable.symm_iff.mp href

private lemma intervalIntegrable_abs_rpow_symm {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume (-a) a := by
  exact (intervalIntegrable_abs_rpow_neg hs ha).trans
    (intervalIntegrable_abs_rpow_of_nonneg hs ha)

private lemma measurable_sawtooth (ξ : ℝ) : Measurable (sawtooth ξ) := by
  unfold sawtooth
  measurability

private lemma ofReal_eq_lintegral_indicator_Ioc (x : ℝ) :
    ENNReal.ofReal x =
      ∫⁻ u : ℝ, (Set.Ioc (0 : ℝ) x).indicator (fun _ => (1 : ENNReal)) u := by
  change ENNReal.ofReal x = ∫⁻ u : ℝ, (Set.Ioc (0 : ℝ) x).indicator (1 : ℝ → ENNReal) u
  rw [MeasureTheory.lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc]
  simp

private lemma measurableSet_prod_Ioc {G : ℝ → ℝ} (hG : Measurable G) :
    MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (G q.1)} := by
  have h1 : MeasurableSet {q : ℝ × ℝ | (0 : ℝ) < q.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h2 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ G q.1} :=
    measurableSet_le measurable_snd (hG.comp measurable_fst)
  convert h1.inter h2 using 1
  ext q
  simp [Set.mem_Ioc]

private lemma setLIntegral_rpow_abs_le_of_volume_le {p R : ℝ} (hp1 : p < 1) (hR : 0 ≤ R)
    {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hvol : volume E ≤ volume (Set.Icc (-R) R)) :
    ∫⁻ t in E, ENNReal.ofReal (|t| ^ (p - 1)) ≤
      ∫⁻ t in Set.Icc (-R) R, ENNReal.ofReal (|t| ^ (p - 1)) := by
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  have hw_meas : Measurable w := by measurability
  let A : Set ℝ := Set.Icc (-R) R
  have hA_meas : MeasurableSet A := measurableSet_Icc
  have hpm1 : p - 1 ≤ 0 := by linarith
  by_cases hR0 : R = 0
  · have hA0 : A = {0} := by simp [A, hR0]
    have hvolA0 : volume A = 0 := by rw [hA0, Real.volume_singleton]
    have hvolE0 : volume E = 0 := le_antisymm (by rwa [hvolA0] at hvol) (zero_le)
    rw [MeasureTheory.setLIntegral_measure_zero E w hvolE0,
      MeasureTheory.setLIntegral_measure_zero A w hvolA0]
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hEA_pointwise : ∀ t ∈ E \ A, t ≠ 0 → w t ≤ ENNReal.ofReal (R ^ (p - 1)) := by
      intro t ht ht0
      rcases ht with ⟨_, htA⟩
      have hnotA : ¬ (-R ≤ t ∧ t ≤ R) := htA
      have habs_gt : R < |t| := by
        by_cases htneg : t < 0
        · rw [abs_of_neg htneg]
          have : ¬ (-R ≤ t) := fun hle => hnotA ⟨hle, by linarith⟩
          linarith
        · rw [abs_of_nonneg (le_of_not_gt htneg)]
          have : ¬ (t ≤ R) := fun hle => hnotA ⟨by linarith, hle⟩
          linarith
      have hrpow_le : |t| ^ (p - 1) ≤ R ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hRpos (le_of_lt habs_gt) hpm1
      exact ENNReal.ofReal_le_ofReal hrpow_le
    have hAE_pointwise : ∀ t ∈ A \ E, t ≠ 0 → ENNReal.ofReal (R ^ (p - 1)) ≤ w t := by
      intro t ht ht0
      rcases ht with ⟨htA, _⟩
      have habs_le : |t| ≤ R := by
        rw [abs_le]
        exact htA
      have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have hrpow_le : R ^ (p - 1) ≤ |t| ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos habs_pos habs_le hpm1
      exact ENNReal.ofReal_le_ofReal hrpow_le
    have hmono_EA : ∫⁻ t in E \ A, w t ≤
        ∫⁻ t in E \ A, ENNReal.ofReal (R ^ (p - 1)) := by
      apply MeasureTheory.lintegral_mono_ae
      rw [MeasureTheory.ae_iff]
      have hset_meas : MeasurableSet {t : ℝ | ¬ w t ≤ ENNReal.ofReal (R ^ (p - 1))} := by measurability
      rw [MeasureTheory.Measure.restrict_apply hset_meas]
      refine MeasureTheory.measure_mono_null (t := {0}) ?_ Real.volume_singleton
      intro t ht
      rcases ht with ⟨hnot, htEA⟩
      by_contra ht0
      exact hnot (hEA_pointwise t htEA ht0)
    have hEA_bound : ∫⁻ t in E \ A, w t ≤
        ENNReal.ofReal (R ^ (p - 1)) * volume (E \ A) := by
      refine le_trans hmono_EA ?_
      exact le_of_eq (MeasureTheory.setLIntegral_const (E \ A) (ENNReal.ofReal (R ^ (p - 1))))
    have hmono_AE : ∫⁻ t in A \ E, ENNReal.ofReal (R ^ (p - 1)) ≤
        ∫⁻ t in A \ E, w t := by
      apply MeasureTheory.lintegral_mono_ae
      rw [MeasureTheory.ae_iff]
      have hset_meas : MeasurableSet {t : ℝ | ¬ ENNReal.ofReal (R ^ (p - 1)) ≤ w t} := by measurability
      rw [MeasureTheory.Measure.restrict_apply hset_meas]
      refine MeasureTheory.measure_mono_null (t := {0}) ?_ Real.volume_singleton
      intro t ht
      rcases ht with ⟨hnot, htAE⟩
      by_contra ht0
      exact hnot (hAE_pointwise t htAE ht0)
    have hAE_bound : ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) ≤
        ∫⁻ t in A \ E, w t := by
      have hconst : ∫⁻ t in A \ E, ENNReal.ofReal (R ^ (p - 1)) =
          ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) :=
        MeasureTheory.setLIntegral_const (A \ E) _
      rw [← hconst]
      exact hmono_AE
    have hvolA_fin : volume A ≠ ⊤ := by
      rw [show A = Set.Icc (-R) R from rfl, Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hvolE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top hvolA_fin hvol
    have hfinEA : volume (E ∩ A) ≠ ⊤ :=
      ne_top_of_le_ne_top hvolE_fin (measure_mono Set.inter_subset_left)
    have hfinAE : volume (A ∩ E) ≠ ⊤ :=
      ne_top_of_le_ne_top hvolA_fin (measure_mono Set.inter_subset_left)
    have hvolEA : volume (E \ A) = volume E - volume (E ∩ A) := by
      have hdiff : E \ A = E \ (E ∩ A) := by
        ext t; constructor
        · rintro ⟨htE, htA⟩; exact ⟨htE, fun h => htA h.2⟩
        · rintro ⟨htE, hnot⟩; exact ⟨htE, fun h => hnot ⟨htE, h⟩⟩
      rw [hdiff]
      exact MeasureTheory.measure_sdiff Set.inter_subset_left
        (hE_meas.inter hA_meas).nullMeasurableSet hfinEA
    have hvolAE : volume (A \ E) = volume A - volume (A ∩ E) := by
      have hdiff : A \ E = A \ (A ∩ E) := by
        ext t; constructor
        · rintro ⟨htA, htE⟩; exact ⟨htA, fun h => htE h.2⟩
        · rintro ⟨htA, hnot⟩; exact ⟨htA, fun h => hnot ⟨htA, h⟩⟩
      rw [hdiff]
      exact MeasureTheory.measure_sdiff Set.inter_subset_left
        (hA_meas.inter hE_meas).nullMeasurableSet hfinAE
    have hvol_le : volume (E \ A) ≤ volume (A \ E) := by
      rw [hvolEA, hvolAE, Set.inter_comm A E]
      exact tsub_le_tsub_right hvol (volume (E ∩ A))
    have hsplitE : ∫⁻ t in E, w t =
        (∫⁻ t in E \ A, w t) + (∫⁻ t in E ∩ A, w t) := by
      have hU : (E \ A) ∪ (E ∩ A) = E := by
        ext t; constructor
        · rintro (⟨htE, _⟩ | ⟨htE, _⟩) <;> exact htE
        · intro htE
          by_cases htA : t ∈ A
          · exact Or.inr ⟨htE, htA⟩
          · exact Or.inl ⟨htE, htA⟩
      calc ∫⁻ t in E, w t = ∫⁻ t in (E \ A) ∪ (E ∩ A), w t := by rw [hU]
        _ = (∫⁻ t in E \ A, w t) + (∫⁻ t in E ∩ A, w t) :=
            MeasureTheory.lintegral_union (μ := volume) (f := w)
              (A := E \ A) (B := E ∩ A) (hE_meas.inter hA_meas)
              (Set.disjoint_sdiff_inter (s := E) (t := A))
    have hsplitA : ∫⁻ t in A, w t =
        (∫⁻ t in A \ E, w t) + (∫⁻ t in A ∩ E, w t) := by
      have hU : (A \ E) ∪ (A ∩ E) = A := by
        ext t; constructor
        · rintro (⟨htA, _⟩ | ⟨htA, _⟩) <;> exact htA
        · intro htA
          by_cases htE : t ∈ E
          · exact Or.inr ⟨htA, htE⟩
          · exact Or.inl ⟨htA, htE⟩
      calc ∫⁻ t in A, w t = ∫⁻ t in (A \ E) ∪ (A ∩ E), w t := by rw [hU]
        _ = (∫⁻ t in A \ E, w t) + (∫⁻ t in A ∩ E, w t) :=
            MeasureTheory.lintegral_union (μ := volume) (f := w)
              (A := A \ E) (B := A ∩ E) (hA_meas.inter hE_meas)
              (Set.disjoint_sdiff_inter (s := A) (t := E))
    rw [hsplitE, hsplitA]
    have hcommon : ∫⁻ t in E ∩ A, w t = ∫⁻ t in A ∩ E, w t := by
      rw [Set.inter_comm E A]
    rw [hcommon]
    calc (∫⁻ t in E \ A, w t) + (∫⁻ t in A ∩ E, w t)
        ≤ ENNReal.ofReal (R ^ (p - 1)) * volume (E \ A) +
            (∫⁻ t in A ∩ E, w t) :=
              add_le_add_left hEA_bound (∫⁻ t in A ∩ E, w t)
      _ ≤ ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) +
            (∫⁻ t in A ∩ E, w t) := by
            exact add_le_add_left (mul_le_mul_of_nonneg_left hvol_le (zero_le)) _
      _ ≤ (∫⁻ t in A \ E, w t) + (∫⁻ t in A ∩ E, w t) :=
            add_le_add_left hAE_bound (∫⁻ t in A ∩ E, w t)

private lemma volume_sawtooth_sublevel_eq {ξ R : ℝ} :
    volume {θ ∈ Set.Ico (-(1/2 : ℝ)) (1/2) | |sawtooth ξ θ| ≤ R} =
      volume (Set.Ico (-(1/2 : ℝ)) (1/2) ∩ Set.Icc (-R) R) := by
  let I : Set ℝ := Set.Ico (-(1/2 : ℝ)) (1/2)
  let A : Set ℝ := Set.Icc (-R) R
  let k : ℤ := ⌊-ξ⌋
  let a : ℝ := ξ + (k : ℝ)
  let m : ℝ := a + 1/2
  let b : ℝ := -(1/2 : ℝ) - a
  let P1 : Set ℝ := Set.Ico (-(1/2 : ℝ)) m
  let P2 : Set ℝ := Set.Ico m (1/2)
  let T1 : ℝ → ℝ := fun θ => θ - a
  let T2 : ℝ → ℝ := fun θ => θ - (a + 1)
  have hk1 : (k : ℝ) ≤ -ξ := Int.floor_le (-ξ)
  have hk2 : -ξ < (k : ℝ) + 1 := Int.lt_floor_add_one (-ξ)
  have ha_low : -1 < a := by dsimp [a]; linarith
  have ha_high : a ≤ 0 := by dsimp [a]; linarith
  have hm_low : -(1/2 : ℝ) < m := by dsimp [m]; linarith
  have hm_high : m ≤ 1/2 := by dsimp [m]; linarith
  have hb_low : -(1/2 : ℝ) ≤ b := by dsimp [b]; linarith
  have hb_high : b < 1/2 := by dsimp [b]; linarith
  have hP_union : P1 ∪ P2 = I := by
    dsimp [P1, P2, I]
    exact Set.Ico_union_Ico_eq_Ico (by linarith : -(1/2 : ℝ) ≤ m) hm_high
  have hP_disj : Disjoint P1 P2 := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt_of_ge ht2.1 ht1.2
  have hP2_meas : MeasurableSet P2 := measurableSet_Ico
  have hI_meas : MeasurableSet I := measurableSet_Ico
  have hA_meas : MeasurableSet A := measurableSet_Icc
  have hsaw1 : ∀ θ ∈ P1, sawtooth ξ θ = T1 θ := by
    intro θ hθ
    have hfloor : ⌊θ - ξ + 1/2⌋ = k := by
      apply Int.floor_eq_iff.mpr
      constructor
      · have h1 : -(1/2 : ℝ) ≤ θ := hθ.1
        linarith [h1, hk1]
      · have h2 : θ < m := hθ.2
        dsimp [m, a] at h2
        linarith [h2]
    dsimp [sawtooth, T1, a]
    rw [hfloor]
    ring
  have hsaw2 : ∀ θ ∈ P2, sawtooth ξ θ = T2 θ := by
    intro θ hθ
    have hfloor : ⌊θ - ξ + 1/2⌋ = k + 1 := by
      apply Int.floor_eq_iff.mpr
      constructor
      · have h1 : m ≤ θ := hθ.1
        dsimp [m, a] at h1
        push_cast
        linarith [h1]
      · have h2 : θ < (1/2 : ℝ) := hθ.2
        have hcast : ((k + 1 : ℤ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        linarith [h2, hk2]
    dsimp [sawtooth, T2, a]
    rw [hfloor]
    push_cast
    ring
  have hT1_img_P1 : T1 '' P1 = Set.Ico b (1/2) := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      dsimp [T1, P1, m, b, a] at hθ ⊢
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · intro hx
      refine ⟨x + a, ?_, ?_⟩
      · dsimp [P1, m, b, a] at hx ⊢
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · dsimp [T1]
        ring
  have hT2_img_P2 : T2 '' P2 = Set.Ico (-(1/2 : ℝ)) b := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      dsimp [T2, P2, m, a, b] at hθ ⊢
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · intro hx
      refine ⟨x + (a + 1), ?_, ?_⟩
      · dsimp [P2, m, b, a] at hx ⊢
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · dsimp [T2]
        ring
  have hT1_inj : Function.Injective T1 := by
    intro x y h
    dsimp [T1] at h
    linarith
  have hT2_inj : Function.Injective T2 := by
    intro x y h
    dsimp [T2] at h
    linarith
  have hT1_pre : ∀ s : Set ℝ, volume (T1 ⁻¹' s) = volume s := by
    intro s
    have h := MeasureTheory.measure_preimage_add volume (-a) s
    have hfun : (fun x : ℝ => -a + x) = T1 := by
      funext x; dsimp [T1]; ring
    rwa [← hfun]
  have hT2_pre : ∀ s : Set ℝ, volume (T2 ⁻¹' s) = volume s := by
    intro s
    have h := MeasureTheory.measure_preimage_add volume (-(a + 1)) s
    have hfun : (fun x : ℝ => -(a + 1) + x) = T2 := by
      funext x; dsimp [T2]; ring
    rwa [← hfun]
  let E : Set ℝ := {θ ∈ I | |sawtooth ξ θ| ≤ R}
  have hsub_meas : MeasurableSet {θ : ℝ | |sawtooth ξ θ| ≤ R} :=
    measurableSet_le (measurable_sawtooth ξ).abs measurable_const
  have hE_meas : MeasurableSet E := by
    change MeasurableSet (I ∩ {θ : ℝ | |sawtooth ξ θ| ≤ R})
    exact hI_meas.inter hsub_meas
  have hE1_eq : E ∩ P1 = P1 ∩ T1 ⁻¹' A := by
    ext θ
    constructor
    · rintro ⟨⟨hθI, hθR⟩, hθP1⟩
      refine ⟨hθP1, ?_⟩
      have h1 : |T1 θ| ≤ R := by
        rw [← hsaw1 θ hθP1]
        exact hθR
      exact abs_le.mp h1
    · rintro ⟨hθP1, hθA⟩
      have hθI : θ ∈ I := by
        have h := hθP1
        dsimp [P1, I] at h ⊢
        exact ⟨h.1, by linarith [h.2, hm_high]⟩
      have h1 : |sawtooth ξ θ| ≤ R := by
        rw [hsaw1 θ hθP1]
        exact abs_le.mpr hθA
      exact ⟨⟨hθI, h1⟩, hθP1⟩
  have hE2_eq : E ∩ P2 = P2 ∩ T2 ⁻¹' A := by
    ext θ
    constructor
    · rintro ⟨⟨hθI, hθR⟩, hθP2⟩
      refine ⟨hθP2, ?_⟩
      have h1 : |T2 θ| ≤ R := by
        rw [← hsaw2 θ hθP2]
        exact hθR
      exact abs_le.mp h1
    · rintro ⟨hθP2, hθA⟩
      have hθI : θ ∈ I := by
        have h := hθP2
        dsimp [P2, I] at h ⊢
        exact ⟨by linarith [h.1, hm_low], h.2⟩
      have h1 : |sawtooth ξ θ| ≤ R := by
        rw [hsaw2 θ hθP2]
        exact abs_le.mpr hθA
      exact ⟨⟨hθI, h1⟩, hθP2⟩
  have hE_disj : Disjoint (E ∩ P1) (E ∩ P2) := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    exact (Set.disjoint_left.mp hP_disj) h1.2 h2.2
  have hE_union : E = (E ∩ P1) ∪ (E ∩ P2) := by
    have hsub : E ⊆ I := fun θ hθ => hθ.1
    calc
      E = E ∩ I := (Set.inter_eq_left.mpr hsub).symm
      _ = E ∩ (P1 ∪ P2) := by rw [hP_union]
      _ = (E ∩ P1) ∪ (E ∩ P2) := Set.inter_union_distrib_left E P1 P2
  have hvol_split : volume E = volume (E ∩ P1) + volume (E ∩ P2) := by
    conv_lhs => rw [hE_union]
    exact MeasureTheory.measure_union hE_disj (hE_meas.inter hP2_meas)
  have hvolE1 : volume (E ∩ P1) = volume (Set.Ico b (1/2) ∩ A) := by
    have himg : T1 '' (E ∩ P1) = T1 '' P1 ∩ A := by
      rw [hE1_eq]
      exact Set.image_inter_preimage T1 P1 A
    calc
      volume (E ∩ P1) = volume (T1 '' (E ∩ P1)) := by
        rw [← hT1_pre (T1 '' (E ∩ P1))]
        rw [Set.preimage_image_eq (E ∩ P1) hT1_inj]
      _ = volume (T1 '' P1 ∩ A) := by rw [himg]
      _ = volume (Set.Ico b (1/2) ∩ A) := by rw [hT1_img_P1]
  have hvolE2 : volume (E ∩ P2) = volume (Set.Ico (-(1/2 : ℝ)) b ∩ A) := by
    have himg : T2 '' (E ∩ P2) = T2 '' P2 ∩ A := by
      rw [hE2_eq]
      exact Set.image_inter_preimage T2 P2 A
    calc
      volume (E ∩ P2) = volume (T2 '' (E ∩ P2)) := by
        rw [← hT2_pre (T2 '' (E ∩ P2))]
        rw [Set.preimage_image_eq (E ∩ P2) hT2_inj]
      _ = volume (T2 '' P2 ∩ A) := by rw [himg]
      _ = volume (Set.Ico (-(1/2 : ℝ)) b ∩ A) := by rw [hT2_img_P2]
  have hdisj_Ico : Disjoint (Set.Ico b (1/2)) (Set.Ico (-(1/2 : ℝ)) b) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt_of_ge ht1.1 ht2.2
  have hdisj_inter : Disjoint (Set.Ico b (1/2) ∩ A) (Set.Ico (-(1/2 : ℝ)) b ∩ A) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact (Set.disjoint_left.mp hdisj_Ico) ht1.1 ht2.1
  have hunion_inter : (Set.Ico b (1/2) ∩ A) ∪ (Set.Ico (-(1/2 : ℝ)) b ∩ A) = I ∩ A := by
    rw [← Set.union_inter_distrib_right]
    congr 1
    rw [Set.union_comm]
    exact Set.Ico_union_Ico_eq_Ico hb_low hb_high.le
  calc
    volume E = volume (E ∩ P1) + volume (E ∩ P2) := hvol_split
    _ = volume (Set.Ico b (1/2) ∩ A) + volume (Set.Ico (-(1/2 : ℝ)) b ∩ A) := by
          rw [hvolE1, hvolE2]
    _ = volume ((Set.Ico b (1/2) ∩ A) ∪ (Set.Ico (-(1/2 : ℝ)) b ∩ A)) :=
          (MeasureTheory.measure_union hdisj_inter
            ((measurableSet_Ico : MeasurableSet (Set.Ico (-(1/2 : ℝ)) b)).inter hA_meas)).symm
    _ = volume (I ∩ A) := by rw [hunion_inter]

private lemma exists_threshold_of_continuousOn_antitoneOn {F : ℝ → ℝ} {a b u : ℝ}
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_anti : AntitoneOn F (Set.Icc a b)) :
    (∀ r ∈ Set.Icc a b, F r < u) ∨
      ∃ R ∈ Set.Icc a b, ∀ r ∈ Set.Icc a b, (u ≤ F r ↔ r ≤ R) := by
  by_cases hex : ∃ r ∈ Set.Icc a b, u ≤ F r
  · right
    let S : Set ℝ := {r ∈ Set.Icc a b | u ≤ F r}
    have hS_nonempty : S.Nonempty := by
      rcases hex with ⟨r, hr, hle⟩
      exact ⟨r, hr, hle⟩
    have hS_bdd : BddAbove S := ⟨b, fun r hr => hr.1.2⟩
    have hS_closed : IsClosed S := by
      have hsub : S = Set.Icc a b ∩ F ⁻¹' Set.Ici u := by
        ext r
        simp [S, and_assoc]
      rw [hsub]
      exact hF_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hR_mem : sSup S ∈ S := hS_closed.csSup_mem hS_nonempty hS_bdd
    refine ⟨sSup S, hR_mem.1, fun r hr => ?_⟩
    constructor
    · intro hle
      exact le_csSup hS_bdd ⟨hr, hle⟩
    · intro hleR
      exact le_trans hR_mem.2 (hF_anti hr hR_mem.1 hleR)
  · left
    intro r hr
    exact lt_of_not_ge (fun hle => hex ⟨r, hr, hle⟩)

private lemma lintegral_sawtooth_indicator_le_general
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Icc 0 (1 / 2)))
    (hF_anti : AntitoneOn F (Set.Icc 0 (1 / 2)))
    {p : ℝ} (hp1 : p < 1) (ξ u : ℝ) :
    ∫⁻ θ in Set.Ico (-(1/2 : ℝ)) (1/2),
      (Set.Ioc (0 : ℝ) (F |sawtooth ξ θ|)).indicator (fun _ => (1 : ENNReal)) u *
        ENNReal.ofReal (|θ| ^ (p - 1)) ≤
    ∫⁻ t in Set.Ico (-(1/2 : ℝ)) (1/2),
      (Set.Ioc (0 : ℝ) (F |t|)).indicator (fun _ => (1 : ENNReal)) u *
        ENNReal.ofReal (|t| ^ (p - 1)) := by
  let I : Set ℝ := Set.Ico (-(1/2 : ℝ)) (1/2)
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  have hI_meas : MeasurableSet I := measurableSet_Ico
  by_cases hu0 : u ≤ 0
  · have hzeroL : ∀ θ : ℝ,
        (Set.Ioc (0 : ℝ) (F |sawtooth ξ θ|)).indicator (fun _ => (1 : ENNReal)) u * w θ = 0 := by
      intro θ
      have hnot : u ∉ Set.Ioc (0 : ℝ) (F |sawtooth ξ θ|) :=
        fun h => not_lt_of_ge hu0 h.1
      rw [Set.indicator_of_notMem hnot, zero_mul]
    have hzeroR : ∀ t ∈ I,
        (Set.Ioc (0 : ℝ) (F |t|)).indicator (fun _ => (1 : ENNReal)) u * w t = 0 := by
      intro t _
      have hnot : u ∉ Set.Ioc (0 : ℝ) (F |t|) :=
        fun h => not_lt_of_ge hu0 h.1
      rw [Set.indicator_of_notMem hnot, zero_mul]
    rw [MeasureTheory.lintegral_congr hzeroL]
    rw [MeasureTheory.setLIntegral_congr_fun hI_meas hzeroR]
  · have hu_pos : 0 < u := lt_of_not_ge hu0
    rcases exists_threshold_of_continuousOn_antitoneOn hF_cont hF_anti with
      hbelow | ⟨R, hR_mem, hR_iff⟩
    · have hzeroL : ∀ θ : ℝ,
          (Set.Ioc (0 : ℝ) (F |sawtooth ξ θ|)).indicator (fun _ => (1 : ENNReal)) u * w θ = 0 := by
        intro θ
        have hmem : |sawtooth ξ θ| ∈ Set.Icc 0 (1 / 2) :=
          ⟨abs_nonneg _, abs_sawtooth_le_half ξ θ⟩
        have hlt : F |sawtooth ξ θ| < u := hbelow _ hmem
        have hnot : u ∉ Set.Ioc (0 : ℝ) (F |sawtooth ξ θ|) :=
          fun h => not_le_of_gt hlt h.2
        rw [Set.indicator_of_notMem hnot, zero_mul]
      have hzeroR : ∀ t ∈ I,
          (Set.Ioc (0 : ℝ) (F |t|)).indicator (fun _ => (1 : ENNReal)) u * w t = 0 := by
        intro t ht
        have hmem : |t| ∈ Set.Icc 0 (1 / 2) := by
          refine ⟨abs_nonneg t, ?_⟩
          rw [abs_le]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hlt : F |t| < u := hbelow _ hmem
        have hnot : u ∉ Set.Ioc (0 : ℝ) (F |t|) := fun h => not_le_of_gt hlt h.2
        rw [Set.indicator_of_notMem hnot, zero_mul]
      rw [MeasureTheory.lintegral_congr hzeroL]
      rw [MeasureTheory.setLIntegral_congr_fun hI_meas hzeroR]
    · have hR_nonneg : 0 ≤ R := hR_mem.1
      have hR_le : R ≤ 1 / 2 := hR_mem.2
      let A : Set ℝ := Set.Icc (-R) R
      have hA_meas : MeasurableSet A := measurableSet_Icc
      let E : Set ℝ := {θ ∈ I | |sawtooth ξ θ| ≤ R}
      have hsub_meas : MeasurableSet {θ : ℝ | |sawtooth ξ θ| ≤ R} :=
        measurableSet_le (measurable_sawtooth ξ).abs measurable_const
      have hE_meas : MeasurableSet E := by
        change MeasurableSet (I ∩ {θ : ℝ | |sawtooth ξ θ| ≤ R})
        exact hI_meas.inter hsub_meas
      have hFL : ∀ θ : ℝ,
          (Set.Ioc (0 : ℝ) (F |sawtooth ξ θ|)).indicator (fun _ => (1 : ENNReal)) u * w θ =
            ({θ : ℝ | |sawtooth ξ θ| ≤ R}).indicator w θ := by
        intro θ
        have hmem_abs : |sawtooth ξ θ| ∈ Set.Icc 0 (1 / 2) :=
          ⟨abs_nonneg _, abs_sawtooth_le_half ξ θ⟩
        by_cases hle : u ≤ F |sawtooth ξ θ|
        · have hmem : u ∈ Set.Ioc (0 : ℝ) (F |sawtooth ξ θ|) := ⟨hu_pos, hle⟩
          rw [Set.indicator_of_mem hmem, one_mul]
          have hmem2 : θ ∈ {θ : ℝ | |sawtooth ξ θ| ≤ R} := (hR_iff _ hmem_abs).mp hle
          rw [Set.indicator_of_mem hmem2]
        · have hnot : u ∉ Set.Ioc (0 : ℝ) (F |sawtooth ξ θ|) := fun h => hle h.2
          rw [Set.indicator_of_notMem hnot, zero_mul]
          have hnot2 : θ ∉ {θ : ℝ | |sawtooth ξ θ| ≤ R} := by
            intro hmem2
            exact hle ((hR_iff _ hmem_abs).mpr hmem2)
          rw [Set.indicator_of_notMem hnot2]
      have hFR : ∀ t ∈ I,
          (Set.Ioc (0 : ℝ) (F |t|)).indicator (fun _ => (1 : ENNReal)) u * w t = A.indicator w t := by
        intro t htI
        have habs_mem : |t| ∈ Set.Icc 0 (1 / 2) := by
          refine ⟨abs_nonneg t, ?_⟩
          rw [abs_le]
          exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
        by_cases hle : u ≤ F |t|
        · have hmem : u ∈ Set.Ioc (0 : ℝ) (F |t|) := ⟨hu_pos, hle⟩
          rw [Set.indicator_of_mem hmem, one_mul]
          have htA : t ∈ A := abs_le.mp ((hR_iff _ habs_mem).mp hle)
          rw [Set.indicator_of_mem htA]
        · have hnot : u ∉ Set.Ioc (0 : ℝ) (F |t|) := fun h => hle h.2
          rw [Set.indicator_of_notMem hnot, zero_mul]
          have hnotA : t ∉ A := by
            intro htA
            exact hle ((hR_iff _ habs_mem).mpr (abs_le.mpr htA))
          rw [Set.indicator_of_notMem hnotA]
      have hI_L : ∫⁻ θ in I,
            (Set.Ioc (0 : ℝ) (F |sawtooth ξ θ|)).indicator (fun _ => (1 : ENNReal)) u * w θ =
            ∫⁻ θ in E, w θ := by
        rw [MeasureTheory.setLIntegral_congr_fun hI_meas (fun θ _ => hFL θ)]
        rw [MeasureTheory.setLIntegral_indicator hsub_meas w]
        have hE'_inter : {θ : ℝ | |sawtooth ξ θ| ≤ R} ∩ I = E := by
          ext θ
          simp [E, and_comm]
        rw [hE'_inter]
      have hIcap : I ∩ A = A \ {1 / 2} := by
        ext t
        constructor
        · rintro ⟨htI, htA⟩
          refine ⟨htA, ?_⟩
          intro ht
          have hteq : t = (1 / 2 : ℝ) := Set.mem_singleton_iff.mp ht
          have htlt : t < (1 / 2 : ℝ) := htI.2
          linarith
        · rintro ⟨htA, ht_not⟩
          have htA' : -R ≤ t ∧ t ≤ R := htA
          have ht_low : -(1 / 2 : ℝ) ≤ t := by linarith [htA'.1, hR_le]
          have ht_high : t < (1 / 2 : ℝ) := by
            by_contra hge
            have hge' : (1 / 2 : ℝ) ≤ t := le_of_not_gt hge
            have hteq : t = (1 / 2 : ℝ) := by linarith [htA'.2, hR_le, hge']
            exact ht_not (Set.mem_singleton_iff.mpr hteq)
          exact ⟨⟨ht_low, ht_high⟩, htA⟩
      have hA_int_eq : ∫⁻ t in A, w t = ∫⁻ t in A \ {1 / 2}, w t := by
        have hA_split : A = (A \ {1 / 2}) ∪ (A ∩ {1 / 2}) := by
          ext t
          by_cases h : t = (1 / 2 : ℝ) <;> simp [h]
        conv_lhs => rw [hA_split]
        rw [MeasureTheory.lintegral_union (μ := volume) (f := w)
          (A := A \ {1 / 2}) (B := A ∩ {1 / 2})
          (hA_meas.inter (measurableSet_singleton (1 / 2)))
          (Set.disjoint_sdiff_inter (s := A) (t := {1 / 2}))]
        have hzero : ∫⁻ t in A ∩ {1 / 2}, w t = 0 := by
          apply MeasureTheory.setLIntegral_measure_zero
          exact MeasureTheory.measure_mono_null Set.inter_subset_right Real.volume_singleton
        rw [hzero, add_zero]
      have hI_R : ∫⁻ t in I,
            (Set.Ioc (0 : ℝ) (F |t|)).indicator (fun _ => (1 : ENNReal)) u * w t = ∫⁻ t in A, w t := by
        rw [MeasureTheory.setLIntegral_congr_fun hI_meas hFR]
        rw [MeasureTheory.setLIntegral_indicator hA_meas w]
        have hAI : A ∩ I = A \ {1 / 2} := by
          rw [Set.inter_comm]
          exact hIcap
        rw [hAI, ← hA_int_eq]
      have hvolE : volume E = volume (I ∩ A) := by
        dsimp [E, I, A]
        exact volume_sawtooth_sublevel_eq
      have hvol_le : volume E ≤ volume A := by
        rw [hvolE]
        exact MeasureTheory.measure_mono Set.inter_subset_right
      have hbathtub := setLIntegral_rpow_abs_le_of_volume_le hp1 hR_nonneg hE_meas hvol_le
      rw [hI_L, hI_R]
      exact hbathtub

private lemma lintegral_sawtooth_weighted_le
    {F : ℝ → ℝ} (hF_meas : Measurable F)
    (hF_cont : ContinuousOn F (Set.Icc 0 (1 / 2)))
    (hF_nonneg : ∀ r, 0 ≤ F r)
    (hF_anti : AntitoneOn F (Set.Icc 0 (1 / 2)))
    {p : ℝ} (hp1 : p < 1) (ξ : ℝ) :
    ∫⁻ θ in Set.Ico (-(1/2 : ℝ)) (1/2), ENNReal.ofReal (F |sawtooth ξ θ| * |θ| ^ (p - 1)) ≤
    ∫⁻ θ in Set.Ico (-(1/2 : ℝ)) (1/2), ENNReal.ofReal (F |θ| * |θ| ^ (p - 1)) := by
  let I : Set ℝ := Set.Ico (-(1/2 : ℝ)) (1/2)
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  have hw_meas : Measurable w := by measurability
  let G : ℝ → ℝ := fun θ => F |sawtooth ξ θ|
  let G0 : ℝ → ℝ := fun t => F |t|
  have hG_meas : Measurable G := hF_meas.comp (measurable_sawtooth ξ).abs
  have hG0_meas : Measurable G0 := hF_meas.comp measurable_abs
  have hG_nonneg : ∀ θ, 0 ≤ G θ := fun θ => hF_nonneg _
  have hG0_nonneg : ∀ t, 0 ≤ G0 t := fun t => hF_nonneg _
  have hfac : ∀ θ : ℝ,
      ENNReal.ofReal (G θ * |θ| ^ (p - 1)) = ENNReal.ofReal (G θ) * w θ := by
    intro θ
    rw [ENNReal.ofReal_mul (hG_nonneg θ)]
  have hfac0 : ∀ t : ℝ,
      ENNReal.ofReal (G0 t * |t| ^ (p - 1)) = ENNReal.ofReal (G0 t) * w t := by
    intro t
    rw [ENNReal.ofReal_mul (hG0_nonneg t)]
  have hlayer : ∀ θ : ℝ, ENNReal.ofReal (G θ) =
      ∫⁻ u : ℝ, (Set.Ioc (0 : ℝ) (G θ)).indicator (fun _ => (1 : ENNReal)) u :=
    fun θ => ofReal_eq_lintegral_indicator_Ioc (G θ)
  have hlayer0 : ∀ t : ℝ, ENNReal.ofReal (G0 t) =
      ∫⁻ u : ℝ, (Set.Ioc (0 : ℝ) (G0 t)).indicator (fun _ => (1 : ENNReal)) u :=
    fun t => ofReal_eq_lintegral_indicator_Ioc (G0 t)
  have hin_single : ∀ c : ℝ, Measurable
      (fun u : ℝ => (Set.Ioc (0 : ℝ) c).indicator (fun _ => (1 : ENNReal)) u) := by
    intro c
    exact (measurable_const (a := (1 : ENNReal))).indicator measurableSet_Ioc
  let Ffun : ℝ → ℝ → ENNReal := fun θ u =>
    (Set.Ioc (0 : ℝ) (G θ)).indicator (fun _ => (1 : ENNReal)) u * w θ
  let F0fun : ℝ → ℝ → ENNReal := fun t u =>
    (Set.Ioc (0 : ℝ) (G0 t)).indicator (fun _ => (1 : ENNReal)) u * w t
  have hFfun_meas : Measurable (Function.uncurry Ffun) := by
    have h : Measurable (fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (G q.1)}).indicator
          (fun _ => (1 : ENNReal)) q * w q.1) :=
      ((measurable_const (a := (1 : ENNReal))).indicator (measurableSet_prod_Ioc hG_meas)).mul
        (hw_meas.comp measurable_fst)
    have hEq : Function.uncurry Ffun = fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (G q.1)}).indicator
          (fun _ => (1 : ENNReal)) q * w q.1 := by
      funext q
      rcases q with ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, Ffun, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioc]
    rw [hEq]
    exact h
  have hF0fun_meas : Measurable (Function.uncurry F0fun) := by
    have h : Measurable (fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (G0 q.1)}).indicator
          (fun _ => (1 : ENNReal)) q * w q.1) :=
      ((measurable_const (a := (1 : ENNReal))).indicator (measurableSet_prod_Ioc hG0_meas)).mul
        (hw_meas.comp measurable_fst)
    have hEq : Function.uncurry F0fun = fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (G0 q.1)}).indicator
          (fun _ => (1 : ENNReal)) q * w q.1 := by
      funext q
      rcases q with ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, F0fun, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioc]
    rw [hEq]
    exact h
  calc
    ∫⁻ θ in I, ENNReal.ofReal (G θ * |θ| ^ (p - 1))
        = ∫⁻ θ in I, ENNReal.ofReal (G θ) * w θ := by
            apply MeasureTheory.lintegral_congr
            intro θ
            exact hfac θ
    _ = ∫⁻ θ in I, (∫⁻ u : ℝ,
          (Set.Ioc (0 : ℝ) (G θ)).indicator (fun _ => (1 : ENNReal)) u) * w θ := by
            apply MeasureTheory.lintegral_congr
            intro θ
            rw [hlayer θ]
    _ = ∫⁻ θ in I, ∫⁻ u : ℝ, Ffun θ u := by
            apply MeasureTheory.lintegral_congr
            intro θ
            exact (MeasureTheory.lintegral_mul_const (w θ) (hin_single (G θ))).symm
    _ = ∫⁻ u : ℝ, ∫⁻ θ in I, Ffun θ u := by
            exact MeasureTheory.lintegral_lintegral_swap (μ := volume.restrict I) (ν := volume)
              (f := Ffun) hFfun_meas.aemeasurable
    _ ≤ ∫⁻ u : ℝ, ∫⁻ t in I, F0fun t u := by
            apply MeasureTheory.lintegral_mono
            intro u
            exact lintegral_sawtooth_indicator_le_general hF_cont hF_anti hp1 ξ u
    _ = ∫⁻ t in I, ∫⁻ u : ℝ, F0fun t u := by
            exact (MeasureTheory.lintegral_lintegral_swap (μ := volume.restrict I) (ν := volume)
              (f := F0fun) hF0fun_meas.aemeasurable).symm
    _ = ∫⁻ t in I, ENNReal.ofReal (G0 t) * w t := by
            apply MeasureTheory.lintegral_congr
            intro t
            rw [MeasureTheory.lintegral_mul_const (w t) (hin_single (G0 t)), hlayer0 t]
    _ = ∫⁻ θ in I, ENNReal.ofReal (G0 θ * |θ| ^ (p - 1)) := by
            apply MeasureTheory.lintegral_congr
            intro θ
            exact (hfac0 θ).symm

theorem periodicGaussian1D_weighted_lp_le_center {y p : ℝ} (hy : 0 < y) (hp0 : 0 < p) (hp1 : p < 1)
    (ξ : ℝ) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      (∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + m) ^ 2 / y)) ^ p * |θ| ^ (p - 1) ≤
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      (∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + m) ^ 2 / y)) ^ p * |θ| ^ (p - 1) := by
  let F : ℝ → ℝ := fun r => (pg1 y r) ^ p
  have hanti : AntitoneOn (pg1 y) (Set.Icc 0 (1 / 2)) :=
    periodicGaussian1D_antitone_Icc hy
  have hF_meas : Measurable F := (measurable_pg1 y).pow_const p
  have hF_cont : ContinuousOn F (Set.Icc 0 (1 / 2)) :=
    (continuous_pg1 hy).continuousOn.rpow_const (fun _ _ => Or.inr hp0.le)
  have hF_nonneg : ∀ r, 0 ≤ F r := fun r => Real.rpow_nonneg (pg1_nonneg hy r) p
  have hF_anti : AntitoneOn F (Set.Icc 0 (1 / 2)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow (pg1_nonneg hy b) (hanti ha hb hab) hp0.le
  let L : ℝ → ℝ := fun θ =>
    (∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + m) ^ 2 / y)) ^ p * |θ| ^ (p - 1)
  let R : ℝ → ℝ := fun θ =>
    (∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ + m) ^ 2 / y)) ^ p * |θ| ^ (p - 1)
  change ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), L θ ≤
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), R θ
  have hL_fun : L = fun θ : ℝ => F |sawtooth ξ θ| * |θ| ^ (p - 1) := by
    funext θ
    dsimp [L, F]
    change (pg1 y (θ - ξ)) ^ p * |θ| ^ (p - 1) =
      (pg1 y |sawtooth ξ θ|) ^ p * |θ| ^ (p - 1)
    rw [pg1_shift y ξ θ]
    have h1 : pg1 y (sawtooth ξ θ) = pg1 y |sawtooth ξ θ| := by
      rcases le_total 0 (sawtooth ξ θ) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]
        exact (pg1_even y (sawtooth ξ θ)).symm
    rw [h1]
  have hR_fun : R = fun θ : ℝ => F |θ| * |θ| ^ (p - 1) := by
    funext θ
    dsimp [R, F]
    change (pg1 y θ) ^ p * |θ| ^ (p - 1) = (pg1 y |θ|) ^ p * |θ| ^ (p - 1)
    have h1 : pg1 y θ = pg1 y |θ| := by
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]
        exact (pg1_even y θ).symm
    rw [h1]
  have hL_meas : Measurable L := by
    rw [hL_fun]
    exact (hF_meas.comp (measurable_sawtooth ξ).abs).mul
      (by measurability : Measurable fun θ : ℝ => |θ| ^ (p - 1))
  have hR_meas : Measurable R := by
    rw [hR_fun]
    exact (hF_meas.comp measurable_abs).mul
      (by measurability : Measurable fun θ : ℝ => |θ| ^ (p - 1))
  have hconv_L : ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), L θ =
      (∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (L θ)).toReal := by
    apply MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    · filter_upwards with θ
      rw [hL_fun]
      exact mul_nonneg (hF_nonneg _) (Real.rpow_nonneg (abs_nonneg θ) _)
    · exact hL_meas.aestronglyMeasurable
  have hconv_R : ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), R θ =
      (∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (R θ)).toReal := by
    apply MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    · filter_upwards with θ
      rw [hR_fun]
      exact mul_nonneg (hF_nonneg _) (Real.rpow_nonneg (abs_nonneg θ) _)
    · exact hR_meas.aestronglyMeasurable
  have hIcoIcc := MeasureTheory.Ico_ae_eq_Icc (μ := volume)
    (a := -(1 / 2 : ℝ)) (b := 1 / 2)
  have hIcc_L_eq : ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (L θ) =
      ∫⁻ θ in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (L θ) :=
    (MeasureTheory.setLIntegral_congr (f := fun θ : ℝ => ENNReal.ofReal (L θ)) hIcoIcc).symm
  have hIcc_R_eq : ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (R θ) =
      ∫⁻ θ in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (R θ) :=
    (MeasureTheory.setLIntegral_congr (f := fun θ : ℝ => ENNReal.ofReal (R θ)) hIcoIcc).symm
  have hlin_le : ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (L θ) ≤
      ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (R θ) := by
    rw [hIcc_L_eq, hIcc_R_eq]
    have h := lintegral_sawtooth_weighted_le hF_meas hF_cont hF_nonneg hF_anti hp1 ξ
    have h' : ∫⁻ θ in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (L θ) =
        ∫⁻ θ in Set.Ico (-(1 / 2 : ℝ)) (1 / 2),
          ENNReal.ofReal (F |sawtooth ξ θ| * |θ| ^ (p - 1)) := by
      apply MeasureTheory.lintegral_congr
      intro θ
      simp only [hL_fun]
    have h'' : ∫⁻ θ in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (R θ) =
        ∫⁻ θ in Set.Ico (-(1 / 2 : ℝ)) (1 / 2),
          ENNReal.ofReal (F |θ| * |θ| ^ (p - 1)) := by
      apply MeasureTheory.lintegral_congr
      intro θ
      simp only [hR_fun]
    rw [h', h'']
    exact h
  have hIntAbs : IntegrableOn (fun θ : ℝ => |θ| ^ (p - 1))
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume := by
    have h := intervalIntegrable_abs_rpow_symm (s := p - 1) (a := 1 / 2) (by linarith) (by norm_num)
    have h' : IntegrableOn (fun θ : ℝ => |θ| ^ (p - 1))
        (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)).mp h
    exact h'.congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm
  have hlin_abs_ne_top : ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (|θ| ^ (p - 1)) ≠ ⊤ := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))] fun θ : ℝ => |θ| ^ (p - 1) := by
      filter_upwards with θ
      exact Real.rpow_nonneg (abs_nonneg θ) _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntAbs hnn]
    exact ENNReal.ofReal_ne_top
  have hF_bound : ∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), F |θ| ≤ (pg1 y 0) ^ p := by
    intro θ hθ
    have habs : |θ| ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      refine ⟨abs_nonneg θ, ?_⟩
      rw [abs_le]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hle : pg1 y |θ| ≤ pg1 y 0 := hanti (by constructor <;> norm_num) habs (abs_nonneg θ)
    exact Real.rpow_le_rpow (pg1_nonneg hy |θ|) hle hp0.le
  have hR_lin_ne_top : ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (R θ) ≠ ⊤ := by
    have hR_le : ∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        ENNReal.ofReal (R θ) ≤ ENNReal.ofReal ((pg1 y 0) ^ p * |θ| ^ (p - 1)) := by
      intro θ hθ
      rw [hR_fun]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (hF_bound θ hθ) (Real.rpow_nonneg (abs_nonneg θ) _)
    have hmono := MeasureTheory.setLIntegral_mono' (μ := volume) measurableSet_Icc hR_le
    refine ne_top_of_le_ne_top ?_ hmono
    have hEq : ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          ENNReal.ofReal ((pg1 y 0) ^ p * |θ| ^ (p - 1)) =
        ENNReal.ofReal ((pg1 y 0) ^ p) *
          ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (|θ| ^ (p - 1)) := by
      calc
        ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
              ENNReal.ofReal ((pg1 y 0) ^ p * |θ| ^ (p - 1))
            = ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
                ENNReal.ofReal ((pg1 y 0) ^ p) * ENNReal.ofReal (|θ| ^ (p - 1)) := by
              apply MeasureTheory.lintegral_congr
              intro θ
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg (pg1_nonneg hy 0) p)]
        _ = ENNReal.ofReal ((pg1 y 0) ^ p) *
              ∫⁻ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (|θ| ^ (p - 1)) := by
              rw [MeasureTheory.lintegral_const_mul _ (by measurability)]
    rw [hEq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlin_abs_ne_top
  rw [hconv_L, hconv_R]
  exact ENNReal.toReal_mono hR_lin_ne_top hlin_le

end ExactGaussianSmallY
