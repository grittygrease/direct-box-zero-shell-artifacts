import ConformalStripQuadrature.JacobiEllipticStrip

noncomputable section

open scoped BigOperators
open Complex MeasureTheory Filter Topology Polynomial

namespace ConformalStripQuadrature.JacobiSnBounds

open ConformalStripQuadrature.JacobiEllipticStrip

/-! ## 0. Summability of the theta series and elementary symmetries -/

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

private lemma norm_theta3_term {q : ℝ} (n : ℤ) (z : ℂ) :
    ‖((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * z)‖ =
      Real.exp (Real.log q * (n : ℝ) ^ 2 - 2 * (n : ℝ) * z.im) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
  have hre : (2 * (n : ℂ) * Complex.I * z).re = -(2 * (n : ℝ) * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, ← Real.exp_add]
  congr 1

private lemma norm_theta4_term {q : ℝ} (n : ℤ) (z : ℂ) :
    ‖((-1 : ℂ) ^ n) * ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * z)‖ =
      Real.exp (Real.log q * (n : ℝ) ^ 2 - 2 * (n : ℝ) * z.im) := by
  have hneg : ‖(-1 : ℂ) ^ n‖ = 1 := by rw [norm_zpow]; norm_num
  rw [show ((-1 : ℂ) ^ n) * ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * z) =
      ((-1 : ℂ) ^ n) * (((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * z)) by ring]
  rw [norm_mul, hneg, one_mul, norm_theta3_term]

private lemma norm_theta2_term {q : ℝ} (n : ℤ) (z : ℂ) :
    ‖((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)‖ =
      Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ 2 - (2 * (n : ℝ) + 1) * z.im) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
  have hre : ((2 * (n : ℂ) + 1) * Complex.I * z).re = -((2 * (n : ℝ) + 1) * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, ← Real.exp_add]
  congr 1

private lemma norm_theta1_term {q : ℝ} (n : ℤ) (z : ℂ) :
    ‖((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)‖ =
      Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ 2 - (2 * (n : ℝ) + 1) * z.im) := by
  have hneg : ‖(-1 : ℂ) ^ n‖ = 1 := by rw [norm_zpow]; norm_num
  have hcoef : ‖(-Complex.I) * ((-1 : ℂ) ^ n) *
        ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)‖ =
      Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ 2) := by
    calc ‖(-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)‖
        = ‖-Complex.I‖ * ‖(-1 : ℂ) ^ n‖ *
            ‖((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)‖ := by
              rw [norm_mul, norm_mul]
      _ = 1 * 1 * Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ 2) := by
              rw [norm_neg, Complex.norm_I, hneg, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le]
      _ = Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ 2) := by ring
  rw [norm_mul, hcoef, Complex.norm_exp]
  have hre : ((2 * (n : ℂ) + 1) * Complex.I * z).re = -((2 * (n : ℝ) + 1) * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, ← Real.exp_add]
  congr 1

private lemma summable_theta3_terms {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℤ => ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)) := by
  have hc : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_exp_quad_int hc (B := 2 * |z.im|))
  rw [norm_theta3_term]
  apply Real.exp_le_exp.mpr
  have hle : -2 * (n : ℝ) * z.im ≤ (2 * |z.im|) * |(n : ℝ)| := by
    have h1 : -2 * (n : ℝ) * z.im ≤ |2 * (n : ℝ) * z.im| := by
      have h := neg_le_abs (2 * (n : ℝ) * z.im)
      linarith
    have h2 : |2 * (n : ℝ) * z.im| = (2 * |z.im|) * |(n : ℝ)| := by
      rw [abs_mul, abs_mul]
      norm_num
      ring
    linarith
  have h3 : -(-Real.log q) * (n : ℝ) ^ 2 = Real.log q * (n : ℝ) ^ 2 := by ring
  rw [h3]
  linarith

private lemma summable_theta4_terms {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℤ => ((-1 : ℂ) ^ n) *
      ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)) := by
  have hc : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_exp_quad_int hc (B := 2 * |z.im|))
  rw [norm_theta4_term]
  apply Real.exp_le_exp.mpr
  have hle : -2 * (n : ℝ) * z.im ≤ (2 * |z.im|) * |(n : ℝ)| := by
    have h1 : -2 * (n : ℝ) * z.im ≤ |2 * (n : ℝ) * z.im| := by
      have h := neg_le_abs (2 * (n : ℝ) * z.im)
      linarith
    have h2 : |2 * (n : ℝ) * z.im| = (2 * |z.im|) * |(n : ℝ)| := by
      rw [abs_mul, abs_mul]
      norm_num
      ring
    linarith
  have h3 : -(-Real.log q) * (n : ℝ) ^ 2 = Real.log q * (n : ℝ) ^ 2 := by ring
  rw [h3]
  linarith

private lemma summable_theta2_terms {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℤ => ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) := by
  have hc : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_exp_quad_shift_int hc (B := 2 * |z.im|)).mul_left (Real.exp |z.im|))
  rw [norm_theta2_term, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hle : -((2 * (n : ℝ) + 1) * z.im) ≤ (2 * |z.im|) * |(n : ℝ)| + |z.im| := by
    have h1 : -((2 * (n : ℝ) + 1) * z.im) ≤ |(2 * (n : ℝ) + 1) * z.im| := neg_le_abs _
    have h2 : |(2 * (n : ℝ) + 1) * z.im| = |2 * (n : ℝ) + 1| * |z.im| := by
      rw [abs_mul]
    have h3 : |2 * (n : ℝ) + 1| ≤ 2 * |(n : ℝ)| + 1 := by
      calc |2 * (n : ℝ) + 1| ≤ |2 * (n : ℝ)| + |(1 : ℝ)| := abs_add_le _ _
        _ = 2 * |(n : ℝ)| + 1 := by rw [abs_mul]; norm_num
    have h4 : |2 * (n : ℝ) + 1| * |z.im| ≤ (2 * |(n : ℝ)| + 1) * |z.im| :=
      mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    nlinarith
  have h3 : -(-Real.log q) * ((n : ℝ) + 1 / 2) ^ 2 = Real.log q * ((n : ℝ) + 1 / 2) ^ 2 := by
    ring
  rw [h3]
  linarith

private lemma summable_theta1_terms {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℤ => ((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) := by
  have hc : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_exp_quad_shift_int hc (B := 2 * |z.im|)).mul_left (Real.exp |z.im|))
  rw [norm_theta1_term, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hle : -((2 * (n : ℝ) + 1) * z.im) ≤ (2 * |z.im|) * |(n : ℝ)| + |z.im| := by
    have h1 : -((2 * (n : ℝ) + 1) * z.im) ≤ |(2 * (n : ℝ) + 1) * z.im| := neg_le_abs _
    have h2 : |(2 * (n : ℝ) + 1) * z.im| = |2 * (n : ℝ) + 1| * |z.im| := by
      rw [abs_mul]
    have h3 : |2 * (n : ℝ) + 1| ≤ 2 * |(n : ℝ)| + 1 := by
      calc |2 * (n : ℝ) + 1| ≤ |2 * (n : ℝ)| + |(1 : ℝ)| := abs_add_le _ _
        _ = 2 * |(n : ℝ)| + 1 := by rw [abs_mul]; norm_num
    have h4 : |2 * (n : ℝ) + 1| * |z.im| ≤ (2 * |(n : ℝ)| + 1) * |z.im| :=
      mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    nlinarith
  have h3 : -(-Real.log q) * ((n : ℝ) + 1 / 2) ^ 2 = Real.log q * ((n : ℝ) + 1 / 2) ^ 2 := by
    ring
  rw [h3]
  linarith

/-! ### Signs of `(-1)^n` for integer `n` -/

private lemma neg_one_zpow_neg (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1) ^ n := by
  rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
  have h : Even (-n) ↔ Even n := by
    rw [Int.even_iff, Int.even_iff]
    omega
  by_cases hn : Even n
  · simp [hn, h.mpr hn]
  · simp [hn, h]

private lemma neg_one_zpow_neg_sub_one (n : ℤ) : (-1 : ℂ) ^ (-n - 1) = -((-1) ^ n) := by
  rw [show -n - 1 = -(n + 1) by ring, neg_one_zpow_neg, neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
  have h : Even (n + 1) ↔ ¬ Even n := by
    rw [Int.even_iff, Int.even_iff]
    omega
  by_cases hn : Even n
  · have h1 : ¬ Even (n + 1) := fun hc => (h.mp hc) hn
    simp [hn, h1]
  · have h1 : Even (n + 1) := h.mpr hn
    simp [hn, h1]

private lemma neg_one_zpow_add_one (n : ℤ) : (-1 : ℂ) ^ (n + 1) = -((-1) ^ n) := by
  rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
  have h : Even (n + 1) ↔ ¬ Even n := by
    rw [Int.even_iff, Int.even_iff]
    omega
  by_cases hn : Even n
  · have h1 : ¬ Even (n + 1) := fun hc => (h.mp hc) hn
    simp [hn, h1]
  · have h1 : Even (n + 1) := h.mpr hn
    simp [hn, h1]

/-! ### Parity: `theta1` is odd, `theta4` is even -/

theorem theta1_neg {q : ℝ} (hq0 : 0 < q) (z : ℂ) : theta1 (-z) q = -theta1 z q := by
  rw [theta1_eq_exp_tsum hq0 (-z), theta1_eq_exp_tsum hq0 z]
  simp only [neg_neg]
  set f : ℤ → ℂ := fun n => ((-Complex.I) * ((-1 : ℂ) ^ n) *
      ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) with hf
  have h1 : (∑' n : ℤ, ((-Complex.I) * ((-1 : ℂ) ^ n) *
      ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * (-z))) =
      ∑' n : ℤ, -f (-n - 1) := by
    refine tsum_congr fun n => ?_
    simp only [hf]
    have hsq : (((-n - 1 : ℤ) : ℝ) + 1 / 2) = -((n : ℝ) + 1 / 2) := by push_cast; ring
    have hexp : (2 * ((-n - 1 : ℤ) : ℂ) + 1) * Complex.I * z =
        (2 * (n : ℂ) + 1) * Complex.I * (-z) := by push_cast; ring
    rw [hsq, neg_one_zpow_neg_sub_one, hexp]
    have hsq2 : (-((n : ℝ) + 1 / 2)) ^ (2 : ℕ) = ((n : ℝ) + 1 / 2) ^ (2 : ℕ) := by ring
    rw [hsq2]
    ring
  have h2 : ∑' n : ℤ, f (-n - 1) = ∑' n : ℤ, f n := by
    let e : ℤ ≃ ℤ := (Equiv.addRight (1 : ℤ)).trans (Equiv.neg ℤ)
    have he : ∀ n : ℤ, e n = -n - 1 := by
      intro n
      simp [e]
      omega
    have h := Equiv.tsum_eq e f
    have h' : ∑' n : ℤ, f (e n) = ∑' n : ℤ, f (-n - 1) :=
      tsum_congr fun n => by rw [he n]
    rw [h'] at h
    exact h
  rw [h1, tsum_neg, h2]

theorem theta1_zero {q : ℝ} (hq0 : 0 < q) : theta1 0 q = 0 := by
  have h := theta1_neg hq0 (0 : ℂ)
  simp only [neg_zero] at h
  have h2 : (2 : ℂ) * theta1 0 q = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem theta4_neg {q : ℝ} (hq0 : 0 < q) (z : ℂ) : theta4 (-z) q = theta4 z q := by
  rw [theta4_eq_exp_tsum hq0 (-z), theta4_eq_exp_tsum hq0 z]
  simp only [neg_neg]
  set f : ℤ → ℂ := fun n => ((-1 : ℂ) ^ n) *
      ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * z) with hf
  have h1 : (fun n : ℤ => ((-1 : ℂ) ^ n) *
      ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * (-z))) = fun n : ℤ => f (-n) := by
    funext n
    simp only [hf]
    have hcast : ((-n : ℤ) : ℂ) = -(n : ℂ) := by push_cast; ring
    have hsquare : ((-n : ℤ) : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by push_cast; ring_nf
    rw [neg_one_zpow_neg, hcast, hsquare]
    ring_nf
  rw [h1]
  have h := Equiv.tsum_eq (Equiv.neg ℤ) f
  exact h

/-! ### Conjugation symmetry of the theta functions -/

theorem theta3_conj {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    starRingEnd ℂ (theta3 z q) = theta3 (starRingEnd ℂ z) q := by
  rw [theta3_eq_exp_tsum hq0, theta3_eq_exp_tsum hq0, Complex.conj_tsum]
  simp only [neg_neg]
  trans ∑' n : ℤ, ((Real.exp (Real.log q * ((-n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp (2 * ((-n : ℤ) : ℂ) * Complex.I * starRingEnd ℂ z)
  · refine tsum_congr fun n => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * (n : ℂ) * Complex.I * z) =
        2 * ((-n : ℤ) : ℂ) * Complex.I * starRingEnd ℂ z := by
      simp only [map_mul, map_ofNat, map_intCast, Complex.conj_I]
      push_cast
      ring
    rw [hconj]
    have hsquare : ((-n : ℤ) : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by push_cast; ring
    rw [hsquare]
  · have h := Equiv.tsum_eq (Equiv.neg ℤ)
        (fun n : ℤ => ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
          Complex.exp (2 * (n : ℂ) * Complex.I * starRingEnd ℂ z))
    simpa [Equiv.neg_apply] using h

theorem theta4_conj {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    starRingEnd ℂ (theta4 z q) = theta4 (starRingEnd ℂ z) q := by
  rw [theta4_eq_exp_tsum hq0, theta4_eq_exp_tsum hq0, Complex.conj_tsum]
  simp only [neg_neg]
  trans ∑' n : ℤ, ((-1 : ℂ) ^ (-n)) *
      ((Real.exp (Real.log q * ((-n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * ((-n : ℤ) : ℂ) * Complex.I * starRingEnd ℂ z)
  · refine tsum_congr fun n => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * (n : ℂ) * Complex.I * z) =
        2 * ((-n : ℤ) : ℂ) * Complex.I * starRingEnd ℂ z := by
      simp only [map_mul, map_ofNat, map_intCast, Complex.conj_I]
      push_cast
      ring
    have hneg : starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
      rw [neg_one_zpow_eq_ite]
      split_ifs <;> simp
    rw [hneg, neg_one_zpow_neg n, hconj]
    have hsquare : ((-n : ℤ) : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by push_cast; ring
    rw [hsquare]
  · have h := Equiv.tsum_eq (Equiv.neg ℤ)
        (fun n : ℤ => ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
            Complex.exp (2 * (n : ℂ) * Complex.I * starRingEnd ℂ z))
    exact h

theorem theta2_conj {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    starRingEnd ℂ (theta2 z q) = theta2 (starRingEnd ℂ z) q := by
  rw [theta2_eq_exp_tsum hq0, theta2_eq_exp_tsum hq0, Complex.conj_tsum]
  simp only [neg_neg]
  trans ∑' n : ℤ, ((Real.exp (Real.log q * (((-n - 1 : ℤ) : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp ((2 * ((-n - 1 : ℤ) : ℂ) + 1) * Complex.I * starRingEnd ℂ z)
  · refine tsum_congr fun n => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ ((2 * (n : ℂ) + 1) * Complex.I * z) =
        (2 * ((-n - 1 : ℤ) : ℂ) + 1) * Complex.I * starRingEnd ℂ z := by
      simp only [map_mul, map_add, map_one, map_ofNat, map_intCast, Complex.conj_I]
      push_cast
      ring
    rw [hconj]
    have hsquare : (((-n - 1 : ℤ) : ℝ) + 1 / 2) ^ (2 : ℕ) = ((n : ℝ) + 1 / 2) ^ (2 : ℕ) := by
      have h1 : (((-n - 1 : ℤ) : ℝ) + 1 / 2) = -((n : ℝ) + 1 / 2) := by push_cast; ring
      rw [h1]
      ring
    rw [hsquare]
  · let e : ℤ ≃ ℤ := (Equiv.addRight (1 : ℤ)).trans (Equiv.neg ℤ)
    have he : ∀ n : ℤ, e n = -n - 1 := by intro n; simp [e]; omega
    have h := Equiv.tsum_eq e
        (fun n : ℤ => ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
          Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * starRingEnd ℂ z))
    have h' : ∑' n : ℤ, ((Real.exp (Real.log q * ((e n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (e n : ℂ) + 1) * Complex.I * starRingEnd ℂ z) =
        ∑' n : ℤ, ((Real.exp (Real.log q * (((-n - 1 : ℤ) : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
          Complex.exp ((2 * ((-n - 1 : ℤ) : ℂ) + 1) * Complex.I * starRingEnd ℂ z) := by
      refine tsum_congr fun n => ?_
      rw [he n]
    rw [h'] at h
    exact h

theorem theta1_conj {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    starRingEnd ℂ (theta1 z q) = theta1 (starRingEnd ℂ z) q := by
  rw [theta1_eq_exp_tsum hq0, theta1_eq_exp_tsum hq0, Complex.conj_tsum]
  simp only [neg_neg]
  trans ∑' n : ℤ, ((-Complex.I) * ((-1 : ℂ) ^ (-n - 1)) *
      ((Real.exp (Real.log q * (((-n - 1 : ℤ) : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * ((-n - 1 : ℤ) : ℂ) + 1) * Complex.I * starRingEnd ℂ z)
  · refine tsum_congr fun n => ?_
    rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ ((2 * (n : ℂ) + 1) * Complex.I * z) =
        (2 * ((-n - 1 : ℤ) : ℂ) + 1) * Complex.I * starRingEnd ℂ z := by
      simp only [map_mul, map_add, map_one, map_ofNat, map_intCast, Complex.conj_I]
      push_cast
      ring
    have hnegi : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
    have hneg : starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
      rw [neg_one_zpow_eq_ite]
      split_ifs <;> simp
    rw [hnegi, hneg, neg_one_zpow_neg_sub_one n, hconj]
    have hsquare : (((-n - 1 : ℤ) : ℝ) + 1 / 2) ^ (2 : ℕ) = ((n : ℝ) + 1 / 2) ^ (2 : ℕ) := by
      have h1 : (((-n - 1 : ℤ) : ℝ) + 1 / 2) = -((n : ℝ) + 1 / 2) := by push_cast; ring
      rw [h1]
      ring
    rw [hsquare]
    ring
  · let e : ℤ ≃ ℤ := (Equiv.addRight (1 : ℤ)).trans (Equiv.neg ℤ)
    have he : ∀ n : ℤ, e n = -n - 1 := by intro n; simp [e]; omega
    have h := Equiv.tsum_eq e
        (fun n : ℤ => ((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
            Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * starRingEnd ℂ z))
    have h' : ∑' n : ℤ, ((-Complex.I) * ((-1 : ℂ) ^ (e n)) *
        ((Real.exp (Real.log q * ((e n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
          Complex.exp ((2 * (e n : ℂ) + 1) * Complex.I * starRingEnd ℂ z) =
        ∑' n : ℤ, ((-Complex.I) * ((-1 : ℂ) ^ (-n - 1)) *
          ((Real.exp (Real.log q * (((-n - 1 : ℤ) : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
            Complex.exp ((2 * ((-n - 1 : ℤ) : ℂ) + 1) * Complex.I * starRingEnd ℂ z) := by
      refine tsum_congr fun n => ?_
      rw [he n]
    rw [h'] at h
    exact h

/-! ### Shifts by `π` and by the imaginary half-period `i(-log q)/2` -/

theorem theta4_add_pi {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    theta4 (z + Real.pi) q = theta4 z q := by
  rw [theta4_eq_exp_tsum hq0, theta4_eq_exp_tsum hq0]
  simp only [neg_neg]
  refine tsum_congr fun n => ?_
  have hsplit : 2 * (n : ℂ) * Complex.I * (z + (Real.pi : ℂ)) =
      2 * (n : ℂ) * Complex.I * z + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [hsplit, Complex.exp_add]
  have h1 : Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    simp
  rw [h1, mul_one]

theorem theta1_add_pi {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    theta1 (z + Real.pi) q = -theta1 z q := by
  rw [theta1_eq_exp_tsum hq0, theta1_eq_exp_tsum hq0]
  simp only [neg_neg]
  have hterm : ∀ n : ℤ,
      ((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * (z + (Real.pi : ℂ))) =
      - (((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) := by
    intro n
    have hsplit : (2 * (n : ℂ) + 1) * Complex.I * (z + (Real.pi : ℂ)) =
        (2 * (n : ℂ) + 1) * Complex.I * z +
          ((Real.pi : ℂ) * Complex.I + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_add]
    have h1 : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    have h2 : Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
      simp
    rw [h1, h2, mul_one]
    ring
  rw [tsum_congr hterm, tsum_neg]

private lemma ofReal_rpow_eq_exp {q : ℝ} (hq0 : 0 < q) (x : ℝ) :
    ((q ^ x : ℝ) : ℂ) = ((Real.exp (Real.log q * x) : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos hq0]


theorem theta1_add_half_tau {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    theta1 (z + Complex.I * (-(Real.log q : ℂ) / 2)) q =
      Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * z) * theta4 z q := by
  rw [theta1_eq_exp_tsum hq0, theta4_eq_exp_tsum hq0]
  simp only [neg_neg]
  have hterm : ∀ n : ℤ,
      ((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * (z + Complex.I * (-(Real.log q : ℂ) / 2))) =
      (Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * z)) *
        (((-1 : ℂ) ^ (n + 1)) *
          ((Real.exp (Real.log q * (((n + 1 : ℤ) : ℝ)) ^ (2 : ℕ)) : ℝ) : ℂ) *
            Complex.exp (2 * (((n + 1 : ℤ) : ℂ)) * Complex.I * z)) := by
    intro n
    set A : ℂ := ((Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ) : ℝ) : ℂ) with hA
    set D : ℂ := ((Real.log q * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) with hD
    set E : ℂ := ((Real.log q * (((n + 1 : ℤ) : ℝ)) ^ (2 : ℕ) : ℝ) : ℂ) with hE_def
    set Cc : ℂ := (2 * (n : ℂ) + 1) * Complex.I * z with hCc
    have hα : (2 * (n : ℂ) + 1) * Complex.I * (z + Complex.I * (-(Real.log q : ℂ) / 2)) =
        Cc + D := by
      rw [hCc, hD]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hL1 : ((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * (z + Complex.I * (-(Real.log q : ℂ) / 2))) =
        (-Complex.I) * ((-1 : ℂ) ^ n) * (Complex.exp A * (Complex.exp Cc * Complex.exp D)) := by
      rw [hα, Complex.exp_add, Complex.ofReal_exp, ← hA]
      ring
    have hmerge : Complex.exp A * (Complex.exp Cc * Complex.exp D) =
        ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (E + Cc) := by
      rw [show Complex.exp A * (Complex.exp Cc * Complex.exp D) =
          Complex.exp A * Complex.exp Cc * Complex.exp D by ring, ← Complex.exp_add, ← Complex.exp_add]
      have hexp : A + Cc + D = ((Real.log q * (-(1 / 4 : ℝ)) : ℝ) : ℂ) + (E + Cc) := by
        rw [hA, hD, hE_def, hCc]
        push_cast
        ring
      rw [hexp, Complex.exp_add, ← Complex.ofReal_exp,
        show ((Real.exp (Real.log q * (-(1 / 4 : ℝ))) : ℝ) : ℂ) = ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) from
          (ofReal_rpow_eq_exp hq0 (-(1 / 4 : ℝ))).symm]
    have hL2 : (-Complex.I) * ((-1 : ℂ) ^ n) * (Complex.exp A * (Complex.exp Cc * Complex.exp D)) =
        (-Complex.I) * ((-1 : ℂ) ^ n) * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (E + Cc) := by
      rw [hmerge]
      ring
    have hR1 : Complex.exp (-Complex.I * z) *
        (Complex.exp E * Complex.exp (2 * (((n + 1 : ℤ) : ℂ)) * Complex.I * z)) =
        Complex.exp (E + Cc) := by
      rw [show Complex.exp (-Complex.I * z) *
            (Complex.exp E * Complex.exp (2 * (((n + 1 : ℤ) : ℂ)) * Complex.I * z)) =
          Complex.exp (-Complex.I * z) * Complex.exp E *
            Complex.exp (2 * (((n + 1 : ℤ) : ℂ)) * Complex.I * z) by ring,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hCc, hE_def]
      push_cast
      ring
    have hR : (Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * z)) *
        (((-1 : ℂ) ^ (n + 1)) *
          ((Real.exp (Real.log q * (((n + 1 : ℤ) : ℝ)) ^ (2 : ℕ)) : ℝ) : ℂ) *
            Complex.exp (2 * (((n + 1 : ℤ) : ℂ)) * Complex.I * z)) =
        Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (n + 1)) *
          Complex.exp (E + Cc) := by
      rw [show ((Real.exp (Real.log q * (((n + 1 : ℤ) : ℝ)) ^ (2 : ℕ)) : ℝ) : ℂ) = Complex.exp E from by
        rw [hE_def, Complex.ofReal_exp]]
      rw [show Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * z) *
          (((-1 : ℂ) ^ (n + 1)) * Complex.exp E *
            Complex.exp (2 * (((n + 1 : ℤ) : ℂ)) * Complex.I * z)) =
          Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (n + 1)) *
            (Complex.exp (-Complex.I * z) *
              (Complex.exp E * Complex.exp (2 * (((n + 1 : ℤ) : ℂ)) * Complex.I * z))) by ring]
      rw [hR1]
    rw [hL1, hL2, hR, neg_one_zpow_add_one n]
    ring
  rw [tsum_congr hterm, tsum_mul_left]
  have hre : ∑' n : ℤ, ((-1 : ℂ) ^ (n + 1)) *
      ((Real.exp (Real.log q * (((n + 1 : ℤ) : ℝ)) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (((n + 1 : ℤ) : ℂ)) * Complex.I * z) =
      ∑' m : ℤ, ((-1 : ℂ) ^ m) *
        ((Real.exp (Real.log q * (m : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
          Complex.exp (2 * (m : ℂ) * Complex.I * z) :=
    Equiv.tsum_eq (Equiv.addRight (1 : ℤ))
      (fun m : ℤ => ((-1 : ℂ) ^ m) *
        ((Real.exp (Real.log q * (m : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
          Complex.exp (2 * (m : ℂ) * Complex.I * z))
  rw [hre]

theorem theta4_add_half_tau {q : ℝ} (hq0 : 0 < q) (z : ℂ) :
    theta4 (z + Complex.I * (-(Real.log q : ℂ) / 2)) q =
      Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * z) * theta1 z q := by
  rw [theta4_eq_exp_tsum hq0, theta1_eq_exp_tsum hq0]
  simp only [neg_neg]
  have hterm : ∀ n : ℤ,
      ((-1 : ℂ) ^ n) * ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * (z + Complex.I * (-(Real.log q : ℂ) / 2))) =
      (Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * z)) *
        (((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
            Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) := by
    intro n
    set A0 : ℂ := ((Real.log q * (n : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) with hA0
    set D0 : ℂ := ((Real.log q * (n : ℝ) : ℝ) : ℂ) with hD0
    set E0 : ℂ := ((Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ) : ℝ) : ℂ) with hE0
    set C0 : ℂ := (2 * (n : ℂ)) * Complex.I * z with hC0
    have hα : 2 * (n : ℂ) * Complex.I * (z + Complex.I * (-(Real.log q : ℂ) / 2)) = C0 + D0 := by
      rw [hC0, hD0]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hL1 : ((-1 : ℂ) ^ n) * ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * (z + Complex.I * (-(Real.log q : ℂ) / 2))) =
        (-1 : ℂ) ^ n * (Complex.exp A0 * (Complex.exp C0 * Complex.exp D0)) := by
      rw [hα, Complex.exp_add, Complex.ofReal_exp, ← hA0]
      ring
    have hmerge : Complex.exp A0 * (Complex.exp C0 * Complex.exp D0) =
        ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (E0 + C0) := by
      rw [show Complex.exp A0 * (Complex.exp C0 * Complex.exp D0) =
          Complex.exp A0 * Complex.exp C0 * Complex.exp D0 by ring, ← Complex.exp_add, ← Complex.exp_add]
      have hexp : A0 + C0 + D0 = ((Real.log q * (-(1 / 4 : ℝ)) : ℝ) : ℂ) + (E0 + C0) := by
        rw [hA0, hD0, hE0, hC0]
        push_cast
        ring
      rw [hexp, Complex.exp_add, ← Complex.ofReal_exp,
        show ((Real.exp (Real.log q * (-(1 / 4 : ℝ))) : ℝ) : ℂ) = ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) from
          (ofReal_rpow_eq_exp hq0 (-(1 / 4 : ℝ))).symm]
    have hL2 : (-1 : ℂ) ^ n * (Complex.exp A0 * (Complex.exp C0 * Complex.exp D0)) =
        (-1 : ℂ) ^ n * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (E0 + C0) := by
      rw [hmerge]
      ring
    have hR1 : Complex.exp (-Complex.I * z) *
        (Complex.exp E0 * Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) =
        Complex.exp (E0 + C0) := by
      rw [show Complex.exp (-Complex.I * z) *
            (Complex.exp E0 * Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) =
          Complex.exp (-Complex.I * z) * Complex.exp E0 *
            Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) by ring,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hE0, hC0]
      push_cast
      ring
    have hR : (Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * z)) *
        (((-Complex.I) * ((-1 : ℂ) ^ n) *
          ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
            Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) =
        Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (-Complex.I) * ((-1 : ℂ) ^ n) *
          Complex.exp (E0 + C0) := by
      rw [show ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) = Complex.exp E0 from by
        rw [hE0, Complex.ofReal_exp]]
      rw [show Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * z) *
          ((-Complex.I) * (-1 : ℂ) ^ n * Complex.exp E0 *
            Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) =
          Complex.I * ((q ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (-Complex.I) * ((-1 : ℂ) ^ n) *
            (Complex.exp (-Complex.I * z) *
              (Complex.exp E0 * Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z))) by ring]
      rw [hR1]
    rw [hL1, hL2, hR]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [tsum_congr hterm, tsum_mul_left]


/-! ### Jacobi triple product for `theta4`, strip non-vanishing and positivity -/

private lemma complex_q_pow_natAbs_sq {q : ℝ} (hq0 : 0 < q) (m : ℤ) :
    (q : ℂ) ^ (m.natAbs ^ 2) = ((Real.exp (Real.log q * (m : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow]
  have hsq : ((m.natAbs ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by
    simp
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, hsq]

theorem theta4_triple_product {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    theta4 z q = ∏' n : ℕ, (1 - (q : ℂ) ^ (2 * n + 2)) *
      (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (2 * Complex.I * z)) *
      (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * z)) := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact hq1
  have hw : -Complex.exp (2 * Complex.I * z) ≠ 0 := by simp
  have ht := jacobi_triple_product (q := (q : ℂ)) (w := -Complex.exp (2 * Complex.I * z)) hq hw
  rw [theta4_eq_exp_tsum hq0]
  simp only [neg_neg]
  have htsum : (∑' m : ℤ, ((-1 : ℂ) ^ m) *
        ((Real.exp (Real.log q * (m : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
          Complex.exp (2 * (m : ℂ) * Complex.I * z)) =
      ∑' m : ℤ, (-Complex.exp (2 * Complex.I * z)) ^ m * (q : ℂ) ^ (m.natAbs ^ 2) := by
    refine tsum_congr fun m => ?_
    rw [complex_q_pow_natAbs_sq hq0 m]
    have hneg : -Complex.exp (2 * Complex.I * z) = (-1) * Complex.exp (2 * Complex.I * z) := by
      ring
    rw [hneg, mul_zpow, ← Complex.exp_int_mul]
    have hexp : (m : ℂ) * (2 * Complex.I * z) = 2 * (m : ℂ) * Complex.I * z := by ring
    rw [hexp]
    ring
  rw [htsum, ← ht]
  refine tprod_congr fun n => ?_
  have hpow : (q : ℂ) ^ (2 * (n + 1)) = (q : ℂ) ^ (2 * n + 2) := by
    congr 1
  have hinv : (-Complex.exp (2 * Complex.I * z))⁻¹ = -Complex.exp (-2 * Complex.I * z) := by
    rw [inv_neg, ← Complex.exp_neg]
    congr 1
    ring_nf
  rw [hinv, hpow]
  ring_nf

private lemma theta4_factor_norm_sub_one_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) (n : ℕ) :
    ‖(1 - (q : ℂ) ^ (2 * n + 2)) *
        (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (2 * Complex.I * z)) *
        (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * z)) - 1‖ ≤
      7 * Real.exp (2 * |z.im|) ^ 2 * (q * (q ^ 2) ^ n) := by
  set E : ℝ := Real.exp (2 * |z.im|) with hE
  have hE1 : 1 ≤ E := by
    rw [hE]
    exact Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * |z.im|)
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one hE1
  set R : ℝ := q * (q ^ 2) ^ n with hR
  have hRpos : 0 < R := by rw [hR]; positivity
  have hRle1 : R ≤ 1 := by
    have h1 : q ^ 2 ≤ 1 := by nlinarith
    have h2 : (q ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg q) h1
    rw [hR]
    nlinarith
  have hR_eq : R = q ^ (2 * n + 1) := by
    rw [hR, ← pow_mul, ← pow_succ']
  have hqnorm : ∀ k : ℕ, ‖(q : ℂ) ^ k‖ = q ^ k := by
    intro k
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  set a : ℂ := (q : ℂ) ^ (2 * n + 2) with ha
  set b1 : ℂ := (q : ℂ) ^ (2 * n + 1) * Complex.exp (2 * Complex.I * z) with hb1
  set b2 : ℂ := (q : ℂ) ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * z) with hb2
  have ha_norm : ‖a‖ = q * R := by
    rw [ha, hqnorm, show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ, hR_eq, mul_comm]
  have ha_le : ‖a‖ ≤ R := by
    rw [ha_norm]
    nlinarith [hRpos, hq0, hq1]
  have hb1_norm : ‖b1‖ = R * Real.exp (-2 * z.im) := by
    rw [hb1, norm_mul, hqnorm, hR_eq, Complex.norm_exp]
    have hre : (2 * Complex.I * z).re = -2 * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
  have hb1_le : ‖b1‖ ≤ R * E := by
    rw [hb1_norm, hE]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hRpos.le
    linarith [neg_le_abs z.im]
  have hb2_norm : ‖b2‖ = R * Real.exp (2 * z.im) := by
    rw [hb2, norm_mul, hqnorm, hR_eq, Complex.norm_exp]
    have hre : (-2 * Complex.I * z).re = 2 * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
  have hb2_le : ‖b2‖ ≤ R * E := by
    rw [hb2_norm, hE]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hRpos.le
    linarith [le_abs_self z.im]
  have hgoal : (1 - (q : ℂ) ^ (2 * n + 2)) *
        (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (2 * Complex.I * z)) *
        (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * z)) - 1 =
      (1 - a) * (1 - b1) * (1 - b2) - 1 := by rw [ha, hb1, hb2]
  rw [hgoal]
  have hdecomp : (1 - a) * (1 - b1) * (1 - b2) - 1 =
      -(a + b1 + b2) + (a * b1 + a * b2 + b1 * b2) - a * b1 * b2 := by ring
  rw [hdecomp]
  have h1 : ‖-(a + b1 + b2) + (a * b1 + a * b2 + b1 * b2) - a * b1 * b2‖ ≤
      ‖-(a + b1 + b2) + (a * b1 + a * b2 + b1 * b2)‖ + ‖a * b1 * b2‖ :=
    norm_sub_le _ _
  have h2 : ‖-(a + b1 + b2) + (a * b1 + a * b2 + b1 * b2)‖ ≤
      ‖-(a + b1 + b2)‖ + ‖a * b1 + a * b2 + b1 * b2‖ := norm_add_le _ _
  have h3 : ‖a * b1 + a * b2 + b1 * b2‖ ≤ ‖a * b1‖ + ‖a * b2‖ + ‖b1 * b2‖ := by
    have ha1 := norm_add_le (a * b1 + a * b2) (b1 * b2)
    have ha2 := norm_add_le (a * b1) (a * b2)
    linarith
  have h4 : ‖a + b1 + b2‖ ≤ ‖a‖ + ‖b1‖ + ‖b2‖ := by
    have ha1 := norm_add_le (a + b1) b2
    have ha2 := norm_add_le a b1
    linarith
  have h5 : ‖a * b1‖ = ‖a‖ * ‖b1‖ := norm_mul _ _
  have h6 : ‖a * b2‖ = ‖a‖ * ‖b2‖ := norm_mul _ _
  have h7 : ‖b1 * b2‖ = ‖b1‖ * ‖b2‖ := norm_mul _ _
  have h8 : ‖a * b1 * b2‖ = ‖a‖ * ‖b1‖ * ‖b2‖ := by rw [norm_mul, norm_mul]
  rw [norm_neg] at h2
  have htri : ‖-(a + b1 + b2) + (a * b1 + a * b2 + b1 * b2) - a * b1 * b2‖ ≤
      ‖a‖ + ‖b1‖ + ‖b2‖ + ‖a‖ * ‖b1‖ + ‖a‖ * ‖b2‖ + ‖b1‖ * ‖b2‖ + ‖a‖ * ‖b1‖ * ‖b2‖ := by
    have h1' := h1
    rw [h8] at h1'
    have h3' := h3
    rw [h5, h6, h7] at h3'
    linarith [h1', h2, h3', h4]
  have hE2 : 1 ≤ E ^ 2 := by nlinarith [hE1]
  have hE_le_E2 : E ≤ E ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hE1) (sub_nonneg.mpr hE1)]
  have hRR : R * R ≤ R := by
    nlinarith [mul_nonneg hRpos.le (sub_nonneg.mpr hRle1)]
  have hR1 : R ≤ R * E ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hE2 hRpos.le
    simpa using h
  have hRE2 : R * E ≤ R * E ^ 2 := mul_le_mul_of_nonneg_left hE_le_E2 hRpos.le
  have hA : ‖a‖ ≤ R * E ^ 2 := le_trans ha_le hR1
  have hB1 : ‖b1‖ ≤ R * E ^ 2 := le_trans hb1_le hRE2
  have hB2 : ‖b2‖ ≤ R * E ^ 2 := le_trans hb2_le hRE2
  have hAB1' : ‖a‖ * ‖b1‖ ≤ R * E := by
    have hh : ‖a‖ * ‖b1‖ ≤ R * (R * E) := mul_le_mul ha_le hb1_le (norm_nonneg _) hRpos.le
    have h1 : R * (R * E) ≤ R * E := by
      calc R * (R * E) = (R * R) * E := by ring
        _ ≤ R * E := mul_le_mul_of_nonneg_right hRR (by positivity)
    linarith
  have hAB2' : ‖a‖ * ‖b2‖ ≤ R * E := by
    have hh : ‖a‖ * ‖b2‖ ≤ R * (R * E) := mul_le_mul ha_le hb2_le (norm_nonneg _) hRpos.le
    have h1 : R * (R * E) ≤ R * E := by
      calc R * (R * E) = (R * R) * E := by ring
        _ ≤ R * E := mul_le_mul_of_nonneg_right hRR (by positivity)
    linarith
  have hAB1 : ‖a‖ * ‖b1‖ ≤ R * E ^ 2 := le_trans hAB1' hRE2
  have hAB2 : ‖a‖ * ‖b2‖ ≤ R * E ^ 2 := le_trans hAB2' hRE2
  have hBB : ‖b1‖ * ‖b2‖ ≤ R * E ^ 2 := by
    have hh : ‖b1‖ * ‖b2‖ ≤ (R * E) * (R * E) :=
      mul_le_mul hb1_le hb2_le (norm_nonneg _) (by positivity)
    have h1 : (R * E) * (R * E) ≤ R * E ^ 2 := by
      have h2 : (R * E) * (R * E) = (R * R) * E ^ 2 := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right hRR (by positivity)
    linarith
  have hABB : ‖a‖ * ‖b1‖ * ‖b2‖ ≤ R * E ^ 2 := by
    have hh : ‖a‖ * ‖b1‖ * ‖b2‖ ≤ (R * E) * (R * E) :=
      mul_le_mul hAB1' hb2_le (norm_nonneg _) (by positivity)
    have h1 : (R * E) * (R * E) ≤ R * E ^ 2 := by
      have h2 : (R * E) * (R * E) = (R * R) * E ^ 2 := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right hRR (by positivity)
    linarith
  have hsum_le : ‖a‖ + ‖b1‖ + ‖b2‖ + ‖a‖ * ‖b1‖ + ‖a‖ * ‖b2‖ + ‖b1‖ * ‖b2‖ +
      ‖a‖ * ‖b1‖ * ‖b2‖ ≤ 7 * (R * E ^ 2) := by linarith
  calc ‖-(a + b1 + b2) + (a * b1 + a * b2 + b1 * b2) - a * b1 * b2‖
      ≤ ‖a‖ + ‖b1‖ + ‖b2‖ + ‖a‖ * ‖b1‖ + ‖a‖ * ‖b2‖ + ‖b1‖ * ‖b2‖ + ‖a‖ * ‖b1‖ * ‖b2‖ :=
        htri
    _ ≤ 7 * (R * E ^ 2) := hsum_le
    _ = 7 * E ^ 2 * R := by ring

private lemma summable_norm_theta4_factors {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℕ => ‖(1 - (q : ℂ) ^ (2 * n + 2)) *
      (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (2 * Complex.I * z)) *
      (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * z)) - 1‖) := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hgeom : Summable (fun n : ℕ => 7 * Real.exp (2 * |z.im|) ^ 2 * (q * (q ^ 2) ^ n)) := by
    have h := (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left
      (7 * Real.exp (2 * |z.im|) ^ 2 * q)
    exact h.congr fun n => by ring
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => theta4_factor_norm_sub_one_le hq0 hq1 z n) hgeom

private lemma theta4_factor_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : |z.im| < -(1 / 2) * Real.log q) (n : ℕ) :
    (1 - (q : ℂ) ^ (2 * n + 2)) *
      (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (2 * Complex.I * z)) *
      (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * z)) ≠ 0 := by
  have hlogneg : Real.log q < 0 := Real.log_neg hq0 hq1
  rw [mul_ne_zero_iff, mul_ne_zero_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    have heq : (q : ℂ) ^ (2 * n + 2) = 1 := by linear_combination -h
    have hlt : q ^ (2 * n + 2) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have hn : ‖(q : ℂ) ^ (2 * n + 2)‖ = 1 := by rw [heq, norm_one]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hn
    linarith
  · intro h
    have heq : (q : ℂ) ^ (2 * n + 1) * Complex.exp (2 * Complex.I * z) = 1 := by
      linear_combination -h
    have hnorm : ‖(q : ℂ) ^ (2 * n + 1) * Complex.exp (2 * Complex.I * z)‖ = 1 := by
      rw [heq, norm_one]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, Complex.norm_exp] at hnorm
    have hre : (2 * Complex.I * z).re = -2 * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre] at hnorm
    have hqexp : q ^ (2 * n + 1) = Real.exp (((2 * n + 1 : ℕ) : ℝ) * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log hq0]
    rw [hqexp, ← Real.exp_add] at hnorm
    have hzero : ((2 * n + 1 : ℕ) : ℝ) * Real.log q + -2 * z.im = 0 := by
      have h := congrArg Real.log hnorm
      simpa using h
    have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
    have hle : ((2 * n + 1 : ℕ) : ℝ) * Real.log q ≤ Real.log q := by nlinarith
    have hzlt : (1 / 2) * Real.log q < z.im := by
      have := (abs_lt.mp hz).1
      linarith
    linarith
  · intro h
    have heq : (q : ℂ) ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * z) = 1 := by
      linear_combination -h
    have hnorm : ‖(q : ℂ) ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * z)‖ = 1 := by
      rw [heq, norm_one]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, Complex.norm_exp] at hnorm
    have hre : (-2 * Complex.I * z).re = 2 * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre] at hnorm
    have hqexp : q ^ (2 * n + 1) = Real.exp (((2 * n + 1 : ℕ) : ℝ) * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log hq0]
    rw [hqexp, ← Real.exp_add] at hnorm
    have hzero : ((2 * n + 1 : ℕ) : ℝ) * Real.log q + 2 * z.im = 0 := by
      have h := congrArg Real.log hnorm
      simpa using h
    have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
    have hle : ((2 * n + 1 : ℕ) : ℝ) * Real.log q ≤ Real.log q := by nlinarith
    have hzlt : z.im < -(1 / 2) * Real.log q := (abs_lt.mp hz).2
    linarith

theorem theta4_ne_zero_on_strip {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : |z.im| < -(1 / 2) * Real.log q) : theta4 z q ≠ 0 := by
  rw [theta4_triple_product hq0 hq1 z]
  have hs := summable_norm_theta4_factors hq0 hq1 z
  have h := tprod_one_add_ne_zero_of_summable (f := fun n : ℕ =>
      (1 - (q : ℂ) ^ (2 * n + 2)) *
        (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (2 * Complex.I * z)) *
        (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * z)) - 1)
    (fun n => by
      have := theta4_factor_ne_zero hq0 hq1 hz n
      simpa using this) hs
  simpa using h

/-! ### Positivity of `theta2 0 q`, `theta3 0 q`, `theta4 0 q` -/

private lemma theta3_zero_re {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (theta3 0 q).re = ∑' n : ℤ, Real.exp (Real.log q * (n : ℝ) ^ 2) := by
  rw [theta3_eq_exp_tsum hq0 0]
  simp only [neg_neg, mul_zero, Complex.exp_zero, mul_one]
  have hsum : Summable (fun n : ℤ => ((Real.exp (Real.log q * (n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) := by
    have h := summable_theta3_terms hq0 hq1 0
    simpa using h
  rw [Complex.re_tsum hsum]
  refine tsum_congr fun n => ?_
  simp only [Complex.ofReal_re]

theorem theta3_zero_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < (theta3 0 q).re ∧ (theta3 0 q).im = 0 := by
  constructor
  · rw [theta3_zero_re hq0 hq1]
    have hc : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
    have hsum : Summable (fun n : ℤ => Real.exp (Real.log q * (n : ℝ) ^ 2)) := by
      refine (summable_exp_neg_sq_int hc).congr fun n => ?_
      congr 1
      ring
    refine Summable.tsum_pos hsum (fun n => (Real.exp_pos _).le) 0 ?_
    simp
  · exact Complex.conj_eq_iff_im.mp (by simpa using theta3_conj hq0 (0 : ℂ))

private lemma theta2_zero_re {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (theta2 0 q).re = ∑' n : ℤ, Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ 2) := by
  rw [theta2_eq_exp_tsum hq0 0]
  simp only [neg_neg, mul_zero, Complex.exp_zero, mul_one]
  have hsum : Summable (fun n : ℤ =>
      ((Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) := by
    have h := summable_theta2_terms hq0 hq1 0
    simpa using h
  rw [Complex.re_tsum hsum]
  refine tsum_congr fun n => ?_
  simp only [Complex.ofReal_re]

theorem theta2_zero_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < (theta2 0 q).re ∧ (theta2 0 q).im = 0 := by
  constructor
  · rw [theta2_zero_re hq0 hq1]
    have hc : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
    have hsum : Summable (fun n : ℤ => Real.exp (Real.log q * ((n : ℝ) + 1 / 2) ^ 2)) := by
      have h := summable_exp_quad_shift_int hc (B := 0)
      simp only [zero_mul, add_zero] at h
      refine h.congr fun n => ?_
      congr 1
      ring
    refine Summable.tsum_pos hsum (fun n => (Real.exp_pos _).le) 0 ?_
    exact Real.exp_pos _
  · exact Complex.conj_eq_iff_im.mp (by simpa using theta2_conj hq0 (0 : ℂ))

private lemma theta4_zero_re_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ (theta4 0 q).re := by
  let g : ℕ → ℝ := fun n => (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 1)) ^ 2
  have hg_pos : ∀ n, 0 < g n := by
    intro n
    have h1 : q ^ (2 * n + 2) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have h2 : q ^ (2 * n + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have h3 : 0 < 1 - q ^ (2 * n + 2) := by linarith
    have h4 : 0 < 1 - q ^ (2 * n + 1) := by linarith
    exact mul_pos h3 (pow_pos h4 2)
  have hcast : (∏' n : ℕ, (1 - (q : ℂ) ^ (2 * n + 2)) *
        (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (2 * Complex.I * (0 : ℂ))) *
        (1 - (q : ℂ) ^ (2 * n + 1) * Complex.exp (-2 * Complex.I * (0 : ℂ)))) =
      ∏' n : ℕ, ((g n : ℝ) : ℂ) := by
    refine tprod_congr fun n => ?_
    simp only [mul_zero, Complex.exp_zero, mul_one]
    dsimp only [g]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
    push_cast
    ring
  have hsum : Summable (fun n : ℕ => ‖((g n : ℝ) : ℂ) - 1‖) := by
    have h := summable_norm_theta4_factors hq0 hq1 0
    refine h.congr fun n => ?_
    congr 1
    simp only [mul_zero, Complex.exp_zero, mul_one]
    dsimp only [g]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
    push_cast
    ring
  have hmulti : Multipliable (fun n : ℕ => ((g n : ℝ) : ℂ)) := by
    have h := multipliable_one_add_of_summable (f := fun n : ℕ => ((g n : ℝ) : ℂ) - 1) hsum
    convert h using 1
    ext n
    ring
  rw [theta4_triple_product hq0 hq1 0, hcast]
  have hcont : Tendsto (fun N : ℕ => (∏ n ∈ Finset.range N, ((g n : ℝ) : ℂ)).re) atTop
      (𝓝 ((∏' n : ℕ, ((g n : ℝ) : ℂ)).re)) :=
    (Complex.continuous_re.tendsto _).comp hmulti.hasProd.tendsto_prod_nat
  refine ge_of_tendsto hcont (Eventually.of_forall fun N => ?_)
  rw [show ∏ n ∈ Finset.range N, ((g n : ℝ) : ℂ) = ((∏ n ∈ Finset.range N, g n : ℝ) : ℂ) from by
    rw [Complex.ofReal_prod]]
  simp only [Complex.ofReal_re]
  exact (Finset.prod_pos fun n _ => hg_pos n).le

theorem theta4_zero_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < (theta4 0 q).re ∧ (theta4 0 q).im = 0 := by
  have hlogneg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hstrip : |(0 : ℂ).im| < -(1 / 2) * Real.log q := by
    rw [Complex.zero_im, abs_zero]
    linarith
  have hne : theta4 0 q ≠ 0 := theta4_ne_zero_on_strip hq0 hq1 hstrip
  have him : (theta4 0 q).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa using theta4_conj hq0 (0 : ℂ))
  have hnonneg : 0 ≤ (theta4 0 q).re := theta4_zero_re_nonneg hq0 hq1
  constructor
  · by_contra h
    have hle : (theta4 0 q).re ≤ 0 := not_lt.mp h
    have h0 : (theta4 0 q).re = 0 := le_antisymm hle hnonneg
    exact hne (Complex.ext h0 him)
  · exact him

/-! ### Comparison `theta2 0 q < theta3 0 q` via the parity split -/

private def parityToFun : ℤ ⊕ ℤ → ℤ
  | Sum.inl k => 2 * k
  | Sum.inr k => 2 * k + 1

private def parityInvFun (m : ℤ) : ℤ ⊕ ℤ :=
  if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr ((m - 1) / 2)

private lemma parity_left_inv : Function.LeftInverse parityInvFun parityToFun := by
  rintro (k | k)
  · have h : (2 * k) % 2 = 0 := by omega
    simp only [parityToFun, parityInvFun, h, ite_true]
    congr 1
    omega
  · have h : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [parityToFun, parityInvFun, h, ite_false]
    congr 1
    omega

private lemma parity_right_inv : Function.RightInverse parityInvFun parityToFun := by
  intro m
  unfold parityInvFun
  split_ifs with h
  · simp only [parityToFun]
    omega
  · simp only [parityToFun]
    omega

private def parityEquiv : ℤ ⊕ ℤ ≃ ℤ :=
  ⟨parityToFun, parityInvFun, parity_left_inv, parity_right_inv⟩

theorem theta3_sub_theta2_eq_theta4_rpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    theta3 0 q - theta2 0 q = theta4 0 (q ^ (1 / 4 : ℝ)) := by
  have hr0 : 0 < q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hr1 : q ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  set r : ℝ := q ^ (1 / 4 : ℝ) with hr
  have hth4 : theta4 0 r = ∑' m : ℤ, ((-1 : ℂ) ^ m) * ((r ^ ((m : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) := by
    rw [theta4]
    refine tsum_congr fun m => ?_
    simp
  have hth3 : theta3 0 q = ∑' k : ℤ, ((q ^ ((k : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) := by
    rw [theta3]
    refine tsum_congr fun k => ?_
    simp
  have hth2 : theta2 0 q = ∑' k : ℤ, ((q ^ (((k : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) := by
    rw [theta2]
    refine tsum_congr fun k => ?_
    simp
  let F : ℤ → ℂ := fun m => ((-1 : ℂ) ^ m) * ((r ^ ((m : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)
  have hnormF : ∀ m : ℤ, ‖F m‖ = Real.exp (Real.log r * (m : ℝ) ^ 2) := by
    intro m
    have h1 : ‖(-1 : ℂ) ^ m‖ = 1 := by rw [norm_zpow]; norm_num
    dsimp only [F]
    rw [norm_mul, h1, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hr0 _).le, Real.rpow_def_of_pos hr0]
  have hlr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hFsum : Summable F := by
    rw [← summable_norm_iff]
    refine (summable_exp_neg_sq_int (d := -Real.log r) (by linarith)).congr fun m => ?_
    rw [hnormF m]
    congr 1
    ring
  have hF_inl : Summable (fun k : ℤ => F (2 * k)) :=
    hFsum.comp_injective (by intro a b h; simp at h; omega)
  have hF_inr : Summable (fun k : ℤ => F (2 * k + 1)) :=
    hFsum.comp_injective (by intro a b h; simp at h; omega)
  have hsplit : ∑' m : ℤ, F m = (∑' k : ℤ, F (2 * k)) + (∑' k : ℤ, F (2 * k + 1)) := by
    have h1 : ∑' x : ℤ ⊕ ℤ, F (parityEquiv x) = ∑' m : ℤ, F m :=
      Equiv.tsum_eq parityEquiv F
    have h2 : ∑' x : ℤ ⊕ ℤ, F (parityEquiv x) =
        (∑' k : ℤ, F (parityEquiv (Sum.inl k))) +
          (∑' k : ℤ, F (parityEquiv (Sum.inr k))) := by
      refine Summable.tsum_sum ?_ ?_
      · show Summable (fun k : ℤ => F (parityEquiv (Sum.inl k)))
        have hc : (fun k : ℤ => F (parityEquiv (Sum.inl k))) = fun k : ℤ => F (2 * k) := by
          funext k
          simp [parityEquiv, parityToFun]
        rw [hc]
        exact hF_inl
      · show Summable (fun k : ℤ => F (parityEquiv (Sum.inr k)))
        have hc : (fun k : ℤ => F (parityEquiv (Sum.inr k))) = fun k : ℤ => F (2 * k + 1) := by
          funext k
          simp [parityEquiv, parityToFun]
        rw [hc]
        exact hF_inr
    have h3 : ∑' x : ℤ ⊕ ℤ, F (parityEquiv x) =
        (∑' k : ℤ, F (2 * k)) + (∑' k : ℤ, F (2 * k + 1)) := by
      simpa [parityEquiv, parityToFun] using h2
    exact h1.symm.trans h3
  have hEven : ∀ k : ℤ, F (2 * k) = ((q ^ ((k : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) := by
    intro k
    dsimp only [F]
    have hsign : (-1 : ℂ) ^ (2 * k) = 1 := by
      rw [neg_one_zpow_eq_ite]
      have hev : Even (2 * k) := ⟨k, by ring⟩
      simp [hev]
    rw [hsign, one_mul]
    have hrpow : r ^ (((2 * k : ℤ) : ℝ) ^ (2 : ℕ)) = q ^ ((k : ℝ) ^ (2 : ℕ)) := by
      rw [hr, ← Real.rpow_mul hq0.le]
      congr 1
      push_cast
      ring
    rw [hrpow]
  have hOdd : ∀ k : ℤ, F (2 * k + 1) = -((q ^ (((k : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) := by
    intro k
    dsimp only [F]
    have hsign : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [neg_one_zpow_eq_ite]
      have hodd : ¬ Even (2 * k + 1) := by
        rw [Int.even_iff]
        omega
      simp [hodd]
    rw [hsign, neg_one_mul]
    have hrpow : r ^ (((2 * k + 1 : ℤ) : ℝ) ^ (2 : ℕ)) = q ^ (((k : ℝ) + 1 / 2) ^ (2 : ℕ)) := by
      rw [hr, ← Real.rpow_mul hq0.le]
      congr 1
      push_cast
      ring
    rw [hrpow]
  have hInl : (∑' k : ℤ, F (2 * k)) = theta3 0 q := by
    rw [hth3]
    exact tsum_congr fun k => hEven k
  have hInr : (∑' k : ℤ, F (2 * k + 1)) = -theta2 0 q := by
    rw [hth2, ← tsum_neg]
    exact tsum_congr fun k => hOdd k
  rw [hth4, hsplit, hInl, hInr]
  ring

theorem theta2_lt_theta3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (theta2 0 q).re < (theta3 0 q).re := by
  have hr0 : 0 < q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hr1 : q ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have hpos := (theta4_zero_pos hr0 hr1).1
  have h := theta3_sub_theta2_eq_theta4_rpow hq0 hq1
  have hre : (theta3 0 q).re - (theta2 0 q).re = (theta4 0 (q ^ (1 / 4 : ℝ))).re := by
    rw [← Complex.sub_re, h]
  linarith

/-! ### The nome lies in `(0, 1)` -/

theorem nome_mem_Ioo {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < nome k ∧ nome k < 1 := by
  have hK : 0 < ellipK k := ellipK_pos hk0.le hk1
  have hK' : 0 < ellipK' k := ellipK'_pos hk0 hk1
  have hneg : -Real.pi * ellipK' k / ellipK k < 0 := by
    have h2 : 0 < Real.pi * ellipK' k / ellipK k := div_pos (by positivity) hK
    have heq : -Real.pi * ellipK' k / ellipK k = -(Real.pi * ellipK' k / ellipK k) := by ring
    rw [heq]
    linarith
  constructor
  · exact Real.exp_pos _
  · rw [nome, Real.exp_lt_one_iff]
    exact hneg

theorem theta1_shift_I_K' {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    theta1 (z + Complex.I * (Real.pi * ellipK' k / (2 * ellipK k))) (nome k) =
      Complex.I * ((nome k) ^ (-(1 / 4 : ℝ)) : ℝ) * Complex.exp (-Complex.I * z) *
        theta4 z (nome k) := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  have hK : ellipK k ≠ 0 := (ellipK_pos hk0.le hk1).ne'
  have harg : Complex.I * (-(Real.log (nome k) : ℂ) / 2) =
      Complex.I * ((Real.pi : ℂ) * (ellipK' k : ℂ) / (2 * (ellipK k : ℂ))) := by
    have hlog : Real.log (nome k) = -Real.pi * ellipK' k / ellipK k := by
      rw [nome, Real.log_exp]
    rw [hlog]
    push_cast
    field_simp [hK]
  rw [← harg]
  exact theta1_add_half_tau hq0 z

theorem theta4_shift_I_K' {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    theta4 (z + Complex.I * (Real.pi * ellipK' k / (2 * ellipK k))) (nome k) =
      Complex.I * ((nome k) ^ (-(1 / 4 : ℝ)) : ℝ) * Complex.exp (-Complex.I * z) *
        theta1 z (nome k) := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  have hK : ellipK k ≠ 0 := (ellipK_pos hk0.le hk1).ne'
  have harg : Complex.I * (-(Real.log (nome k) : ℂ) / 2) =
      Complex.I * ((Real.pi : ℂ) * (ellipK' k : ℂ) / (2 * (ellipK k : ℂ))) := by
    have hlog : Real.log (nome k) = -Real.pi * ellipK' k / ellipK k := by
      rw [nome, Real.log_exp]
    rw [hlog]
    push_cast
    field_simp [hK]
  rw [← harg]
  exact theta4_add_half_tau hq0 z


/-! ## Jacobi `sn`: analyticity, symmetries, periods and the imaginary shift -/

theorem jacobiSn_differentiableOn_strip {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    DifferentiableOn ℂ (jacobiSn k) {w : ℂ | |w.im| < ellipK' k} := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  have hq1 : nome k < 1 := (nome_mem_Ioo hk0 hk1).2
  have hK : 0 < ellipK k := ellipK_pos hk0.le hk1
  have hlog : Real.log (nome k) = -Real.pi * ellipK' k / ellipK k := by
    rw [nome, Real.log_exp]
  set c : ℂ := (Real.pi : ℂ) / (2 * (ellipK k : ℂ)) with hc
  have hlin : ∀ w : ℂ, (Real.pi : ℂ) * w / (2 * (ellipK k : ℂ)) = c * w := by
    intro w
    rw [hc]
    ring
  have hd1 : Differentiable ℂ (fun w : ℂ => theta1 (c * w) (nome k)) :=
    (theta1_differentiable hq0 hq1).comp (differentiable_const c |>.mul differentiable_id)
  have hd4 : Differentiable ℂ (fun w : ℂ => theta4 (c * w) (nome k)) :=
    (theta4_differentiable hq0 hq1).comp (differentiable_const c |>.mul differentiable_id)
  have hne : ∀ w ∈ {w : ℂ | |w.im| < ellipK' k}, theta4 (c * w) (nome k) ≠ 0 := by
    intro w hw
    refine theta4_ne_zero_on_strip hq0 hq1 ?_
    have hcim : c = ((Real.pi / (2 * ellipK k) : ℝ) : ℂ) := by
      rw [hc]
      push_cast
      ring
    have him : (c * w).im = Real.pi / (2 * ellipK k) * w.im := by
      rw [hcim, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / (2 * ellipK k))]
    have hlt : Real.pi / (2 * ellipK k) * |w.im| < Real.pi / (2 * ellipK k) * ellipK' k :=
      mul_lt_mul_of_pos_left hw (by positivity)
    have heq : Real.pi / (2 * ellipK k) * ellipK' k = -(1 / 2) * Real.log (nome k) := by
      rw [hlog]
      field_simp [hK.ne']
    linarith
  have hfun : jacobiSn k = fun w : ℂ => (theta3 0 (nome k) / theta2 0 (nome k)) *
      (theta1 (c * w) (nome k) / theta4 (c * w) (nome k)) := by
    funext w
    rw [jacobiSn, hlin w]
  rw [hfun]
  have h1 : DifferentiableOn ℂ (fun w : ℂ => theta1 (c * w) (nome k))
      {w : ℂ | |w.im| < ellipK' k} := hd1.differentiableOn.mono (Set.subset_univ _)
  have h2 : DifferentiableOn ℂ (fun w : ℂ => theta4 (c * w) (nome k))
      {w : ℂ | |w.im| < ellipK' k} := hd4.differentiableOn.mono (Set.subset_univ _)
  exact (differentiableOn_const _).mul (h1.div h2 hne)

theorem jacobiSnParam_differentiableOn_strip {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    DifferentiableOn ℂ (jacobiSnParam m) {w : ℂ | |w.im| < ellipK'm m} := by
  have hs0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hs1 : Real.sqrt m < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hm1
  exact jacobiSn_differentiableOn_strip hs0 hs1

theorem jacobiSn_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : jacobiSn k 0 = 0 := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  rw [jacobiSn]
  have harg : (Real.pi : ℂ) * (0 : ℂ) / (2 * (ellipK k : ℂ)) = 0 := by simp
  rw [harg, theta1_zero hq0]
  simp

theorem jacobiSn_neg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (w : ℂ) :
    jacobiSn k (-w) = -jacobiSn k w := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  rw [jacobiSn, jacobiSn]
  have harg : (Real.pi : ℂ) * (-w) / (2 * (ellipK k : ℂ)) =
      -((Real.pi : ℂ) * w / (2 * (ellipK k : ℂ))) := by ring
  rw [harg, theta1_neg hq0, theta4_neg hq0]
  ring

theorem jacobiSn_conj {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (w : ℂ) :
    jacobiSn k (starRingEnd ℂ w) = starRingEnd ℂ (jacobiSn k w) := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  rw [jacobiSn, jacobiSn]
  have hconj : starRingEnd ℂ ((Real.pi : ℂ) * w / (2 * (ellipK k : ℂ))) =
      (Real.pi : ℂ) * (starRingEnd ℂ w) / (2 * (ellipK k : ℂ)) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
  have hA3 : starRingEnd ℂ (theta3 0 (nome k)) = theta3 0 (nome k) := by
    simpa using theta3_conj hq0 (0 : ℂ)
  have hA2 : starRingEnd ℂ (theta2 0 (nome k)) = theta2 0 (nome k) := by
    simpa using theta2_conj hq0 (0 : ℂ)
  rw [map_mul, map_div₀, map_div₀, hA3, hA2, theta1_conj hq0, theta4_conj hq0, hconj]

theorem jacobiSn_add_two_K {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (w : ℂ) :
    jacobiSn k (w + 2 * (ellipK k : ℂ)) = -jacobiSn k w := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  have hK : (ellipK k : ℂ) ≠ 0 := by
    have h := ellipK_pos hk0.le hk1
    exact_mod_cast h.ne'
  rw [jacobiSn, jacobiSn]
  have harg : (Real.pi : ℂ) * (w + 2 * (ellipK k : ℂ)) / (2 * (ellipK k : ℂ)) =
      (Real.pi : ℂ) * w / (2 * (ellipK k : ℂ)) + Real.pi := by
    have h2K : (2 * (ellipK k : ℂ)) ≠ 0 := by
      simp [hK]
    field_simp [h2K]
  rw [harg, theta1_add_pi hq0, theta4_add_pi hq0]
  ring

theorem jacobiSn_add_four_K {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (w : ℂ) :
    jacobiSn k (w + 4 * (ellipK k : ℂ)) = jacobiSn k w := by
  have h1 : w + 4 * (ellipK k : ℂ) =
      (w + 2 * (ellipK k : ℂ)) + 2 * (ellipK k : ℂ) := by ring
  rw [h1, jacobiSn_add_two_K hk0 hk1, jacobiSn_add_two_K hk0 hk1]
  ring

private lemma jacobiSn_A_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    theta3 0 (nome k) / theta2 0 (nome k) ≠ 0 := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  have hq1 : nome k < 1 := (nome_mem_Ioo hk0 hk1).2
  have h3 : theta3 0 (nome k) ≠ 0 := by
    have h := (theta3_zero_pos hq0 hq1).1
    intro hh
    rw [hh] at h
    simp at h
  have h2 : theta2 0 (nome k) ≠ 0 := by
    have h := (theta2_zero_pos hq0 hq1).1
    intro hh
    rw [hh] at h
    simp at h
  exact div_ne_zero h3 h2

theorem jacobiSn_add_I_K' {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {w : ℂ}
    (hw : jacobiSn k w ≠ 0) :
    jacobiSn k (w + Complex.I * (ellipK' k : ℂ)) =
      (theta3 0 (nome k) / theta2 0 (nome k)) ^ 2 / jacobiSn k w := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  have hq1 : nome k < 1 := (nome_mem_Ioo hk0 hk1).2
  have hK : 0 < ellipK k := ellipK_pos hk0.le hk1
  have h2K : (2 * (ellipK k : ℂ)) ≠ 0 := by
    have h : (ellipK k : ℂ) ≠ 0 := by
      exact_mod_cast hK.ne'
    simp [h]
  set z : ℂ := (Real.pi : ℂ) * w / (2 * (ellipK k : ℂ)) with hz
  have hθ4 : theta4 z (nome k) ≠ 0 := by
    intro h
    apply hw
    rw [jacobiSn]
    change (theta3 0 (nome k) / theta2 0 (nome k)) *
      (theta1 z (nome k) / theta4 z (nome k)) = 0
    rw [h]
    simp
  have hθ1 : theta1 z (nome k) ≠ 0 := by
    intro h
    apply hw
    rw [jacobiSn]
    change (theta3 0 (nome k) / theta2 0 (nome k)) *
      (theta1 z (nome k) / theta4 z (nome k)) = 0
    rw [h]
    simp
  have hA : theta3 0 (nome k) / theta2 0 (nome k) ≠ 0 := jacobiSn_A_ne_zero hk0 hk1
  have harg : (Real.pi : ℂ) * (w + Complex.I * (ellipK' k : ℂ)) / (2 * (ellipK k : ℂ)) =
      z + Complex.I * ((Real.pi : ℂ) * (ellipK' k : ℂ) / (2 * (ellipK k : ℂ))) := by
    rw [hz]
    field_simp [h2K]
  have hQ : (((nome k) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (nome k) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hq0 _
    exact_mod_cast hpos.ne'
  have hC : Complex.I * ((nome k) ^ (-(1 / 4 : ℝ)) : ℝ) * Complex.exp (-Complex.I * z) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero hQ) (Complex.exp_ne_zero _)
  rw [jacobiSn, harg, theta1_shift_I_K' hk0 hk1 z, theta4_shift_I_K' hk0 hk1 z]
  change (theta3 0 (nome k) / theta2 0 (nome k)) *
      (((Complex.I * ((nome k) ^ (-(1 / 4 : ℝ)) : ℝ) * Complex.exp (-Complex.I * z)) *
          theta4 z (nome k)) /
        ((Complex.I * ((nome k) ^ (-(1 / 4 : ℝ)) : ℝ) * Complex.exp (-Complex.I * z)) *
          theta1 z (nome k))) =
    (theta3 0 (nome k) / theta2 0 (nome k)) ^ 2 /
      ((theta3 0 (nome k) / theta2 0 (nome k)) * (theta1 z (nome k) / theta4 z (nome k)))
  field_simp [hA, hθ1, hθ4, hC, hQ]

theorem jacobiSn_add_two_I_K' {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {w : ℂ}
    (hw : jacobiSn k w ≠ 0) :
    jacobiSn k (w + 2 * Complex.I * (ellipK' k : ℂ)) = jacobiSn k w := by
  have hA : theta3 0 (nome k) / theta2 0 (nome k) ≠ 0 := jacobiSn_A_ne_zero hk0 hk1
  have hsplit : w + 2 * Complex.I * (ellipK' k : ℂ) =
      (w + Complex.I * (ellipK' k : ℂ)) + Complex.I * (ellipK' k : ℂ) := by ring
  have hw' : jacobiSn k (w + Complex.I * (ellipK' k : ℂ)) ≠ 0 := by
    rw [jacobiSn_add_I_K' hk0 hk1 hw]
    exact div_ne_zero (pow_ne_zero 2 hA) hw
  have h3 : theta3 0 (nome k) ≠ 0 := by
    have h := (theta3_zero_pos (nome_mem_Ioo hk0 hk1).1 (nome_mem_Ioo hk0 hk1).2).1
    intro hh; rw [hh] at h; simp at h
  have h2 : theta2 0 (nome k) ≠ 0 := by
    have h := (theta2_zero_pos (nome_mem_Ioo hk0 hk1).1 (nome_mem_Ioo hk0 hk1).2).1
    intro hh; rw [hh] at h; simp at h
  rw [hsplit, jacobiSn_add_I_K' hk0 hk1 hw', jacobiSn_add_I_K' hk0 hk1 hw]
  field_simp [hA, hw, h3, h2]


/-! ## Duplication identities via the `ℤ × ℤ` parity splitting, and the quartic theta identity -/

private def evenOddToFun : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ
  | Sum.inl p => (p.1 + p.2, p.1 - p.2)
  | Sum.inr p => (p.1 + p.2 + 1, p.1 - p.2)

private def evenOddInvFun (p : ℤ × ℤ) : (ℤ × ℤ) ⊕ (ℤ × ℤ) :=
  if (p.1 + p.2) % 2 = 0 then
    Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  else
    Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)

private lemma evenOdd_left_inv : Function.LeftInverse evenOddInvFun evenOddToFun := by
  rintro (⟨m, n⟩ | ⟨m, n⟩)
  · have h : ((m + n) + (m - n)) % 2 = 0 := by omega
    simp only [evenOddToFun, evenOddInvFun, h, ite_true]
    congr 1
    ext <;> omega
  · have h : ((m + n + 1) + (m - n)) % 2 ≠ 0 := by omega
    simp only [evenOddToFun, evenOddInvFun, h, ite_false]
    congr 1
    ext <;> omega

private lemma evenOdd_right_inv : Function.RightInverse evenOddInvFun evenOddToFun := by
  rintro ⟨u, v⟩
  unfold evenOddInvFun
  split_ifs with h
  · simp only [evenOddToFun]
    ext <;> omega
  · simp only [evenOddToFun]
    ext <;> omega

private def evenOddEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
  ⟨evenOddToFun, evenOddInvFun, evenOdd_left_inv, evenOdd_right_inv⟩

private lemma injective_inl_map :
    Function.Injective (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  ext <;> omega

private lemma injective_inr_map :
    Function.Injective (fun p : ℤ × ℤ => (p.1 + p.2 + 1, p.1 - p.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  ext <;> omega

private lemma tsum_split_evenOdd (F : ℤ → ℤ → ℂ)
    (hF : Summable fun p : ℤ × ℤ => F p.1 p.2) :
    (∑' p : ℤ × ℤ, F p.1 p.2) =
      (∑' p : ℤ × ℤ, F (p.1 + p.2) (p.1 - p.2)) +
      (∑' p : ℤ × ℤ, F (p.1 + p.2 + 1) (p.1 - p.2)) := by
  let G : ℤ × ℤ → ℂ := fun p => F p.1 p.2
  have hG : Summable G := hF
  have hinl : Summable (fun p : ℤ × ℤ => G (evenOddEquiv (Sum.inl p))) := by
    have h := hG.comp_injective (i := fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) injective_inl_map
    exact h
  have hinr : Summable (fun p : ℤ × ℤ => G (evenOddEquiv (Sum.inr p))) := by
    have h := hG.comp_injective (i := fun p : ℤ × ℤ => (p.1 + p.2 + 1, p.1 - p.2)) injective_inr_map
    exact h
  calc (∑' p : ℤ × ℤ, F p.1 p.2)
      = ∑' p : ℤ × ℤ, G p := rfl
    _ = ∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ), G (evenOddEquiv x) :=
        (Equiv.tsum_eq evenOddEquiv G).symm
    _ = (∑' p : ℤ × ℤ, G (evenOddEquiv (Sum.inl p))) +
        (∑' p : ℤ × ℤ, G (evenOddEquiv (Sum.inr p))) :=
        Summable.tsum_sum hinl hinr
    _ = (∑' p : ℤ × ℤ, F (p.1 + p.2) (p.1 - p.2)) +
        (∑' p : ℤ × ℤ, F (p.1 + p.2 + 1) (p.1 - p.2)) := rfl

private lemma summable_prod_mul {f g : ℤ → ℂ}
    (hf : Summable fun x => ‖f x‖) (hg : Summable fun x => ‖g x‖) :
    Summable (fun p : ℤ × ℤ => f p.1 * g p.2) := by
  have hprod : Summable (fun p : ℤ × ℤ => ‖f p.1‖ * ‖g p.2‖) := by
    rw [summable_prod_of_nonneg (by
      intro p
      exact mul_nonneg (norm_nonneg (f p.1)) (norm_nonneg (g p.2)))]
    constructor
    · intro u
      exact hg.mul_left ‖f u‖
    · have h : Summable (fun u : ℤ => ‖f u‖ * ∑' v, ‖g v‖) := hf.mul_right _
      refine h.congr fun u => ?_
      simpa using (tsum_mul_left (f := fun v : ℤ => ‖g v‖) (a := ‖f u‖)).symm
  exact Summable.of_norm (hprod.congr fun p => (norm_mul _ _).symm)

private lemma rpow_rpow_add_mul {q : ℝ} (hq0 : 0 < q) (x y : ℝ) :
    ((q ^ (1 / 2 : ℝ)) ^ x : ℝ) * ((q ^ (1 / 2 : ℝ)) ^ y : ℝ) = q ^ ((x + y) / 2) := by
  have hr : 0 < q ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq0 _
  rw [← Real.rpow_add hr, ← Real.rpow_mul hq0.le]
  congr 1
  ring

private lemma summable_norm_r3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℤ => ‖((q ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)‖) := by
  have h := (summable_theta3_terms hq0 hq1 z).norm
  refine h.congr fun n => ?_
  simp only [Real.rpow_def_of_pos hq0]

private lemma summable_norm_r2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℤ => ‖((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)‖) := by
  have h := (summable_theta2_terms hq0 hq1 z).norm
  refine h.congr fun n => ?_
  simp only [Real.rpow_def_of_pos hq0]

private lemma norm_sign_mul (n : ℤ) (x : ℂ) : ‖(-1 : ℂ) ^ n * x‖ = ‖x‖ := by
  rw [norm_mul]
  have h1 : ‖(-1 : ℂ) ^ n‖ = 1 := by rw [norm_zpow]; norm_num
  rw [h1, one_mul]

private lemma zpow_sign_add (m n : ℤ) : (-1 : ℂ) ^ (m + n) = (-1) ^ m * (-1) ^ n :=
  zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) m n

private lemma zpow_sign_sub (m n : ℤ) : (-1 : ℂ) ^ (m - n) = (-1) ^ m * (-1) ^ n := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_neg]

private lemma zpow_sign_two_mul (m : ℤ) : (-1 : ℂ) ^ (2 * m) = 1 := by
  rw [zpow_mul]
  norm_num

private lemma zpow_sign_two_mul_add_one (m : ℤ) : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
  rw [neg_one_zpow_add_one, zpow_sign_two_mul]

private lemma dup_fg_inl {q : ℝ} (hq0 : 0 < q) (z : ℂ) (m n : ℤ) :
    (((q ^ (1 / 2 : ℝ)) ^ (((m + n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * ((m + n : ℤ) : ℂ) * Complex.I * z) *
      (((q ^ (1 / 2 : ℝ)) ^ (((m - n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) =
    (((q ^ ((m : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) * Complex.exp (2 * (m : ℂ) * Complex.I * z)) *
      (((q ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) * Complex.exp (2 * (n : ℂ) * Complex.I * z)) := by
  have hE : Complex.exp (2 * (m : ℂ) * Complex.I * z) * Complex.exp (2 * (n : ℂ) * Complex.I * z) =
      Complex.exp (2 * ((m + n : ℤ) : ℂ) * Complex.I * z) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hQ : ((q ^ ((m : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) * ((q ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) =
      ((q ^ (((m : ℝ) ^ (2 : ℕ)) + ((n : ℝ) ^ (2 : ℕ))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.rpow_add hq0]
  have hrp := rpow_rpow_add_mul hq0 (((m + n : ℤ) : ℝ) ^ (2 : ℕ)) (((m - n : ℤ) : ℝ) ^ (2 : ℕ))
  have hexp2 : ((((m + n : ℤ) : ℝ) ^ (2 : ℕ)) + (((m - n : ℤ) : ℝ) ^ (2 : ℕ))) / 2 =
      (m : ℝ) ^ (2 : ℕ) + (n : ℝ) ^ (2 : ℕ) := by
    push_cast
    ring
  rw [show (((q ^ (1 / 2 : ℝ)) ^ (((m + n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * ((m + n : ℤ) : ℂ) * Complex.I * z) *
        (((q ^ (1 / 2 : ℝ)) ^ (((m - n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) =
      (((q ^ (1 / 2 : ℝ)) ^ (((m + n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        (((q ^ (1 / 2 : ℝ)) ^ (((m - n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * ((m + n : ℤ) : ℂ) * Complex.I * z) by ring]
  rw [← Complex.ofReal_mul, hrp, hexp2, ← hQ, ← hE]
  ring

private lemma dup_fg_inr {q : ℝ} (hq0 : 0 < q) (z : ℂ) (m n : ℤ) :
    (((q ^ (1 / 2 : ℝ)) ^ (((m + n + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * ((m + n + 1 : ℤ) : ℂ) * Complex.I * z) *
      (((q ^ (1 / 2 : ℝ)) ^ (((m - n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) =
    (((q ^ (((m : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (m : ℂ) + 1) * Complex.I * z)) *
      (((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)) := by
  have hE : Complex.exp ((2 * (m : ℂ) + 1) * Complex.I * z) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z) =
      Complex.exp (2 * ((m + n + 1 : ℤ) : ℂ) * Complex.I * z) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hQ : ((q ^ (((m : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
      ((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) =
      ((q ^ ((((m : ℝ) + 1 / 2) ^ (2 : ℕ)) + (((n : ℝ) + 1 / 2) ^ (2 : ℕ))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.rpow_add hq0]
  have hrp := rpow_rpow_add_mul hq0 (((m + n + 1 : ℤ) : ℝ) ^ (2 : ℕ)) (((m - n : ℤ) : ℝ) ^ (2 : ℕ))
  have hexp2 : ((((m + n + 1 : ℤ) : ℝ) ^ (2 : ℕ)) + (((m - n : ℤ) : ℝ) ^ (2 : ℕ))) / 2 =
      ((m : ℝ) + 1 / 2) ^ (2 : ℕ) + ((n : ℝ) + 1 / 2) ^ (2 : ℕ) := by
    push_cast
    ring
  rw [show (((q ^ (1 / 2 : ℝ)) ^ (((m + n + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * ((m + n + 1 : ℤ) : ℂ) * Complex.I * z) *
        (((q ^ (1 / 2 : ℝ)) ^ (((m - n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) =
      (((q ^ (1 / 2 : ℝ)) ^ (((m + n + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        (((q ^ (1 / 2 : ℝ)) ^ (((m - n : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp (2 * ((m + n + 1 : ℤ) : ℂ) * Complex.I * z) by ring]
  rw [← Complex.ofReal_mul, hrp, hexp2, ← hQ, ← hE]
  ring

private lemma summable_norm_t3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable fun n : ℤ => ‖((q ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)‖ := summable_norm_r3 hq0 hq1 z

private lemma summable_norm_t2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable fun n : ℤ => ‖((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)‖ := summable_norm_r2 hq0 hq1 z

private lemma summable_norm_t4 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable fun n : ℤ => ‖((-1 : ℂ) ^ n * ((q ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)‖ := by
  have h := summable_norm_t3 hq0 hq1 z
  refine h.congr fun n => ?_
  have h1 : ‖((-1 : ℂ) ^ n * ((q ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)‖ =
      ‖((q ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) * Complex.exp (2 * (n : ℂ) * Complex.I * z)‖ := by
    rw [norm_mul, norm_sign_mul, norm_mul]
  exact h1.symm

private lemma summable_norm_t1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable fun n : ℤ => ‖(-Complex.I) * (((-1 : ℂ) ^ n *
        ((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z))‖ := by
  have h := summable_norm_t2 hq0 hq1 z
  refine h.congr fun n => ?_
  have h1 : ‖(-Complex.I) * (((-1 : ℂ) ^ n *
        ((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z))‖ =
      ‖((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, norm_sign_mul, norm_mul]
  exact h1.symm

theorem theta3_sq_add_theta2_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    theta3 z q ^ 2 + theta2 z q ^ 2 =
      theta3 z (q ^ (1 / 2 : ℝ)) * theta3 0 (q ^ (1 / 2 : ℝ)) := by
  have hr0 : 0 < q ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hr1 : q ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  let f : ℤ → ℂ := fun n => (((q ^ (1 / 2 : ℝ)) ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)
  let g : ℤ → ℂ := fun n => (((q ^ (1 / 2 : ℝ)) ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)
  have hf : Summable fun n => ‖f n‖ := summable_norm_r3 hr0 hr1 z
  have hg : Summable fun n => ‖g n‖ := by
    have h := summable_norm_r3 hr0 hr1 0
    refine h.congr fun n => ?_
    dsimp only [g]
    simp
  have h3r : (∑' n : ℤ, f n) = theta3 z (q ^ (1 / 2 : ℝ)) := rfl
  have h3r0 : (∑' n : ℤ, g n) = theta3 0 (q ^ (1 / 2 : ℝ)) := by
    rw [theta3]
    refine tsum_congr fun n => ?_
    dsimp only [g]
    simp only [mul_zero, Complex.exp_zero, mul_one]
  have hprod : (∑' x : ℤ, f x) * (∑' y : ℤ, g y) =
      ∑' p : ℤ × ℤ, f p.1 * g p.2 :=
    tsum_mul_tsum_of_summable_norm hf hg
  rw [← h3r, ← h3r0, hprod]
  have hFsum : Summable (fun p : ℤ × ℤ => f p.1 * g p.2) := summable_prod_mul hf hg
  rw [tsum_split_evenOdd (fun u v => f u * g v) hFsum]
  have hE : (∑' p : ℤ × ℤ, f (p.1 + p.2) * g (p.1 - p.2)) = theta3 z q ^ 2 := by
    let F : ℤ → ℂ := fun n => (((q ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z))
    have hF : Summable fun n => ‖F n‖ := summable_norm_t3 hq0 hq1 z
    have hFprod : (∑' x : ℤ, F x) * (∑' y : ℤ, F y) =
        ∑' p : ℤ × ℤ, F p.1 * F p.2 :=
      tsum_mul_tsum_of_summable_norm hF hF
    have htheta0 : theta3 z q = ∑' n : ℤ, F n := rfl
    rw [sq, htheta0, hFprod]
    refine tsum_congr fun p => ?_
    have h := dup_fg_inl hq0 z p.1 p.2
    simpa only [f, g, F] using h
  have hO : (∑' p : ℤ × ℤ, f (p.1 + p.2 + 1) * g (p.1 - p.2)) = theta2 z q ^ 2 := by
    let F : ℤ → ℂ := fun n => (((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z))
    have hF : Summable fun n => ‖F n‖ := summable_norm_t2 hq0 hq1 z
    have hFprod : (∑' x : ℤ, F x) * (∑' y : ℤ, F y) =
        ∑' p : ℤ × ℤ, F p.1 * F p.2 :=
      tsum_mul_tsum_of_summable_norm hF hF
    have htheta0 : theta2 z q = ∑' n : ℤ, F n := rfl
    rw [sq, htheta0, hFprod]
    refine tsum_congr fun p => ?_
    have h := dup_fg_inr hq0 z p.1 p.2
    simpa only [f, g, F] using h
  rw [hE, hO]

theorem theta3_sq_sub_theta2_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    theta3 z q ^ 2 - theta2 z q ^ 2 =
      theta4 z (q ^ (1 / 2 : ℝ)) * theta4 0 (q ^ (1 / 2 : ℝ)) := by
  have hr0 : 0 < q ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hr1 : q ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  let f : ℤ → ℂ := fun n => ((-1 : ℂ) ^ n * (((q ^ (1 / 2 : ℝ)) ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)
  let g : ℤ → ℂ := fun n => (-1 : ℂ) ^ n * (((q ^ (1 / 2 : ℝ)) ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)
  have hf : Summable fun n => ‖f n‖ := by
    have h := summable_norm_r3 hr0 hr1 z
    refine h.congr fun n => ?_
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_sign_mul]
  have hg : Summable fun n => ‖g n‖ := by
    have h := summable_norm_r3 hr0 hr1 0
    refine h.congr fun n => ?_
    dsimp only [g]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    rw [norm_sign_mul]
  have h4r : (∑' n : ℤ, f n) = theta4 z (q ^ (1 / 2 : ℝ)) := rfl
  have h4r0 : (∑' n : ℤ, g n) = theta4 0 (q ^ (1 / 2 : ℝ)) := by
    rw [theta4]
    refine tsum_congr fun n => ?_
    dsimp only [g]
    simp only [mul_zero, Complex.exp_zero, mul_one]
  have hprod : (∑' x : ℤ, f x) * (∑' y : ℤ, g y) =
      ∑' p : ℤ × ℤ, f p.1 * g p.2 :=
    tsum_mul_tsum_of_summable_norm hf hg
  rw [← h4r, ← h4r0, hprod]
  have hFsum : Summable (fun p : ℤ × ℤ => f p.1 * g p.2) := summable_prod_mul hf hg
  rw [tsum_split_evenOdd (fun u v => f u * g v) hFsum]
  have hE : (∑' p : ℤ × ℤ, f (p.1 + p.2) * g (p.1 - p.2)) = theta3 z q ^ 2 := by
    have hT := summable_norm_t3 hq0 hq1 z
    rw [sq, theta3, tsum_mul_tsum_of_summable_norm hT hT]
    refine tsum_congr fun p => ?_
    have hcore := dup_fg_inl hq0 z p.1 p.2
    dsimp only [f, g]
    have hs : (-1 : ℂ) ^ (p.1 + p.2) * (-1 : ℂ) ^ (p.1 - p.2) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have he : p.1 + p.2 + (p.1 - p.2) = 2 * p.1 := by ring
      rw [he, zpow_sign_two_mul]
    calc ((-1 : ℂ) ^ (p.1 + p.2) * (((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
            Complex.exp (2 * ((p.1 + p.2 : ℤ) : ℂ) * Complex.I * z) *
          ((-1 : ℂ) ^ (p.1 - p.2) * (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ))
        = ((-1 : ℂ) ^ (p.1 + p.2) * (-1 : ℂ) ^ (p.1 - p.2)) *
            ((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp (2 * ((p.1 + p.2 : ℤ) : ℂ) * Complex.I * z) *
              (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) := by ring
      _ = ((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp (2 * ((p.1 + p.2 : ℤ) : ℂ) * Complex.I * z) *
              (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) := by
            rw [hs, one_mul]
      _ = (((q ^ ((p.1 : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) * Complex.exp (2 * (p.1 : ℂ) * Complex.I * z)) *
            (((q ^ ((p.2 : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) * Complex.exp (2 * (p.2 : ℂ) * Complex.I * z)) :=
            hcore
  have hO : (∑' p : ℤ × ℤ, f (p.1 + p.2 + 1) * g (p.1 - p.2)) = -theta2 z q ^ 2 := by
    have hT := summable_norm_t2 hq0 hq1 z
    rw [sq, theta2, tsum_mul_tsum_of_summable_norm hT hT, ← tsum_neg]
    refine tsum_congr fun p => ?_
    have hcore := dup_fg_inr hq0 z p.1 p.2
    dsimp only [f, g]
    have hs : (-1 : ℂ) ^ (p.1 + p.2 + 1) * (-1 : ℂ) ^ (p.1 - p.2) = -1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have he : p.1 + p.2 + 1 + (p.1 - p.2) = 2 * p.1 + 1 := by ring
      rw [he, zpow_sign_two_mul_add_one]
    calc ((-1 : ℂ) ^ (p.1 + p.2 + 1) * (((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
            Complex.exp (2 * ((p.1 + p.2 + 1 : ℤ) : ℂ) * Complex.I * z) *
          ((-1 : ℂ) ^ (p.1 - p.2) * (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ))
        = ((-1 : ℂ) ^ (p.1 + p.2 + 1) * (-1 : ℂ) ^ (p.1 - p.2)) *
            ((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp (2 * ((p.1 + p.2 + 1 : ℤ) : ℂ) * Complex.I * z) *
              (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) := by ring
      _ = -((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp (2 * ((p.1 + p.2 + 1 : ℤ) : ℂ) * Complex.I * z) *
              (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) := by
            rw [hs, neg_one_mul]
      _ = -((((q ^ (((p.1 : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp ((2 * (p.1 : ℂ) + 1) * Complex.I * z)) *
            (((q ^ (((p.2 : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp ((2 * (p.2 : ℂ) + 1) * Complex.I * z))) := by
            rw [hcore]
  rw [hE, hO]
  ring

theorem theta4_sq_add_theta1_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    theta4 z q ^ 2 + theta1 z q ^ 2 =
      theta4 z (q ^ (1 / 2 : ℝ)) * theta3 0 (q ^ (1 / 2 : ℝ)) := by
  have hr0 : 0 < q ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hr1 : q ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  let f : ℤ → ℂ := fun n => ((-1 : ℂ) ^ n * (((q ^ (1 / 2 : ℝ)) ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)
  let g : ℤ → ℂ := fun n => (((q ^ (1 / 2 : ℝ)) ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)
  have hf : Summable fun n => ‖f n‖ := by
    have h := summable_norm_r3 hr0 hr1 z
    refine h.congr fun n => ?_
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_sign_mul]
  have hg : Summable fun n => ‖g n‖ := by
    have h := summable_norm_r3 hr0 hr1 0
    refine h.congr fun n => ?_
    dsimp only [g]
    simp only [mul_zero, Complex.exp_zero, mul_one]
  have h4r : (∑' n : ℤ, f n) = theta4 z (q ^ (1 / 2 : ℝ)) := rfl
  have h3r0 : (∑' n : ℤ, g n) = theta3 0 (q ^ (1 / 2 : ℝ)) := by
    rw [theta3]
    refine tsum_congr fun n => ?_
    dsimp only [g]
    simp only [mul_zero, Complex.exp_zero, mul_one]
  have hprod : (∑' x : ℤ, f x) * (∑' y : ℤ, g y) =
      ∑' p : ℤ × ℤ, f p.1 * g p.2 :=
    tsum_mul_tsum_of_summable_norm hf hg
  rw [← h4r, ← h3r0, hprod]
  have hFsum : Summable (fun p : ℤ × ℤ => f p.1 * g p.2) := summable_prod_mul hf hg
  rw [tsum_split_evenOdd (fun u v => f u * g v) hFsum]
  have hE : (∑' p : ℤ × ℤ, f (p.1 + p.2) * g (p.1 - p.2)) = theta4 z q ^ 2 := by
    have hT := summable_norm_t4 hq0 hq1 z
    rw [sq, theta4, tsum_mul_tsum_of_summable_norm hT hT]
    refine tsum_congr fun p => ?_
    have hcore := dup_fg_inl hq0 z p.1 p.2
    dsimp only [f, g]
    have hs : (-1 : ℂ) ^ (p.1 + p.2) = (-1) ^ p.1 * (-1) ^ p.2 := zpow_sign_add p.1 p.2
    calc ((-1 : ℂ) ^ (p.1 + p.2) * (((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
            Complex.exp (2 * ((p.1 + p.2 : ℤ) : ℂ) * Complex.I * z) *
          (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)
        = (-1 : ℂ) ^ (p.1 + p.2) *
            ((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp (2 * ((p.1 + p.2 : ℤ) : ℂ) * Complex.I * z) *
              (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) := by ring
      _ = (-1 : ℂ) ^ (p.1 + p.2) *
            ((((q ^ ((p.1 : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) * Complex.exp (2 * (p.1 : ℂ) * Complex.I * z)) *
              (((q ^ ((p.2 : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) * Complex.exp (2 * (p.2 : ℂ) * Complex.I * z))) := by
            rw [hcore]
      _ = (((-1 : ℂ) ^ p.1 * ((q ^ ((p.1 : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
              Complex.exp (2 * (p.1 : ℂ) * Complex.I * z)) *
            (((-1 : ℂ) ^ p.2 * ((q ^ ((p.2 : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
              Complex.exp (2 * (p.2 : ℂ) * Complex.I * z)) := by
            rw [hs]; ring
  have hO : (∑' p : ℤ × ℤ, f (p.1 + p.2 + 1) * g (p.1 - p.2)) = theta1 z q ^ 2 := by
    let G : ℤ → ℂ := fun n =>
      ((-1 : ℂ) ^ n * ((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)
    have hG : Summable fun n => ‖G n‖ := by
      have h := summable_norm_t2 hq0 hq1 z
      refine h.congr fun n => ?_
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_sign_mul]
    have hGprod : (∑' x : ℤ, G x) * (∑' y : ℤ, G y) =
        ∑' p : ℤ × ℤ, G p.1 * G p.2 :=
      tsum_mul_tsum_of_summable_norm hG hG
    have htheta : theta1 z q ^ 2 = - ∑' p : ℤ × ℤ, G p.1 * G p.2 := by
      have hS : theta1 z q = -Complex.I * (∑' n : ℤ, G n) := rfl
      have hI2 : (-Complex.I) * (-Complex.I) = -1 := by
        rw [neg_mul_neg, ← sq, Complex.I_sq]
      have hsquare : theta1 z q ^ 2 = (-Complex.I) * (-Complex.I) *
          ((∑' n : ℤ, G n) * (∑' n : ℤ, G n)) := by
        rw [hS, sq]
        ring
      rw [hsquare, hGprod, hI2, neg_one_mul]
    rw [htheta, ← tsum_neg]
    refine tsum_congr fun p => ?_
    have hcore := dup_fg_inr hq0 z p.1 p.2
    dsimp only [f, g, G]
    have hs : (-1 : ℂ) ^ (p.1 + p.2 + 1) = -((-1) ^ p.1 * (-1) ^ p.2) := by
      rw [neg_one_zpow_add_one, zpow_sign_add]
    calc ((-1 : ℂ) ^ (p.1 + p.2 + 1) *
            (((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
            Complex.exp (2 * ((p.1 + p.2 + 1 : ℤ) : ℂ) * Complex.I * z) *
          (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)
        = (-1 : ℂ) ^ (p.1 + p.2 + 1) *
            ((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp (2 * ((p.1 + p.2 + 1 : ℤ) : ℂ) * Complex.I * z) *
              (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) := by ring
      _ = -(((-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2) *
            ((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp (2 * ((p.1 + p.2 + 1 : ℤ) : ℂ) * Complex.I * z) *
              (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ))) := by
            rw [hs]; ring
      _ = -(((-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2) *
            ((((q ^ (((p.1 : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp ((2 * (p.1 : ℂ) + 1) * Complex.I * z)) *
              (((q ^ (((p.2 : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp ((2 * (p.2 : ℂ) + 1) * Complex.I * z)))) := by
            rw [hcore]
      _ = -((((-1 : ℂ) ^ p.1 * ((q ^ (((p.1 : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
              Complex.exp ((2 * (p.1 : ℂ) + 1) * Complex.I * z)) *
            (((-1 : ℂ) ^ p.2 * ((q ^ (((p.2 : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
              Complex.exp ((2 * (p.2 : ℂ) + 1) * Complex.I * z))) := by
            ring
  rw [hE, hO]

theorem theta4_sq_sub_theta1_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    theta4 z q ^ 2 - theta1 z q ^ 2 =
      theta3 z (q ^ (1 / 2 : ℝ)) * theta4 0 (q ^ (1 / 2 : ℝ)) := by
  have hr0 : 0 < q ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hr1 : q ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  let f : ℤ → ℂ := fun n => (((q ^ (1 / 2 : ℝ)) ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * z)
  let g : ℤ → ℂ := fun n => (-1 : ℂ) ^ n * (((q ^ (1 / 2 : ℝ)) ^ ((n : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)
  have hf : Summable fun n => ‖f n‖ := summable_norm_r3 hr0 hr1 z
  have hg : Summable fun n => ‖g n‖ := by
    have h := summable_norm_r3 hr0 hr1 0
    refine h.congr fun n => ?_
    dsimp only [g]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    rw [norm_sign_mul]
  have h3r : (∑' n : ℤ, f n) = theta3 z (q ^ (1 / 2 : ℝ)) := rfl
  have h4r0 : (∑' n : ℤ, g n) = theta4 0 (q ^ (1 / 2 : ℝ)) := by
    rw [theta4]
    refine tsum_congr fun n => ?_
    dsimp only [g]
    simp only [mul_zero, Complex.exp_zero, mul_one]
  have hprod : (∑' x : ℤ, f x) * (∑' y : ℤ, g y) =
      ∑' p : ℤ × ℤ, f p.1 * g p.2 :=
    tsum_mul_tsum_of_summable_norm hf hg
  rw [← h3r, ← h4r0, hprod]
  have hFsum : Summable (fun p : ℤ × ℤ => f p.1 * g p.2) := summable_prod_mul hf hg
  rw [tsum_split_evenOdd (fun u v => f u * g v) hFsum]
  have hE : (∑' p : ℤ × ℤ, f (p.1 + p.2) * g (p.1 - p.2)) = theta4 z q ^ 2 := by
    have hT := summable_norm_t4 hq0 hq1 z
    rw [sq, theta4, tsum_mul_tsum_of_summable_norm hT hT]
    refine tsum_congr fun p => ?_
    have hcore := dup_fg_inl hq0 z p.1 p.2
    dsimp only [f, g]
    have hs : (-1 : ℂ) ^ (p.1 - p.2) = (-1) ^ p.1 * (-1) ^ p.2 := zpow_sign_sub p.1 p.2
    calc ((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
            Complex.exp (2 * ((p.1 + p.2 : ℤ) : ℂ) * Complex.I * z)) *
          ((-1 : ℂ) ^ (p.1 - p.2) * (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ))
        = (-1 : ℂ) ^ (p.1 - p.2) *
            ((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp (2 * ((p.1 + p.2 : ℤ) : ℂ) * Complex.I * z) *
              (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) := by ring
      _ = (-1 : ℂ) ^ (p.1 - p.2) *
            ((((q ^ ((p.1 : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) * Complex.exp (2 * (p.1 : ℂ) * Complex.I * z)) *
              (((q ^ ((p.2 : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) * Complex.exp (2 * (p.2 : ℂ) * Complex.I * z))) := by
            rw [hcore]
      _ = (((-1 : ℂ) ^ p.1 * ((q ^ ((p.1 : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
              Complex.exp (2 * (p.1 : ℂ) * Complex.I * z)) *
            (((-1 : ℂ) ^ p.2 * ((q ^ ((p.2 : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) *
              Complex.exp (2 * (p.2 : ℂ) * Complex.I * z)) := by
            rw [hs]; ring
  have hO : (∑' p : ℤ × ℤ, f (p.1 + p.2 + 1) * g (p.1 - p.2)) = -theta1 z q ^ 2 := by
    let G : ℤ → ℂ := fun n =>
      ((-1 : ℂ) ^ n * ((q ^ (((n : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
        Complex.exp ((2 * (n : ℂ) + 1) * Complex.I * z)
    have hG : Summable fun n => ‖G n‖ := by
      have h := summable_norm_t2 hq0 hq1 z
      refine h.congr fun n => ?_
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_sign_mul]
    have hGprod : (∑' x : ℤ, G x) * (∑' y : ℤ, G y) =
        ∑' p : ℤ × ℤ, G p.1 * G p.2 :=
      tsum_mul_tsum_of_summable_norm hG hG
    have htheta : -theta1 z q ^ 2 = ∑' p : ℤ × ℤ, G p.1 * G p.2 := by
      have hS : theta1 z q = -Complex.I * (∑' n : ℤ, G n) := rfl
      have hI2 : (-Complex.I) * (-Complex.I) = -1 := by
        rw [neg_mul_neg, ← sq, Complex.I_sq]
      have hsquare : theta1 z q ^ 2 = (-Complex.I) * (-Complex.I) *
          ((∑' n : ℤ, G n) * (∑' n : ℤ, G n)) := by
        rw [hS, sq]
        ring
      rw [hsquare, hGprod, hI2, neg_one_mul, neg_neg]
    rw [htheta]
    refine tsum_congr fun p => ?_
    have hcore := dup_fg_inr hq0 z p.1 p.2
    dsimp only [f, g, G]
    have hs : (-1 : ℂ) ^ (p.1 - p.2) = (-1) ^ p.1 * (-1) ^ p.2 := zpow_sign_sub p.1 p.2
    calc ((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
            Complex.exp (2 * ((p.1 + p.2 + 1 : ℤ) : ℂ) * Complex.I * z)) *
          ((-1 : ℂ) ^ (p.1 - p.2) * (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ))
        = (-1 : ℂ) ^ (p.1 - p.2) *
            ((((q ^ (1 / 2 : ℝ)) ^ (((p.1 + p.2 + 1 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp (2 * ((p.1 + p.2 + 1 : ℤ) : ℂ) * Complex.I * z) *
              (((q ^ (1 / 2 : ℝ)) ^ (((p.1 - p.2 : ℤ) : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ)) := by ring
      _ = (-1 : ℂ) ^ (p.1 - p.2) *
            ((((q ^ (((p.1 : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp ((2 * (p.1 : ℂ) + 1) * Complex.I * z)) *
              (((q ^ (((p.2 : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ) *
              Complex.exp ((2 * (p.2 : ℂ) + 1) * Complex.I * z))) := by
            rw [hcore]
      _ = (((-1 : ℂ) ^ p.1 * ((q ^ (((p.1 : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
              Complex.exp ((2 * (p.1 : ℂ) + 1) * Complex.I * z)) *
            (((-1 : ℂ) ^ p.2 * ((q ^ (((p.2 : ℝ) + 1 / 2) ^ (2 : ℕ)) : ℝ) : ℂ)) *
              Complex.exp ((2 * (p.2 : ℂ) + 1) * Complex.I * z)) := by
            rw [hs]; ring
  rw [hE, hO]
  ring

theorem jacobi_theta_quartic_id {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    (theta2 0 q) ^ 2 * (theta4 z q) ^ 2 - (theta3 0 q) ^ 2 * (theta1 z q) ^ 2 =
      (theta4 0 q) ^ 2 * (theta2 z q) ^ 2 := by
  have hr0 : 0 < q ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hr1 : q ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  set A : ℂ := theta3 0 (q ^ (1 / 2 : ℝ)) with hA
  set B : ℂ := theta4 0 (q ^ (1 / 2 : ℝ)) with hB
  set a : ℂ := theta3 z (q ^ (1 / 2 : ℝ)) with ha
  set b : ℂ := theta4 z (q ^ (1 / 2 : ℝ)) with hb
  have h1z := theta3_sq_add_theta2_sq hq0 hq1 z
  have h2z := theta3_sq_sub_theta2_sq hq0 hq1 z
  have h3z := theta4_sq_add_theta1_sq hq0 hq1 z
  have h4z := theta4_sq_sub_theta1_sq hq0 hq1 z
  have h10 := theta3_sq_add_theta2_sq hq0 hq1 0
  have h20 := theta3_sq_sub_theta2_sq hq0 hq1 0
  have h40 := theta4_sq_sub_theta1_sq hq0 hq1 0
  have htz := theta1_zero hq0
  rw [htz, zero_pow two_ne_zero, sub_zero] at h40
  rw [← ha, ← hA] at h1z
  rw [← hb, ← hB] at h2z
  rw [← hb, ← hA] at h3z
  rw [← ha, ← hB] at h4z
  rw [← hA] at h10
  rw [← hB] at h20
  rw [← hA, ← hB] at h40
  have e3z : theta3 z q ^ 2 = (a * A + b * B) / 2 := by
    have hm : (2 : ℂ) * theta3 z q ^ 2 = a * A + b * B := by linear_combination h1z + h2z
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact hm
  have e2z : theta2 z q ^ 2 = (a * A - b * B) / 2 := by
    have hm : (2 : ℂ) * theta2 z q ^ 2 = a * A - b * B := by linear_combination h1z - h2z
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact hm
  have e4z : theta4 z q ^ 2 = (b * A + a * B) / 2 := by
    have hm : (2 : ℂ) * theta4 z q ^ 2 = b * A + a * B := by linear_combination h3z + h4z
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact hm
  have e1z : theta1 z q ^ 2 = (b * A - a * B) / 2 := by
    have hm : (2 : ℂ) * theta1 z q ^ 2 = b * A - a * B := by linear_combination h3z - h4z
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact hm
  have e30 : theta3 0 q ^ 2 = (A ^ 2 + B ^ 2) / 2 := by
    have hm : (2 : ℂ) * theta3 0 q ^ 2 = A ^ 2 + B ^ 2 := by linear_combination h10 + h20
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact hm
  have e20 : theta2 0 q ^ 2 = (A ^ 2 - B ^ 2) / 2 := by
    have hm : (2 : ℂ) * theta2 0 q ^ 2 = A ^ 2 - B ^ 2 := by linear_combination h10 - h20
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact hm
  have e40 : theta4 0 q ^ 2 = A * B := h40
  rw [e20, e4z, e30, e1z, e40, e2z]
  ring


/-! ## Real-axis bound, strip-boundary lower bounds, and `jacobiSnParam` versions -/

private lemma complex_eq_ofReal_re_of_im_zero {w : ℂ} (hw : w.im = 0) : w = (w.re : ℂ) :=
  Complex.ext rfl (by simp [hw])

theorem jacobiSn_real_norm_le_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : ℝ) :
    ‖jacobiSn k (x : ℂ)‖ ≤ 1 := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  have hq1 : nome k < 1 := (nome_mem_Ioo hk0 hk1).2
  have hK : 0 < ellipK k := ellipK_pos hk0.le hk1
  have hlog : Real.log (nome k) = -Real.pi * ellipK' k / ellipK k := by
    rw [nome, Real.log_exp]
  set z : ℂ := (Real.pi : ℂ) * (x : ℂ) / (2 * (ellipK k : ℂ)) with hz
  have hz_eq : z = ((Real.pi * x / (2 * ellipK k) : ℝ) : ℂ) := by
    rw [hz]
    push_cast
    ring
  have hz_im : z.im = 0 := by
    rw [hz_eq]
    exact Complex.ofReal_im _
  have hz_conj : starRingEnd ℂ z = z := Complex.conj_eq_iff_im.mpr hz_im
  have hstrip : |z.im| < -(1 / 2) * Real.log (nome k) := by
    rw [hz_im, abs_zero, hlog]
    have hpos : 0 < Real.pi * ellipK' k / (2 * ellipK k) := by
      have := ellipK'_pos hk0 hk1
      positivity
    have heq : -(1 / 2) * (-Real.pi * ellipK' k / ellipK k) =
        Real.pi * ellipK' k / (2 * ellipK k) := by
      field_simp [hK.ne']
    rw [heq]
    exact hpos
  have hθ4 : theta4 z (nome k) ≠ 0 := theta4_ne_zero_on_strip hq0 hq1 hstrip
  have him1 : (theta1 z (nome k)).im = 0 := by
    have h := theta1_conj hq0 z
    rw [hz_conj] at h
    exact Complex.conj_eq_iff_im.mp h
  have him2 : (theta2 z (nome k)).im = 0 := by
    have h := theta2_conj hq0 z
    rw [hz_conj] at h
    exact Complex.conj_eq_iff_im.mp h
  have him4 : (theta4 z (nome k)).im = 0 := by
    have h := theta4_conj hq0 z
    rw [hz_conj] at h
    exact Complex.conj_eq_iff_im.mp h
  have h20 := theta2_zero_pos hq0 hq1
  have h30 := theta3_zero_pos hq0 hq1
  have h40 := theta4_zero_pos hq0 hq1
  have hquartic := jacobi_theta_quartic_id hq0 hq1 z
  have hreal : (theta2 0 (nome k)).re ^ 2 * (theta4 z (nome k)).re ^ 2 -
        (theta3 0 (nome k)).re ^ 2 * (theta1 z (nome k)).re ^ 2 =
      (theta4 0 (nome k)).re ^ 2 * (theta2 z (nome k)).re ^ 2 := by
    have h := hquartic
    rw [complex_eq_ofReal_re_of_im_zero h20.2, complex_eq_ofReal_re_of_im_zero h30.2,
      complex_eq_ofReal_re_of_im_zero h40.2, complex_eq_ofReal_re_of_im_zero him1,
      complex_eq_ofReal_re_of_im_zero him2, complex_eq_ofReal_re_of_im_zero him4] at h
    exact_mod_cast h
  have hY : 0 < (theta2 0 (nome k)).re := h20.1
  have hVne : (theta4 z (nome k)).re ≠ 0 := by
    intro hh
    exact hθ4 (Complex.ext hh him4)
  have hineq : (theta3 0 (nome k)).re ^ 2 * (theta1 z (nome k)).re ^ 2 ≤
      (theta2 0 (nome k)).re ^ 2 * (theta4 z (nome k)).re ^ 2 := by
    have hnn : 0 ≤ (theta4 0 (nome k)).re ^ 2 * (theta2 z (nome k)).re ^ 2 := by positivity
    linarith [hreal]
  set ratio : ℝ := ((theta3 0 (nome k)).re * (theta1 z (nome k)).re) /
      ((theta2 0 (nome k)).re * (theta4 z (nome k)).re) with hratio_def
  have hratio : ratio ^ 2 ≤ 1 := by
    have hden : 0 < ((theta2 0 (nome k)).re * (theta4 z (nome k)).re) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero hY.ne' hVne)
    rw [hratio_def, div_pow, div_le_one hden]
    nlinarith [hineq]
  have hsn : jacobiSn k (x : ℂ) = (ratio : ℂ) := by
    rw [jacobiSn, ← hz]
    rw [complex_eq_ofReal_re_of_im_zero h30.2, complex_eq_ofReal_re_of_im_zero h20.2,
      complex_eq_ofReal_re_of_im_zero him1, complex_eq_ofReal_re_of_im_zero him4]
    have hb : ((theta2 0 (nome k)).re : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    have hd : ((theta4 z (nome k)).re : ℂ) ≠ 0 := by exact_mod_cast hVne
    rw [hratio_def]
    push_cast
    field_simp [hb, hd]
  rw [hsn, Complex.norm_real]
  exact abs_le.mpr ⟨by nlinarith [hratio, sq_nonneg (1 + ratio)],
    by nlinarith [hratio, sq_nonneg (1 - ratio)]⟩

theorem jacobiSn_half_strip_boundary_norm {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : ℝ) :
    ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k / 2))‖ =
        (theta3 0 (nome k)).re / (theta2 0 (nome k)).re ∧
      ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k / 2))‖ =
        (theta3 0 (nome k)).re / (theta2 0 (nome k)).re := by
  have hq0 : 0 < nome k := (nome_mem_Ioo hk0 hk1).1
  have hq1 : nome k < 1 := (nome_mem_Ioo hk0 hk1).2
  have hK : 0 < ellipK k := ellipK_pos hk0.le hk1
  have hK' : 0 < ellipK' k := ellipK'_pos hk0 hk1
  have hlog : Real.log (nome k) = -Real.pi * ellipK' k / ellipK k := by
    rw [nome, Real.log_exp]
  have h30 := theta3_zero_pos hq0 hq1
  have h20 := theta2_zero_pos hq0 hq1
  have hA : ‖theta3 0 (nome k) / theta2 0 (nome k)‖ =
      (theta3 0 (nome k)).re / (theta2 0 (nome k)).re := by
    rw [norm_div, complex_eq_ofReal_re_of_im_zero h30.2,
      complex_eq_ofReal_re_of_im_zero h20.2, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg h30.1.le, Real.norm_of_nonneg h20.1.le]
    simp
  set w : ℂ := (x : ℂ) + Complex.I * (ellipK' k / 2) with hw
  set z : ℂ := (Real.pi : ℂ) * w / (2 * (ellipK k : ℂ)) with hz
  have hz_eq : z = ((Real.pi * x / (2 * ellipK k) : ℝ) : ℂ) +
      Complex.I * ((Real.pi * ellipK' k / (4 * ellipK k) : ℝ) : ℂ) := by
    rw [hz, hw]
    push_cast
    field_simp
    ring
  have hz_im : z.im = Real.pi * ellipK' k / (4 * ellipK k) := by
    rw [hz_eq]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hstrip : |z.im| < -(1 / 2) * Real.log (nome k) := by
    rw [hz_im, hlog]
    have heq : -(1 / 2) * (-Real.pi * ellipK' k / ellipK k) =
        Real.pi * ellipK' k / (2 * ellipK k) := by
      field_simp [hK.ne']
    rw [heq]
    have hpos : 0 < Real.pi * ellipK' k / (4 * ellipK k) := by positivity
    rw [abs_of_pos hpos]
    have e1 : Real.pi * ellipK' k / (4 * ellipK k) =
        (Real.pi * ellipK' k / ellipK k) / 4 := by ring
    have e2 : Real.pi * ellipK' k / (2 * ellipK k) =
        (Real.pi * ellipK' k / ellipK k) / 2 := by ring
    rw [e1, e2]
    have hApos : 0 < Real.pi * ellipK' k / ellipK k := div_pos (by positivity) hK
    linarith
  have hθ4 : theta4 z (nome k) ≠ 0 := theta4_ne_zero_on_strip hq0 hq1 hstrip
  have hconjz : starRingEnd ℂ z = ((Real.pi * x / (2 * ellipK k) : ℝ) : ℂ) -
      Complex.I * ((Real.pi * ellipK' k / (4 * ellipK k) : ℝ) : ℂ) := by
    rw [hz_eq]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hz_shift : z = starRingEnd ℂ z +
      Complex.I * ((Real.pi : ℂ) * (ellipK' k : ℂ) / (2 * (ellipK k : ℂ))) := by
    rw [hconjz, hz_eq]
    have heq1 : ((Real.pi : ℂ) * (ellipK' k : ℂ) / (2 * (ellipK k : ℂ))) =
        ((Real.pi * ellipK' k / (2 * ellipK k) : ℝ) : ℂ) := by push_cast; ring
    rw [heq1]
    have h2 : Real.pi * ellipK' k / (2 * ellipK k) =
        2 * (Real.pi * ellipK' k / (4 * ellipK k)) := by
      field_simp [hK.ne']
      ring
    rw [h2]
    push_cast
    ring
  have hshift1 : theta1 z (nome k) =
      Complex.I * ((nome k) ^ (-(1 / 4 : ℝ)) : ℝ) * Complex.exp (-Complex.I * starRingEnd ℂ z) *
        theta4 (starRingEnd ℂ z) (nome k) := by
    have h := theta1_shift_I_K' hk0 hk1 (starRingEnd ℂ z)
    rw [← hz_shift] at h
    exact h
  have hnormθ4 : ‖theta4 (starRingEnd ℂ z) (nome k)‖ = ‖theta4 z (nome k)‖ := by
    rw [← theta4_conj hq0 z, Complex.norm_conj]
  have hratio : ‖theta1 z (nome k)‖ = ‖theta4 z (nome k)‖ := by
    rw [hshift1, norm_mul, norm_mul, norm_mul]
    have hI : ‖Complex.I‖ = 1 := Complex.norm_I
    have hQ : ‖(((nome k) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)‖ = (nome k) ^ (-(1 / 4 : ℝ)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hq0 _).le]
    have hE : ‖Complex.exp (-Complex.I * starRingEnd ℂ z)‖ = Real.exp (-z.im) := by
      rw [Complex.norm_exp]
      congr 1
      rw [hconjz, hz_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hI, one_mul, hQ, hnormθ4, hE, hz_im]
    have hqpow : (nome k) ^ (-(1 / 4 : ℝ)) = Real.exp (-Real.log (nome k) / 4) := by
      rw [Real.rpow_def_of_pos hq0]
      congr 1
      ring
    rw [hqpow, ← Real.exp_add, hlog]
    have heq2 : -(-Real.pi * ellipK' k / ellipK k) / 4 +
        -(Real.pi * ellipK' k / (4 * ellipK k)) = 0 := by
      field_simp [hK.ne']
      ring
    rw [heq2, Real.exp_zero, one_mul]
  have hsn : ‖jacobiSn k w‖ = ‖theta3 0 (nome k) / theta2 0 (nome k)‖ := by
    rw [jacobiSn]
    change ‖theta3 0 (nome k) / theta2 0 (nome k) *
      (theta1 ((Real.pi : ℂ) * w / (2 * (ellipK k : ℂ))) (nome k) /
        theta4 ((Real.pi : ℂ) * w / (2 * (ellipK k : ℂ))) (nome k))‖ = _
    rw [show (Real.pi : ℂ) * w / (2 * (ellipK k : ℂ)) = z from hz.symm]
    rw [norm_mul, norm_div, norm_div, hratio, div_self (norm_ne_zero_iff.mpr hθ4), mul_one]
  have hplus : ‖jacobiSn k w‖ = (theta3 0 (nome k)).re / (theta2 0 (nome k)).re := by
    rw [hsn, hA]
  constructor
  · exact hplus
  · have hconjw : (x : ℂ) - Complex.I * (ellipK' k / 2) = starRingEnd ℂ w := by
      rw [hw]
      simp only [map_add, map_mul, map_ofNat, map_div₀, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconjw, jacobiSn_conj hk0 hk1, Complex.norm_conj]
    exact hplus

theorem jacobiSn_half_strip_boundary_ge_tanh {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : ℝ) :
    (1 < ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k / 2))‖ ∧
      Real.tanh |((x : ℂ) + Complex.I * (ellipK' k / 2)).re| ≤
        ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k / 2))‖ ∧
      Real.tanh |((x : ℂ) + Complex.I * (ellipK' k / 2)).re| <
        ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k / 2))‖) ∧
    (1 < ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k / 2))‖ ∧
      Real.tanh |((x : ℂ) - Complex.I * (ellipK' k / 2)).re| ≤
        ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k / 2))‖ ∧
      Real.tanh |((x : ℂ) - Complex.I * (ellipK' k / 2)).re| <
        ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k / 2))‖) := by
  have hq0 := (nome_mem_Ioo hk0 hk1).1
  have hq1 := (nome_mem_Ioo hk0 hk1).2
  have hlt := theta2_lt_theta3 hq0 hq1
  have hpos2 := (theta2_zero_pos hq0 hq1).1
  have hgt1 : (1 : ℝ) < (theta3 0 (nome k)).re / (theta2 0 (nome k)).re := by
    rw [lt_div_iff₀ hpos2]
    linarith
  have hnorm := jacobiSn_half_strip_boundary_norm hk0 hk1 x
  have hre_plus : ((x : ℂ) + Complex.I * (ellipK' k / 2)).re = x := by
    simp [Complex.add_re, Complex.mul_re]
  have hre_minus : ((x : ℂ) - Complex.I * (ellipK' k / 2)).re = x := by
    simp [Complex.sub_re, Complex.mul_re]
  have htanh : Real.tanh |x| < 1 := Real.tanh_lt_one |x|
  constructor
  · rw [hnorm.1, hre_plus]
    exact ⟨hgt1, by linarith [htanh.le], by linarith⟩
  · rw [hnorm.2, hre_minus]
    exact ⟨hgt1, by linarith [htanh.le], by linarith⟩

theorem jacobiSn_full_strip_boundary_ge_tanh {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : ℝ)
    (hx : jacobiSn k (x : ℂ) ≠ 0) :
    (1 < ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k : ℂ))‖ ∧
      Real.tanh |((x : ℂ) + Complex.I * (ellipK' k : ℂ)).re| ≤
        ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k : ℂ))‖ ∧
      Real.tanh |((x : ℂ) + Complex.I * (ellipK' k : ℂ)).re| <
        ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k : ℂ))‖) ∧
    (1 < ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k : ℂ))‖ ∧
      Real.tanh |((x : ℂ) - Complex.I * (ellipK' k : ℂ)).re| ≤
        ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k : ℂ))‖ ∧
      Real.tanh |((x : ℂ) - Complex.I * (ellipK' k : ℂ)).re| <
        ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k : ℂ))‖) := by
  have hq0 := (nome_mem_Ioo hk0 hk1).1
  have hq1 := (nome_mem_Ioo hk0 hk1).2
  have hpos2 := (theta2_zero_pos hq0 hq1).1
  have hpos3 := (theta3_zero_pos hq0 hq1).1
  have hgt1 : (1 : ℝ) < (theta3 0 (nome k)).re / (theta2 0 (nome k)).re := by
    rw [lt_div_iff₀ hpos2]
    linarith [theta2_lt_theta3 hq0 hq1]
  have hAnorm : ‖theta3 0 (nome k) / theta2 0 (nome k)‖ =
      (theta3 0 (nome k)).re / (theta2 0 (nome k)).re := by
    rw [norm_div, complex_eq_ofReal_re_of_im_zero (theta3_zero_pos hq0 hq1).2,
      complex_eq_ofReal_re_of_im_zero (theta2_zero_pos hq0 hq1).2,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hpos3.le,
      Real.norm_of_nonneg hpos2.le]
    simp
  have hshift := jacobiSn_add_I_K' hk0 hk1 hx
  have hnorm : ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k : ℂ))‖ =
      ‖theta3 0 (nome k) / theta2 0 (nome k)‖ ^ 2 / ‖jacobiSn k (x : ℂ)‖ := by
    rw [hshift, norm_div, norm_pow]
  have hreal : ‖jacobiSn k (x : ℂ)‖ ≤ 1 := jacobiSn_real_norm_le_one hk0 hk1 x
  have hpossn : 0 < ‖jacobiSn k (x : ℂ)‖ := norm_pos_iff.mpr hx
  have hA2_gt1 : (1 : ℝ) < ‖theta3 0 (nome k) / theta2 0 (nome k)‖ ^ 2 := by
    rw [hAnorm]
    nlinarith
  have hbound : ‖theta3 0 (nome k) / theta2 0 (nome k)‖ ^ 2 ≤
      ‖theta3 0 (nome k) / theta2 0 (nome k)‖ ^ 2 / ‖jacobiSn k (x : ℂ)‖ := by
    rw [le_div_iff₀ hpossn]
    nlinarith [hA2_gt1, hreal]
  have hre_plus : ((x : ℂ) + Complex.I * (ellipK' k : ℂ)).re = x := by
    simp [Complex.add_re, Complex.mul_re]
  have hre_minus : ((x : ℂ) - Complex.I * (ellipK' k : ℂ)).re = x := by
    simp [Complex.sub_re, Complex.mul_re]
  have htanh := Real.tanh_lt_one |x|
  have hplus_gt : 1 < ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k : ℂ))‖ := by
    rw [hnorm]
    linarith
  constructor
  · rw [hre_plus]
    refine ⟨hplus_gt, ?_, ?_⟩
    · linarith [htanh.le, hplus_gt]
    · linarith
  · have hconj : (x : ℂ) - Complex.I * (ellipK' k : ℂ) =
        starRingEnd ℂ ((x : ℂ) + Complex.I * (ellipK' k : ℂ)) := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hnormm : ‖jacobiSn k ((x : ℂ) - Complex.I * (ellipK' k : ℂ))‖ =
        ‖jacobiSn k ((x : ℂ) + Complex.I * (ellipK' k : ℂ))‖ := by
      rw [hconj, jacobiSn_conj hk0 hk1, Complex.norm_conj]
    rw [hre_minus, hnormm]
    refine ⟨hplus_gt, ?_, ?_⟩
    · linarith [htanh.le, hplus_gt]
    · linarith

theorem jacobiSnParam_half_strip_boundary_norm {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (x : ℝ) :
    ‖jacobiSnParam m ((x : ℂ) + Complex.I * (ellipK'm m / 2))‖ =
        (theta3 0 (nome (Real.sqrt m))).re / (theta2 0 (nome (Real.sqrt m))).re ∧
      ‖jacobiSnParam m ((x : ℂ) - Complex.I * (ellipK'm m / 2))‖ =
        (theta3 0 (nome (Real.sqrt m))).re / (theta2 0 (nome (Real.sqrt m))).re := by
  have hs0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hs1 : Real.sqrt m < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hm1
  exact jacobiSn_half_strip_boundary_norm hs0 hs1 x

theorem jacobiSnParam_half_strip_boundary_ge_tanh {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (x : ℝ) :
    (1 < ‖jacobiSnParam m ((x : ℂ) + Complex.I * (ellipK'm m / 2))‖ ∧
      Real.tanh |((x : ℂ) + Complex.I * (ellipK'm m / 2)).re| ≤
        ‖jacobiSnParam m ((x : ℂ) + Complex.I * (ellipK'm m / 2))‖ ∧
      Real.tanh |((x : ℂ) + Complex.I * (ellipK'm m / 2)).re| <
        ‖jacobiSnParam m ((x : ℂ) + Complex.I * (ellipK'm m / 2))‖) ∧
    (1 < ‖jacobiSnParam m ((x : ℂ) - Complex.I * (ellipK'm m / 2))‖ ∧
      Real.tanh |((x : ℂ) - Complex.I * (ellipK'm m / 2)).re| ≤
        ‖jacobiSnParam m ((x : ℂ) - Complex.I * (ellipK'm m / 2))‖ ∧
      Real.tanh |((x : ℂ) - Complex.I * (ellipK'm m / 2)).re| <
        ‖jacobiSnParam m ((x : ℂ) - Complex.I * (ellipK'm m / 2))‖) := by
  have hs0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hs1 : Real.sqrt m < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hm1
  exact jacobiSn_half_strip_boundary_ge_tanh hs0 hs1 x

theorem jacobiSnParam_full_strip_boundary_ge_tanh {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (x : ℝ)
    (hx : jacobiSnParam m (x : ℂ) ≠ 0) :
    (1 < ‖jacobiSnParam m ((x : ℂ) + Complex.I * (ellipK'm m : ℂ))‖ ∧
      Real.tanh |((x : ℂ) + Complex.I * (ellipK'm m : ℂ)).re| ≤
        ‖jacobiSnParam m ((x : ℂ) + Complex.I * (ellipK'm m : ℂ))‖ ∧
      Real.tanh |((x : ℂ) + Complex.I * (ellipK'm m : ℂ)).re| <
        ‖jacobiSnParam m ((x : ℂ) + Complex.I * (ellipK'm m : ℂ))‖) ∧
    (1 < ‖jacobiSnParam m ((x : ℂ) - Complex.I * (ellipK'm m : ℂ))‖ ∧
      Real.tanh |((x : ℂ) - Complex.I * (ellipK'm m : ℂ)).re| ≤
        ‖jacobiSnParam m ((x : ℂ) - Complex.I * (ellipK'm m : ℂ))‖ ∧
      Real.tanh |((x : ℂ) - Complex.I * (ellipK'm m : ℂ)).re| <
        ‖jacobiSnParam m ((x : ℂ) - Complex.I * (ellipK'm m : ℂ))‖) := by
  have hs0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hs1 : Real.sqrt m < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hm1
  exact jacobiSn_full_strip_boundary_ge_tanh hs0 hs1 x hx

end ConformalStripQuadrature.JacobiSnBounds
