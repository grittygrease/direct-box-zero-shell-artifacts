import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import HKZSp2s.VolumePacking

/-!
# Chernoff–Poisson–Jacobi Theta-Series Majorant (`U_theta`) with Arbitrary Real Shifts

Pure-mathematics formalization of Theorem 2.2:
1. One-dimensional shifted Gaussian Poisson summation from Mathlib's
   `Complex.tsum_exp_neg_quadratic` and `Real.tsum_exp_neg_mul_int_sq`:
   for all `a > 0` and `c : ℝ`,
     `∑' k : ℤ, exp (-π a (k + c)²) ≤ a^(-1/2) θ₃(0, e^{-π/a}) = θ₃(0, e^{-π a})`.
2. Interval integer count bound `⌊1 + 2 R / √y⌋₊` (shift-invariant).
3. Chernoff slice and induction over `Fin s` for any upper-triangular shear
   with arbitrary real shift `c : Fin s → ℝ` (yielding both `τ` and `t = 1/τ` forms).
4. Double Jacobi duality bound `θ₃(e^{-π τ y}) ≤ √(Y_under / min y Y_under) θ₃(e^{-π τ Y_under})`,
   composing with Theorem 1.3 (`SubThresholdDet`) for exact HKZ and multi-block slide bounds.
-/

namespace HKZSp2s

open scoped BigOperators Real
open Complex

/-- One-dimensional Jacobi theta constant `θ₃(0, e^{-π a}) = ∑_{k ∈ ℤ} exp(-π a k²)`. -/
noncomputable def theta3Exp (a : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-Real.pi * a * (k : ℝ) ^ 2)

/-- Summability of `exp(-π a n²)` over `ℕ` for `a > 0`, by comparison with a geometric series. -/
theorem summable_exp_neg_pi_mul_nat_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
  have hlt : Real.exp (-Real.pi * a) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    (summable_geometric_of_lt_one (Real.exp_pos _).le hlt)
  intro n
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (n : ℕ) ≤ n * n := Nat.le_mul_self n
    have : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast this
    simpa [sq] using this
  have hpa : 0 < Real.pi * a := mul_pos Real.pi_pos ha
  nlinarith

/-- Summability of `exp(-π a k²)` over `ℤ` for `a > 0`. -/
theorem summable_exp_neg_pi_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => Real.exp (-Real.pi * a * (k : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_exp_neg_pi_mul_nat_sq ha
  · simpa [neg_sq] using summable_exp_neg_pi_mul_nat_sq ha

/-- Summability of the shifted Gaussian `exp(-π a (k + c)²)` over `ℤ` for `a > 0, c ∈ ℝ`. -/
theorem summable_exp_neg_pi_mul_shifted_sq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun k : ℤ => Real.exp (-Real.pi * a * ((k : ℝ) + c) ^ 2)) := by
  have hbase := (summable_exp_neg_pi_mul_int_sq (half_pos ha)).mul_left
    (Real.exp (Real.pi * a * c ^ 2))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ hbase
  intro k
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hquad : (k : ℝ) ^ 2 / 2 - c ^ 2 ≤ ((k : ℝ) + c) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) + 2 * c)]
  have hpa : 0 < Real.pi * a := mul_pos Real.pi_pos ha
  nlinarith

/-- Standard series form `θ₃(0, e^{-π a}) = 1 + 2 ∑_{n=0}^∞ exp(-π a (n+1)²)`. -/
theorem theta3Exp_eq_one_add_two_tsum {a : ℝ} (ha : 0 < a) :
    theta3Exp a = 1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * a * ((n : ℝ) + 1) ^ 2) := by
  unfold theta3Exp
  have hs := summable_exp_neg_pi_mul_int_sq ha
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat]
  · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Real.exp_zero, nsmul_eq_mul, Nat.cast_ofNat]
    congr 2
    let f : ℕ → ℝ := fun n => Real.exp (-Real.pi * a * (n : ℝ) ^ 2)
    change ∑' n : ℕ+, f n = ∑' n : ℕ, Real.exp (-Real.pi * a * ((n : ℝ) + 1) ^ 2)
    rw [tsum_pnat_eq_tsum_succ]
    congr 1; ext n; simp [f]
  · intro k; push_cast; ring_nf
  · exact hs

/-- `θ₃(0, e^{-π a}) ≥ 1` (and in particular strictly positive) for all `a > 0`. -/
theorem one_le_theta3Exp {a : ℝ} (ha : 0 < a) : 1 ≤ theta3Exp a := by
  rw [theta3Exp_eq_one_add_two_tsum ha]
  have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-Real.pi * a * ((n : ℝ) + 1) ^ 2) :=
    tsum_nonneg (fun _ => (Real.exp_pos _).le)
  linarith

theorem theta3Exp_pos {a : ℝ} (ha : 0 < a) : 0 < theta3Exp a :=
  lt_of_lt_of_le zero_lt_one (one_le_theta3Exp ha)

/-- Jacobi theta duality: `θ₃(0, e^{-π a}) = a^(-1/2) * θ₃(0, e^{-π / a})` for `a > 0`. -/
theorem theta3Exp_jacobi_duality {a : ℝ} (ha : 0 < a) :
    theta3Exp a = a ^ (-(1 / 2 : ℝ)) * theta3Exp (1 / a) := by
  unfold theta3Exp
  rw [Real.tsum_exp_neg_mul_int_sq ha, one_div, Real.rpow_neg ha.le]
  have harg : (∑' n : ℤ, Real.exp (-Real.pi / a * (n : ℝ) ^ 2)) =
      ∑' k : ℤ, Real.exp (-Real.pi * (1 / a) * (k : ℝ) ^ 2) :=
    tsum_congr fun k => by congr 1; ring
  exact congrArg ((a ^ (1 / 2 : ℝ))⁻¹ * ·) harg

/-- Monotonicity: `θ₃(0, e^{-π b}) ≤ θ₃(0, e^{-π a})` whenever `0 < a ≤ b`. -/
theorem theta3Exp_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    theta3Exp b ≤ theta3Exp a := by
  unfold theta3Exp
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine Summable.tsum_le_tsum ?_ (summable_exp_neg_pi_mul_int_sq hb)
    (summable_exp_neg_pi_mul_int_sq ha)
  intro k
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hp : 0 ≤ Real.pi * (b - a) := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hab)
  have hdiff : 0 ≤ Real.pi * (b - a) * (k : ℝ) ^ 2 := mul_nonneg hp hsq
  linarith

/-- Exact 1D shifted Gaussian Poisson summation identity (for real `a > 0` and real `c`). -/
theorem shifted_gaussian_poisson_eq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * ((k : ℂ) + c) ^ 2)) =
      (1 / (a : ℂ) ^ (1 / 2 : ℂ)) *
        ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * n * c) := by
  have ha_re : 0 < (a : ℂ).re := by simpa using ha
  have h := Complex.tsum_exp_neg_quadratic ha_re (-(a : ℂ) * (c : ℂ))
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hlhs :
      (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * ((k : ℂ) + c) ^ 2)) =
        Complex.exp (-(Real.pi : ℂ) * a * (c : ℂ) ^ 2) *
          ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * (k : ℂ) ^ 2 +
            2 * Real.pi * (-(a : ℂ) * c) * k) := by
    rw [← tsum_mul_left]
    congr 1; ext k
    rw [← Complex.exp_add]
    congr 1; ring
  have hrhs :
      (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * (-(a : ℂ) * c)) ^ 2)) =
        Complex.exp ((Real.pi : ℂ) * a * (c : ℂ) ^ 2) *
          ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
            2 * Real.pi * Complex.I * n * c) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Complex.exp_add]
    congr 1
    field_simp [ha_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hlhs, h, hrhs]
  have hcancel : Complex.exp (-(Real.pi : ℂ) * a * (c : ℂ) ^ 2) *
      Complex.exp ((Real.pi : ℂ) * a * (c : ℂ) ^ 2) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    Complex.exp (-(Real.pi : ℂ) * a * (c : ℂ) ^ 2) *
      (1 / (a : ℂ) ^ (1 / 2 : ℂ) *
        (Complex.exp ((Real.pi : ℂ) * a * (c : ℂ) ^ 2) *
          ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
            2 * Real.pi * Complex.I * n * c)))
        = (Complex.exp (-(Real.pi : ℂ) * a * (c : ℂ) ^ 2) *
            Complex.exp ((Real.pi : ℂ) * a * (c : ℂ) ^ 2)) *
          (1 / (a : ℂ) ^ (1 / 2 : ℂ) *
            ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
              2 * Real.pi * Complex.I * n * c)) := by ring
    _ = 1 / (a : ℂ) ^ (1 / 2 : ℂ) *
          ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
            2 * Real.pi * Complex.I * n * c) := by rw [hcancel, one_mul]

/-- Shifted Gaussian Poisson inequality: for all `a > 0` and ALL real shifts `c : ℝ`,
`∑' k : ℤ, exp(-π a (k + c)²) ≤ a^(-1/2) * θ₃(0, e^{-π / a})`. -/
theorem shifted_gaussian_le_dual_theta3 {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∑' k : ℤ, Real.exp (-Real.pi * a * ((k : ℝ) + c) ^ 2)) ≤
      a ^ (-(1 / 2 : ℝ)) * theta3Exp (1 / a) := by
  have hpoi := shifted_gaussian_poisson_eq ha c
  have hsum_lhs : Summable (fun k : ℤ => Real.exp (-Real.pi * a * ((k : ℝ) + c) ^ 2)) :=
    summable_exp_neg_pi_mul_shifted_sq ha c
  have hsum_rhs : Summable (fun n : ℤ => Real.exp (-Real.pi / a * (n : ℝ) ^ 2)) := by
    have := summable_exp_neg_pi_mul_int_sq (div_pos one_pos ha)
    convert this using 1; ext n; ring_nf
  have hnorm_lhs :
      ‖∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * ((k : ℂ) + c) ^ 2)‖ =
        ∑' k : ℤ, Real.exp (-Real.pi * a * ((k : ℝ) + c) ^ 2) := by
    have hterm : ∀ k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * ((k : ℂ) + c) ^ 2) =
        ((Real.exp (-Real.pi * a * ((k : ℝ) + c) ^ 2)) : ℂ) := fun k => by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [tsum_congr hterm, ← Complex.ofReal_tsum]
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le))
  have hnorm_term : ∀ n : ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * n * c)‖ = Real.exp (-Real.pi / a * (n : ℝ) ^ 2) := by
    intro n
    rw [Complex.norm_exp]
    congr 1
    have hre : (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * n * c).re = -Real.pi / a * (n : ℝ) ^ 2 := by
      have h1 : -(Real.pi : ℂ) / (a : ℂ) * (n : ℂ) ^ 2 =
          ((-Real.pi / a * (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      have h2 : (2 : ℂ) * Real.pi * Complex.I * n * c =
          ((2 * Real.pi * n * c : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
      ring
    exact hre
  have hnorm_pref : ‖(1 / (a : ℂ) ^ (1 / 2 : ℂ))‖ = a ^ (-(1 / 2 : ℝ)) := by
    have hpow : (a : ℂ) ^ (1 / 2 : ℂ) = ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [this, ← Complex.ofReal_cpow ha.le (1 / 2)]
    rw [one_div, norm_inv, hpow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ha _).le, ← Real.rpow_neg ha.le]
  have hbound :
      ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * n * c)‖ ≤
        ∑' n : ℤ, Real.exp (-Real.pi / a * (n : ℝ) ^ 2) := by
    calc
      ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
            2 * Real.pi * Complex.I * n * c)‖
          ≤ ∑' n : ℤ, ‖Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
              2 * Real.pi * Complex.I * n * c)‖ :=
            norm_tsum_le_tsum_norm (by simpa [hnorm_term] using hsum_rhs)
      _ = ∑' n : ℤ, Real.exp (-Real.pi / a * (n : ℝ) ^ 2) := by simp_rw [hnorm_term]
  calc
    (∑' k : ℤ, Real.exp (-Real.pi * a * ((k : ℝ) + c) ^ 2))
        = ‖∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * ((k : ℂ) + c) ^ 2)‖ := hnorm_lhs.symm
    _ = ‖(1 / (a : ℂ) ^ (1 / 2 : ℂ)) *
          ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
            2 * Real.pi * Complex.I * n * c)‖ := by rw [hpoi]
    _ = a ^ (-(1 / 2 : ℝ)) *
          ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2 +
            2 * Real.pi * Complex.I * n * c)‖ := by rw [norm_mul, hnorm_pref]
    _ ≤ a ^ (-(1 / 2 : ℝ)) * ∑' n : ℤ, Real.exp (-Real.pi / a * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg ha.le _)
    _ = a ^ (-(1 / 2 : ℝ)) * theta3Exp (1 / a) := by
          have harg : (∑' n : ℤ, Real.exp (-Real.pi / a * (n : ℝ) ^ 2)) =
              ∑' n : ℤ, Real.exp (-Real.pi * (1 / a) * (n : ℝ) ^ 2) :=
            tsum_congr fun n => by congr 1; ring
          exact congrArg (a ^ (-(1 / 2 : ℝ)) * ·) harg

/-- Main 1D shifted-Gaussian bound: for all `a > 0` and ALL real shifts `c : ℝ`,
`∑' k : ℤ, exp(-π a (k + c)²) ≤ θ₃(0, e^{-π a})`. -/
theorem shifted_gaussian_le_theta3Exp {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∑' k : ℤ, Real.exp (-Real.pi * a * ((k : ℝ) + c) ^ 2)) ≤ theta3Exp a := by
  rw [theta3Exp_jacobi_duality ha]
  exact shifted_gaussian_le_dual_theta3 ha c

/-- Shift-invariant interval integer count bound: at most `⌊1 + 2R / √y⌋₊` integers `k`
satisfy `y * (k + c)² ≤ R²`. -/
theorem int_interval_card_le {R y c : ℝ} (hR : 0 ≤ R) (hy : 0 < y)
    (S : Finset ℤ) (hS : ∀ k ∈ S, y * ((k : ℝ) + c) ^ 2 ≤ R ^ 2) :
    S.card ≤ Nat.floor (1 + 2 * R / Real.sqrt y) := by
  set r := R / Real.sqrt y
  have hr : 0 ≤ r := div_nonneg hR (Real.sqrt_nonneg y)
  set lo : ℤ := Int.ceil (-c - r)
  set hi : ℤ := Int.floor (-c + r)
  have hsub : S ⊆ Finset.Icc lo hi := by
    intro k hk
    have hsq : ((k : ℝ) + c) ^ 2 ≤ r ^ 2 := by
      simp only [r, div_pow, Real.sq_sqrt hy.le]
      exact (le_div_iff₀ hy).mpr (by linarith [hS k hk])
    have habs : |(k : ℝ) + c| ≤ r := by
      nlinarith [abs_nonneg ((k : ℝ) + c), sq_abs ((k : ℝ) + c)]
    rw [abs_le] at habs
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Int.ceil_le.mpr (by linarith)
    · exact Int.le_floor.mpr (by linarith)
  have hcard_le : S.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
  have hIcc_card : (Finset.Icc lo hi).card = (hi + 1 - lo).toNat := by
    rw [Int.card_Icc]
  have hle_real : ((hi + 1 - lo : ℤ) : ℝ) ≤ 1 + 2 * r := by
    push_cast
    have h1 : (hi : ℝ) ≤ -c + r := Int.floor_le _
    have h2 : -c - r ≤ (lo : ℝ) := Int.le_ceil _
    linarith
  have htoNat_le : (hi + 1 - lo).toNat ≤ Nat.floor (1 + 2 * r) := by
    by_cases hneg : hi + 1 - lo ≤ 0
    · rw [Int.toNat_of_nonpos hneg]; exact Nat.zero_le _
    · push Not at hneg
      have hcast : ((hi + 1 - lo).toNat : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hneg.le
      exact Nat.le_floor (by rw [hcast]; exact hle_real)
  have h2r : 2 * r = 2 * R / Real.sqrt y := by simp only [r]; ring
  rw [h2r] at htoNat_le
  exact le_trans hcard_le (by rw [hIcc_card]; exact htoNat_le)

/-- Chernoff 1D slice bound: the finite Gaussian sum over any subset of the slice
`y * (k + c)² ≤ R²` is bounded by `min (θ₃(e^{-π τ y})) ⌊1 + 2R/√y⌋₊`. -/
theorem chernoff_slice_bound {τ y R c : ℝ} (hτ : 0 < τ) (hy : 0 < y) (hR : 0 ≤ R)
    (S : Finset ℤ) (hS : ∀ k ∈ S, y * ((k : ℝ) + c) ^ 2 ≤ R ^ 2) :
    ∑ k ∈ S, Real.exp (-Real.pi * τ * y * ((k : ℝ) + c) ^ 2) ≤
      min (theta3Exp (τ * y)) (Nat.floor (1 + 2 * R / Real.sqrt y) : ℝ) := by
  refine le_min ?_ ?_
  · calc
      ∑ k ∈ S, Real.exp (-Real.pi * τ * y * ((k : ℝ) + c) ^ 2)
          = ∑ k ∈ S, Real.exp (-Real.pi * (τ * y) * ((k : ℝ) + c) ^ 2) := by
            refine Finset.sum_congr rfl fun k _ => by ring_nf
      _ ≤ ∑' k : ℤ, Real.exp (-Real.pi * (τ * y) * ((k : ℝ) + c) ^ 2) :=
            (summable_exp_neg_pi_mul_shifted_sq (mul_pos hτ hy) c).sum_le_tsum S
              (fun _ _ => (Real.exp_pos _).le)
      _ ≤ theta3Exp (τ * y) := shifted_gaussian_le_theta3Exp (mul_pos hτ hy) c
  · calc
      ∑ k ∈ S, Real.exp (-Real.pi * τ * y * ((k : ℝ) + c) ^ 2)
          ≤ ∑ _k ∈ S, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Real.exp_le_one_iff.mpr (by
              have hnn : 0 ≤ Real.pi * τ * y * ((k : ℝ) + c) ^ 2 :=
                mul_nonneg (mul_nonneg (mul_pos Real.pi_pos hτ).le hy.le) (sq_nonneg _)
              linarith)
      _ = (S.card : ℝ) := by simp
      _ ≤ (Nat.floor (1 + 2 * R / Real.sqrt y) : ℝ) := by
            exact_mod_cast int_interval_card_le hR hy S hS

/-- Core Chernoff induction on `s` for the upper-triangular quadratic form
`∑ i, y i * (upperTriShear L c m i)² ≤ R²`. -/
private theorem chernoff_prod_ind :
    ∀ {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
      (y : Fin s → ℝ) (_hy : ∀ i, 0 < y i) {τ R : ℝ} (_hτ : 0 < τ) (_hR : 0 ≤ R)
      (E : Finset (Fin s → ℤ))
      (_hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2),
      ∑ m ∈ E, Real.exp (-Real.pi * τ * ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2) ≤
        ∏ i : Fin s, min (theta3Exp (τ * y i)) (Nat.floor (1 + 2 * R / Real.sqrt (y i)) : ℝ)
  | 0, _, _, _, _, _, _, _, _, E, _ => by
    have hcard : E.card ≤ 1 := by
      have : E ⊆ Finset.univ := Finset.subset_univ E
      exact le_trans (Finset.card_le_card this) (by simp)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.prod_empty]
    exact_mod_cast hcard
  | s + 1, L, c, y, hy, τ, R, hτ, hR, E, hE => by
    let L' : Matrix (Fin s) (Fin s) ℝ := fun i j => L i.succ j.succ
    let c' : Fin s → ℝ := fun i => c i.succ
    let y' : Fin s → ℝ := fun i => y i.succ
    let shift0 : (Fin s → ℤ) → ℝ :=
      fun m' => (∑ j : Fin s, L 0 j.succ * (m' j : ℝ)) + c 0
    have htail_shear : ∀ (m : Fin (s + 1) → ℤ) (i : Fin s),
        upperTriShear L c m i.succ = upperTriShear L' c' (fun j => m j.succ) i := by
      intro m i
      simp only [upperTriShear, L', c']
      congr 1; congr 1
      let f : Fin s → ℝ := fun j => L i.succ j.succ * (m j.succ : ℝ)
      let g : Fin (s + 1) → ℝ := fun j => L i.succ j * (m j : ℝ)
      symm
      refine Finset.sum_nbij (fun j : Fin s => j.succ) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ heq; exact Fin.succ_injective _ heq
      · intro j hj
        have hlt : i.succ < j := (Finset.mem_filter.mp hj).2
        have hne0 : j ≠ 0 := by intro h0; rw [h0] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt
        refine ⟨j.pred hne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_pred j hne0⟩
        exact Fin.succ_lt_succ_iff.mp (by rwa [Fin.succ_pred])
      · intro j _; rfl
    have hhead_shear : ∀ (m : Fin (s + 1) → ℤ),
        upperTriShear L c m 0 = (m 0 : ℝ) + shift0 (fun j => m j.succ) := by
      intro m
      simp only [upperTriShear, shift0]
      have hfilt :
          ∑ j ∈ Finset.univ.filter ((0 : Fin (s + 1)) < ·), L 0 j * (m j : ℝ) =
          ∑ j : Fin s, L 0 j.succ * (m j.succ : ℝ) := by
        symm
        refine Finset.sum_nbij (fun j : Fin s => j.succ) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos j⟩
        · intro j₁ _ j₂ _ heq; exact Fin.succ_injective _ heq
        · intro j hj
          have hpos : 0 < j := (Finset.mem_filter.mp hj).2
          have hne0 : j ≠ 0 := hpos.ne'
          exact ⟨j.pred hne0, Finset.mem_univ _, Fin.succ_pred j hne0⟩
        · intro j _; rfl
      rw [hfilt]; ring
    have hsplit_sum : ∀ m : Fin (s + 1) → ℤ,
        ∑ i : Fin (s + 1), y i * (upperTriShear L c m i) ^ 2 =
          y 0 * ((m 0 : ℝ) + shift0 (fun j => m j.succ)) ^ 2 +
          ∑ i : Fin s, y' i * (upperTriShear L' c' (fun j => m j.succ) i) ^ 2 := by
      intro m
      rw [Fin.sum_univ_succ, hhead_shear]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [htail_shear]
    -- Group `E` by tail `m' : Fin s → ℤ`.
    let tail : (Fin (s + 1) → ℤ) → (Fin s → ℤ) := fun m j => m j.succ
    let E' : Finset (Fin s → ℤ) := E.image tail
    let slice : (Fin s → ℤ) → Finset ℤ :=
      fun m' => (E.filter (fun m => tail m = m')).image (fun m => m 0)
    have hE'_bound : ∀ m' ∈ E', ∑ i : Fin s, y' i * (upperTriShear L' c' m' i) ^ 2 ≤ R ^ 2 := by
      intro m' hm'
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
      have htot := hE m hm
      rw [hsplit_sum] at htot
      have h0nn : 0 ≤ y 0 * ((m 0 : ℝ) + shift0 (tail m)) ^ 2 :=
        mul_nonneg (hy 0).le (sq_nonneg _)
      linarith
    have hslice_bound : ∀ m' ∈ E', ∀ k ∈ slice m', y 0 * ((k : ℝ) + shift0 m') ^ 2 ≤ R ^ 2 := by
      intro m' _ k hk
      obtain ⟨m, hm_f, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hm, htm⟩ := Finset.mem_filter.mp hm_f
      have htot := hE m hm
      rw [hsplit_sum] at htot
      have htail_nn : 0 ≤ ∑ i : Fin s, y' i * (upperTriShear L' c' (tail m) i) ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hy i.succ).le (sq_nonneg _)
      have htot' : y 0 * ((m 0 : ℝ) + shift0 m') ^ 2 +
          ∑ i : Fin s, y' i * (upperTriShear L' c' (tail m) i) ^ 2 ≤ R ^ 2 := by
        simpa [tail, htm] using htot
      linarith
    have hregroup :
        ∑ m ∈ E, Real.exp (-Real.pi * τ * ∑ i : Fin (s + 1), y i * (upperTriShear L c m i) ^ 2) =
          ∑ m' ∈ E',
            Real.exp (-Real.pi * τ * ∑ i : Fin s, y' i * (upperTriShear L' c' m' i) ^ 2) *
            ∑ k ∈ slice m', Real.exp (-Real.pi * τ * y 0 * ((k : ℝ) + shift0 m') ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := tail)
        (fun m hm => Finset.mem_image_of_mem tail hm)]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun m => m 0) ?_ ?_ ?_ ?_
      · intro m hm; exact Finset.mem_image_of_mem _ hm
      · intro m₁ hm₁ m₂ hm₂ h0
        have ht₁ := (Finset.mem_filter.mp hm₁).2
        have ht₂ := (Finset.mem_filter.mp hm₂).2
        ext i
        refine Fin.cases h0 ?_ i
        intro j
        exact congrFun (ht₁.trans ht₂.symm) j
      · intro k hk
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        exact ⟨m, hm, rfl⟩
      · intro m hm
        have htm : tail m = m' := (Finset.mem_filter.mp hm).2
        rw [hsplit_sum, ← Real.exp_add]
        congr 1
        have : (fun j => m j.succ) = m' := htm
        rw [this]
        ring
    rw [hregroup, Fin.prod_univ_succ]
    set M0 := min (theta3Exp (τ * y 0)) (Nat.floor (1 + 2 * R / Real.sqrt (y 0)) : ℝ)
    have hM0_nn : 0 ≤ M0 := le_min (theta3Exp_pos (mul_pos hτ (hy 0))).le (Nat.cast_nonneg _)
    have hstep :
        ∑ m' ∈ E',
          Real.exp (-Real.pi * τ * ∑ i : Fin s, y' i * (upperTriShear L' c' m' i) ^ 2) *
          ∑ k ∈ slice m', Real.exp (-Real.pi * τ * y 0 * ((k : ℝ) + shift0 m') ^ 2) ≤
        M0 * ∑ m' ∈ E',
          Real.exp (-Real.pi * τ * ∑ i : Fin s, y' i * (upperTriShear L' c' m' i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m' hm' => ?_
      rw [mul_comm M0]
      exact mul_le_mul_of_nonneg_left
        (chernoff_slice_bound hτ (hy 0) hR (slice m') (hslice_bound m' hm'))
        (Real.exp_pos _).le
    have hih := chernoff_prod_ind L' c' y' (fun i => hy i.succ) hτ hR E' hE'_bound
    exact le_trans hstep (mul_le_mul_of_nonneg_left hih hM0_nn)

/-- Theorem 2.2 (`u_theta_real_shift`): Chernoff–Poisson–Jacobi theta-series bound
for ANY upper-triangular shear `L`, ANY real shift `c : Fin s → ℝ`, ANY `τ > 0`,
and ANY positive lower bounds `0 < y_under i ≤ y i`. -/
theorem u_theta_real_shift {s : ℕ}
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y y_under : Fin s → ℝ) (hy_u : ∀ i, 0 < y_under i) (hle : ∀ i, y_under i ≤ y i)
    {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) (E : Finset (Fin s → ℤ))
    (hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2) :
    (E.card : ℝ) ≤
      Real.exp (Real.pi * τ * R ^ 2) *
        ∏ i : Fin s, min (theta3Exp (τ * y_under i))
                         (Nat.floor (1 + 2 * R / Real.sqrt (y_under i)) : ℝ) := by
  have hEu : ∀ m ∈ E, ∑ i : Fin s, y_under i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2 := by
    intro m hm
    calc
      ∑ i : Fin s, y_under i * (upperTriShear L c m i) ^ 2
          ≤ ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
      _ ≤ R ^ 2 := hE m hm
  have hchernoff :
      (E.card : ℝ) ≤
        Real.exp (Real.pi * τ * R ^ 2) *
          ∑ m ∈ E, Real.exp (-Real.pi * τ * ∑ i : Fin s, y_under i * (upperTriShear L c m i) ^ 2) := by
    rw [Finset.mul_sum]
    calc
      (E.card : ℝ) = ∑ _m ∈ E, (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ E, Real.exp (Real.pi * τ * R ^ 2) *
            Real.exp (-Real.pi * τ * ∑ i : Fin s, y_under i * (upperTriShear L c m i) ^ 2) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [← Real.exp_add]
          exact Real.one_le_exp (by
            have hpt : 0 ≤ Real.pi * τ := (mul_pos Real.pi_pos hτ).le
            have hsub : 0 ≤ R ^ 2 - ∑ i : Fin s, y_under i * (upperTriShear L c m i) ^ 2 :=
              sub_nonneg.mpr (hEu m hm)
            have hmul := mul_nonneg hpt hsub
            linarith)
  exact le_trans hchernoff
    (mul_le_mul_of_nonneg_left (chernoff_prod_ind L c y_under hy_u hτ hR E hEu) (Real.exp_pos _).le)

/-- Equivalent `t = 1/τ` parameterization of Theorem 2.2. -/
theorem u_theta_real_shift_t {s : ℕ}
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y y_under : Fin s → ℝ) (hy_u : ∀ i, 0 < y_under i) (hle : ∀ i, y_under i ≤ y i)
    {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (E : Finset (Fin s → ℤ))
    (hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2) :
    (E.card : ℝ) ≤
      Real.exp (Real.pi * R ^ 2 / t) *
        ∏ i : Fin s, min (theta3Exp (y_under i / t))
                         (Nat.floor (1 + 2 * R / Real.sqrt (y_under i)) : ℝ) := by
  have h := u_theta_real_shift L c y y_under hy_u hle (inv_pos.mpr ht) hR E hE
  convert h using 2
  · congr 1; ring
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 2; ring

/-- Double Jacobi duality lemma for an HKZ-block entry:
`θ₃(e^{-π τ y}) ≤ √(Y_under / min y Y_under) * θ₃(e^{-π τ Y_under})`. -/
theorem theta3Exp_hkz_factor {τ y Y_under : ℝ} (hτ : 0 < τ) (hy : 0 < y) (hY : 0 < Y_under) :
    theta3Exp (τ * y) ≤
      Real.sqrt (Y_under / min y Y_under) * theta3Exp (τ * Y_under) := by
  set yt := min y Y_under
  have hyt : 0 < yt := lt_min hy hY
  have h1 : theta3Exp (τ * y) ≤ theta3Exp (τ * yt) :=
    theta3Exp_anti (mul_pos hτ hyt) (mul_le_mul_of_nonneg_left (min_le_left _ _) hτ.le)
  have h2 : theta3Exp (τ * yt) = (τ * yt) ^ (-(1 / 2 : ℝ)) * theta3Exp (1 / (τ * yt)) :=
    theta3Exp_jacobi_duality (mul_pos hτ hyt)
  have harg_le : 1 / (τ * Y_under) ≤ 1 / (τ * yt) :=
    one_div_le_one_div_of_le (mul_pos hτ hyt) (mul_le_mul_of_nonneg_left (min_le_right _ _) hτ.le)
  have h3 : theta3Exp (1 / (τ * yt)) ≤ theta3Exp (1 / (τ * Y_under)) :=
    theta3Exp_anti (div_pos one_pos (mul_pos hτ hY)) harg_le
  have h4 : theta3Exp (τ * Y_under) = (τ * Y_under) ^ (-(1 / 2 : ℝ)) * theta3Exp (1 / (τ * Y_under)) :=
    theta3Exp_jacobi_duality (mul_pos hτ hY)
  have hratio : (τ * yt) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (Y_under / yt) * (τ * Y_under) ^ (-(1 / 2 : ℝ)) := by
    have htY_pos : 0 < τ * Y_under := mul_pos hτ hY
    have hty_pos : 0 < τ * yt := mul_pos hτ hyt
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hty_pos.le, Real.rpow_neg htY_pos.le,
      Real.div_rpow hY.le hyt.le, Real.mul_rpow hτ.le hyt.le, Real.mul_rpow hτ.le hY.le]
    have hτp : τ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
    have hYp : Y_under ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hY _).ne'
    have hyp : yt ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hyt _).ne'
    field_simp [hτp, hYp, hyp]
  calc
    theta3Exp (τ * y) ≤ theta3Exp (τ * yt) := h1
    _ = (τ * yt) ^ (-(1 / 2 : ℝ)) * theta3Exp (1 / (τ * yt)) := h2
    _ ≤ (τ * yt) ^ (-(1 / 2 : ℝ)) * theta3Exp (1 / (τ * Y_under)) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (mul_pos hτ hyt).le _)
    _ = Real.sqrt (Y_under / yt) *
        ((τ * Y_under) ^ (-(1 / 2 : ℝ)) * theta3Exp (1 / (τ * Y_under))) := by rw [hratio]; ring
    _ = Real.sqrt (Y_under / yt) * theta3Exp (τ * Y_under) := by rw [← h4]

/-- Theorem 2.2 HKZ-block corollary composing `u_theta_real_shift`, double Jacobi duality,
and Theorem 1.3 (`sub_threshold_det_ineq`). -/
theorem u_theta_hkz_block {s : ℕ} (hs : 1 ≤ s) {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y : Fin s → ℝ) (hy : ∀ i, 0 < y i)
    (Y_under : ℝ) (hY : 0 < Y_under) (hY0 : Y_under ≤ y ⟨0, hs⟩)
    (hH : IsPrefixDomHermite γ 1 y)
    {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) (E : Finset (Fin s → ℤ))
    (hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2) :
    (E.card : ℝ) ≤
      Real.exp (Real.pi * τ * R ^ 2) * (γ s) ^ ((s : ℝ) / 2) * (theta3Exp (τ * Y_under)) ^ s := by
  have h1 := u_theta_real_shift L c y y hy (fun _ => le_rfl) hτ hR E hE
  have hprod_le :
      ∏ i : Fin s, min (theta3Exp (τ * y i)) (Nat.floor (1 + 2 * R / Real.sqrt (y i)) : ℝ) ≤
        (γ s) ^ ((s : ℝ) / 2) * (theta3Exp (τ * Y_under)) ^ s := by
    calc
      ∏ i : Fin s, min (theta3Exp (τ * y i)) (Nat.floor (1 + 2 * R / Real.sqrt (y i)) : ℝ)
          ≤ ∏ i : Fin s, theta3Exp (τ * y i) :=
            real_prod_le_prod (fun i _ => le_min (theta3Exp_pos (mul_pos hτ (hy i))).le
              (Nat.cast_nonneg _)) (fun i _ => min_le_left _ _)
      _ ≤ ∏ i : Fin s, (Real.sqrt (Y_under / min (y i) Y_under) * theta3Exp (τ * Y_under)) :=
            real_prod_le_prod (fun i _ => (theta3Exp_pos (mul_pos hτ (hy i))).le)
              (fun i _ => theta3Exp_hkz_factor hτ (hy i) hY)
      _ = (∏ i : Fin s, Real.sqrt (Y_under / min (y i) Y_under)) *
            (theta3Exp (τ * Y_under)) ^ s := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ ≤ (γ s) ^ ((s : ℝ) / 2) * (theta3Exp (τ * Y_under)) ^ s :=
            mul_le_mul_of_nonneg_right
              (prod_sqrt_ratio_le_hkz hγ hs y hy Y_under hY hY0 hH)
              (pow_nonneg (theta3Exp_pos (mul_pos hτ hY)).le _)
  calc
    (E.card : ℝ) ≤ Real.exp (Real.pi * τ * R ^ 2) *
        ∏ i : Fin s, min (theta3Exp (τ * y i)) (Nat.floor (1 + 2 * R / Real.sqrt (y i)) : ℝ) := h1
    _ ≤ Real.exp (Real.pi * τ * R ^ 2) *
        ((γ s) ^ ((s : ℝ) / 2) * (theta3Exp (τ * Y_under)) ^ s) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = Real.exp (Real.pi * τ * R ^ 2) * (γ s) ^ ((s : ℝ) / 2) *
        (theta3Exp (τ * Y_under)) ^ s := by ring

/-- Multi-block slide-reduction class bound for Theorem 2.2:
`|E| ≤ exp(π τ R²) * ∏ q, γ(len q)^(len q / 2) * θ₃(e^{-π τ Y q})^(len q)`. -/
theorem u_theta_slide_blocks {s p : ℕ} {γ : ℕ → ℝ} (hγ : IsHermiteConst γ)
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y : Fin s → ℝ) (hy : ∀ i, 0 < y i)
    (off len : Fin p → ℕ) (hlen_pos : ∀ q, 1 ≤ len q)
    (hbound : ∀ q, off q + len q ≤ s)
    (e : (Σ q : Fin p, Fin (len q)) ≃ Fin s)
    (he : ∀ q k, (e ⟨q, k⟩).val = off q + k.val)
    (Y : Fin p → ℝ) (hY : ∀ q, 0 < Y q)
    (hY0 : ∀ q, Y q ≤ y ⟨off q, by have := hlen_pos q; have := hbound q; omega⟩)
    (hH : ∀ q, IsPrefixDomHermite γ 1 (fun k : Fin (len q) => y ⟨off q + k.val, by have := hbound q; omega⟩))
    {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) (E : Finset (Fin s → ℤ))
    (hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2) :
    (E.card : ℝ) ≤
      Real.exp (Real.pi * τ * R ^ 2) *
        ∏ q : Fin p, (γ (len q)) ^ ((len q : ℝ) / 2) * (theta3Exp (τ * Y q)) ^ (len q) := by
  have h1 := u_theta_real_shift L c y y hy (fun _ => le_rfl) hτ hR E hE
  have hprod_le :
      ∏ i : Fin s, min (theta3Exp (τ * y i)) (Nat.floor (1 + 2 * R / Real.sqrt (y i)) : ℝ) ≤
        ∏ q : Fin p, (γ (len q)) ^ ((len q : ℝ) / 2) * (theta3Exp (τ * Y q)) ^ (len q) := by
    calc
      ∏ i : Fin s, min (theta3Exp (τ * y i)) (Nat.floor (1 + 2 * R / Real.sqrt (y i)) : ℝ)
          ≤ ∏ i : Fin s, theta3Exp (τ * y i) :=
            real_prod_le_prod (fun i _ => le_min (theta3Exp_pos (mul_pos hτ (hy i))).le
              (Nat.cast_nonneg _)) (fun i _ => min_le_left _ _)
      _ = ∏ q : Fin p, ∏ k : Fin (len q),
            theta3Exp (τ * y ⟨off q + k.val, by have := hbound q; omega⟩) := by
            rw [← Equiv.prod_comp e (fun i => theta3Exp (τ * y i)), Fintype.prod_sigma]
            refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun k _ => ?_
            congr 2; congr 1; exact Fin.ext (he q k)
      _ ≤ ∏ q : Fin p, (γ (len q)) ^ ((len q : ℝ) / 2) * (theta3Exp (τ * Y q)) ^ (len q) := by
            refine real_prod_le_prod
              (fun q _ => Finset.prod_nonneg fun k _ => (theta3Exp_pos (mul_pos hτ (hy _))).le)
              fun q _ => ?_
            calc
              ∏ k : Fin (len q), theta3Exp (τ * y ⟨off q + k.val, by have := hbound q; omega⟩)
                  ≤ ∏ k : Fin (len q),
                      (Real.sqrt (Y q / min (y ⟨off q + k.val, by have := hbound q; omega⟩) (Y q)) *
                        theta3Exp (τ * Y q)) :=
                    real_prod_le_prod (fun k _ => (theta3Exp_pos (mul_pos hτ (hy _))).le)
                      (fun k _ => theta3Exp_hkz_factor hτ (hy _) (hY q))
              _ = (∏ k : Fin (len q),
                    Real.sqrt (Y q / min (y ⟨off q + k.val, by have := hbound q; omega⟩) (Y q))) *
                    (theta3Exp (τ * Y q)) ^ (len q) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
              _ ≤ (γ (len q)) ^ ((len q : ℝ) / 2) * (theta3Exp (τ * Y q)) ^ (len q) :=
                    mul_le_mul_of_nonneg_right
                      (prod_sqrt_ratio_le_hkz hγ (hlen_pos q) _ (fun k => hy _) (Y q) (hY q)
                        (by simpa using hY0 q) (hH q))
                      (pow_nonneg (theta3Exp_pos (mul_pos hτ (hY q))).le _)
  exact le_trans h1 (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)

/-- Combined unconditional bound `|E| ≤ min U_pack U_theta` for arbitrary real shifts. -/
theorem card_le_min_u_pack_u_theta {s : ℕ} [NeZero s]
    (L : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (y z : Fin s → ℝ) (hz : ∀ i, 0 < z i) (hzy : ∀ i, z i ≤ y i)
    {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) (E : Finset (Fin s → ℤ))
    (hE : ∀ m ∈ E, ∑ i : Fin s, y i * (upperTriShear L c m i) ^ 2 ≤ R ^ 2) :
    (E.card : ℝ) ≤
      min (uPack s R z)
          (Real.exp (Real.pi * τ * R ^ 2) *
            ∏ i : Fin s, min (theta3Exp (τ * z i))
                             (Nat.floor (1 + 2 * R / Real.sqrt (z i)) : ℝ)) :=
  le_min (u_pack_real_shift L c y z hz hzy hR E hE)
         (u_theta_real_shift L c y z hz hzy hτ hR E hE)

end HKZSp2s
