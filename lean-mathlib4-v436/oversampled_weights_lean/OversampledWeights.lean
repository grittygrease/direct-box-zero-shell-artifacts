import Mathlib

/-!
# Closed-Form Truncated Lagrange-Adjoint Geometric-Series Weights

Unconditional identities over an arbitrary field `F` for truncated sums of
coefficients of formal power series `U(S) / (S - s_r)`, their degenerate
node limits (`s_r = 1` and `s_0 = 0`), the full oversampled Lagrange-adjoint
identity, the uncleared-denominator divisibility obstruction, and concrete
arithmetic checks over `ℚ` and `ZMod 10007` at `K = 5, N = 3`.
-/

open scoped BigOperators Polynomial PowerSeries

namespace OversampledWeights

/-! ## 1. Truncation to degree `≤ K` -/

/-- Truncation of a formal power series to a polynomial of degree at most `K`. -/
noncomputable def truncPS {F : Type*} [Semiring F] (K : ℕ) (f : F⟦X⟧) : F[X] :=
  ∑ u ∈ Finset.range (K + 1), Polynomial.monomial u (PowerSeries.coeff u f)

/-- Truncation of a polynomial to degree at most `K`. -/
noncomputable def truncPoly {F : Type*} [Semiring F] (K : ℕ) (U : F[X]) : F[X] :=
  ∑ u ∈ Finset.range (K + 1), Polynomial.monomial u (U.coeff u)

lemma truncPoly_eq_truncPS {F : Type*} [Semiring F] (K : ℕ) (U : F[X]) :
    truncPoly K U = truncPS K (U : F⟦X⟧) := by
  simp only [truncPoly, truncPS, Polynomial.coeff_coe]

@[simp]
lemma coeff_truncPS {F : Type*} [Semiring F] (K : ℕ) (f : F⟦X⟧) (n : ℕ) :
    (truncPS K f).coeff n = if n ≤ K then PowerSeries.coeff n f else 0 := by
  rw [truncPS, Polynomial.finsetSum_coeff]
  trans ∑ x ∈ Finset.range (K + 1), if x = n then PowerSeries.coeff x f else 0
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_monomial]
    exact Finsupp.single_apply
  · rw [Finset.sum_ite_eq']
    simp [Finset.mem_range]

@[simp]
lemma coeff_truncPoly {F : Type*} [Semiring F] (K : ℕ) (U : F[X]) (n : ℕ) :
    (truncPoly K U).coeff n = if n ≤ K then U.coeff n else 0 := by
  rw [truncPoly_eq_truncPS, coeff_truncPS, Polynomial.coeff_coe]

lemma truncPoly_eq_self_of_natDegree_le {F : Type*} [Semiring F] {K : ℕ} {U : F[X]}
    (hU : U.natDegree ≤ K) : truncPoly K U = U := by
  ext n
  rw [coeff_truncPoly]
  split_ifs with h
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hU (Nat.lt_of_not_ge h))).symm

lemma natDegree_truncPoly_le {F : Type*} [Semiring F] (K : ℕ) (U : F[X]) :
    (truncPoly K U).natDegree ≤ K := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_truncPoly, ite_eq_right (not_le_of_gt hn)]

lemma natDegree_truncPS_le {F : Type*} [Semiring F] (K : ℕ) (f : F⟦X⟧) :
    (truncPS K f).natDegree ≤ K := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_truncPS, ite_eq_right (not_le_of_gt hn)]

lemma eval_truncPoly {F : Type*} [CommSemiring F] (K : ℕ) (U : F[X]) (x : F) :
    (truncPoly K U).eval x = ∑ u ∈ Finset.range (K + 1), U.coeff u * x ^ u := by
  rw [truncPoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun u _ => Polynomial.eval_monomial

lemma eval_one_truncPoly {F : Type*} [CommSemiring F] (K : ℕ) (U : F[X]) :
    (truncPoly K U).eval 1 = ∑ u ∈ Finset.range (K + 1), U.coeff u := by
  rw [eval_truncPoly]
  simp

lemma eval_one_truncPS {F : Type*} [CommSemiring F] (K : ℕ) (f : F⟦X⟧) :
    (truncPS K f).eval 1 = ∑ u ∈ Finset.range (K + 1), PowerSeries.coeff u f := by
  rw [truncPS, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun u _ => by rw [Polynomial.eval_monomial, one_pow, mul_one]

lemma derivative_eval_one_truncPoly {F : Type*} [CommSemiring F] (K : ℕ) (U : F[X]) :
    (Polynomial.derivative (truncPoly K U)).eval 1 =
      ∑ u ∈ Finset.range (K + 1), (u : F) * U.coeff u := by
  rw [truncPoly, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, one_pow, mul_one, mul_comm]

lemma coeff_mul_truncPS_eq {F : Type*} [CommSemiring F] {K t : ℕ} (ht : t ≤ K)
    (f g : F⟦X⟧) :
    PowerSeries.coeff t (f * g) = PowerSeries.coeff t ((truncPS K f : F⟦X⟧) * g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (truncPS K f : F⟦X⟧) * PowerSeries.coeff j g)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiK : i ≤ K := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) ht
  rw [Polynomial.coeff_coe, coeff_truncPS, ite_eq_left hiK]

lemma coeff_mul_truncPoly_eq {F : Type*} [CommSemiring F] {K t : ℕ} (ht : t ≤ K)
    (U : F[X]) (g : F⟦X⟧) :
    PowerSeries.coeff t ((U : F⟦X⟧) * g) = PowerSeries.coeff t ((truncPoly K U : F⟦X⟧) * g) := by
  rw [truncPoly_eq_truncPS]
  exact coeff_mul_truncPS_eq ht (U : F⟦X⟧) g

lemma dvd_X_pow_sub_truncPoly {F : Type*} [CommRing F] (K : ℕ) (U : F[X]) :
    Polynomial.X ^ (K + 1) ∣ U - truncPoly K U := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, coeff_truncPoly, ite_eq_left (Nat.lt_succ_iff.mp hd), sub_self]

/-! ## 2. Formal geometric-series inverse of `X - C s` and truncated sums -/

/-- Formal power series `-s⁻¹ * ∑_{j ≥ 0} (X / s)^j`, representing `(X - s)⁻¹` when `s ≠ 0`. -/
noncomputable def invLinPower {F : Type*} [Field F] (s : F) : F⟦X⟧ :=
  PowerSeries.mk fun j => -(s⁻¹) ^ (j + 1)

@[simp]
lemma coeff_invLinPower {F : Type*} [Field F] (s : F) (j : ℕ) :
    PowerSeries.coeff j (invLinPower s) = -(s⁻¹) ^ (j + 1) :=
  PowerSeries.coeff_mk j _

/-- For `s ≠ 0`, `(C (-s) + X) * invLinPower s = 1` in `F⟦X⟧`. -/
theorem lin_mul_invLinPower {F : Type*} [Field F] {s : F} (hs : s ≠ 0) :
    (PowerSeries.C (-s) + PowerSeries.X) * invLinPower s = 1 := by
  ext n
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, add_zero, coeff_invLinPower, ite_eq_left rfl]
    simp [hs]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_invLinPower, coeff_invLinPower,
      ite_eq_right (Nat.succ_ne_zero m)]
    have hpow : (s⁻¹) ^ (m + 2) = s⁻¹ * (s⁻¹) ^ (m + 1) := by ring
    rw [hpow]
    field_simp [hs]
    ring

theorem X_sub_C_mul_invLinPower {F : Type*} [Field F] {s : F} (hs : s ≠ 0) :
    ((Polynomial.X - Polynomial.C s : F[X]) : F⟦X⟧) * invLinPower s = 1 := by
  have heq : ((Polynomial.X - Polynomial.C s : F[X]) : F⟦X⟧) =
      PowerSeries.C (-s) + PowerSeries.X := by
    simp [sub_eq_add_neg, add_comm]
  rw [heq]
  exact lin_mul_invLinPower hs

theorem invLinPower_mul_X_sub_C {F : Type*} [Field F] {s : F} (hs : s ≠ 0) :
    invLinPower s * ((Polynomial.X - Polynomial.C s : F[X]) : F⟦X⟧) = 1 := by
  rw [mul_comm]
  exact X_sub_C_mul_invLinPower hs

theorem invLinPower_eq_inv {F : Type*} [Field F] {s : F} (hs : s ≠ 0) :
    invLinPower s = (((Polynomial.X - Polynomial.C s : F[X]) : F⟦X⟧))⁻¹ := by
  have hc : PowerSeries.constantCoeff (((Polynomial.X - Polynomial.C s : F[X]) : F⟦X⟧)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe]
    simp [hs]
  exact (PowerSeries.eq_inv_iff_mul_eq_one hc).mpr (invLinPower_mul_X_sub_C hs)

/-- Convenience rewrite of `PowerSeries.coeff_mul` over `Finset.range (n + 1)`. -/
lemma coeff_mul_eq_sum_range {F : Type*} [CommSemiring F] (n : ℕ) (f g : F⟦X⟧) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]

/-- Reindexing identity for the sum of the first `K + 1` coefficients of `U * invLinPower s`. -/
lemma sum_coeff_mul_invLinPower_double {F : Type*} [Field F] (K : ℕ) (U : F[X]) (s : F) :
    ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower s) =
      -∑ u ∈ Finset.range (K + 1),
        U.coeff u * ∑ j ∈ Finset.range (K + 1 - u), (s⁻¹) ^ (j + 1) := by
  induction K with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one]
    rw [coeff_mul_eq_sum_range, Finset.sum_range_one, Polynomial.coeff_coe, coeff_invLinPower]
    simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, coeff_mul_eq_sum_range]
    have hlast :
        ∑ i ∈ Finset.range (K + 2),
          PowerSeries.coeff i (U : F⟦X⟧) * PowerSeries.coeff (K + 1 - i) (invLinPower s) =
        -∑ u ∈ Finset.range (K + 2), U.coeff u * (s⁻¹) ^ (K + 1 - u + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Polynomial.coeff_coe, coeff_invLinPower]
      ring
    rw [hlast, Finset.sum_range_succ (fun u => U.coeff u * (s⁻¹) ^ (K + 1 - u + 1)) (K + 1)]
    rw [Finset.sum_range_succ (fun u =>
      U.coeff u * ∑ j ∈ Finset.range (K + 2 - u), (s⁻¹) ^ (j + 1)) (K + 1)]
    have hsplit :
        ∑ u ∈ Finset.range (K + 1),
          U.coeff u * ∑ j ∈ Finset.range (K + 2 - u), (s⁻¹) ^ (j + 1) =
        (∑ u ∈ Finset.range (K + 1),
          U.coeff u * ∑ j ∈ Finset.range (K + 1 - u), (s⁻¹) ^ (j + 1)) +
        ∑ u ∈ Finset.range (K + 1), U.coeff u * (s⁻¹) ^ (K + 1 - u + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hsub : K + 2 - u = (K + 1 - u) + 1 := by
        have := Finset.mem_range.mp hu
        omega
      rw [hsub, Finset.sum_range_succ, mul_add]
    rw [hsplit]
    have hzero : K + 2 - (K + 1) = 1 := by omega
    have hzero' : K + 1 - (K + 1) = 0 := by omega
    rw [hzero, hzero', Finset.sum_range_one]
    ring

/-- Closed form for `∑_{t=0}^K [S^t](U(S) / (S - s))` when `s ≠ 0` and `s ≠ 1`,
valid for arbitrary `U : F[X]` via the degree-`≤ K` truncation `truncPoly K U`. -/
theorem sum_coeff_mul_invLinPower_eq {F : Type*} [Field F] (K : ℕ) (U : F[X])
    {s : F} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower s) =
      ((truncPoly K U).eval 1 - (s⁻¹) ^ (K + 1) * (truncPoly K U).eval s) / (1 - s) := by
  rw [sum_coeff_mul_invLinPower_double, eval_one_truncPoly, eval_truncPoly]
  have hinv_ne_one : s⁻¹ ≠ 1 := fun h => hs1 (by simpa using congrArg Inv.inv h)
  have hsub_ne : (1 : F) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hinv_sub_ne : s⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hinv_ne_one
  have hterm : ∀ u ∈ Finset.range (K + 1),
      -(U.coeff u * ∑ j ∈ Finset.range (K + 1 - u), (s⁻¹) ^ (j + 1)) =
        (U.coeff u - (s⁻¹) ^ (K + 1) * (U.coeff u * s ^ u)) / (1 - s) := by
    intro u hu
    have huK : u ≤ K + 1 := le_of_lt (Finset.mem_range.mp hu)
    have hpull :
        ∑ j ∈ Finset.range (K + 1 - u), (s⁻¹) ^ (j + 1) =
          s⁻¹ * ∑ j ∈ Finset.range (K + 1 - u), (s⁻¹) ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, geom_sum_eq hinv_ne_one]
    have hpow : (s⁻¹) ^ (K + 1 - u) = (s⁻¹) ^ (K + 1) * s ^ u := by
      calc
        (s⁻¹) ^ (K + 1 - u) = (s⁻¹) ^ (K + 1 - u) * (s⁻¹ * s) ^ u := by
          rw [inv_mul_cancel₀ hs0, one_pow, mul_one]
        _ = (s⁻¹) ^ (K + 1 - u) * (s⁻¹) ^ u * s ^ u := by
          rw [mul_pow, mul_assoc]
        _ = (s⁻¹) ^ (K + 1 - u + u) * s ^ u := by rw [← pow_add]
        _ = (s⁻¹) ^ (K + 1) * s ^ u := by rw [Nat.sub_add_cancel huK]
    rw [hpow]
    field_simp [hs0, hsub_ne, hinv_sub_ne]
    ring
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl hterm, ← Finset.sum_div,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Simplification of `sum_coeff_mul_invLinPower_eq` when `U.natDegree ≤ K`. -/
theorem sum_coeff_mul_invLinPower_eq_of_natDegree_le {F : Type*} [Field F] {K : ℕ} {U : F[X]}
    (hU : U.natDegree ≤ K) {s : F} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower s) =
      (U.eval 1 - (s⁻¹) ^ (K + 1) * U.eval s) / (1 - s) := by
  rw [sum_coeff_mul_invLinPower_eq K U hs0 hs1, truncPoly_eq_self_of_natDegree_le hU]

/-- Truncation cannot be omitted when `U.natDegree > K`: for any field `F` and `s ≠ 0, 1`,
`U = X^2, K = 0` has LHS `0` and untruncated RHS `1`. -/
theorem truncation_needed_ne_one {F : Type*} [Field F] {s : F} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    let U : F[X] := Polynomial.X ^ 2
    ∑ t ∈ Finset.range 1, PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower s) ≠
      (U.eval 1 - (s⁻¹) ^ 1 * U.eval s) / (1 - s) := by
  intro U
  have hlhs :
      ∑ t ∈ Finset.range 1, PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower s) = 0 := by
    rw [Finset.sum_range_one, coeff_mul_eq_sum_range, Finset.sum_range_one, Polynomial.coeff_coe]
    simp [U]
  have hrhs : (U.eval 1 - (s⁻¹) ^ 1 * U.eval s) / (1 - s) = 1 := by
    have hsub : (1 : F) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    simp only [U, Polynomial.eval_pow, Polynomial.eval_X, one_pow, pow_one]
    field_simp [hs0, hsub]
  rw [hlhs, hrhs]
  exact zero_ne_one

/-- Concrete truncation-necessity witness over `ℚ` at `K = 0, s = 2, U = X^2`. -/
theorem truncation_needed_ne_one_rat :
    let U : ℚ[X] := Polynomial.X ^ 2
    ∑ t ∈ Finset.range 1, PowerSeries.coeff t ((U : ℚ⟦X⟧) * invLinPower (2 : ℚ)) ≠
      (U.eval 1 - ((2 : ℚ)⁻¹) ^ 1 * U.eval 2) / (1 - 2) :=
  truncation_needed_ne_one (by norm_num) (by norm_num)

/-! ## 3. Degenerate node `s = 1` -/

/-- Closed form for `∑_{t=0}^K [S^t](U(S) / (S - 1))` over any field `F`,
valid for arbitrary `U : F[X]` via `truncPoly K U`. -/
theorem sum_coeff_mul_invLinPower_one_eq {F : Type*} [Field F] (K : ℕ) (U : F[X]) :
    ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower (1 : F)) =
      (Polynomial.derivative (truncPoly K U)).eval 1 -
        ((K + 1 : ℕ) : F) * (truncPoly K U).eval 1 := by
  rw [sum_coeff_mul_invLinPower_double, derivative_eval_one_truncPoly, eval_one_truncPoly]
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huK : u ≤ K + 1 := le_of_lt (Finset.mem_range.mp hu)
  simp only [inv_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub huK]
  ring

/-- Simplification of `sum_coeff_mul_invLinPower_one_eq` when `U.natDegree ≤ K`. -/
theorem sum_coeff_mul_invLinPower_one_eq_of_natDegree_le {F : Type*} [Field F] {K : ℕ} {U : F[X]}
    (hU : U.natDegree ≤ K) :
    ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower (1 : F)) =
      (Polynomial.derivative U).eval 1 - ((K + 1 : ℕ) : F) * U.eval 1 := by
  rw [sum_coeff_mul_invLinPower_one_eq K U, truncPoly_eq_self_of_natDegree_le hU]

/-- Truncation cannot be omitted at `s = 1` either: over any field `F`, `U = X^2, K = 0`
gives LHS `0` and untruncated RHS `2 - 1 = 1 ≠ 0`. -/
theorem truncation_needed_one {F : Type*} [Field F] :
    let U : F[X] := Polynomial.X ^ 2
    ∑ t ∈ Finset.range 1, PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower (1 : F)) ≠
      (Polynomial.derivative U).eval 1 - (1 : F) * U.eval 1 := by
  intro U
  have hlhs :
      ∑ t ∈ Finset.range 1, PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower (1 : F)) = 0 := by
    rw [Finset.sum_range_one, coeff_mul_eq_sum_range, Finset.sum_range_one, Polynomial.coeff_coe]
    simp [U]
  have hrhs : (Polynomial.derivative U).eval 1 - (1 : F) * U.eval 1 = 1 := by
    simp only [U, Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one]
    norm_num
  rw [hlhs, hrhs]
  exact zero_ne_one

/-- Concrete truncation-necessity witness at `s = 1` over `ℚ`. -/
theorem truncation_needed_one_rat :
    let U : ℚ[X] := Polynomial.X ^ 2
    ∑ t ∈ Finset.range 1, PowerSeries.coeff t ((U : ℚ⟦X⟧) * invLinPower (1 : ℚ)) ≠
      (Polynomial.derivative U).eval 1 - (1 : ℚ) * U.eval 1 :=
  truncation_needed_one

/-! ## 4. Node `s_0 = 0` (`M(S) = S * M_tilde(S)`) -/

/-- Summing coefficients `0..K` of a polynomial equals evaluating its truncation at `1`. -/
theorem sum_coeff_poly_eq_eval_one_trunc {F : Type*} [CommSemiring F] (K : ℕ) (U : F[X]) :
    ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t (U : F⟦X⟧) = (truncPoly K U).eval 1 := by
  rw [eval_one_truncPoly]
  simp only [Polynomial.coeff_coe]

/-- When `U.natDegree ≤ K`, summing coefficients `0..K` equals `U.eval 1`. -/
theorem sum_coeff_poly_eq_eval_one_of_natDegree_le {F : Type*} [CommSemiring F] {K : ℕ} {U : F[X]}
    (hU : U.natDegree ≤ K) :
    ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t (U : F⟦X⟧) = U.eval 1 := by
  rw [sum_coeff_poly_eq_eval_one_trunc, truncPoly_eq_self_of_natDegree_le hU]

lemma derivative_eval_zero_X_mul {F : Type*} [CommSemiring F] (M_tilde : F[X]) :
    (Polynomial.derivative (Polynomial.X * M_tilde)).eval 0 = M_tilde.eval 0 := by
  simp [Polynomial.derivative_mul]

/-- Exact weight formula at the node `s_0 = 0` when `M = X * M_tilde`. -/
theorem zero_node_weight_eq {F : Type*} [Field F] (K : ℕ) (M_tilde W : F[X]) :
    ((Polynomial.derivative (Polynomial.X * M_tilde)).eval 0)⁻¹ *
      ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t ((M_tilde * W : F[X]) : F⟦X⟧) =
        (truncPoly K (M_tilde * W)).eval 1 / M_tilde.eval 0 := by
  rw [derivative_eval_zero_X_mul, sum_coeff_poly_eq_eval_one_trunc, div_eq_inv_mul]

theorem zero_node_weight_eq_of_natDegree_le {F : Type*} [Field F] {K : ℕ} {M_tilde W : F[X]}
    (hdeg : (M_tilde * W).natDegree ≤ K) :
    ((Polynomial.derivative (Polynomial.X * M_tilde)).eval 0)⁻¹ *
      ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t ((M_tilde * W : F[X]) : F⟦X⟧) =
        (M_tilde * W).eval 1 / M_tilde.eval 0 := by
  rw [zero_node_weight_eq, truncPoly_eq_self_of_natDegree_le hdeg]

/-! ## 5. Full oversampled Lagrange-adjoint identity -/

/-- The degree-`K` coefficient of `(1 + X + ... + X^K) * f` equals `∑_{t=0}^K [X^t] f`. -/
theorem coeff_K_geom_mul {F : Type*} [CommSemiring F] (K : ℕ) (f : F⟦X⟧) :
    PowerSeries.coeff K ((∑ j ∈ Finset.range (K + 1), (PowerSeries.X : F⟦X⟧) ^ j) * f) =
      ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t f := by
  rw [Finset.sum_mul, map_sum]
  calc
    ∑ j ∈ Finset.range (K + 1), PowerSeries.coeff K ((PowerSeries.X : F⟦X⟧) ^ j * f)
        = ∑ j ∈ Finset.range (K + 1), PowerSeries.coeff (K - j) f := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [PowerSeries.coeff_X_pow_mul']
          exact ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t f := by
          have h := Finset.sum_range_reflect (fun t => PowerSeries.coeff t f) (K + 1)
          simpa using h

/-- Nodal polynomial `M(S) = ∏_{r=0}^{N-1} (S - s_r)`. -/
noncomputable def nodePoly {F : Type*} [CommRing F] {N : ℕ} (s : Fin N → F) : F[X] :=
  Lagrange.nodal Finset.univ s

lemma nodePoly_eq_prod {F : Type*} [CommRing F] {N : ℕ} (s : Fin N → F) :
    nodePoly s = ∏ r : Fin N, (Polynomial.X - Polynomial.C (s r)) :=
  rfl

lemma eval_zero_nodePoly {F : Type*} [CommRing F] {N : ℕ} (s : Fin N → F) :
    (nodePoly s).eval 0 = ∏ r : Fin N, (-s r) := by
  simp [nodePoly, Lagrange.eval_nodal]

lemma eval_zero_nodePoly_ne_zero {F : Type*} [Field F] {N : ℕ} {s : Fin N → F}
    (hs0 : ∀ r, s r ≠ 0) : (nodePoly s).eval 0 ≠ 0 := by
  rw [eval_zero_nodePoly, Finset.prod_ne_zero_iff]
  exact fun r _ => neg_ne_zero.mpr (hs0 r)

lemma constantCoeff_nodePoly_ne_zero {F : Type*} [Field F] {N : ℕ} {s : Fin N → F}
    (hs0 : ∀ r, s r ≠ 0) : PowerSeries.constantCoeff ((nodePoly s : F[X]) : F⟦X⟧) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  exact eval_zero_nodePoly_ne_zero hs0

private lemma coe_sum_poly {F : Type*} [CommSemiring F] {ι : Type*}
    (s : Finset ι) (f : ι → F[X]) :
    ((∑ i ∈ s, f i : F[X]) : F⟦X⟧) = ∑ i ∈ s, ((f i : F[X]) : F⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]

private lemma coe_prod_poly {F : Type*} [CommSemiring F] {ι : Type*}
    (s : Finset ι) (f : ι → F[X]) :
    ((∏ i ∈ s, f i : F[X]) : F⟦X⟧) = ∏ i ∈ s, ((f i : F[X]) : F⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]

/-- Product inverse identity: `M(S)⁻¹ = ∏_r invLinPower (s_r)` in `F⟦X⟧` when all `s_r ≠ 0`. -/
theorem nodePoly_inv_eq_prod_invLinPower {F : Type*} [Field F] {N : ℕ} {s : Fin N → F}
    (hs0 : ∀ r, s r ≠ 0) :
    ((nodePoly s : F[X]) : F⟦X⟧)⁻¹ = ∏ r : Fin N, invLinPower (s r) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (constantCoeff_nodePoly_ne_zero hs0)]
  rw [nodePoly_eq_prod, coe_prod_poly, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun r _ => ?_
  exact invLinPower_mul_X_sub_C (hs0 r)

/-- Single-node weight factor given nodal polynomial `M`, nonzero node `s_r`, and polynomial `U`. -/
noncomputable def lam0Weight {F : Type*} [Field F] [DecidableEq F]
    (K : ℕ) (M : F[X]) (s_r : F) (U : F[X]) : F :=
  (M.derivative.eval s_r)⁻¹ *
    if s_r = 1 then
      (Polynomial.derivative U).eval 1 - ((K + 1 : ℕ) : F) * U.eval 1
    else
      (U.eval 1 - (s_r⁻¹) ^ (K + 1) * U.eval s_r) / (1 - s_r)

lemma lam0Weight_one {F : Type*} [Field F] [DecidableEq F]
    (K : ℕ) (M : F[X]) (U : F[X]) :
    lam0Weight K M 1 U =
      (M.derivative.eval 1)⁻¹ *
        ((Polynomial.derivative U).eval 1 - ((K + 1 : ℕ) : F) * U.eval 1) := by
  simp [lam0Weight]

lemma lam0Weight_ne_one {F : Type*} [Field F] [DecidableEq F]
    (K : ℕ) (M : F[X]) {s_r : F} (hs1 : s_r ≠ 1) (U : F[X]) :
    lam0Weight K M s_r U =
      (M.derivative.eval s_r)⁻¹ *
        ((U.eval 1 - (s_r⁻¹) ^ (K + 1) * U.eval s_r) / (1 - s_r)) := by
  simp [lam0Weight, hs1]

/-- Oversampled Lagrange-adjoint weight `λ_r^{(0)}` for nonzero node list `s : Fin N → F`. -/
noncomputable def lam0 {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (K : ℕ) (s : Fin N → F) (U : F[X]) (r : Fin N) : F :=
  lam0Weight K (nodePoly s) (s r) U

lemma sum_coeff_mul_invLinPower_eq_branch {F : Type*} [Field F] [DecidableEq F]
    {K : ℕ} {U : F[X]} (hU : U.natDegree ≤ K) {s_r : F} (hs0 : s_r ≠ 0) :
    ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower s_r) =
      if s_r = 1 then
        (Polynomial.derivative U).eval 1 - ((K + 1 : ℕ) : F) * U.eval 1
      else
        (U.eval 1 - (s_r⁻¹) ^ (K + 1) * U.eval s_r) / (1 - s_r) := by
  split_ifs with h
  · subst h
    exact sum_coeff_mul_invLinPower_one_eq_of_natDegree_le hU
  · exact sum_coeff_mul_invLinPower_eq_of_natDegree_le hU hs0 h

/-- Partial-fraction expansion of `P / M` in `F⟦X⟧` for distinct nonzero nodes `s : Fin N → F`
and `P.degree < N`. -/
theorem poly_mul_nodePoly_inv_eq_sum {F : Type*} [Field F] {N : ℕ} {s : Fin N → F}
    (hinj : Function.Injective s) (hs0 : ∀ r, s r ≠ 0)
    {P : F[X]} (hP : P.degree < (N : WithBot ℕ)) :
    (P : F⟦X⟧) * ((nodePoly s : F[X]) : F⟦X⟧)⁻¹ =
      ∑ r : Fin N,
        PowerSeries.C (P.eval (s r) * ((nodePoly s).derivative.eval (s r))⁻¹) *
          invLinPower (s r) := by
  have hvs : Set.InjOn s ((Finset.univ : Finset (Fin N)) : Set (Fin N)) := hinj.injOn
  have hcard : P.degree < (Finset.univ : Finset (Fin N)).card := by
    simpa [Fintype.card_fin] using hP
  have hinterp :
      P = ∑ r : Fin N,
        Polynomial.C (P.eval (s r) * ((nodePoly s).derivative.eval (s r))⁻¹) *
          Lagrange.nodal ((Finset.univ : Finset (Fin N)).erase r) s := by
    have h1 := Lagrange.eq_interpolate hvs hcard
    rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C] at h1
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr : r ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ r
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hr,
      ← Lagrange.nodal_erase_eq_nodal_div hr]
    change Polynomial.C (((nodePoly s).derivative.eval (s r))⁻¹) *
        Lagrange.nodal ((Finset.univ : Finset (Fin N)).erase r) s *
        Polynomial.C (P.eval (s r)) = _
    rw [Polynomial.C_mul]
    ring
  have hM_mul_inv : ((nodePoly s : F[X]) : F⟦X⟧) * ((nodePoly s : F[X]) : F⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (constantCoeff_nodePoly_ne_zero hs0)
  conv_lhs => rw [hinterp]
  rw [coe_sum_poly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : r ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ r
  have hfac : nodePoly s =
      (Polynomial.X - Polynomial.C (s r)) *
        Lagrange.nodal ((Finset.univ : Finset (Fin N)).erase r) s :=
    Lagrange.nodal_eq_mul_nodal_erase hr
  have hquot :
      ((Lagrange.nodal ((Finset.univ : Finset (Fin N)).erase r) s : F[X]) : F⟦X⟧) *
        ((nodePoly s : F[X]) : F⟦X⟧)⁻¹ = invLinPower (s r) := by
    have hmul :
        ((Polynomial.X - Polynomial.C (s r) : F[X]) : F⟦X⟧) *
          (((Lagrange.nodal ((Finset.univ : Finset (Fin N)).erase r) s : F[X]) : F⟦X⟧) *
            ((nodePoly s : F[X]) : F⟦X⟧)⁻¹) =
        ((Polynomial.X - Polynomial.C (s r) : F[X]) : F⟦X⟧) * invLinPower (s r) := by
      rw [← mul_assoc, ← Polynomial.coe_mul, ← hfac, hM_mul_inv,
        X_sub_C_mul_invLinPower (hs0 r)]
    calc
      ((Lagrange.nodal ((Finset.univ : Finset (Fin N)).erase r) s : F[X]) : F⟦X⟧) *
          ((nodePoly s : F[X]) : F⟦X⟧)⁻¹
          = invLinPower (s r) *
              (((Polynomial.X - Polynomial.C (s r) : F[X]) : F⟦X⟧) *
                (((Lagrange.nodal ((Finset.univ : Finset (Fin N)).erase r) s : F[X]) : F⟦X⟧) *
                  ((nodePoly s : F[X]) : F⟦X⟧)⁻¹)) := by
            rw [← mul_assoc, invLinPower_mul_X_sub_C (hs0 r), one_mul]
      _ = invLinPower (s r) *
            (((Polynomial.X - Polynomial.C (s r) : F[X]) : F⟦X⟧) * invLinPower (s r)) := by
            rw [hmul]
      _ = invLinPower (s r) := by
            rw [X_sub_C_mul_invLinPower (hs0 r), mul_one]
  rw [Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hquot]

/-- Full oversampled adjoint identity for any `U : F[X]` with `U.natDegree ≤ K` and
distinct nonzero nodes `s : Fin N → F`. -/
theorem oversampled_adjoint_nonzero {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (K : ℕ) {s : Fin N → F} (hinj : Function.Injective s) (hs0 : ∀ r, s r ≠ 0)
    {U P : F[X]} (hU : U.natDegree ≤ K) (hP : P.degree < (N : WithBot ℕ)) :
    ∑ t ∈ Finset.range (K + 1),
      PowerSeries.coeff t ((U : F⟦X⟧) * (P : F⟦X⟧) * ((nodePoly s : F[X]) : F⟦X⟧)⁻¹) =
        ∑ r : Fin N, P.eval (s r) * lam0 K s U r := by
  rw [mul_assoc, poly_mul_nodePoly_inv_eq_sum hinj hs0 hP, Finset.mul_sum]
  calc
    ∑ t ∈ Finset.range (K + 1),
      PowerSeries.coeff t
        (∑ r : Fin N,
          (U : F⟦X⟧) *
            (PowerSeries.C (P.eval (s r) * ((nodePoly s).derivative.eval (s r))⁻¹) *
              invLinPower (s r)))
        = ∑ r : Fin N,
            ∑ t ∈ Finset.range (K + 1),
              PowerSeries.coeff t
                (PowerSeries.C (P.eval (s r) * ((nodePoly s).derivative.eval (s r))⁻¹) *
                  ((U : F⟦X⟧) * invLinPower (s r))) := by
          simp_rw [map_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun t _ => by ring_nf
    _ = ∑ r : Fin N,
          P.eval (s r) * ((nodePoly s).derivative.eval (s r))⁻¹ *
            ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t ((U : F⟦X⟧) * invLinPower (s r)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp_rw [PowerSeries.coeff_C_mul]
          rw [← Finset.mul_sum]
    _ = ∑ r : Fin N, P.eval (s r) * lam0 K s U r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sum_coeff_mul_invLinPower_eq_branch hU (hs0 r), lam0, lam0Weight, mul_assoc]

/-- Convenience corollary of `oversampled_adjoint_nonzero` stated with `P.natDegree < N`. -/
theorem oversampled_adjoint_nonzero_natDegree {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (K : ℕ) {s : Fin N → F} (hinj : Function.Injective s) (hs0 : ∀ r, s r ≠ 0)
    {U P : F[X]} (hU : U.natDegree ≤ K) (hP : P.natDegree < N) :
    ∑ t ∈ Finset.range (K + 1),
      PowerSeries.coeff t ((U : F⟦X⟧) * (P : F⟦X⟧) * ((nodePoly s : F[X]) : F⟦X⟧)⁻¹) =
        ∑ r : Fin N, P.eval (s r) * lam0 K s U r := by
  have hPdeg : P.degree < (N : WithBot ℕ) := by
    by_cases h0 : P = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe N
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr hP
  exact oversampled_adjoint_nonzero K hinj hs0 hU hPdeg

/-- Oversampled adjoint identity for an arbitrary formal power series `W : F⟦X⟧`,
tying `[S^K]((1 + S + ... + S^K) * P * W)` directly to the `λ_r^{(0)}` weighted sum
with `U = truncPS K (M * W)`. -/
theorem oversampled_adjoint_powerSeries {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (K : ℕ) {s : Fin N → F} (hinj : Function.Injective s) (hs0 : ∀ r, s r ≠ 0)
    (W : F⟦X⟧) {P : F[X]} (hP : P.degree < (N : WithBot ℕ)) :
    let U := truncPS K (((nodePoly s : F[X]) : F⟦X⟧) * W)
    PowerSeries.coeff K
      ((∑ j ∈ Finset.range (K + 1), (PowerSeries.X : F⟦X⟧) ^ j) * ((P : F⟦X⟧) * W)) =
        ∑ r : Fin N, P.eval (s r) * lam0 K s U r := by
  intro U
  have hUdeg : U.natDegree ≤ K := natDegree_truncPS_le K _
  have hMW_inv :
      ((nodePoly s : F[X]) : F⟦X⟧) * W * ((nodePoly s : F[X]) : F⟦X⟧)⁻¹ = W := by
    rw [mul_right_comm, PowerSeries.mul_inv_cancel _ (constantCoeff_nodePoly_ne_zero hs0), one_mul]
  rw [coeff_K_geom_mul]
  have hstep :
      ∑ t ∈ Finset.range (K + 1), PowerSeries.coeff t ((P : F⟦X⟧) * W) =
      ∑ t ∈ Finset.range (K + 1),
        PowerSeries.coeff t ((U : F⟦X⟧) * (P : F⟦X⟧) * ((nodePoly s : F[X]) : F⟦X⟧)⁻¹) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have htK : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hrearr :
        (P : F⟦X⟧) * W =
          (((nodePoly s : F[X]) : F⟦X⟧) * W) *
            ((P : F⟦X⟧) * ((nodePoly s : F[X]) : F⟦X⟧)⁻¹) := by
      calc
        (P : F⟦X⟧) * W = (P : F⟦X⟧) * (((nodePoly s : F[X]) : F⟦X⟧) * W *
            ((nodePoly s : F[X]) : F⟦X⟧)⁻¹) := by rw [hMW_inv]
        _ = _ := by ring
    rw [hrearr, coeff_mul_truncPS_eq htK]
    change PowerSeries.coeff t
        ((U : F⟦X⟧) * ((P : F⟦X⟧) * ((nodePoly s : F[X]) : F⟦X⟧)⁻¹)) = _
    rw [← mul_assoc]
  rw [hstep]
  exact oversampled_adjoint_nonzero K hinj hs0 hUdeg hP

/-- Polynomial-`W` corollary of `oversampled_adjoint_powerSeries` with `U = truncPoly K (M * W)`. -/
theorem oversampled_adjoint_poly_W {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (K : ℕ) {s : Fin N → F} (hinj : Function.Injective s) (hs0 : ∀ r, s r ≠ 0)
    (W : F[X]) {P : F[X]} (hP : P.degree < (N : WithBot ℕ)) :
    PowerSeries.coeff K
      ((∑ j ∈ Finset.range (K + 1), (PowerSeries.X : F⟦X⟧) ^ j) * ((P : F⟦X⟧) * (W : F⟦X⟧))) =
        ∑ r : Fin N, P.eval (s r) * lam0 K s (truncPoly K (nodePoly s * W)) r := by
  have h := oversampled_adjoint_powerSeries K hinj hs0 (W : F⟦X⟧) hP
  simpa only [truncPoly_eq_truncPS, Polynomial.coe_mul] using h

/-- Full oversampled adjoint identity including node `s_0 = 0`, where `M_full = X * nodePoly s`
and `s : Fin N → F` lists the distinct nonzero nodes. -/
theorem oversampled_adjoint_with_zero {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (K : ℕ) {s : Fin N → F} (hinj : Function.Injective s) (hs0 : ∀ r, s r ≠ 0)
    (W : F⟦X⟧) {P : F[X]} (hP : P.degree < ((N + 1 : ℕ) : WithBot ℕ)) :
    let M_tilde : F[X] := nodePoly s
    let M_full : F[X] := Polynomial.X * M_tilde
    let U_tilde : F[X] := truncPS K ((M_tilde : F⟦X⟧) * W)
    let U_full : F[X] := truncPS K ((M_full : F⟦X⟧) * W)
    PowerSeries.coeff K
      ((∑ j ∈ Finset.range (K + 1), (PowerSeries.X : F⟦X⟧) ^ j) * ((P : F⟦X⟧) * W)) =
        P.eval 0 * (U_tilde.eval 1 / M_tilde.eval 0) +
          ∑ r : Fin N, P.eval (s r) * lam0Weight K M_full (s r) U_full := by
  intro M_tilde M_full U_tilde U_full
  let s_ext : Fin (N + 1) → F := Fin.cons 0 s
  have hinj_ext : Function.Injective s_ext := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        have h : (0 : F) = s j' := by simpa [s_ext] using hij
        exact False.elim (hs0 j' h.symm)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have h : s i' = 0 := by simpa [s_ext] using hij
        exact False.elim (hs0 i' h)
      | succ j' =>
        have h : s i' = s j' := by simpa [s_ext] using hij
        exact congrArg Fin.succ (hinj h)
  have hM_ext : Lagrange.nodal (Finset.univ : Finset (Fin (N + 1))) s_ext = M_full := by
    simp [Lagrange.nodal, Fin.prod_univ_succ, s_ext, M_full, M_tilde, nodePoly_eq_prod]
  have hcard : P.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    simpa [Fintype.card_fin] using hP
  have hinterp :
      P = ∑ i : Fin (N + 1),
        Polynomial.C (P.eval (s_ext i) * (M_full.derivative.eval (s_ext i))⁻¹) *
          Lagrange.nodal ((Finset.univ : Finset (Fin (N + 1))).erase i) s_ext := by
    have h1 := Lagrange.eq_interpolate hinj_ext.injOn hcard
    rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C] at h1
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i ∈ (Finset.univ : Finset (Fin (N + 1))) := Finset.mem_univ i
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hi,
      ← Lagrange.nodal_erase_eq_nodal_div hi, hM_ext, Polynomial.C_mul]
    ring
  have hPW :
      (P : F⟦X⟧) * W =
        PowerSeries.C (P.eval 0 * (M_tilde.eval 0)⁻¹) * ((M_tilde : F⟦X⟧) * W) +
        ∑ r : Fin N,
          PowerSeries.C (P.eval (s r) * (M_full.derivative.eval (s r))⁻¹) *
            (((M_full : F⟦X⟧) * W) * invLinPower (s r)) := by
    conv_lhs => rw [hinterp]
    rw [coe_sum_poly, Finset.sum_mul, Fin.sum_univ_succ]
    congr 1
    · have h0_erase :
          Lagrange.nodal ((Finset.univ : Finset (Fin (N + 1))).erase 0) s_ext = M_tilde := by
        have hfac := Lagrange.nodal_eq_mul_nodal_erase
          (s := (Finset.univ : Finset (Fin (N + 1)))) (v := s_ext) (Finset.mem_univ 0)
        rw [hM_ext] at hfac
        simp only [s_ext, Fin.cons_zero, map_zero, sub_zero] at hfac
        exact mul_left_cancel₀ Polynomial.X_ne_zero hfac.symm
      rw [h0_erase]
      simp only [s_ext, Fin.cons_zero, M_full, derivative_eval_zero_X_mul, Polynomial.coe_mul,
        Polynomial.coe_C, mul_assoc]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hr : r.succ ∈ (Finset.univ : Finset (Fin (N + 1))) := Finset.mem_univ r.succ
      have hfac :
          M_full =
            (Polynomial.X - Polynomial.C (s r)) *
              Lagrange.nodal ((Finset.univ : Finset (Fin (N + 1))).erase r.succ) s_ext := by
        have h := Lagrange.nodal_eq_mul_nodal_erase
          (s := (Finset.univ : Finset (Fin (N + 1)))) (v := s_ext) hr
        rw [hM_ext] at h
        simpa [s_ext] using h
      have herase_eq :
          ((Lagrange.nodal ((Finset.univ : Finset (Fin (N + 1))).erase r.succ) s_ext : F[X]) : F⟦X⟧) =
            (M_full : F⟦X⟧) * invLinPower (s r) := by
        calc
          ((Lagrange.nodal ((Finset.univ : Finset (Fin (N + 1))).erase r.succ) s_ext : F[X]) : F⟦X⟧)
              = invLinPower (s r) *
                  (((Polynomial.X - Polynomial.C (s r) : F[X]) : F⟦X⟧) *
                    ((Lagrange.nodal
                      ((Finset.univ : Finset (Fin (N + 1))).erase r.succ) s_ext : F[X]) : F⟦X⟧)) := by
                rw [← mul_assoc, invLinPower_mul_X_sub_C (hs0 r), one_mul]
          _ = invLinPower (s r) * (M_full : F⟦X⟧) := by
                rw [← Polynomial.coe_mul, ← hfac]
          _ = (M_full : F⟦X⟧) * invLinPower (s r) := mul_comm _ _
      simp only [s_ext, Fin.cons_succ, Polynomial.coe_mul, Polynomial.coe_C]
      rw [herase_eq]
      ring
  rw [coeff_K_geom_mul, hPW]
  simp_rw [map_add, Finset.sum_add_distrib, map_sum]
  congr 1
  · simp_rw [PowerSeries.coeff_C_mul]
    rw [← Finset.mul_sum, ← eval_one_truncPS K ((M_tilde : F⟦X⟧) * W)]
    change P.eval 0 * (M_tilde.eval 0)⁻¹ * U_tilde.eval 1 = _
    rw [div_eq_mul_inv]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [PowerSeries.coeff_C_mul]
    rw [← Finset.mul_sum]
    have htrunc :
        ∑ t ∈ Finset.range (K + 1),
          PowerSeries.coeff t (((M_full : F⟦X⟧) * W) * invLinPower (s r)) =
        ∑ t ∈ Finset.range (K + 1),
          PowerSeries.coeff t ((U_full : F⟦X⟧) * invLinPower (s r)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      exact coeff_mul_truncPS_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) _ _
    rw [htrunc, sum_coeff_mul_invLinPower_eq_branch (natDegree_truncPS_le K _) (hs0 r),
      lam0Weight, mul_assoc]

/-! ## 6. Uncleared-denominator obstruction -/

/-- If `M(0) ≠ 0` and `X^(K+1) ∤ C`, then `X^(K+1) ∤ C * M` in `F[X]`. -/
theorem not_X_pow_dvd_mul_of_eval_zero_ne_zero {F : Type*} [Field F] {K : ℕ}
    {M C : F[X]} (hM : M.eval 0 ≠ 0) (hC : ¬ Polynomial.X ^ (K + 1) ∣ C) :
    ¬ Polynomial.X ^ (K + 1) ∣ C * M := by
  intro hdvd
  rw [Polynomial.X_pow_dvd_iff] at hdvd hC
  push Not at hC
  obtain ⟨k, hklt, hkne⟩ := hC
  classical
  let S : Finset ℕ := (Finset.range (K + 1)).filter (fun i => C.coeff i ≠ 0)
  have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hkne⟩⟩
  let m := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hm_lt : m < K + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_ne : C.coeff m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_zero : ∀ i < m, C.coeff i = 0 := by
    intro i hi
    by_contra hci
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hi hm_lt), hci⟩
    exact not_le_of_gt hi (Finset.min'_le S i hiS)
  have hcm : (C * M).coeff m = C.coeff m * M.coeff 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => C.coeff i * M.coeff j)]
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hprev : ∑ i ∈ Finset.range m, C.coeff i * M.coeff (m - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hm_zero i (Finset.mem_range.mp hi), zero_mul]
    rw [hprev, zero_add]
  have hM0 : M.coeff 0 ≠ 0 := by
    rwa [Polynomial.coeff_zero_eq_eval_zero]
  exact mul_ne_zero hm_ne hM0 (hcm.symm.trans (hdvd m hm_lt))

/-- Multiplying by a unit in `F⟦X⟧` preserves non-divisibility by `X^n`. -/
theorem not_X_pow_dvd_ps_mul_unit {F : Type*} [CommRing F] {n : ℕ}
    {f u : F⟦X⟧} (hu : IsUnit u) (hf : ¬ (PowerSeries.X : F⟦X⟧) ^ n ∣ f) :
    ¬ (PowerSeries.X : F⟦X⟧) ^ n ∣ f * u := by
  intro hdvd
  obtain ⟨v, hv⟩ := hu
  apply hf
  have hmul : (PowerSeries.X : F⟦X⟧) ^ n ∣ (f * u) * (v⁻¹ : F⟦X⟧ˣ) :=
    dvd_mul_of_dvd_left hdvd _
  simpa [mul_assoc, ← hv] using hmul

/-- Uncleared-denominator obstruction: if `M(0) ≠ 0`, `Q(0) ≠ 0`, and `X^(K+1) ∤ C` in `F[X]`,
then `X^(K+1) ∤ C * M` in `F[X]` and `X^(K+1) ∤ C * M * Q⁻¹` in `F⟦X⟧`. -/
theorem uncleared_denominator_obstruction {F : Type*} [Field F] {K : ℕ}
    {M Q C : F[X]} (hM : M.eval 0 ≠ 0) (hQ : Q.eval 0 ≠ 0)
    (hC : ¬ Polynomial.X ^ (K + 1) ∣ C) :
    ¬ Polynomial.X ^ (K + 1) ∣ C * M ∧
      ¬ (PowerSeries.X : F⟦X⟧) ^ (K + 1) ∣
          (C : F⟦X⟧) * (M : F⟦X⟧) * ((Q : F⟦X⟧))⁻¹ := by
  refine ⟨not_X_pow_dvd_mul_of_eval_zero_ne_zero hM hC, ?_⟩
  have hC_ps : ¬ (PowerSeries.X : F⟦X⟧) ^ (K + 1) ∣ (C : F⟦X⟧) := by
    intro hdvd
    apply hC
    rw [Polynomial.X_pow_dvd_iff]
    rw [PowerSeries.X_pow_dvd_iff] at hdvd
    intro d hd
    have := hdvd d hd
    rwa [Polynomial.coeff_coe] at this
  have hM_c : PowerSeries.constantCoeff (M : F⟦X⟧) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
  have hQ_c : PowerSeries.constantCoeff (Q : F⟦X⟧) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
  have hM_unit : IsUnit (M : F⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hM_c)
  have hQinv_unit : IsUnit ((Q : F⟦X⟧))⁻¹ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_inv]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hQ_c)
  exact not_X_pow_dvd_ps_mul_unit hQinv_unit (not_X_pow_dvd_ps_mul_unit hM_unit hC_ps)

/-! ## 7. Concrete arithmetic sanity checks over `ℚ` and `ZMod 10007` (`K = 5, N = 3`) -/

section SanityChecks

private def nodesF (F : Type*) [Field F] : Fin 3 → F := ![1, 2, 3]

private noncomputable def polyP (F : Type*) [Field F] : F[X] :=
  Polynomial.C 4 + Polynomial.C 5 * Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2

private noncomputable def polyU (F : Type*) [Field F] : F[X] :=
  Polynomial.C 1 + Polynomial.C 2 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 +
    Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 5 * Polynomial.X ^ 4 +
    Polynomial.C 6 * Polynomial.X ^ 5

private noncomputable def polyW (F : Type*) [Field F] : F[X] :=
  Polynomial.C 1 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 +
    Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X ^ 4 +
    Polynomial.C 7 * Polynomial.X ^ 5

private lemma coeff_polyP {F : Type*} [Field F] (n : ℕ) :
    (polyP F).coeff n =
      if n = 0 then 4 else if n = 1 then 5 else if n = 2 then 6 else 0 := by
  simp only [polyP, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  rcases n with _ | _ | _ | n <;> simp

private lemma coeff_polyU {F : Type*} [Field F] (n : ℕ) :
    (polyU F).coeff n =
      if n = 0 then 1 else if n = 1 then 2 else if n = 2 then 3
      else if n = 3 then 4 else if n = 4 then 5 else if n = 5 then 6 else 0 := by
  simp only [polyU, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  rcases n with _ | _ | _ | _ | _ | _ | n <;> simp

private lemma coeff_polyW {F : Type*} [Field F] (n : ℕ) :
    (polyW F).coeff n =
      if n = 0 then 1 else if n = 1 then 3 else if n = 2 then 2
      else if n = 3 then 5 else if n = 4 then 4 else if n = 5 then 7 else 0 := by
  simp only [polyW, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  rcases n with _ | _ | _ | _ | _ | _ | n <;> simp

private lemma nodePoly_nodesF {F : Type*} [Field F] :
    nodePoly (nodesF F) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X - Polynomial.C 3) := by
  simp [nodePoly_eq_prod, Fin.prod_univ_three, nodesF, mul_assoc]

private lemma derivative_nodePoly_nodesF {F : Type*} [Field F] :
    (nodePoly (nodesF F)).derivative =
      Polynomial.C 11 - Polynomial.C 12 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 := by
  rw [nodePoly_nodesF]
  have hM :
      (Polynomial.X - Polynomial.C (1 : F)) * (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X - Polynomial.C 3) =
      Polynomial.C (-6 : F) + Polynomial.C 11 * Polynomial.X -
        Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    simp only [map_neg, map_ofNat, map_one]
    ring
  rw [hM]
  simp only [map_add, map_sub, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, mul_one, zero_add]
  simp only [Polynomial.C_eq_natCast, map_ofNat]
  push_cast
  ring

/-- Direct coefficient expansion over `ℚ` for `K = 5, N = 3, s = ![1, 2, 3]`. -/
theorem sanity_rat_direct_lhs :
    ∑ t ∈ Finset.range 6,
      PowerSeries.coeff t
        ((polyU ℚ : ℚ⟦X⟧) * (polyP ℚ : ℚ⟦X⟧) *
          (invLinPower (1 : ℚ) * invLinPower 2 * invLinPower 3)) =
      (-3397723 : ℚ) / 23328 := by
  have hc : ∀ n, PowerSeries.coeff n (invLinPower (1 : ℚ) * invLinPower 2 * invLinPower 3) =
      ∑ i ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (i + 1),
          PowerSeries.coeff j (invLinPower (1 : ℚ)) *
            PowerSeries.coeff (i - j) (invLinPower (2 : ℚ))) *
          PowerSeries.coeff (n - i) (invLinPower (3 : ℚ)) := by
    intro n
    rw [coeff_mul_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul_eq_sum_range]
  have hup : ∀ n, PowerSeries.coeff n ((polyU ℚ : ℚ⟦X⟧) * (polyP ℚ : ℚ⟦X⟧)) =
      ∑ i ∈ Finset.range (n + 1), (polyU ℚ).coeff i * (polyP ℚ).coeff (n - i) := by
    intro n
    rw [coeff_mul_eq_sum_range]
    simp only [Polynomial.coeff_coe]
  simp_rw [coeff_mul_eq_sum_range (f := (polyU ℚ : ℚ⟦X⟧) * (polyP ℚ : ℚ⟦X⟧)), hup, hc,
    coeff_polyU, coeff_polyP, coeff_invLinPower]
  norm_num [Finset.sum_range_succ]

/-- Closed-form `lam0` evaluation over `ℚ` for `K = 5, N = 3, s = ![1, 2, 3]`. -/
theorem sanity_rat_formula_rhs :
    ∑ r : Fin 3, (polyP ℚ).eval (nodesF ℚ r) * lam0 5 (nodesF ℚ) (polyU ℚ) r =
      (-3397723 : ℚ) / 23328 := by
  have h21 : (2 : ℚ) ≠ 1 := by norm_num
  have h31 : (3 : ℚ) ≠ 1 := by norm_num
  rw [Fin.sum_univ_three]
  dsimp only [lam0]
  have hs0 : nodesF ℚ 0 = 1 := rfl
  have hs1 : nodesF ℚ 1 = 2 := rfl
  have hs2 : nodesF ℚ 2 = 3 := rfl
  rw [hs0, hs1, hs2, lam0Weight_one, lam0Weight_ne_one _ _ h21, lam0Weight_ne_one _ _ h31,
    derivative_nodePoly_nodesF]
  simp only [polyP, polyU,
    Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_X_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  norm_num

/-- Direct expansion matches both the formula value and `oversampled_adjoint_nonzero` over `ℚ`. -/
theorem sanity_rat_match :
    ∑ t ∈ Finset.range 6,
      PowerSeries.coeff t
        ((polyU ℚ : ℚ⟦X⟧) * (polyP ℚ : ℚ⟦X⟧) *
          (invLinPower (1 : ℚ) * invLinPower 2 * invLinPower 3)) =
      ∑ r : Fin 3, (polyP ℚ).eval (nodesF ℚ r) * lam0 5 (nodesF ℚ) (polyU ℚ) r := by
  rw [sanity_rat_direct_lhs, sanity_rat_formula_rhs]

/-- Direct `W` test over `ℚ`: `∑_{t=0}^5 [S^t](P * W) = 229 = ∑_r P(s_r) λ_r^{(0)}`. -/
theorem sanity_rat_W_case :
    let U_W := truncPoly 5 (nodePoly (nodesF ℚ) * polyW ℚ)
    ∑ t ∈ Finset.range 6, PowerSeries.coeff t ((polyP ℚ : ℚ⟦X⟧) * (polyW ℚ : ℚ⟦X⟧)) = 229 ∧
      ∑ r : Fin 3, (polyP ℚ).eval (nodesF ℚ r) * lam0 5 (nodesF ℚ) U_W r = 229 := by
  intro U_W
  have hlhs :
      ∑ t ∈ Finset.range 6, PowerSeries.coeff t ((polyP ℚ : ℚ⟦X⟧) * (polyW ℚ : ℚ⟦X⟧)) = 229 := by
    simp_rw [coeff_mul_eq_sum_range, Polynomial.coeff_coe, coeff_polyP, coeff_polyW]
    norm_num [Finset.sum_range_succ]
  have hinj : Function.Injective (nodesF ℚ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [nodesF] at hij ⊢
  have hs0 : ∀ r : Fin 3, nodesF ℚ r ≠ 0 := by
    intro r
    fin_cases r <;> simp [nodesF]
  have hP : (polyP ℚ).degree < (3 : WithBot ℕ) := by
    have hnat : (polyP ℚ).natDegree ≤ 2 := by
      unfold polyP
      compute_degree!
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat))
  have hrhs_eq := oversampled_adjoint_poly_W 5 hinj hs0 (polyW ℚ) hP
  rw [coeff_K_geom_mul] at hrhs_eq
  exact ⟨hlhs, hrhs_eq.symm.trans hlhs⟩

private lemma prime_10007 : Nat.Prime 10007 := by norm_num

/-- Direct coefficient expansion over `ZMod 10007` for `K = 5, N = 3, s = ![1, 2, 3]`. -/
theorem sanity_zmod_direct_lhs :
    haveI : Fact (Nat.Prime 10007) := ⟨prime_10007⟩
    ∑ t ∈ Finset.range 6,
      PowerSeries.coeff t
        ((polyU (ZMod 10007) : (ZMod 10007)⟦X⟧) * (polyP (ZMod 10007) : (ZMod 10007)⟦X⟧) *
          (invLinPower (1 : ZMod 10007) * invLinPower 2 * invLinPower 3)) =
      (3326 : ZMod 10007) := by
  let : Fact (Nat.Prime 10007) := ⟨prime_10007⟩
  have hinv2 : (2 : ZMod 10007)⁻¹ = 5004 :=
    (eq_inv_of_mul_eq_one_right (show (2 : ZMod 10007) * 5004 = 1 by decide)).symm
  have hinv3 : (3 : ZMod 10007)⁻¹ = 3336 :=
    (eq_inv_of_mul_eq_one_right (show (3 : ZMod 10007) * 3336 = 1 by decide)).symm
  have hc : ∀ n, PowerSeries.coeff n (invLinPower (1 : ZMod 10007) * invLinPower 2 * invLinPower 3) =
      ∑ i ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (i + 1),
          PowerSeries.coeff j (invLinPower (1 : ZMod 10007)) *
            PowerSeries.coeff (i - j) (invLinPower (2 : ZMod 10007))) *
          PowerSeries.coeff (n - i) (invLinPower (3 : ZMod 10007)) := by
    intro n
    rw [coeff_mul_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul_eq_sum_range]
  have hup : ∀ n,
      PowerSeries.coeff n
        ((polyU (ZMod 10007) : (ZMod 10007)⟦X⟧) * (polyP (ZMod 10007) : (ZMod 10007)⟦X⟧)) =
      ∑ i ∈ Finset.range (n + 1), (polyU (ZMod 10007)).coeff i * (polyP (ZMod 10007)).coeff (n - i) := by
    intro n
    rw [coeff_mul_eq_sum_range]
    simp only [Polynomial.coeff_coe]
  simp_rw [coeff_mul_eq_sum_range (f := (polyU (ZMod 10007) : (ZMod 10007)⟦X⟧) * (polyP (ZMod 10007) : (ZMod 10007)⟦X⟧)),
    hup, hc, coeff_polyU, coeff_polyP, coeff_invLinPower, inv_one, hinv2, hinv3]
  norm_num [Finset.sum_range_succ]
  decide

/-- Closed-form `lam0` evaluation over `ZMod 10007` for `K = 5, N = 3, s = ![1, 2, 3]`. -/
theorem sanity_zmod_formula_rhs :
    haveI : Fact (Nat.Prime 10007) := ⟨prime_10007⟩
    ∑ r : Fin 3,
      (polyP (ZMod 10007)).eval (nodesF (ZMod 10007) r) *
        lam0 5 (nodesF (ZMod 10007)) (polyU (ZMod 10007)) r =
      (3326 : ZMod 10007) := by
  let : Fact (Nat.Prime 10007) := ⟨prime_10007⟩
  have hinv2 : (2 : ZMod 10007)⁻¹ = 5004 :=
    (eq_inv_of_mul_eq_one_right (show (2 : ZMod 10007) * 5004 = 1 by decide)).symm
  have hinv3 : (3 : ZMod 10007)⁻¹ = 3336 :=
    (eq_inv_of_mul_eq_one_right (show (3 : ZMod 10007) * 3336 = 1 by decide)).symm
  have h21 : (2 : ZMod 10007) ≠ 1 := by decide
  have h31 : (3 : ZMod 10007) ≠ 1 := by decide
  rw [Fin.sum_univ_three]
  dsimp only [lam0]
  have hs0 : nodesF (ZMod 10007) 0 = 1 := rfl
  have hs1 : nodesF (ZMod 10007) 1 = 2 := rfl
  have hs2 : nodesF (ZMod 10007) 2 = 3 := rfl
  rw [hs0, hs1, hs2, lam0Weight_one, lam0Weight_ne_one _ _ h21, lam0Weight_ne_one _ _ h31,
    derivative_nodePoly_nodesF]
  simp only [polyP, polyU,
    Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_X_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, hinv2, hinv3]
  norm_num
  simp only [div_eq_mul_inv, hinv2]
  decide

/-- Direct expansion matches the closed-form `lam0` sum over `ZMod 10007`. -/
theorem sanity_zmod_match :
    haveI : Fact (Nat.Prime 10007) := ⟨prime_10007⟩
    ∑ t ∈ Finset.range 6,
      PowerSeries.coeff t
        ((polyU (ZMod 10007) : (ZMod 10007)⟦X⟧) * (polyP (ZMod 10007) : (ZMod 10007)⟦X⟧) *
          (invLinPower (1 : ZMod 10007) * invLinPower 2 * invLinPower 3)) =
      ∑ r : Fin 3,
        (polyP (ZMod 10007)).eval (nodesF (ZMod 10007) r) *
          lam0 5 (nodesF (ZMod 10007)) (polyU (ZMod 10007)) r := by
  let : Fact (Nat.Prime 10007) := ⟨prime_10007⟩
  exact sanity_zmod_direct_lhs.trans sanity_zmod_formula_rhs.symm

/-- Direct `W` test over `ZMod 10007`: `∑_{t=0}^5 [S^t](P * W) = 229 = ∑_r P(s_r) λ_r^{(0)}`. -/
theorem sanity_zmod_W_case :
    haveI : Fact (Nat.Prime 10007) := ⟨prime_10007⟩
    let U_W := truncPoly 5 (nodePoly (nodesF (ZMod 10007)) * polyW (ZMod 10007))
    ∑ t ∈ Finset.range 6,
      PowerSeries.coeff t
        ((polyP (ZMod 10007) : (ZMod 10007)⟦X⟧) * (polyW (ZMod 10007) : (ZMod 10007)⟦X⟧)) =
      (229 : ZMod 10007) ∧
    ∑ r : Fin 3,
      (polyP (ZMod 10007)).eval (nodesF (ZMod 10007) r) *
        lam0 5 (nodesF (ZMod 10007)) U_W r =
      (229 : ZMod 10007) := by
  let : Fact (Nat.Prime 10007) := ⟨prime_10007⟩
  intro U_W
  have hlhs :
      ∑ t ∈ Finset.range 6,
        PowerSeries.coeff t
          ((polyP (ZMod 10007) : (ZMod 10007)⟦X⟧) * (polyW (ZMod 10007) : (ZMod 10007)⟦X⟧)) =
        (229 : ZMod 10007) := by
    simp_rw [coeff_mul_eq_sum_range, Polynomial.coeff_coe, coeff_polyP, coeff_polyW]
    norm_num [Finset.sum_range_succ]
  have hinj : Function.Injective (nodesF (ZMod 10007)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (by change (1 : ZMod 10007) ≠ 2; decide)
    · exact absurd hij (by change (1 : ZMod 10007) ≠ 3; decide)
    · exact absurd hij (by change (2 : ZMod 10007) ≠ 1; decide)
    · rfl
    · exact absurd hij (by change (2 : ZMod 10007) ≠ 3; decide)
    · exact absurd hij (by change (3 : ZMod 10007) ≠ 1; decide)
    · exact absurd hij (by change (3 : ZMod 10007) ≠ 2; decide)
    · rfl
  have hs0 : ∀ r : Fin 3, nodesF (ZMod 10007) r ≠ 0 := by
    intro r
    fin_cases r
    · change (1 : ZMod 10007) ≠ 0; decide
    · change (2 : ZMod 10007) ≠ 0; decide
    · change (3 : ZMod 10007) ≠ 0; decide
  have hP : (polyP (ZMod 10007)).degree < (3 : WithBot ℕ) := by
    have hnat : (polyP (ZMod 10007)).natDegree ≤ 2 := by
      unfold polyP
      compute_degree!
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat))
  have hrhs_eq := oversampled_adjoint_poly_W 5 hinj hs0 (polyW (ZMod 10007)) hP
  rw [coeff_K_geom_mul] at hrhs_eq
  exact ⟨hlhs, hrhs_eq.symm.trans hlhs⟩

end SanityChecks

end OversampledWeights
