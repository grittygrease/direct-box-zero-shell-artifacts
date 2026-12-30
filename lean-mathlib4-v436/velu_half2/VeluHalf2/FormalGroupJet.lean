import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Formal-Group Logarithm, Weierstrass `σ`-Uniformizer Ratio, and Quartic-Jet Invariance

Purely algebraic, zero-citation formal power series proofs for Paper 25 (`main.tex` §3.2–3.3,
Checklist items 1.6, 1.7, and Step 4 weight-`u⁰` invariance):

1. **Formal-group curve coordinates & invariant differential** over any `CommRing R`:
   - From `w = t³ + A t w² + B w³` (`t = -x/y`, `w = -1/y`), unique coefficients through `t¹⁰`:
     `w(t) ≡ t³ + A t⁷ + B t⁹ (mod t¹¹)`, and existence mod `t¹¹`.
   - `t² x(t) = (w/t³)⁻¹ ≡ 1 - A t⁴ - B t⁶ (mod t⁸)` satisfies the exact Weierstrass curve
     equation `(t² x)² = (t² x)³ + A t⁴ (t² x) + B t⁶` (i.e. `y² = x³ + A x + B`).
   - Invariant differential `ω = (dx/dt)/(2y)` satisfies `ω(t) ≡ 1 + 2 A t⁴ + 3 B t⁶ (mod t⁸)`
     whenever `2` is a unit in `R`.
2. **Formal logarithm `z(t) = ∫ ω(t) dt`**:
   - Over any `CommRing R` with `IsUnit 2`, `z(t) ≡ t (mod t⁵)` (covers `ℤ[1/6]` and `𝔽₅`).
   - With `IsUnit 5`, `z(t) ≡ t + (2/5) A t⁵ (mod t⁷)`; with `IsUnit 7`, `+ (3/7) B t⁷ (mod t⁹)`.
3. **Weierstrass `℘(z)` and `σ_W(z)` ODEs** (zero citations):
   - From `℘'(z)² = 4 ℘(z)³ + 4 A ℘(z) + 4 B` (`℘(z) = z⁻² u(z)`):
     `u(z) ≡ 1 - (A/5) z⁴ - (B/7) z⁶ (mod z⁸)`.
   - From `-(σ_W'/σ_W)' = ℘(z)` (`σ_W(z) = z s(z)`):
     `s(z) ≡ 1 + (A/60) z⁴ + (B/210) z⁶ (mod z⁸)`.
   - Exact uniformizer ratio `t / σ_W(z(t)) ≡ 1 - (5/12) A t⁴ (mod t⁵)` (with cleared-denominator
     form `12 * (t / σ_W(z(t))) ≡ 12 - 5 A t⁴ (mod t⁵)` valid in `ℤ[1/6]` and `ZMod 5`).
4. **Local `σ_W`-log jet around `R = (x_R, y_R)`** (over any `CommRing R` with `2, 3` units,
   including every `ZMod p` for `p ≥ 5`):
   - `log(σ_W(z_R + z)/σ_W(z_R)) ≡ ζ_R z - (x_R/2) z² - (y_R/3) z³ - (x_R²/4 + A/12) z⁴ (mod z⁵)`.
   - Adding `-(5/12) A t⁴` shifts the `t⁴` term to `-(x_R²/4 + A/2) t⁴` (`main.tex:370`).
5. **Multivariate quartic-jet invariance in `MvPowerSeries (Fin 4) R`**:
   - Multiplying any `G` vanishing in total degrees `< 4` by any `F` with `constantCoeff F = 1`
     preserves vanishing in degrees `< 4` and leaves all degree-`4` coefficients unchanged.
   - Substituting `t_i ↦ t_i + H_i` (`H_i` of order `≥ 5`) leaves all degree-`≤ 4` coefficients
     unchanged.
   - For any `σ` with `σ(0) = 0, σ'(0) = 1`, `F * C c4 * ∏ i, σ(L_i(z))` vanishes in degrees
     `< 4` and has exact degree-`4` leading form `C c4 * ∏ i, L_i`.
6. **Short-Weierstrass weight-`u⁰` invariance** under `(X, Y) = (u² X', u³ Y')` (`main.tex:456`).
-/

namespace VeluHalf2.FormalGroupJet

open PowerSeries

section Univariate

variable {R : Type*} [CommRing R]

private lemma eq_of_isUnit_mul_eq_zero {c x : R} (hc : IsUnit c) (h : c * x = 0) : x = 0 := by
  obtain ⟨u, rfl⟩ := hc
  have := congrArg (fun y : R => (↑u⁻¹ : R) * y) h
  simpa [mul_assoc] using this

private lemma eq_mul_inv_of_isUnit_mul {c x y : R} (u : Rˣ) (hu : (u : R) = c)
    (h : c * x = y) : x = y * (↑u⁻¹ : R) := by
  have h' : (u : R) * x = y := by rwa [hu]
  have := congrArg (fun z : R => z * (↑u⁻¹ : R)) h'
  simpa [mul_comm, mul_left_comm, mul_assoc] using this

private lemma coeff_X_pow_mul_lt (n : ℕ) (f : R⟦X⟧) {k : ℕ} (hk : k < n) :
    coeff k (X ^ n * f) = 0 := by
  rw [coeff_X_pow_mul']
  simp [not_le_of_gt hk]

private lemma coeff_mul_eq_sum_range (f g : R⟦X⟧) (n : ℕ) :
    coeff n (f * g) = ∑ i ∈ Finset.range (n + 1), coeff i f * coeff (n - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g) n]

/-! ## Section 1: Formal-Group Curve Equation, Differential, and Formal Logarithm -/

/-- **Uniqueness of the formal-group curve solution `w(t) = -1/y(t)`** to
`w = t³ + A t w² + B w³`: every solution with `w ≡ 0 (mod t³)` has unique coefficients
through `t¹⁰`, namely `w(t) ≡ t³ + A t⁷ + B t⁹ (mod t¹¹)`. -/
theorem formalGroup_w_unique_coeffs (A B : R) (w : R⟦X⟧)
    (h0 : coeff 0 w = 0) (h1 : coeff 1 w = 0) (h2 : coeff 2 w = 0)
    (heq : ∀ k < 11, coeff k w = coeff k (X ^ 3 + C A * X * w ^ 2 + C B * w ^ 3)) :
    coeff 3 w = 1 ∧ coeff 4 w = 0 ∧ coeff 5 w = 0 ∧ coeff 6 w = 0 ∧
    coeff 7 w = A ∧ coeff 8 w = 0 ∧ coeff 9 w = B ∧ coeff 10 w = 0 := by
  have hc_rhs : ∀ k, coeff k (X ^ 3 + C A * X * w ^ 2 + C B * w ^ 3) =
      (if k = 3 then 1 else 0) +
      A * (if k = 0 then 0 else coeff (k - 1) (w * w)) +
      B * coeff k (w * (w * w)) := by
    intro k
    rw [map_add, map_add, coeff_X_pow, mul_assoc (C A), coeff_C_mul, coeff_C_mul]
    rw [show w ^ 2 = w * w by ring, show w ^ 3 = w * (w * w) by ring]
    have hX : coeff k (X * (w * w)) = if k = 0 then 0 else coeff (k - 1) (w * w) := by
      cases k with
      | zero => simp [coeff_zero_X_mul]
      | succ k => simp [coeff_succ_X_mul]
    rw [hX]
  have step : ∀ k < 11, coeff k w = (if k = 3 then 1 else 0) +
      A * (if k = 0 then 0 else coeff (k - 1) (w * w)) +
      B * coeff k (w * (w * w)) := fun k hk => (heq k hk).trans (hc_rhs k)
  have hc0 : constantCoeff w = 0 := by rwa [← coeff_zero_eq_constantCoeff_apply]
  have c3 : coeff 3 w = 1 := by
    have h := step 3 (by norm_num)
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, h0, h1, h2, hc0] at h
    exact h
  have c4 : coeff 4 w = 0 := by
    have h := step 4 (by norm_num)
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, h0, h1, h2, c3] at h
    exact h
  have c5 : coeff 5 w = 0 := by
    have h := step 5 (by norm_num)
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, h0, h1, h2, c3, c4] at h
    exact h
  have c6 : coeff 6 w = 0 := by
    have h := step 6 (by norm_num)
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, h0, h1, h2, c3, c4, c5] at h
    exact h
  have c7 : coeff 7 w = A := by
    have h := step 7 (by norm_num)
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, h0, h1, h2, c3, c4, c5, c6] at h
    exact h
  have c8 : coeff 8 w = 0 := by
    have h := step 8 (by norm_num)
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, h0, h1, h2, c3, c4, c5, c6, c7] at h
    exact h
  have c9 : coeff 9 w = B := by
    have h := step 9 (by norm_num)
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, h0, h1, h2, c3, c4, c5, c6, c7, c8] at h
    exact h
  have c10 : coeff 10 w = 0 := by
    have h := step 10 (by norm_num)
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, h0, h1, h2, c3, c4, c5, c6, c7, c8, c9] at h
    exact h
  exact ⟨c3, c4, c5, c6, c7, c8, c9, c10⟩

/-- **Existence mod `t¹¹`**: `w₀ = t³ + A t⁷ + B t⁹` solves `w = t³ + A t w² + B w³` mod `t¹¹`. -/
theorem formalGroup_w_exists_mod_X11 (A B : R) :
    let w0 : R⟦X⟧ := X ^ 3 + C A * X ^ 7 + C B * X ^ 9
    ∀ k < 11, coeff k w0 = coeff k (X ^ 3 + C A * X * w0 ^ 2 + C B * w0 ^ 3) := by
  intro w0 k hk
  have hw0_eq : X ^ 3 + C A * X * w0 ^ 2 + C B * w0 ^ 3 - w0 =
      X ^ 11 * (C (2 * A ^ 2) + C (5 * A * B) * X ^ 2 +
        C (A ^ 3 + 3 * B ^ 2) * X ^ 4 + C (5 * A ^ 2 * B) * X ^ 6 +
        C (7 * A * B ^ 2) * X ^ 8 + C (3 * B ^ 3 + A ^ 3 * B) * X ^ 10 +
        C (3 * A ^ 2 * B ^ 2) * X ^ 12 + C (3 * A * B ^ 3) * X ^ 14 +
        C (B ^ 4) * X ^ 16) := by
    dsimp [w0]
    have hmulC : ∀ a b : R, (C (a * b) : R⟦X⟧) = C a * C b := fun a b => map_mul C a b
    have haddC : ∀ a b : R, (C (a + b) : R⟦X⟧) = C a + C b := fun a b => map_add C a b
    have hpowC : ∀ (a : R) (n : ℕ), (C (a ^ n) : R⟦X⟧) = C a ^ n := fun a n => map_pow C a n
    have hnatC : ∀ n : ℕ, (C (n : R) : R⟦X⟧) = (n : R⟦X⟧) := fun n => map_natCast C n
    have h2 : (C (2 : R) : R⟦X⟧) = 2 := by simpa using hnatC 2
    have h3 : (C (3 : R) : R⟦X⟧) = 3 := by simpa using hnatC 3
    have h5 : (C (5 : R) : R⟦X⟧) = 5 := by simpa using hnatC 5
    have h7 : (C (7 : R) : R⟦X⟧) = 7 := by simpa using hnatC 7
    simp only [haddC, hmulC, hpowC, h2, h3, h5, h7]
    ring
  have hzero : coeff k (X ^ 3 + C A * X * w0 ^ 2 + C B * w0 ^ 3 - w0) = 0 := by
    rw [hw0_eq]; exact coeff_X_pow_mul_lt 11 _ hk
  exact (sub_eq_zero.mp (by rwa [← map_sub])).symm

/-- Exact algebraic equivalence between the formal-group equation `wt = 1 + A t⁴ wt² + B t⁶ wt³`
and the short Weierstrass curve equation `(-t⁻³ xi)² = (t⁻² xi)³ + A (t⁻² xi) + B` (multiplied
by `t⁶`), where `xi = wt⁻¹` represents `t² x(t)`. -/
theorem formalGroup_curve_eq_of_wt (A B : R) (wt xi : R⟦X⟧)
    (hinv : wt * xi = 1)
    (hwt : wt = 1 + C A * X ^ 4 * wt ^ 2 + C B * X ^ 6 * wt ^ 3) :
    xi ^ 2 = xi ^ 3 + C A * X ^ 4 * xi + C B * X ^ 6 := by
  have h1 : wt * xi ^ 3 = xi ^ 2 := by
    calc wt * xi ^ 3 = (wt * xi) * xi ^ 2 := by ring
      _ = xi ^ 2 := by rw [hinv, one_mul]
  have h2 : wt ^ 2 * xi ^ 3 = xi := by
    calc wt ^ 2 * xi ^ 3 = (wt * xi) ^ 2 * xi := by ring
      _ = xi := by rw [hinv]; ring
  have h3 : wt ^ 3 * xi ^ 3 = 1 := by
    calc wt ^ 3 * xi ^ 3 = (wt * xi) ^ 3 := by ring
      _ = 1 := by rw [hinv, one_pow]
  calc xi ^ 2 = wt * xi ^ 3 := h1.symm
    _ = (1 + C A * X ^ 4 * wt ^ 2 + C B * X ^ 6 * wt ^ 3) * xi ^ 3 := by rw [← hwt]
    _ = xi ^ 3 + C A * X ^ 4 * (wt ^ 2 * xi ^ 3) + C B * X ^ 6 * (wt ^ 3 * xi ^ 3) := by ring
    _ = xi ^ 3 + C A * X ^ 4 * xi + C B * X ^ 6 := by rw [h2, h3, mul_one]

/-- Exact coefficients of `t² x(t) = xi = wt⁻¹ ≡ 1 - A t⁴ - B t⁶ (mod t⁸)`. -/
theorem formalGroup_xi_coeffs (A B : R) (wt xi : R⟦X⟧)
    (hinv : wt * xi = 1)
    (hw0 : coeff 0 wt = 1) (hw1 : coeff 1 wt = 0) (hw2 : coeff 2 wt = 0) (hw3 : coeff 3 wt = 0)
    (hw4 : coeff 4 wt = A) (hw5 : coeff 5 wt = 0) (hw6 : coeff 6 wt = B) (hw7 : coeff 7 wt = 0) :
    coeff 0 xi = 1 ∧ coeff 1 xi = 0 ∧ coeff 2 xi = 0 ∧ coeff 3 xi = 0 ∧
    coeff 4 xi = -A ∧ coeff 5 xi = 0 ∧ coeff 6 xi = -B ∧ coeff 7 xi = 0 := by
  have hc : ∀ k, coeff k (wt * xi) = if k = 0 then 1 else 0 := by
    intro k; rw [hinv, coeff_one]
  have c0 : coeff 0 xi = 1 := by
    have h := hc 0
    rw [coeff_mul_eq_sum_range] at h
    simp [hw0] at h
    rwa [coeff_zero_eq_constantCoeff_apply]
  have c1 : coeff 1 xi = 0 := by
    have h := hc 1
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hw0, hw1, c0] at h; exact h
  have c2 : coeff 2 xi = 0 := by
    have h := hc 2
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hw0, hw1, hw2, c0, c1] at h; exact h
  have c3 : coeff 3 xi = 0 := by
    have h := hc 3
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hw0, hw1, hw2, hw3, c0, c1, c2] at h
    exact h
  have c4 : coeff 4 xi = -A := by
    have h := hc 4
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hw0, hw1, hw2, hw3, hw4, c0, c1, c2, c3] at h
    linear_combination h
  have c5 : coeff 5 xi = 0 := by
    have h := hc 5
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hw0, hw1, hw2, hw3, hw4, hw5,
      c0, c1, c2, c3, c4] at h; exact h
  have c6 : coeff 6 xi = -B := by
    have h := hc 6
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hw0, hw1, hw2, hw3, hw4, hw5, hw6,
      c0, c1, c2, c3, c4, c5] at h
    linear_combination h
  have c7 : coeff 7 xi = 0 := by
    have h := hc 7
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7,
      c0, c1, c2, c3, c4, c5, c6] at h; exact h
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩

/-- **Invariant differential `ω_E / dt = (dx/dt) / (2y)`**: from the denominator-free equation
`2 * (-xi) * ω = -2 * xi + t * xi'`, whenever `2` is a unit in `R`,
`ω(t) ≡ 1 + 2 A t⁴ + 3 B t⁶ (mod t⁸)`. -/
theorem formalGroup_omega_coeffs (A B : R) (h2 : IsUnit (2 : R)) (xi ω : R⟦X⟧)
    (hx0 : coeff 0 xi = 1) (hx1 : coeff 1 xi = 0) (hx2 : coeff 2 xi = 0) (hx3 : coeff 3 xi = 0)
    (hx4 : coeff 4 xi = -A) (hx5 : coeff 5 xi = 0) (hx6 : coeff 6 xi = -B) (hx7 : coeff 7 xi = 0)
    (hω : ∀ k < 8, coeff k (-(2 : R⟦X⟧) * xi * ω) = coeff k (-(2 : R⟦X⟧) * xi + X * d⁄dX xi)) :
    coeff 0 ω = 1 ∧ coeff 1 ω = 0 ∧ coeff 2 ω = 0 ∧ coeff 3 ω = 0 ∧
    coeff 4 ω = 2 * A ∧ coeff 5 ω = 0 ∧ coeff 6 ω = 3 * B ∧ coeff 7 ω = 0 := by
  have hd : ∀ k, coeff k (X * d⁄dX xi) = (k : R) * coeff k xi := by
    intro k
    cases k with
    | zero => simp [coeff_zero_X_mul]
    | succ k => simp [coeff_succ_X_mul, coeff_derivative]; ring
  have hstep : ∀ k < 8, -2 * coeff k (xi * ω) = ((k : R) - 2) * coeff k xi := by
    intro k hk
    have h := hω k hk
    have hlhs : coeff k (-(2 : R⟦X⟧) * xi * ω) = -2 * coeff k (xi * ω) := by
      rw [show -(2 : R⟦X⟧) * xi * ω = C (-2 : R) * (xi * ω) by simp [map_neg, map_ofNat, mul_assoc]]
      rw [coeff_C_mul]
    have hrhs : coeff k (-(2 : R⟦X⟧) * xi + X * d⁄dX xi) = ((k : R) - 2) * coeff k xi := by
      rw [map_add, show -(2 : R⟦X⟧) * xi = C (-2 : R) * xi by simp [map_neg, map_ofNat]]
      rw [coeff_C_mul, hd]; ring
    rw [hlhs, hrhs] at h; exact h
  have hneg2 : IsUnit (-2 : R) := h2.neg
  have o0 : coeff 0 ω = 1 := by
    have h := hstep 0 (by norm_num)
    rw [coeff_mul_eq_sum_range, Finset.sum_range_one] at h
    simp only [Nat.sub_self, hx0, one_mul, Nat.cast_zero, zero_sub, mul_one] at h
    exact sub_eq_zero.mp (eq_of_isUnit_mul_eq_zero hneg2 (by linear_combination h))
  have o1 : coeff 1 ω = 0 := by
    have h := hstep 1 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, Nat.reduceSub, hx0, hx1, o0, one_mul, zero_mul, add_zero,
      mul_zero] at h
    exact eq_of_isUnit_mul_eq_zero hneg2 (by linear_combination h)
  have o2 : coeff 2 ω = 0 := by
    have h := hstep 2 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, Nat.reduceSub, hx0, hx1, hx2, o0, o1, one_mul, zero_mul, add_zero,
      zero_add, mul_zero] at h
    exact eq_of_isUnit_mul_eq_zero hneg2 (by linear_combination h)
  have o3 : coeff 3 ω = 0 := by
    have h := hstep 3 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, Nat.reduceSub, hx0, hx1, hx2, hx3, o0, o1, o2, one_mul, zero_mul,
      add_zero, zero_add, mul_zero] at h
    exact eq_of_isUnit_mul_eq_zero hneg2 (by linear_combination h)
  have o4 : coeff 4 ω = 2 * A := by
    have h := hstep 4 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, Nat.reduceSub, hx0, hx1, hx2, hx3, hx4, o0, o1, o2, o3,
      one_mul, zero_mul, add_zero, mul_one, Nat.cast_ofNat] at h
    exact sub_eq_zero.mp (eq_of_isUnit_mul_eq_zero hneg2 (by linear_combination h))
  have o5 : coeff 5 ω = 0 := by
    have h := hstep 5 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, Nat.reduceSub, hx0, hx1, hx2, hx3, hx4, hx5, o0, o1, o2, o3, o4,
      one_mul, zero_mul, add_zero, mul_zero] at h
    exact eq_of_isUnit_mul_eq_zero hneg2 (by linear_combination h)
  have o6 : coeff 6 ω = 3 * B := by
    have h := hstep 6 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, Nat.reduceSub, hx0, hx1, hx2, hx3, hx4, hx5, hx6, o0, o1, o2, o3, o4, o5,
      one_mul, zero_mul, add_zero, mul_one, Nat.cast_ofNat] at h
    exact sub_eq_zero.mp (eq_of_isUnit_mul_eq_zero hneg2 (by linear_combination h))
  have o7 : coeff 7 ω = 0 := by
    have h := hstep 7 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, Nat.reduceSub, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, o0, o1, o2, o3, o4, o5, o6,
      one_mul, zero_mul, add_zero, mul_zero] at h
    exact eq_of_isUnit_mul_eq_zero hneg2 (by linear_combination h)
  exact ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩

/-- **Formal logarithm `z(t) = ∫ ω_E` mod `t⁵`** (valid over any `CommRing R` with `2, 3` units,
including `ℤ[1/6]` and `ZMod 5`): `z(t) ≡ t (mod t⁵)`. -/
theorem formalGroup_log_mod_t5 (A : R) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (ω z : R⟦X⟧)
    (hz0 : coeff 0 z = 0)
    (ho0 : coeff 0 ω = 1) (ho1 : coeff 1 ω = 0) (ho2 : coeff 2 ω = 0) (ho3 : coeff 3 ω = 0)
    (ho4 : coeff 4 ω = 2 * A)
    (hdz : ∀ k < 5, coeff k (d⁄dX z) = coeff k ω) :
    coeff 0 z = 0 ∧ coeff 1 z = 1 ∧ coeff 2 z = 0 ∧ coeff 3 z = 0 ∧ coeff 4 z = 0 ∧
    5 * coeff 5 z = 2 * A := by
  have c1 : coeff 1 z = 1 := by
    have h := hdz 0 (by norm_num); rw [coeff_derivative] at h; simpa [ho0] using h
  have c2 : coeff 2 z = 0 := by
    have h := hdz 1 (by norm_num); rw [coeff_derivative, ho1] at h
    exact eq_of_isUnit_mul_eq_zero h2 (by linear_combination h)
  have c3 : coeff 3 z = 0 := by
    have h := hdz 2 (by norm_num); rw [coeff_derivative, ho2] at h
    exact eq_of_isUnit_mul_eq_zero h3 (by linear_combination h)
  have c4 : coeff 4 z = 0 := by
    have h := hdz 3 (by norm_num); rw [coeff_derivative, ho3] at h
    have h4 : IsUnit (4 : R) := by
      simpa [show (2 : R) * 2 = 4 by norm_num] using h2.mul h2
    exact eq_of_isUnit_mul_eq_zero h4 (by linear_combination h)
  have c5 : 5 * coeff 5 z = 2 * A := by
    have h := hdz 4 (by norm_num); rw [coeff_derivative, ho4] at h
    linear_combination h
  exact ⟨hz0, c1, c2, c3, c4, c5⟩

/-- **Formal logarithm `z(t) = t + (2/5) A t⁵ + (3/7) B t⁷ + O(t⁹)`** over any `ℚ`-algebra
(e.g. `ℚ`, `ℝ`, `ℂ`), proving Checklist item 1.7 unconditionally. -/
theorem formalGroup_log_rat {K : Type*} [CommRing K] [Algebra ℚ K] (A B : K) (ω z : K⟦X⟧)
    (hz0 : coeff 0 z = 0)
    (ho0 : coeff 0 ω = 1) (ho1 : coeff 1 ω = 0) (ho2 : coeff 2 ω = 0) (ho3 : coeff 3 ω = 0)
    (ho4 : coeff 4 ω = 2 * A) (ho5 : coeff 5 ω = 0) (ho6 : coeff 6 ω = 3 * B) (ho7 : coeff 7 ω = 0)
    (hdz : ∀ k < 8, coeff k (d⁄dX z) = coeff k ω) :
    coeff 0 z = 0 ∧ coeff 1 z = 1 ∧ coeff 2 z = 0 ∧ coeff 3 z = 0 ∧ coeff 4 z = 0 ∧
    coeff 5 z = algebraMap ℚ K (2 / 5) * A ∧ coeff 6 z = 0 ∧
    coeff 7 z = algebraMap ℚ K (3 / 7) * B ∧ coeff 8 z = 0 := by
  have hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : K) := fun n hn => by
    have hq : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
    simpa using hq.map (algebraMap ℚ K)
  have ⟨c0, c1, c2, c3, c4, h5⟩ := formalGroup_log_mod_t5 A (hunit 2 (by norm_num))
    (hunit 3 (by norm_num)) ω z hz0 ho0 ho1 ho2 ho3 ho4 (fun k hk => hdz k (by omega))
  have c5 : coeff 5 z = algebraMap ℚ K (2 / 5) * A := by
    have h5inv : algebraMap ℚ K (1 / 5) * 5 = 1 := by
      have hq := congrArg (algebraMap ℚ K) (by norm_num : (1 / 5 : ℚ) * 5 = 1)
      rw [map_mul, map_one, map_ofNat] at hq; exact hq
    calc coeff 5 z = algebraMap ℚ K (1 / 5) * (5 * coeff 5 z) := by
          rw [← mul_assoc, h5inv, one_mul]
      _ = algebraMap ℚ K (1 / 5) * (2 * A) := by rw [h5]
      _ = (algebraMap ℚ K (1 / 5) * algebraMap ℚ K 2) * A := by
          rw [← mul_assoc]; congr 2; exact (map_ofNat (algebraMap ℚ K) 2).symm
      _ = algebraMap ℚ K (2 / 5) * A := by
          rw [← map_mul]; norm_num
  have c6 : coeff 6 z = 0 := by
    have h := hdz 5 (by norm_num); rw [coeff_derivative, ho5] at h
    exact eq_of_isUnit_mul_eq_zero (hunit 6 (by norm_num)) (by linear_combination h)
  have c7 : coeff 7 z = algebraMap ℚ K (3 / 7) * B := by
    have h := hdz 6 (by norm_num); rw [coeff_derivative, ho6] at h
    have h7inv : algebraMap ℚ K (1 / 7) * 7 = 1 := by
      have hq := congrArg (algebraMap ℚ K) (by norm_num : (1 / 7 : ℚ) * 7 = 1)
      rw [map_mul, map_one, map_ofNat] at hq; exact hq
    have h7 : 7 * coeff 7 z = 3 * B := by linear_combination h
    calc coeff 7 z = algebraMap ℚ K (1 / 7) * (7 * coeff 7 z) := by
          rw [← mul_assoc, h7inv, one_mul]
      _ = algebraMap ℚ K (1 / 7) * (3 * B) := by rw [h7]
      _ = (algebraMap ℚ K (1 / 7) * algebraMap ℚ K 3) * B := by
          rw [← mul_assoc]; congr 2; exact (map_ofNat (algebraMap ℚ K) 3).symm
      _ = algebraMap ℚ K (3 / 7) * B := by
          rw [← map_mul]; norm_num
  have c8 : coeff 8 z = 0 := by
    have h := hdz 7 (by norm_num); rw [coeff_derivative, ho7] at h
    exact eq_of_isUnit_mul_eq_zero (hunit 8 (by norm_num)) (by linear_combination h)
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩

/-! ## Section 2: Weierstrass `℘(z)`, `σ_W(z)`, and `t / σ_W(z(t)) ≡ 1 - (5/12) A t⁴ (mod t⁵)` -/

/-- **Weierstrass `℘(z)` Laurent series coefficients** from the scaled ODE
`(-2 u + z u')² = 4 u³ + 4 A z⁴ u + 4 B z⁶` (`℘(z) = z⁻² u(z)`, `g₂ = -4A, g₃ = -4B`):
uniquely determines `u(z) ≡ 1 - (A/5) z⁴ - (B/7) z⁶ (mod z⁸)`. -/
theorem weierstrass_wp_laurent_coeffs {K : Type*} [CommRing K] [Algebra ℚ K]
    (A B : K) (u : K⟦X⟧)
    (hu0 : coeff 0 u = 1) (hu1 : coeff 1 u = 0) (hu2 : coeff 2 u = 0) (hu3 : coeff 3 u = 0)
    (hode : ∀ k < 8,
      coeff k ((-2 * u + X * d⁄dX u) ^ 2) =
      coeff k (4 * u ^ 3 + 4 * C A * X ^ 4 * u + 4 * C B * X ^ 6)) :
    coeff 4 u = algebraMap ℚ K (-1 / 5) * A ∧ coeff 5 u = 0 ∧
    coeff 6 u = algebraMap ℚ K (-1 / 7) * B ∧ coeff 7 u = 0 := by
  set v : K⟦X⟧ := -2 * u + X * d⁄dX u
  have hv : ∀ k, coeff k v = ((k : K) - 2) * coeff k u := by
    intro k
    dsimp [v]
    rw [map_add, show -2 * u = C (-2 : K) * u by simp [map_neg, map_ofNat], coeff_C_mul]
    cases k with
    | zero => simp [coeff_zero_X_mul]
    | succ k => simp [coeff_succ_X_mul, coeff_derivative]; ring
  have hv0 : coeff 0 v = -2 := by rw [hv 0, hu0]; norm_num
  have hv1 : coeff 1 v = 0 := by rw [hv 1, hu1]; ring
  have hv2 : coeff 2 v = 0 := by rw [hv 2, hu2]; ring
  have hv3 : coeff 3 v = 0 := by rw [hv 3, hu3]; ring
  have hu2_c : ∀ k, coeff k (u * u) = ∑ i ∈ Finset.range (k + 1), coeff i u * coeff (k - i) u :=
    coeff_mul_eq_sum_range u u
  have hu2_0 : coeff 0 (u * u) = 1 := by rw [hu2_c]; simp [hu0]
  have hu2_1 : coeff 1 (u * u) = 0 := by rw [hu2_c]; simp [Finset.sum_range_succ, hu0, hu1]
  have hu2_2 : coeff 2 (u * u) = 0 := by rw [hu2_c]; simp [Finset.sum_range_succ, hu0, hu1, hu2]
  have hu2_3 : coeff 3 (u * u) = 0 := by rw [hu2_c]; simp [Finset.sum_range_succ, hu0, hu1, hu2, hu3]
  have hu2_4 : coeff 4 (u * u) = 2 * coeff 4 u := by
    rw [hu2_c]; simp [Finset.sum_range_succ, hu0, hu1, hu2, hu3]; ring
  have hu2_5 : coeff 5 (u * u) = 2 * coeff 5 u := by
    rw [hu2_c]; simp [Finset.sum_range_succ, hu0, hu1, hu2, hu3]; ring
  have hu3_c : ∀ k, coeff k (u ^ 3) = ∑ i ∈ Finset.range (k + 1), coeff i u * coeff (k - i) (u * u) := by
    intro k; rw [show u ^ 3 = u * (u * u) by ring, coeff_mul_eq_sum_range]
  have hrhs_c : ∀ k, coeff k (4 * u ^ 3 + 4 * C A * X ^ 4 * u + 4 * C B * X ^ 6) =
      4 * coeff k (u ^ 3) + 4 * A * coeff k (X ^ 4 * u) + 4 * B * coeff k (X ^ 6) := by
    intro k
    have h4 : (4 : K⟦X⟧) = C (4 : K) := (map_ofNat C 4).symm
    have h4A : (4 : K⟦X⟧) * C A * X ^ 4 * u = C (4 * A) * (X ^ 4 * u) := by
      rw [h4, map_mul]; ring
    have h4B : (4 : K⟦X⟧) * C B * X ^ 6 = C (4 * B) * X ^ 6 := by
      rw [h4, map_mul]
    rw [map_add, map_add, h4A, h4B, h4, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  have hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : K) := fun n hn => by
    have hq : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
    simpa using hq.map (algebraMap ℚ K)
  have c4_rel : 5 * coeff 4 u = -A := by
    have h := hode 4 (by norm_num)
    rw [show (-2 * u + X * d⁄dX u) ^ 2 = v * v by ring, coeff_mul_eq_sum_range, hrhs_c, hu3_c] at h
    simp [Finset.sum_range_succ, hv0, hv1, hv2, hv3, hv 4, hu0, hu1, hu2, hu3,
      hu2_0, hu2_1, hu2_2, hu2_3, hu2_4, coeff_X_pow_mul', coeff_X_pow] at h
    have h20 : (20 : K) * coeff 4 u = -4 * A := by linear_combination -h
    exact sub_eq_zero.mp (eq_of_isUnit_mul_eq_zero (hunit 4 (by norm_num)) (by linear_combination h20))
  have c4 : coeff 4 u = algebraMap ℚ K (-1 / 5) * A := by
    have h5inv : algebraMap ℚ K (1 / 5) * 5 = 1 := by
      have hq := congrArg (algebraMap ℚ K) (by norm_num : (1 / 5 : ℚ) * 5 = 1)
      rw [map_mul, map_one, map_ofNat] at hq; exact hq
    calc coeff 4 u = algebraMap ℚ K (1 / 5) * (5 * coeff 4 u) := by
          rw [← mul_assoc, h5inv, one_mul]
      _ = algebraMap ℚ K (1 / 5) * (-A) := by rw [c4_rel]
      _ = algebraMap ℚ K (-1 / 5) * A := by
          rw [show (-1 / 5 : ℚ) = -(1 / 5 : ℚ) by norm_num, map_neg]; ring
  have c5 : coeff 5 u = 0 := by
    have h := hode 5 (by norm_num)
    rw [show (-2 * u + X * d⁄dX u) ^ 2 = v * v by ring, coeff_mul_eq_sum_range, hrhs_c, hu3_c] at h
    simp [Finset.sum_range_succ, hv0, hv1, hv2, hv3, hv 4, hv 5, hu0, hu1, hu2, hu3,
      hu2_0, hu2_1, hu2_2, hu2_3, hu2_4, hu2_5, coeff_X_pow_mul', coeff_X_pow] at h
    exact eq_of_isUnit_mul_eq_zero (hunit 24 (by norm_num)) (by linear_combination -h)
  have hu2_6 : coeff 6 (u * u) = 2 * coeff 6 u := by
    rw [hu2_c]; simp [Finset.sum_range_succ, hu0, hu1, hu2, hu3, c5]; ring
  have hu2_7 : coeff 7 (u * u) = 2 * coeff 7 u := by
    rw [hu2_c]; simp [Finset.sum_range_succ, hu0, hu1, hu2, hu3, c5]; ring
  have c6_rel : 7 * coeff 6 u = -B := by
    have h := hode 6 (by norm_num)
    rw [show (-2 * u + X * d⁄dX u) ^ 2 = v * v by ring, coeff_mul_eq_sum_range, hrhs_c, hu3_c] at h
    simp [Finset.sum_range_succ, hv0, hv1, hv2, hv3, hv 4, hv 5, hv 6, hu0, hu1, hu2, hu3, c5,
      hu2_0, hu2_1, hu2_2, hu2_3, hu2_4, hu2_5, hu2_6, coeff_X_pow_mul', coeff_X_pow] at h
    have h28 : (28 : K) * coeff 6 u = -4 * B := by linear_combination -h
    exact sub_eq_zero.mp (eq_of_isUnit_mul_eq_zero (hunit 4 (by norm_num)) (by linear_combination h28))
  have c6 : coeff 6 u = algebraMap ℚ K (-1 / 7) * B := by
    have h7inv : algebraMap ℚ K (1 / 7) * 7 = 1 := by
      have hq := congrArg (algebraMap ℚ K) (by norm_num : (1 / 7 : ℚ) * 7 = 1)
      rw [map_mul, map_one, map_ofNat] at hq; exact hq
    calc coeff 6 u = algebraMap ℚ K (1 / 7) * (7 * coeff 6 u) := by
          rw [← mul_assoc, h7inv, one_mul]
      _ = algebraMap ℚ K (1 / 7) * (-B) := by rw [c6_rel]
      _ = algebraMap ℚ K (-1 / 7) * B := by
          rw [show (-1 / 7 : ℚ) = -(1 / 7 : ℚ) by norm_num, map_neg]; ring
  have c7 : coeff 7 u = 0 := by
    have h := hode 7 (by norm_num)
    rw [show (-2 * u + X * d⁄dX u) ^ 2 = v * v by ring, coeff_mul_eq_sum_range, hrhs_c, hu3_c] at h
    simp [Finset.sum_range_succ, hv0, hv1, hv2, hv3, hv 4, hv 5, hv 6, hv 7, hu0, hu1, hu2, hu3, c5,
      hu2_0, hu2_1, hu2_2, hu2_3, hu2_4, hu2_5, hu2_6, hu2_7, coeff_X_pow_mul', coeff_X_pow] at h
    exact eq_of_isUnit_mul_eq_zero (hunit 32 (by norm_num)) (by linear_combination -h)
  exact ⟨c4, c5, c6, c7⟩

/-- **Weierstrass `σ_W(z) = z s(z)` coefficients** from the scaled ODE
`z² (s s'' - (s')²) = (1 - u) s²` (`-(σ_W'/σ_W)' = ℘(z)`):
uniquely determines `s(z) ≡ 1 + (A/60) z⁴ + (B/210) z⁶ (mod z⁸)`. -/
theorem weierstrass_sigma_coeffs {K : Type*} [CommRing K] [Algebra ℚ K]
    (A B : K) (u s : K⟦X⟧)
    (hu0 : coeff 0 u = 1) (hu1 : coeff 1 u = 0) (hu2 : coeff 2 u = 0) (hu3 : coeff 3 u = 0)
    (hu4 : coeff 4 u = algebraMap ℚ K (-1 / 5) * A) (hu5 : coeff 5 u = 0)
    (hu6 : coeff 6 u = algebraMap ℚ K (-1 / 7) * B) (hu7 : coeff 7 u = 0)
    (hs0 : coeff 0 s = 1) (hs1 : coeff 1 s = 0)
    (hode : ∀ k < 8,
      coeff k (X ^ 2 * (s * d⁄dX (d⁄dX s) - (d⁄dX s) ^ 2)) =
      coeff k ((1 - u) * s ^ 2)) :
    coeff 2 s = 0 ∧ coeff 3 s = 0 ∧
    coeff 4 s = algebraMap ℚ K (1 / 60) * A ∧ coeff 5 s = 0 ∧
    coeff 6 s = algebraMap ℚ K (1 / 210) * B ∧ coeff 7 s = 0 := by
  have hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : K) := fun n hn => by
    have hq : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
    simpa using hq.map (algebraMap ℚ K)
  have hd2 : ∀ k, coeff k (d⁄dX (d⁄dX s)) = ((k + 1 : K) * (k + 2 : K)) * coeff (k + 2) s := by
    intro k; rw [coeff_derivative, coeff_derivative]; push_cast; ring
  have c2 : coeff 2 s = 0 := by
    have h := hode 2 (by norm_num)
    rw [coeff_X_pow_mul'] at h
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      map_sub, pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, coeff_derivative, hd2, coeff_one, hu0, hu1, hu2, hs0, hs1,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self] at h
    norm_num at h
    exact eq_of_isUnit_mul_eq_zero (hunit 2 (by norm_num)) (by
      have h' : (2 : K) * coeff 2 s = 0 := by
        simpa [show ((1 : K) + 1) = 2 by norm_num] using h
      exact h')
  have c3 : coeff 3 s = 0 := by
    have h := hode 3 (by norm_num)
    rw [coeff_X_pow_mul'] at h
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      map_sub, pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, coeff_derivative, hd2, coeff_one, hu0, hu1, hu2, hu3, hs0, hs1, c2,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self] at h
    norm_num at h
    exact eq_of_isUnit_mul_eq_zero (hunit 6 (by norm_num)) (by linear_combination h)
  have c4 : coeff 4 s = algebraMap ℚ K (1 / 60) * A := by
    have h := hode 4 (by norm_num)
    rw [coeff_X_pow_mul'] at h
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      map_sub, pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, coeff_derivative, hd2, coeff_one, hu0, hu1, hu2, hu3, hu4,
      hs0, hs1, c2, c3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self] at h
    have hneg : algebraMap ℚ K (-1 / 5) = -algebraMap ℚ K (1 / 5) := by
      rw [show (-1 / 5 : ℚ) = -(1 / 5 : ℚ) by norm_num, map_neg]
    rw [hneg] at h
    norm_num at h
    have h12 : (12 : K) * coeff 4 s = algebraMap ℚ K (1 / 5) * A := by linear_combination h
    have h12inv : algebraMap ℚ K (1 / 12) * 12 = 1 := by
      have hq := congrArg (algebraMap ℚ K) (by norm_num : (1 / 12 : ℚ) * 12 = 1)
      rw [map_mul, map_one, map_ofNat] at hq; exact hq
    calc coeff 4 s = algebraMap ℚ K (1 / 12) * (12 * coeff 4 s) := by
          rw [← mul_assoc, h12inv, one_mul]
      _ = (algebraMap ℚ K (1 / 12) * algebraMap ℚ K (1 / 5)) * A := by
          rw [h12, mul_assoc]
      _ = algebraMap ℚ K (1 / 60) * A := by rw [← map_mul]; norm_num
  have c5 : coeff 5 s = 0 := by
    have h := hode 5 (by norm_num)
    rw [coeff_X_pow_mul'] at h
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      map_sub, pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, coeff_derivative, hd2, coeff_one, hu0, hu1, hu2, hu3, hu4, hu5,
      hs0, hs1, c2, c3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self] at h
    norm_num at h
    exact eq_of_isUnit_mul_eq_zero (hunit 20 (by norm_num)) (by linear_combination h)
  have c6 : coeff 6 s = algebraMap ℚ K (1 / 210) * B := by
    have h := hode 6 (by norm_num)
    rw [coeff_X_pow_mul'] at h
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      map_sub, pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, coeff_derivative, hd2, coeff_one, hu0, hu1, hu2, hu3, hu4, hu5, hu6,
      hs0, hs1, c2, c3, c5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self] at h
    have hneg : algebraMap ℚ K (-1 / 7) = -algebraMap ℚ K (1 / 7) := by
      rw [show (-1 / 7 : ℚ) = -(1 / 7 : ℚ) by norm_num, map_neg]
    rw [hneg] at h
    norm_num at h
    have h30 : (30 : K) * coeff 6 s = algebraMap ℚ K (1 / 7) * B := by linear_combination h
    have h30inv : algebraMap ℚ K (1 / 30) * 30 = 1 := by
      have hq := congrArg (algebraMap ℚ K) (by norm_num : (1 / 30 : ℚ) * 30 = 1)
      rw [map_mul, map_one, map_ofNat] at hq; exact hq
    calc coeff 6 s = algebraMap ℚ K (1 / 30) * (30 * coeff 6 s) := by
          rw [← mul_assoc, h30inv, one_mul]
      _ = (algebraMap ℚ K (1 / 30) * algebraMap ℚ K (1 / 7)) * B := by
          rw [h30, mul_assoc]
      _ = algebraMap ℚ K (1 / 210) * B := by rw [← map_mul]; norm_num
  have c7 : coeff 7 s = 0 := by
    have h := hode 7 (by norm_num)
    rw [coeff_X_pow_mul'] at h
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
      map_sub, pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, coeff_derivative, hd2, coeff_one, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7,
      hs0, hs1, c2, c3, c5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self] at h
    norm_num at h
    exact eq_of_isUnit_mul_eq_zero (hunit 42 (by norm_num)) (by linear_combination h)
  exact ⟨c2, c3, c4, c5, c6, c7⟩

/-- **Exact uniformizer shift `t / σ_W(z(t)) ≡ 1 - (5/12) A t⁴ (mod t⁵)`** (Checklist 1.6 + 1.7):
from `z(t) = t (1 + (2/5) A t⁴ + O(t⁵))` and `σ_W(z) = z (1 + (1/60) A z⁴ + O(z⁵))`,
the denominator `5` cancels into `5/12`. -/
theorem t_over_sigma_weier_mod_t5 {K : Type*} [CommRing K] [Algebra ℚ K]
    (A : K) (z_div_t s_of_z inv_ratio : K⟦X⟧)
    (hz0 : coeff 0 z_div_t = 1) (hz1 : coeff 1 z_div_t = 0) (hz2 : coeff 2 z_div_t = 0)
    (hz3 : coeff 3 z_div_t = 0) (hz4 : coeff 4 z_div_t = algebraMap ℚ K (2 / 5) * A)
    (hs0 : coeff 0 s_of_z = 1) (hs1 : coeff 1 s_of_z = 0) (hs2 : coeff 2 s_of_z = 0)
    (hs3 : coeff 3 s_of_z = 0) (hs4 : coeff 4 s_of_z = algebraMap ℚ K (1 / 60) * A)
    (hinv : ∀ k < 5, coeff k ((z_div_t * s_of_z) * inv_ratio) = coeff k (1 : K⟦X⟧)) :
    coeff 0 inv_ratio = 1 ∧ coeff 1 inv_ratio = 0 ∧ coeff 2 inv_ratio = 0 ∧
    coeff 3 inv_ratio = 0 ∧ coeff 4 inv_ratio = algebraMap ℚ K (-5 / 12) * A := by
  have hsum : algebraMap ℚ K (2 / 5) + algebraMap ℚ K (1 / 60) = algebraMap ℚ K (5 / 12) := by
    rw [← map_add]; norm_num
  have hp0 : coeff 0 (z_div_t * s_of_z) = 1 := by
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hz0, hs0]
  have hp1 : coeff 1 (z_div_t * s_of_z) = 0 := by
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hz0, hz1, hs0, hs1]
  have hp2 : coeff 2 (z_div_t * s_of_z) = 0 := by
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hz0, hz1, hz2, hs0, hs1, hs2]
  have hp3 : coeff 3 (z_div_t * s_of_z) = 0 := by
    simp [coeff_mul_eq_sum_range, Finset.sum_range_succ, hz0, hz1, hz2, hz3, hs0, hs1, hs2, hs3]
  have hp4 : coeff 4 (z_div_t * s_of_z) = algebraMap ℚ K (5 / 12) * A := by
    simp only [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      hz0, hz1, hz2, hz3, hz4, hs0, hs1, hs2, hs3, hs4, Nat.reduceSub,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    rw [← add_mul, add_comm, hsum]
  have r0 : coeff 0 inv_ratio = 1 := by
    have h := hinv 0 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h; simpa [hp0] using h
  have r1 : coeff 1 inv_ratio = 0 := by
    have h := hinv 1 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    simp [Finset.sum_range_succ, hp0, hp1, r0] at h; exact h
  have r2 : coeff 2 inv_ratio = 0 := by
    have h := hinv 2 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    simp [Finset.sum_range_succ, hp0, hp1, hp2, r0, r1] at h; exact h
  have r3 : coeff 3 inv_ratio = 0 := by
    have h := hinv 3 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    simp [Finset.sum_range_succ, hp0, hp1, hp2, hp3, r0, r1, r2] at h; exact h
  have r4 : coeff 4 inv_ratio = algebraMap ℚ K (-5 / 12) * A := by
    have h := hinv 4 (by norm_num)
    rw [coeff_mul_eq_sum_range] at h
    simp [Finset.sum_range_succ, hp0, hp1, hp2, hp3, hp4, r0, r1, r2, r3] at h
    have hneg : algebraMap ℚ K (-5 / 12) = -algebraMap ℚ K (5 / 12) := by
      rw [show (-5 / 12 : ℚ) = -(5 / 12 : ℚ) by norm_num, map_neg]
    rw [hneg]; linear_combination h
  exact ⟨r0, r1, r2, r3, r4⟩

/-- **Cleared-denominator mod-`t⁵` identity** holding over `ℤ[1/6]` and every `ZMod p` for
`p ≥ 5` (including `p = 5`, where `5/12 = 0` so `t / σ_W(z(t)) ≡ 1 (mod t⁵)`!). -/
theorem t_over_sigma_weier_mod_t5_char_ge5 (A : R) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (r : R⟦X⟧)
    (hr : ∀ k < 5, (12 : R) * coeff k r = coeff k (C (12 : R) - C (5 * A) * X ^ 4)) :
    (∀ k < 4, coeff k r = if k = 0 then 1 else 0) ∧
    (12 : R) * coeff 4 r = -5 * A := by
  have h12 : IsUnit (12 : R) := by
    simpa [show (2 : R) * 2 * 3 = 12 by norm_num] using (h2.mul h2).mul h3
  constructor
  · intro k hk
    have h := hr k (by omega)
    have hlt : k ≠ 4 := by omega
    simp only [map_sub, coeff_C_mul, coeff_X_pow, hlt, ↓reduceIte, mul_zero, sub_zero, coeff_C] at h
    split_ifs with hk0
    · subst hk0
      simp only [↓reduceIte, ← coeff_zero_eq_constantCoeff_apply] at h
      exact sub_eq_zero.mp (eq_of_isUnit_mul_eq_zero h12 (by linear_combination h))
    · simp only [hk0, ↓reduceIte] at h
      exact eq_of_isUnit_mul_eq_zero h12 h
  · have h := hr 4 (by norm_num)
    simp only [map_sub, coeff_C_mul, coeff_X_pow, coeff_C, ↓reduceIte, mul_one,
      Nat.reduceEqDiff, zero_sub] at h
    linear_combination h

/-! ## Section 3: Local `σ_W`-Log Jet Around `R = (x_R, y_R)` (Valid for ALL `p ≥ 5`) -/

/-- **Local Weierstrass `σ_W`-log jet** (`main.tex:368–370`) over any `CommRing R` with `2, 3`
invertible (in particular `ℤ[1/6]` and every `ZMod p` for `p ≥ 5`, including `p = 5`):
given `wpR` with `wpR(0) = xR`, `wpR'(0) = 2 yR`, `wpR''(0) = 6 xR² + 2 A` (derived from
`wpR'' = 6 wpR² + 2 A`, the derivative of `wpR'² = 4 wpR³ + 4 A wpR + 4 B`), and `L` with
`L(0) = 0`, `L'(0) = ζR`, `L'' = -wpR`, we get:
`L(z) ≡ ζR z - (xR/2) z² - (yR/3) z³ - (xR²/4 + A/12) z⁴ (mod z⁵)`,
and adding `-(5/12) A t⁴` shifts the `t⁴` coefficient to `-(xR²/4 + A/2)`. -/
theorem local_sigma_log_jet_mod_z5 (A xR yR ζR : R)
    (u2 u3 : Rˣ) (hu2 : (u2 : R) = 2) (hu3 : (u3 : R) = 3)
    (wpR L : R⟦X⟧)
    (hwp0 : coeff 0 wpR = xR)
    (hwp1 : coeff 1 wpR = 2 * yR)
    (hwp2 : coeff 2 wpR = 3 * xR ^ 2 + A)
    (hL0 : coeff 0 L = 0)
    (hL1 : coeff 1 L = ζR)
    (hLdd : ∀ k < 3, coeff k (d⁄dX (d⁄dX L)) = -coeff k wpR) :
    let inv2 : R := ↑u2⁻¹
    let inv3 : R := ↑u3⁻¹
    let inv4 : R := inv2 ^ 2
    let inv12 : R := inv4 * inv3
    coeff 0 L = 0 ∧
    coeff 1 L = ζR ∧
    coeff 2 L = -xR * inv2 ∧
    coeff 3 L = -yR * inv3 ∧
    coeff 4 L = -(xR ^ 2 * inv4 + A * inv12) ∧
    coeff 4 L - (5 * A) * inv12 = -(xR ^ 2 * inv4 + A * inv2) := by
  intro inv2 inv3 inv4 inv12
  have h2_mul : (2 : R) * inv2 = 1 := by
    rw [← hu2]; exact Units.mul_inv u2
  have h3_mul : (3 : R) * inv3 = 1 := by
    rw [← hu3]; exact Units.mul_inv u3
  have hd2 : ∀ k, coeff k (d⁄dX (d⁄dX L)) = ((k + 1 : R) * (k + 2 : R)) * coeff (k + 2) L := by
    intro k; rw [coeff_derivative, coeff_derivative]; push_cast; ring
  have c2 : coeff 2 L = -xR * inv2 := by
    have h := hLdd 0 (by norm_num)
    rw [hd2, hwp0] at h
    exact eq_mul_inv_of_isUnit_mul u2 hu2 (by linear_combination h)
  have c3 : coeff 3 L = -yR * inv3 := by
    have h := hLdd 1 (by norm_num)
    rw [hd2, hwp1] at h
    norm_num at h
    have h2u : IsUnit (2 : R) := ⟨u2, hu2⟩
    have h3rel : (3 : R) * coeff 3 L = -yR :=
      sub_eq_zero.mp (eq_of_isUnit_mul_eq_zero h2u (by linear_combination h))
    exact eq_mul_inv_of_isUnit_mul u3 hu3 h3rel
  have c4 : coeff 4 L = -(xR ^ 2 * inv4 + A * inv12) := by
    have h := hLdd 2 (by norm_num)
    rw [hd2, hwp2] at h
    have h12 : (12 : R) * coeff 4 L = -(3 * xR ^ 2 + A) := by linear_combination h
    have h12_mul : (12 : R) * inv12 = 1 := by
      dsimp [inv12, inv4]
      calc (12 : R) * (inv2 ^ 2 * inv3) = ((2 * inv2) ^ 2) * (3 * inv3) := by ring
        _ = 1 := by rw [h2_mul, h3_mul]; ring
    have h3_inv12 : (3 : R) * inv12 = inv4 := by
      dsimp [inv12]
      calc (3 : R) * (inv4 * inv3) = inv4 * (3 * inv3) := by ring
        _ = inv4 := by rw [h3_mul, mul_one]
    calc coeff 4 L = (12 * inv12) * coeff 4 L := by rw [h12_mul, one_mul]
      _ = inv12 * (12 * coeff 4 L) := by ring
      _ = inv12 * (-(3 * xR ^ 2 + A)) := by rw [h12]
      _ = -(xR ^ 2 * (3 * inv12) + A * inv12) := by ring
      _ = -(xR ^ 2 * inv4 + A * inv12) := by rw [h3_inv12]
  have hshift : coeff 4 L - (5 * A) * inv12 = -(xR ^ 2 * inv4 + A * inv2) := by
    rw [c4]
    have h6_inv12 : (6 : R) * inv12 = inv2 := by
      dsimp [inv12, inv4]
      calc (6 : R) * (inv2 ^ 2 * inv3) = inv2 * (2 * inv2) * (3 * inv3) := by ring
        _ = inv2 := by rw [h2_mul, h3_mul]; ring
    calc -(xR ^ 2 * inv4 + A * inv12) - 5 * A * inv12
        = -(xR ^ 2 * inv4 + A * (6 * inv12)) := by ring
      _ = -(xR ^ 2 * inv4 + A * inv2) := by rw [h6_inv12]
  exact ⟨hL0, hL1, c2, c3, c4, hshift⟩

/-- Exact derivation of `wpR''(0) = 6 xR² + 2 A` from `wpR'² = 4 wpR³ + 4 A wpR + 4 B`
for any point not in `E[2]` (`IsUnit (2 * yR)`). -/
theorem wp_second_deriv_of_ode (A B xR yR : R) (wpR : R⟦X⟧)
    (hwp0 : coeff 0 wpR = xR) (hwp1 : coeff 1 wpR = 2 * yR) (hy : IsUnit (2 * yR))
    (hode : coeff 1 ((d⁄dX wpR) ^ 2) = coeff 1 (4 * wpR ^ 3 + 4 * C A * wpR + 4 * C B)) :
    coeff 2 wpR = 3 * xR ^ 2 + A := by
  have h4 : (4 : R⟦X⟧) = C (4 : R) := (map_ofNat C 4).symm
  have h4A : (4 : R⟦X⟧) * C A * wpR = C (4 * A) * wpR := by rw [h4, map_mul]
  have h4B : (4 : R⟦X⟧) * C B = C (4 * B) := by rw [h4, map_mul]
  rw [show (d⁄dX wpR) ^ 2 = d⁄dX wpR * d⁄dX wpR by ring, coeff_mul_eq_sum_range,
    map_add, map_add, h4A, h4B, h4, coeff_C_mul, coeff_C_mul,
    show wpR ^ 3 = wpR * (wpR * wpR) by ring, coeff_mul_eq_sum_range] at hode
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coeff_derivative,
    hwp0, hwp1, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, Nat.sub_self,
    Nat.reduceSub] at hode
  simp only [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    hwp0, hwp1, zero_add, Nat.sub_self, Nat.reduceSub] at hode
  have h2u : IsUnit (2 : R) := isUnit_of_mul_isUnit_left hy
  have h8y : (2 : R) * ((2 : R) * ((2 * yR) * (coeff 2 wpR - (3 * xR ^ 2 + A)))) = 0 := by
    norm_num at hode
    linear_combination hode
  exact sub_eq_zero.mp
    (eq_of_isUnit_mul_eq_zero hy (eq_of_isUnit_mul_eq_zero h2u (eq_of_isUnit_mul_eq_zero h2u h8y)))

/-- **Exact `t / σ̃(z(t))` expansion** including the quasi-period factor `exp(η₁ z² / 2)`:
`(1 - (5/12) A t⁴) * (1 + (η₁/2) t² + (η₁²/8) t⁴) ≡ 1 + (η₁/2) t² + (η₁²/8 - 5A/12) t⁴ (mod t⁵)`. -/
theorem t_over_sigmaTilde_mod_t5 {K : Type*} [CommRing K] [Algebra ℚ K]
    (A η1 : K) (f g : K⟦X⟧)
    (hf0 : coeff 0 f = 1) (hf1 : coeff 1 f = 0) (hf2 : coeff 2 f = 0) (hf3 : coeff 3 f = 0)
    (hf4 : coeff 4 f = algebraMap ℚ K (-5 / 12) * A)
    (hg0 : coeff 0 g = 1) (hg1 : coeff 1 g = 0) (hg2 : coeff 2 g = algebraMap ℚ K (1 / 2) * η1)
    (hg3 : coeff 3 g = 0) (hg4 : coeff 4 g = algebraMap ℚ K (1 / 8) * η1 ^ 2) :
    coeff 0 (f * g) = 1 ∧ coeff 1 (f * g) = 0 ∧
    coeff 2 (f * g) = algebraMap ℚ K (1 / 2) * η1 ∧ coeff 3 (f * g) = 0 ∧
    coeff 4 (f * g) = algebraMap ℚ K (1 / 8) * η1 ^ 2 - algebraMap ℚ K (5 / 12) * A := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_mul_eq_sum_range]; simp [hf0, hg0]
  · rw [coeff_mul_eq_sum_range]; simp [Finset.sum_range_succ, hf0, hf1, hg0, hg1]
  · rw [coeff_mul_eq_sum_range]; simp [Finset.sum_range_succ, hf0, hf1, hf2, hg0, hg1, hg2]
  · rw [coeff_mul_eq_sum_range]; simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hg0, hg1, hg2, hg3]
  · rw [coeff_mul_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      hf0, hf1, hf2, hf3, hf4, hg0, hg1, hg2, hg3, hg4, Nat.reduceSub,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    rw [show algebraMap ℚ K (-5 / 12) = -algebraMap ℚ K (5 / 12) by
      rw [show (-5 / 12 : ℚ) = -(5 / 12 : ℚ) by norm_num, map_neg]]
    ring

end Univariate

/-! ## Section 4: Multivariate Quartic-Jet Invariance in `MvPowerSeries (Fin 4) R` -/

section Multivariate

variable {R : Type*} [CommRing R]

/-- Total degree of a multivariate exponent `d : Fin 4 →₀ ℕ`. -/
def totDeg (d : Fin 4 →₀ ℕ) : ℕ := d.sum (fun _ k => k)

private lemma totDeg_add (a b : Fin 4 →₀ ℕ) : totDeg (a + b) = totDeg a + totDeg b := by
  unfold totDeg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma totDeg_eq_zero_iff (d : Fin 4 →₀ ℕ) : totDeg d = 0 ↔ d = 0 := by
  unfold totDeg
  constructor
  · intro h
    ext i
    have hi : d i ≤ d.sum (fun _ k => k) := by
      by_cases hmem : i ∈ d.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      · simp [Finsupp.notMem_support_iff.mp hmem]
    have := le_antisymm (hi.trans_eq h) (Nat.zero_le _)
    simpa using this
  · intro h; subst h; simp

/-- **Universal prefactor cancellation in `MvPowerSeries (Fin 4) R`**:
if `constantCoeff F = 1` and `G` vanishes in all total degrees `< 4`, then `F * G` vanishes
in all total degrees `< 4` and has the **exact same** homogeneous degree-`4` coefficients as `G`.
This simultaneously cancels `∏ (t_i / σ_W(z(t_i)))`, `∏ (t_i / σ̃(z(t_i)))`, and any
`R`-independent `t⁴` shift inside `S_prod(t) mod 𝔪⁵`. -/
theorem mul_unit_preserves_vanishing_lt4_and_deg4 (F G : MvPowerSeries (Fin 4) R)
    (hF0 : MvPowerSeries.constantCoeff F = 1)
    (hG : ∀ d : Fin 4 →₀ ℕ, totDeg d < 4 → MvPowerSeries.coeff d G = 0) :
    (∀ d : Fin 4 →₀ ℕ, totDeg d < 4 → MvPowerSeries.coeff d (F * G) = 0) ∧
    (∀ d : Fin 4 →₀ ℕ, totDeg d = 4 → MvPowerSeries.coeff d (F * G) = MvPowerSeries.coeff d G) := by
  constructor
  · intro d hd
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : totDeg x.1 + totDeg x.2 = totDeg d := by
      rw [← totDeg_add, Finset.mem_antidiagonal.mp hx]
    rw [hG x.2 (by omega), mul_zero]
  · intro d hd
    rw [MvPowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (0, d)]
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, one_mul]
    · intro x hx hne
      have hsum : totDeg x.1 + totDeg x.2 = 4 := by
        rw [← totDeg_add, Finset.mem_antidiagonal.mp hx, hd]
      have hx1_ne : x.1 ≠ 0 := by
        intro h0
        apply hne
        have hadd := Finset.mem_antidiagonal.mp hx
        rw [h0, zero_add] at hadd
        exact Prod.ext h0 hadd
      have hx1_pos : 0 < totDeg x.1 :=
        Nat.pos_of_ne_zero (fun h => hx1_ne ((totDeg_eq_zero_iff x.1).mp h))
      rw [hG x.2 (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) hnot

/-- Vanishing in total degrees `< m` and `< n` multiplies to vanishing in total degrees `< m + n`. -/
theorem mul_vanishing_lt_add {m n : ℕ} (F G : MvPowerSeries (Fin 4) R)
    (hF : ∀ d, totDeg d < m → MvPowerSeries.coeff d F = 0)
    (hG : ∀ d, totDeg d < n → MvPowerSeries.coeff d G = 0) :
    ∀ d, totDeg d < m + n → MvPowerSeries.coeff d (F * G) = 0 := by
  intro d hd
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : totDeg x.1 + totDeg x.2 = totDeg d := by
    rw [← totDeg_add, Finset.mem_antidiagonal.mp hx]
  by_cases h1 : totDeg x.1 < m
  · rw [hF x.1 h1, zero_mul]
  · rw [hG x.2 (by omega), mul_zero]

/-- If `F` vanishes below degree `m` and `G` vanishes below degree `n`, then the degree-`(m+n)`
part of `F * G` equals the degree-`(m+n)` part of the product of their leading parts. -/
theorem mul_leading_part_eq {m n : ℕ} (F G F₀ G₀ : MvPowerSeries (Fin 4) R)
    (hF : ∀ d, totDeg d < m → MvPowerSeries.coeff d F = 0)
    (hG : ∀ d, totDeg d < n → MvPowerSeries.coeff d G = 0)
    (hF₀ : ∀ d, totDeg d = m → MvPowerSeries.coeff d F = MvPowerSeries.coeff d F₀)
    (hG₀ : ∀ d, totDeg d = n → MvPowerSeries.coeff d G = MvPowerSeries.coeff d G₀)
    (hF₀_lt : ∀ d, totDeg d < m → MvPowerSeries.coeff d F₀ = 0)
    (hG₀_lt : ∀ d, totDeg d < n → MvPowerSeries.coeff d G₀ = 0) :
    ∀ d, totDeg d = m + n → MvPowerSeries.coeff d (F * G) = MvPowerSeries.coeff d (F₀ * G₀) := by
  intro d hd
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : totDeg x.1 + totDeg x.2 = m + n := by
    rw [← totDeg_add, Finset.mem_antidiagonal.mp hx, hd]
  by_cases h1 : totDeg x.1 < m
  · rw [hF x.1 h1, hF₀_lt x.1 h1, zero_mul, zero_mul]
  · by_cases h2 : totDeg x.2 < n
    · rw [hG x.2 h2, hG₀_lt x.2 h2, mul_zero, mul_zero]
    · have hm : totDeg x.1 = m := by omega
      have hn : totDeg x.2 = n := by omega
      rw [hF₀ x.1 hm, hG₀ x.2 hn]

/-- **Four-factor sigma leading form in `MvPowerSeries (Fin 4) R`**:
for ANY four formal series `S₀, S₁, S₂, S₃` matching homogeneous linear forms `L₀, L₁, L₂, L₃`
modulo degree `≥ 2` (in particular `σ(L_i(t)) = L_i(t) + O(t³)`!), and ANY prefactor `F` with
`constantCoeff F = 1`, the product `F * C c4 * ∏ i, S i` vanishes in all total degrees `< 4`
and its homogeneous degree-`4` leading part equals `C c4 * ∏ i, L i` identically! -/
theorem four_factor_sigma_leading_form (F : MvPowerSeries (Fin 4) R) (c4 : R)
    (S L : Fin 4 → MvPowerSeries (Fin 4) R)
    (hF0 : MvPowerSeries.constantCoeff F = 1)
    (hS0 : ∀ i d, totDeg d < 1 → MvPowerSeries.coeff d (S i) = 0)
    (hL0 : ∀ i d, totDeg d < 1 → MvPowerSeries.coeff d (L i) = 0)
    (hSL : ∀ i d, totDeg d = 1 → MvPowerSeries.coeff d (S i) = MvPowerSeries.coeff d (L i)) :
    let P := F * MvPowerSeries.C c4 * ∏ i : Fin 4, S i
    let P₀ := MvPowerSeries.C c4 * ∏ i : Fin 4, L i
    (∀ d, totDeg d < 4 → MvPowerSeries.coeff d P = 0) ∧
    (∀ d, totDeg d = 4 → MvPowerSeries.coeff d P = MvPowerSeries.coeff d P₀) := by
  intro P P₀
  have hprodS : ∏ i : Fin 4, S i = S 0 * S 1 * S 2 * S 3 := by
    rw [Fin.prod_univ_four]
  have hprodL : ∏ i : Fin 4, L i = L 0 * L 1 * L 2 * L 3 := by
    rw [Fin.prod_univ_four]
  have hS01_lt := mul_vanishing_lt_add (S 0) (S 1) (hS0 0) (hS0 1)
  have hS012_lt := mul_vanishing_lt_add (S 0 * S 1) (S 2) hS01_lt (hS0 2)
  have hS_lt := mul_vanishing_lt_add (S 0 * S 1 * S 2) (S 3) hS012_lt (hS0 3)
  have hL01_lt := mul_vanishing_lt_add (L 0) (L 1) (hL0 0) (hL0 1)
  have hL012_lt := mul_vanishing_lt_add (L 0 * L 1) (L 2) hL01_lt (hL0 2)
  have hS01_eq := mul_leading_part_eq (S 0) (S 1) (L 0) (L 1) (hS0 0) (hS0 1) (hSL 0) (hSL 1) (hL0 0) (hL0 1)
  have hS012_eq := mul_leading_part_eq (S 0 * S 1) (S 2) (L 0 * L 1) (L 2)
    hS01_lt (hS0 2) hS01_eq (hSL 2) hL01_lt (hL0 2)
  have hS_eq := mul_leading_part_eq (S 0 * S 1 * S 2) (S 3) (L 0 * L 1 * L 2) (L 3)
    hS012_lt (hS0 3) hS012_eq (hSL 3) hL012_lt (hL0 3)
  have hG_lt : ∀ d, totDeg d < 4 → MvPowerSeries.coeff d (MvPowerSeries.C c4 * ∏ i : Fin 4, S i) = 0 := by
    intro d hd
    rw [hprodS, MvPowerSeries.coeff_C_mul, hS_lt d hd, mul_zero]
  have ⟨hP_lt, hP_eq⟩ := mul_unit_preserves_vanishing_lt4_and_deg4 F
    (MvPowerSeries.C c4 * ∏ i : Fin 4, S i) hF0 hG_lt
  refine ⟨?_, ?_⟩
  · intro d hd
    have : P = F * (MvPowerSeries.C c4 * ∏ i : Fin 4, S i) := by dsimp [P]; ring
    rw [this]; exact hP_lt d hd
  · intro d hd
    have : P = F * (MvPowerSeries.C c4 * ∏ i : Fin 4, S i) := by dsimp [P]; ring
    rw [this, hP_eq d hd, hprodS, MvPowerSeries.coeff_C_mul, hS_eq d hd]
    dsimp [P₀]; rw [hprodL, MvPowerSeries.coeff_C_mul]

/-- **Higher-order uniformizer substitution invariance (`z_i = t_i + O(𝔪⁵)`)**:
if `z_i = X i + H i` where `H i` has vanishing coefficients in all total degrees `< 2`
(in particular `z(t) = t + (2/5) A t⁵ + O(t⁷)`!), then `coeff d (subst z L_i) = coeff d L_i`
for all `totDeg d ≤ 1`, and `constantCoeff (subst z L_i) = 0`! Together with
`four_factor_sigma_leading_form`, this shows substituting `z(t)` for `t` preserves vanishing in
degrees `< 4` and leaves `F₄(t) = c₄ ∏ L_i(t)` unchanged! -/
theorem linear_form_subst_uniformizer (M : Matrix (Fin 4) (Fin 4) R)
    (H : Fin 4 → MvPowerSeries (Fin 4) R)
    (hH : ∀ i d, totDeg d < 2 → MvPowerSeries.coeff d (H i) = 0)
    (i : Fin 4) :
    let L : MvPowerSeries (Fin 4) R := ∑ j : Fin 4, MvPowerSeries.C (M i j) * MvPowerSeries.X j
    let Lz : MvPowerSeries (Fin 4) R :=
      ∑ j : Fin 4, MvPowerSeries.C (M i j) * (MvPowerSeries.X j + H j)
    (∀ d, totDeg d < 1 → MvPowerSeries.coeff d L = 0) ∧
    (∀ d, totDeg d < 1 → MvPowerSeries.coeff d Lz = 0) ∧
    (∀ d, totDeg d = 1 → MvPowerSeries.coeff d Lz = MvPowerSeries.coeff d L) := by
  intro L Lz
  have hX0 : ∀ (j : Fin 4) d, totDeg d < 1 → MvPowerSeries.coeff d (MvPowerSeries.X j : MvPowerSeries (Fin 4) R) = 0 := by
    intro j d hd
    have h0 : d = 0 := (totDeg_eq_zero_iff d).mp (by omega)
    subst h0
    simp [MvPowerSeries.coeff_X, Finsupp.ext_iff]
    intro h
    have := h j; simp at this
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    simp only [L, map_sum, MvPowerSeries.coeff_C_mul]
    exact Finset.sum_eq_zero fun j _ => by rw [hX0 j d hd, mul_zero]
  · intro d hd
    simp only [Lz, map_sum, MvPowerSeries.coeff_C_mul, map_add]
    exact Finset.sum_eq_zero fun j _ => by rw [hX0 j d hd, hH j d (by omega), add_zero, mul_zero]
  · intro d hd
    simp only [Lz, L, map_sum, MvPowerSeries.coeff_C_mul, map_add]
    refine Finset.sum_congr rfl fun j _ => by rw [hH j d (by omega), add_zero]

/-! ## Section 5: Short-Weierstrass Weight-`u⁰` Invariance (`main.tex:456`) -/

/-- **Weight-`u⁰` invariance under short-Weierstrass isomorphism `(X, Y) = (u² X', u³ Y')`**:
`A = u⁴ A'`, `B = u⁶ B'`, `Δ = u¹² Δ'`, `t = u⁻¹ t'`, `Δ(E')/Δ(E)` and `ℓ⁻⁸ Δ(E')/Δ(E)` are
invariant of weight `u⁰`, and `c₄' = u⁻⁴ c₄` cancels `t'⁴ = u⁴ t⁴` in `F₄(t) = c₄ ∏ L_i(t)`. -/
theorem short_weierstrass_weight_u0 (u : Rˣ) (A' B' A'_v B'_v : R) :
    let Δ := -16 * (4 * ((u : R) ^ 4 * A') ^ 3 + 27 * ((u : R) ^ 6 * B') ^ 2)
    let Δ' := -16 * (4 * A' ^ 3 + 27 * B' ^ 2)
    let Δv := -16 * (4 * ((u : R) ^ 4 * A'_v) ^ 3 + 27 * ((u : R) ^ 6 * B'_v) ^ 2)
    let Δv' := -16 * (4 * A'_v ^ 3 + 27 * B'_v ^ 2)
    Δ = (u : R) ^ 12 * Δ' ∧ Δv = (u : R) ^ 12 * Δv' := by
  exact ⟨by ring, by ring⟩

theorem short_weierstrass_ratio_and_c4_weight_u0 {K : Type*} [Field K]
    (u : Kˣ) (A' B' A'_v B'_v ell c4 : K) (hL : Fin 4 → K)
    (_hΔ' : -16 * (4 * A' ^ 3 + 27 * B' ^ 2) ≠ 0)
    (hc4 : c4 ^ 2 = ell⁻¹ ^ 8 *
      ((-16 * (4 * ((u : K) ^ 4 * A'_v) ^ 3 + 27 * ((u : K) ^ 6 * B'_v) ^ 2)) /
       (-16 * (4 * ((u : K) ^ 4 * A') ^ 3 + 27 * ((u : K) ^ 6 * B') ^ 2)))) :
    let Δ := -16 * (4 * ((u : K) ^ 4 * A') ^ 3 + 27 * ((u : K) ^ 6 * B') ^ 2)
    let Δ' := -16 * (4 * A' ^ 3 + 27 * B' ^ 2)
    let Δv := -16 * (4 * ((u : K) ^ 4 * A'_v) ^ 3 + 27 * ((u : K) ^ 6 * B'_v) ^ 2)
    let Δv' := -16 * (4 * A'_v ^ 3 + 27 * B'_v ^ 2)
    Δv / Δ = Δv' / Δ' ∧
    c4 ^ 2 = ell⁻¹ ^ 8 * (Δv' / Δ') ∧
    c4 * ∏ i : Fin 4, hL i =
      ((u : K) ^ 4 * c4) * ∏ i : Fin 4, ((u⁻¹ : Kˣ) : K) * hL i := by
  intro Δ Δ' Δv Δv'
  have hu12 : (u : K) ^ 12 ≠ 0 := pow_ne_zero 12 (Units.ne_zero u)
  have hrat : Δv / Δ = Δv' / Δ' := by
    have ⟨h1, h2⟩ := short_weierstrass_weight_u0 u A' B' A'_v B'_v
    change Δv / Δ = Δv' / Δ'
    rw [show Δ = (u : K) ^ 12 * Δ' from h1, show Δv = (u : K) ^ 12 * Δv' from h2]
    exact mul_div_mul_left Δv' Δ' hu12
  refine ⟨hrat, by rw [hc4]; exact congrArg (ell⁻¹ ^ 8 * ·) hrat, ?_⟩
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  have huinv : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := Units.mul_inv u
  calc c4 * (hL 0 * hL 1 * hL 2 * hL 3)
      = ((u : K) * ((u⁻¹ : Kˣ) : K)) ^ 4 * (c4 * (hL 0 * hL 1 * hL 2 * hL 3)) := by
        rw [huinv, one_pow, one_mul]
    _ = (u : K) ^ 4 * c4 * (((u⁻¹ : Kˣ) : K) * hL 0 * (((u⁻¹ : Kˣ) : K) * hL 1) *
          (((u⁻¹ : Kˣ) : K) * hL 2) * (((u⁻¹ : Kˣ) : K) * hL 3)) := by ring

end Multivariate

end VeluHalf2.FormalGroupJet
