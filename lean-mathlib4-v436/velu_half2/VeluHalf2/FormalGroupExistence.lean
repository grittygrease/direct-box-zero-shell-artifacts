import VeluHalf2.FormalGroupJet
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Unconditional Formal-Group Power-Series Existence (All Degrees)

Closes the formal-group power-series existence gap beyond mod `X¹¹` in
`VeluHalf2.FormalGroupJet`:

1. **`formalGroup_w_exists_unique`**: over **any** `CommRing R` and any `A, B : R`, there exists a
   **unique** formal power series `w : R⟦X⟧` with `coeff 0 w = coeff 1 w = coeff 2 w = 0` solving
   `w = X ^ 3 + C A * X * w ^ 2 + C B * w ^ 3` **identically** in `R⟦X⟧` (to all orders `n : ℕ`),
   recovering `w ≡ t³ + A t⁷ + B t⁹ (mod t¹¹)`.
2. **`formalGroup_wt_xi_exists`**: constructs `wt, xi : R⟦X⟧` with `w = X^3 * wt`, `wt * xi = 1`,
   `wt = 1 + C A * X^4 * wt^2 + C B * X^6 * wt^3`, and `xi^2 = xi^3 + C A * X^4 * xi + C B * X^6`
   identically in `R⟦X⟧`.
3. **`formalGroup_omega_exists`**: whenever `2` is a unit in `R`, constructs `ω : R⟦X⟧` solving
   `-(2 : R⟦X⟧) * xi * ω = -(2 : R⟦X⟧) * xi + X * d⁄dX xi` identically in `R⟦X⟧`, with
   `ω ≡ 1 + 2 A t⁴ + 3 B t⁶ (mod t⁸)`.
4. **`formalGroup_log_exists`**: over any `ℚ`-algebra `K`, constructs `z, z_div_t : K⟦X⟧` with
   `coeff 0 z = 0`, `d⁄dX z = ω`, `z = X * z_div_t`, `z ≡ t + (2/5) A t⁵ + (3/7) B t⁷ (mod t⁹)`.
5. **`weierstrass_wp_u_exists`**: over any `ℚ`-algebra `K`, constructs `u : K⟦X⟧` solving the full
   Weierstrass ODE `(-2 * u + X * d⁄dX u)^2 = 4 * u^3 + 4 * C A * X^4 * u + 4 * C B * X^6`
   identically in `K⟦X⟧` (via the 2nd-order ODE `X^2 u'' - 4 X u' + 6 u = 6 u^2 + 2 A X^4` and the
   integrating factor `X F' = 6 F`), with `u ≡ 1 - (A/5) z⁴ - (B/7) z⁶ (mod z⁸)`.
6. **`weierstrass_sigma_s_exists`**: over any `ℚ`-algebra `K`, constructs `s : K⟦X⟧` solving the
   full sigma ODE `X^2 * (s * s'' - (s')^2) = (1 - u) * s^2` identically in `K⟦X⟧` (via
   `ζ' = (1 - u)/X^2` and `s' = s * ζ`), with `s ≡ 1 + (A/60) z⁴ + (B/210) z⁶ (mod z⁸)`.
7. **`t_over_sigma_weier_exists`**: composes `s_of_z := s.subst z` and inverts `z_div_t * s_of_z`
   to construct `r : K⟦X⟧` unconditionally from `A, B : K` alone, proving
   `r ≡ 1 - (5/12) A t⁴ (mod t⁵)` and `(12 : K) * coeff 4 r = -5 * A`.
-/

namespace VeluHalf2.FormalGroupExistence

open PowerSeries
open VeluHalf2.FormalGroupJet

section Helpers

variable {R : Type*} [CommRing R]

private lemma coeff_mul_eq_sum_range' (f g : R⟦X⟧) (n : ℕ) :
    coeff n (f * g) = ∑ i ∈ Finset.range (n + 1), coeff i f * coeff (n - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g) n]

private lemma coeff_X_mul_eq (f : R⟦X⟧) (n : ℕ) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ k => simp [coeff_succ_X_mul]

private lemma coeff_X_pow_mul_eq (m : ℕ) (f : R⟦X⟧) (n : ℕ) :
    coeff n (X ^ m * f) = if m ≤ n then coeff (n - m) f else 0 := by
  rw [coeff_X_pow_mul']

private lemma coeff_X_mul_deriv (f : R⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX f) = (n : R) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ k => simp [coeff_succ_X_mul, coeff_derivative]; ring

private lemma coeff_X_sq_mul_deriv2 (f : R⟦X⟧) (n : ℕ) :
    coeff n (X ^ 2 * d⁄dX (d⁄dX f)) = ((n : R) * ((n : R) - 1)) * coeff n f := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_derivative, coeff_derivative]
    have h1 : n - 2 + 1 + 1 = n := by omega
    have h1' : n - 2 + 1 = n - 1 := by omega
    have h2 : ((n - 2 : ℕ) : R) = (n : R) - 2 := by
      have : (n - 2 : ℕ) + 2 = n := by omega
      have := congrArg (fun k : ℕ => (k : R)) this
      push_cast at this; linear_combination this
    have h3 : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
      have : (n - 1 : ℕ) + 1 = n := by omega
      have := congrArg (fun k : ℕ => (k : R)) this
      push_cast at this; linear_combination this
    rw [h1, h1', h2, h3]; ring
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp

private lemma eq_of_isUnit_mul_eq_zero' {c x : R} (hc : IsUnit c) (h : c * x = 0) : x = 0 := by
  obtain ⟨u, rfl⟩ := hc
  have := congrArg (fun y : R => (↑u⁻¹ : R) * y) h
  simpa [mul_assoc] using this

private lemma coeff_shift_mk (f : R⟦X⟧) (m : ℕ) (hzero : ∀ k < m, coeff k f = 0) :
    f = X ^ m * mk (fun k => coeff (k + m) f) := by
  ext n
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mk, Nat.sub_add_cancel h]
  · exact hzero n (lt_of_not_ge h)

private lemma algebraMap_inv_mul_nat {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ} (hn : n ≠ 0) :
    algebraMap ℚ K (1 / (n : ℚ)) * (n : K) = 1 := by
  have hq : (1 / (n : ℚ)) * (n : ℚ) = 1 := by
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    field_simp [this]
  have := congrArg (algebraMap ℚ K) hq
  rw [map_mul, map_one, map_natCast] at this
  exact this

private lemma isUnit_natCast_of_rat {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ} (hn : n ≠ 0) :
    IsUnit (n : K) := by
  have hq : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
  simpa using hq.map (algebraMap ℚ K)

/-- Formal antiderivative with constant term `0` over any `ℚ`-algebra `K`. -/
noncomputable def formalIntegral {K : Type*} [CommRing K] [Algebra ℚ K] (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun n => if n = 0 then 0 else algebraMap ℚ K (1 / (n : ℚ)) * coeff (n - 1) f

@[simp]
lemma coeff_zero_formalIntegral {K : Type*} [CommRing K] [Algebra ℚ K] (f : K⟦X⟧) :
    coeff 0 (formalIntegral f) = 0 := by
  simp [formalIntegral]

@[simp]
lemma deriv_formalIntegral {K : Type*} [CommRing K] [Algebra ℚ K] (f : K⟦X⟧) :
    d⁄dX (formalIntegral f) = f := by
  ext n
  rw [coeff_derivative, formalIntegral, coeff_mk]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hinv := algebraMap_inv_mul_nat (K := K) (n := n + 1) (Nat.succ_ne_zero n)
  push_cast at hinv ⊢
  calc algebraMap ℚ K (1 / ((n : ℚ) + 1)) * coeff n f * ((n : K) + 1)
      = (algebraMap ℚ K (1 / ((n : ℚ) + 1)) * ((n : K) + 1)) * coeff n f := by ring
    _ = 1 * coeff n f := by rw [hinv]
    _ = coeff n f := one_mul _

end Helpers

/-! ## Section 1: Existence and Uniqueness of `w(t), wt(t), xi(t), ω(t), z(t)` -/

section FormalGroup

variable {R : Type*} [CommRing R]

private def wCoeff (A B : R) : ℕ → R
  | n =>
    (if n = 3 then 1 else 0) +
    A * (if n = 0 then 0 else ∑ i : Fin n, wCoeff A B i.val * wCoeff A B (n - 1 - i.val)) +
    B * ∑ i : Fin n, if i.val = 0 then 0 else wCoeff A B i.val *
      ∑ j : Fin (n - i.val), wCoeff A B j.val * wCoeff A B (n - i.val - j.val)
termination_by n => n
decreasing_by
  · exact i.isLt
  · omega
  · exact i.isLt
  · have := i.isLt; have := j.isLt; omega
  · have := i.isLt; have := j.isLt; omega

private lemma wCoeff_lt3 (A B : R) : wCoeff A B 0 = 0 ∧ wCoeff A B 1 = 0 ∧ wCoeff A B 2 = 0 := by
  have h0 : wCoeff A B 0 = 0 := by rw [wCoeff]; simp
  have h1 : wCoeff A B 1 = 0 := by rw [wCoeff]; simp [h0]
  have h2 : wCoeff A B 2 = 0 := by rw [wCoeff]; simp [Fin.sum_univ_succ, h0, h1]
  exact ⟨h0, h1, h2⟩

/-- Explicit formal-group solution `w(t) = -1/y(t) ∈ R⟦X⟧` to `w = t³ + A t w² + B w³`. -/
def formalGroupW (A B : R) : R⟦X⟧ := mk (wCoeff A B)

theorem formalGroupW_eq (A B : R) :
    coeff 0 (formalGroupW A B) = 0 ∧
    coeff 1 (formalGroupW A B) = 0 ∧
    coeff 2 (formalGroupW A B) = 0 ∧
    formalGroupW A B = X ^ 3 + C A * X * (formalGroupW A B) ^ 2 + C B * (formalGroupW A B) ^ 3 := by
  have ⟨h0, h1, h2⟩ := wCoeff_lt3 A B
  refine ⟨by simp [formalGroupW, h0], by simp [formalGroupW, h1], by simp [formalGroupW, h2], ?_⟩
  ext n
  have hsq : ∀ m, coeff m (formalGroupW A B ^ 2) =
      ∑ i : Fin (m + 1), wCoeff A B i.val * wCoeff A B (m - i.val) := by
    intro m
    rw [pow_two, coeff_mul_eq_sum_range', ← Fin.sum_univ_eq_sum_range]
    simp [formalGroupW]
  have hcb : coeff n (formalGroupW A B ^ 3) =
      ∑ i : Fin n, if i.val = 0 then 0 else wCoeff A B i.val *
        ∑ j : Fin (n - i.val), wCoeff A B j.val * wCoeff A B (n - i.val - j.val) := by
    rw [show formalGroupW A B ^ 3 = formalGroupW A B * formalGroupW A B ^ 2 by ring,
      coeff_mul_eq_sum_range', Finset.sum_range_succ]
    have hlast : coeff n (formalGroupW A B) * coeff 0 (formalGroupW A B ^ 2) = 0 := by
      rw [hsq 0]; simp [h0]
    rw [Nat.sub_self, hlast, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi0 : i.val = 0
    · simp [hi0, formalGroupW, h0]
    · simp only [hi0, ↓reduceIte]
      rw [show coeff i.val (formalGroupW A B) = wCoeff A B i.val from coeff_mk _ _]
      congr 1
      rw [hsq (n - i.val), Fin.sum_univ_castSucc]
      simp [h0]
  simp only [formalGroupW, coeff_mk, map_add, coeff_X_pow, mul_assoc (C A), coeff_C_mul]
  rw [wCoeff, coeff_X_mul_eq, show mk (wCoeff A B) = formalGroupW A B from rfl, hcb]
  congr 1
  congr 1
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hsq k]

/-- **Unconditional existence and uniqueness of `w(t) ∈ R⟦X⟧`** solving
`w = t³ + A t w² + B w³` with `w ≡ 0 (mod t³)` over **any** `CommRing R`. -/
theorem formalGroup_w_exists_unique (A B : R) :
    ∃! w : R⟦X⟧,
      coeff 0 w = 0 ∧ coeff 1 w = 0 ∧ coeff 2 w = 0 ∧
      w = X ^ 3 + C A * X * w ^ 2 + C B * w ^ 3 := by
  refine ⟨formalGroupW A B, formalGroupW_eq A B, ?_⟩
  intro w ⟨h0, h1, h2, heq⟩
  have ⟨g0, g1, g2, geq⟩ := formalGroupW_eq A B
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact h0.trans g0.symm
    | 1 => exact h1.trans g1.symm
    | 2 => exact h2.trans g2.symm
    | k + 3 =>
      have hsq_eq : ∀ m < k + 3, coeff m (w ^ 2) = coeff m (formalGroupW A B ^ 2) := by
        intro m hm
        rw [pow_two, pow_two, coeff_mul_eq_sum_range', coeff_mul_eq_sum_range']
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < k + 3 := by simp only [Finset.mem_range] at hi; omega
        rw [ih i hi', ih (m - i) (by omega)]
      have hcb_eq : coeff (k + 3) (w ^ 3) = coeff (k + 3) (formalGroupW A B ^ 3) := by
        rw [show w ^ 3 = w * w ^ 2 by ring,
            show formalGroupW A B ^ 3 = formalGroupW A B * formalGroupW A B ^ 2 by ring,
            coeff_mul_eq_sum_range', coeff_mul_eq_sum_range']
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < k + 4 := Finset.mem_range.mp hi
        by_cases hlast : i = k + 3
        · subst hlast
          have hw0 : coeff 0 (w ^ 2) = 0 := by rw [pow_two, coeff_mul_eq_sum_range']; simp [h0]
          have hg0 : coeff 0 (formalGroupW A B ^ 2) = 0 := by
            rw [pow_two, coeff_mul_eq_sum_range']; simp [g0]
          simp [hw0, hg0]
        · by_cases hi0 : i = 0
          · subst hi0; rw [h0, g0]; simp
          · rw [ih i (by omega), hsq_eq (k + 3 - i) (by omega)]
      have h1' := congrArg (coeff (k + 3)) heq
      have h2' := congrArg (coeff (k + 3)) geq
      rw [h1', h2']
      simp only [map_add, coeff_X_pow, mul_assoc (C A), coeff_C_mul, coeff_X_mul_eq,
        Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      rw [show k + 3 - 1 = k + 2 by omega, hsq_eq (k + 2) (by omega), hcb_eq]

/-- **Existence of `wt(t) = w(t)/t³` and `xi(t) = t² x(t) = wt(t)⁻¹`** over any `CommRing R`,
satisfying `wt = 1 + A t⁴ wt² + B t⁶ wt³` and `xi² = xi³ + A t⁴ xi + B t⁶` identically in `R⟦X⟧`. -/
noncomputable def formalGroupWt (A B : R) : R⟦X⟧ := mk fun k => coeff (k + 3) (formalGroupW A B)

noncomputable def formalGroupXi (A B : R) : R⟦X⟧ := invOfUnit (formalGroupWt A B) 1

theorem formalGroupWt_spec (A B : R) :
    formalGroupW A B = X ^ 3 * formalGroupWt A B ∧
    coeff 0 (formalGroupWt A B) = 1 ∧
    formalGroupWt A B = 1 + C A * X ^ 4 * (formalGroupWt A B) ^ 2 +
      C B * X ^ 6 * (formalGroupWt A B) ^ 3 := by
  have ⟨h0, h1, h2, heq⟩ := formalGroupW_eq A B
  have hfac : formalGroupW A B = X ^ 3 * formalGroupWt A B :=
    coeff_shift_mk _ 3 fun k hk => by
      interval_cases k
      · exact h0
      · exact h1
      · exact h2
  have hwt_eq : formalGroupWt A B = 1 + C A * X ^ 4 * (formalGroupWt A B) ^ 2 +
      C B * X ^ 6 * (formalGroupWt A B) ^ 3 := by
    have hmul : X ^ 3 * formalGroupWt A B =
        X ^ 3 * (1 + C A * X ^ 4 * (formalGroupWt A B) ^ 2 +
          C B * X ^ 6 * (formalGroupWt A B) ^ 3) := by
      calc X ^ 3 * formalGroupWt A B = formalGroupW A B := hfac.symm
        _ = X ^ 3 + C A * X * (X ^ 3 * formalGroupWt A B) ^ 2 +
              C B * (X ^ 3 * formalGroupWt A B) ^ 3 := by rwa [← hfac]
        _ = X ^ 3 * (1 + C A * X ^ 4 * (formalGroupWt A B) ^ 2 +
              C B * X ^ 6 * (formalGroupWt A B) ^ 3) := by ring
    ext k
    have hk := congrArg (coeff (k + 3)) hmul
    simpa [coeff_X_pow_mul'] using hk
  have hc0 : coeff 0 (formalGroupWt A B) = 1 := by
    have := congrArg (coeff 0) hwt_eq
    simpa [map_add, coeff_one, coeff_C_mul, coeff_X_pow_mul'] using this
  exact ⟨hfac, hc0, hwt_eq⟩

theorem formalGroupXi_spec (A B : R) :
    formalGroupWt A B * formalGroupXi A B = 1 ∧
    (formalGroupXi A B) ^ 2 = (formalGroupXi A B) ^ 3 +
      C A * X ^ 4 * formalGroupXi A B + C B * X ^ 6 ∧
    coeff 0 (formalGroupXi A B) = 1 ∧ coeff 1 (formalGroupXi A B) = 0 ∧
    coeff 2 (formalGroupXi A B) = 0 ∧ coeff 3 (formalGroupXi A B) = 0 ∧
    coeff 4 (formalGroupXi A B) = -A ∧ coeff 5 (formalGroupXi A B) = 0 ∧
    coeff 6 (formalGroupXi A B) = -B ∧ coeff 7 (formalGroupXi A B) = 0 := by
  have ⟨hfac, hwt0, hwt_eq⟩ := formalGroupWt_spec A B
  have hinv : formalGroupWt A B * formalGroupXi A B = 1 :=
    mul_invOfUnit _ 1 (by rw [← coeff_zero_eq_constantCoeff_apply, hwt0]; simp)
  have hcurve := formalGroup_curve_eq_of_wt A B _ _ hinv hwt_eq
  have hmod11 := formalGroup_w_unique_coeffs A B (formalGroupW A B)
    (formalGroupW_eq A B).1 (formalGroupW_eq A B).2.1 (formalGroupW_eq A B).2.2.1
    (fun k _ => congrArg (coeff k) (formalGroupW_eq A B).2.2.2)
  have hwc : ∀ k, coeff k (formalGroupWt A B) = coeff (k + 3) (formalGroupW A B) :=
    fun k => by simp [formalGroupWt]
  have hxi := formalGroup_xi_coeffs A B _ _ hinv
    (by rw [hwc]; exact hmod11.1) (by rw [hwc]; exact hmod11.2.1)
    (by rw [hwc]; exact hmod11.2.2.1) (by rw [hwc]; exact hmod11.2.2.2.1)
    (by rw [hwc]; exact hmod11.2.2.2.2.1) (by rw [hwc]; exact hmod11.2.2.2.2.2.1)
    (by rw [hwc]; exact hmod11.2.2.2.2.2.2.1) (by rw [hwc]; exact hmod11.2.2.2.2.2.2.2)
  exact ⟨hinv, hcurve, hxi⟩

/-- **Existence of the invariant differential `ω(t) ∈ R⟦X⟧`** whenever `2` is invertible in `R`
(e.g. `ℤ[1/6]`, `ZMod p` for `p ≥ 5`, `ℚ`, `ℝ`, `ℂ`). -/
noncomputable def formalGroupOmegaOfUnit (A B : R) (u2 : Rˣ) : R⟦X⟧ :=
  1 - C (↑u2⁻¹ : R) * (X * d⁄dX (formalGroupXi A B)) * formalGroupWt A B

theorem formalGroupOmega_spec (A B : R) (u2 : Rˣ) (hu2 : (u2 : R) = 2) :
    let ω := formalGroupOmegaOfUnit A B u2
    (-(2 : R⟦X⟧) * formalGroupXi A B * ω = -(2 : R⟦X⟧) * formalGroupXi A B +
      X * d⁄dX (formalGroupXi A B)) ∧
    coeff 0 ω = 1 ∧ coeff 1 ω = 0 ∧ coeff 2 ω = 0 ∧ coeff 3 ω = 0 ∧
    coeff 4 ω = 2 * A ∧ coeff 5 ω = 0 ∧ coeff 6 ω = 3 * B ∧ coeff 7 ω = 0 := by
  intro ω
  have hxi := formalGroupXi_spec A B
  have hinv : formalGroupXi A B * formalGroupWt A B = 1 := by rw [mul_comm]; exact hxi.1
  have h2inv : (2 : R⟦X⟧) * C (↑u2⁻¹ : R) = 1 := by
    have : (2 : R⟦X⟧) = C (2 : R) := by simpa using (map_ofNat C 2).symm
    rw [this, ← map_mul, ← hu2, Units.mul_inv, map_one]
  have heq : -(2 : R⟦X⟧) * formalGroupXi A B * ω =
      -(2 : R⟦X⟧) * formalGroupXi A B + X * d⁄dX (formalGroupXi A B) := by
    dsimp [ω, formalGroupOmegaOfUnit]
    calc -(2 : R⟦X⟧) * formalGroupXi A B *
          (1 - C (↑u2⁻¹ : R) * (X * d⁄dX (formalGroupXi A B)) * formalGroupWt A B)
        = -(2 : R⟦X⟧) * formalGroupXi A B +
          ((2 : R⟦X⟧) * C (↑u2⁻¹ : R)) * (formalGroupXi A B * formalGroupWt A B) *
            (X * d⁄dX (formalGroupXi A B)) := by ring
      _ = -(2 : R⟦X⟧) * formalGroupXi A B + X * d⁄dX (formalGroupXi A B) := by
          rw [h2inv, hinv, one_mul, one_mul]
  have h2u : IsUnit (2 : R) := hu2 ▸ u2.isUnit
  have hcoeffs := formalGroup_omega_coeffs A B h2u (formalGroupXi A B) ω
    hxi.2.2.1 hxi.2.2.2.1 hxi.2.2.2.2.1 hxi.2.2.2.2.2.1
    hxi.2.2.2.2.2.2.1 hxi.2.2.2.2.2.2.2.1 hxi.2.2.2.2.2.2.2.2.1 hxi.2.2.2.2.2.2.2.2.2
    (fun k _ => congrArg (coeff k) heq)
  exact ⟨heq, hcoeffs⟩

end FormalGroup

/-! ## Section 2: Unconditional Existence of `z(t)`, `℘(z) = z⁻² u(z)`, `σ_W(z) = z s(z)`,
and `t / σ_W(z(t)) ≡ 1 - (5/12) A t⁴ (mod t⁵)` Over Any `ℚ`-Algebra `K` -/

section RatAlgebra

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- **Unconditional formal logarithm `z(t) ∈ K⟦X⟧`** over any `ℚ`-algebra `K`. -/
noncomputable def formalGroupLog (A B : K) : K⟦X⟧ :=
  formalIntegral (formalGroupOmegaOfUnit A B (isUnit_natCast_of_rat (K := K) (by norm_num : (2 : ℕ) ≠ 0)).unit)

/-- `z(t) / t ∈ K⟦X⟧` with constant term `1`. -/
noncomputable def formalGroupLogDivT (A B : K) : K⟦X⟧ :=
  mk fun k => coeff (k + 1) (formalGroupLog A B)

theorem formalGroupLog_spec (A B : K) :
    let z := formalGroupLog A B
    let zt := formalGroupLogDivT A B
    z = X * zt ∧
    coeff 0 z = 0 ∧ coeff 1 z = 1 ∧ coeff 2 z = 0 ∧ coeff 3 z = 0 ∧ coeff 4 z = 0 ∧
    coeff 5 z = algebraMap ℚ K (2 / 5) * A ∧ coeff 6 z = 0 ∧
    coeff 7 z = algebraMap ℚ K (3 / 7) * B ∧ coeff 8 z = 0 ∧
    coeff 0 zt = 1 ∧ coeff 1 zt = 0 ∧ coeff 2 zt = 0 ∧ coeff 3 zt = 0 ∧
    coeff 4 zt = algebraMap ℚ K (2 / 5) * A := by
  intro z zt
  set u2 : Kˣ := (isUnit_natCast_of_rat (K := K) (by norm_num : (2 : ℕ) ≠ 0)).unit
  have hu2 : (u2 : K) = 2 := by simp [u2]
  have ⟨_, ho0, ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩ := formalGroupOmega_spec A B u2 hu2
  have hdz : ∀ k < 8, coeff k (d⁄dX z) = coeff k (formalGroupOmegaOfUnit A B u2) := fun k _ => by
    simp [z, formalGroupLog, u2]
  have hlog := formalGroup_log_rat A B _ z (by simp [z, formalGroupLog])
    ho0 ho1 ho2 ho3 ho4 ho5 ho6 ho7 hdz
  have hfac : z = X * zt := by
    simpa [pow_one, zt, formalGroupLogDivT] using coeff_shift_mk z 1 (fun k hk => by
      have : k = 0 := by omega
      subst this; exact hlog.1)
  refine ⟨hfac, hlog.1, hlog.2.1, hlog.2.2.1, hlog.2.2.2.1, hlog.2.2.2.2.1,
    hlog.2.2.2.2.2.1, hlog.2.2.2.2.2.2.1, hlog.2.2.2.2.2.2.2.1, hlog.2.2.2.2.2.2.2.2,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [zt, formalGroupLogDivT, coeff_mk]; exact hlog.2.1
  · simp only [zt, formalGroupLogDivT, coeff_mk]; exact hlog.2.2.1
  · simp only [zt, formalGroupLogDivT, coeff_mk]; exact hlog.2.2.2.1
  · simp only [zt, formalGroupLogDivT, coeff_mk]; exact hlog.2.2.2.2.1
  · simp only [zt, formalGroupLogDivT, coeff_mk]; exact hlog.2.2.2.2.2.1

/-- Recursive coefficients of `u(z) = z² ℘(z)` solving `z² u'' - 4 z u' + 6 u = 6 u² + 2 A z⁴`
with free parameter `c₆ = -B/7`. -/
private noncomputable def wpUCoeff (A B : K) : ℕ → K
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => algebraMap ℚ K (-1 / 5) * A
  | 5 => 0
  | 6 => algebraMap ℚ K (-1 / 7) * B
  | k + 7 =>
    algebraMap ℚ K (6 / (((k + 7 : ℚ) - 6) * ((k + 7 : ℚ) + 1))) *
      ∑ i : Fin (k + 6), wpUCoeff A B (i.val + 1) * wpUCoeff A B (k + 6 - i.val)
termination_by n => n
decreasing_by
  · omega
  · omega

/-- Unconditional normalized Weierstrass `℘`-series `u(z) = z² ℘(z) ∈ K⟦X⟧`. -/
noncomputable def weierstrassWpU (A B : K) : K⟦X⟧ := mk (wpUCoeff A B)

private lemma weierstrassWpU_second_ode (A B : K) :
    let u := weierstrassWpU A B
    X ^ 2 * d⁄dX (d⁄dX u) - 4 * X * d⁄dX u + 6 * u = 6 * u ^ 2 + 2 * C A * X ^ 4 := by
  intro u
  have hc_lhs : ∀ n, coeff n (X ^ 2 * d⁄dX (d⁄dX u) - 4 * X * d⁄dX u + 6 * u) =
      ((n : K) ^ 2 - 5 * (n : K) + 6) * coeff n u := by
    intro n
    rw [map_add, map_sub, coeff_X_sq_mul_deriv2,
      show (4 : K⟦X⟧) * X * d⁄dX u = C (4 : K) * (X * d⁄dX u) by simp [map_ofNat, mul_assoc],
      coeff_C_mul, coeff_X_mul_deriv,
      show (6 : K⟦X⟧) * u = C (6 : K) * u by simp [map_ofNat], coeff_C_mul]
    ring
  have hc_rhs : ∀ n, coeff n (6 * u ^ 2 + 2 * C A * X ^ 4) =
      6 * (∑ i ∈ Finset.range (n + 1), coeff i u * coeff (n - i) u) +
      if n = 4 then 2 * A else 0 := by
    intro n
    rw [map_add, show (6 : K⟦X⟧) * u ^ 2 = C (6 : K) * (u * u) by simp [map_ofNat, pow_two],
      coeff_C_mul, coeff_mul_eq_sum_range',
      show (2 : K⟦X⟧) * C A * X ^ 4 = C (2 * A) * X ^ 4 by simp [map_mul, map_ofNat],
      coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp
  have hu0 : coeff 0 u = 1 := by simp [u, weierstrassWpU, wpUCoeff]
  have hu1 : coeff 1 u = 0 := by simp [u, weierstrassWpU, wpUCoeff]
  have hu2 : coeff 2 u = 0 := by simp [u, weierstrassWpU, wpUCoeff]
  have hu3 : coeff 3 u = 0 := by simp [u, weierstrassWpU, wpUCoeff]
  have hu4 : coeff 4 u = algebraMap ℚ K (-1 / 5) * A := by simp [u, weierstrassWpU, wpUCoeff]
  have hu5 : coeff 5 u = 0 := by simp [u, weierstrassWpU, wpUCoeff]
  have hu6 : coeff 6 u = algebraMap ℚ K (-1 / 7) * B := by simp [u, weierstrassWpU, wpUCoeff]
  ext n
  rw [hc_lhs n, hc_rhs n]
  match n with
  | 0 => simp [hu0]
  | 1 => simp [Finset.sum_range_succ, hu0, hu1]
  | 2 => simp [Finset.sum_range_succ, hu0, hu1, hu2]
  | 3 => simp [Finset.sum_range_succ, hu0, hu1, hu2, hu3]
  | 4 =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte,
      hu0, hu1, hu2, hu3, hu4, Nat.reduceSub, mul_zero, zero_mul, add_zero, zero_add,
      one_mul, mul_one]
    have h10 : algebraMap ℚ K (-1 / 5) * (-10) = 2 := by
      have hq := congrArg (algebraMap ℚ K) (by norm_num : (-1 / 5 : ℚ) * (-10) = 2)
      simp only [map_mul, map_neg, map_ofNat] at hq; exact hq
    have h12 : algebraMap ℚ K (-1 / 5) * 2 = algebraMap ℚ K (-1 / 5) * 12 + 2 := by
      linear_combination h10
    have h4 : (((4 : ℕ) : K) ^ 2 - 5 * ((4 : ℕ) : K) + 6) = 2 := by norm_num
    rw [h4]
    linear_combination A * h12
  | 5 => simp [Finset.sum_range_succ, hu0, hu1, hu2, hu3, hu4, hu5]
  | 6 =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte,
      hu0, hu1, hu2, hu3, hu4, hu5, hu6, Nat.reduceSub, mul_zero, zero_mul, add_zero, zero_add,
      one_mul, mul_one, show (6 : ℕ) ≠ 4 by decide]
    norm_num; ring
  | k + 7 =>
    simp only [show k + 7 ≠ 4 by omega, ↓reduceIte, add_zero]
    have hsplit :
        ∑ i ∈ Finset.range (k + 8), coeff i u * coeff (k + 7 - i) u =
        2 * coeff (k + 7) u +
          ∑ i : Fin (k + 6), wpUCoeff A B (i.val + 1) * wpUCoeff A B (k + 6 - i.val) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', hu0]
      simp only [Nat.sub_self, Nat.sub_zero, one_mul, mul_one,
        show ∀ i : ℕ, k + 7 - (i + 1) = k + 6 - i by intro i; omega]
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [u, weierstrassWpU, coeff_mk]
      have h0' : wpUCoeff A B 0 = 1 := by rw [wpUCoeff]
      rw [h0', mul_one]; ring
    rw [hsplit]
    have hrec : coeff (k + 7) u =
        algebraMap ℚ K (6 / (((k + 7 : ℚ) - 6) * ((k + 7 : ℚ) + 1))) *
          ∑ i : Fin (k + 6), wpUCoeff A B (i.val + 1) * wpUCoeff A B (k + 6 - i.val) := by
      simp [u, weierstrassWpU, wpUCoeff]
    set S : K := ∑ i : Fin (k + 6), wpUCoeff A B (i.val + 1) * wpUCoeff A B (k + 6 - i.val)
    have hfac : (((k + 7 : ℕ) : K) ^ 2 - 5 * ((k + 7 : ℕ) : K) + 6 - 12) =
        (((k + 7 : ℕ) : K) - 6) * (((k + 7 : ℕ) : K) + 1) := by ring
    have hden_q : (((k + 7 : ℚ) - 6) * ((k + 7 : ℚ) + 1)) ≠ 0 := by
      have h1 : (0 : ℚ) < (k : ℚ) + 7 - 6 := by linarith [Nat.cast_nonneg (α := ℚ) k]
      have h2 : (0 : ℚ) < (k : ℚ) + 7 + 1 := by linarith [Nat.cast_nonneg (α := ℚ) k]
      exact mul_ne_zero h1.ne' h2.ne'
    have hcancel :
        ((((k + 7 : ℕ) : K) - 6) * (((k + 7 : ℕ) : K) + 1)) *
          algebraMap ℚ K (6 / (((k + 7 : ℚ) - 6) * ((k + 7 : ℚ) + 1))) = 6 := by
      have hcast : ((((k + 7 : ℕ) : K) - 6) * (((k + 7 : ℕ) : K) + 1)) =
          algebraMap ℚ K (((k + 7 : ℚ) - 6) * ((k + 7 : ℚ) + 1)) := by
        simp only [map_mul, map_sub, map_add, map_natCast, map_one, map_ofNat]
        push_cast; rfl
      rw [hcast, ← map_mul]
      have hq : (((k + 7 : ℚ) - 6) * ((k + 7 : ℚ) + 1)) *
          (6 / (((k + 7 : ℚ) - 6) * ((k + 7 : ℚ) + 1))) = 6 := mul_div_cancel₀ 6 hden_q
      rw [hq, map_ofNat]
    calc (((k + 7 : ℕ) : K) ^ 2 - 5 * ((k + 7 : ℕ) : K) + 6) * coeff (k + 7) u
        = ((((k + 7 : ℕ) : K) - 6) * (((k + 7 : ℕ) : K) + 1)) * coeff (k + 7) u +
            12 * coeff (k + 7) u := by linear_combination coeff (k + 7) u * hfac
      _ = 6 * S + 12 * coeff (k + 7) u := by
            rw [hrec, ← mul_assoc, hcancel]
      _ = 6 * (2 * coeff (k + 7) u + S) := by ring

/-- **Unconditional existence of `u(z) = z² ℘(z)` solving the FULL Weierstrass ODE**
`(-2 u + z u')² = 4 u³ + 4 A z⁴ u + 4 B z⁶` identically in `K⟦X⟧` (all degrees `n : ℕ`). -/
theorem weierstrassWpU_spec (A B : K) :
    let u := weierstrassWpU A B
    (-2 * u + X * d⁄dX u) ^ 2 = 4 * u ^ 3 + 4 * C A * X ^ 4 * u + 4 * C B * X ^ 6 ∧
    coeff 0 u = 1 ∧ coeff 1 u = 0 ∧ coeff 2 u = 0 ∧ coeff 3 u = 0 ∧
    coeff 4 u = algebraMap ℚ K (-1 / 5) * A ∧ coeff 5 u = 0 ∧
    coeff 6 u = algebraMap ℚ K (-1 / 7) * B ∧ coeff 7 u = 0 := by
  intro u
  set v : K⟦X⟧ := -2 * u + X * d⁄dX u
  set F : K⟦X⟧ := v ^ 2 - (4 * u ^ 3 + 4 * C A * X ^ 4 * u + 4 * C B * X ^ 6)
  have h2nd : X ^ 2 * d⁄dX (d⁄dX u) - 4 * X * d⁄dX u + 6 * u = 6 * u ^ 2 + 2 * C A * X ^ 4 :=
    weierstrassWpU_second_ode A B
  have hd_X : d⁄dX (X : K⟦X⟧) = 1 := by simp
  have hd_C : ∀ c : K, d⁄dX (C c : K⟦X⟧) = 0 := fun c => by simp
  have hd_pow : ∀ (f : K⟦X⟧) (m : ℕ), d⁄dX (f ^ m) = (m : K⟦X⟧) * f ^ (m - 1) * d⁄dX f := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, ih]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, smul_eq_mul, Nat.cast_succ, pow_succ]
        ring
  have hd_v : d⁄dX v = -d⁄dX u + X * d⁄dX (d⁄dX u) := by
    dsimp [v]
    rw [map_add, show (-2 : K⟦X⟧) * u = C (-2 : K) * u by simp [map_neg, map_ofNat]]
    have h1 : d⁄dX (C (-2 : K) * u) = C (-2 : K) * d⁄dX u := by
      rw [Derivation.leibniz, hd_C, smul_zero, add_zero, smul_eq_mul]
    have h2 : d⁄dX (X * d⁄dX u) = X * d⁄dX (d⁄dX u) + d⁄dX u := by
      rw [Derivation.leibniz, hd_X, smul_eq_mul, smul_eq_mul, mul_one]
    rw [h1, h2, show C (-2 : K) = -(2 : K⟦X⟧) by simp [map_neg, map_ofNat]]
    ring
  have hXF : X * d⁄dX F = 6 * F := by
    have h1 : X * d⁄dX (v ^ 2) = 6 * v ^ 2 + v * (12 * u ^ 2 + 4 * C A * X ^ 4) := by
      rw [hd_pow v 2]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, hd_v]
      have hsub : X * (-d⁄dX u + X * d⁄dX (d⁄dX u)) = 3 * v + (6 * u ^ 2 + 2 * C A * X ^ 4) := by
        dsimp [v]; linear_combination h2nd
      calc X * (2 * v * (-d⁄dX u + X * d⁄dX (d⁄dX u)))
          = 2 * v * (X * (-d⁄dX u + X * d⁄dX (d⁄dX u))) := by ring
        _ = 2 * v * (3 * v + (6 * u ^ 2 + 2 * C A * X ^ 4)) := by rw [hsub]
        _ = 6 * v ^ 2 + v * (12 * u ^ 2 + 4 * C A * X ^ 4) := by ring
    have h2 : X * d⁄dX (4 * u ^ 3 + 4 * C A * X ^ 4 * u + 4 * C B * X ^ 6) =
        6 * (4 * u ^ 3 + 4 * C A * X ^ 4 * u + 4 * C B * X ^ 6) +
        v * (12 * u ^ 2 + 4 * C A * X ^ 4) := by
      simp only [map_add, Derivation.leibniz, smul_eq_mul, hd_pow, hd_X, hd_C,
        show d⁄dX (4 : K⟦X⟧) = 0 from by
          simpa [map_ofNat] using hd_C (4 : K)]
      dsimp [v]; norm_num; ring
    dsimp [F]
    rw [map_sub, mul_sub, h1, h2]; ring
  have hu0 : coeff 0 u = 1 := by simp [u, weierstrassWpU, wpUCoeff]
  have hu1 : coeff 1 u = 0 := by simp [u, weierstrassWpU, wpUCoeff]
  have hu2 : coeff 2 u = 0 := by simp [u, weierstrassWpU, wpUCoeff]
  have hu3 : coeff 3 u = 0 := by simp [u, weierstrassWpU, wpUCoeff]
  have hu4 : coeff 4 u = algebraMap ℚ K (-1 / 5) * A := by simp [u, weierstrassWpU, wpUCoeff]
  have hu5 : coeff 5 u = 0 := by simp [u, weierstrassWpU, wpUCoeff]
  have hu6 : coeff 6 u = algebraMap ℚ K (-1 / 7) * B := by simp [u, weierstrassWpU, wpUCoeff]
  have hF6 : coeff 6 F = 0 := by
    have hv_c : ∀ k, coeff k v = ((k : K) - 2) * coeff k u := by
      intro k; dsimp [v]
      rw [map_add, show (-2 : K⟦X⟧) * u = C (-2 : K) * u by simp [map_neg, map_ofNat],
        coeff_C_mul, coeff_X_mul_deriv]; ring
    dsimp [F]
    rw [map_sub, map_add, map_add, pow_two, show (4 : K⟦X⟧) * u ^ 3 = C (4 : K) * (u * (u * u)) by
        simp [map_ofNat]; ring,
      show (4 : K⟦X⟧) * C A * X ^ 4 * u = C (4 * A) * (X ^ 4 * u) by
        simp [map_mul, map_ofNat, mul_assoc],
      show (4 : K⟦X⟧) * C B * X ^ 6 = C (4 * B) * X ^ 6 by
        simp [map_mul, map_ofNat, mul_assoc]]
    simp only [coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_C, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceSub, coeff_mul_eq_sum_range', Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, hv_c, hu0, hu1, hu2, hu3, hu5, hu6,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    have h28 : algebraMap ℚ K (1 / 7) * 28 = 4 := by
      have hq := congrArg (algebraMap ℚ K) (by norm_num : (1 / 7 : ℚ) * 28 = 4)
      simp only [map_mul, map_ofNat] at hq; exact hq
    have h28n : algebraMap ℚ K (-1 / 7) = -algebraMap ℚ K (1 / 7) := by
      rw [show (-1 / 7 : ℚ) = -(1 / 7 : ℚ) by norm_num, map_neg]
    rw [h28n]
    norm_num
    linear_combination B * h28
  have hF0 : F = 0 := by
    ext k
    by_cases hk : k = 6
    · subst hk; exact hF6
    · have h := congrArg (coeff k) hXF
      rw [coeff_X_mul_deriv, show (6 : K⟦X⟧) * F = C (6 : K) * F by simp [map_ofNat],
        coeff_C_mul] at h
      have hsub : ((k : K) - 6) * coeff k F = 0 := by linear_combination h
      have hunit : IsUnit ((k : K) - 6) := by
        have hq : IsUnit ((k : ℚ) - 6) := isUnit_iff_ne_zero.mpr (by
          intro h0; exact hk (by exact_mod_cast (sub_eq_zero.mp h0)))
        simpa [map_sub, map_natCast, map_ofNat] using hq.map (algebraMap ℚ K)
      exact eq_of_isUnit_mul_eq_zero' hunit hsub
  have hu7 : coeff 7 u = 0 := by
    have h := weierstrass_wp_laurent_coeffs A B u hu0 hu1 hu2 hu3
      (fun k _ => congrArg (coeff k) (sub_eq_zero.mp hF0))
    exact h.2.2.2
  exact ⟨sub_eq_zero.mp hF0, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7⟩

/-- Regular part `g(z) = (1 - u(z)) / z²` of `-(σ_W'/σ_W)'`. -/
noncomputable def weierstrassZetaDeriv (A B : K) : K⟦X⟧ :=
  mk fun k => -coeff (k + 2) (weierstrassWpU A B)

/-- Regular part `ζ_reg(z) = ∫ (1 - u(z)) / z² dz` of `σ_W'(z) / σ_W(z) = 1/z + ζ_reg(z)`. -/
noncomputable def weierstrassZetaReg (A B : K) : K⟦X⟧ :=
  formalIntegral (weierstrassZetaDeriv A B)

private noncomputable def sigmaSCoeff (A B : K) : ℕ → K
  | 0 => 1
  | n + 1 =>
    algebraMap ℚ K (1 / ((n : ℚ) + 1)) *
      ∑ i : Fin (n + 1), sigmaSCoeff A B i.val * coeff (n - i.val) (weierstrassZetaReg A B)
termination_by n => n
decreasing_by exact i.isLt

/-- Unconditional normalized Weierstrass `σ`-series `s(z) = σ_W(z) / z ∈ K⟦X⟧`. -/
noncomputable def weierstrassSigmaS (A B : K) : K⟦X⟧ := mk (sigmaSCoeff A B)

theorem weierstrassSigmaS_spec (A B : K) :
    let u := weierstrassWpU A B
    let s := weierstrassSigmaS A B
    X ^ 2 * (s * d⁄dX (d⁄dX s) - (d⁄dX s) ^ 2) = (1 - u) * s ^ 2 ∧
    coeff 0 s = 1 ∧ coeff 1 s = 0 ∧ coeff 2 s = 0 ∧ coeff 3 s = 0 ∧
    coeff 4 s = algebraMap ℚ K (1 / 60) * A ∧ coeff 5 s = 0 ∧
    coeff 6 s = algebraMap ℚ K (1 / 210) * B ∧ coeff 7 s = 0 := by
  intro u s
  have hu := weierstrassWpU_spec A B
  set g := weierstrassZetaDeriv A B
  set ζ := weierstrassZetaReg A B
  have hg_eq : X ^ 2 * g = 1 - u := by
    have hshift := coeff_shift_mk (1 - u) 2 (fun k hk => by
      interval_cases k
      · rw [map_sub, coeff_zero_eq_constantCoeff_apply, map_one, hu.2.1, sub_self]
      · rw [map_sub, coeff_one, ite_eq_right (by decide), hu.2.2.1, sub_zero])
    rw [hshift]
    congr 1; ext k
    simp only [g, weierstrassZetaDeriv, coeff_mk]
    rw [map_sub, coeff_one, ite_eq_right (by omega), zero_sub]
  have hs0 : coeff 0 s = 1 := by simp [s, weierstrassSigmaS, sigmaSCoeff]
  have hs_deriv : d⁄dX s = s * ζ := by
    ext n
    rw [coeff_derivative, coeff_mul_eq_sum_range', ← Fin.sum_univ_eq_sum_range]
    have hrec : coeff (n + 1) s =
        algebraMap ℚ K (1 / ((n : ℚ) + 1)) *
          ∑ i : Fin (n + 1), sigmaSCoeff A B i.val * coeff (n - i.val) ζ := by
      simp [s, weierstrassSigmaS, sigmaSCoeff, ζ]
    have hinv := algebraMap_inv_mul_nat (K := K) (n := n + 1) (Nat.succ_ne_zero n)
    push_cast at hinv
    rw [hrec]
    calc algebraMap ℚ K (1 / ((n : ℚ) + 1)) *
          (∑ i : Fin (n + 1), sigmaSCoeff A B i.val * coeff (n - i.val) ζ) * ((n : K) + 1)
        = (algebraMap ℚ K (1 / ((n : ℚ) + 1)) * ((n : K) + 1)) *
          (∑ i : Fin (n + 1), sigmaSCoeff A B i.val * coeff (n - i.val) ζ) := by ring
      _ = ∑ i : Fin (n + 1), coeff i.val s * coeff (n - i.val) ζ := by
            rw [hinv, one_mul]; simp [s, weierstrassSigmaS]
  have hode : X ^ 2 * (s * d⁄dX (d⁄dX s) - (d⁄dX s) ^ 2) = (1 - u) * s ^ 2 := by
    have hs2 : d⁄dX (d⁄dX s) = (s * ζ) * ζ + s * g := by
      rw [hs_deriv, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hs_deriv]
      simp [ζ, weierstrassZetaReg]; ring
    rw [hs2, hs_deriv]
    calc X ^ 2 * (s * (s * ζ * ζ + s * g) - (s * ζ) ^ 2)
        = (X ^ 2 * g) * s ^ 2 := by ring
      _ = (1 - u) * s ^ 2 := by rw [hg_eq]
  have hζ0 : coeff 0 ζ = 0 := by simp [ζ, weierstrassZetaReg]
  have hs1 : coeff 1 s = 0 := by
    have h := congrArg (coeff 0) hs_deriv
    rw [coeff_derivative, coeff_mul_eq_sum_range', Finset.sum_range_one, hζ0, mul_zero] at h
    simpa using h
  have hsc := weierstrass_sigma_coeffs A B u s
    hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2.1
    hu.2.2.2.2.2.2.1 hu.2.2.2.2.2.2.2.1 hu.2.2.2.2.2.2.2.2
    hs0 hs1 (fun k _ => congrArg (coeff k) hode)
  exact ⟨hode, hs0, hs1, hsc⟩

/-- Composed ratio `t / σ_W(z(t)) ∈ K⟦X⟧` constructed unconditionally from `A, B : K`. -/
noncomputable def tOverSigmaWeier (A B : K) : K⟦X⟧ :=
  invOfUnit (formalGroupLogDivT A B * (weierstrassSigmaS A B).subst (formalGroupLog A B)) 1

/-- **Unconditional `t / σ_W(z(t)) ≡ 1 - (5/12) A t⁴ (mod t⁵)`** over any `ℚ`-algebra `K`
(zero power-series existence hypotheses!). -/
theorem tOverSigmaWeier_spec (A B : K) :
    let r := tOverSigmaWeier A B
    (formalGroupLogDivT A B * (weierstrassSigmaS A B).subst (formalGroupLog A B)) * r = 1 ∧
    coeff 0 r = 1 ∧ coeff 1 r = 0 ∧ coeff 2 r = 0 ∧ coeff 3 r = 0 ∧
    coeff 4 r = algebraMap ℚ K (-5 / 12) * A ∧
    (12 : K) * coeff 4 r = -5 * A := by
  intro r
  set z := formalGroupLog A B
  set zt := formalGroupLogDivT A B
  set s := weierstrassSigmaS A B
  have hlog := formalGroupLog_spec A B
  have hs := weierstrassSigmaS_spec A B
  have hsubst : PowerSeries.HasSubst z := by
    rw [PowerSeries.hasSubst_iff]
    refine MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun _ => ?_
    change IsNilpotent (constantCoeff z)
    rw [← coeff_zero_eq_constantCoeff_apply, hlog.2.1]
    exact IsNilpotent.zero
  have hcoeff_z_pow : ∀ d e : ℕ, e < d → coeff e (z ^ d) = 0 := by
    intro d
    induction d with
    | zero => intro e he; omega
    | succ d ih =>
      intro e he
      have hz_eq : z = X * zt := hlog.1
      have hmul : z ^ (d + 1) = X * (z ^ d * zt) := by
        rw [pow_succ, hz_eq]; ring
      rw [hmul, coeff_X_mul_eq]
      split_ifs with he0
      · rfl
      · rw [coeff_mul_eq_sum_range']
        refine Finset.sum_eq_zero fun i hi => ?_
        have : i < d := by simp only [Finset.mem_range] at hi; omega
        rw [ih i this, zero_mul]
  have hcoeff_sz : ∀ e < 5, coeff e (s.subst z) = coeff e s := by
    intro e he
    rw [PowerSeries.coeff_subst' hsubst s e]
    have hfin : (fun d : ℕ => coeff d s • coeff e (z ^ d)).support ⊆ Finset.range 5 := by
      intro d hd
      rw [Function.mem_support] at hd
      by_contra hnot
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
      exact hd (by rw [hcoeff_z_pow d e (by omega), smul_zero])
    rw [finsum_eq_sum_of_support_subset _ hfin]
    have hz0 := hlog.2.2.2.2.2.2.2.2.2.2.1
    have hz1 := hlog.2.2.2.2.2.2.2.2.2.2.2.1
    have hz2 := hlog.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hz3 := hlog.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hzt_sub : ∀ k, k < 4 → coeff k zt = if k = 0 then 1 else 0 := fun k hk => by
      interval_cases k
      · simpa using hz0
      · simpa using hz1
      · simpa using hz2
      · simpa using hz3
    have hpow_sub : ∀ p k, k < 4 → coeff k (zt ^ p) = if k = 0 then 1 else 0 := by
      intro p
      induction p with
      | zero => intro k _; simp [coeff_one]
      | succ p ihp =>
        intro k hk
        rw [pow_succ, coeff_mul_eq_sum_range']
        by_cases hk0 : k = 0
        · subst hk0; rw [Finset.sum_range_one, Nat.sub_self, ihp 0 (by norm_num), hz0, mul_one]
        · simp only [hk0, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i < 4 := by simp only [Finset.mem_range] at hi; omega
          rw [ihp i hi', hzt_sub (k - i) (by omega)]
          by_cases hi0 : i = 0
          · subst hi0; simp [hk0]
          · simp [hi0]
    have hcz : ∀ d : ℕ, d < 5 → coeff e (z ^ d) = if d = e then 1 else 0 := by
      intro d hd
      by_cases hd0 : d = 0
      · subst hd0; simp [coeff_one, eq_comm]
      · rw [show z = X * zt from hlog.1, mul_pow, coeff_X_pow_mul']
        split_ifs with hle hde hde
        · subst hde; rw [Nat.sub_self, hpow_sub d 0 (by norm_num)]; simp
        · rw [hpow_sub d (e - d) (by omega)]; simp [show e - d ≠ 0 by omega]
        · omega
        · rfl
    rw [Finset.sum_eq_single e]
    · rw [hcz e he]; simp
    · intro d hd hne
      rw [hcz d (Finset.mem_range.mp hd), ite_eq_right hne]; simp
    · intro hnot; exact absurd (Finset.mem_range.mpr he) hnot
  have hsz0 : coeff 0 (s.subst z) = 1 := by rw [hcoeff_sz 0 (by norm_num), hs.2.1]
  have hsz1 : coeff 1 (s.subst z) = 0 := by rw [hcoeff_sz 1 (by norm_num), hs.2.2.1]
  have hsz2 : coeff 2 (s.subst z) = 0 := by rw [hcoeff_sz 2 (by norm_num), hs.2.2.2.1]
  have hsz3 : coeff 3 (s.subst z) = 0 := by rw [hcoeff_sz 3 (by norm_num), hs.2.2.2.2.1]
  have hsz4 : coeff 4 (s.subst z) = algebraMap ℚ K (1 / 60) * A := by
    rw [hcoeff_sz 4 (by norm_num), hs.2.2.2.2.2.1]
  have hp0 : coeff 0 (zt * s.subst z) = 1 := by
    rw [coeff_mul_eq_sum_range', Finset.sum_range_one, Nat.sub_self,
      hlog.2.2.2.2.2.2.2.2.2.2.1, hsz0, mul_one]
  have hinv : (zt * s.subst z) * r = 1 :=
    mul_invOfUnit _ 1 (by rw [← coeff_zero_eq_constantCoeff_apply, hp0]; simp)
  have ht := t_over_sigma_weier_mod_t5 A zt (s.subst z) r
    hlog.2.2.2.2.2.2.2.2.2.2.1 hlog.2.2.2.2.2.2.2.2.2.2.2.1
    hlog.2.2.2.2.2.2.2.2.2.2.2.2.1 hlog.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hlog.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hsz0 hsz1 hsz2 hsz3 hsz4
    (fun k _ => congrArg (coeff k) hinv)
  have h12 : (12 : K) * coeff 4 r = -5 * A := by
    rw [ht.2.2.2.2]
    have hq := congrArg (algebraMap ℚ K) (by norm_num : (12 : ℚ) * (-5 / 12) = -5)
    simp only [map_mul, map_neg, map_ofNat] at hq
    linear_combination A * hq
  exact ⟨hinv, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2, h12⟩

end RatAlgebra

end VeluHalf2.FormalGroupExistence
