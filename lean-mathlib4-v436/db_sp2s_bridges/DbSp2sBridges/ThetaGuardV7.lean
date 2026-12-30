import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tightened `P_guard^D` bounds (`v7`, Lean 4.36.0 + Mathlib4)

`P_guard^D(s) = Real.logb 2 D - Real.logb 2 (s^5 * Real.logb 2 (2*s))`.

Kernel-certifies both:
1. The recovered `E_1`-based tightened schedule (`D = 213413500218410` at `s = 16`,
   `D = 5627098570487929` at `s = 40`): `< 26` bits and `< 24` bits.
   *Audit note:* uses `j = 0` budget `E_1` and violates `theta.tex` line 232 for `j ≥ 1`.
2. The **`E_J`-corrected valid schedule** (`D = 5653824325794138` at `s = 16`,
   `D = 163142711462462672` at `s = 40`, satisfying `theta.tex` line 232 at `j = J - 1`
   and line 244 scalar truncation): `< 31` bits and `< 28` bits!
-/

namespace DbSp2sBridges.ThetaGuardV7

lemma log_two_pos : (0 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma logb_two_two : Real.logb 2 (2 : ℝ) = 1 := by
  rw [Real.logb, div_self (ne_of_gt log_two_pos)]

lemma logb_two_pow_two (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow, logb_two_two]
  ring

lemma logb_two_diff_lt_of_lt_mul {D A c : ℝ} (hD : 0 < D) (hA : 0 < A)
    (h : D < A * (2 : ℝ) ^ c) :
    Real.logb 2 D - Real.logb 2 A < c := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne : (2 : ℝ) ≠ 1 := by norm_num
  have hpow : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos h2pos c
  have hAc : 0 < A * (2 : ℝ) ^ c := mul_pos hA hpow
  have hlogmul : Real.logb 2 (A * (2 : ℝ) ^ c) = Real.logb 2 A + c := by
    rw [Real.logb_mul (ne_of_gt hA) (ne_of_gt hpow), Real.logb_rpow h2pos h2ne]
  have hlt : Real.logb 2 D < Real.logb 2 (A * (2 : ℝ) ^ c) := by
    rw [Real.logb_lt_iff_lt_rpow h2 hD, Real.rpow_logb h2pos h2ne hAc]
    exact h
  linarith

lemma denom16_eq : (16 : ℝ) ^ 5 * Real.logb 2 (2 * 16) = 5242880 := by
  have h32 : (2 * 16 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
  rw [h32, logb_two_pow_two 5]
  norm_num

lemma logb_two_80_gt_six : (6 : ℝ) < Real.logb 2 (80 : ℝ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hnot : ¬ Real.logb 2 (80 : ℝ) ≤ 6 := by
    rw [Real.logb_le_iff_le_rpow h2 (by norm_num : (0 : ℝ) < 80)]
    norm_num [Real.rpow_natCast]
  exact lt_of_not_ge hnot

lemma denom40_lower : (614400000 : ℝ) ≤ (40 : ℝ) ^ 5 * Real.logb 2 (2 * 40) := by
  have h80 : (2 * 40 : ℝ) = 80 := by norm_num
  rw [h80]
  have h6 := logb_two_80_gt_six
  have hpos : (0 : ℝ) < (40 : ℝ) ^ 5 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left (le_of_lt h6) (le_of_lt hpos)
  norm_num at hmul ⊢
  exact hmul

/-- Recovered `E_1`-based schedule (`D = 213413500218410`, `s = 16`): `P_guard^D < 26`. -/
theorem Pguard_D_recovered_s16_lt_26 :
    Real.logb 2 (213413500218410 : ℝ)
      - Real.logb 2 ((16 : ℝ) ^ 5 * Real.logb 2 (2 * 16)) < 26 := by
  rw [denom16_eq]
  apply logb_two_diff_lt_of_lt_mul (by norm_num) (by norm_num)
  norm_num [Real.rpow_natCast]

/-- Recovered `E_1`-based schedule (`D = 5627098570487929`, `s = 40`): `P_guard^D < 24`. -/
theorem Pguard_D_recovered_s40_lt_24 :
    Real.logb 2 (5627098570487929 : ℝ)
      - Real.logb 2 ((40 : ℝ) ^ 5 * Real.logb 2 (2 * 40)) < 24 := by
  have hlow := denom40_lower
  have hA : (0 : ℝ) < (40 : ℝ) ^ 5 * Real.logb 2 (2 * 40) := by linarith
  apply logb_two_diff_lt_of_lt_mul (by norm_num) hA
  have hD : (5627098570487929 : ℝ) < (614400000 : ℝ) * (2 : ℝ) ^ (24 : ℝ) := by
    norm_num [Real.rpow_natCast]
  have hpowpos : 0 ≤ (2 : ℝ) ^ (24 : ℝ) := by norm_num [Real.rpow_natCast]
  have hmul := mul_le_mul_of_nonneg_right hlow hpowpos
  linarith

/-- `E_J`-corrected valid schedule (`D = 5653824325794138`, `s = 16`): `P_guard^D < 31`. -/
theorem Pguard_D_corrected_s16_lt_31 :
    Real.logb 2 (5653824325794138 : ℝ)
      - Real.logb 2 ((16 : ℝ) ^ 5 * Real.logb 2 (2 * 16)) < 31 := by
  rw [denom16_eq]
  apply logb_two_diff_lt_of_lt_mul (by norm_num) (by norm_num)
  norm_num [Real.rpow_natCast]

/-- `E_J`-corrected valid schedule (`D = 163142711462462672`, `s = 40`): `P_guard^D < 28`. -/
theorem Pguard_D_corrected_s40_lt_28 :
    Real.logb 2 (163142711462462672 : ℝ)
      - Real.logb 2 ((40 : ℝ) ^ 5 * Real.logb 2 (2 * 40)) < 28 := by
  have hlow := denom40_lower
  have hA : (0 : ℝ) < (40 : ℝ) ^ 5 * Real.logb 2 (2 * 40) := by linarith
  apply logb_two_diff_lt_of_lt_mul (by norm_num) hA
  have hD : (163142711462462672 : ℝ) < (614400000 : ℝ) * (2 : ℝ) ^ (28 : ℝ) := by
    norm_num [Real.rpow_natCast]
  have hpowpos : 0 ≤ (2 : ℝ) ^ (28 : ℝ) := by norm_num [Real.rpow_natCast]
  have hmul := mul_le_mul_of_nonneg_right hlow hpowpos
  linarith

end DbSp2sBridges.ThetaGuardV7
