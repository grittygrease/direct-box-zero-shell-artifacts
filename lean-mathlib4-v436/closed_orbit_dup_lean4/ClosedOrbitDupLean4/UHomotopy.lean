module
public import Mathlib

@[expose] public section

open Complex

namespace ClosedOrbitDupLean4.UHomotopy

/-- Minimum Gram squared norm constant `cMin = 767 / 1024`. -/
noncomputable def cMin : ℝ := 767 / 1024

/-- Holomorphic `u`-homotopy real-part floor `r_u = 9 / 20 = 0.45`. -/
noncomputable def reUFloor : ℝ := 9 / 20

/-- Effective decay constant under `Re(u) ≥ 0.45`: `6903 / 20480 ≈ 0.337060546875`. -/
noncomputable def effDecay : ℝ := 6903 / 20480

theorem reUFloor_mul_cMin : reUFloor * cMin = effDecay := by
  unfold reUFloor cMin effDecay
  norm_num

theorem effDecay_pos : 0 < effDecay := by
  unfold effDecay
  norm_num

/-- Shifting `j` up by `+2` strictly restores (and improves by `9/5`) the real-part decay exponent. -/
theorem four_mul_reUFloor_gt_one : 1 < 4 * reUFloor := by
  unfold reUFloor
  norm_num

theorem reU_effective_min_norm {u : ℂ} (hu : reUFloor ≤ u.re) {q : ℝ} (hq : cMin ≤ q) :
    effDecay ≤ u.re * q := by
  rw [← reUFloor_mul_cMin]
  have h1 : 0 ≤ reUFloor := by unfold reUFloor; norm_num
  have h2 : 0 ≤ q := le_trans (by unfold cMin; norm_num) hq
  exact mul_le_mul hu hq (by unfold cMin; norm_num) (le_trans h1 hu)

/-- Exact exponential norm bound for holomorphic `u`-homotopy terms `exp(-π u q)`. -/
theorem norm_exp_u_homotopy_le {u : ℂ} (hu : reUFloor ≤ u.re) {q : ℝ} (hq : cMin ≤ q) :
    ‖Complex.exp (-(Real.pi * u * q))‖ ≤ Real.exp (-(Real.pi * effDecay)) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (-(Real.pi * u * q)).re = -(Real.pi * (u.re * q)) := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  have hprod := reU_effective_min_norm hu hq
  nlinarith [Real.pi_pos]

/-- Exact `+2` shift on `j_min` under `Re(u) ≥ 0.45`:
`log₂(20/9) < 2`, hence `log₂((s+8) ln 2 / (π * (0.45 * a))) < log₂((s+8) ln 2 / (π * a)) + 2`. -/
theorem logb_two_ratio_lt_two : Real.logb 2 (20 / 9 : ℝ) < 2 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 20 / 9)]
  norm_num

theorem jmin_shift_le_two (s : ℕ) {a : ℝ} (ha : 0 < a) :
    Real.logb 2 (((s : ℝ) + 8) * Real.log 2 / (Real.pi * (reUFloor * a))) <
      Real.logb 2 (((s : ℝ) + 8) * Real.log 2 / (Real.pi * a)) + 2 := by
  have hs : 0 < (s : ℝ) + 8 := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr : 0 < reUFloor := by unfold reUFloor; norm_num
  have hbase_pos : 0 < ((s : ℝ) + 8) * Real.log 2 / (Real.pi * a) := by positivity
  have hEq :
      ((s : ℝ) + 8) * Real.log 2 / (Real.pi * (reUFloor * a)) =
        (20 / 9 : ℝ) * (((s : ℝ) + 8) * Real.log 2 / (Real.pi * a)) := by
    unfold reUFloor
    field_simp [ha.ne', hpi.ne']
  rw [hEq, Real.logb_mul (by norm_num : (20 / 9 : ℝ) ≠ 0) hbase_pos.ne']
  linarith [logb_two_ratio_lt_two]

theorem ceil_jmin_shift_le_two (s : ℕ) {a : ℝ} (ha : 0 < a) :
    ⌈Real.logb 2 (((s : ℝ) + 8) * Real.log 2 / (Real.pi * (reUFloor * a)))⌉ ≤
      ⌈Real.logb 2 (((s : ℝ) + 8) * Real.log 2 / (Real.pi * a))⌉ + 2 := by
  have h1 := jmin_shift_le_two s ha
  have h2 :
      Real.logb 2 (((s : ℝ) + 8) * Real.log 2 / (Real.pi * a)) + 2 ≤
        ((⌈Real.logb 2 (((s : ℝ) + 8) * Real.log 2 / (Real.pi * a))⌉ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.le_ceil (Real.logb 2 (((s : ℝ) + 8) * Real.log 2 / (Real.pi * a)))]
  exact Int.ceil_le.mpr (le_trans h1.le h2)

/-- For any `j ≥ j₀ + 2` and `Re(u) ≥ 0.45`, the exponent satisfies
`2^j * Re(u) * q ≥ (9/5) * 2^{j₀} * q > 2^{j₀} * q`. -/
theorem level_plus_two_restores_decay {j j₀ : ℕ} (hj : j₀ + 2 ≤ j)
    {u : ℂ} (hu : reUFloor ≤ u.re) {q : ℝ} (hq : 0 < q) :
    (2 : ℝ) ^ j₀ * q < (2 : ℝ) ^ j * (u.re * q) := by
  have hpow : (2 : ℝ) ^ (j₀ + 2) ≤ (2 : ℝ) ^ j :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have h1 : (2 : ℝ) ^ (j₀ + 2) = 4 * (2 : ℝ) ^ j₀ := by rw [pow_add]; norm_num; ring
  have h2 : 1 < 4 * u.re := by linarith [four_mul_reUFloor_gt_one]
  have h3 : (2 : ℝ) ^ j₀ * q < (4 * u.re) * ((2 : ℝ) ^ j₀ * q) := by
    nlinarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) j₀) hq]
  have h4 : (4 * u.re) * ((2 : ℝ) ^ j₀ * q) = (2 : ℝ) ^ (j₀ + 2) * (u.re * q) := by
    rw [h1]; ring
  have hu_pos : 0 < u.re := by linarith [show 0 < reUFloor by unfold reUFloor; norm_num]
  have h5 : (2 : ℝ) ^ (j₀ + 2) * (u.re * q) ≤ (2 : ℝ) ^ j * (u.re * q) :=
    mul_le_mul_of_nonneg_right hpow (mul_pos hu_pos hq).le
  linarith

#print axioms reUFloor_mul_cMin
#print axioms four_mul_reUFloor_gt_one
#print axioms reU_effective_min_norm
#print axioms norm_exp_u_homotopy_le
#print axioms logb_two_ratio_lt_two
#print axioms jmin_shift_le_two
#print axioms ceil_jmin_shift_le_two
#print axioms level_plus_two_restores_decay

end ClosedOrbitDupLean4.UHomotopy
