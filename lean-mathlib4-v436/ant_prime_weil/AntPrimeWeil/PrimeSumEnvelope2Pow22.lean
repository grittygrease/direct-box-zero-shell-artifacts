import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import AntPrimeWeil.PrimeSumCert2Pow22

/-!
# Real Envelope Bounds at `x = 2^22`

Combines `AntPrimeWeil.sum_primes_le_two_pow_22_le` with a 15-digit certificate
for `Real.log 2` obtained from the `atanh (1/3)` partial sums
`atanh2Partial n (1/3)` to certify:
- `612,219,909,155 < U(2^22) - 0.4 * (2^22)^2 / (log (2^22))^3`
- `596,946,687,124 + 0.4 * (2^22)^2 / (log (2^22))^3` is within `0.01` of
  `598,931,115,255.14`, and `U(2^22)` is within `0.01` of `614,648,079,301.42`.
-/

namespace AntPrimeWeil

/-! ### Part 3: Rigorous rational bounds at `x = 2^22` via `atanh (1/3)` -/

/-- Prime-sum upper-bound envelope `U(x) = x^2 / (2 log x) * (1 + 1 / log x)`. -/
noncomputable def primeSumUpper (x : ℝ) : ℝ :=
  x ^ 2 / (2 * Real.log x) * (1 + 1 / Real.log x)

/-- Boundary jump term `+ 0.4 * x^2 / (log x)^3`. -/
noncomputable def boundaryJump (x : ℝ) : ℝ :=
  (0.4 : ℝ) * x ^ 2 / (Real.log x) ^ 3

/-- Partial sum of the `atanh` series at `t`:
`atanh2Partial n t = ∑_{k < n} 2 t^(2k+1) / (2k+1)`. -/
private noncomputable def atanh2Partial (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (2 : ℝ) * t ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private lemma continuous_atanh2Partial (n : ℕ) : Continuous (atanh2Partial n) := by
  induction n with
  | zero =>
    have : atanh2Partial 0 = fun _ : ℝ => 0 := by
      funext t
      simp [atanh2Partial]
    rw [this]
    exact continuous_const
  | succ n ih =>
    have hsucc : atanh2Partial (n + 1) = fun t : ℝ =>
        atanh2Partial n t + (2 : ℝ) * t ^ (2 * n + 1) / (2 * n + 1 : ℝ) := by
      funext t
      simp [atanh2Partial, Finset.sum_range_succ]
    rw [hsucc]
    exact ih.add ((continuous_const.mul (continuous_id.pow (2 * n + 1))).div_const
      (2 * n + 1 : ℝ))

private lemma hasDerivAt_atanh2Partial (n : ℕ) (t : ℝ) :
    HasDerivAt (atanh2Partial n)
      (∑ k ∈ Finset.range n, (2 : ℝ) * t ^ (2 * k)) t := by
  unfold atanh2Partial
  have hterm : ∀ k ∈ Finset.range n,
      HasDerivAt (fun s : ℝ => (2 : ℝ) * s ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        ((2 : ℝ) * t ^ (2 * k)) t := by
    intro k _
    have hpow : HasDerivAt (fun s : ℝ => s ^ (2 * k + 1))
        ((2 * k + 1 : ℝ) * t ^ (2 * k)) t := by
      have h := hasDerivAt_pow (2 * k + 1) t
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = (2 * k + 1 : ℝ) := by push_cast; ring
      rw [← hcast]
      simpa using h
    have h := (hpow.const_mul (2 : ℝ)).div_const (2 * k + 1 : ℝ)
    convert h using 1
    have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  exact HasDerivAt.fun_sum hterm

private lemma hasDerivAt_atanh2Tail (n : ℕ) (c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c * s ^ (2 * n + 1) / (2 * n + 1 : ℝ))
      (c * t ^ (2 * n)) t := by
  have hpow : HasDerivAt (fun s : ℝ => s ^ (2 * n + 1))
      ((2 * n + 1 : ℝ) * t ^ (2 * n)) t := by
    have h := hasDerivAt_pow (2 * n + 1) t
    have hcast : ((2 * n + 1 : ℕ) : ℝ) = (2 * n + 1 : ℝ) := by push_cast; ring
    rw [← hcast]
    simpa using h
  have h := (hpow.const_mul c).div_const (2 * n + 1 : ℝ)
  convert h using 1
  have hne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hne]

private lemma hasDerivAt_log_ratio (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - t ^ 2)) t := by
  have hlog1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
    have hne : (1 + t) ≠ 0 := by linarith
    have h := (Real.hasDerivAt_log hne).comp_const_add (1 : ℝ) t
    simpa [div_eq_mul_inv] using h
  have hlog2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
    have hne : (1 - t) ≠ 0 := by linarith
    have h := (Real.hasDerivAt_log hne).comp_const_sub (1 : ℝ) t
    simpa [div_eq_mul_inv] using h
  have hsub := hlog1.sub hlog2
  convert hsub using 1
  have h1t : (1 + t) ≠ 0 := by linarith
  have h1mt : (1 - t) ≠ 0 := by linarith
  have hden : (1 : ℝ) - t ^ 2 ≠ 0 := by
    have : (1 : ℝ) - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [this]
    exact mul_ne_zero h1mt h1t
  field_simp
  ring

private lemma geom_sum_even_mul (n : ℕ) (t : ℝ) (hden : 1 - t ^ 2 ≠ 0) :
    (∑ k ∈ Finset.range n, (2 : ℝ) * t ^ (2 * k)) =
      2 * (1 - (t ^ 2) ^ n) / (1 - t ^ 2) := by
  have h := geom_sum_mul_neg (t ^ 2) n
  have h2 : (∑ k ∈ Finset.range n, (2 : ℝ) * t ^ (2 * k)) =
      2 * ∑ k ∈ Finset.range n, (t ^ 2) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul]
  rw [h2, ← h]
  field_simp [hden]

private lemma log_two_ge_atanh2Partial_succ (n : ℕ) :
    atanh2Partial (n + 1) (1 / 3) ≤ Real.log 2 := by
  let f : ℝ → ℝ := fun t =>
    (Real.log (1 + t) - Real.log (1 - t)) - atanh2Partial (n + 1) t
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f := f)
      (f' := fun t => (2 : ℝ) * t ^ (2 * n + 2) / (1 - t ^ 2))
      (convex_Icc (0 : ℝ) (1 / 3)) ?_ ?_ ?_
    · change ContinuousOn (fun t : ℝ =>
        (Real.log (1 + t) - Real.log (1 - t)) - atanh2Partial (n + 1) t)
        (Set.Icc (0 : ℝ) (1 / 3))
      have h1 : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Set.Icc (0 : ℝ) (1 / 3)) := by
        intro t ht
        exact ((Real.continuousAt_log (by linarith [ht.1] : (1 + t) ≠ 0)).comp
          ((continuous_const.add continuous_id).continuousAt)).continuousWithinAt
      have h2 : ContinuousOn (fun t : ℝ => Real.log (1 - t)) (Set.Icc (0 : ℝ) (1 / 3)) := by
        intro t ht
        exact ((Real.continuousAt_log (by linarith [ht.2] : (1 - t) ≠ 0)).comp
          ((continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
      exact (h1.sub h2).sub (continuous_atanh2Partial (n + 1)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t < 1 := by linarith [ht.2]
      have hden : (1 : ℝ) - t ^ 2 ≠ 0 := by
        have : (1 : ℝ) - t ^ 2 = (1 - t) * (1 + t) := by ring
        rw [this]
        exact mul_ne_zero (by linarith) (by linarith)
      have hd := (hasDerivAt_log_ratio t ht0 ht1).sub (hasDerivAt_atanh2Partial (n + 1) t)
      have hgeom := geom_sum_even_mul (n + 1) t hden
      have hpow_eq : (t ^ 2) ^ (n + 1) = t ^ (2 * n + 2) := by
        rw [← pow_mul]
        congr 1
      have hderiv_eq :
          (2 : ℝ) / (1 - t ^ 2) - ∑ k ∈ Finset.range (n + 1), (2 : ℝ) * t ^ (2 * k) =
            (2 : ℝ) * t ^ (2 * n + 2) / (1 - t ^ 2) := by
        rw [hgeom, hpow_eq]
        field_simp [hden]
        ring
      rw [← hderiv_eq]
      exact hd.hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hden_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.1.le _)) hden_pos.le
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := by norm_num
  have hmem13 : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := by norm_num
  have hle := hmono hmem0 hmem13 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hf0 : f 0 = 0 := by
    dsimp [f]
    unfold atanh2Partial
    have hsum0 : (∑ k ∈ Finset.range (n + 1),
        (2 : ℝ) * (0 : ℝ) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [zero_pow (by omega : 2 * k + 1 ≠ 0)]
      simp
    rw [hsum0]
    simp
  have hlog2_eq : Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [hf0] at hle
  dsimp [f] at hle
  rw [hlog2_eq] at hle
  linarith

private lemma log_two_le_atanh2Partial_add_tail (n : ℕ) :
    Real.log 2 ≤ atanh2Partial n (1 / 3) +
      (9 / 4 : ℝ) * (1 / 3 : ℝ) ^ (2 * n + 1) / (2 * n + 1 : ℝ) := by
  let f : ℝ → ℝ := fun t =>
    atanh2Partial n t + (9 / 4 : ℝ) * t ^ (2 * n + 1) / (2 * n + 1 : ℝ) -
      (Real.log (1 + t) - Real.log (1 - t))
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f := f)
      (f' := fun t => t ^ (2 * n) * ((9 / 4 : ℝ) - 2 / (1 - t ^ 2)))
      (convex_Icc (0 : ℝ) (1 / 3)) ?_ ?_ ?_
    · change ContinuousOn (fun t : ℝ =>
        atanh2Partial n t + (9 / 4 : ℝ) * t ^ (2 * n + 1) / (2 * n + 1 : ℝ) -
          (Real.log (1 + t) - Real.log (1 - t))) (Set.Icc (0 : ℝ) (1 / 3))
      have h1 : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Set.Icc (0 : ℝ) (1 / 3)) := by
        intro t ht
        exact ((Real.continuousAt_log (by linarith [ht.1] : (1 + t) ≠ 0)).comp
          ((continuous_const.add continuous_id).continuousAt)).continuousWithinAt
      have h2 : ContinuousOn (fun t : ℝ => Real.log (1 - t)) (Set.Icc (0 : ℝ) (1 / 3)) := by
        intro t ht
        exact ((Real.continuousAt_log (by linarith [ht.2] : (1 - t) ≠ 0)).comp
          ((continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
      have htail : Continuous (fun t : ℝ =>
          (9 / 4 : ℝ) * t ^ (2 * n + 1) / (2 * n + 1 : ℝ)) :=
        (continuous_const.mul (continuous_id.pow (2 * n + 1))).div_const
          (2 * n + 1 : ℝ)
      exact ((continuous_atanh2Partial n).continuousOn.add htail.continuousOn).sub (h1.sub h2)
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t < 1 := by linarith [ht.2]
      have hden : (1 : ℝ) - t ^ 2 ≠ 0 := by
        have : (1 : ℝ) - t ^ 2 = (1 - t) * (1 + t) := by ring
        rw [this]
        exact mul_ne_zero (by linarith) (by linarith)
      have hd := (hasDerivAt_atanh2Partial n t).add (hasDerivAt_atanh2Tail n (9 / 4) t)
      have hd2 := hd.sub (hasDerivAt_log_ratio t ht0 ht1)
      have hgeom := geom_sum_even_mul n t hden
      have hpow_eq : (t ^ 2) ^ n = t ^ (2 * n) := by
        rw [← pow_mul]
      have hderiv_eq :
          (∑ k ∈ Finset.range n, (2 : ℝ) * t ^ (2 * k)) + (9 / 4 : ℝ) * t ^ (2 * n) -
              2 / (1 - t ^ 2) =
            t ^ (2 * n) * ((9 / 4 : ℝ) - 2 / (1 - t ^ 2)) := by
        rw [hgeom, hpow_eq]
        field_simp [hden]
        ring
      rw [← hderiv_eq]
      exact hd2.hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hden_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hle : 2 / (1 - t ^ 2) ≤ 9 / 4 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
        nlinarith [ht.1, ht.2]
      exact mul_nonneg (pow_nonneg ht.1.le _) (by linarith)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := by norm_num
  have hmem13 : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := by norm_num
  have hle := hmono hmem0 hmem13 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hf0 : f 0 = 0 := by
    dsimp [f]
    unfold atanh2Partial
    have hsum0 : (∑ k ∈ Finset.range n,
        (2 : ℝ) * (0 : ℝ) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [zero_pow (by omega : 2 * k + 1 ≠ 0)]
      simp
    rw [hsum0, zero_pow (by omega : 2 * n + 1 ≠ 0)]
    simp
  have hlog2_eq : Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [hf0] at hle
  dsimp [f] at hle
  rw [hlog2_eq] at hle
  linarith

/-- 15-digit certified bounds for `Real.log 2` from the `atanh (1/3)` series. -/
theorem log_two_bounds_d15 :
    (0.693147180559945 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.693147180559946 : ℝ) := by
  have hlo := log_two_ge_atanh2Partial_succ 14
  have hhi := log_two_le_atanh2Partial_add_tail 14
  have hlo_num : (0.693147180559945 : ℝ) < atanh2Partial 15 (1 / 3) := by
    norm_num [atanh2Partial, Finset.sum_range_succ]
  have hhi_num :
      atanh2Partial 14 (1 / 3) +
          (9 / 4 : ℝ) * (1 / 3 : ℝ) ^ (2 * 14 + 1) / (2 * 14 + 1 : ℝ) <
        (0.693147180559946 : ℝ) := by
    norm_num [atanh2Partial, Finset.sum_range_succ]
  have hlo' : atanh2Partial 15 (1 / 3) ≤ Real.log 2 := by simpa using hlo
  exact ⟨lt_of_lt_of_le hlo_num hlo', lt_of_le_of_lt hhi hhi_num⟩

theorem log_two_pow_22_bounds :
    (15.24923797231879 : ℝ) < Real.log ((2 : ℝ) ^ 22) ∧
      Real.log ((2 : ℝ) ^ 22) < (15.249237972318812 : ℝ) := by
  rw [Real.log_pow]
  obtain ⟨hlo, hhi⟩ := log_two_bounds_d15
  constructor
  · have h2 := mul_lt_mul_of_pos_left hlo (by norm_num : (0 : ℝ) < 22)
    have h1 : (22 : ℝ) * (0.693147180559945 : ℝ) = (15.24923797231879 : ℝ) := by norm_num
    rw [h1] at h2
    exact h2
  · have h2 := mul_lt_mul_of_pos_left hhi (by norm_num : (0 : ℝ) < 22)
    have h1 : (22 : ℝ) * (0.693147180559946 : ℝ) = (15.249237972318812 : ℝ) := by norm_num
    rw [h1] at h2
    exact h2

/-- **Certified boundary inequality at `x = 2^22`**:
`(612,219,909,155 : ℝ) < U(2^22) - 0.4 * (2^22)^2 / (log (2^22))^3`. -/
theorem cert_sum_lt_upper_sub_jump :
    (612219909155 : ℝ) < primeSumUpper ((2 : ℝ) ^ 22) - boundaryJump ((2 : ℝ) ^ 22) := by
  unfold primeSumUpper boundaryJump
  obtain ⟨hlo, hhi⟩ := log_two_pow_22_bounds
  have hLpos : 0 < Real.log ((2 : ℝ) ^ 22) := lt_trans (by norm_num) hlo
  have hXsq : ((2 : ℝ) ^ 22) ^ 2 = (17592186044416 : ℝ) := by norm_num
  rw [hXsq]
  have hU_lo : (614648079075 : ℝ) <
      (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) *
        (1 + 1 / Real.log ((2 : ℝ) ^ 22)) := by
    have h1 : (17592186044416 : ℝ) / (2 * (15.2492379776 : ℝ)) ≤
        (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h2 : 1 + 1 / (15.2492379776 : ℝ) ≤ 1 + 1 / Real.log ((2 : ℝ) ^ 22) := by
      have hL_le : Real.log ((2 : ℝ) ^ 22) ≤ (15.2492379776 : ℝ) := by linarith
      have hle1 : 1 / (15.2492379776 : ℝ) ≤ 1 / Real.log ((2 : ℝ) ^ 22) :=
        one_div_le_one_div_of_le hLpos hL_le
      linarith
    calc (614648079075 : ℝ)
        < (17592186044416 : ℝ) / (2 * (15.2492379776 : ℝ)) *
            (1 + 1 / (15.2492379776 : ℝ)) := by norm_num
      _ ≤ (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) *
            (1 + 1 / Real.log ((2 : ℝ) ^ 22)) :=
          mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hJ_hi : (0.4 : ℝ) * (17592186044416 : ℝ) / (Real.log ((2 : ℝ) ^ 22)) ^ 3 <
      (1984428134 : ℝ) := by
    have hpow : (15.2492379666 : ℝ) ^ 3 ≤ (Real.log ((2 : ℝ) ^ 22)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num)
        (by linarith : (15.2492379666 : ℝ) ≤ Real.log ((2 : ℝ) ^ 22)) 3
    calc (0.4 : ℝ) * (17592186044416 : ℝ) / (Real.log ((2 : ℝ) ^ 22)) ^ 3
        ≤ (0.4 : ℝ) * (17592186044416 : ℝ) / (15.2492379666 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ < (1984428134 : ℝ) := by norm_num
  linarith

/-- Unconditional combination of the kernel certificate with the `x = 2^22` envelope bound. -/
theorem sum_primes_le_two_pow_22_lt_upper_sub_jump :
    ((∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p : ℕ) : ℝ) <
      primeSumUpper ((2 : ℝ) ^ 22) - boundaryJump ((2 : ℝ) ^ 22) := by
  have h1 : ((∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p : ℕ) : ℝ) ≤
      (612219909155 : ℝ) := by
    exact_mod_cast sum_primes_le_two_pow_22_le
  exact lt_of_le_of_lt h1 cert_sum_lt_upper_sub_jump

/-- Exact numerical bracket for the `x = 2^22` boundary jump inequality using the exact
sum `596,946,687,124` (giving `598,931,115,255.14 < 614,648,079,301.42`, verified here with
15-digit certified `Real.log 2` bounds). -/
theorem exact_boundary_jump_comparison :
    (596946687124 : ℝ) + boundaryJump ((2 : ℝ) ^ 22) < (598931115255.15 : ℝ) ∧
    (598931115255.13 : ℝ) < (596946687124 : ℝ) + boundaryJump ((2 : ℝ) ^ 22) ∧
    (614648079301.41 : ℝ) < primeSumUpper ((2 : ℝ) ^ 22) ∧
    primeSumUpper ((2 : ℝ) ^ 22) < (614648079301.43 : ℝ) ∧
    (596946687124 : ℝ) + boundaryJump ((2 : ℝ) ^ 22) < primeSumUpper ((2 : ℝ) ^ 22) := by
  unfold primeSumUpper boundaryJump
  obtain ⟨hlo, hhi⟩ := log_two_pow_22_bounds
  have hLpos : 0 < Real.log ((2 : ℝ) ^ 22) := lt_trans (by norm_num) hlo
  have hXsq : ((2 : ℝ) ^ 22) ^ 2 = (17592186044416 : ℝ) := by norm_num
  rw [hXsq]
  have hJ_hi : (0.4 : ℝ) * (17592186044416 : ℝ) / (Real.log ((2 : ℝ) ^ 22)) ^ 3 <
      (1984428131.138 : ℝ) := by
    have hpow : (15.24923797231879 : ℝ) ^ 3 ≤ (Real.log ((2 : ℝ) ^ 22)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hlo.le 3
    calc (0.4 : ℝ) * (17592186044416 : ℝ) / (Real.log ((2 : ℝ) ^ 22)) ^ 3
        ≤ (0.4 : ℝ) * (17592186044416 : ℝ) / (15.24923797231879 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ < (1984428131.138 : ℝ) := by norm_num
  have hJ_lo : (1984428131.137 : ℝ) <
      (0.4 : ℝ) * (17592186044416 : ℝ) / (Real.log ((2 : ℝ) ^ 22)) ^ 3 := by
    have hpow : (Real.log ((2 : ℝ) ^ 22)) ^ 3 ≤ (15.249237972318812 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hLpos.le hhi.le 3
    calc (1984428131.137 : ℝ)
        < (0.4 : ℝ) * (17592186044416 : ℝ) / (15.249237972318812 : ℝ) ^ 3 := by norm_num
      _ ≤ (0.4 : ℝ) * (17592186044416 : ℝ) / (Real.log ((2 : ℝ) ^ 22)) ^ 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  have hU_lo : (614648079301.41 : ℝ) <
      (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) *
        (1 + 1 / Real.log ((2 : ℝ) ^ 22)) := by
    have h1 : (17592186044416 : ℝ) / (2 * (15.249237972318812 : ℝ)) ≤
        (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h2 : 1 + 1 / (15.249237972318812 : ℝ) ≤ 1 + 1 / Real.log ((2 : ℝ) ^ 22) := by
      have hle1 : 1 / (15.249237972318812 : ℝ) ≤ 1 / Real.log ((2 : ℝ) ^ 22) :=
        one_div_le_one_div_of_le hLpos hhi.le
      linarith
    calc (614648079301.41 : ℝ)
        < (17592186044416 : ℝ) / (2 * (15.249237972318812 : ℝ)) *
            (1 + 1 / (15.249237972318812 : ℝ)) := by norm_num
      _ ≤ (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) *
            (1 + 1 / Real.log ((2 : ℝ) ^ 22)) :=
          mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hU_hi :
      (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) *
        (1 + 1 / Real.log ((2 : ℝ) ^ 22)) < (614648079301.43 : ℝ) := by
    have h1 : (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) ≤
        (17592186044416 : ℝ) / (2 * (15.24923797231879 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h2 : 1 + 1 / Real.log ((2 : ℝ) ^ 22) ≤ 1 + 1 / (15.24923797231879 : ℝ) := by
      have hle1 : 1 / Real.log ((2 : ℝ) ^ 22) ≤ 1 / (15.24923797231879 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 15.24923797231879) hlo.le
      linarith
    calc (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) *
            (1 + 1 / Real.log ((2 : ℝ) ^ 22))
        ≤ (17592186044416 : ℝ) / (2 * (15.24923797231879 : ℝ)) *
            (1 + 1 / (15.24923797231879 : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ < (614648079301.43 : ℝ) := by norm_num
  refine ⟨by linarith, by linarith, hU_lo, hU_hi, by linarith⟩

/-- Centered absolute-value bracket to `0.01` for the exact-sum boundary jump and `U(2^22)`. -/
theorem exact_boundary_jump_abs_lt_cent :
    |((596946687124 : ℝ) + boundaryJump ((2 : ℝ) ^ 22)) - (598931115255.14 : ℝ)| < (0.01 : ℝ) ∧
    |primeSumUpper ((2 : ℝ) ^ 22) - (614648079301.42 : ℝ)| < (0.01 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := exact_boundary_jump_comparison
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith

end AntPrimeWeil
