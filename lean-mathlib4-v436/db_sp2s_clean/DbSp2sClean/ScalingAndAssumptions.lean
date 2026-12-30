import Mathlib

/-!
# DB-Sp2s Clean Core IV: Asymptotic Constants, `exp(Θ((ln q)^{2/3}))` Hierarchy & Honest Epistemic Boundaries

Wrapper-free version of `ScalingAndAssumptions.lean`:
- Keeps all **genuine** Mathlib4 real-analysis proofs (`2 < √12 < 4√2 < 8`,
  `Filter.Tendsto` separation `L_q[1/2, c₁] ≪ exp(c₂ (ln q)^{2/3}) ≪ q^{c₃}`,
  and `-log₂(1 - δ) < 1/10` for `δ ≤ 1/16` / `2^64` vs `≥ 68` bits).
- Keeps `crossover_table_exact` explicitly documented as integer subtraction arithmetic
  on the abstract's reported numbers (NOT a complexity proof).
- **REMOVES** the shallow `conditional_speedup_crossovers` wrapper (which ignored its
  `_h : DBSp2sUnprovedSpeedups` argument and returned hardcoded literals).
- Models the 3 unproved conjectures and GRH strictly as explicit `Prop` bundles
  (never asserted as axioms or `sorry`).
-/

namespace DbSp2sClean.ScalingAndAssumptions

open Filter Real

/-! ## Section 1: Exact Asymptotic Constants `2 < √12 < 4√2 < 8` -/

theorem constant_identities :
    (4 : ℝ) * Real.sqrt 2 = Real.sqrt 32 ∧
    (8 : ℝ) = Real.sqrt 64 ∧
    (2 : ℝ) * Real.sqrt (8 * 1) = 4 * Real.sqrt 2 ∧
    (2 : ℝ) * Real.sqrt (16 * 1) = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (4 : ℝ) * Real.sqrt 2 = Real.sqrt (4 ^ 2) * Real.sqrt 2 := by
            rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      _ = Real.sqrt (4 ^ 2 * 2) := (Real.sqrt_mul (by norm_num) 2).symm
      _ = Real.sqrt 32 := by norm_num
  · rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  · calc (2 : ℝ) * Real.sqrt (8 * 1) = Real.sqrt (2 ^ 2) * Real.sqrt (8 * 1) := by
            rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt (2 ^ 2 * (8 * 1)) := (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt 32 := by norm_num
      _ = 4 * Real.sqrt 2 := by
            rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
                Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  · calc (2 : ℝ) * Real.sqrt (16 * 1) = Real.sqrt (2 ^ 2) * Real.sqrt (16 * 1) := by
            rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt (2 ^ 2 * (16 * 1)) := (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt 64 := by norm_num
      _ = 8 := by
            rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]

theorem constant_strict_order :
    (2 : ℝ) < Real.sqrt 12 ∧ Real.sqrt 12 < 4 * Real.sqrt 2 ∧ 4 * Real.sqrt 2 < 8 := by
  have h1 := constant_identities.1
  have h2 := constant_identities.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [h1]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [h1, h2]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ## Section 2: Exact Asymptotic Hierarchy `L_q[1/2] ≪ exp(Θ((ln q)^{2/3})) ≪ q^{1/2}` -/

theorem tendsto_sub_rpow_atBot {α β c₁ c₂ : ℝ}
    (hαβ : α < β) (hβ : 0 < β) (hc₂ : 0 < c₂) :
    Tendsto (fun x : ℝ => c₁ * x ^ α - c₂ * x ^ β) atTop atBot := by
  have hratio : Tendsto (fun x : ℝ => c₁ * x ^ (α - β) - c₂) atTop (nhds (-c₂)) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (α - β)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hαβ)
        |>.congr (fun x => by rw [show -(β - α) = α - β by ring])
    simpa [mul_zero, zero_sub] using (h0.const_mul c₁).sub tendsto_const_nhds
  have hpow : Tendsto (fun x : ℝ => x ^ β) atTop atTop := tendsto_rpow_atTop hβ
  have hprod : Tendsto (fun x : ℝ => x ^ β * (c₁ * x ^ (α - β) - c₂)) atTop atBot :=
    Tendsto.atTop_mul_neg (by linarith) hpow hratio
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hcombine : x ^ β * x ^ (α - β) = x ^ α := by
    rw [← Real.rpow_add hx]; congr 1; ring
  calc x ^ β * (c₁ * x ^ (α - β) - c₂)
      = c₁ * (x ^ β * x ^ (α - β)) - c₂ * x ^ β := by ring
    _ = c₁ * x ^ α - c₂ * x ^ β := by rw [hcombine]

theorem l_half_lt_exp_two_thirds {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (fun q : ℝ =>
      Real.exp (c₁ * (Real.log q) ^ (1 / 2 : ℝ)) /
      Real.exp (c₂ * (Real.log q) ^ (2 / 3 : ℝ))) atTop (nhds 0) := by
  have h := tendsto_exp_atBot.comp
    ((tendsto_sub_rpow_atBot (α := 1 / 2) (β := 2 / 3) (c₁ := c₁) (c₂ := c₂)
      (by norm_num) (by norm_num) hc₂).comp Real.tendsto_log_atTop)
  refine h.congr (fun q => ?_)
  simp [Real.exp_sub]

theorem exp_two_thirds_lt_poly {c₂ c₃ : ℝ} (hc₃ : 0 < c₃) :
    Tendsto (fun q : ℝ =>
      Real.exp (c₂ * (Real.log q) ^ (2 / 3 : ℝ)) / q ^ c₃) atTop (nhds 0) := by
  have h := tendsto_exp_atBot.comp
    ((tendsto_sub_rpow_atBot (α := 2 / 3) (β := 1) (c₁ := c₂) (c₂ := c₃)
      (by norm_num) (by norm_num) hc₃).comp Real.tendsto_log_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  simp only [Function.comp_apply, Real.rpow_one, Real.exp_sub]
  rw [show Real.exp (c₃ * Real.log q) = q ^ c₃ by
    rw [Real.rpow_def_of_pos hq]; ring_nf]

/-! ## Section 3: Full-Cell Caching Bound & Reported-Crossover Arithmetic -/

/-- Exact analytic bound: whenever `δ ≤ 1/16`, `-log₂(1 - δ) < 1/10` (`0.1` bits). -/
theorem cache_saving_lt_tenth_bit {δ : ℝ} (hhi : δ ≤ 1 / 16) :
    -Real.log (1 - δ) / Real.log 2 < 1 / 10 := by
  have h1m : 15 / 16 ≤ 1 - δ := by linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hln2_pos]
  have h10 : (1 / 2 : ℝ) < (15 / 16 : ℝ) ^ 10 := by norm_num
  have hpow : (1 / 2 : ℝ) < (1 - δ) ^ 10 :=
    lt_of_lt_of_le h10 (pow_le_pow_left₀ (by norm_num) h1m 10)
  have hlog : Real.log (1 / 2 : ℝ) < Real.log ((1 - δ) ^ 10) :=
    Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow, one_div, Real.log_inv] at hlog
  push_cast at hlog
  linarith

/-- Concrete instantiation: a `2⁶⁴`-bit cache against any denominator `≥ 2⁶⁸` bits saves `< 0.1` bits. -/
theorem cache_2_64_vs_256b_lt_tenth_bit {totalBits : ℝ} (htot : 68 ≤ totalBits) :
    -Real.log (1 - (2 : ℝ) ^ (64 - totalBits)) / Real.log 2 < 1 / 10 := by
  have hhi : (2 : ℝ) ^ (64 - totalBits) ≤ 1 / 16 := by
    calc (2 : ℝ) ^ (64 - totalBits)
        ≤ (2 : ℝ) ^ (-4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 16 := by
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
                Real.rpow_natCast]
            norm_num
  exact cache_saving_lt_tenth_bit hhi

/-- Pure arithmetic sanity check on the abstract's reported crossover numbers
(explicitly NOT a derivation of those numbers from a complexity model). -/
theorem reported_crossover_deltas :
    6400 - 4968 = 1432 ∧ 12900 - 11544 = 1356 ∧
    4968 - 3288 = 1680 ∧ 11544 - 6816 = 4728 ∧
    986 - 640 = 346 ∧ 1408 - 640 = 768 := by
  decide

/-! ## Section 4: Explicit Unproved-Conjecture Interfaces (Zero Axioms, Zero Wrapper Theorems) -/

/-- Explicitly **unproved** conjectures from the DB-Sp2s abstract.
No wrapper theorem in this file pretends to derive crossover bounds from these fields. -/
structure DBSp2sUnprovedSpeedups where
  complexThetaDuplication : Prop
  stripHolomorphy : Prop
  padeNonsingularity : Prop

/-- Generalized Riemann Hypothesis placeholder (`Prop` only, never an axiom). -/
structure GRHAssumption where
  grh : Prop

end DbSp2sClean.ScalingAndAssumptions
