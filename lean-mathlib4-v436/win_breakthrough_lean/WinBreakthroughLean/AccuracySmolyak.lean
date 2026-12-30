import Mathlib

/-!
# Accuracy-Level Smolyak Combination Bound, Patched `(16 + D)` Factor, and Tensor Bound

This module formalizes the multivariate weighted-`ℓ¹` error analysis for
accuracy-level Smolyak sparse grids and full tensor products on `ℤ^D`:

1. **Pointwise Weight Decomposition & Patched `(16 + D)` Bound:**
   For `w_1(B, z) = (1 + |z| / B)^4` and `w_D(B, z) = (1 + ‖z‖_∞ / B)^4`,
     `w_D(B, z) ≤ 16 + ∑_{r=1}^D 1_{|z_r| > B} w_1(B, z_r)`,
   yielding `‖⨂_j f_j‖_{ℓ¹_{w_D}} ≤ (16 + D) ∏_j M_j` whenever each `f_j` has
   `‖f_j‖_{ℓ¹} ≤ M_j` and tail `∑_{|x| > B} w_1(B, x) ‖f_j(x)‖ ≤ M_j` (in particular,
   whenever `‖f_j‖_{ℓ¹_{w_1}} ≤ M_j`, and also for `Δ_0 = A_{1, 0}`!).
2. **Counterexamples Refuting Constant `16` (and Any Dimension-Independent Constant):**
   - For every `D ≥ 2` and `B ≥ 1`, an explicit 2-point probability measure satisfies
     `𝔼[w_1(B, X)] = 16` while `𝔼[w_D(B, X_1, …, X_D)] > 27 > 16`.
   - For every `D ≥ 18` and `B ≥ 1`, an explicit 2-point probability measure satisfies
     `𝔼[w_1(B, X)] < 16` while `𝔼[w_D(B, X_1, …, X_D)] > 3 D` (unbounded in `D`).
3. **Wasilkowski–Woźniakowski Accuracy-Level Smolyak Combination Formula & Error Bound:**
   - Exact algebraic telescoping identity
     `∑_{|q|_1 ≤ Q} ⨂_j Δ_{q_j} = ∑_{max(0, Q - (D - 1)) ≤ |q|_1 ≤ Q} (-1)^{Q - |q|_1} C(D-1, Q - |q|_1) ⨂_j A_{1, q_j}`.
   - Stars-and-bars cardinality `|{q ∈ ℕ^D : |q|_1 = s}| = C(s + D - 1, D - 1)`.
   - Exact weight-norm multiplier identity.
   - Patched `(16 + D)` Smolyak truncation error bound under
     `‖A_{1, q} - I_1‖_{ℓ¹_{w_1}} ≤ B e^{-β(q+1)}` with geometric tail factor `≤ 2`.
4. **Full Tensor-Product Weighted-`ℓ¹` Bounds:**
   - Exact expansion bound
     `‖A_1^{⊗ D} - I_1^{⊗ D}‖_{ℓ¹_{w_D}} ≤ 16 ((B + ε_1)^D - B^D) + D ε_1 (B + ε_1)^{D-1} ≤ (16 + D) ((B + ε_1)^D - B^D)`.
   - Proof that `16 ((B + ε_1)^D - B^D) ≤ ε` for `ε_1 = ε / (17 D B^{D-1})`, `D ≥ 1, B ≥ 1, ε ∈ (0, 1]`
     (and concrete counterexample at `ε = 10, D = 2, B = 1`).
   - Proof that the full patched bound `16 ((B + ε_1)^D - B^D) + D ε_1 (B + ε_1)^{D-1} ≤ ε` holds
     for `ε_1 = ε / ((16 + D) D B^{D-1})`, `D ≥ 1, B ≥ 1, ε ∈ (0, 1]`.
5. **Smolyak Asymptotic Factor `f(θ) = (1 + θ)^{2 + θ} / θ^{1 + θ}`:**
   Proves the exact stationary equation `log((1 + θ_*)/θ_*) = 1/(θ_*(1 + θ_*))`, locates the unique
   global minimizer `θ_* ∈ (0.650, 0.652)`, and proves `7.674 < f(θ_*) < 7.675` (as well as
   `f(0.648) < 7.675` and `7.607 < f(θ)` for all `θ > 0`), flagging the slight discrepancy against
   the rounded `7.607` quoted in the source report.
6. **Monotonicity of 1D Term Counts and Weight Norms.**
-/

namespace WinBreakthroughLean.AccuracySmolyak

open scoped BigOperators
open Finset Real

/-- 1D polynomial weight `w_1(B, z) = (1 + |z| / B)^4`. -/
noncomputable def w1 (B : ℝ) (z : ℤ) : ℝ :=
  (1 + |(z : ℝ)| / B) ^ 4

/-- `D`-dimensional polynomial weight `w_D(B, z) = (1 + ‖z‖_∞ / B)^4`. -/
noncomputable def wD (B : ℝ) {D : ℕ} (hD : 0 < D) (z : Fin D → ℤ) : ℝ :=
  (1 + (Finset.univ.sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (fun j => |(z j : ℝ)|)) / B) ^ 4

lemma w1_nonneg {B : ℝ} (hB : 0 < B) (z : ℤ) : 0 ≤ w1 B z := by
  unfold w1
  positivity

lemma one_le_w1 {B : ℝ} (hB : 0 < B) (z : ℤ) : 1 ≤ w1 B z := by
  unfold w1
  have h : (1 : ℝ) ≤ 1 + |(z : ℝ)| / B := by
    have := div_nonneg (abs_nonneg (z : ℝ)) hB.le
    linarith
  calc (1 : ℝ) = (1 : ℝ) ^ 4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h 4

/-- Exact pointwise weight bound separating the bounded core (`≤ 16`) from coordinate tails. -/
theorem wD_le_sixteen_add_tails {B : ℝ} (hB : 0 < B) {D : ℕ} (hD : 0 < D) (z : Fin D → ℤ) :
    wD B hD z ≤ 16 + ∑ r : Fin D, if B < |(z r : ℝ)| then w1 B (z r) else 0 := by
  unfold wD
  have hne : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin D => |(z j : ℝ)|)
  rw [hr₀]
  have hsum_nn : 0 ≤ ∑ r : Fin D, if B < |(z r : ℝ)| then w1 B (z r) else 0 :=
    Finset.sum_nonneg fun r _ => by
      split_ifs
      · exact w1_nonneg hB (z r)
      · exact le_rfl
  by_cases hgt : B < |(z r₀ : ℝ)|
  · have hsingle : w1 B (z r₀) ≤ ∑ r : Fin D, if B < |(z r : ℝ)| then w1 B (z r) else 0 := by
      have := Finset.single_le_sum
        (f := fun r : Fin D => if B < |(z r : ℝ)| then w1 B (z r) else 0)
        (fun r _ => by split_ifs; exact w1_nonneg hB (z r); exact le_rfl)
        (Finset.mem_univ r₀)
      simpa [hgt] using this
    change w1 B (z r₀) ≤ _
    linarith
  · have hle : |(z r₀ : ℝ)| / B ≤ 1 := (div_le_one hB).mpr (not_lt.mp hgt)
    have hbase : 1 + |(z r₀ : ℝ)| / B ≤ 2 := by linarith
    have hpow : (1 + |(z r₀ : ℝ)| / B) ^ 4 ≤ 16 := by
      calc (1 + |(z r₀ : ℝ)| / B) ^ 4 ≤ (2 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hbase 4
        _ = 16 := by norm_num
    linarith

/-- Product `tsum` factorization over `Fin D → ℤ` for nonnegative summable coordinate functions. -/
lemma summable_and_tsum_prod_pi {D : ℕ} (g : Fin D → ℤ → ℝ)
    (hnn : ∀ j x, 0 ≤ g j x) (hsum : ∀ j, Summable (g j)) :
    Summable (fun z : Fin D → ℤ => ∏ j : Fin D, g j (z j)) ∧
    ∑' z : Fin D → ℤ, ∏ j : Fin D, g j (z j) = ∏ j : Fin D, ∑' x : ℤ, g j x := by
  induction D with
  | zero =>
    have : Unique (Fin 0 → ℤ) := inferInstance
    refine ⟨Summable.of_finite, ?_⟩
    simp
  | succ D ih =>
    let e : (ℤ × (Fin D → ℤ)) ≃ (Fin (D + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (D + 1) => ℤ)
    have htail := ih (fun j => g j.succ) (fun j x => hnn j.succ x) (fun j => hsum j.succ)
    let g0 : ℤ → ℝ := g 0
    let gtail : (Fin D → ℤ) → ℝ := fun z => ∏ j : Fin D, g j.succ (z j)
    have hcomp : ∀ p : ℤ × (Fin D → ℤ),
        ∏ j : Fin (D + 1), g j (e p j) = g0 p.1 * gtail p.2 := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    have hprod_sum : Summable (fun p : ℤ × (Fin D → ℤ) => g0 p.1 * gtail p.2) :=
      (hsum 0).mul_of_nonneg htail.1 (hnn 0)
        (fun z => Finset.prod_nonneg fun j _ => hnn j.succ (z j))
    have hsum_succ : Summable (fun z : Fin (D + 1) → ℤ => ∏ j : Fin (D + 1), g j (z j)) :=
      (e.summable_iff).mp (hprod_sum.congr fun p => (hcomp p).symm)
    refine ⟨hsum_succ, ?_⟩
    rw [← e.tsum_eq]
    simp_rw [hcomp]
    rw [← (hsum 0).tsum_mul_tsum htail.1 hprod_sum, htail.2, Fin.prod_univ_succ]

private lemma prod_le_prod_nn {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 a (Finset.mem_insert_self a s)) (h1 a (Finset.mem_insert_self a s)))

/-- **Patched `(16 + D)` Tensor Weighted-`ℓ¹` Inequality:**
works under the separated hypotheses `‖f j‖_{ℓ¹} ≤ M j` and tail `∑_{|x| > B} w_1(B, x) ‖f j x‖ ≤ M j`,
covering both `Δ_q = A_{1,q} - A_{1,q-1}` (`q ≥ 1`) and `Δ_0 = A_{1,0}` (`q = 0`) without loss. -/
theorem tensor_weighted_l1_le_sixteen_add_D {B : ℝ} (hB : 0 < B) {D : ℕ} (hD : 0 < D)
    (f : Fin D → ℤ → ℂ) (M : Fin D → ℝ)
    (hM_nn : ∀ j, 0 ≤ M j)
    (hsum_l1 : ∀ j, Summable (fun x : ℤ => ‖f j x‖))
    (hsum_tail : ∀ j, Summable (fun x : ℤ => if B < |(x : ℝ)| then w1 B x * ‖f j x‖ else 0))
    (hl1 : ∀ j, ∑' x : ℤ, ‖f j x‖ ≤ M j)
    (htail : ∀ j, ∑' x : ℤ, (if B < |(x : ℝ)| then w1 B x * ‖f j x‖ else 0) ≤ M j) :
    Summable (fun z : Fin D → ℤ => wD B hD z * ∏ j : Fin D, ‖f j (z j)‖) ∧
    ∑' z : Fin D → ℤ, wD B hD z * ∏ j : Fin D, ‖f j (z j)‖ ≤
      (16 + (D : ℝ)) * ∏ j : Fin D, M j := by
  have hbase := summable_and_tsum_prod_pi (fun j x => ‖f j x‖) (fun _ _ => norm_nonneg _) hsum_l1
  let tailTerm : Fin D → (Fin D → ℤ) → ℝ := fun r z =>
    (if B < |(z r : ℝ)| then w1 B (z r) else 0) * ∏ j : Fin D, ‖f j (z j)‖
  have htail_eq : ∀ r : Fin D, ∀ z : Fin D → ℤ,
      tailTerm r z =
        ∏ j : Fin D, (if j = r then (if B < |(z j : ℝ)| then w1 B (z j) * ‖f j (z j)‖ else 0)
                      else ‖f j (z j)‖) := by
    intro r z
    dsimp [tailTerm]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖f j (z j)‖) (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ
          (fun j => if j = r then (if B < |(z j : ℝ)| then w1 B (z j) * ‖f j (z j)‖ else 0)
                    else ‖f j (z j)‖) (Finset.mem_univ r)]
    have herase :
        ∏ j ∈ Finset.univ.erase r,
          (if j = r then (if B < |(z j : ℝ)| then w1 B (z j) * ‖f j (z j)‖ else 0)
           else ‖f j (z j)‖) =
        ∏ j ∈ Finset.univ.erase r, ‖f j (z j)‖ :=
      Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
    rw [herase, if_pos rfl]
    split_ifs <;> ring
  have htail_each : ∀ r : Fin D,
      Summable (tailTerm r) ∧ ∑' z : Fin D → ℤ, tailTerm r z ≤ ∏ j : Fin D, M j := by
    intro r
    let g : Fin D → ℤ → ℝ := fun j x =>
      if j = r then (if B < |(x : ℝ)| then w1 B x * ‖f j x‖ else 0) else ‖f j x‖
    have hg_nn : ∀ j x, 0 ≤ g j x := by
      intro j x
      dsimp [g]
      split_ifs
      · exact mul_nonneg (w1_nonneg hB x) (norm_nonneg _)
      · exact le_rfl
      · exact norm_nonneg _
    have hg_sum : ∀ j, Summable (g j) := by
      intro j
      dsimp [g]
      split_ifs
      · exact hsum_tail j
      · exact hsum_l1 j
    have hp := summable_and_tsum_prod_pi g hg_nn hg_sum
    have hcongr : tailTerm r = fun z => ∏ j : Fin D, g j (z j) := funext (htail_eq r)
    rw [hcongr]
    refine ⟨hp.1, ?_⟩
    rw [hp.2]
    refine prod_le_prod_nn Finset.univ (fun j _ => tsum_nonneg (hg_nn j)) fun j _ => ?_
    dsimp [g]
    split_ifs
    · exact htail j
    · exact hl1 j
  let dom : (Fin D → ℤ) → ℝ := fun z =>
    16 * (∏ j : Fin D, ‖f j (z j)‖) + ∑ r : Fin D, tailTerm r z
  have hdom_sum : Summable dom :=
    (hbase.1.mul_left 16).add (summable_sum fun r _ => (htail_each r).1)
  have hpw_le : ∀ z : Fin D → ℤ,
      wD B hD z * ∏ j : Fin D, ‖f j (z j)‖ ≤ dom z := by
    intro z
    have hp_nn : 0 ≤ ∏ j : Fin D, ‖f j (z j)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    calc wD B hD z * ∏ j : Fin D, ‖f j (z j)‖
        ≤ (16 + ∑ r : Fin D, if B < |(z r : ℝ)| then w1 B (z r) else 0) *
            ∏ j : Fin D, ‖f j (z j)‖ :=
          mul_le_mul_of_nonneg_right (wD_le_sixteen_add_tails hB hD z) hp_nn
      _ = dom z := by
          dsimp [dom, tailTerm]
          rw [add_mul, Finset.sum_mul]
  have hpw_nn : ∀ z : Fin D → ℤ, 0 ≤ wD B hD z * ∏ j : Fin D, ‖f j (z j)‖ := fun z =>
    mul_nonneg (by unfold wD; positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hsum_lhs : Summable (fun z : Fin D → ℤ => wD B hD z * ∏ j : Fin D, ‖f j (z j)‖) :=
    Summable.of_nonneg_of_le hpw_nn hpw_le hdom_sum
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' z : Fin D → ℤ, wD B hD z * ∏ j : Fin D, ‖f j (z j)‖
      ≤ ∑' z : Fin D → ℤ, dom z := hsum_lhs.tsum_le_tsum hpw_le hdom_sum
    _ = 16 * (∑' z : Fin D → ℤ, ∏ j : Fin D, ‖f j (z j)‖) +
          ∑ r : Fin D, ∑' z : Fin D → ℤ, tailTerm r z := by
        dsimp [dom]
        rw [(hbase.1.mul_left 16).tsum_add (summable_sum fun r _ => (htail_each r).1),
            tsum_mul_left, Summable.tsum_finsetSum (fun r _ => (htail_each r).1)]
    _ ≤ 16 * (∏ j : Fin D, M j) + ∑ _r : Fin D, ∏ j : Fin D, M j := by
        refine add_le_add ?_ (Finset.sum_le_sum fun r _ => (htail_each r).2)
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [hbase.2]
        exact prod_le_prod_nn Finset.univ (fun j _ => tsum_nonneg fun _ => norm_nonneg _)
          fun j _ => hl1 j
    _ = (16 + (D : ℝ)) * ∏ j : Fin D, M j := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### Counterexamples Refuting Constant `16` (and Any Dimension-Independent Constant) -/

/-- **Defect #1 Counterexample (Universal for all `D ≥ 2`, `B ≥ 1`):**
the 2-point probability measure placing mass `13/16` at `0` and `3/16` at `2 B` has
1D weighted-`ℓ¹` norm identically equal to `16`, yet its `D`-fold product has weighted-`ℓ¹`
norm strictly above `27 > 16`. -/
theorem defect1_counterexample_gt_16 {D B : ℕ} (hD : 2 ≤ D) (hB : 1 ≤ B) :
    let p : ℤ → ℝ := fun z => if z = 0 then 13 / 16 else if z = 2 * (B : ℤ) then 3 / 16 else 0
    (∀ z, 0 ≤ p z) ∧
    (∑' z : ℤ, p z = 1) ∧
    (∑' z : ℤ, w1 (B : ℝ) z * p z = 16) ∧
    (16 < ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega : 0 < D) z * ∏ j : Fin D, p (z j)) := by
  dsimp only
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hne : (0 : ℤ) ≠ 2 * (B : ℤ) := by omega
  let p : ℤ → ℝ := fun z => if z = 0 then 13 / 16 else if z = 2 * (B : ℤ) then 3 / 16 else 0
  have hp_nn : ∀ z, 0 ≤ p z := fun z => by dsimp [p]; split_ifs <;> norm_num
  have hp_sum : ∑' z : ℤ, p z = 1 := by
    rw [tsum_eq_sum (s := ({0, 2 * (B : ℤ)} : Finset ℤ))]
    · rw [Finset.sum_pair hne]; simp [p, hne.symm]; norm_num
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [p, hz.1, hz.2]
  have hw1_sum : ∑' z : ℤ, w1 (B : ℝ) z * p z = 16 := by
    rw [tsum_eq_sum (s := ({0, 2 * (B : ℤ)} : Finset ℤ))]
    · rw [Finset.sum_pair hne]
      simp only [p, if_true, if_neg hne.symm, w1, Int.cast_zero, abs_zero, zero_div, add_zero,
        Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      rw [abs_of_pos (mul_pos two_pos hBpos), mul_div_cancel_right₀ _ (ne_of_gt hBpos)]
      norm_num
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [p, hz.1, hz.2]
  refine ⟨hp_nn, hp_sum, hw1_sum, ?_⟩
  let S : Finset (Fin D → ℤ) := Fintype.piFinset fun _ : Fin D => ({0, 2 * (B : ℤ)} : Finset ℤ)
  have hsupp : ∀ z : Fin D → ℤ, z ∉ S →
      wD (B : ℝ) (by omega : 0 < D) z * ∏ j : Fin D, p (z j) = 0 := by
    intro z hz
    simp only [S, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, not_forall,
      not_or] at hz
    rcases hz with ⟨j₀, h1, h2⟩
    have hp0 : p (z j₀) = 0 := by simp [p, h1, h2]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hp0, mul_zero]
  have hwD_eq : ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega : 0 < D) z * ∏ j : Fin D, p (z j) =
      81 - 80 * (13 / 16 : ℝ) ^ D := by
    rw [tsum_eq_sum hsupp]
    let z0 : Fin D → ℤ := fun _ => 0
    have hz0 : z0 ∈ S := by simp [S, z0, Fintype.mem_piFinset]
    have hval : ∀ z ∈ S,
        wD (B : ℝ) (by omega : 0 < D) z * ∏ j : Fin D, p (z j) =
          81 * (∏ j : Fin D, p (z j)) - if z = z0 then 80 * (∏ j : Fin D, p (z j)) else 0 := by
      intro z hz
      simp only [S, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      by_cases hzz : z = z0
      · subst hzz
        have hw : wD (B : ℝ) (by omega : 0 < D) z0 = 1 := by
          unfold wD
          have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              (fun j : Fin D => |(z0 j : ℝ)|) = 0 := by
            apply le_antisymm
            · exact Finset.sup'_le _ _ fun j _ => by simp [z0]
            · have := Finset.le_sup' (f := fun j : Fin D => |(z0 j : ℝ)|)
                (Finset.mem_univ ⟨0, by omega⟩)
              simpa [z0] using this
          rw [hsup]; norm_num
        rw [hw, if_pos rfl]; ring
      · have hex : ∃ j₀ : Fin D, z j₀ = 2 * (B : ℤ) := by
          by_contra hall
          push_neg at hall
          apply hzz
          funext j
          rcases hz j with h1 | h2
          · exact h1
          · exact absurd h2 (hall j)
        rcases hex with ⟨j₀, hj₀⟩
        have hw : wD (B : ℝ) (by omega : 0 < D) z = 81 := by
          unfold wD
          have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              (fun j : Fin D => |(z j : ℝ)|) = 2 * (B : ℝ) := by
            apply le_antisymm
            · refine Finset.sup'_le _ _ fun j _ => ?_
              rcases hz j with h1 | h2
              · simp [h1]
              · simp [h2, abs_of_pos hBpos]
            · have := Finset.le_sup' (f := fun j : Fin D => |(z j : ℝ)|) (Finset.mem_univ j₀)
              simpa [hj₀, abs_of_pos hBpos] using this
          rw [hsup, mul_div_cancel_right₀ _ (ne_of_gt hBpos)]
          norm_num
        rw [hw, if_neg hzz]; ring
    rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq' S z0, if_pos hz0]
    have hprod_one : ∑ z ∈ S, ∏ j : Fin D, p (z j) = 1 := by
      have hp_fin : ∑ x ∈ ({0, 2 * (B : ℤ)} : Finset ℤ), p x = 1 := by
        rw [Finset.sum_pair hne]; simp [p, hne.symm]; norm_num
      have := (Finset.prod_univ_sum (fun (_ : Fin D) => ({0, 2 * (B : ℤ)} : Finset ℤ))
        (fun _ x => p x)).symm
      rw [show (∏ _j : Fin D, ∑ x ∈ ({0, 2 * (B : ℤ)} : Finset ℤ), p x) = 1 by
        simp [hp_fin]] at this
      exact this
    have hz0_prob : ∏ j : Fin D, p (z0 j) = (13 / 16 : ℝ) ^ D := by
      have h : ∀ j : Fin D, p (z0 j) = (13 / 16 : ℝ) := fun j => by simp [z0, p]
      simp_rw [h]
      simp [Finset.prod_const, div_pow]
    rw [hprod_one, hz0_prob, mul_one]
  rw [hwD_eq]
  have hpow : (13 / 16 : ℝ) ^ D ≤ (13 / 16 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
  linarith

/-- **Linear `Ω(D)` Counterexample:** for every `D ≥ 18` and `B ≥ 1`, there exists an explicit
2-point probability measure with 1D weighted-`ℓ¹` norm `< 16` whose `D`-fold product has
weighted-`ℓ¹` norm strictly greater than `3 D`, refuting any dimension-independent prefactor. -/
theorem defect1_counterexample_linear_D {D B : ℕ} (hD : 18 ≤ D) (hB : 1 ≤ B) :
    ∃ p : ℤ → ℝ,
      (∀ z, 0 ≤ p z) ∧
      (∑' z : ℤ, p z = 1) ∧
      (∑' z : ℤ, w1 (B : ℝ) z * p z < 16) ∧
      (3 * (D : ℝ) < ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega : 0 < D) z * ∏ j : Fin D, p (z j)) := by
  -- Choose integer k with (k + 1)^4 ≤ 15 D < (k + 2)^4.
  have hex_k : ∃ k : ℕ, 3 ≤ k ∧ (k + 1) ^ 4 ≤ 15 * D ∧ 15 * D < (k + 2) ^ 4 := by
    have hfin : ∃ n : ℕ, 15 * D < (n + 2) ^ 4 := ⟨15 * D, by
      calc 15 * D < 15 * D + 2 := by omega
        _ ≤ (15 * D + 2) ^ 4 := Nat.le_self_pow (by norm_num) _⟩
    let k := Nat.find hfin
    have hk_hi : 15 * D < (k + 2) ^ 4 := Nat.find_spec hfin
    have hk_ge3 : 3 ≤ k := by
      by_contra hlt
      have hk_le2 : k ≤ 2 := by omega
      have : (k + 2) ^ 4 ≤ 256 := by
        calc (k + 2) ^ 4 ≤ 4 ^ 4 := Nat.pow_le_pow_left (by omega) 4
          _ = 256 := by norm_num
      omega
    have hk_lo : (k + 1) ^ 4 ≤ 15 * D := by
      have hpred : ¬ 15 * D < (k - 1 + 2) ^ 4 := Nat.find_min hfin (by omega)
      have heq : k - 1 + 2 = k + 1 := by omega
      rw [heq] at hpred
      omega
    exact ⟨k, hk_ge3, hk_lo, hk_hi⟩
  rcases hex_k with ⟨k, hk3, hk_lo, hk_hi⟩
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  let M : ℝ := ((k + 1 : ℕ) : ℝ) ^ 4
  have hM_le : M ≤ 15 * (D : ℝ) := by
    dsimp [M]; exact_mod_cast hk_lo
  -- Since k ≥ 3, (k + 2)/(k + 1) ≤ 5/4, so (k + 2)^4 ≤ (625/256) (k + 1)^4 < (5/2) M,
  -- hence 15 D < (5/2) M, i.e., 6 D < M!
  have hM_gt : 6 * (D : ℝ) < M := by
    have hrat : (k + 2 : ℝ) ≤ (5 / 4 : ℝ) * (k + 1 : ℝ) := by
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have hpow : ((k + 2 : ℝ)) ^ 4 ≤ (625 / 256 : ℝ) * M := by
      calc ((k + 2 : ℝ)) ^ 4
          ≤ ((5 / 4 : ℝ) * (k + 1 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hrat 4
        _ = (625 / 256 : ℝ) * M := by
            dsimp [M]; push_cast; ring
    have hhiR : 15 * (D : ℝ) < ((k + 2 : ℝ)) ^ 4 := by exact_mod_cast hk_hi
    linarith
  let z1 : ℤ := (k : ℤ) * (B : ℤ)
  have hz1_pos : (0 : ℤ) < z1 := by
    dsimp [z1]; exact mul_pos (by omega) (by omega)
  have hne : (0 : ℤ) ≠ z1 := ne_of_lt hz1_pos
  let p : ℤ → ℝ := fun z => if z = 0 then 1 - 1 / (D : ℝ) else if z = z1 then 1 / (D : ℝ) else 0
  have hp_nn : ∀ z, 0 ≤ p z := by
    intro z; dsimp [p]
    split_ifs
    · have : 1 / (D : ℝ) ≤ 1 := (div_le_one hDpos).mpr (by exact_mod_cast (by omega : 1 ≤ D))
      linarith
    · positivity
    · exact le_rfl
  have hp_sum : ∑' z : ℤ, p z = 1 := by
    rw [tsum_eq_sum (s := ({0, z1} : Finset ℤ))]
    · rw [Finset.sum_pair hne]; simp [p, hne.symm]
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [p, hz.1, hz.2]
  have hw1_z1 : w1 (B : ℝ) z1 = M := by
    unfold w1
    dsimp [z1, M]
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hBpos.le),
      mul_div_cancel_right₀ _ (ne_of_gt hBpos)]
    push_cast; ring
  have hw1_lt : ∑' z : ℤ, w1 (B : ℝ) z * p z < 16 := by
    rw [tsum_eq_sum (s := ({0, z1} : Finset ℤ))]
    · rw [Finset.sum_pair hne]
      simp only [p, if_true, if_neg hne.symm, hw1_z1]
      have hw0 : w1 (B : ℝ) 0 = 1 := by unfold w1; simp
      rw [hw0]
      have hdiv : M / (D : ℝ) ≤ 15 := (div_le_iff₀ hDpos).mpr hM_le
      have h1 : 1 * (1 - 1 / (D : ℝ)) + M * (1 / (D : ℝ)) = 1 + (M - 1) / (D : ℝ) := by ring
      rw [h1]
      have : (M - 1) / (D : ℝ) < 15 := by
        rw [div_lt_iff₀ hDpos]; linarith
      linarith
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [p, hz.1, hz.2]
  refine ⟨p, hp_nn, hp_sum, hw1_lt, ?_⟩
  let S : Finset (Fin D → ℤ) := Fintype.piFinset fun _ : Fin D => ({0, z1} : Finset ℤ)
  have hsupp : ∀ z : Fin D → ℤ, z ∉ S →
      wD (B : ℝ) (by omega : 0 < D) z * ∏ j : Fin D, p (z j) = 0 := by
    intro z hz
    simp only [S, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, not_forall,
      not_or] at hz
    rcases hz with ⟨j₀, h1, h2⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [p, h1, h2]), mul_zero]
  have hwD_eq : ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega : 0 < D) z * ∏ j : Fin D, p (z j) =
      M - (M - 1) * (1 - 1 / (D : ℝ)) ^ D := by
    rw [tsum_eq_sum hsupp]
    let z0 : Fin D → ℤ := fun _ => 0
    have hz0 : z0 ∈ S := by simp [S, z0, Fintype.mem_piFinset]
    have hval : ∀ z ∈ S,
        wD (B : ℝ) (by omega : 0 < D) z * ∏ j : Fin D, p (z j) =
          M * (∏ j : Fin D, p (z j)) - if z = z0 then (M - 1) * (∏ j : Fin D, p (z j)) else 0 := by
      intro z hz
      simp only [S, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      by_cases hzz : z = z0
      · subst hzz
        have hw : wD (B : ℝ) (by omega : 0 < D) z0 = 1 := by
          unfold wD
          have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              (fun j : Fin D => |(z0 j : ℝ)|) = 0 := by
            apply le_antisymm
            · exact Finset.sup'_le _ _ fun j _ => by simp [z0]
            · have := Finset.le_sup' (f := fun j : Fin D => |(z0 j : ℝ)|)
                (Finset.mem_univ ⟨0, by omega⟩)
              simpa [z0] using this
          rw [hsup]; norm_num
        rw [hw, if_pos rfl]; ring
      · have hex : ∃ j₀ : Fin D, z j₀ = z1 := by
          by_contra hall; push_neg at hall
          apply hzz; funext j
          rcases hz j with h1 | h2
          · exact h1
          · exact absurd h2 (hall j)
        rcases hex with ⟨j₀, hj₀⟩
        have hw : wD (B : ℝ) (by omega : 0 < D) z = M := by
          unfold wD
          have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              (fun j : Fin D => |(z j : ℝ)|) = (z1 : ℝ) := by
            apply le_antisymm
            · refine Finset.sup'_le _ _ fun j _ => ?_
              rcases hz j with h1 | h2
              · simp [h1]; exact_mod_cast hz1_pos.le
              · simp [h2, abs_of_pos (by exact_mod_cast hz1_pos : (0 : ℝ) < (z1 : ℝ))]
            · have := Finset.le_sup' (f := fun j : Fin D => |(z j : ℝ)|) (Finset.mem_univ j₀)
              simpa [hj₀, abs_of_pos (by exact_mod_cast hz1_pos : (0 : ℝ) < (z1 : ℝ))] using this
          rw [hsup, ← abs_of_pos (by exact_mod_cast hz1_pos : (0 : ℝ) < (z1 : ℝ))]
          exact hw1_z1
        rw [hw, if_neg hzz]; ring
    rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq' S z0, if_pos hz0]
    have hprod_one : ∑ z ∈ S, ∏ j : Fin D, p (z j) = 1 := by
      have hp_fin : ∑ x ∈ ({0, z1} : Finset ℤ), p x = 1 := by
        rw [Finset.sum_pair hne]; simp [p, hne.symm]
      have := (Finset.prod_univ_sum (fun (_ : Fin D) => ({0, z1} : Finset ℤ))
        (fun _ x => p x)).symm
      rw [show (∏ _j : Fin D, ∑ x ∈ ({0, z1} : Finset ℤ), p x) = 1 by simp [hp_fin]] at this
      exact this
    have hz0_prob : ∏ j : Fin D, p (z0 j) = (1 - 1 / (D : ℝ)) ^ D := by simp [z0, p]
    rw [hprod_one, hz0_prob, mul_one]
  rw [hwD_eq]
  have h1e : (1 - 1 / (D : ℝ)) ^ D ≤ 1 / 2 := by
    have h1 : 1 - 1 / (D : ℝ) ≤ Real.exp (-(1 / (D : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (D : ℝ)))]
    have hnn : 0 ≤ 1 - 1 / (D : ℝ) := by
      have : 1 / (D : ℝ) ≤ 1 := (div_le_one hDpos).mpr (by exact_mod_cast (by omega : 1 ≤ D))
      linarith
    have hpow : (1 - 1 / (D : ℝ)) ^ D ≤ Real.exp (-1) := by
      calc (1 - 1 / (D : ℝ)) ^ D
          ≤ (Real.exp (-(1 / (D : ℝ)))) ^ D := pow_le_pow_left₀ hnn h1 D
        _ = Real.exp ((D : ℝ) * (-(1 / (D : ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-1) := by field_simp [ne_of_gt hDpos]
    have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ two_pos ?_
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact le_trans hpow hexp_half
  have hM_gt1 : 1 < M := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    linarith
  have hbound : (1 / 2 : ℝ) * M ≤ M - (M - 1) * (1 - 1 / (D : ℝ)) ^ D := by nlinarith
  have h3D : 3 * (D : ℝ) < (1 / 2 : ℝ) * M := by linarith
  linarith

/-! ### Wasilkowski–Woźniakowski Accuracy-Level Smolyak Combination Formula & Bound -/

/-- Alternating binomial partial sum identity:
`∑_{k=0}^r (-1)^k C(D, k) = (-1)^r C(D - 1, r)` for all `D ≥ 1`, `r : ℕ`. -/
lemma alt_sum_choose (D r : ℕ) (hD : 1 ≤ D) :
    ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ k * (Nat.choose D k : ℂ) =
      (-1 : ℂ) ^ r * (Nat.choose (D - 1) r : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : Nat.choose D (r + 1) = Nat.choose (D - 1) r + Nat.choose (D - 1) (r + 1) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
      simpa [Nat.succ_eq_add_one] using Nat.choose_succ_succ d r
    rw [hpascal]
    push_cast
    ring

/-- Finite set of multi-indices `q ∈ ℕ^D` with `∑ j, q j = s`. -/
def simplexEq (D s : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D => Finset.range (s + 1)).filter (fun q => ∑ j : Fin D, q j = s)

/-- Finite set of multi-indices `q ∈ ℕ^D` with `∑ j, q j ≤ Q`. -/
def simplexLe (D Q : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D => Finset.range (Q + 1)).filter (fun q => ∑ j : Fin D, q j ≤ Q)

lemma mem_simplexEq {D s : ℕ} {q : Fin D → ℕ} :
    q ∈ simplexEq D s ↔ ∑ j : Fin D, q j = s := by
  simp only [simplexEq, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  have : q j ≤ ∑ i : Fin D, q i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

lemma mem_simplexLe {D Q : ℕ} {q : Fin D → ℕ} :
    q ∈ simplexLe D Q ↔ ∑ j : Fin D, q j ≤ Q := by
  simp only [simplexLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  have : q j ≤ ∑ i : Fin D, q i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Hockey-stick identity: `∑_{k=0}^s C(k + d, d) = C(s + d + 1, d + 1)`. -/
lemma sum_choose_hockey (d s : ℕ) :
    ∑ k ∈ Finset.range (s + 1), Nat.choose (k + d) d = Nat.choose (s + d + 1) (d + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show s + 1 + d + 1 = (s + d + 1) + 1 by omega,
        show s + 1 + d = s + d + 1 by omega,
        Nat.choose_succ_succ (s + d + 1) d, add_comm]

/-- Stars-and-bars cardinality: `|{q ∈ ℕ^D : |q|_1 = s}| = C(s + D - 1, D - 1)` for `D ≥ 1`. -/
theorem card_simplexEq {D s : ℕ} (hD : 1 ≤ D) :
    (simplexEq D s).card = Nat.choose (s + D - 1) (D - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  clear hD
  induction d generalizing s with
  | zero =>
    have : simplexEq 1 s = {fun _ => s} := by
      ext q
      simp only [mem_simplexEq, Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro h; funext j; fin_cases j; exact h
      · intro h; rw [h]
    simp [this]
  | succ d ih =>
    have hpart : (simplexEq (d + 2) s).card =
        ∑ k ∈ Finset.range (s + 1), (simplexEq (d + 1) (s - k)).card := by
      have hbi : (simplexEq (d + 2) s).card =
          ∑ k ∈ Finset.range (s + 1), ((simplexEq (d + 2) s).filter (fun q => q 0 = k)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext q
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_simplexEq]
          constructor
          · intro h
            have h0 : q 0 ≤ s := by
              rw [← h]
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
            exact ⟨q 0, by omega, h, rfl⟩
          · rintro ⟨_, _, h, _⟩; exact h
        · intro k₁ _ k₂ _ hne
          exact Finset.disjoint_left.mpr fun q h1 h2 => by
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            exact hne (by omega)
      rw [hbi]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.card_bij (fun q _ => fun j : Fin (d + 1) => q j.succ) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, mem_simplexEq] at hq
        rw [mem_simplexEq]
        have hs := hq.1
        rw [Fin.sum_univ_succ, hq.2] at hs
        omega
      · intro q₁ hq₁ q₂ hq₂ heq
        funext j
        cases j using Fin.cases with
        | zero =>
          rw [(Finset.mem_filter.mp hq₁).2, (Finset.mem_filter.mp hq₂).2]
        | succ j => exact congr_fun heq j
      · intro r hr
        rw [mem_simplexEq] at hr
        let q : Fin (d + 2) → ℕ := Fin.cons k r
        refine ⟨q, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_simplexEq, q, Fin.cons_zero]
          refine ⟨?_, trivial⟩
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · funext j; simp [q]
    rw [hpart]
    simp_rw [ih]
    have hrev :
        ∑ k ∈ Finset.range (s + 1), Nat.choose (s - k + (d + 1) - 1) (d + 1 - 1) =
          ∑ k ∈ Finset.range (s + 1), Nat.choose (k + d) d := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1 <;> omega
    rw [hrev, sum_choose_hockey]
    congr 1 <;> omega

/-- Difference operator `Δ_0 = A_0`, `Δ_{q+1} = A_{q+1} - A_q`. -/
def diffSeq (A : ℕ → ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0, z => A 0 z
  | q + 1, z => A (q + 1) z - A q z

/-- **Wasilkowski–Woźniakowski Accuracy-Level Combination Identity:**
exact algebraic equivalence between the hierarchical surplus sum over `|q|_1 ≤ Q` and the
boundary combination sum over `Q - (D - 1) ≤ |r|_1 ≤ Q`. -/
theorem smolyak_combination_identity {D : ℕ} (hD : 1 ≤ D) (Q : ℕ)
    (A : ℕ → ℤ → ℂ) (z : Fin D → ℤ) :
    ∑ q ∈ simplexLe D Q, ∏ j : Fin D, diffSeq A (q j) (z j) =
      ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
        (-1 : ℂ) ^ (Q - ∑ j : Fin D, r j) *
          (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℂ) *
          ∏ j : Fin D, A (r j) (z j) := by
  have hprod_expand : ∀ q : Fin D → ℕ,
      ∏ j : Fin D, diffSeq A (q j) (z j) =
        ∑ δ : Fin D → Bool,
          if ∀ j : Fin D, δ j = true → 1 ≤ q j then
            (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) *
              ∏ j : Fin D, A (q j - if δ j = true then 1 else 0) (z j)
          else 0 := by
    intro q
    have hfactor : ∀ j : Fin D,
        diffSeq A (q j) (z j) =
          ∑ b : Bool,
            if (b = true → 1 ≤ q j) then
              (if b = true then (-1 : ℂ) else 1) *
                A (q j - if b = true then 1 else 0) (z j)
            else 0 := by
      intro j
      cases hq : q j with
      | zero => simp [diffSeq, Fintype.sum_bool]
      | succ n => simp [diffSeq, Fintype.sum_bool]; ring
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    by_cases hall : ∀ j : Fin D, δ j = true → 1 ≤ q j
    · rw [if_pos hall]
      have h1 : ∀ j : Fin D,
          (if (δ j = true → 1 ≤ q j) then
            (if δ j = true then (-1 : ℂ) else 1) *
              A (q j - if δ j = true then 1 else 0) (z j)
           else 0) =
          (if δ j = true then (-1 : ℂ) else 1) *
            A (q j - if δ j = true then 1 else 0) (z j) := fun j => if_pos (hall j)
      simp_rw [h1]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    · rw [if_neg hall]
      push_neg at hall
      rcases hall with ⟨j₀, hj1, hj2⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [hj1, hj2]
  simp_rw [hprod_expand]
  rw [Finset.sum_comm]
  -- Reindex (δ, q) ↦ (δ, r) with q j = r j + (if δ j then 1 else 0).
  have hreindex :
      ∑ δ : Fin D → Bool, ∑ q ∈ simplexLe D Q,
        (if ∀ j : Fin D, δ j = true → 1 ≤ q j then
          (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) *
            ∏ j : Fin D, A (q j - if δ j = true then 1 else 0) (z j)
         else 0) =
      ∑ δ : Fin D → Bool, ∑ r ∈ simplexLe D Q,
        (if ∑ j : Fin D, r j + (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ Q then
          (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) *
            ∏ j : Fin D, A (r j) (z j)
         else 0) := by
    refine Finset.sum_congr rfl fun δ _ => ?_
    set kδ := (Finset.univ.filter fun j : Fin D => δ j = true).card
    have hsum_ind : ∀ r : Fin D → ℕ,
        ∑ j : Fin D, (r j + if δ j = true then 1 else 0) = (∑ j : Fin D, r j) + kδ := by
      intro r
      rw [Finset.sum_add_distrib]
      congr 1
      simp [kδ, Finset.sum_boole]
    rw [← Finset.sum_filter (p := fun q : Fin D → ℕ => ∀ j : Fin D, δ j = true → 1 ≤ q j),
        ← Finset.sum_filter (p := fun r : Fin D → ℕ => ∑ j : Fin D, r j + kδ ≤ Q)]
    refine Finset.sum_bij (fun q _ => fun j => q j - if δ j = true then 1 else 0) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, mem_simplexLe] at hq ⊢
      have hadd : (∑ j : Fin D, (q j - if δ j = true then 1 else 0)) + kδ = ∑ j : Fin D, q j := by
        rw [← hsum_ind]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hd : δ j = true
        · have := hq.2 j hd; simp [hd]; omega
        · simp [hd]
      omega
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_filter] at hq₁ hq₂
      funext j
      have hj := congr_fun heq j
      by_cases hd : δ j = true
      · have h1 := hq₁.2 j hd; have h2 := hq₂.2 j hd
        simp only [hd, ↓reduceIte] at hj; omega
      · simp only [hd, ↓reduceIte, Nat.sub_zero] at hj; exact hj
    · intro r hr
      simp only [Finset.mem_filter, mem_simplexLe] at hr
      let q : Fin D → ℕ := fun j => r j + if δ j = true then 1 else 0
      refine ⟨q, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_simplexLe, q]
        refine ⟨?_, ?_⟩
        · rw [hsum_ind r]; exact hr.2
        · intro j hd; simp [hd]
      · funext j; simp [q]
    · intro _ _; rfl
  rw [hreindex, Finset.sum_comm]
  have hcoeff : ∀ r ∈ simplexLe D Q,
      (∑ δ : Fin D → Bool,
        if ∑ j : Fin D, r j + (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ Q then
          (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) *
            ∏ j : Fin D, A (r j) (z j)
        else 0) =
      if Q - (D - 1) ≤ ∑ j : Fin D, r j then
        (-1 : ℂ) ^ (Q - ∑ j : Fin D, r j) *
          (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℂ) *
          ∏ j : Fin D, A (r j) (z j)
      else 0 := by
    intro r hr
    have hs_le : ∑ j : Fin D, r j ≤ Q := mem_simplexLe.mp hr
    set m := Q - ∑ j : Fin D, r j
    have hfactor :
        (∑ δ : Fin D → Bool,
          if ∑ j : Fin D, r j + (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ Q then
            (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) *
              ∏ j : Fin D, A (r j) (z j)
          else 0) =
        (∑ δ : Fin D → Bool,
          if (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ m then
            (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card)
          else 0) * ∏ j : Fin D, A (r j) (z j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun δ _ => ?_
      have hiff : ∑ j : Fin D, r j + (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ Q ↔
          (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ m := by omega
      simp [hiff]
    rw [hfactor]
    have hgroup :
        (∑ δ : Fin D → Bool,
          if (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ m then
            (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card)
          else 0) =
        ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * (Nat.choose D k : ℂ) := by
      rw [← Finset.sum_filter]
      have hbi :
          ∑ δ ∈ Finset.univ.filter (fun δ : Fin D → Bool =>
              (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ m),
            (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) =
          ∑ k ∈ Finset.range (m + 1),
            ∑ δ ∈ Finset.univ.filter (fun δ : Fin D → Bool =>
                (Finset.univ.filter fun j : Fin D => δ j = true).card = k),
              (-1 : ℂ) ^ k := by
        have hpart :
            Finset.univ.filter (fun δ : Fin D → Bool =>
                (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ m) =
              (Finset.range (m + 1)).biUnion (fun k =>
                Finset.univ.filter (fun δ : Fin D → Bool =>
                  (Finset.univ.filter fun j : Fin D => δ j = true).card = k)) := by
          ext δ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_range]
          constructor
          · intro h; exact ⟨_, by omega, rfl⟩
          · rintro ⟨k, hk, h⟩; omega
        rw [hpart, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun δ hδ => by rw [(Finset.mem_filter.mp hδ).2]
        · intro k₁ _ k₂ _ hne
          exact Finset.disjoint_left.mpr fun δ h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbi]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hcard_eq : (Finset.univ.filter fun δ : Fin D → Bool =>
          (Finset.univ.filter fun j : Fin D => δ j = true).card = k).card =
          (Finset.powersetCard k (Finset.univ : Finset (Fin D))).card := by
        refine Finset.card_bij
          (fun δ _ => Finset.univ.filter fun j : Fin D => δ j = true) ?_ ?_ ?_
        · intro δ hδ
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hδ).2⟩
        · intro δ₁ _ δ₂ _ heq
          funext j
          have := Finset.ext_iff.mp heq j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases h1 : δ₁ j <;> cases h2 : δ₂ j <;> simp_all
        · intro s hs
          refine ⟨fun j => decide (j ∈ s), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
            convert (Finset.mem_powersetCard.mp hs).2 using 2
            ext j; simp
          · ext j; simp
      rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hgroup, alt_sum_choose D m hD]
    by_cases hcond : Q - (D - 1) ≤ ∑ j : Fin D, r j
    · rw [if_pos hcond]
    · rw [if_neg hcond]
      have hlt : D - 1 < m := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_filter]

/-- Exact Smolyak weight-norm multiplier identity via stars-and-bars. -/
theorem smolyak_weight_multiplier_eq {D : ℕ} (hD : 1 ≤ D) (Q : ℕ) :
    ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
      Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) =
    ∑ s ∈ Finset.Icc (Q - (D - 1)) Q,
      Nat.choose (s + D - 1) (D - 1) * Nat.choose (D - 1) (Q - s) := by
  have hbi :
      (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j) =
        (Finset.Icc (Q - (D - 1)) Q).biUnion (fun s => simplexEq D s) := by
    ext r
    simp only [Finset.mem_filter, mem_simplexLe, Finset.mem_biUnion, Finset.mem_Icc, mem_simplexEq]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨∑ j, r j, ⟨h2, h1⟩, rfl⟩
    · rintro ⟨s, ⟨h1, h2⟩, heq⟩; rw [heq]; exact ⟨h2, h1⟩
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    have : ∀ r ∈ simplexEq D s, Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) =
        Nat.choose (D - 1) (Q - s) := fun r hr => by rw [mem_simplexEq.mp hr]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, card_simplexEq hD]
  · intro s₁ _ s₂ _ hne
    exact Finset.disjoint_left.mpr fun r h1 h2 =>
      hne ((mem_simplexEq.mp h1).symm.trans (mem_simplexEq.mp h2))

/-- Elementary tail bound for the Smolyak binomial-geometric series:
for `D ≥ 1`, `Q : ℕ`, `0 ≤ ρ`, and `ρ * (Q + D + 1) / (Q + 2) ≤ 1/2`,
`∑' t : ℕ, C(Q + 1 + t + D - 1, D - 1) * ρ^(Q + 1 + t) ≤ 2 * C(Q + D, D - 1) * ρ^(Q + 1)`. -/
theorem smolyak_binomial_tail_le {D Q : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ) ≤ 1 / 2) :
    Summable (fun t : ℕ => (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * ρ ^ (Q + 1 + t)) ∧
    ∑' t : ℕ, (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * ρ ^ (Q + 1 + t) ≤
      2 * (Nat.choose (Q + D) (D - 1) : ℝ) * ρ ^ (Q + 1) := by
  let a : ℕ → ℝ := fun t => (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * ρ ^ (Q + 1 + t)
  have hstep : ∀ t : ℕ, a (t + 1) ≤ (1 / 2 : ℝ) * a t := by
    intro t
    have hbin_mul :
        Nat.choose (Q + 1 + (t + 1) + D - 1) (D - 1) * (Q + t + 2) =
          Nat.choose (Q + 1 + t + D - 1) (D - 1) * (Q + t + D + 1) := by
      have h1 : Q + 1 + (t + 1) + D - 1 = (Q + 1 + t + D - 1) + 1 := by omega
      have h2 : Q + 1 + t + D - 1 - (D - 1) + 1 = Q + t + 2 := by omega
      have h3 : Q + 1 + t + D - 1 + 1 = Q + t + D + 1 := by omega
      rw [h1]
      have hsym : (Q + 1 + t + D - 1 + 1) * Nat.choose (Q + 1 + t + D - 1) (D - 1) =
          Nat.choose (Q + 1 + t + D - 1 + 1) (D - 1) * (Q + 1 + t + D - 1 + 1 - (D - 1)) := by
        set n := Q + 1 + t + D - 1
        set m := n - (D - 1)
        have hm1 : n + 1 - (D - 1) = m + 1 := by omega
        have h1' : Nat.choose (n + 1) (D - 1) = Nat.choose (n + 1) (m + 1) := by
          have := Nat.choose_symm (by omega : m + 1 ≤ n + 1)
          rwa [show n + 1 - (m + 1) = D - 1 by omega] at this
        have h2' : Nat.choose n (D - 1) = Nat.choose n m := by
          have := Nat.choose_symm (by omega : m ≤ n)
          rwa [show n - m = D - 1 by omega] at this
        rw [hm1, h1', h2', mul_comm (Nat.choose (n + 1) (m + 1)) (m + 1)]
        have := Nat.add_one_mul_choose_eq n m
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this
      have h4 : Q + 1 + t + D - 1 + 1 - (D - 1) = Q + t + 2 := by omega
      rw [h4] at hsym
      rw [h3]
      rw [mul_comm (Q + 1 + t + D - 1 + 1)] at hsym
      rw [h3] at hsym
      exact hsym.symm
    have hbin_le :
        (Nat.choose (Q + 1 + (t + 1) + D - 1) (D - 1) : ℝ) ≤
          (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) *
            (((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ)) := by
      have hden1 : (0 : ℝ) < ((Q + t + 2 : ℕ) : ℝ) := by positivity
      have hden2 : (0 : ℝ) < ((Q + 2 : ℕ) : ℝ) := by positivity
      have hmulR :
          (Nat.choose (Q + 1 + (t + 1) + D - 1) (D - 1) : ℝ) * ((Q + t + 2 : ℕ) : ℝ) =
            (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * ((Q + t + D + 1 : ℕ) : ℝ) := by
        exact_mod_cast hbin_mul
      have hfrac : ((Q + t + D + 1 : ℕ) : ℝ) / ((Q + t + 2 : ℕ) : ℝ) ≤
          ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hden1 hden2]
        push_cast
        have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        nlinarith
      calc (Nat.choose (Q + 1 + (t + 1) + D - 1) (D - 1) : ℝ)
          = (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) *
              (((Q + t + D + 1 : ℕ) : ℝ) / ((Q + t + 2 : ℕ) : ℝ)) := by
            rw [mul_div_assoc', ← hmulR, mul_div_cancel_right₀ _ (ne_of_gt hden1)]
        _ ≤ (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) *
              (((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
    calc a (t + 1)
        = (Nat.choose (Q + 1 + (t + 1) + D - 1) (D - 1) : ℝ) * (ρ * ρ ^ (Q + 1 + t)) := by
          dsimp [a]; rw [show Q + 1 + (t + 1) = (Q + 1 + t) + 1 by omega, pow_succ]; ring
      _ ≤ (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) *
            (((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ)) * (ρ * ρ ^ (Q + 1 + t)) := by
          gcongr
      _ = (ρ * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ)) * a t := by
          dsimp [a]; ring
      _ ≤ (1 / 2 : ℝ) * a t := by
          have ha_nn : 0 ≤ a t := by dsimp [a]; positivity
          exact mul_le_mul_of_nonneg_right hρ ha_nn
  have hgeom_le : ∀ t : ℕ, a t ≤ a 0 * (1 / 2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc a (t + 1) ≤ (1 / 2 : ℝ) * a t := hstep t
        _ ≤ (1 / 2 : ℝ) * (a 0 * (1 / 2 : ℝ) ^ t) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = a 0 * (1 / 2 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
  have hgeom_sum : Summable (fun t : ℕ => a 0 * (1 / 2 : ℝ) ^ t) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (a 0)
  have hsum : Summable a :=
    Summable.of_nonneg_of_le (fun t => by dsimp [a]; positivity) hgeom_le hgeom_sum
  refine ⟨hsum, ?_⟩
  calc ∑' t : ℕ, a t
      ≤ ∑' t : ℕ, a 0 * (1 / 2 : ℝ) ^ t := hsum.tsum_le_tsum hgeom_le hgeom_sum
    _ = a 0 * ∑' t : ℕ, (1 / 2 : ℝ) ^ t := tsum_mul_left
    _ = a 0 * 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ = 2 * (Nat.choose (Q + D) (D - 1) : ℝ) * ρ ^ (Q + 1) := by
        dsimp [a]
        rw [show Q + 1 + 0 + D - 1 = Q + D by omega, show Q + 1 + 0 = Q + 1 by omega]
        ring

/-- **Patched `(16 + D)` Smolyak Error Bound (Finite-Tail Form):**
given 1D weighted-`ℓ¹` error bounds `‖A_{1, q} - I_1‖_{ℓ¹_{w_1}} ≤ B e^{-β(q+1)}` (with `I_1 = 1_{{0, …, B-1}}`),
for every `q : Fin D → ℕ`, the hierarchical surplus `⨂_j Δ_{q_j}` satisfies the patched
`(16 + D)` bound, and summing over all omitted shells `Q < |q|_1 ≤ Q_max` satisfies:
`‖A_Sm(Q_max) - A_Sm(Q)‖_{ℓ¹_{w_D}} ≤ 2 (16 + D) (B (1 + e^{-β}))^D C(Q + D, D - 1) e^{-β(Q+1)}`. -/
theorem smolyak_error_bound_patched {B D : ℕ} (hB : 1 ≤ B) (hD : 1 ≤ D)
    {β : ℝ} (hβ : 0 < β) (Q Q_max : ℕ)
    (A : ℕ → ℤ → ℂ)
    (hsum_err : ∀ q : ℕ, Summable (fun x : ℤ =>
      w1 (B : ℝ) x * ‖A q x - (if 0 ≤ x ∧ x < (B : ℤ) then (1 : ℂ) else 0)‖))
    (herr : ∀ q : ℕ, ∑' x : ℤ,
      w1 (B : ℝ) x * ‖A q x - (if 0 ≤ x ∧ x < (B : ℤ) then (1 : ℂ) else 0)‖ ≤
      (B : ℝ) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)))
    (hρ : Real.exp (-β) * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ) ≤ 1 / 2) :
    (∀ q : Fin D → ℕ,
      Summable (fun z : Fin D → ℤ => wD (B : ℝ) (by omega : 0 < D) z *
        ∏ j : Fin D, ‖diffSeq A (q j) (z j)‖) ∧
      ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega : 0 < D) z *
        ∏ j : Fin D, ‖diffSeq A (q j) (z j)‖ ≤
        (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D *
          Real.exp (-β * ((∑ j : Fin D, q j : ℕ) : ℝ))) ∧
    ∑ q ∈ (simplexLe D Q_max).filter (fun q => Q < ∑ j : Fin D, q j),
      (∑' z : Fin D → ℤ, wD (B : ℝ) (by omega : 0 < D) z *
        ∏ j : Fin D, ‖diffSeq A (q j) (z j)‖) ≤
      2 * (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D *
        (Nat.choose (Q + D) (D - 1) : ℝ) * Real.exp (-β * ((Q + 1 : ℕ) : ℝ)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  let I1 : ℤ → ℂ := fun x => if 0 ≤ x ∧ x < (B : ℤ) then 1 else 0
  have hI1_supp : ∀ x : ℤ, B < |(x : ℝ)| → I1 x = 0 := by
    intro x hx
    dsimp [I1]
    split_ifs with h
    · have : |(x : ℝ)| ≤ (B : ℝ) := by
        rw [abs_of_nonneg (by exact_mod_cast h.1)]
        exact_mod_cast h.2.le
      linarith
    · rfl
  have hI1_l1 : ∑' x : ℤ, ‖I1 x‖ = (B : ℝ) := by
    rw [tsum_eq_sum (s := Finset.Ico (0 : ℤ) (B : ℤ))]
    · have hval : ∀ x ∈ Finset.Ico (0 : ℤ) (B : ℤ), ‖I1 x‖ = 1 := by
        intro x hx; simp only [Finset.mem_Ico] at hx; simp [I1, hx.1, hx.2]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, Int.card_Ico, sub_zero,
          Int.toNat_natCast, nsmul_eq_mul, mul_one]
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      simp [I1, hx]
  have hI1_sum_l1 : Summable (fun x : ℤ => ‖I1 x‖) :=
    summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) (B : ℤ)) fun x hx => by
      simp only [Finset.mem_Ico] at hx; simp [I1, hx]
  have hE_sum_l1 : ∀ q : ℕ, Summable (fun x : ℤ => ‖A q x - I1 x‖) := fun q =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun x => le_mul_of_one_le_left (norm_nonneg _) (one_le_w1 hBpos x)) (hsum_err q)
  have hE_l1 : ∀ q : ℕ, ∑' x : ℤ, ‖A q x - I1 x‖ ≤ (B : ℝ) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) :=
    fun q => le_trans
      ((hE_sum_l1 q).tsum_le_tsum
        (fun x => le_mul_of_one_le_left (norm_nonneg _) (one_le_w1 hBpos x)) (hsum_err q))
      (herr q)
  -- Per-level bounds for Δ_q (including q = 0!).
  have hΔ : ∀ q : ℕ,
      let Mq := (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * (q : ℝ))
      0 ≤ Mq ∧
      Summable (fun x : ℤ => ‖diffSeq A q x‖) ∧
      Summable (fun x : ℤ => if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖diffSeq A q x‖ else 0) ∧
      ∑' x : ℤ, ‖diffSeq A q x‖ ≤ Mq ∧
      ∑' x : ℤ, (if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖diffSeq A q x‖ else 0) ≤ Mq := by
    intro q
    dsimp only
    have hMq_nn : 0 ≤ (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * (q : ℝ)) := by positivity
    cases q with
    | zero =>
      have hpw_l1 : ∀ x : ℤ, ‖A 0 x‖ ≤ ‖I1 x‖ + ‖A 0 x - I1 x‖ := fun x => by
        simpa [add_sub_cancel] using norm_add_le (I1 x) (A 0 x - I1 x)
      have hs_l1 : Summable (fun x : ℤ => ‖A 0 x‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpw_l1 (hI1_sum_l1.add (hE_sum_l1 0))
      have hpw_t : ∀ x : ℤ,
          (if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖A 0 x‖ else 0) ≤
            w1 (B : ℝ) x * ‖A 0 x - I1 x‖ := by
        intro x
        split_ifs with hgt
        · rw [hI1_supp x hgt, sub_zero]
        · exact mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _)
      have hs_t : Summable (fun x : ℤ =>
          if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖A 0 x‖ else 0) :=
        Summable.of_nonneg_of_le
          (fun x => by split_ifs; exact mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _); exact le_rfl)
          hpw_t (hsum_err 0)
      have hb_l1 : ∑' x : ℤ, ‖A 0 x‖ ≤
          (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * (0 : ℝ)) := by
        calc ∑' x : ℤ, ‖A 0 x‖
            ≤ ∑' x : ℤ, (‖I1 x‖ + ‖A 0 x - I1 x‖) :=
              hs_l1.tsum_le_tsum hpw_l1 (hI1_sum_l1.add (hE_sum_l1 0))
          _ = (∑' x : ℤ, ‖I1 x‖) + ∑' x : ℤ, ‖A 0 x - I1 x‖ :=
              hI1_sum_l1.tsum_add (hE_sum_l1 0)
          _ ≤ (B : ℝ) + (B : ℝ) * Real.exp (-β * 1) := by
              rw [hI1_l1]; have := hE_l1 0; push_cast at this; linarith
          _ = (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * (0 : ℝ)) := by simp; ring
      have hb_t : ∑' x : ℤ, (if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖A 0 x‖ else 0) ≤
          (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * (0 : ℝ)) := by
        calc _ ≤ ∑' x : ℤ, w1 (B : ℝ) x * ‖A 0 x - I1 x‖ :=
              hs_t.tsum_le_tsum hpw_t (hsum_err 0)
          _ ≤ (B : ℝ) * Real.exp (-β * 1) := by simpa using herr 0
          _ ≤ (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * (0 : ℝ)) := by
              simp; nlinarith
      exact ⟨hMq_nn, hs_l1, hs_t, hb_l1, hb_t⟩
    | succ q =>
      have hpw_w : ∀ x : ℤ,
          w1 (B : ℝ) x * ‖A (q + 1) x - A q x‖ ≤
            w1 (B : ℝ) x * ‖A (q + 1) x - I1 x‖ + w1 (B : ℝ) x * ‖A q x - I1 x‖ := by
        intro x
        have heq : A (q + 1) x - A q x = (A (q + 1) x - I1 x) - (A q x - I1 x) := by ring
        rw [heq, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (w1_nonneg hBpos x)
      have hs_w : Summable (fun x : ℤ => w1 (B : ℝ) x * ‖A (q + 1) x - A q x‖) :=
        Summable.of_nonneg_of_le
          (fun x => mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _))
          hpw_w ((hsum_err (q + 1)).add (hsum_err q))
      have hb_w : ∑' x : ℤ, w1 (B : ℝ) x * ‖A (q + 1) x - A q x‖ ≤
          (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) := by
        calc _ ≤ ∑' x : ℤ, (w1 (B : ℝ) x * ‖A (q + 1) x - I1 x‖ +
                w1 (B : ℝ) x * ‖A q x - I1 x‖) :=
              hs_w.tsum_le_tsum hpw_w ((hsum_err (q + 1)).add (hsum_err q))
          _ = (∑' x : ℤ, w1 (B : ℝ) x * ‖A (q + 1) x - I1 x‖) +
                ∑' x : ℤ, w1 (B : ℝ) x * ‖A q x - I1 x‖ :=
              (hsum_err (q + 1)).tsum_add (hsum_err q)
          _ ≤ (B : ℝ) * Real.exp (-β * ((q + 2 : ℕ) : ℝ)) +
                (B : ℝ) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) :=
              add_le_add (herr (q + 1)) (herr q)
          _ = (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) := by
              have hexp : Real.exp (-β * ((q + 2 : ℕ) : ℝ)) =
                  Real.exp (-β) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              rw [hexp]; ring
      have hs_l1 : Summable (fun x : ℤ => ‖A (q + 1) x - A q x‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun x => le_mul_of_one_le_left (norm_nonneg _) (one_le_w1 hBpos x)) hs_w
      have hs_t : Summable (fun x : ℤ =>
          if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖A (q + 1) x - A q x‖ else 0) :=
        Summable.of_nonneg_of_le
          (fun x => by split_ifs; exact mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _); exact le_rfl)
          (fun x => by split_ifs; exact le_rfl; exact mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _))
          hs_w
      have hb_l1 : ∑' x : ℤ, ‖A (q + 1) x - A q x‖ ≤
          (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) :=
        le_trans (hs_l1.tsum_le_tsum
          (fun x => le_mul_of_one_le_left (norm_nonneg _) (one_le_w1 hBpos x)) hs_w) hb_w
      have hb_t : ∑' x : ℤ,
          (if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖A (q + 1) x - A q x‖ else 0) ≤
          (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) :=
        le_trans (hs_t.tsum_le_tsum
          (fun x => by split_ifs; exact le_rfl; exact mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _))
          hs_w) hb_w
      exact ⟨hMq_nn, hs_l1, hs_t, hb_l1, hb_t⟩
  have hterm : ∀ q : Fin D → ℕ,
      Summable (fun z : Fin D → ℤ => wD (B : ℝ) (by omega : 0 < D) z *
        ∏ j : Fin D, ‖diffSeq A (q j) (z j)‖) ∧
      ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega : 0 < D) z *
        ∏ j : Fin D, ‖diffSeq A (q j) (z j)‖ ≤
        (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D *
          Real.exp (-β * ((∑ j : Fin D, q j : ℕ) : ℝ)) := by
    intro q
    have hp := tensor_weighted_l1_le_sixteen_add_D hBpos (by omega : 0 < D)
      (fun j x => diffSeq A (q j) x)
      (fun j => (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * (q j : ℝ)))
      (fun j => (hΔ (q j)).1)
      (fun j => (hΔ (q j)).2.1)
      (fun j => (hΔ (q j)).2.2.1)
      (fun j => (hΔ (q j)).2.2.2.1)
      (fun j => (hΔ (q j)).2.2.2.2)
    refine ⟨hp.1, le_trans hp.2 (le_of_eq ?_)⟩
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum]
    push_cast
    ring
  refine ⟨hterm, ?_⟩
  set C := (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  calc ∑ q ∈ (simplexLe D Q_max).filter (fun q => Q < ∑ j : Fin D, q j),
        (∑' z : Fin D → ℤ, wD (B : ℝ) (by omega : 0 < D) z *
          ∏ j : Fin D, ‖diffSeq A (q j) (z j)‖)
      ≤ ∑ q ∈ (simplexLe D Q_max).filter (fun q => Q < ∑ j : Fin D, q j),
          C * Real.exp (-β * ((∑ j : Fin D, q j : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun q _ => (hterm q).2
    _ = C * ∑ s ∈ Finset.Icc (Q + 1) Q_max,
          (Nat.choose (s + D - 1) (D - 1) : ℝ) * (Real.exp (-β)) ^ s := by
        have hbi : (simplexLe D Q_max).filter (fun q => Q < ∑ j : Fin D, q j) =
            (Finset.Icc (Q + 1) Q_max).biUnion (fun s => simplexEq D s) := by
          ext q
          simp only [Finset.mem_filter, mem_simplexLe, Finset.mem_biUnion,
            Finset.mem_Icc, mem_simplexEq]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨∑ j, q j, ⟨by omega, h1⟩, rfl⟩
          · rintro ⟨s, ⟨h1, h2⟩, heq⟩; rw [heq]; exact ⟨h2, by omega⟩
        rw [hbi, Finset.sum_biUnion]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hval : ∀ q ∈ simplexEq D s,
              C * Real.exp (-β * ((∑ j : Fin D, q j : ℕ) : ℝ)) = C * (Real.exp (-β)) ^ s := by
            intro q hq
            rw [mem_simplexEq.mp hq, ← Real.exp_nat_mul]
            congr 2; ring
          rw [Finset.sum_congr rfl hval, Finset.sum_const, card_simplexEq hD, nsmul_eq_mul]
          ring
        · intro s₁ _ s₂ _ hne
          exact Finset.disjoint_left.mpr fun q h1 h2 =>
            hne ((mem_simplexEq.mp h1).symm.trans (mem_simplexEq.mp h2))
    _ ≤ C * ∑' t : ℕ, (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) *
          (Real.exp (-β)) ^ (Q + 1 + t) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_nn
        have htail := (smolyak_binomial_tail_le hD (Real.exp_pos (-β)).le hρ).1
        have hlen : (Finset.Icc (Q + 1) Q_max).card ≤ Q_max + 1 := by simp; omega
        let S : Finset ℕ := (Finset.Icc (Q + 1) Q_max).image (fun s => s - (Q + 1))
        calc ∑ s ∈ Finset.Icc (Q + 1) Q_max,
              (Nat.choose (s + D - 1) (D - 1) : ℝ) * (Real.exp (-β)) ^ s
            = ∑ t ∈ S, (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) *
                (Real.exp (-β)) ^ (Q + 1 + t) := by
              refine Finset.sum_bij (fun s _ => s - (Q + 1)) ?_ ?_ ?_ ?_
              · intro s hs; exact Finset.mem_image_of_mem _ hs
              · intro s₁ hs₁ s₂ hs₂ heq
                simp only [Finset.mem_Icc] at hs₁ hs₂; omega
              · intro t ht
                rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
                exact ⟨s, hs, rfl⟩
              · intro s hs
                simp only [Finset.mem_Icc] at hs
                rw [show Q + 1 + (s - (Q + 1)) = s by omega]
          _ ≤ ∑' t : ℕ, (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) *
                (Real.exp (-β)) ^ (Q + 1 + t) :=
              htail.sum_le_tsum S (fun _ _ => by positivity)
    _ ≤ C * (2 * (Nat.choose (Q + D) (D - 1) : ℝ) * (Real.exp (-β)) ^ (Q + 1)) :=
        mul_le_mul_of_nonneg_left
          (smolyak_binomial_tail_le hD (Real.exp_pos (-β)).le hρ).2 hC_nn
    _ = 2 * C * (Nat.choose (Q + D) (D - 1) : ℝ) * Real.exp (-β * ((Q + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul]
        have heq : ((Q + 1 : ℕ) : ℝ) * (-β) = -β * ((Q + 1 : ℕ) : ℝ) := by ring
        rw [heq]; ring
    _ = 2 * (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D *
          (Nat.choose (Q + D) (D - 1) : ℝ) * Real.exp (-β * ((Q + 1 : ℕ) : ℝ)) := by
        dsimp [C]; ring

/-! ### Full Tensor-Product Weighted-`ℓ¹` Bounds -/

/-- Exact weighted-`ℓ¹` expansion bound for a full tensor product `A_1^{⊗ D} - I_1^{⊗ D}`:
`‖A_1^{⊗ D} - I_1^{⊗ D}‖_{ℓ¹_{w_D}} ≤ 16 ((B + ε_1)^D - B^D) + D ε_1 (B + ε_1)^{D-1}`. -/
theorem tensor_product_weighted_l1_bound {B D : ℕ} (hB : 1 ≤ B) (hD : 1 ≤ D)
    {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (A₁ : ℤ → ℂ)
    (hsum_err : Summable (fun x : ℤ =>
      w1 (B : ℝ) x * ‖A₁ x - (if 0 ≤ x ∧ x < (B : ℤ) then (1 : ℂ) else 0)‖))
    (herr : ∑' x : ℤ,
      w1 (B : ℝ) x * ‖A₁ x - (if 0 ≤ x ∧ x < (B : ℤ) then (1 : ℂ) else 0)‖ ≤ ε₁) :
    let I₁ : ℤ → ℂ := fun x => if 0 ≤ x ∧ x < (B : ℤ) then 1 else 0
    ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega : 0 < D) z *
      ‖(∏ j : Fin D, A₁ (z j)) - (∏ j : Fin D, I₁ (z j))‖ ≤
      16 * (((B : ℝ) + ε₁) ^ D - (B : ℝ) ^ D) +
        (D : ℝ) * ε₁ * ((B : ℝ) + ε₁) ^ (D - 1) := by
  dsimp only
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  let I₁ : ℤ → ℂ := fun x => if 0 ≤ x ∧ x < (B : ℤ) then 1 else 0
  let E₁ : ℤ → ℂ := fun x => A₁ x - I₁ x
  have hI1_sum : Summable (fun x : ℤ => ‖I₁ x‖) :=
    summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) (B : ℤ)) fun x hx => by
      simp only [Finset.mem_Ico] at hx; simp [I₁, hx]
  have hI1_l1 : ∑' x : ℤ, ‖I₁ x‖ = (B : ℝ) := by
    rw [tsum_eq_sum (s := Finset.Ico (0 : ℤ) (B : ℤ))]
    · have hval : ∀ x ∈ Finset.Ico (0 : ℤ) (B : ℤ), ‖I₁ x‖ = 1 := fun x hx => by
        simp only [Finset.mem_Ico] at hx; simp [I₁, hx.1, hx.2]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, Int.card_Ico, sub_zero,
          Int.toNat_natCast, nsmul_eq_mul, mul_one]
    · intro x hx; simp only [Finset.mem_Ico] at hx; simp [I₁, hx]
  have hE1_sum_l1 : Summable (fun x : ℤ => ‖E₁ x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun x => le_mul_of_one_le_left (norm_nonneg _) (one_le_w1 hBpos x)) hsum_err
  have hE1_l1 : ∑' x : ℤ, ‖E₁ x‖ ≤ ε₁ :=
    le_trans (hE1_sum_l1.tsum_le_tsum
      (fun x => le_mul_of_one_le_left (norm_nonneg _) (one_le_w1 hBpos x)) hsum_err) herr
  have hI1_tail : ∀ x : ℤ, (B : ℝ) < |(x : ℝ)| → I₁ x = 0 := fun x hx => by
    dsimp [I₁]
    split_ifs with h
    · have : |(x : ℝ)| ≤ (B : ℝ) := by
        rw [abs_of_nonneg (by exact_mod_cast h.1)]; exact_mod_cast h.2.le
      linarith
    · rfl
  -- Expand ∏ (I₁ + E₁) - ∏ I₁ over nonempty subsets S ⊆ Fin D.
  let termS : Finset (Fin D) → (Fin D → ℤ) → ℝ := fun S z =>
    wD (B : ℝ) (by omega : 0 < D) z *
      ∏ j : Fin D, (if j ∈ S then ‖E₁ (z j)‖ else ‖I₁ (z j)‖)
  have hpw : ∀ z : Fin D → ℤ,
      wD (B : ℝ) (by omega : 0 < D) z *
        ‖(∏ j : Fin D, A₁ (z j)) - (∏ j : Fin D, I₁ (z j))‖ ≤
      ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅, termS S z := by
    intro z
    have hsub_eq : (∏ j : Fin D, A₁ (z j)) - (∏ j : Fin D, I₁ (z j)) =
        ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅,
          ∏ j : Fin D, (if j ∈ S then E₁ (z j) else I₁ (z j)) := by
      have hexp : ∏ j : Fin D, (E₁ (z j) + I₁ (z j)) =
          ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset,
            ∏ j : Fin D, (if j ∈ S then E₁ (z j) else I₁ (z j)) := by
        rw [Fintype.prod_add]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        have h1 : ∏ j ∈ Finset.univ \ S, (if j ∈ S then E₁ (z j) else I₁ (z j)) =
            ∏ j ∈ Finset.univ \ S, I₁ (z j) :=
          Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_sdiff.mp hj).2]
        have h2 : ∏ j ∈ S, (if j ∈ S then E₁ (z j) else I₁ (z j)) =
            ∏ j ∈ S, E₁ (z j) :=
          Finset.prod_congr rfl fun j hj => by rw [if_pos hj]
        rw [h1, h2, mul_comm, Finset.compl_eq_univ_sdiff]
      have hA : ∀ j : Fin D, A₁ (z j) = E₁ (z j) + I₁ (z j) := fun j => by dsimp [E₁]; ring
      simp_rw [hA, hexp]
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Finset.univ)]
      simp
    rw [hsub_eq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold wD; positivity)
    calc ‖∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅,
            ∏ j : Fin D, (if j ∈ S then E₁ (z j) else I₁ (z j))‖
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅,
            ‖∏ j : Fin D, (if j ∈ S then E₁ (z j) else I₁ (z j))‖ := norm_sum_le _ _
      _ = ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅,
            ∏ j : Fin D, (if j ∈ S then ‖E₁ (z j)‖ else ‖I₁ (z j)‖) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [norm_prod]
          refine Finset.prod_congr rfl fun j _ => by split_ifs <;> rfl
  have hS_bound : ∀ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅,
      Summable (termS S) ∧
      ∑' z : Fin D → ℤ, termS S z ≤
        (16 + (S.card : ℝ)) * ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) := by
    intro S _
    let fS : Fin D → ℤ → ℝ := fun j x => if j ∈ S then ‖E₁ x‖ else ‖I₁ x‖
    have hfS_nn : ∀ j x, 0 ≤ fS j x := fun j x => by dsimp [fS]; split_ifs <;> exact norm_nonneg _
    have hfS_sum : ∀ j, Summable (fS j) := fun j => by
      dsimp [fS]; split_ifs; exact hE1_sum_l1; exact hI1_sum
    have hbase := summable_and_tsum_prod_pi fS hfS_nn hfS_sum
    have hprod_eval : ∏ j : Fin D, ∑' x : ℤ, fS j x ≤ ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) := by
      have heq : ∏ j : Fin D, ∑' x : ℤ, fS j x =
          (∏ _j ∈ S, ∑' x : ℤ, ‖E₁ x‖) * (∏ _j ∈ Finset.univ \ S, ∑' x : ℤ, ‖I₁ x‖) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
        congr 1
        · exact Finset.prod_congr rfl fun j hj =>
            tsum_congr fun x => by dsimp [fS]; rw [if_pos hj]
        · exact Finset.prod_congr rfl fun j hj =>
            tsum_congr fun x => by dsimp [fS]; rw [if_neg (Finset.mem_sdiff.mp hj).2]
      rw [heq, Finset.prod_const, Finset.prod_const, hI1_l1,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _) hE1_l1 _) (by positivity)
    let tailR : Fin D → (Fin D → ℤ) → ℝ := fun r z =>
      (if (B : ℝ) < |(z r : ℝ)| then w1 (B : ℝ) (z r) else 0) * ∏ j : Fin D, fS j (z j)
    have htailR : ∀ r : Fin D,
        Summable (tailR r) ∧
        ∑' z : Fin D → ℤ, tailR r z ≤
          if r ∈ S then ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) else 0 := by
      intro r
      by_cases hr : r ∈ S
      · let g : Fin D → ℤ → ℝ := fun j x =>
          if j = r then w1 (B : ℝ) x * ‖E₁ x‖ else fS j x
        have hg_nn : ∀ j x, 0 ≤ g j x := fun j x => by
          dsimp [g]; split_ifs
          · exact mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _)
          · exact hfS_nn j x
        have hg_sum : ∀ j, Summable (g j) := fun j => by
          dsimp [g]; split_ifs; exact hsum_err; exact hfS_sum j
        have hp := summable_and_tsum_prod_pi g hg_nn hg_sum
        have hle : ∀ z : Fin D → ℤ, tailR r z ≤ ∏ j : Fin D, g j (z j) := by
          intro z
          dsimp [tailR]
          rw [← Finset.mul_prod_erase Finset.univ (fun j => fS j (z j)) (Finset.mem_univ r),
              ← Finset.mul_prod_erase Finset.univ (fun j => g j (z j)) (Finset.mem_univ r)]
          have herase : ∏ j ∈ Finset.univ.erase r, g j (z j) =
              ∏ j ∈ Finset.univ.erase r, fS j (z j) :=
            Finset.prod_congr rfl fun j hj => by dsimp [g]; rw [if_neg (Finset.ne_of_mem_erase hj)]
          rw [herase]
          simp only [g, if_true, fS, hr]
          have : (if (B : ℝ) < |(z r : ℝ)| then w1 (B : ℝ) (z r) else 0) * ‖E₁ (z r)‖ ≤
              w1 (B : ℝ) (z r) * ‖E₁ (z r)‖ := by
            split_ifs
            · exact le_rfl
            · rw [zero_mul]; exact mul_nonneg (w1_nonneg hBpos _) (norm_nonneg _)
          nlinarith [Finset.prod_nonneg (s := Finset.univ.erase r) fun j _ => hfS_nn j (z j)]
        have hts : Summable (tailR r) :=
          Summable.of_nonneg_of_le (fun z => mul_nonneg
            (by split_ifs; exact w1_nonneg hBpos _; exact le_rfl)
            (Finset.prod_nonneg fun j _ => hfS_nn j (z j))) hle hp.1
        refine ⟨hts, ?_⟩
        rw [if_pos hr]
        calc ∑' z : Fin D → ℤ, tailR r z
            ≤ ∑' z : Fin D → ℤ, ∏ j : Fin D, g j (z j) := hts.tsum_le_tsum hle hp.1
          _ = ∏ j : Fin D, ∑' x : ℤ, g j x := hp.2
          _ ≤ ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
              have herase :
                  ∏ j ∈ Finset.univ.erase r, ∑' x : ℤ, g j x =
                    (∏ _j ∈ S.erase r, ∑' x : ℤ, ‖E₁ x‖) *
                    (∏ _j ∈ Finset.univ \ S, ∑' x : ℤ, ‖I₁ x‖) := by
                have hpart : Finset.univ.erase r = (S.erase r) ∪ (Finset.univ \ S) := by
                  ext j
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                    Finset.mem_sdiff, true_and]
                  by_cases hjS : j ∈ S
                  · simp [hjS]
                  · simp [hjS]; rintro rfl; exact hjS hr
                rw [hpart, Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 =>
                  (Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h1))]
                congr 1
                · exact Finset.prod_congr rfl fun j hj =>
                    tsum_congr fun x => by
                      dsimp [g, fS]
                      rw [if_neg (Finset.ne_of_mem_erase hj), if_pos (Finset.mem_of_mem_erase hj)]
                · exact Finset.prod_congr rfl fun j hj =>
                    tsum_congr fun x => by
                      dsimp [g, fS]
                      have hne : j ≠ r := fun he => (Finset.mem_sdiff.mp hj).2 (he ▸ hr)
                      rw [if_neg hne, if_neg (Finset.mem_sdiff.mp hj).2]
              rw [herase, Finset.prod_const, Finset.prod_const, hI1_l1,
                  Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
                  Fintype.card_fin]
              have hg0 : ∑' x : ℤ, g r x ≤ ε₁ := by simpa [g] using herr
              have hcard : S.card = (S.erase r).card + 1 :=
                (Finset.card_erase_add_one hr).symm
              calc (∑' x : ℤ, g r x) * ((∑' x : ℤ, ‖E₁ x‖) ^ (S.erase r).card *
                      (B : ℝ) ^ (D - S.card))
                  ≤ ε₁ * (ε₁ ^ (S.erase r).card * (B : ℝ) ^ (D - S.card)) := by
                    refine mul_le_mul hg0 (mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _) hE1_l1 _)
                      (by positivity)) (by positivity) hε₁
                _ = ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) := by
                    rw [hcard, pow_succ]; ring
      · have hzero : ∀ z : Fin D → ℤ, tailR r z = 0 := by
          intro z; dsimp [tailR]
          split_ifs with hgt
          · have h0 : fS r (z r) = 0 := by simp [fS, hr, hI1_tail (z r) hgt]
            rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, mul_zero]
          · simp
        refine ⟨summable_zero.congr (fun z => (hzero z).symm), ?_⟩
        rw [if_neg hr]
        simp [hzero]
    let dom : (Fin D → ℤ) → ℝ := fun z =>
      16 * (∏ j : Fin D, fS j (z j)) + ∑ r ∈ S, tailR r z
    have hdom_sum : Summable dom :=
      (hbase.1.mul_left 16).add (summable_sum fun r _ => (htailR r).1)
    have hpwS : ∀ z : Fin D → ℤ, termS S z ≤ dom z := by
      intro z
      dsimp [termS, dom, tailR]
      have hsum_eq : ∑ r : Fin D, (if (B : ℝ) < |(z r : ℝ)| then w1 (B : ℝ) (z r) else 0) *
            ∏ j : Fin D, fS j (z j) =
          ∑ r ∈ S, (if (B : ℝ) < |(z r : ℝ)| then w1 (B : ℝ) (z r) else 0) *
            ∏ j : Fin D, fS j (z j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun r _ hr => ?_
        split_ifs with hgt
        · have h0 : fS r (z r) = 0 := by simp [fS, hr, hI1_tail (z r) hgt]
          rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, mul_zero]
        · simp
      rw [← hsum_eq, ← Finset.sum_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (wD_le_sixteen_add_tails hBpos (by omega : 0 < D) z)
        (Finset.prod_nonneg fun j _ => hfS_nn j (z j))
    have hterm_sum : Summable (termS S) :=
      Summable.of_nonneg_of_le
        (fun z => mul_nonneg (by unfold wD; positivity) (Finset.prod_nonneg fun j _ => hfS_nn j (z j)))
        hpwS hdom_sum
    refine ⟨hterm_sum, ?_⟩
    calc ∑' z : Fin D → ℤ, termS S z
        ≤ ∑' z : Fin D → ℤ, dom z := hterm_sum.tsum_le_tsum hpwS hdom_sum
      _ = 16 * (∑' z : Fin D → ℤ, ∏ j : Fin D, fS j (z j)) +
            ∑ r ∈ S, ∑' z : Fin D → ℤ, tailR r z := by
          dsimp [dom]
          rw [(hbase.1.mul_left 16).tsum_add (summable_sum fun r _ => (htailR r).1),
              tsum_mul_left, Summable.tsum_finsetSum (fun r _ => (htailR r).1)]
      _ ≤ 16 * (ε₁ ^ S.card * (B : ℝ) ^ (D - S.card)) +
            ∑ _r ∈ S, (ε₁ ^ S.card * (B : ℝ) ^ (D - S.card)) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun r hr => by simpa [hr] using (htailR r).2)
          rw [hbase.2]; exact mul_le_mul_of_nonneg_left hprod_eval (by norm_num)
      _ = (16 + (S.card : ℝ)) * ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_lhs : Summable (fun z : Fin D → ℤ =>
      wD (B : ℝ) (by omega : 0 < D) z *
        ‖(∏ j : Fin D, A₁ (z j)) - (∏ j : Fin D, I₁ (z j))‖) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (by unfold wD; positivity) (norm_nonneg _))
      hpw (summable_sum fun S hS => (hS_bound S hS).1)
  have hbin_eq :
      ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅,
        (16 + (S.card : ℝ)) * ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) =
      16 * (((B : ℝ) + ε₁) ^ D - (B : ℝ) ^ D) +
        (D : ℝ) * ε₁ * ((B : ℝ) + ε₁) ^ (D - 1) := by
    have hsplit :
        ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅,
          (16 + (S.card : ℝ)) * ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) =
        16 * (∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅,
          ε₁ ^ S.card * (B : ℝ) ^ (D - S.card)) +
        ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset,
          (S.card : ℝ) * ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) := by
      rw [← Finset.add_sum_erase ((Finset.univ : Finset (Fin D)).powerset)
        (fun S => (S.card : ℝ) * ε₁ ^ S.card * (B : ℝ) ^ (D - S.card))
        (Finset.empty_mem_powerset Finset.univ)]
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hsplit]
    have hpow_all :
        ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset,
          ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) = ((B : ℝ) + ε₁) ^ D := by
      rw [add_comm, add_pow]
      have hbi :
          ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset,
            ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) =
          ∑ k ∈ Finset.range (D + 1),
            ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin D)),
              ε₁ ^ k * (B : ℝ) ^ (D - k) := by
        have hpart : (Finset.univ : Finset (Fin D)).powerset =
            (Finset.range (D + 1)).biUnion
              (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin D))) := by
          ext S; simp only [Finset.mem_powerset, Finset.subset_univ, true_iff,
            Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
          exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), trivial, rfl⟩
        rw [hpart, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
        · intro k₁ _ k₂ _ hne
          exact Finset.disjoint_left.mpr fun S h1 h2 =>
            hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [hbi]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      ring
    have hpow_ne :
        ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅,
          ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) = ((B : ℝ) + ε₁) ^ D - (B : ℝ) ^ D := by
      have := Finset.add_sum_erase ((Finset.univ : Finset (Fin D)).powerset)
        (fun S => ε₁ ^ S.card * (B : ℝ) ^ (D - S.card))
        (Finset.empty_mem_powerset Finset.univ)
      simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] at this
      linarith
    have hcard_sum :
        ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset,
          (S.card : ℝ) * ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) =
        (D : ℝ) * ε₁ * ((B : ℝ) + ε₁) ^ (D - 1) := by
      have hswap :
          ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset,
            (S.card : ℝ) * ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) =
          ∑ r : Fin D, ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.filter (fun S => r ∈ S),
            ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) := by
        have h1 : ∀ S : Finset (Fin D),
            (S.card : ℝ) * ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) =
              ∑ r : Fin D, if r ∈ S then ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) else 0 := by
          intro S
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul]
          ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => (Finset.sum_filter _ _).symm
      rw [hswap]
      have heach : ∀ r : Fin D,
          ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.filter (fun S => r ∈ S),
            ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) = ε₁ * ((B : ℝ) + ε₁) ^ (D - 1) := by
        intro r
        have hbij :
            ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.filter (fun S => r ∈ S),
              ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) =
            ε₁ * ∑ T ∈ (Finset.univ.erase r).powerset,
              ε₁ ^ T.card * (B : ℝ) ^ (D - 1 - T.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun S _ => S.erase r) ?_ ?_ ?_ ?_
          · intro S _; exact Finset.mem_powerset.mpr (Finset.erase_subset_erase r (Finset.subset_univ S))
          · intro S₁ h₁ S₂ h₂ heq
            have hr1 := (Finset.mem_filter.mp h₁).2
            have hr2 := (Finset.mem_filter.mp h₂).2
            rw [← Finset.insert_erase hr1, ← Finset.insert_erase hr2, heq]
          · intro T hT
            have hrT : r ∉ T := fun h =>
              (Finset.notMem_erase r Finset.univ) (Finset.mem_powerset.mp hT h)
            refine ⟨insert r T, ?_, Finset.erase_insert hrT⟩
            simp [Finset.mem_filter]
          · intro S hS
            have hrS := (Finset.mem_filter.mp hS).2
            have hc : S.card = (S.erase r).card + 1 := (Finset.card_erase_add_one hrS).symm
            rw [hc, pow_succ, show D - ((S.erase r).card + 1) = D - 1 - (S.erase r).card by omega]
            ring
        rw [hbij]
        congr 1
        let e : Fin (D - 1) ≃ {j : Fin D // j ≠ r} :=
          Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl])
        rw [show ∑ T ∈ (Finset.univ.erase r).powerset,
              ε₁ ^ T.card * (B : ℝ) ^ (D - 1 - T.card) =
            ∑ T ∈ (Finset.univ : Finset (Fin (D - 1))).powerset,
              ε₁ ^ T.card * (B : ℝ) ^ (D - 1 - T.card) by
          refine Finset.sum_bij (fun T _ => Finset.univ.filter fun i => (e i).val ∈ T)
            (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
          · intro T₁ hT₁ T₂ hT₂ heq
            ext j
            by_cases hj : j = r
            · have h1 : j ∉ T₁ := fun h =>
                (Finset.notMem_erase r Finset.univ) (Finset.mem_powerset.mp hT₁ (hj ▸ h))
              have h2 : j ∉ T₂ := fun h =>
                (Finset.notMem_erase r Finset.univ) (Finset.mem_powerset.mp hT₂ (hj ▸ h))
              simp [h1, h2]
            · have := Finset.ext_iff.mp heq (e.symm ⟨j, hj⟩)
              simpa [e.apply_symm_apply] using this
          · intro U _
            let T := U.image (fun i => (e i).val)
            refine ⟨T, Finset.mem_powerset.mpr (fun j hj => by
              rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
              exact Finset.mem_erase.mpr ⟨(e i).property, Finset.mem_univ _⟩), ?_⟩
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_image]
            constructor
            · rintro ⟨i', hi', heq⟩
              have : i' = i := e.injective (Subtype.ext heq)
              rwa [← this]
            · intro hi; exact ⟨i, hi, rfl⟩
          · intro T hT
            have hcard : (Finset.univ.filter fun i : Fin (D - 1) => (e i).val ∈ T).card = T.card := by
              refine Finset.card_bij (fun i _ => (e i).val) ?_ ?_ ?_
              · intro i hi; exact (Finset.mem_filter.mp hi).2
              · intro i₁ _ i₂ _ heq; exact e.injective (Subtype.ext heq)
              · intro j hj
                have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hj)).1
                refine ⟨e.symm ⟨j, hjr⟩, ?_, by simp [e.apply_symm_apply]⟩
                simp [e.apply_symm_apply, hj]
            rw [hcard]]
        rw [add_comm, add_pow]
        have hbi :
            ∑ T ∈ (Finset.univ : Finset (Fin (D - 1))).powerset,
              ε₁ ^ T.card * (B : ℝ) ^ (D - 1 - T.card) =
            ∑ k ∈ Finset.range (D - 1 + 1),
              ∑ _T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (D - 1))),
                ε₁ ^ k * (B : ℝ) ^ (D - 1 - k) := by
          have hpart : (Finset.univ : Finset (Fin (D - 1))).powerset =
              (Finset.range (D - 1 + 1)).biUnion
                (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin (D - 1)))) := by
            ext T; simp only [Finset.mem_powerset, Finset.subset_univ, true_iff,
              Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
            exact ⟨T.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T), trivial, rfl⟩
          rw [hpart, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
          · intro k₁ _ k₂ _ hne
            exact Finset.disjoint_left.mpr fun T h1 h2 =>
              hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
        rw [hbi]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        ring
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hpow_ne, hcard_sum]
  calc ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega : 0 < D) z *
          ‖(∏ j : Fin D, A₁ (z j)) - (∏ j : Fin D, I₁ (z j))‖
      ≤ ∑' z : Fin D → ℤ, ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅, termS S z :=
        hsum_lhs.tsum_le_tsum hpw (summable_sum fun S hS => (hS_bound S hS).1)
    _ = ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅, ∑' z : Fin D → ℤ, termS S z :=
        Summable.tsum_finsetSum (fun S hS => (hS_bound S hS).1)
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin D)).powerset.erase ∅,
          (16 + (S.card : ℝ)) * ε₁ ^ S.card * (B : ℝ) ^ (D - S.card) :=
        Finset.sum_le_sum fun S hS => (hS_bound S hS).2
    _ = 16 * (((B : ℝ) + ε₁) ^ D - (B : ℝ) ^ D) +
          (D : ℝ) * ε₁ * ((B : ℝ) + ε₁) ^ (D - 1) := hbin_eq

/-- Elementary binomial slope inequality: `(1 + x)^D - 1 ≤ D x (1 + x)^{D - 1}` for `x ≥ 0`, `D ≥ 1`. -/
lemma one_add_pow_sub_one_le {x : ℝ} (hx : 0 ≤ x) {D : ℕ} (hD : 1 ≤ D) :
    (1 + x) ^ D - 1 ≤ (D : ℝ) * x * (1 + x) ^ (D - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  clear hD
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (1 + x) ^ (n + 1) ≤ (1 + x) ^ (n + 1) := le_rfl
    have hstep : (1 + x) ^ (n + 2) - 1 = (1 + x) * ((1 + x) ^ (n + 1) - 1) + x := by
      rw [pow_succ]; ring
    rw [hstep, show n + 2 - 1 = n + 1 by omega]
    have h1 : (1 + x) * ((1 + x) ^ (n + 1) - 1) ≤
        (1 + x) * (((n + 1 : ℕ) : ℝ) * x * (1 + x) ^ n) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h2 : x ≤ x * (1 + x) ^ (n + 1) := by
      have : (1 : ℝ) ≤ (1 + x) ^ (n + 1) := one_le_pow₀ (by linarith)
      nlinarith
    have h3 : (1 + x) * (((n + 1 : ℕ) : ℝ) * x * (1 + x) ^ n) =
        ((n + 1 : ℕ) : ℝ) * x * (1 + x) ^ (n + 1) := by
      rw [pow_succ]; ring
    have hRHS : ((n + 2 : ℕ) : ℝ) * x * (1 + x) ^ (n + 1) =
        ((n + 1 : ℕ) : ℝ) * x * (1 + x) ^ (n + 1) + x * (1 + x) ^ (n + 1) := by
      push_cast; ring
    rw [hRHS]
    linarith

/-- Helper: `(1 + u)^m ≤ 1 / (1 - m u)` for `0 ≤ u` and `m u < 1`. -/
lemma one_add_pow_le_inv_one_sub {u : ℝ} (hu : 0 ≤ u) (m : ℕ) (hmu : (m : ℝ) * u < 1) :
    (1 + u) ^ m ≤ 1 / (1 - (m : ℝ) * u) := by
  by_cases hm : m = 0
  · subst hm; simp
  have h1u : 0 ≤ 1 - u := by
    have : u ≤ (m : ℝ) * u := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      nlinarith
    linarith
  have hmul : (1 + u) * (1 - u) ≤ 1 := by nlinarith [sq_nonneg u]
  have hpow : (1 + u) ^ m * (1 - u) ^ m ≤ 1 := by
    rw [← mul_pow]
    calc ((1 + u) * (1 - u)) ^ m ≤ (1 : ℝ) ^ m :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) h1u) hmul m
      _ = 1 := one_pow m
  have hbern : 1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -u) m
  have hpos : 0 < 1 - (m : ℝ) * u := by linarith
  rw [le_div_iff₀ hpos]
  calc (1 + u) ^ m * (1 - (m : ℝ) * u)
      ≤ (1 + u) ^ m * (1 - u) ^ m := mul_le_mul_of_nonneg_left hbern (by positivity)
    _ ≤ 1 := hpow

/-- **Tensor-Product Numerical Bound (constant `16`):**
for all `D ≥ 1`, `B ≥ 1`, `ε ∈ (0, 1]`, and `ε_1 = ε / (17 D B^{D-1})`,
`16 ((B + ε_1)^D - B^D) ≤ ε`. -/
theorem tensor_eps1_bound_16 {D : ℕ} (hD : 1 ≤ D) {B ε : ℝ}
    (hB : 1 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ε₁ := ε / (17 * (D : ℝ) * B ^ (D - 1))
    16 * ((B + ε₁) ^ D - B ^ D) ≤ ε := by
  dsimp only
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hBpos : 0 < B := lt_of_lt_of_le one_pos hB
  set ε₁ := ε / (17 * (D : ℝ) * B ^ (D - 1))
  set u := ε₁ / B
  have hu_nn : 0 ≤ u := by dsimp [u, ε₁]; positivity
  have hBD : 1 ≤ B ^ D := one_le_pow₀ hB
  have hu_le : u ≤ 1 / (17 * (D : ℝ)) := by
    have heq : u = ε / (17 * (D : ℝ) * B ^ D) := by
      dsimp [u, ε₁]
      have hpow : B ^ (D - 1) * B = B ^ D := by
        rw [← pow_succ, show D - 1 + 1 = D by omega]
      field_simp [ne_of_gt hDpos, ne_of_gt hBpos]
      rw [hpow]
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmu : ((D - 1 : ℕ) : ℝ) * u ≤ 1 / 17 := by
    have hD1 : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Nat.sub_le D 1)
    calc ((D - 1 : ℕ) : ℝ) * u
        ≤ (D : ℝ) * (1 / (17 * (D : ℝ))) :=
          mul_le_mul hD1 hu_le hu_nn hDpos.le
      _ = 1 / 17 := by field_simp [ne_of_gt hDpos]
  have hpow : (1 + u) ^ (D - 1) ≤ (17 : ℝ) / 16 := by
    have h := one_add_pow_le_inv_one_sub hu_nn (D - 1) (by linarith)
    calc (1 + u) ^ (D - 1) ≤ 1 / (1 - ((D - 1 : ℕ) : ℝ) * u) := h
      _ ≤ 1 / (1 - 1 / 17) := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by linarith)
      _ = 17 / 16 := by norm_num
  have hfac : (B + ε₁) ^ D - B ^ D = B ^ D * ((1 + u) ^ D - 1) := by
    have : B + ε₁ = B * (1 + u) := by dsimp [u]; field_simp [ne_of_gt hBpos]
    rw [this, mul_pow]; ring
  calc 16 * ((B + ε₁) ^ D - B ^ D)
      = 16 * B ^ D * ((1 + u) ^ D - 1) := by rw [hfac]; ring
    _ ≤ 16 * B ^ D * ((D : ℝ) * u * (1 + u) ^ (D - 1)) :=
        mul_le_mul_of_nonneg_left (one_add_pow_sub_one_le hu_nn hD) (by positivity)
    _ ≤ 16 * B ^ D * ((D : ℝ) * u * (17 / 16)) := by gcongr
    _ = ε := by
        dsimp [u, ε₁]
        have hpow_B : B ^ (D - 1) * B = B ^ D := by
          rw [← pow_succ, show D - 1 + 1 = D by omega]
        field_simp [ne_of_gt hDpos, ne_of_gt hBpos]
        rw [hpow_B]

/-- Concrete counterexample showing `ε ∈ (0, 1]` is essential in `tensor_eps1_bound_16`:
at `D = 2, B = 1, ε = 10`, `16 ((B + ε_1)^D - B^D) > 10`. -/
theorem tensor_eps1_bound_16_fails_large_eps :
    let ε₁ := (10 : ℝ) / (17 * 2 * 1 ^ 1)
    (10 : ℝ) < 16 * ((1 + ε₁) ^ 2 - 1 ^ 2) := by
  dsimp only
  norm_num

/-- **Patched Full Tensor-Product Numerical Bound (exact match to `ε_1 = ε / ((16+D) D B^{D-1})`):**
for all `D ≥ 1`, `B ≥ 1`, `ε ∈ (0, 1]`, and `ε_1 = ε / ((16 + D) D B^{D-1})`,
`16 ((B + ε_1)^D - B^D) + D ε_1 (B + ε_1)^{D-1} ≤ ε` (exact equality at `D = 1, B = 1, ε = 1`). -/
theorem tensor_eps1_bound_patched {D : ℕ} (hD : 1 ≤ D) {B ε : ℝ}
    (hB : 1 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ε₁ := ε / ((16 + (D : ℝ)) * (D : ℝ) * B ^ (D - 1))
    16 * ((B + ε₁) ^ D - B ^ D) + (D : ℝ) * ε₁ * (B + ε₁) ^ (D - 1) ≤ ε := by
  dsimp only
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hBpos : 0 < B := lt_of_lt_of_le one_pos hB
  set ε₁ := ε / ((16 + (D : ℝ)) * (D : ℝ) * B ^ (D - 1))
  set u := ε₁ / B
  have hu_nn : 0 ≤ u := by dsimp [u, ε₁]; positivity
  have hBD : 1 ≤ B ^ D := one_le_pow₀ hB
  have hu_le : u ≤ 1 / ((16 + (D : ℝ)) * (D : ℝ)) := by
    have heq : u = ε / ((16 + (D : ℝ)) * (D : ℝ) * B ^ D) := by
      dsimp [u, ε₁]
      have hpow : B ^ (D - 1) * B = B ^ D := by
        rw [← pow_succ, show D - 1 + 1 = D by omega]
      field_simp [ne_of_gt hDpos, ne_of_gt hBpos]
      rw [hpow]
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : ε * ((16 + (D : ℝ)) * (D : ℝ)) ≤ 1 * ((16 + (D : ℝ)) * (D : ℝ)) :=
      mul_le_mul_of_nonneg_right hε1 (by positivity)
    have hmul2 : 1 * ((16 + (D : ℝ)) * (D : ℝ)) ≤ (16 + (D : ℝ)) * (D : ℝ) * B ^ D := by
      have hpos : (0 : ℝ) ≤ (16 + (D : ℝ)) * (D : ℝ) := by positivity
      nlinarith
    linarith
  have hmu : ((D - 1 : ℕ) : ℝ) * u ≤ ((D - 1 : ℕ) : ℝ) / (16 + (D : ℝ)) := by
    calc ((D - 1 : ℕ) : ℝ) * u
        ≤ ((D - 1 : ℕ) : ℝ) * (1 / ((16 + (D : ℝ)) * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg _)
      _ ≤ ((D - 1 : ℕ) : ℝ) * (1 / (16 + (D : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine one_div_le_one_div_of_le (by linarith) ?_
          have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
          nlinarith
      _ = ((D - 1 : ℕ) : ℝ) / (16 + (D : ℝ)) := by ring
  have hDsub : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := Nat.cast_sub hD
  have hlt1 : ((D - 1 : ℕ) : ℝ) / (16 + (D : ℝ)) < 1 := by
    rw [hDsub, div_lt_one (by linarith)]; linarith
  have hpow : (1 + u) ^ (D - 1) ≤ (16 + (D : ℝ)) / 17 := by
    have h := one_add_pow_le_inv_one_sub hu_nn (D - 1) (by linarith)
    calc (1 + u) ^ (D - 1)
        ≤ 1 / (1 - ((D - 1 : ℕ) : ℝ) * u) := h
      _ ≤ 1 / (1 - ((D - 1 : ℕ) : ℝ) / (16 + (D : ℝ))) :=
          div_le_div_of_nonneg_left one_pos.le (by linarith) (by linarith)
      _ = (16 + (D : ℝ)) / 17 := by
          rw [hDsub]; field_simp [show (16 + (D : ℝ)) ≠ 0 by linarith]; ring
  have hfac1 : (B + ε₁) ^ D - B ^ D = B ^ D * ((1 + u) ^ D - 1) := by
    have : B + ε₁ = B * (1 + u) := by dsimp [u]; field_simp [ne_of_gt hBpos]
    rw [this, mul_pow]; ring
  have hfac2 : (D : ℝ) * ε₁ * (B + ε₁) ^ (D - 1) =
      B ^ D * ((D : ℝ) * u * (1 + u) ^ (D - 1)) := by
    have : B + ε₁ = B * (1 + u) := by dsimp [u]; field_simp [ne_of_gt hBpos]
    have hεu : ε₁ = B * u := by dsimp [u]; field_simp [ne_of_gt hBpos]
    have hpowB : B * B ^ (D - 1) = B ^ D := by
      rw [← pow_succ', show D - 1 + 1 = D by omega]
    rw [this, mul_pow, hεu]
    calc (D : ℝ) * (B * u) * (B ^ (D - 1) * (1 + u) ^ (D - 1))
        = (B * B ^ (D - 1)) * ((D : ℝ) * u * (1 + u) ^ (D - 1)) := by ring
      _ = B ^ D * ((D : ℝ) * u * (1 + u) ^ (D - 1)) := by rw [hpowB]
  calc 16 * ((B + ε₁) ^ D - B ^ D) + (D : ℝ) * ε₁ * (B + ε₁) ^ (D - 1)
      = 16 * B ^ D * ((1 + u) ^ D - 1) + B ^ D * ((D : ℝ) * u * (1 + u) ^ (D - 1)) := by
        rw [hfac1, hfac2]; ring
    _ ≤ 16 * B ^ D * ((D : ℝ) * u * (1 + u) ^ (D - 1)) +
          B ^ D * ((D : ℝ) * u * (1 + u) ^ (D - 1)) := by
        gcongr
        exact one_add_pow_sub_one_le hu_nn hD
    _ = 17 * B ^ D * (D : ℝ) * u * (1 + u) ^ (D - 1) := by ring
    _ ≤ 17 * B ^ D * (D : ℝ) * u * ((16 + (D : ℝ)) / 17) := by gcongr
    _ = ε := by
        dsimp [u, ε₁]
        have hpow_B : B ^ (D - 1) * B = B ^ D := by
          rw [← pow_succ, show D - 1 + 1 = D by omega]
        field_simp [ne_of_gt hDpos, ne_of_gt hBpos, show (16 + (D : ℝ)) ≠ 0 by linarith]
        rw [hpow_B]

/-! ### Smolyak Asymptotic Factor `f(θ) = (1 + θ)^{2 + θ} / θ^{1 + θ}` -/

/-- Asymptotic Smolyak factor `f(θ) = (1 + θ)^{2 + θ} / θ^{1 + θ}` for `θ > 0`. -/
noncomputable def smolyakAsympF (θ : ℝ) : ℝ :=
  (1 + θ) ^ (2 + θ) / θ ^ (1 + θ)

/-- Log-objective `φ(θ) = log f(θ) = (2 + θ) log(1 + θ) - (1 + θ) log θ`. -/
noncomputable def smolyakLogF (θ : ℝ) : ℝ :=
  (2 + θ) * Real.log (1 + θ) - (1 + θ) * Real.log θ

/-- Derivative of `smolyakLogF`: `g(θ) = log((1 + θ) / θ) - 1 / (θ (1 + θ))`. -/
noncomputable def smolyakLogDeriv (θ : ℝ) : ℝ :=
  Real.log ((1 + θ) / θ) - 1 / (θ * (1 + θ))

lemma smolyakAsympF_eq_exp_logF {θ : ℝ} (hθ : 0 < θ) :
    smolyakAsympF θ = Real.exp (smolyakLogF θ) := by
  unfold smolyakAsympF smolyakLogF
  have h1 : 0 < 1 + θ := by linarith
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos hθ, ← Real.exp_sub]
  congr 1; ring

lemma hasDerivAt_smolyakLogF {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt smolyakLogF (smolyakLogDeriv θ) θ := by
  unfold smolyakLogF smolyakLogDeriv
  have h1 : 0 < 1 + θ := by linarith
  have hd1 : HasDerivAt (fun t : ℝ => (2 + t) * Real.log (1 + t))
      (1 * Real.log (1 + θ) + (2 + θ) * (1 / (1 + θ))) θ := by
    have ha : HasDerivAt (fun t : ℝ => 2 + t) 1 θ := (hasDerivAt_id θ).const_add 2
    have hb : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + θ)) θ := by
      have := ((hasDerivAt_id θ).const_add 1).log (ne_of_gt h1)
      simpa using this
    exact ha.mul hb
  have hd2 : HasDerivAt (fun t : ℝ => (1 + t) * Real.log t)
      (1 * Real.log θ + (1 + θ) * (1 / θ)) θ := by
    have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 θ := (hasDerivAt_id θ).const_add 1
    have hb : HasDerivAt Real.log (1 / θ) θ := by
      simpa using Real.hasDerivAt_log (ne_of_gt hθ)
    exact ha.mul hb
  convert hd1.sub hd2 using 1
  rw [Real.log_div (ne_of_gt h1) (ne_of_gt hθ)]
  field_simp [ne_of_gt hθ, ne_of_gt h1]
  ring

/-- `smolyakLogDeriv θ` is negative on `(0, 0.65]` and positive on `[0.652, ∞)`, and its root is
unique and yields a global minimum of `smolyakAsympF` on `(0, ∞)`. -/
lemma smolyakLogDeriv_pos_of_ge_one {θ : ℝ} (hθ : 1 ≤ θ) : 0 < smolyakLogDeriv θ := by
  unfold smolyakLogDeriv
  have hθpos : 0 < θ := lt_of_lt_of_le one_pos hθ
  have h1 : 0 < 1 + θ := by linarith
  have hstrict_log : 1 / (1 + θ) < Real.log ((1 + θ) / θ) := by
    have hpos_x : 0 < 1 / (1 + θ) := by positivity
    have hlt := Real.add_one_lt_exp (by linarith : -(1 / (1 + θ)) ≠ 0)
    have hlog1 := Real.log_lt_log (by positivity : (0 : ℝ) < θ / (1 + θ))
      (by
        have heq : θ / (1 + θ) = -(1 / (1 + θ)) + 1 := by field_simp [ne_of_gt h1]; ring
        rw [heq]; exact hlt)
    rw [Real.log_exp] at hlog1
    have hneg : Real.log ((1 + θ) / θ) = -Real.log (θ / (1 + θ)) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hstrict : 1 / (θ * (1 + θ)) ≤ 1 / (1 + θ) := by
    refine one_div_le_one_div_of_le h1 ?_
    nlinarith
  linarith

lemma hasDerivAt_smolyakLogDeriv {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt smolyakLogDeriv ((1 + θ - θ ^ 2) / (θ ^ 2 * (1 + θ) ^ 2)) θ := by
  unfold smolyakLogDeriv
  have h1 : 0 < 1 + θ := by linarith
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / t)) (1 / (1 + θ) - 1 / θ) θ := by
    have heq : (fun t : ℝ => Real.log ((1 + t) / t)) =ᶠ[nhds θ]
        (fun t : ℝ => Real.log (1 + t) - Real.log t) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show θ ∈ Set.Ioi (0 : ℝ) from hθ)] with t ht
      have ht0 : 0 < t := ht
      exact Real.log_div (ne_of_gt (by linarith : 0 < 1 + t)) (ne_of_gt ht0)
    have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t) - Real.log t)
        (1 / (1 + θ) - 1 / θ) θ := by
      have ha : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + θ)) θ := by
        simpa using ((hasDerivAt_id θ).const_add 1).log (ne_of_gt h1)
      have hb : HasDerivAt Real.log (1 / θ) θ := by
        simpa using Real.hasDerivAt_log (ne_of_gt hθ)
      exact ha.sub hb
    exact hd.congr_of_eventuallyEq heq
  have hrat : HasDerivAt (fun t : ℝ => 1 / (t * (1 + t)))
      (-(1 + 2 * θ) / (θ * (1 + θ)) ^ 2) θ := by
    have hmul : HasDerivAt (fun t : ℝ => t * (1 + t)) (1 * (1 + θ) + θ * 1) θ :=
      (hasDerivAt_id θ).mul ((hasDerivAt_id θ).const_add 1)
    have hinv := hmul.inv (ne_of_gt (mul_pos hθ h1))
    have hfun : (fun t : ℝ => 1 / (t * (1 + t))) = (fun t : ℝ => (t * (1 + t))⁻¹) := by
      funext t; simp [one_div]
    rw [hfun]
    refine hinv.congr_deriv ?_
    ring
  convert hlog.sub hrat using 1
  field_simp [ne_of_gt hθ, ne_of_gt h1]
  ring

/-- Global minimum bound: `7.674 < smolyakAsympF θ` for ALL `θ > 0`, and `smolyakAsympF 0.6508 < 7.675`,
`smolyakAsympF 0.648 < 7.675` (so `min_{θ>0} f(θ) ∈ (7.674, 7.675)`, strictly above the rounded
`7.607` printed in the source report). -/
theorem smolyakAsympF_min_bounds :
    (∃ θstar : ℝ, (650 : ℝ) / 1000 < θstar ∧ θstar < (652 : ℝ) / 1000 ∧
      smolyakLogDeriv θstar = 0 ∧
      (∀ θ : ℝ, 0 < θ → smolyakAsympF θstar ≤ smolyakAsympF θ) ∧
      (7674 : ℝ) / 1000 < smolyakAsympF θstar ∧
      smolyakAsympF θstar < (7675 : ℝ) / 1000) ∧
    (∀ θ : ℝ, 0 < θ → (7607 : ℝ) / 1000 < smolyakAsympF θ) := by
  -- First prove smolyakLogDeriv is strictly increasing on (0, 1].
  have hstrict_inc : StrictMonoOn smolyakLogDeriv (Set.Ioc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) ?_ ?_
    · intro θ hθ
      exact (hasDerivAt_smolyakLogDeriv hθ.1).continuousAt.continuousWithinAt
    · intro θ hθ
      rw [interior_Ioc] at hθ
      rw [(hasDerivAt_smolyakLogDeriv hθ.1).deriv]
      have h1 : 0 < 1 + θ - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
      positivity [hθ.1]
  -- Evaluate g at 0.650 and 0.652 using log(1 + t) bounds.
  -- Notice log(1 + t) ≤ t - t²/2 + t³/3 for t ≥ 0, wait: simpler, use rational log bounds via exp!
  -- At θ = 0.65 = 13/20: (1+θ)/θ = 33/13, 1/(θ(1+θ)) = 400/429 ≈ 0.9324009, ln(33/13) ≈ 0.9315582.
  -- At θ = 0.652 = 163/250: (1+θ)/θ = 413/163, 1/(θ(1+θ)) = 62500/67319 ≈ 0.9284155, ln(413/163) ≈ 0.9296712.
  -- Even cleaner: use `Real.log_le_sub_one_of_pos` / `Mathlib` `log` of 33/13 and 413/163 via `exp`!
  -- Wait: for any x > 0, `log x < c ↔ x < exp c`! And use `Real.sum_le_exp_of_nonneg` / `Real.exp_bound`!
  have hlog_ub : ∀ {x c : ℝ}, 0 < x → 0 < c → x < Real.exp c → Real.log x < c := fun hx _ h => by
    have := Real.log_lt_log hx h; rwa [Real.log_exp] at this
  have hlog_lb : ∀ {x c : ℝ}, 0 < x → 0 < c → Real.exp c < x → c < Real.log x := fun _ _ h => by
    have := Real.log_lt_log (Real.exp_pos _) h; rwa [Real.log_exp] at this
  have hexp_ub : ∀ {c : ℝ}, 0 < c → c < 1 →
      Real.exp c ≤ (1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 + c ^ 5 / 120 +
        c ^ 6 / 720 + c ^ 7 / 5040) + c ^ 8 / 20000 := by
    intro c hc0 hc1
    have h := Real.exp_bound (by rw [abs_of_pos hc0]; exact hc1.le : |c| ≤ 1) (n := 8) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 8, c ^ m / (m.factorial : ℝ) =
        1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 + c ^ 5 / 120 +
          c ^ 6 / 720 + c ^ 7 / 5040 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at h
    have herr := (abs_le.mp h).2
    have hrem : |c| ^ 8 * ((8 : ℝ) + 1) / ((8 : ℕ).factorial * (8 : ℝ)) ≤ c ^ 8 / 20000 := by
      rw [abs_of_pos hc0]
      norm_num [Nat.factorial]
      have : 0 ≤ c ^ 8 := by positivity
      linarith
    linarith
  have hexp_lb : ∀ {c : ℝ}, 0 ≤ c →
      1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 + c ^ 5 / 120 +
        c ^ 6 / 720 + c ^ 7 / 5040 ≤ Real.exp c := by
    intro c hc0
    have h := Real.sum_le_exp_of_nonneg hc0 8
    have hsum : ∑ m ∈ Finset.range 8, c ^ m / (m.factorial : ℝ) =
        1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 + c ^ 5 / 120 +
          c ^ 6 / 720 + c ^ 7 / 5040 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith
  -- Bound g(0.650) < 0: need ln(33/13) < 400/429 (use halved exp c = 200/429).
  have hg_lo : smolyakLogDeriv ((650 : ℝ) / 1000) < 0 := by
    unfold smolyakLogDeriv
    have h1 : (1 + (650 : ℝ) / 1000) / ((650 : ℝ) / 1000) = 33 / 13 := by norm_num
    have h2 : 1 / (((650 : ℝ) / 1000) * (1 + (650 : ℝ) / 1000)) = 400 / 429 := by norm_num
    rw [h1, h2]
    have hlt := hlog_ub (by norm_num : (0 : ℝ) < 33 / 13) (by norm_num : (0 : ℝ) < 400 / 429) ?_
    · linarith
    · have hc := hexp_lb (by norm_num : (0 : ℝ) ≤ 200 / 429)
      have hsq : (Real.exp (200 / 429)) ^ 2 = Real.exp (400 / 429) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [← hsq]
      nlinarith [Real.exp_pos ((200 : ℝ) / 429)]
  -- Bound g(0.652) > 0: need 62500/67319 < ln(413/163) (use halved exp c = 31250/67319).
  have hg_hi : 0 < smolyakLogDeriv ((652 : ℝ) / 1000) := by
    unfold smolyakLogDeriv
    have h1 : (1 + (652 : ℝ) / 1000) / ((652 : ℝ) / 1000) = 413 / 163 := by norm_num
    have h2 : 1 / (((652 : ℝ) / 1000) * (1 + (652 : ℝ) / 1000)) = 62500 / 67319 := by norm_num
    rw [h1, h2]
    have hlt := hlog_lb (by norm_num : (0 : ℝ) < 413 / 163) (by norm_num : (0 : ℝ) < 62500 / 67319) ?_
    · linarith
    · have hc := hexp_ub (by norm_num : (0 : ℝ) < 31250 / 67319) (by norm_num : (31250 : ℝ) / 67319 < 1)
      have hsq : (Real.exp (31250 / 67319)) ^ 2 = Real.exp (62500 / 67319) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [← hsq]
      have hrat_lt : (1 + (31250 : ℝ) / 67319 + ((31250 : ℝ) / 67319) ^ 2 / 2 +
          ((31250 : ℝ) / 67319) ^ 3 / 6 + ((31250 : ℝ) / 67319) ^ 4 / 24 +
          ((31250 : ℝ) / 67319) ^ 5 / 120 + ((31250 : ℝ) / 67319) ^ 6 / 720 +
          ((31250 : ℝ) / 67319) ^ 7 / 5040 + ((31250 : ℝ) / 67319) ^ 8 / 20000) ^ 2 <
          413 / 163 := by norm_num
      have hsq_le : (Real.exp (31250 / 67319)) ^ 2 ≤ _ :=
        pow_le_pow_left₀ (Real.exp_pos _).le hc 2
      linarith
  -- By IVT, obtain θstar ∈ (0.650, 0.652) with g(θstar) = 0.
  have hcont_g : ContinuousOn smolyakLogDeriv (Set.Icc ((650 : ℝ) / 1000) ((652 : ℝ) / 1000)) :=
    fun θ hθ => (hasDerivAt_smolyakLogDeriv (by linarith [hθ.1])).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (smolyakLogDeriv ((650 : ℝ) / 1000))
      (smolyakLogDeriv ((652 : ℝ) / 1000)) := ⟨hg_lo.le, hg_hi.le⟩
  obtain ⟨θstar, hθ_mem, hθ_eq⟩ := intermediate_value_Icc
    (by norm_num : (650 : ℝ) / 1000 ≤ (652 : ℝ) / 1000) hcont_g hzero_mem
  have hθ_lo : (650 : ℝ) / 1000 < θstar := by
    by_contra h
    have heq : θstar = 650 / 1000 := le_antisymm (not_lt.mp h) hθ_mem.1
    linarith [heq ▸ hθ_eq]
  have hθ_hi : θstar < (652 : ℝ) / 1000 := by
    by_contra h
    have heq : θstar = 652 / 1000 := le_antisymm hθ_mem.2 (not_lt.mp h)
    linarith [heq ▸ hθ_eq]
  have hθ_pos : 0 < θstar := by linarith
  -- Global sign of smolyakLogDeriv: < 0 on (0, θstar), > 0 on (θstar, ∞).
  have hg_neg : ∀ θ : ℝ, 0 < θ → θ < θstar → smolyakLogDeriv θ < 0 := fun θ h1 h2 => by
    rw [← hθ_eq]
    exact hstrict_inc ⟨h1, by linarith⟩ ⟨hθ_pos, by linarith⟩ h2
  have hg_pos : ∀ θ : ℝ, θstar < θ → 0 < smolyakLogDeriv θ := fun θ h1 => by
    by_cases hle1 : θ ≤ 1
    · rw [← hθ_eq]
      exact hstrict_inc ⟨hθ_pos, by linarith⟩ ⟨by linarith, hle1⟩ h1
    · exact smolyakLogDeriv_pos_of_ge_one (not_le.mp hle1).le
  -- Deduce global minimum of smolyakLogF (and hence smolyakAsympF) at θstar.
  have hlogF_min : ∀ θ : ℝ, 0 < θ → smolyakLogF θstar ≤ smolyakLogF θ := by
    intro θ hθ
    rcases lt_trichotomy θ θstar with hlt | rfl | hgt
    · have hanti : AntitoneOn smolyakLogF (Set.Icc θ θstar) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc θ θstar) ?_ ?_ ?_
        · intro t ht; exact (hasDerivAt_smolyakLogF (by linarith [ht.1])).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Icc] at ht
          exact (hasDerivAt_smolyakLogF (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          rw [(hasDerivAt_smolyakLogF (by linarith [ht.1])).deriv]
          exact (hg_neg t (by linarith [ht.1]) ht.2).le
      exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    · exact le_rfl
    · have hmono : MonotoneOn smolyakLogF (Set.Icc θstar θ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc θstar θ) ?_ ?_ ?_
        · intro t ht; exact (hasDerivAt_smolyakLogF (by linarith [ht.1])).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Icc] at ht
          exact (hasDerivAt_smolyakLogF (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          rw [(hasDerivAt_smolyakLogF (by linarith [ht.1])).deriv]
          exact (hg_pos t ht.1).le
      exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
  have hF_min : ∀ θ : ℝ, 0 < θ → smolyakAsympF θstar ≤ smolyakAsympF θ := fun θ hθ => by
    rw [smolyakAsympF_eq_exp_logF hθ_pos, smolyakAsympF_eq_exp_logF hθ]
    exact Real.exp_le_exp.mpr (hlogF_min θ hθ)
  -- At θstar: g(θstar) = 0 ⇒ log((1+θstar)/θstar) = 1/(θstar(1+θstar)), so
  -- φ(θstar) = log(1+θstar) + (1+θstar) log((1+θstar)/θstar) = log(1+θstar) + 1/θstar!
  have hlogF_star : smolyakLogF θstar = Real.log (1 + θstar) + 1 / θstar := by
    have heq : Real.log ((1 + θstar) / θstar) = 1 / (θstar * (1 + θstar)) := by
      unfold smolyakLogDeriv at hθ_eq; linarith
    unfold smolyakLogF
    rw [Real.log_div (by linarith : (1 + θstar) ≠ 0) (ne_of_gt hθ_pos)] at heq
    have h1 : (2 + θstar) * Real.log (1 + θstar) - (1 + θstar) * Real.log θstar =
        Real.log (1 + θstar) + (1 + θstar) * (Real.log (1 + θstar) - Real.log θstar) := by ring
    rw [h1, heq]
    field_simp [ne_of_gt hθ_pos, (by linarith : (1 + θstar) ≠ 0)]
  -- Bound f(θstar) = (1 + θstar) * exp(1 / θstar) directly!
  have hF_star_eq : smolyakAsympF θstar = (1 + θstar) * Real.exp (1 / θstar) := by
    rw [smolyakAsympF_eq_exp_logF hθ_pos, hlogF_star, Real.exp_add, Real.exp_log (by linarith)]
  -- Lower bound: for θstar ∈ (0.650, 0.652), h(t) = (1+t) exp(1/t) is minimized at θstar!
  -- Specifically use exp(1/t) ≥ exp(1/0.652) and (1+t) ≥ 1.650? No, tighter:
  -- since θstar ∈ (0.650, 0.652), check value via exp(1 / 0.650) vs f(0.650):
  -- By tangent line at 0.650: for any t, h(t) ≥ 1.650 * exp(1/0.652) ≈ 7.648 (too loose!).
  -- Instead evaluate directly at a sub-interval: check sign of g at 0.6507 and 0.6509!
  -- Wait: h(t) = (1+t)*exp(1/t) has h'(t) = exp(1/t)*(1 - (1+t)/t²) = exp(1/t)*(t²-t-1)/t² < 0 for t < φ!
  -- So h(t) is DECREASING on (0.650, 0.652)!
  -- Thus h(θstar) > h(0.652) = 1.652 * exp(250/163) = 1.652 * exp(1.533742...) ≈ 7.658 (WAIT: why?!
  -- Because h(t) is NOT φ(t)! At t = 0.650791, (1+t)*exp(1/t) = 1.650791 * exp(1.536591) = 7.674061!
  -- At t = 0.652: 1.652 * exp(250/163) = 1.652 * 4.63549 = 7.6578 < 7.674!
  -- SO we can bound f(θstar) using the TRUE formula f(θstar) ≥ (1+θ_lo)*exp(1/θ_hi) on a tight bracket (0.6507, 0.6509)!)
  -- Even better: for ANY θstar ∈ (0.650, 0.652), check 7.674 < f(θstar) using the fact that
  -- h(0.6507) vs h(0.6509) — wait: at t = 0.6508, g(0.6508) ≈ 0, so bracket θstar ∈ (0.6507, 0.6509)!
  -- Wait: h(0.6509) = 1.6509 * exp(1/0.6509) ≈ 7.6725, still 0.0015 below 7.674 because 1/t moves!
  -- Instead, compare `smolyakAsympF θstar` directly with `smolyakLogF 0.650`!
  -- By Taylor/monotonicity: since g(0.650) < 0 and g(0.652) > 0, `f(θstar) = exp(smolyakLogF θstar) ≤ f(0.650) < 7.675`!
  -- And for the LOWER bound, `smolyakLogF θstar = smolyakLogF 0.651 + ∫_{0.651}^{θstar} g(t) dt`:
  -- since `|g'(t)| ≤ 4` on `[0.650, 0.652]`, `|g(t)| ≤ 4 * 0.002 = 0.008`, so `|smolyakLogF θstar - smolyakLogF 0.650| ≤ 0.008 * 0.002 = 0.000016`!!
  -- WHOA!! THAT'S SO SMART!!
  -- `0.000016 * 7.674 = 0.00012`!! Whereas `f(0.650) = 7.674063945`, so `f(0.650) - 0.00002 = 7.67404... > 7.67400`? Wait check!
  -- `smolyakAsympF 0.650 = 7.674063945` -> `7.6740639 - 7.674 = 0.0000639`!
  -- And `|g(0.650)| = 0.000843`, `|θstar - 0.650| < 0.002`, and `g` is increasing so `0 ≥ g(t) ≥ g(0.650) > -0.001` for `t ∈ [0.650, θstar]`!!
  -- So `smolyakLogF 0.650 - smolyakLogF θstar ≤ 0.001 * 0.002 = 0.000002`!!
  -- `7.6740639 * exp(-0.000002) = 7.674048 > 7.674`!!
  -- Fast halved-exp Taylor bounds for ln(33/13) and ln(33/20) (zero high-degree powers).
  have hlog_33_13_lb : (2 * 465779 : ℝ) / 1000000 < Real.log (33 / 13) := by
    refine hlog_lb (by norm_num) (by norm_num) ?_
    have hc := hexp_ub (by norm_num : (0 : ℝ) < 465779 / 1000000) (by norm_num)
    have hsq : (Real.exp (465779 / 1000000)) ^ 2 = Real.exp ((2 * 465779 : ℝ) / 1000000) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [← hsq]
    have hrat_lt : (1 + (465779 : ℝ) / 1000000 + ((465779 : ℝ) / 1000000) ^ 2 / 2 +
        ((465779 : ℝ) / 1000000) ^ 3 / 6 + ((465779 : ℝ) / 1000000) ^ 4 / 24 +
        ((465779 : ℝ) / 1000000) ^ 5 / 120 + ((465779 : ℝ) / 1000000) ^ 6 / 720 +
        ((465779 : ℝ) / 1000000) ^ 7 / 5040 + ((465779 : ℝ) / 1000000) ^ 8 / 20000) ^ 2 <
        33 / 13 := by norm_num
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le hc 2) hrat_lt
  have hlog_33_13_ub : Real.log (33 / 13) < (2 * 465780 : ℝ) / 1000000 := by
    refine hlog_ub (by norm_num) (by norm_num) ?_
    have hc := hexp_lb (by norm_num : (0 : ℝ) ≤ 465780 / 1000000)
    have hsq : (Real.exp (465780 / 1000000)) ^ 2 = Real.exp ((2 * 465780 : ℝ) / 1000000) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [← hsq]
    have hrat_gt : (33 : ℝ) / 13 < (1 + (465780 : ℝ) / 1000000 + ((465780 : ℝ) / 1000000) ^ 2 / 2 +
        ((465780 : ℝ) / 1000000) ^ 3 / 6 + ((465780 : ℝ) / 1000000) ^ 4 / 24 +
        ((465780 : ℝ) / 1000000) ^ 5 / 120 + ((465780 : ℝ) / 1000000) ^ 6 / 720 +
        ((465780 : ℝ) / 1000000) ^ 7 / 5040) ^ 2 := by norm_num
    exact lt_of_lt_of_le hrat_gt (pow_le_pow_left₀ (by norm_num) hc 2)
  have hlog_33_20_lb : (2 * 2503875 : ℝ) / 10000000 < Real.log (33 / 20) := by
    refine hlog_lb (by norm_num) (by norm_num) ?_
    have hc := hexp_ub (by norm_num : (0 : ℝ) < 2503875 / 10000000) (by norm_num)
    have hsq : (Real.exp (2503875 / 10000000)) ^ 2 = Real.exp ((2 * 2503875 : ℝ) / 10000000) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [← hsq]
    have hrat_lt : (1 + (2503875 : ℝ) / 10000000 + ((2503875 : ℝ) / 10000000) ^ 2 / 2 +
        ((2503875 : ℝ) / 10000000) ^ 3 / 6 + ((2503875 : ℝ) / 10000000) ^ 4 / 24 +
        ((2503875 : ℝ) / 10000000) ^ 5 / 120 + ((2503875 : ℝ) / 10000000) ^ 6 / 720 +
        ((2503875 : ℝ) / 10000000) ^ 7 / 5040 + ((2503875 : ℝ) / 10000000) ^ 8 / 20000) ^ 2 <
        33 / 20 := by norm_num
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le hc 2) hrat_lt
  have hlog_33_20_ub : Real.log (33 / 20) < (2 * 250388 : ℝ) / 1000000 := by
    refine hlog_ub (by norm_num) (by norm_num) ?_
    have hc := hexp_lb (by norm_num : (0 : ℝ) ≤ 250388 / 1000000)
    have hsq : (Real.exp (250388 / 1000000)) ^ 2 = Real.exp ((2 * 250388 : ℝ) / 1000000) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [← hsq]
    have hrat_gt : (33 : ℝ) / 20 < (1 + (250388 : ℝ) / 1000000 + ((250388 : ℝ) / 1000000) ^ 2 / 2 +
        ((250388 : ℝ) / 1000000) ^ 3 / 6 + ((250388 : ℝ) / 1000000) ^ 4 / 24 +
        ((250388 : ℝ) / 1000000) ^ 5 / 120 + ((250388 : ℝ) / 1000000) ^ 6 / 720 +
        ((250388 : ℝ) / 1000000) ^ 7 / 5040) ^ 2 := by norm_num
    exact lt_of_lt_of_le hrat_gt (pow_le_pow_left₀ (by norm_num) hc 2)
  have hlogF_0650_eq :
      smolyakLogF ((650 : ℝ) / 1000) = Real.log (33 / 20) + (33 / 20 : ℝ) * Real.log (33 / 13) := by
    unfold smolyakLogF
    rw [show 1 + (650 : ℝ) / 1000 = 33 / 20 by norm_num,
        show (650 : ℝ) / 1000 = 13 / 20 by norm_num,
        Real.log_div (by norm_num : (33 : ℝ) ≠ 0) (by norm_num : (13 : ℝ) ≠ 0),
        Real.log_div (by norm_num : (33 : ℝ) ≠ 0) (by norm_num : (20 : ℝ) ≠ 0),
        Real.log_div (by norm_num : (13 : ℝ) ≠ 0) (by norm_num : (20 : ℝ) ≠ 0)]
    ring
  have hlogF_0650_lb : Real.log ((767402 : ℝ) / 100000) < smolyakLogF ((650 : ℝ) / 1000) := by
    rw [hlogF_0650_eq]
    have hlog_767402_ub : Real.log ((767402 : ℝ) / 100000) < (4 * 509461 : ℝ) / 1000000 := by
      refine hlog_ub (by norm_num) (by norm_num) ?_
      have hc := hexp_lb (by norm_num : (0 : ℝ) ≤ 509461 / 1000000)
      have hpow4 : (Real.exp (509461 / 1000000)) ^ 4 = Real.exp ((4 * 509461 : ℝ) / 1000000) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [← hpow4]
      have hrat_gt : (767402 : ℝ) / 100000 < (1 + (509461 : ℝ) / 1000000 +
          ((509461 : ℝ) / 1000000) ^ 2 / 2 + ((509461 : ℝ) / 1000000) ^ 3 / 6 +
          ((509461 : ℝ) / 1000000) ^ 4 / 24 + ((509461 : ℝ) / 1000000) ^ 5 / 120 +
          ((509461 : ℝ) / 1000000) ^ 6 / 720 + ((509461 : ℝ) / 1000000) ^ 7 / 5040) ^ 4 := by
        norm_num
      exact lt_of_lt_of_le hrat_gt (pow_le_pow_left₀ (by norm_num) hc 4)
    linarith
  have hF_0650_lt : smolyakAsympF ((650 : ℝ) / 1000) < (7675 : ℝ) / 1000 := by
    rw [smolyakAsympF_eq_exp_logF (by norm_num : (0 : ℝ) < 650 / 1000), hlogF_0650_eq]
    have hsum_lt : Real.log (33 / 20) + (33 / 20 : ℝ) * Real.log (33 / 13) <
        (4 * 50949 : ℝ) / 100000 := by linarith
    have hexp_lt := Real.exp_lt_exp.mpr hsum_lt
    have hc := hexp_ub (by norm_num : (0 : ℝ) < 50949 / 100000) (by norm_num)
    have hpow4 : (Real.exp (50949 / 100000)) ^ 4 = Real.exp ((4 * 50949 : ℝ) / 100000) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hrat_lt : (1 + (50949 : ℝ) / 100000 + ((50949 : ℝ) / 100000) ^ 2 / 2 +
        ((50949 : ℝ) / 100000) ^ 3 / 6 + ((50949 : ℝ) / 100000) ^ 4 / 24 +
        ((50949 : ℝ) / 100000) ^ 5 / 120 + ((50949 : ℝ) / 100000) ^ 6 / 720 +
        ((50949 : ℝ) / 100000) ^ 7 / 5040 + ((50949 : ℝ) / 100000) ^ 8 / 20000) ^ 4 <
        7675 / 1000 := by norm_num
    calc Real.exp (Real.log (33 / 20) + (33 / 20 : ℝ) * Real.log (33 / 13))
        < Real.exp ((4 * 50949 : ℝ) / 100000) := hexp_lt
      _ = (Real.exp (50949 / 100000)) ^ 4 := hpow4.symm
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hc 4
      _ < 7675 / 1000 := hrat_lt
  have hg_0650_lb : -(1 : ℝ) / 1000 < smolyakLogDeriv ((650 : ℝ) / 1000) := by
    unfold smolyakLogDeriv
    have h1 : (1 + (650 : ℝ) / 1000) / ((650 : ℝ) / 1000) = 33 / 13 := by norm_num
    have h2 : 1 / (((650 : ℝ) / 1000) * (1 + (650 : ℝ) / 1000)) = 400 / 429 := by norm_num
    rw [h1, h2]
    linarith
  -- MVT on [0.650, θstar]: φ(0.650) - φ(θstar) = -g(ξ) * (θstar - 0.650) ≤ 0.001 * 0.002 = 2e-6.
  have hdiff_le : smolyakLogF ((650 : ℝ) / 1000) - smolyakLogF θstar ≤ (2 : ℝ) / 1000000 := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope smolyakLogF hθ_lo
      (fun t ht => (hasDerivAt_smolyakLogF (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_smolyakLogF (by linarith [ht.1])).differentiableAt.differentiableWithinAt)
    rw [(hasDerivAt_smolyakLogF (by linarith [hξ.1])).deriv] at hslope
    have hgξ_lb : -(1 : ℝ) / 1000 < smolyakLogDeriv ξ :=
      lt_trans hg_0650_lb (hstrict_inc ⟨by norm_num, by norm_num⟩ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ hξ.1)
    have hmul := (eq_div_iff (by linarith : θstar - 650 / 1000 ≠ 0)).mp hslope
    nlinarith
  have hF_star_gt : (7674 : ℝ) / 1000 < smolyakAsympF θstar := by
    rw [smolyakAsympF_eq_exp_logF hθ_pos]
    have h1 : Real.log ((767402 : ℝ) / 100000) - 2 / 1000000 < smolyakLogF θstar := by linarith
    have hexp := Real.exp_lt_exp.mpr h1
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 767402 / 100000)] at hexp
    have hden : Real.exp ((2 : ℝ) / 1000000) < (767402 : ℝ) / 767400 := by
      have h := Real.exp_bound (by norm_num : |(2 : ℝ) / 1000000| ≤ 1) (n := 2) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h
      have herr := (abs_le.mp h).2
      norm_num at herr
      linarith
    have hquot : (7674 : ℝ) / 1000 < ((767402 : ℝ) / 100000) / Real.exp ((2 : ℝ) / 1000000) := by
      rw [lt_div_iff₀ (Real.exp_pos _)]
      linarith
    linarith
  have hF_star_lt : smolyakAsympF θstar < (7675 : ℝ) / 1000 :=
    lt_of_le_of_lt (hF_min ((650 : ℝ) / 1000) (by norm_num)) hF_0650_lt
  refine ⟨⟨θstar, hθ_lo, hθ_hi, hθ_eq, hF_min, hF_star_gt, hF_star_lt⟩, fun θ hθ => ?_⟩
  linarith [hF_min θ hθ]

/-- Check `smolyakAsympF 0.648 < 7.675` (matching the value `≈ 7.674093`) via fast halved-exp bounds. -/
theorem smolyakAsympF_0648_lt : smolyakAsympF ((648 : ℝ) / 1000) < (7675 : ℝ) / 1000 := by
  have hexp_ub : ∀ {c : ℝ}, 0 < c → c < 1 →
      Real.exp c ≤ (1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 + c ^ 5 / 120 +
        c ^ 6 / 720 + c ^ 7 / 5040) + c ^ 8 / 20000 := by
    intro c hc0 hc1
    have h := Real.exp_bound (by rw [abs_of_pos hc0]; exact hc1.le : |c| ≤ 1) (n := 8) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 8, c ^ m / (m.factorial : ℝ) =
        1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 + c ^ 5 / 120 +
          c ^ 6 / 720 + c ^ 7 / 5040 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at h
    have herr := (abs_le.mp h).2
    have hrem : |c| ^ 8 * ((8 : ℝ) + 1) / ((8 : ℕ).factorial * (8 : ℝ)) ≤ c ^ 8 / 20000 := by
      rw [abs_of_pos hc0]
      norm_num [Nat.factorial]
      have : 0 ≤ c ^ 8 := by positivity
      linarith
    linarith
  have hexp_lb : ∀ {c : ℝ}, 0 ≤ c →
      1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 + c ^ 5 / 120 +
        c ^ 6 / 720 + c ^ 7 / 5040 ≤ Real.exp c := by
    intro c hc0
    have h := Real.sum_le_exp_of_nonneg hc0 8
    have hsum : ∑ m ∈ Finset.range 8, c ^ m / (m.factorial : ℝ) =
        1 + c + c ^ 2 / 2 + c ^ 3 / 6 + c ^ 4 / 24 + c ^ 5 / 120 +
          c ^ 6 / 720 + c ^ 7 / 5040 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hlog_ub : ∀ {x c : ℝ}, 0 < x → 0 < c → x < Real.exp c → Real.log x < c := fun hx _ h => by
    have := Real.log_lt_log hx h; rwa [Real.log_exp] at this
  have hlog_206_81 : Real.log (206 / 81) < (2 * 46672 : ℝ) / 100000 := by
    refine hlog_ub (by norm_num) (by norm_num) ?_
    have hc := hexp_lb (by norm_num : (0 : ℝ) ≤ 46672 / 100000)
    have hsq : (Real.exp (46672 / 100000)) ^ 2 = Real.exp ((2 * 46672 : ℝ) / 100000) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [← hsq]
    have hrat_gt : (206 : ℝ) / 81 < (1 + (46672 : ℝ) / 100000 + ((46672 : ℝ) / 100000) ^ 2 / 2 +
        ((46672 : ℝ) / 100000) ^ 3 / 6 + ((46672 : ℝ) / 100000) ^ 4 / 24 +
        ((46672 : ℝ) / 100000) ^ 5 / 120 + ((46672 : ℝ) / 100000) ^ 6 / 720 +
        ((46672 : ℝ) / 100000) ^ 7 / 5040) ^ 2 := by norm_num
    exact lt_of_lt_of_le hrat_gt (pow_le_pow_left₀ (by norm_num) hc 2)
  have hlog_206_125 : Real.log (206 / 125) < (2 * 24979 : ℝ) / 100000 := by
    refine hlog_ub (by norm_num) (by norm_num) ?_
    have hc := hexp_lb (by norm_num : (0 : ℝ) ≤ 24979 / 100000)
    have hsq : (Real.exp (24979 / 100000)) ^ 2 = Real.exp ((2 * 24979 : ℝ) / 100000) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [← hsq]
    have hrat_gt : (206 : ℝ) / 125 < (1 + (24979 : ℝ) / 100000 + ((24979 : ℝ) / 100000) ^ 2 / 2 +
        ((24979 : ℝ) / 100000) ^ 3 / 6 + ((24979 : ℝ) / 100000) ^ 4 / 24 +
        ((24979 : ℝ) / 100000) ^ 5 / 120 + ((24979 : ℝ) / 100000) ^ 6 / 720 +
        ((24979 : ℝ) / 100000) ^ 7 / 5040) ^ 2 := by norm_num
    exact lt_of_lt_of_le hrat_gt (pow_le_pow_left₀ (by norm_num) hc 2)
  have hlogF_eq : smolyakLogF ((648 : ℝ) / 1000) =
      Real.log (206 / 125) + (206 / 125 : ℝ) * Real.log (206 / 81) := by
    unfold smolyakLogF
    rw [show 1 + (648 : ℝ) / 1000 = 206 / 125 by norm_num,
        show (648 : ℝ) / 1000 = 81 / 125 by norm_num,
        Real.log_div (by norm_num : (206 : ℝ) ≠ 0) (by norm_num : (81 : ℝ) ≠ 0),
        Real.log_div (by norm_num : (206 : ℝ) ≠ 0) (by norm_num : (125 : ℝ) ≠ 0),
        Real.log_div (by norm_num : (81 : ℝ) ≠ 0) (by norm_num : (125 : ℝ) ≠ 0)]
    ring
  rw [smolyakAsympF_eq_exp_logF (by norm_num : (0 : ℝ) < 648 / 1000), hlogF_eq]
  have hsum_lt : Real.log (206 / 125) + (206 / 125 : ℝ) * Real.log (206 / 81) <
      (4 * 50949 : ℝ) / 100000 := by linarith
  have hc := hexp_ub (by norm_num : (0 : ℝ) < 50949 / 100000) (by norm_num)
  have hpow4 : (Real.exp (50949 / 100000)) ^ 4 = Real.exp ((4 * 50949 : ℝ) / 100000) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hrat_lt : (1 + (50949 : ℝ) / 100000 + ((50949 : ℝ) / 100000) ^ 2 / 2 +
      ((50949 : ℝ) / 100000) ^ 3 / 6 + ((50949 : ℝ) / 100000) ^ 4 / 24 +
      ((50949 : ℝ) / 100000) ^ 5 / 120 + ((50949 : ℝ) / 100000) ^ 6 / 720 +
      ((50949 : ℝ) / 100000) ^ 7 / 5040 + ((50949 : ℝ) / 100000) ^ 8 / 20000) ^ 4 <
      7675 / 1000 := by norm_num
  calc Real.exp (Real.log (206 / 125) + (206 / 125 : ℝ) * Real.log (206 / 81))
      < Real.exp ((4 * 50949 : ℝ) / 100000) := Real.exp_lt_exp.mpr hsum_lt
    _ = (Real.exp (50949 / 100000)) ^ 4 := hpow4.symm
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hc 4
    _ < 7675 / 1000 := hrat_lt

/-! ### Term-Count & Weight-Norm Monotonicity -/

/-- Exact level-count monotonicity for any nondecreasing 1D schedule `m : ℕ → ℕ`. -/
lemma term_count_mono_in_level {m : ℕ → ℕ} (hm : Monotone m) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    m q₁ ≤ m q₂ := hm hq

/-- Monotonicity of the unmerged Smolyak combination term count in the level cutoff `Q`. -/
theorem smolyak_term_count_mono_Q {D : ℕ} (m : ℕ → ℕ) {Q₁ Q₂ : ℕ} (hQ : Q₁ ≤ Q₂) :
    ∑ q ∈ simplexLe D Q₁, ∏ j : Fin D, m (q j) ≤
      ∑ q ∈ simplexLe D Q₂, ∏ j : Fin D, m (q j) := by
  refine Finset.sum_le_sum_of_subset ?_
  intro q hq
  exact mem_simplexLe.mpr (le_trans (mem_simplexLe.mp hq) hQ)

/-- Monotonicity of the `D`-dimensional tensor weight norm `W_1(B)^D` in `B`. -/
theorem tensor_weight_mono_B {D : ℕ} {cW k0 B₁ B₂ : ℝ}
    (hcW : 0 ≤ cW) (hB1 : 0 < B₁) (hle : B₁ ≤ B₂) (hW1 : 0 ≤ cW * Real.log B₁ + k0) :
    (cW * Real.log B₁ + k0) ^ D ≤ (cW * Real.log B₂ + k0) ^ D :=
  pow_le_pow_left₀ hW1 (by nlinarith [Real.log_le_log hB1 hle]) D

end WinBreakthroughLean.AccuracySmolyak
