import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Explicit One-Scale Gaussian Indicator Constructions on `ℤ^D`

This module formalizes two explicit isotropic, zero-frequency Gaussian constructions approximating
the box indicator `1_{[0,B)^D}` in the polynomially weighted `ℓ¹(ℤ^D)` norm with weight
`v_B(z) = (1 + ‖z‖_∞ / B)⁴`:

1. **Construction A (one-scale point atoms):** for all `D ≥ 1`, `B ≥ 1`, `0 < ε ≤ 1`,
   `K_D = 528 D 34^{D-1}`, `y_pa = (1/π) log(K_D B^D / ε)`, placing one unit-weight isotropic
   Gaussian of width `y_pa` at each integer point `c ∈ [0, B)^D` yields
   - `N = B^D` atoms, `W = B^D` total `ℓ¹` weight (both independent of `ε`),
   - single scale `y_min = y_max = y_pa ≥ 1 ≥ B⁻²`,
   - explicit tail constant `C_* = 2 ∑_{n ≥ 1} (1 + n)⁴ exp(-π(n² - 1)) < 33`,
   - total weighted `ℓ¹(ℤ^D)` error `≤ 16 B^D (P^D - 1) ≤ ε`.

2. **Construction B (`B = 2`, single atom):** for all `D ≥ 1`, `0 < ε ≤ 1`,
   `K_{2,D} = 3321 D 4^D / 16`, `y_{2,D} = (1 / (2π)) log(K_{2,D} / ε)`, the single isotropic
   Gaussian centered at `c = (1/2) 1` with width `y_{2,D}` and weight
   `w = exp(π y_{2,D} D / 4) = (K_{2,D} / ε)^{D/8}` yields
   - `N = 1` atom (refuting any universal `N ≥ 2^D` lower bound),
   - `y_{2,D} > 1 > 1/4 = 2⁻²`,
   - exact value `1` on every point of `{0, 1}^D`,
   - total weighted `ℓ¹(ℤ^D)` error `≤ ε`.
-/

namespace WinWallLean.OneScaleConstructions

open scoped BigOperators

/-! ## Shared Definitions: Box, `ℓ∞` Weight, and Product Summability -/

/-- The discrete box `[0, B)^D ⊂ ℤ^D`. -/
def boxFinset (D B : ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun _ : Fin D => Finset.Ico (0 : ℤ) (B : ℤ)

theorem card_boxFinset (D B : ℕ) : (boxFinset D B).card = B ^ D := by
  simp [boxFinset, Fintype.card_piFinset]

theorem mem_boxFinset_iff {D B : ℕ} {z : Fin D → ℤ} :
    z ∈ boxFinset D B ↔ ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) := by
  simp [boxFinset, Fintype.mem_piFinset, Finset.mem_Ico]

/-- The `ℓ∞` norm `‖z‖_∞ = max_j |z_j|` for `z ∈ ℤ^D` (`D ≥ 1`). -/
noncomputable def linfNorm {D : ℕ} (hD : 1 ≤ D) (z : Fin D → ℤ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ fun j : Fin D => |(z j : ℝ)|

theorem abs_coord_le_linfNorm {D : ℕ} (hD : 1 ≤ D) (z : Fin D → ℤ) (j : Fin D) :
    |(z j : ℝ)| ≤ linfNorm hD z :=
  Finset.le_sup' (f := fun i : Fin D => |(z i : ℝ)|) (Finset.mem_univ j)

theorem linfNorm_nonneg {D : ℕ} (hD : 1 ≤ D) (z : Fin D → ℤ) : 0 ≤ linfNorm hD z :=
  le_trans (abs_nonneg (z ⟨0, hD⟩ : ℝ)) (abs_coord_le_linfNorm hD z ⟨0, hD⟩)

theorem exists_coord_eq_linfNorm {D : ℕ} (hD : 1 ≤ D) (z : Fin D → ℤ) :
    ∃ j : Fin D, |(z j : ℝ)| = linfNorm hD z := by
  unfold linfNorm
  rcases Finset.exists_mem_eq_sup' (⟨⟨0, hD⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin D)).Nonempty)
    (fun j : Fin D => |(z j : ℝ)|) with ⟨j, _, hj⟩
  exact ⟨j, hj.symm⟩

/-- The polynomial error weight `(1 + ‖z‖_∞ / B)⁴`. -/
noncomputable def infWeight {D : ℕ} (hD : 1 ≤ D) (B : ℕ) (z : Fin D → ℤ) : ℝ :=
  (1 + linfNorm hD z / (B : ℝ)) ^ 4

/-- Decomposition equivalence `Unit ⊕ ℕ ⊕ ℕ ≃ ℤ` sending `inl () ↦ 0`, `inr (inl n) ↦ n + 1`,
    `inr (inr n) ↦ -(n + 1)`. -/
private def intSplitEquiv : (Unit ⊕ ℕ ⊕ ℕ) ≃ ℤ where
  toFun
    | .inl () => 0
    | .inr (.inl n) => Int.ofNat (n + 1)
    | .inr (.inr n) => Int.negSucc n
  invFun
    | Int.ofNat 0 => .inl ()
    | Int.ofNat (n + 1) => .inr (.inl n)
    | Int.negSucc n => .inr (.inr n)
  left_inv x := by rcases x with ⟨⟩ | n | n <;> rfl
  right_inv z := by
    cases z with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl

private lemma summable_int_of_tails {f : ℤ → ℝ}
    (hpos : Summable (fun n : ℕ => f ((n : ℤ) + 1)))
    (hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1)))) :
    Summable f := by
  refine intSplitEquiv.summable_iff.mp ?_
  have hs0 : Summable ((f ∘ intSplitEquiv) ∘ Sum.inl) := (hasSum_fintype _).summable
  have hs1 : Summable (((f ∘ intSplitEquiv) ∘ Sum.inr) ∘ Sum.inl) :=
    hpos.congr fun n => by simp [intSplitEquiv, Function.comp]
  have hs2 : Summable (((f ∘ intSplitEquiv) ∘ Sum.inr) ∘ Sum.inr) :=
    hneg.congr fun n => by simp [intSplitEquiv, Function.comp, Int.negSucc_eq]
  have hs12 : Summable ((f ∘ intSplitEquiv) ∘ Sum.inr) :=
    Summable.sum (f := (f ∘ intSplitEquiv) ∘ Sum.inr) hs1 hs2
  exact Summable.sum (f := f ∘ intSplitEquiv) hs0 hs12

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    (∑' z : ℤ, f z) = f 0 + (∑' n : ℕ, f ((n : ℤ) + 1)) + (∑' n : ℕ, f (-((n : ℤ) + 1))) := by
  have hcomp : Summable (f ∘ intSplitEquiv) := intSplitEquiv.summable_iff.mpr hf
  have hs0 : Summable ((f ∘ intSplitEquiv) ∘ Sum.inl) := (hasSum_fintype _).summable
  have hs_inr : Summable ((f ∘ intSplitEquiv) ∘ Sum.inr) :=
    hcomp.comp_injective Sum.inr_injective
  have hs1 : Summable (((f ∘ intSplitEquiv) ∘ Sum.inr) ∘ Sum.inl) :=
    hs_inr.comp_injective Sum.inl_injective
  have hs2 : Summable (((f ∘ intSplitEquiv) ∘ Sum.inr) ∘ Sum.inr) :=
    hs_inr.comp_injective Sum.inr_injective
  rw [← intSplitEquiv.tsum_eq f]
  change (∑' x : Unit ⊕ ℕ ⊕ ℕ, (f ∘ intSplitEquiv) x) = _
  rw [Summable.tsum_sum hs0 hs_inr]
  have hinner : (∑' i : ℕ ⊕ ℕ, (f ∘ intSplitEquiv) (Sum.inr i)) =
      (∑' n : ℕ, f ((n : ℤ) + 1)) + (∑' n : ℕ, f (-((n : ℤ) + 1))) := by
    change (∑' i : ℕ ⊕ ℕ, ((f ∘ intSplitEquiv) ∘ Sum.inr) i) = _
    rw [Summable.tsum_sum hs1 hs2]
    congr 1
  rw [hinner, tsum_fintype]
  have hu : ∑ x : Unit, (f ∘ intSplitEquiv) (Sum.inl x) = f 0 := by simp [intSplitEquiv]
  rw [hu]; ring

/-- Product of summable nonnegative 1D functions on `ℤ` is summable on `ℤ^D`, with `tsum` equal
    to the `D`-th power of the 1D `tsum`. -/
private lemma summable_and_tsum_prod_pow {D : ℕ} {f : ℤ → ℝ}
    (hfnn : ∀ n : ℤ, 0 ≤ f n) (hfs : Summable f) :
    Summable (fun z : Fin D → ℤ => ∏ j : Fin D, f (z j)) ∧
    (∑' z : Fin D → ℤ, ∏ j : Fin D, f (z j)) = (∑' n : ℤ, f n) ^ D := by
  induction D with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · rw [tsum_eq_single Fin.elim0 (fun z hz => (hz (Subsingleton.elim z _)).elim)]
      simp
  | succ D ih =>
    let e : (ℤ × (Fin D → ℤ)) ≃ (Fin (D + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (D + 1) => ℤ)
    have hprod_nn : ∀ p : ℤ × (Fin D → ℤ), 0 ≤ f p.1 * ∏ j : Fin D, f (p.2 j) :=
      fun p => mul_nonneg (hfnn p.1) (Finset.prod_nonneg fun _ _ => hfnn _)
    have hprod_s : Summable (fun p : ℤ × (Fin D → ℤ) => f p.1 * ∏ j : Fin D, f (p.2 j)) :=
      (summable_prod_of_nonneg hprod_nn).2
        ⟨fun n => ih.1.mul_left (f n),
         (hfs.mul_right (∑' z' : Fin D → ℤ, ∏ j : Fin D, f (z' j))).congr fun n =>
           (tsum_mul_left).symm⟩
    have hcomp_s : Summable (fun z : Fin (D + 1) → ℤ => ∏ j : Fin (D + 1), f (z j)) := by
      have hcongr : (fun p : ℤ × (Fin D → ℤ) => ∏ j : Fin (D + 1), f (e p j)) =
          (fun p : ℤ × (Fin D → ℤ) => f p.1 * ∏ j : Fin D, f (p.2 j)) := by
        funext ⟨z₀, z'⟩; simp [e, Fin.prod_univ_succ]
      exact e.summable_iff.mp (hprod_s.congr fun ⟨z₀, z'⟩ => by simp [e, Fin.prod_univ_succ])
    refine ⟨hcomp_s, ?_⟩
    rw [← e.tsum_eq]
    have hstep : (∑' p : ℤ × (Fin D → ℤ), ∏ j : Fin (D + 1), f (e p j)) =
        ∑' p : ℤ × (Fin D → ℤ), f p.1 * ∏ j : Fin D, f (p.2 j) :=
      tsum_congr fun ⟨z₀, z'⟩ => by simp [e, Fin.prod_univ_succ]
    have hmul : (∑' p : ℤ × (Fin D → ℤ), f p.1 * ∏ j : Fin D, f (p.2 j)) =
        (∑' n : ℤ, f n) * (∑' z' : Fin D → ℤ, ∏ j : Fin D, f (z' j)) :=
      (hfs.tsum_mul_tsum ih.1 hprod_s).symm
    rw [hstep, hmul, ih.2, pow_succ']

/-- General product summability for distinct nonnegative 1D functions `f : Fin D → ℤ → ℝ`. -/
private lemma summable_and_tsum_pi_prod {D : ℕ} {f : Fin D → ℤ → ℝ}
    (hfnn : ∀ j n, 0 ≤ f j n) (hfs : ∀ j, Summable (f j)) :
    Summable (fun z : Fin D → ℤ => ∏ j : Fin D, f j (z j)) ∧
    (∑' z : Fin D → ℤ, ∏ j : Fin D, f j (z j)) = ∏ j : Fin D, ∑' n : ℤ, f j n := by
  induction D with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · rw [tsum_eq_single Fin.elim0 (fun z hz => (hz (Subsingleton.elim z _)).elim)]
      simp
  | succ D ih =>
    let e : (ℤ × (Fin D → ℤ)) ≃ (Fin (D + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (D + 1) => ℤ)
    have htail := ih (f := fun j => f j.succ) (fun j => hfnn j.succ) (fun j => hfs j.succ)
    have hprod_nn : ∀ p : ℤ × (Fin D → ℤ), 0 ≤ f 0 p.1 * ∏ j : Fin D, f j.succ (p.2 j) :=
      fun p => mul_nonneg (hfnn 0 p.1) (Finset.prod_nonneg fun j _ => hfnn j.succ _)
    have hprod_s : Summable (fun p : ℤ × (Fin D → ℤ) => f 0 p.1 * ∏ j : Fin D, f j.succ (p.2 j)) :=
      (summable_prod_of_nonneg hprod_nn).2
        ⟨fun n => htail.1.mul_left (f 0 n),
         ((hfs 0).mul_right (∑' z' : Fin D → ℤ, ∏ j : Fin D, f j.succ (z' j))).congr fun n =>
           (tsum_mul_left).symm⟩
    have hcomp_s : Summable (fun z : Fin (D + 1) → ℤ => ∏ j : Fin (D + 1), f j (z j)) := by
      have hcongr : (fun p : ℤ × (Fin D → ℤ) => ∏ j : Fin (D + 1), f j (e p j)) =
          (fun p : ℤ × (Fin D → ℤ) => f 0 p.1 * ∏ j : Fin D, f j.succ (p.2 j)) := by
        funext ⟨z₀, z'⟩; simp [e, Fin.prod_univ_succ]
      exact e.summable_iff.mp (hprod_s.congr fun ⟨z₀, z'⟩ => by simp [e, Fin.prod_univ_succ])
    refine ⟨hcomp_s, ?_⟩
    rw [← e.tsum_eq]
    have hstep : (∑' p : ℤ × (Fin D → ℤ), ∏ j : Fin (D + 1), f j (e p j)) =
        ∑' p : ℤ × (Fin D → ℤ), f 0 p.1 * ∏ j : Fin D, f j.succ (p.2 j) :=
      tsum_congr fun ⟨z₀, z'⟩ => by simp [e, Fin.prod_univ_succ]
    have hmul : (∑' p : ℤ × (Fin D → ℤ), f 0 p.1 * ∏ j : Fin D, f j.succ (p.2 j)) =
        (∑' n : ℤ, f 0 n) * (∑' z' : Fin D → ℤ, ∏ j : Fin D, f j.succ (z' j)) :=
      ((hfs 0).tsum_mul_tsum htail.1 hprod_s).symm
    rw [hstep, hmul, htail.2, Fin.prod_univ_succ]

/-! ## 1. Construction A: One-Scale Point-Atom Construction -/

/-- Constant `K_D = 528 D 34^{D-1}`. -/
noncomputable def K_pa (D : ℕ) : ℝ := 528 * (D : ℝ) * (34 : ℝ) ^ (D - 1)

/-- Single scale `y_pa = (1 / π) log(K_D B^D / ε)`. -/
noncomputable def y_pa (D B : ℕ) (ε : ℝ) : ℝ :=
  (1 / Real.pi) * Real.log (K_pa D * (B : ℝ) ^ D / ε)

/-- The one-scale point-atom superposition `g(z) = ∑_{c ∈ [0, B)^D} exp(-π y ‖z - c‖²)`. -/
noncomputable def g_pa (D B : ℕ) (y : ℝ) (z : Fin D → ℤ) : ℝ :=
  ∑ c ∈ boxFinset D B, Real.exp (-Real.pi * y * ∑ j : Fin D, ((z j : ℝ) - (c j : ℝ)) ^ 2)

/-- Number of atoms in Construction A equals `B^D` (independent of `ε`). -/
theorem point_atom_count (D B : ℕ) : (boxFinset D B).card = B ^ D :=
  card_boxFinset D B

/-- Total `ℓ¹` weight in Construction A equals `B^D` (independent of `ε`). -/
theorem point_atom_weight (D B : ℕ) : ∑ _c ∈ boxFinset D B, |(1 : ℝ)| = (B : ℝ) ^ D := by
  simp [card_boxFinset]

/-- Coarse-tail scale bound: `y_pa ≥ 1` (and hence `y_pa ≥ B⁻²`) for `D ≥ 1, B ≥ 1, 0 < ε ≤ 1`. -/
theorem y_pa_ge_one {D B : ℕ} (hD : 1 ≤ D) (hB : 1 ≤ B) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ y_pa D B ε := by
  unfold y_pa K_pa
  rw [show (1 : ℝ) ≤ (1 / Real.pi) * Real.log (528 * (D : ℝ) * (34 : ℝ) ^ (D - 1) * (B : ℝ) ^ D / ε)
      ↔ Real.pi ≤ Real.log (528 * (D : ℝ) * (34 : ℝ) ^ (D - 1) * (B : ℝ) ^ D / ε) by
    rw [one_div_mul_eq_div, le_div_iff₀ Real.pi_pos, one_mul]]
  have harg : (528 : ℝ) ≤ 528 * (D : ℝ) * (34 : ℝ) ^ (D - 1) * (B : ℝ) ^ D / ε := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hB1 : (1 : ℝ) ≤ (B : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hB)
    have h34 : (1 : ℝ) ≤ (34 : ℝ) ^ (D - 1) := one_le_pow₀ (by norm_num)
    have hprod1 : (1 : ℝ) ≤ (D : ℝ) * (34 : ℝ) ^ (D - 1) * (B : ℝ) ^ D :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 h34) hB1
    rw [le_div_iff₀ hε0]
    nlinarith
  have hexp : Real.exp Real.pi < 528 := by
    have h1 : Real.exp Real.pi ≤ Real.exp 4 := Real.exp_le_exp.mpr (le_trans Real.pi_lt_d2.le (by norm_num))
    have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
    norm_num at h3
    linarith
  have hlog := Real.log_le_log (Real.exp_pos Real.pi) (le_trans hexp.le harg)
  rwa [Real.log_exp] at hlog

theorem y_pa_ge_inv_B_sq {D B : ℕ} (hD : 1 ≤ D) (hB : 1 ≤ B) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((B : ℝ)⁻¹) ^ 2 ≤ y_pa D B ε := by
  have h1 : ((B : ℝ)⁻¹) ^ 2 ≤ 1 := by
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hinv : (B : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
    have hnn : (0 : ℝ) ≤ (B : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg B)
    nlinarith
  exact h1.trans (y_pa_ge_one hD hB hε0 hε1)

/-- Explicit tail constant `C_* = 2 ∑_{n ≥ 1} (1 + n)⁴ exp(-π (n² - 1)) < 33`. -/
theorem C_star_lt_33 :
    2 * ∑' n : ℕ, ((1 + ((n + 1 : ℕ) : ℝ)) ^ 4 * Real.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 1))) < 33 := by
  let a : ℕ → ℝ := fun n => (1 + ((n + 1 : ℕ) : ℝ)) ^ 4 * Real.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 1))
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n => by positivity
  have htail_bd : ∀ m : ℕ, a (m + 1) ≤ 81 * Real.exp (-3 * Real.pi) * (Real.exp (-1)) ^ m := by
    intro m
    dsimp [a]
    have hpoly : (1 + ((m + 2 : ℕ) : ℝ)) ^ 4 ≤ 81 * Real.exp (2 * (m : ℝ)) := by
      have h1 : 1 + ((m + 2 : ℕ) : ℝ) = 3 * (1 + (m : ℝ) / 3) := by push_cast; ring
      have h2 : 1 + (m : ℝ) / 3 ≤ Real.exp ((m : ℝ) / 3) := by linarith [Real.add_one_le_exp ((m : ℝ) / 3)]
      have h3 : (1 + ((m + 2 : ℕ) : ℝ)) ^ 4 ≤ (3 * Real.exp ((m : ℝ) / 3)) ^ 4 := by
        rw [h1]; exact pow_le_pow_left₀ (by positivity) (by linarith) 4
      have h4 : (3 * Real.exp ((m : ℝ) / 3)) ^ 4 = 81 * Real.exp (4 * (m : ℝ) / 3) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
      rw [h4] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])) (by norm_num))
    have hexp_bd : Real.exp (-Real.pi * (((m + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤
        Real.exp (-3 * Real.pi - 5 * Real.pi * (m : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by simpa [sq] using (Nat.cast_le (α := ℝ).mpr (Nat.le_mul_self m))
      have hsq : 3 + 5 * (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; linarith
      nlinarith [Real.pi_pos]
    calc (1 + ((m + 2 : ℕ) : ℝ)) ^ 4 * Real.exp (-Real.pi * (((m + 2 : ℕ) : ℝ) ^ 2 - 1))
        ≤ (81 * Real.exp (2 * (m : ℝ))) * Real.exp (-3 * Real.pi - 5 * Real.pi * (m : ℝ)) :=
          mul_le_mul hpoly hexp_bd (Real.exp_pos _).le (by positivity)
      _ = 81 * Real.exp (-3 * Real.pi) * Real.exp ((2 - 5 * Real.pi) * (m : ℝ)) := by
          rw [mul_assoc 81, mul_assoc 81, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ 81 * Real.exp (-3 * Real.pi) * Real.exp (-(m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) m]
      _ = 81 * Real.exp (-3 * Real.pi) * (Real.exp (-1)) ^ m := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hgeom_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have htail_summ : Summable (fun m : ℕ => a (m + 1)) :=
    Summable.of_nonneg_of_le (fun m => ha_nn (m + 1)) htail_bd
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).mul_left _)
  have ha_summ : Summable a := (summable_nat_add_iff 1).mp htail_summ
  have hsplit : ∑' n : ℕ, a n = a 0 + ∑' m : ℕ, a (m + 1) := ha_summ.tsum_eq_zero_add
  have ha0 : a 0 = 16 := by dsimp [a]; norm_num
  have htail_le : ∑' m : ℕ, a (m + 1) ≤ 81 * Real.exp (-3 * Real.pi) / (1 - Real.exp (-1)) := by
    refine (Summable.tsum_le_tsum htail_bd htail_summ
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt, div_eq_mul_inv]
  have hrem_lt : 2 * (81 * Real.exp (-3 * Real.pi) / (1 - Real.exp (-1))) < 1 := by
    have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he_neg1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) he_gt
    have hdenom : (1 / 2 : ℝ) < 1 - Real.exp (-1) := by linarith
    have h9 : (512 : ℝ) < Real.exp (3 * Real.pi) := by
      have h1 : (2 : ℝ) ^ 9 < (Real.exp 1) ^ 9 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h1; norm_num at h1
      exact lt_of_lt_of_le h1 (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three]))
    have he_neg3 : Real.exp (-3 * Real.pi) < 1 / 512 := by
      rw [show -3 * Real.pi = -(3 * Real.pi) by ring, Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h9
    have hdiv : 81 * Real.exp (-3 * Real.pi) / (1 - Real.exp (-1)) <
        81 * (1 / 512) / (1 / 2) := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [Real.exp_pos (-3 * Real.pi)]
    linarith
  change 2 * ∑' n : ℕ, a n < 33
  linarith

/-- One-dimensional factor `P = ∑' n : ℤ, (1 + |n| / B)⁴ exp(-π y n²)`. -/
noncomputable def P_factor (B : ℕ) (y : ℝ) : ℝ :=
  ∑' n : ℤ, (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * y * (n : ℝ) ^ 2)

/-- Summability and bound `P - 1 ≤ 33 exp(-π y)` for `B ≥ 1`, `y ≥ 1`. -/
theorem summable_and_P_factor_sub_one_le {B : ℕ} (hB : 1 ≤ B) {y : ℝ} (hy : 1 ≤ y) :
    Summable (fun n : ℤ => (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) ∧
    P_factor B y - 1 ≤ 33 * Real.exp (-Real.pi * y) := by
  let f : ℤ → ℝ := fun n => (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * y * (n : ℝ) ^ 2)
  let a : ℕ → ℝ := fun n => (1 + ((n + 1 : ℕ) : ℝ)) ^ 4 * Real.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 1))
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hpos_bd : ∀ n : ℕ, f (n + 1 : ℕ) ≤ Real.exp (-Real.pi * y) * a n := by
    intro n
    dsimp [f, a]
    have hpoly : (1 + |(((n + 1 : ℕ) : ℤ) : ℝ)| / (B : ℝ)) ^ 4 ≤ (1 + ((n + 1 : ℕ) : ℝ)) ^ 4 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 4
      have hdiv : |(((n + 1 : ℕ) : ℤ) : ℝ)| / (B : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        rw [show |(((n + 1 : ℕ) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) by
          exact abs_of_nonneg (Nat.cast_nonneg _)]
        exact div_le_self (Nat.cast_nonneg _) hB1
      linarith
    have hexp : Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) ≤
        Real.exp (-Real.pi * y) * Real.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
      have hdiff : -Real.pi * y + -Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 1) -
          (-Real.pi * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) =
          Real.pi * (y - 1) * (((n + 1 : ℕ) : ℝ) ^ 2 - 1) := by push_cast; ring
      have hge : 0 ≤ Real.pi * (y - 1) * (((n + 1 : ℕ) : ℝ) ^ 2 - 1) :=
        mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hnn
      linarith
    calc (1 + |(((n + 1 : ℕ) : ℤ) : ℝ)| / (B : ℝ)) ^ 4 *
            Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2)
        ≤ (1 + ((n + 1 : ℕ) : ℝ)) ^ 4 *
            (Real.exp (-Real.pi * y) * Real.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 1))) :=
          mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)
      _ = Real.exp (-Real.pi * y) *
            ((1 + ((n + 1 : ℕ) : ℝ)) ^ 4 * Real.exp (-Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
          ring
  have ha_summ : Summable a := by
    have htail : Summable (fun m : ℕ => a (m + 1)) := by
      refine Summable.of_nonneg_of_le (fun _ => by dsimp [a]; positivity) (fun m => ?_)
        ((summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))).mul_left
            (81 * Real.exp (-3 * Real.pi)))
      dsimp [a]
      have h1 : 1 + ((m + 2 : ℕ) : ℝ) = 3 * (1 + (m : ℝ) / 3) := by push_cast; ring
      have h2 : 1 + (m : ℝ) / 3 ≤ Real.exp ((m : ℝ) / 3) := by linarith [Real.add_one_le_exp ((m : ℝ) / 3)]
      have hpoly : (1 + ((m + 2 : ℕ) : ℝ)) ^ 4 ≤ 81 * Real.exp (2 * (m : ℝ)) := by
        have h3 : (1 + ((m + 2 : ℕ) : ℝ)) ^ 4 ≤ (3 * Real.exp ((m : ℝ) / 3)) ^ 4 := by
          rw [h1]
          exact pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * (1 + (m : ℝ) / 3))
            (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3)) 4
        rw [mul_pow, ← Real.exp_nat_mul] at h3
        have h3' : (1 + ((m + 2 : ℕ) : ℝ)) ^ 4 ≤ 81 * Real.exp ((4 : ℝ) * ((m : ℝ) / 3)) := by
          norm_num at h3 ⊢; exact h3
        refine h3'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hexp : Real.exp (-Real.pi * (((m + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤
          Real.exp (-3 * Real.pi - 5 * Real.pi * (m : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by simpa [sq] using (Nat.cast_le (α := ℝ).mpr (Nat.le_mul_self m))
        have hsq : 3 + 5 * (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; linarith
        nlinarith [Real.pi_pos]
      calc (1 + ((m + 2 : ℕ) : ℝ)) ^ 4 * Real.exp (-Real.pi * (((m + 2 : ℕ) : ℝ) ^ 2 - 1))
          ≤ (81 * Real.exp (2 * (m : ℝ))) * Real.exp (-3 * Real.pi - 5 * Real.pi * (m : ℝ)) :=
            mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)
        _ = 81 * Real.exp (-3 * Real.pi) * Real.exp ((2 - 5 * Real.pi) * (m : ℝ)) := by
            rw [mul_assoc 81, mul_assoc 81, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ 81 * Real.exp (-3 * Real.pi) * (Real.exp (-1)) ^ m := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.exp_nat_mul]
            exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) m])
    exact (summable_nat_add_iff 1).mp htail
  have hf_even : ∀ n : ℤ, f (-n) = f n := fun n => by
    dsimp [f]; simp [abs_neg]
  have hf_pos_summ : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    Summable.of_nonneg_of_le (fun _ => by dsimp [f]; positivity)
      (fun n => by simpa [Int.cast_natCast] using hpos_bd n) (ha_summ.mul_left _)
  have hf_neg_summ : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hf_pos_summ.congr fun n => (hf_even ((n : ℤ) + 1)).symm
  have hf_summ : Summable f := summable_int_of_tails hf_pos_summ hf_neg_summ
  refine ⟨hf_summ, ?_⟩
  have hf_split : ∑' n : ℤ, f n = f 0 + 2 * ∑' n : ℕ, f ((n : ℤ) + 1) := by
    rw [tsum_int_split hf_summ]
    have hneg_eq : ∑' n : ℕ, f (-((n : ℤ) + 1)) = ∑' n : ℕ, f ((n : ℤ) + 1) :=
      tsum_congr fun n => hf_even ((n : ℤ) + 1)
    rw [hneg_eq]; ring
  have hf0 : f 0 = 1 := by dsimp [f]; simp
  have htsum_le : ∑' n : ℕ, f ((n : ℤ) + 1) ≤ Real.exp (-Real.pi * y) * ∑' n : ℕ, a n := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun n => by simpa [Int.cast_natCast] using hpos_bd n)
      hf_pos_summ (ha_summ.mul_left _)
  have hC : 2 * ∑' n : ℕ, a n < 33 := C_star_lt_33
  change (∑' n : ℤ, f n) - 1 ≤ 33 * Real.exp (-Real.pi * y)
  nlinarith [Real.exp_pos (-Real.pi * y)]

/-- **Construction A main theorem:**
    The one-scale point-atom superposition `g_pa D B (y_pa D B ε)` has `N = W = B^D`,
    `y_min = y_max = y_pa D B ε ≥ 1 ≥ B⁻²`, and weighted `ℓ¹(ℤ^D)` error `≤ ε` for all
    `D ≥ 1`, `B ≥ 1`, `0 < ε ≤ 1`. -/
theorem point_atom_weighted_error_le {D B : ℕ} (hD : 1 ≤ D) (hB : 1 ≤ B)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Summable (fun z : Fin D → ℤ =>
      infWeight hD B z * |g_pa D B (y_pa D B ε) z - (if z ∈ boxFinset D B then 1 else 0)|) ∧
    (∑' z : Fin D → ℤ,
      infWeight hD B z * |g_pa D B (y_pa D B ε) z - (if z ∈ boxFinset D B then 1 else 0)|) ≤ ε := by
  set y : ℝ := y_pa D B ε
  have hy : 1 ≤ y := y_pa_ge_one hD hB hε0 hε1
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  let f : ℤ → ℝ := fun n => (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 * Real.exp (-Real.pi * y * (n : ℝ) ^ 2)
  have hfnn : ∀ n : ℤ, 0 ≤ f n := fun n => by dsimp [f]; positivity
  obtain ⟨hf_summ, hP_sub⟩ := summable_and_P_factor_sub_one_le hB hy
  obtain ⟨hprod_summ, hprod_tsum⟩ := summable_and_tsum_prod_pow (D := D) hfnn hf_summ
  have hpoint : ∀ z : Fin D → ℤ,
      infWeight hD B z * |g_pa D B y z - (if z ∈ boxFinset D B then 1 else 0)| ≤
      16 * ∑ c ∈ boxFinset D B, (if z = c then 0 else ∏ j : Fin D, f (z j - c j)) := by
    intro z
    have hdiff : |g_pa D B y z - (if z ∈ boxFinset D B then 1 else 0)| =
        ∑ c ∈ boxFinset D B,
          if z = c then 0 else Real.exp (-Real.pi * y * ∑ j : Fin D, ((z j : ℝ) - (c j : ℝ)) ^ 2) := by
      have heq : g_pa D B y z - (if z ∈ boxFinset D B then 1 else 0) =
          ∑ c ∈ boxFinset D B,
            if z = c then 0 else Real.exp (-Real.pi * y * ∑ j : Fin D, ((z j : ℝ) - (c j : ℝ)) ^ 2) := by
        unfold g_pa
        by_cases hz : z ∈ boxFinset D B
        · rw [ite_eq_left hz]
          have h1 : ∑ c ∈ boxFinset D B,
              Real.exp (-Real.pi * y * ∑ j : Fin D, ((z j : ℝ) - (c j : ℝ)) ^ 2) - 1 =
              ∑ c ∈ boxFinset D B,
                (Real.exp (-Real.pi * y * ∑ j : Fin D, ((z j : ℝ) - (c j : ℝ)) ^ 2) -
                  if z = c then 1 else 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left hz]
          rw [h1]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hzc : z = c
          · subst hzc; simp
          · simp [hzc]
        · rw [ite_eq_right hz, sub_zero]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hzc : z ≠ c := fun h => hz (h ▸ hc)
          simp [hzc]
      rw [heq, abs_of_nonneg (Finset.sum_nonneg fun c _ => by split_ifs <;> positivity)]
    rw [hdiff, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    by_cases hzc : z = c
    · simp [hzc]
    · simp only [hzc, ↓reduceIte]
      have hwt : infWeight hD B z ≤ 16 * ∏ j : Fin D, (1 + |((z j - c j : ℤ) : ℝ)| / (B : ℝ)) ^ 4 := by
        unfold infWeight
        rcases exists_coord_eq_linfNorm hD z with ⟨j₀, hj₀⟩
        rw [← hj₀]
        have hc_mem := mem_boxFinset_iff.mp hc j₀
        have hc_abs : |(c j₀ : ℝ)| ≤ (B : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast hc_mem.1)]
          exact_mod_cast hc_mem.2.le
        have htri : |(z j₀ : ℝ)| ≤ |(z j₀ : ℝ) - (c j₀ : ℝ)| + (B : ℝ) := by
          have := abs_add_le ((z j₀ : ℝ) - (c j₀ : ℝ)) (c j₀ : ℝ)
          ring_nf at this; linarith
        have h1 : 1 + |(z j₀ : ℝ)| / (B : ℝ) ≤ 2 * (1 + |((z j₀ - c j₀ : ℤ) : ℝ)| / (B : ℝ)) := by
          push_cast
          have hdiv : |(z j₀ : ℝ)| / (B : ℝ) ≤ |(z j₀ : ℝ) - (c j₀ : ℝ)| / (B : ℝ) + 1 := by
            rw [show |(z j₀ : ℝ) - (c j₀ : ℝ)| / (B : ℝ) + 1 =
              (|(z j₀ : ℝ) - (c j₀ : ℝ)| + (B : ℝ)) / (B : ℝ) by field_simp [ne_of_gt hBpos]]
            exact div_le_div_of_nonneg_right htri hBpos.le
          linarith [div_nonneg (abs_nonneg ((z j₀ : ℝ) - (c j₀ : ℝ))) hBpos.le]
        have hpow : (1 + |(z j₀ : ℝ)| / (B : ℝ)) ^ 4 ≤
            16 * (1 + |((z j₀ - c j₀ : ℤ) : ℝ)| / (B : ℝ)) ^ 4 := by
          calc (1 + |(z j₀ : ℝ)| / (B : ℝ)) ^ 4
              ≤ (2 * (1 + |((z j₀ - c j₀ : ℤ) : ℝ)| / (B : ℝ))) ^ 4 :=
                pow_le_pow_left₀ (by positivity) h1 4
            _ = 16 * (1 + |((z j₀ - c j₀ : ℤ) : ℝ)| / (B : ℝ)) ^ 4 := by ring
        have hle_prod : (1 + |((z j₀ - c j₀ : ℤ) : ℝ)| / (B : ℝ)) ^ 4 ≤
            ∏ j : Fin D, (1 + |((z j - c j : ℤ) : ℝ)| / (B : ℝ)) ^ 4 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          have h1rest : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase j₀,
              (1 + |((z j - c j : ℤ) : ℝ)| / (B : ℝ)) ^ 4 := by
            have hstep : ∀ s : Finset (Fin D),
                (1 : ℝ) ≤ ∏ j ∈ s, (1 + |((z j - c j : ℤ) : ℝ)| / (B : ℝ)) ^ 4 := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha]
                have hnn : (0 : ℝ) ≤ |((z a - c a : ℤ) : ℝ)| / (B : ℝ) := by positivity
                exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) ih
            exact hstep _
          exact le_mul_of_one_le_right (by positivity) h1rest
        linarith
      have hfac_exp : Real.exp (-Real.pi * y * ∑ j : Fin D, ((z j : ℝ) - (c j : ℝ)) ^ 2) =
          ∏ j : Fin D, Real.exp (-Real.pi * y * ((z j - c j : ℤ) : ℝ) ^ 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hfac_exp]
      have := mul_le_mul_of_nonneg_right hwt
        (Finset.prod_nonneg (s := Finset.univ) fun (j : Fin D) _ =>
          (Real.exp_pos (-Real.pi * y * ((z j - c j : ℤ) : ℝ) ^ 2)).le)
      refine this.trans_eq ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hrhs_c_summ : ∀ c : Fin D → ℤ,
      Summable (fun z : Fin D → ℤ => if z = c then 0 else ∏ j : Fin D, f (z j - c j)) := by
    intro c
    have hs : Summable (fun z : Fin D → ℤ => ∏ j : Fin D, f (z j - c j)) :=
      (Equiv.subRight c).summable_iff.mpr hprod_summ
    refine Summable.of_nonneg_of_le (fun z => by
        split_ifs
        · exact le_rfl
        · exact Finset.prod_nonneg fun _ _ => hfnn _)
      (fun z => by
        split_ifs
        · exact Finset.prod_nonneg fun _ _ => hfnn _
        · exact le_rfl) hs
  have hrhs_summ : Summable (fun z : Fin D → ℤ =>
      16 * ∑ c ∈ boxFinset D B, (if z = c then 0 else ∏ j : Fin D, f (z j - c j))) :=
    (summable_sum fun c _ => hrhs_c_summ c).mul_left 16
  have hlhs_summ : Summable (fun z : Fin D → ℤ =>
      infWeight hD B z * |g_pa D B y z - (if z ∈ boxFinset D B then 1 else 0)|) :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (by unfold infWeight; positivity) (abs_nonneg _)) hpoint hrhs_summ
  refine ⟨hlhs_summ, ?_⟩
  have htsum_c : ∀ c : Fin D → ℤ,
      (∑' z : Fin D → ℤ, if z = c then 0 else ∏ j : Fin D, f (z j - c j)) =
      (P_factor B y) ^ D - 1 := by
    intro c
    have hs : Summable (fun z : Fin D → ℤ => ∏ j : Fin D, f (z j - c j)) :=
      (Equiv.subRight c).summable_iff.mpr hprod_summ
    have hsplit : (∑' z : Fin D → ℤ, ∏ j : Fin D, f (z j - c j)) =
        (∏ j : Fin D, f (c j - c j)) +
        (∑' z : Fin D → ℤ, if z = c then 0 else ∏ j : Fin D, f (z j - c j)) := by
      have hs_ite : Summable (fun z : Fin D → ℤ => if z = c then ∏ j : Fin D, f (z j - c j) else 0) :=
        summable_of_ne_finset_zero (s := {c}) fun z hz => by simp [Finset.mem_singleton.not.mp hz]
      have hsub := hs.tsum_sub hs_ite
      have heq_f : ∀ z : Fin D → ℤ,
          (if z = c then 0 else ∏ j : Fin D, f (z j - c j)) =
          (∏ j : Fin D, f (z j - c j)) - (if z = c then ∏ j : Fin D, f (z j - c j) else 0) :=
        fun z => by split_ifs <;> ring
      simp_rw [heq_f]
      rw [hsub, tsum_ite_eq]
      ring
    have hf0 : ∏ j : Fin D, f (c j - c j) = 1 := by simp [f]
    have hshift : (∑' z : Fin D → ℤ, ∏ j : Fin D, f (z j - c j)) = (P_factor B y) ^ D := by
      have := (Equiv.subRight c).tsum_eq (fun u : Fin D → ℤ => ∏ j : Fin D, f (u j))
      simpa [P_factor, f] using this.trans hprod_tsum
    linarith
  have hP_ge_one : 1 ≤ P_factor B y := by
    have h0 := hf_summ.le_tsum (0 : ℤ) (fun n _ => hfnn n)
    have hf0 : f 0 = 1 := by dsimp [f]; simp
    simpa [P_factor, hf0] using h0
  have hP_le_34 : P_factor B y ≤ 34 := by
    have hexp_le : Real.exp (-Real.pi * y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hpow_diff : (P_factor B y) ^ D - 1 ≤ (D : ℝ) * (34 : ℝ) ^ (D - 1) * (P_factor B y - 1) := by
    have hgeom := geom_sum_mul (P_factor B y) D
    have hsum_le : ∑ k ∈ Finset.range D, (P_factor B y) ^ k ≤ (D : ℝ) * (34 : ℝ) ^ (D - 1) := by
      calc ∑ k ∈ Finset.range D, (P_factor B y) ^ k
          ≤ ∑ _k ∈ Finset.range D, (34 : ℝ) ^ (D - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_le : k ≤ D - 1 := by
              have := Finset.mem_range.mp hk; omega
            exact (pow_le_pow_left₀ (by linarith) hP_le_34 k).trans
              (pow_le_pow_right₀ (by norm_num) hk_le)
        _ = (D : ℝ) * (34 : ℝ) ^ (D - 1) := by simp
    have hmul := mul_le_mul_of_nonneg_right hsum_le (show 0 ≤ P_factor B y - 1 by linarith)
    linarith
  have hbound : 16 * (B : ℝ) ^ D * ((P_factor B y) ^ D - 1) ≤ ε := by
    have hstep1 : (P_factor B y) ^ D - 1 ≤ 33 * (D : ℝ) * (34 : ℝ) ^ (D - 1) * Real.exp (-Real.pi * y) := by
      have := mul_le_mul_of_nonneg_left hP_sub (by positivity : 0 ≤ (D : ℝ) * (34 : ℝ) ^ (D - 1))
      linarith
    have hstep2 : 16 * (B : ℝ) ^ D * ((P_factor B y) ^ D - 1) ≤
        K_pa D * (B : ℝ) ^ D * Real.exp (-Real.pi * y) := by
      unfold K_pa
      have := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ 16 * (B : ℝ) ^ D)
      linarith
    have hexp_eq : Real.exp (-Real.pi * y) = ε / (K_pa D * (B : ℝ) ^ D) := by
      dsimp [y, y_pa]
      have harg_pos : 0 < K_pa D * (B : ℝ) ^ D / ε := by
        unfold K_pa; positivity
      have heq : -Real.pi * ((1 / Real.pi) * Real.log (K_pa D * (B : ℝ) ^ D / ε)) =
          -Real.log (K_pa D * (B : ℝ) ^ D / ε) := by field_simp [Real.pi_ne_zero]
      rw [heq, Real.exp_neg, Real.exp_log harg_pos, inv_div]
    rw [hexp_eq] at hstep2
    have hKpos : 0 < K_pa D * (B : ℝ) ^ D := by unfold K_pa; positivity
    exact hstep2.trans_eq (mul_div_cancel₀ ε (ne_of_gt hKpos))
  calc ∑' z : Fin D → ℤ, infWeight hD B z * |g_pa D B y z - (if z ∈ boxFinset D B then 1 else 0)|
      ≤ ∑' z : Fin D → ℤ, 16 * ∑ c ∈ boxFinset D B, (if z = c then 0 else ∏ j : Fin D, f (z j - c j)) :=
        Summable.tsum_le_tsum hpoint hlhs_summ hrhs_summ
    _ = 16 * ∑ c ∈ boxFinset D B,
          ∑' z : Fin D → ℤ, (if z = c then 0 else ∏ j : Fin D, f (z j - c j)) := by
        rw [tsum_mul_left, Summable.tsum_finsetSum fun c _ => hrhs_c_summ c]
    _ = 16 * (B : ℝ) ^ D * ((P_factor B y) ^ D - 1) := by
        simp_rw [htsum_c]
        simp [card_boxFinset]; ring
    _ ≤ ε := hbound

/-! ## 2. Construction B: Single-Atom Construction for `B = 2` -/

/-- Constant `K_{2,D} = 3321 D 4^D / 16`. -/
noncomputable def K2 (D : ℕ) : ℝ := 3321 * (D : ℝ) * (4 : ℝ) ^ D / 16

/-- Scale parameter `y_{2,D} = (1 / (2π)) log(K_{2,D} / ε)`. -/
noncomputable def y2 (D : ℕ) (ε : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.log (K2 D / ε)

/-- Amplitude `w = exp(π y_{2,D} D / 4)`. -/
noncomputable def w2 (D : ℕ) (ε : ℝ) : ℝ :=
  Real.exp (Real.pi * y2 D ε * (D : ℝ) / 4)

/-- The single-atom function centered at `(1/2) 1` for `B = 2`. -/
noncomputable def g2 (D : ℕ) (y : ℝ) (z : Fin D → ℤ) : ℝ :=
  Real.exp (Real.pi * y * (D : ℝ) / 4) *
    Real.exp (-Real.pi * y * ∑ j : Fin D, ((z j : ℝ) - 1 / 2) ^ 2)

/-- Weight identity: `w2 D ε = (K2 D / ε)^{D / 8}`. -/
theorem w2_eq_rpow {D : ℕ} (hD : 1 ≤ D) {ε : ℝ} (hε0 : 0 < ε) :
    w2 D ε = (K2 D / ε) ^ ((D : ℝ) / 8) := by
  unfold w2 y2
  have harg_pos : 0 < K2 D / ε := by unfold K2; positivity
  rw [Real.rpow_def_of_pos harg_pos]
  congr 1
  field_simp [Real.pi_ne_zero]; ring

/-- Exactness on `{0, 1}^D`: `g2 D y z = 1` for all `z ∈ {0, 1}^D` and all `y : ℝ`. -/
theorem g2_eq_one_on_cube {D : ℕ} (y : ℝ) {z : Fin D → ℤ} (hz : z ∈ boxFinset D 2) :
    g2 D y z = 1 := by
  unfold g2
  rw [← Real.exp_add]
  have hsum : ∑ j : Fin D, ((z j : ℝ) - 1 / 2) ^ 2 = (D : ℝ) / 4 := by
    have hterm : ∀ j : Fin D, ((z j : ℝ) - 1 / 2) ^ 2 = 1 / 4 := fun j => by
      have hj := mem_boxFinset_iff.mp hz j
      have : z j = 0 ∨ z j = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]; norm_num
      · simp [h1]; norm_num
    simp_rw [hterm]
    simp; ring
  rw [hsum]
  have : Real.pi * y * (D : ℝ) / 4 + -Real.pi * y * ((D : ℝ) / 4) = 0 := by ring
  rw [this, Real.exp_zero]

/-- Scale bound: `y2 D ε ≥ 1` (hence `y2 D ε > 1/4 = 2⁻²`) for `D ≥ 1, 0 < ε ≤ 1`. -/
theorem y2_ge_one {D : ℕ} (hD : 1 ≤ D) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ y2 D ε := by
  unfold y2 K2
  rw [show (1 : ℝ) ≤ (1 / (2 * Real.pi)) * Real.log (3321 * (D : ℝ) * (4 : ℝ) ^ D / 16 / ε)
      ↔ 2 * Real.pi ≤ Real.log (3321 * (D : ℝ) * (4 : ℝ) ^ D / 16 / ε) by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * Real.pi), one_mul]]
  have harg : (830.25 : ℝ) ≤ 3321 * (D : ℝ) * (4 : ℝ) ^ D / 16 / ε := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ D := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hD
    rw [le_div_iff₀ hε0]
    nlinarith
  have hexp : Real.exp (2 * Real.pi) < 830.25 := by
    have hsq : (Real.exp (2 * Real.pi)) ^ 2 < (830.25 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : Real.exp (↑(2 : ℕ) * (2 * Real.pi)) ≤ Real.exp 13 :=
        Real.exp_le_exp.mpr (by push_cast; linarith [Real.pi_lt_d2])
      have h2 : Real.exp 13 = (Real.exp 1) ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (Real.exp 1) ^ 13 < (2.72 : ℝ) ^ 13 :=
        pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
      rw [h2] at h1
      have h4 : (2.72 : ℝ) ^ 13 < (830.25 : ℝ) ^ 2 := by norm_num
      exact lt_of_le_of_lt h1 (lt_trans h3 h4)
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hlog := Real.log_le_log (Real.exp_pos (2 * Real.pi)) (le_trans hexp.le harg)
  rwa [Real.log_exp] at hlog

/-- Single-coordinate factor `q(t) = exp(-π y ((t - 1/2)² - 1/4))`. -/
private noncomputable def q2 (y : ℝ) (t : ℤ) : ℝ :=
  Real.exp (-Real.pi * y * (((t : ℝ) - 1 / 2) ^ 2 - 1 / 4))

private lemma q2_pos (y : ℝ) (t : ℤ) : 0 < q2 y t := Real.exp_pos _

private lemma q2_zero (y : ℝ) : q2 y 0 = 1 := by unfold q2; norm_num
private lemma q2_one (y : ℝ) : q2 y 1 = 1 := by unfold q2; norm_num

private lemma q2_symm (y : ℝ) (m : ℤ) : q2 y (-m) = q2 y (m + 1) := by
  unfold q2; congr 1; push_cast; ring

/-- Geometric tail envelope for `s_out` at `k + 3` when `y ≥ 1`. -/
private lemma q2_tail_geom_bound {y : ℝ} (hy : 1 ≤ y) (k : ℕ) :
    (1 + (((k + 3 : ℕ) : ℝ)) / 2) ^ 4 * Real.exp (-Real.pi * y * ((((k + 3 : ℕ) : ℝ) - 1 / 2) ^ 2 - 1 / 4)) ≤
    81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) * (Real.exp (-1)) ^ k := by
  have hpoly : (1 + ((k + 3 : ℕ) : ℝ) / 2) ^ 4 ≤ 81 * Real.exp (2 * (k : ℝ)) := by
    have h1 : 1 + ((k + 3 : ℕ) : ℝ) / 2 ≤ 3 * (1 + (k : ℝ) / 3) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 1 + (k : ℝ) / 3 ≤ Real.exp ((k : ℝ) / 3) := by linarith [Real.add_one_le_exp ((k : ℝ) / 3)]
    have h3 : (1 + ((k + 3 : ℕ) : ℝ) / 2) ^ 4 ≤ (3 * Real.exp ((k : ℝ) / 3)) ^ 4 :=
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + ((k + 3 : ℕ) : ℝ) / 2)
        (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3))) 4
    rw [mul_pow, ← Real.exp_nat_mul] at h3
    have h3' : (1 + ((k + 3 : ℕ) : ℝ) / 2) ^ 4 ≤ 81 * Real.exp ((4 : ℝ) * ((k : ℝ) / 3)) := by
      norm_num at h3 ⊢; exact h3
    refine h3'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hexp : Real.exp (-Real.pi * y * ((((k + 3 : ℕ) : ℝ) - 1 / 2) ^ 2 - 1 / 4)) ≤
      Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi - 5 * Real.pi * (k : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by simpa [sq] using (Nat.cast_le (α := ℝ).mpr (Nat.le_mul_self k))
    have hsq : 2 + (4 + 5 * (k : ℝ)) ≤ (((k + 3 : ℕ) : ℝ) - 1 / 2) ^ 2 - 1 / 4 := by
      push_cast; linarith
    have hdiff : -2 * Real.pi * y + (-4 * Real.pi - 5 * Real.pi * (k : ℝ)) -
        (-Real.pi * y * ((((k + 3 : ℕ) : ℝ) - 1 / 2) ^ 2 - 1 / 4)) =
        Real.pi * (y * ((((k + 3 : ℕ) : ℝ) - 1 / 2) ^ 2 - 1 / 4 - 2) - (4 + 5 * (k : ℝ))) := by
      ring
    have hge : 0 ≤ y * ((((k + 3 : ℕ) : ℝ) - 1 / 2) ^ 2 - 1 / 4 - 2) - (4 + 5 * (k : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [Real.pi_pos]
  calc (1 + ((k + 3 : ℕ) : ℝ) / 2) ^ 4 *
          Real.exp (-Real.pi * y * ((((k + 3 : ℕ) : ℝ) - 1 / 2) ^ 2 - 1 / 4))
      ≤ (81 * Real.exp (2 * (k : ℝ))) *
          (Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi - 5 * Real.pi * (k : ℝ))) :=
        mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)
    _ = 81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) *
          Real.exp ((2 - 5 * Real.pi) * (k : ℝ)) := by
        have hsum_e : Real.exp (2 * (k : ℝ)) * Real.exp (-2 * Real.pi * y) *
            Real.exp (-4 * Real.pi - 5 * Real.pi * (k : ℝ)) =
            Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) *
            Real.exp ((2 - 5 * Real.pi) * (k : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        calc (81 * Real.exp (2 * (k : ℝ))) *
              (Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi - 5 * Real.pi * (k : ℝ)))
            = 81 * (Real.exp (2 * (k : ℝ)) * Real.exp (-2 * Real.pi * y) *
              Real.exp (-4 * Real.pi - 5 * Real.pi * (k : ℝ))) := by ring
          _ = 81 * (Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) *
              Real.exp ((2 - 5 * Real.pi) * (k : ℝ))) := by rw [hsum_e]
          _ = 81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) *
              Real.exp ((2 - 5 * Real.pi) * (k : ℝ)) := by ring
    _ ≤ 81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) * (Real.exp (-1)) ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k])

private noncomputable def q_out_fn (y : ℝ) (t : ℤ) : ℝ :=
  if t = 0 ∨ t = 1 then 0 else q2 y t

private noncomputable def s_out_fn (y : ℝ) (t : ℤ) : ℝ :=
  if t = 0 ∨ t = 1 then 0 else (1 + |(t : ℝ)| / 2) ^ 4 * q2 y t

private lemma q_out_nonneg (y : ℝ) (t : ℤ) : 0 ≤ q_out_fn y t := by
  unfold q_out_fn; split_ifs
  · exact le_rfl
  · exact (q2_pos y t).le

private lemma s_out_nonneg (y : ℝ) (t : ℤ) : 0 ≤ s_out_fn y t := by
  unfold s_out_fn; split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (q2_pos y t).le

private lemma q_out_le_s_out (y : ℝ) (t : ℤ) : q_out_fn y t ≤ s_out_fn y t := by
  unfold q_out_fn s_out_fn; split_ifs
  · exact le_rfl
  · exact le_mul_of_one_le_left (q2_pos y t).le
      (one_le_pow₀ (by linarith [div_nonneg (abs_nonneg (t : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)]))

private lemma q2_s_out_pos_bd {y : ℝ} (hy : 1 ≤ y) (k : ℕ) :
    s_out_fn y (k + 3 : ℕ) ≤
    81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) * (Real.exp (-1)) ^ k := by
  have hne : ¬(((k + 3 : ℕ) : ℤ) = 0 ∨ ((k + 3 : ℕ) : ℤ) = 1) := by omega
  have heq : s_out_fn y (k + 3 : ℕ) =
      (1 + ((k + 3 : ℕ) : ℝ) / 2) ^ 4 *
        Real.exp (-Real.pi * y * ((((k + 3 : ℕ) : ℝ) - 1 / 2) ^ 2 - 1 / 4)) := by
    unfold s_out_fn
    rw [ite_eq_right hne]; unfold q2
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [heq]; exact q2_tail_geom_bound hy k

private lemma q2_s_out_neg_bd {y : ℝ} (hy : 1 ≤ y) (k : ℕ) :
    s_out_fn y (-(k + 2 : ℕ) : ℤ) ≤
    81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) * (Real.exp (-1)) ^ k := by
  have hne : ¬((-(k + 2 : ℕ) : ℤ) = 0 ∨ (-(k + 2 : ℕ) : ℤ) = 1) := by omega
  have heq : s_out_fn y (-(k + 2 : ℕ) : ℤ) =
      (1 + ((k + 2 : ℕ) : ℝ) / 2) ^ 4 *
        Real.exp (-Real.pi * y * ((((k + 3 : ℕ) : ℝ) - 1 / 2) ^ 2 - 1 / 4)) := by
    unfold s_out_fn
    rw [ite_eq_right hne]
    have hq : q2 y (-(k + 2 : ℕ) : ℤ) =
        Real.exp (-Real.pi * y * ((((k + 3 : ℕ) : ℝ) - 1 / 2) ^ 2 - 1 / 4)) := by
      rw [q2_symm]; unfold q2; push_cast; ring_nf
    have ha : |((-(k + 2 : ℕ) : ℤ) : ℝ)| = ((k + 2 : ℕ) : ℝ) := by
      rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hq, ha]
  rw [heq]
  have hpoly : (1 + ((k + 2 : ℕ) : ℝ) / 2) ^ 4 ≤ (1 + ((k + 3 : ℕ) : ℝ) / 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 4
  exact (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans (q2_tail_geom_bound hy k)

private lemma q2_tail_num_bound (y : ℝ) :
    2 * (81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) / (1 - Real.exp (-1))) ≤
    Real.exp (-2 * Real.pi * y) := by
  have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) he_gt
  have h12 : (4096 : ℝ) < Real.exp (4 * Real.pi) := by
    have h1 : (2 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h1
    have h1' : (4096 : ℝ) < Real.exp 12 := by norm_num at h1; exact h1
    exact lt_of_lt_of_le h1' (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three]))
  have he_neg4 : Real.exp (-4 * Real.pi) < 1 / 4096 := by
    rw [show -4 * Real.pi = -(4 * Real.pi) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h12
  have hfrac : 162 * Real.exp (-4 * Real.pi) / (1 - Real.exp (-1)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hm := mul_le_mul_of_nonneg_right hfrac (Real.exp_pos (-2 * Real.pi * y)).le
  have hlhs : 2 * (81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) / (1 - Real.exp (-1))) =
      162 * Real.exp (-4 * Real.pi) / (1 - Real.exp (-1)) * Real.exp (-2 * Real.pi * y) := by ring
  rw [hlhs]; linarith

private lemma tsum_int_split_out {f : ℤ → ℝ} (hf : Summable f) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    ∑' t : ℤ, f t =
      f 2 + f (-1) + (∑' k : ℕ, f (k + 3 : ℕ)) + (∑' k : ℕ, f (-(k + 2 : ℕ) : ℤ)) := by
  have hp : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    (((intSplitEquiv.summable_iff.mpr hf).comp_injective Sum.inr_injective).comp_injective
      Sum.inl_injective).congr fun n => by simp [intSplitEquiv, Function.comp]
  have hn : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    (((intSplitEquiv.summable_iff.mpr hf).comp_injective Sum.inr_injective).comp_injective
      Sum.inr_injective).congr fun n => by simp [intSplitEquiv, Function.comp, Int.negSucc_eq]
  have hp1 : Summable (fun n : ℕ => f (((n + 1 : ℕ) : ℤ) + 1)) := (summable_nat_add_iff 1).mpr hp
  rw [tsum_int_split hf]
  have hnat : ∑' n : ℕ, f ((n : ℤ) + 1) = f 2 + ∑' k : ℕ, f (k + 3 : ℕ) := by
    rw [hp.tsum_eq_zero_add, hp1.tsum_eq_zero_add]
    have ht : (∑' k : ℕ, f (((k + 1 + 1 : ℕ) : ℤ) + 1)) = ∑' k : ℕ, f (k + 3 : ℕ) :=
      tsum_congr fun k => by congr 1
    rw [ht, show f (((0 : ℕ) : ℤ) + 1) = f 1 by norm_num, h1,
      show f (((0 + 1 : ℕ) : ℤ) + 1) = f 2 by norm_num]; ring
  have hneg : ∑' n : ℕ, f (-((n : ℤ) + 1)) = f (-1) + ∑' k : ℕ, f (-(k + 2 : ℕ) : ℤ) := by
    rw [hn.tsum_eq_zero_add]
    have ht : (∑' k : ℕ, f (-(((k + 1 : ℕ) : ℤ) + 1))) = ∑' k : ℕ, f (-(k + 2 : ℕ) : ℤ) :=
      tsum_congr fun k => by congr 1
    rw [ht, show f (-(((0 : ℕ) : ℤ) + 1)) = f (-1) by norm_num]
  rw [h0, hnat, hneg]; ring

private lemma q2_s_out_summ_and_le {y : ℝ} (hy : 1 ≤ y) :
    Summable (s_out_fn y) ∧
    (∑' t : ℤ, s_out_fn y t) ≤ (353 / 16 : ℝ) * Real.exp (-2 * Real.pi * y) := by
  have hgeom_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom_s : Summable (fun k : ℕ =>
      81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) * (Real.exp (-1)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).mul_left _
  have hs_pos_s : Summable (fun k : ℕ => s_out_fn y (k + 3 : ℕ)) :=
    Summable.of_nonneg_of_le (fun _ => s_out_nonneg y _) (q2_s_out_pos_bd hy) hgeom_s
  have hs_neg_s : Summable (fun k : ℕ => s_out_fn y (-(k + 2 : ℕ) : ℤ)) :=
    Summable.of_nonneg_of_le (fun _ => s_out_nonneg y _) (q2_s_out_neg_bd hy) hgeom_s
  have hs_pos1 : Summable (fun n : ℕ => s_out_fn y ((n : ℤ) + 1)) :=
    (summable_nat_add_iff 2).mp (hs_pos_s.congr fun k => by push_cast; ring_nf)
  have hs_neg1 : Summable (fun n : ℕ => s_out_fn y (-((n : ℤ) + 1))) :=
    (summable_nat_add_iff 1).mp (hs_neg_s.congr fun k => by push_cast; ring_nf)
  have hs_summ : Summable (s_out_fn y) := summable_int_of_tails hs_pos1 hs_neg1
  have hgeom_val : ∑' k : ℕ,
      81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) * (Real.exp (-1)) ^ k =
      81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) / (1 - Real.exp (-1)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt, div_eq_mul_inv]
  have hs_pos_tsum : ∑' k : ℕ, s_out_fn y (k + 3 : ℕ) ≤
      81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) / (1 - Real.exp (-1)) :=
    (Summable.tsum_le_tsum (q2_s_out_pos_bd hy) hs_pos_s hgeom_s).trans_eq hgeom_val
  have hs_neg_tsum : ∑' k : ℕ, s_out_fn y (-(k + 2 : ℕ) : ℤ) ≤
      81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) / (1 - Real.exp (-1)) :=
    (Summable.tsum_le_tsum (q2_s_out_neg_bd hy) hs_neg_s hgeom_s).trans_eq hgeom_val
  have htail_num := q2_tail_num_bound y
  have hs_decomp := tsum_int_split_out hs_summ (by simp [s_out_fn]) (by simp [s_out_fn])
  have hs2 : s_out_fn y 2 = 16 * Real.exp (-2 * Real.pi * y) := by
    unfold s_out_fn q2; norm_num; ring_nf
  have hsm1 : s_out_fn y (-1) = (81 / 16 : ℝ) * Real.exp (-2 * Real.pi * y) := by
    unfold s_out_fn q2; norm_num; ring_nf
  exact ⟨hs_summ, by rw [hs_decomp, hs2, hsm1]; linarith⟩

/-- Tail bounds for `T_out = ∑_{t ∉ {0,1}} q2(t)` and `S_out = ∑_{t ∉ {0,1}} (1 + |t|/2)⁴ q2(t)`
    when `y ≥ 1`. -/
private lemma q2_tail_bounds {y : ℝ} (hy : 1 ≤ y) :
    Summable (q_out_fn y) ∧ Summable (s_out_fn y) ∧
    (∑' t : ℤ, q_out_fn y t) ≤ 3 * Real.exp (-2 * Real.pi * y) ∧
    (∑' t : ℤ, q_out_fn y t) ≤ 2 ∧
    (∑' t : ℤ, s_out_fn y t) ≤ (353 / 16 : ℝ) * Real.exp (-2 * Real.pi * y) := by
  obtain ⟨hs_summ, hs_bound⟩ := q2_s_out_summ_and_le hy
  have hgeom_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom_s : Summable (fun k : ℕ =>
      81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) * (Real.exp (-1)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).mul_left _
  have hs_pos_s : Summable (fun k : ℕ => s_out_fn y (k + 3 : ℕ)) :=
    Summable.of_nonneg_of_le (fun _ => s_out_nonneg y _) (q2_s_out_pos_bd hy) hgeom_s
  have hs_neg_s : Summable (fun k : ℕ => s_out_fn y (-(k + 2 : ℕ) : ℤ)) :=
    Summable.of_nonneg_of_le (fun _ => s_out_nonneg y _) (q2_s_out_neg_bd hy) hgeom_s
  have hgeom_val : ∑' k : ℕ,
      81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) * (Real.exp (-1)) ^ k =
      81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) / (1 - Real.exp (-1)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt, div_eq_mul_inv]
  have hs_pos_tsum : ∑' k : ℕ, s_out_fn y (k + 3 : ℕ) ≤
      81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) / (1 - Real.exp (-1)) :=
    (Summable.tsum_le_tsum (q2_s_out_pos_bd hy) hs_pos_s hgeom_s).trans_eq hgeom_val
  have hs_neg_tsum : ∑' k : ℕ, s_out_fn y (-(k + 2 : ℕ) : ℤ) ≤
      81 * Real.exp (-2 * Real.pi * y) * Real.exp (-4 * Real.pi) / (1 - Real.exp (-1)) :=
    (Summable.tsum_le_tsum (q2_s_out_neg_bd hy) hs_neg_s hgeom_s).trans_eq hgeom_val
  have htail_num := q2_tail_num_bound y
  have hq_summ : Summable (q_out_fn y) :=
    Summable.of_nonneg_of_le (q_out_nonneg y) (q_out_le_s_out y) hs_summ
  have hq_decomp := tsum_int_split_out hq_summ (by simp [q_out_fn]) (by simp [q_out_fn])
  have hq_pos1 : Summable (fun n : ℕ => q_out_fn y ((n : ℤ) + 1)) :=
    (((intSplitEquiv.summable_iff.mpr hq_summ).comp_injective Sum.inr_injective).comp_injective
      Sum.inl_injective).congr fun n => by simp [intSplitEquiv, Function.comp]
  have hq_neg1 : Summable (fun n : ℕ => q_out_fn y (-((n : ℤ) + 1))) :=
    (((intSplitEquiv.summable_iff.mpr hq_summ).comp_injective Sum.inr_injective).comp_injective
      Sum.inr_injective).congr fun n => by simp [intSplitEquiv, Function.comp, Int.negSucc_eq]
  have hq_pos_le : ∑' k : ℕ, q_out_fn y (k + 3 : ℕ) ≤ ∑' k : ℕ, s_out_fn y (k + 3 : ℕ) :=
    Summable.tsum_le_tsum (fun _ => q_out_le_s_out y _)
      (((summable_nat_add_iff 2).mpr hq_pos1).congr fun k => by push_cast; ring_nf) hs_pos_s
  have hq_neg_le : ∑' k : ℕ, q_out_fn y (-(k + 2 : ℕ) : ℤ) ≤ ∑' k : ℕ, s_out_fn y (-(k + 2 : ℕ) : ℤ) :=
    Summable.tsum_le_tsum (fun _ => q_out_le_s_out y _)
      (((summable_nat_add_iff 1).mpr hq_neg1).congr fun k => by push_cast; ring_nf) hs_neg_s
  have hq2 : q_out_fn y 2 = Real.exp (-2 * Real.pi * y) := by unfold q_out_fn q2; norm_num; ring_nf
  have hqm1 : q_out_fn y (-1) = Real.exp (-2 * Real.pi * y) := by unfold q_out_fn q2; norm_num; ring_nf
  have hq_bound : ∑' t : ℤ, q_out_fn y t ≤ 3 * Real.exp (-2 * Real.pi * y) := by
    rw [hq_decomp, hq2, hqm1]; linarith
  have hq_le_2 : ∑' t : ℤ, q_out_fn y t ≤ 2 := by
    have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h6 : (64 : ℝ) < Real.exp (2 * Real.pi * y) := by
      have h1 : (2 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h1; norm_num at h1
      exact lt_of_lt_of_le h1 (Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three]))
    have he_neg : Real.exp (-2 * Real.pi * y) < 1 / 64 := by
      rw [show -2 * Real.pi * y = -(2 * Real.pi * y) by ring, Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h6
    linarith
  exact ⟨hq_summ, hs_summ, hq_bound, hq_le_2, hs_bound⟩

private lemma q2_summ_and_tsum {y : ℝ} (hq_out_s : Summable (q_out_fn y)) :
    Summable (q2 y) ∧ ∑' t : ℤ, q2 y t = 2 + ∑' t : ℤ, q_out_fn y t := by
  have hf_s : Summable (fun t : ℤ => if t = 0 ∨ t = 1 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun t ht => by
      rw [ite_eq_right]
      intro h01; apply ht; rcases h01 with rfl | rfl <;> decide
  have hsplit : ∀ t : ℤ, q2 y t = q_out_fn y t + (if t = 0 ∨ t = 1 then 1 else 0) := by
    intro t; unfold q_out_fn
    by_cases h : t = 0 ∨ t = 1
    · rcases h with rfl | rfl <;> simp [q2_zero, q2_one]
    · simp [h]
  have hq_s : Summable (q2 y) := (hq_out_s.add hf_s).congr fun t => (hsplit t).symm
  have hf_val : ∑' t : ℤ, (if t = 0 ∨ t = 1 then (1 : ℝ) else 0) = 2 := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun t ht => by
      rw [ite_eq_right]
      intro h01; apply ht; rcases h01 with rfl | rfl <;> decide]
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    norm_num
  refine ⟨hq_s, ?_⟩
  simp_rw [hsplit]
  rw [hq_out_s.tsum_add hf_s, hf_val]; ring

private noncomputable def b2DomFactor (D : ℕ) (y : ℝ) (k j : Fin D) (t : ℤ) : ℝ :=
  if j = k then s_out_fn y t + (81 / 16 : ℝ) * q_out_fn y t else q2 y t

private lemma b2DomFactor_nonneg {D : ℕ} (y : ℝ) (k j : Fin D) (t : ℤ) :
    0 ≤ b2DomFactor D y k j t := by
  unfold b2DomFactor; split_ifs
  · linarith [s_out_nonneg y t, q_out_nonneg y t]
  · exact (q2_pos y t).le

private lemma single_atom_B2_pointwise_le {D : ℕ} (hD : 1 ≤ D) (y : ℝ) (z : Fin D → ℤ) :
    infWeight hD 2 z * |g2 D y z - (if z ∈ boxFinset D 2 then 1 else 0)| ≤
    ∑ k : Fin D, ∏ j : Fin D, b2DomFactor D y k j (z j) := by
  by_cases hz : z ∈ boxFinset D 2
  · rw [if_pos hz, g2_eq_one_on_cube y hz, sub_self, abs_zero, mul_zero]
    exact Finset.sum_nonneg fun k _ => Finset.prod_nonneg fun j _ => b2DomFactor_nonneg y k j (z j)
  · rw [if_neg hz, sub_zero]
    have hg_eq : g2 D y z = ∏ j : Fin D, q2 y (z j) := by
      unfold g2 q2
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      rw [show Real.pi * y * (D : ℝ) / 4 = ∑ _j : Fin D, Real.pi * y / 4 by simp; ring]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hg_pos : 0 < g2 D y z := by rw [hg_eq]; exact Finset.prod_pos fun _ _ => q2_pos y _
    rw [abs_of_pos hg_pos, hg_eq]
    rcases exists_coord_eq_linfNorm hD z with ⟨k₀, hk₀⟩
    have hwt : infWeight hD 2 z = (1 + |(z k₀ : ℝ)| / 2) ^ 4 := by
      unfold infWeight; rw [← hk₀]; norm_num
    rw [hwt]
    by_cases hk0_in : z k₀ = 0 ∨ z k₀ = 1
    · have hwt_le : (1 + |(z k₀ : ℝ)| / 2) ^ 4 ≤ 81 / 16 := by
        rcases hk0_in with h0 | h1
        · simp [h0]; norm_num
        · simp [h1]; norm_num
      have hnot_all : ∃ k₁ : Fin D, ¬(z k₁ = 0 ∨ z k₁ = 1) := by
        by_contra hall; push_neg at hall
        apply hz; rw [mem_boxFinset_iff]; intro j
        rcases hall j with h0 | h1 <;> omega
      rcases hnot_all with ⟨k₁, hk1_out⟩
      refine le_trans ?_ (Finset.single_le_sum
        (fun k _ => Finset.prod_nonneg fun j _ => b2DomFactor_nonneg y k j (z j)) (Finset.mem_univ k₁))
      rw [← Finset.mul_prod_erase Finset.univ (fun j => q2 y (z j)) (Finset.mem_univ k₁)]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => b2DomFactor D y k₁ j (z j)) (Finset.mem_univ k₁)]
      have hrest : ∏ j ∈ Finset.univ.erase k₁, b2DomFactor D y k₁ j (z j) =
          ∏ j ∈ Finset.univ.erase k₁, q2 y (z j) :=
        Finset.prod_congr rfl fun j hj => by unfold b2DomFactor; exact if_neg (Finset.ne_of_mem_erase hj)
      rw [hrest, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (q2_pos y _).le)
      unfold b2DomFactor s_out_fn q_out_fn
      simp only [↓reduceIte, if_neg hk1_out]
      have hs_nn : 0 ≤ (1 + |(z k₁ : ℝ)| / 2) ^ 4 * q2 y (z k₁) :=
        mul_nonneg (by positivity) (q2_pos y (z k₁)).le
      nlinarith [q2_pos y (z k₁)]
    · refine le_trans ?_ (Finset.single_le_sum
        (fun k _ => Finset.prod_nonneg fun j _ => b2DomFactor_nonneg y k j (z j)) (Finset.mem_univ k₀))
      rw [← Finset.mul_prod_erase Finset.univ (fun j => q2 y (z j)) (Finset.mem_univ k₀)]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => b2DomFactor D y k₀ j (z j)) (Finset.mem_univ k₀)]
      have hrest : ∏ j ∈ Finset.univ.erase k₀, b2DomFactor D y k₀ j (z j) =
          ∏ j ∈ Finset.univ.erase k₀, q2 y (z j) :=
        Finset.prod_congr rfl fun j hj => by unfold b2DomFactor; exact if_neg (Finset.ne_of_mem_erase hj)
      rw [hrest, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (q2_pos y _).le)
      unfold b2DomFactor s_out_fn q_out_fn
      simp only [↓reduceIte, if_neg hk0_in]
      nlinarith [q2_pos y (z k₀)]

/-- **Construction B main theorem (`B = 2`, single atom `N = 1`):**
    The single Gaussian centered at `(1/2) 1` with width `y2 D ε ≥ 1 > 1/4` and weight
    `w2 D ε = (K2 D / ε)^{D/8}` equals `1` identically on `{0, 1}^D` and has weighted `ℓ¹(ℤ^D)`
    error at most `ε` for all `D ≥ 1` and `0 < ε ≤ 1`. -/
theorem single_atom_B2_weighted_error_le {D : ℕ} (hD : 1 ≤ D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Summable (fun z : Fin D → ℤ =>
      infWeight hD 2 z * |g2 D (y2 D ε) z - (if z ∈ boxFinset D 2 then 1 else 0)|) ∧
    (∑' z : Fin D → ℤ,
      infWeight hD 2 z * |g2 D (y2 D ε) z - (if z ∈ boxFinset D 2 then 1 else 0)|) ≤ ε := by
  set y : ℝ := y2 D ε
  have hy : 1 ≤ y := y2_ge_one hD hε0 hε1
  obtain ⟨hq_out_s, hs_out_s, hT_bd, hT_le2, hS_bd⟩ := q2_tail_bounds hy
  obtain ⟨hq_s, hq_tsum⟩ := q2_summ_and_tsum hq_out_s
  let dom_k : Fin D → (Fin D → ℤ) → ℝ := fun k z => ∏ j : Fin D, b2DomFactor D y k j (z j)
  have hdom_pair : ∀ k : Fin D, Summable (dom_k k) ∧
      (∑' z : Fin D → ℤ, dom_k k z) = ∏ j : Fin D, ∑' t : ℤ, b2DomFactor D y k j t := fun k =>
    summable_and_tsum_pi_prod (b2DomFactor_nonneg y k) fun j => by
      unfold b2DomFactor; split_ifs
      · exact hs_out_s.add (hq_out_s.mul_left _)
      · exact hq_s
  have hdom_k_s : ∀ k : Fin D, Summable (dom_k k) := fun k => (hdom_pair k).1
  have hdom_k_tsum : ∀ k : Fin D, ∑' z : Fin D → ℤ, dom_k k z =
      ((∑' t : ℤ, s_out_fn y t) + (81 / 16 : ℝ) * (∑' t : ℤ, q_out_fn y t)) *
      (2 + ∑' t : ℤ, q_out_fn y t) ^ (D - 1) := by
    intro k
    rw [(hdom_pair k).2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp only [b2DomFactor, ↓reduceIte]
      rw [hs_out_s.tsum_add (hq_out_s.mul_left _), tsum_mul_left]
    · have heq : ∏ j ∈ Finset.univ.erase k, ∑' t : ℤ, b2DomFactor D y k j t =
          ∏ _j ∈ Finset.univ.erase k, (2 + ∑' t : ℤ, q_out_fn y t) :=
        Finset.prod_congr rfl fun j hj => by
          unfold b2DomFactor; simp_rw [if_neg (Finset.ne_of_mem_erase hj)]; exact hq_tsum
      rw [heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin]
  have hpoint : ∀ z : Fin D → ℤ,
      infWeight hD 2 z * |g2 D y z - (if z ∈ boxFinset D 2 then 1 else 0)| ≤
      ∑ k : Fin D, dom_k k z := single_atom_B2_pointwise_le hD y
  have hdom_summ : Summable (fun z : Fin D → ℤ => ∑ k : Fin D, dom_k k z) :=
    summable_sum fun k _ => hdom_k_s k
  have hlhs_summ : Summable (fun z : Fin D → ℤ =>
      infWeight hD 2 z * |g2 D y z - (if z ∈ boxFinset D 2 then 1 else 0)|) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (by unfold infWeight; positivity) (abs_nonneg _))
      hpoint hdom_summ
  refine ⟨hlhs_summ, ?_⟩
  have hq_nn : 0 ≤ ∑' t : ℤ, q_out_fn y t := tsum_nonneg (q_out_nonneg y)
  have hmain_le : ∑' z : Fin D → ℤ,
      infWeight hD 2 z * |g2 D y z - (if z ∈ boxFinset D 2 then 1 else 0)| ≤
      (D : ℝ) * ((∑' t : ℤ, s_out_fn y t) + (81 / 16 : ℝ) * (∑' t : ℤ, q_out_fn y t)) *
        (2 + ∑' t : ℤ, q_out_fn y t) ^ (D - 1) := by
    refine (Summable.tsum_le_tsum hpoint hlhs_summ hdom_summ).trans_eq ?_
    rw [Summable.tsum_finsetSum fun k _ => hdom_k_s k]
    simp_rw [hdom_k_tsum]
    simp; ring
  have hcoef : (∑' t : ℤ, s_out_fn y t) + (81 / 16 : ℝ) * (∑' t : ℤ, q_out_fn y t) ≤
      (3321 / 16 : ℝ) * 4 * Real.exp (-2 * Real.pi * y) := by
    linarith [Real.exp_pos (-2 * Real.pi * y)]
  have hpow4 : (2 + ∑' t : ℤ, q_out_fn y t) ^ (D - 1) ≤ (4 : ℝ) ^ (D - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (D - 1)
  have h4pow : (4 : ℝ) * (4 : ℝ) ^ (D - 1) = (4 : ℝ) ^ D := by
    rw [← pow_succ', show D - 1 + 1 = D by omega]
  have hexp_eq : Real.exp (-2 * Real.pi * y) = ε / K2 D := by
    dsimp [y, y2]
    have hKpos : 0 < K2 D / ε := by unfold K2; positivity
    have heq : -2 * Real.pi * ((1 / (2 * Real.pi)) * Real.log (K2 D / ε)) =
        -Real.log (K2 D / ε) := by field_simp [Real.pi_ne_zero]
    rw [heq, Real.exp_neg, Real.exp_log hKpos, inv_div]
  calc ∑' z : Fin D → ℤ, infWeight hD 2 z * |g2 D y z - (if z ∈ boxFinset D 2 then 1 else 0)|
      ≤ (D : ℝ) * ((∑' t : ℤ, s_out_fn y t) + (81 / 16 : ℝ) * (∑' t : ℤ, q_out_fn y t)) *
          (2 + ∑' t : ℤ, q_out_fn y t) ^ (D - 1) := hmain_le
    _ ≤ (D : ℝ) * ((3321 / 16 : ℝ) * 4 * Real.exp (-2 * Real.pi * y)) * (4 : ℝ) ^ (D - 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg D)) hpow4
          (pow_nonneg (by linarith) _) (by positivity)
    _ = K2 D * Real.exp (-2 * Real.pi * y) := by
        unfold K2
        rw [← h4pow]; ring
    _ = ε := by
        rw [hexp_eq]
        exact mul_div_cancel₀ ε (by unfold K2; positivity)

end WinWallLean.OneScaleConstructions
