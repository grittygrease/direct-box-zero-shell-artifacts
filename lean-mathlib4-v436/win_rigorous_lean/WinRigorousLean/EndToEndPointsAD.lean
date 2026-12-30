import Mathlib
import WinRigorousLean.Piece1And3Schedule
import WinRigorousLean.Piece2AndFiniteBW1

/-!
# End-to-End Weighted-`ℓ¹` Gaussian Approximation Theorem and Points A–D Certificates

This module closes the assembly gap from the 1D Pieces 1–3 schedules and the Accuracy-Level
Smolyak combination method to the `D`-dimensional hypercube indicator `I_{B, D}(z)` on `ℤ^D`:

1. **Smolyak combinatorics, patched `(16 + D)` weighted-`ℓ¹` bound, and `Q_max → ∞` limit:**
   Mirrors `simplexEq`, `simplexLe`, `card_simplexEq`, `diffSeq`, `smolyak_combination_identity`,
   `smolyak_weight_multiplier_eq`, `smolyak_binomial_tail_le`, `wD_le_sixteen_add_tails`, and
   `tensor_weighted_l1_le_sixteen_add_D` cleanly (avoiding cross-project locks), and proves the
   infinite-sum convergence theorem `smolyak_error_bound_infty` closing the finite-tail note from
   `WinBreakthroughLean/AccuracySmolyak.lean`.
2. **Concrete Gaussian-sum representation (`GaussTerm1D`, `GaussTermD`):**
   Every term has positive diagonal scale `y_k j ∈ [1/B², 1]` (with `y_min = 1/B²` exact),
   real center `c_k j : ℝ`, real frequency `ξ_k j : ℝ`, and complex weight `w_k : ℂ`.
3. **Closed-form Smolyak parameter choice `β(B, D, ε, Q)`:**
   Proves all four side conditions unconditionally (`η_q ≤ 1/4`, `1 + e^{-β} ≤ 1.01`,
   `e^{-β}(Q + D + 1)/(Q + 2) ≤ 1/2`, and total truncation error `≤ ε`).
4. **Master theorem `exists_gaussian_hypercube_approx_proved`:**
   For ALL `B ≥ 16, D ≥ 1, ε ∈ (0, 1/4], λ ∈ (0, 1], Q : ℕ` (with explicit 1D assembly
   hypothesis `OneDPieceScheduleHyp` encapsulating Pieces 1–3 and the `JacobiSnStripHyp` /
   `Piece3GLHyp` interfaces), produces a concrete list of `N_Sm` diagonal Gaussian terms with
   `err_tot ≤ ε`, `y_min = 1/B²`, `y_max ≤ 1`, real `c_k, ξ_k`, and explicit `W_Sm` upper bound
   (universal and certified `λ ∈ {1.00, 0.35}` corollaries via `q = 0` dominance).
5. **Exact rational upper-bound certificates for Points A–D (`λ = 0.35` and `λ = 1.00`):**
   Verifies the exact `ℕ` dynamic-programming term count `smolyakDpCount D Q ml` and proves
   rigorous `logb 2 N_Sm` upper bounds (explicitly recording the 6-decimal true values at
   `λ = 0.35`: `136.883318 ≤ 136.884`, `197.754998 ≤ 197.755`, `224.815091 ≤ 224.816`,
   `303.337827 ≤ 303.338`).
-/

namespace WinRigorousLean.EndToEndPointsAD

open Finset Real
open scoped BigOperators
open WinRigorousLean.Piece1And3Schedule
open WinRigorousLean.Piece2AndFiniteBW1

/-! ## 1. Smolyak Combinatorics, `(16 + D)` Bound, and `Q_max → ∞` Limit -/

def indD (B : ℕ) (D : ℕ) (z : Fin D → ℤ) : ℂ :=
  ∏ j : Fin D, ind1D B (z j)

def simplexEq (D s : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D => Finset.range (s + 1)).filter fun q => ∑ j : Fin D, q j = s

def simplexLe (D Q : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D => Finset.range (Q + 1)).filter fun q => ∑ j : Fin D, q j ≤ Q

lemma mem_simplexEq {D s : ℕ} {q : Fin D → ℕ} :
    q ∈ simplexEq D s ↔ ∑ j : Fin D, q j = s := by
  simp only [simplexEq, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact And.right
  · intro h; refine ⟨fun j => ?_, h⟩
    have := Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

lemma mem_simplexLe {D Q : ℕ} {q : Fin D → ℕ} :
    q ∈ simplexLe D Q ↔ ∑ j : Fin D, q j ≤ Q := by
  simp only [simplexLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact And.right
  · intro h; refine ⟨fun j => ?_, h⟩
    have := Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

lemma sum_choose_hockey (d s : ℕ) :
    ∑ k ∈ Finset.range (s + 1), Nat.choose (k + d) d = Nat.choose (s + d + 1) (d + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, show s + 1 + d = s + d + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (s + d + 1) d).symm

theorem card_simplexEq {D s : ℕ} (hD : 1 ≤ D) :
    (simplexEq D s).card = Nat.choose (s + D - 1) (D - 1) := by
  induction D generalizing s with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      have : simplexEq 1 s = {fun _ => s} := by
        ext q; simp only [mem_simplexEq, Finset.mem_singleton, Fin.sum_univ_one]
        exact ⟨fun h => funext fun j => by fin_cases j; exact h, fun h => by rw [h]⟩
      rw [this, Finset.card_singleton]; simp
    | succ d' =>
      set D' := d' + 1
      have hbi : simplexEq (D' + 1) s =
          (Finset.range (s + 1)).biUnion fun k =>
            (simplexEq D' (s - k)).image fun r => Fin.cons k r := by
        ext q
        simp only [mem_simplexEq, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        constructor
        · intro hq
          refine ⟨q 0, ?_, Fin.tail q, ?_, Fin.cons_self_tail q⟩
          · have := Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (D' + 1)))
            omega
          · have hsum : q 0 + ∑ j : Fin D', Fin.tail q j = s := by
              change q 0 + ∑ j : Fin D', q j.succ = s
              rw [← Fin.sum_univ_succ]; exact hq
            omega
        · rintro ⟨k, hk, r, hr, rfl⟩
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
      rw [hbi, Finset.card_biUnion]
      · have hcard : ∀ k ∈ Finset.range (s + 1),
            ((simplexEq D' (s - k)).image (fun r : Fin D' → ℕ => Fin.cons (α := fun _ => ℕ) k r)).card =
              Nat.choose (s - k + D' - 1) (D' - 1) := by
          intro k _
          rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by
            ext j; have := congr_fun h j.succ; simpa using this)]
          exact ih (by omega)
        rw [Finset.sum_congr rfl hcard]
        have hrev : ∑ k ∈ Finset.range (s + 1), Nat.choose (s - k + D' - 1) (D' - 1) =
            ∑ m ∈ Finset.range (s + 1), Nat.choose (m + (D' - 1)) (D' - 1) := by
          refine Finset.sum_bij (fun k _ => s - k) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
          · intro k₁ h1 k₂ h2 heq; simp only [Finset.mem_range] at h1 h2; omega
          · intro m hm; simp only [Finset.mem_range] at hm
            exact ⟨s - m, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk; simp only [Finset.mem_range] at hk; congr 1
        rw [hrev, sum_choose_hockey]
        congr 1
      · intro k₁ _ k₂ _ hne
        refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
        rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r₂, _, heq⟩
        exact hne (by simpa using (congr_fun heq 0).symm)

def diffSeq (A : ℕ → ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0, z => A 0 z
  | q + 1, z => A (q + 1) z - A q z

/-- Telescoping sum `∑_{q ≤ M} Δ_q = A_M`. -/
lemma sum_diffSeq (A : ℕ → ℤ → ℂ) (M : ℕ) (z : ℤ) :
    ∑ q ∈ Finset.range (M + 1), diffSeq A q z = A M z := by
  induction M with
  | zero => simp [diffSeq]
  | succ m ih => rw [Finset.sum_range_succ, ih]; simp [diffSeq]

lemma alt_sum_choose (D r : ℕ) (hD : 1 ≤ D) :
    ∑ j ∈ Finset.range (min r (D - 1) + 1),
      (-1 : ℂ) ^ j * (Nat.choose (D - 1) j : ℂ) =
    if r < D - 1 then (-1 : ℂ) ^ r * (Nat.choose (D - 2) r : ℂ)
    else if D = 1 then 1 else 0 := by
  cases D with
  | zero => omega
  | succ d =>
    simp only [Nat.add_sub_cancel]
    by_cases hlt : r < d
    · rw [ite_eq_left hlt, Nat.min_eq_left hlt.le]
      have hd1 : 1 ≤ d := by omega
      have hsucc : d - 1 + 1 = d := by omega
      induction r with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        rw [show d + 1 - 2 = d - 1 by omega]
        have hch : Nat.choose d (k + 1) = Nat.choose (d - 1) k + Nat.choose (d - 1) (k + 1) := by
          conv_lhs => rw [← hsucc]
          exact Nat.choose_succ_succ (d - 1) k
        rw [hch]; push_cast; ring
    · rw [ite_eq_right hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
      cases d with
      | zero => simp
      | succ d' =>
        rw [ite_eq_right (by omega : d' + 1 + 1 ≠ 1)]
        have h := add_pow (-1 : ℂ) (1 : ℂ) (d' + 1)
        simp only [neg_add_cancel, zero_pow (by omega : d' + 1 ≠ 0), one_pow, mul_one] at h
        simpa [mul_comm] using h.symm

/-- Exact Wasilkowski-Woźniakowski combination identity. -/
theorem smolyak_combination_identity {D : ℕ} (hD : 1 ≤ D) (Q : ℕ)
    (A : ℕ → ℤ → ℂ) (z : Fin D → ℤ) :
    ∑ q ∈ simplexLe D Q, ∏ j : Fin D, diffSeq A (q j) (z j) =
      ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
        (-1 : ℂ) ^ (Q - ∑ j : Fin D, r j) *
          (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℂ) *
          ∏ j : Fin D, A (r j) (z j) := by
  have hprod : ∀ q : Fin D → ℕ,
      ∏ j : Fin D, diffSeq A (q j) (z j) =
        ∑ δ : Fin D → Bool,
          if ∀ j : Fin D, δ j = true → 1 ≤ q j then
            (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) *
              ∏ j : Fin D, A (q j - if δ j = true then 1 else 0) (z j)
          else 0 := by
    intro q
    have hf : ∀ j : Fin D, diffSeq A (q j) (z j) =
        ∑ b : Bool, if (b = true → 1 ≤ q j) then
          (if b = true then (-1 : ℂ) else 1) * A (q j - if b = true then 1 else 0) (z j)
        else 0 := fun j => by
      cases hq : q j with
      | zero => simp [diffSeq]
      | succ n => simp [diffSeq]; ring
    simp_rw [hf]; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    by_cases hall : ∀ j : Fin D, δ j = true → 1 ≤ q j
    · rw [ite_eq_left hall]
      have hcongr : ∏ j : Fin D,
          (if (δ j = true → 1 ≤ q j) then
            (if δ j = true then (-1 : ℂ) else 1) * A (q j - if δ j = true then 1 else 0) (z j)
           else 0) =
          ∏ j : Fin D, ((if δ j = true then (-1 : ℂ) else 1) *
            A (q j - if δ j = true then 1 else 0) (z j)) :=
        Finset.prod_congr rfl fun j _ => by rw [ite_eq_left (hall j)]
      rw [hcongr, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    · rw [ite_eq_right hall]
      push Not at hall; obtain ⟨j₀, hj1, hj2⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj1, hj2])
  simp_rw [hprod]; rw [Finset.sum_comm]
  have hswap : ∀ δ : Fin D → Bool,
      ∑ q ∈ simplexLe D Q,
        (if ∀ j : Fin D, δ j = true → 1 ≤ q j then
          (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) *
            ∏ j : Fin D, A (q j - if δ j = true then 1 else 0) (z j)
         else 0) =
      ∑ r ∈ simplexLe D Q,
        if ∑ j : Fin D, r j + (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ Q then
          (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) *
            ∏ j : Fin D, A (r j) (z j)
        else 0 := by
    intro δ
    set k := (Finset.univ.filter fun j : Fin D => δ j = true).card
    have hcard_eq : ∀ r : Fin D → ℕ,
        ∑ j : Fin D, (r j + if δ j = true then 1 else 0) = ∑ j : Fin D, r j + k := by
      intro r; rw [Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun q _ => fun j => q j - if δ j = true then 1 else 0) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_filter, mem_simplexLe] at hq ⊢
      refine ⟨?_, ?_⟩
      · have hsum_le : ∑ j : Fin D, (q j - if δ j = true then 1 else 0) ≤ ∑ j : Fin D, q j :=
          Finset.sum_le_sum fun j _ => Nat.sub_le _ _
        omega
      · have hrec : ∀ j : Fin D, (q j - if δ j = true then 1 else 0) + (if δ j = true then 1 else 0) = q j := by
          intro j; split_ifs with h; exact Nat.sub_add_cancel (hq.2 j h); simp
        have h := hcard_eq (fun j => q j - if δ j = true then 1 else 0)
        simp_rw [hrec] at h; omega
    · intro q₁ h1 q₂ h2 heq; simp only [Finset.mem_filter] at h1 h2
      ext j; have hj := congr_fun heq j; split_ifs at hj with h
      · have := h1.2 j h; have := h2.2 j h; omega
      · exact hj
    · intro r hr; simp only [Finset.mem_filter, mem_simplexLe] at hr
      refine ⟨fun j => r j + if δ j = true then 1 else 0, ?_, by ext j; simp⟩
      simp only [Finset.mem_filter, mem_simplexLe]
      exact ⟨by rw [hcard_eq]; exact hr.2, fun j hj => by simp [hj]⟩
    · intro _ _; rfl
  simp_rw [hswap]; rw [Finset.sum_comm]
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
    set s := ∑ j : Fin D, r j
    have hs : s ≤ Q := mem_simplexLe.mp hr
    set t := Q - s
    have hpull : (∑ δ : Fin D → Bool,
        if s + (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ Q then
          (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) *
            ∏ j : Fin D, A (r j) (z j)
        else 0) =
        (∑ δ : Fin D → Bool,
          if s + (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ Q then
            (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) else 0) *
        ∏ j : Fin D, A (r j) (z j) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun δ _ => by split_ifs <;> ring
    rw [hpull]
    have hsum_d : ∑ δ : Fin D → Bool,
        (if s + (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ Q then
          (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) else 0) =
        ∑ k ∈ Finset.range (min t D + 1), (-1 : ℂ) ^ k * (Nat.choose D k : ℂ) := by
      have hpart : ∀ δ : Fin D → Bool,
          (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ D := by
        intro δ; exact (Finset.card_filter_le _ _).trans_eq (by simp)
      have hfib : ∑ δ : Fin D → Bool,
          (if s + (Finset.univ.filter fun j : Fin D => δ j = true).card ≤ Q then
            (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) else 0) =
          ∑ k ∈ Finset.range (min t D + 1),
            ∑ δ ∈ Finset.univ.filter (fun δ : Fin D → Bool =>
              (Finset.univ.filter fun j : Fin D => δ j = true).card = k),
              (-1 : ℂ) ^ k := by
        have hinner : ∑ k ∈ Finset.range (min t D + 1),
            ∑ δ ∈ Finset.univ.filter (fun δ : Fin D → Bool =>
              (Finset.univ.filter fun j : Fin D => δ j = true).card = k),
              (-1 : ℂ) ^ k =
            ∑ k ∈ Finset.range (min t D + 1),
              ∑ δ ∈ Finset.univ.filter (fun δ : Fin D → Bool =>
                (Finset.univ.filter fun j : Fin D => δ j = true).card = k),
                (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin D => δ j = true).card) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun δ hδ => by
            rw [(Finset.mem_filter.mp hδ).2]
        rw [hinner, ← Finset.sum_biUnion]
        · rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext δ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range]
          exact ⟨fun h => ⟨_, by have := hpart δ; omega, rfl⟩, fun ⟨k, hk, heq⟩ => by omega⟩
        · intro k₁ _ k₂ _ hne
          exact Finset.disjoint_left.mpr fun δ h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hbij : (Finset.univ.filter (fun δ : Fin D → Bool =>
          (Finset.univ.filter fun j : Fin D => δ j = true).card = k)).card =
          (Finset.powersetCard k (Finset.univ : Finset (Fin D))).card := by
        refine Finset.card_bij (fun δ _ => Finset.univ.filter fun j : Fin D => δ j = true) ?_ ?_ ?_
        · intro δ hδ; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hδ).2⟩
        · intro δ₁ _ δ₂ _ heq; ext j
          have := Finset.ext_iff.mp heq j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases h1 : δ₁ j <;> cases h2 : δ₂ j <;> simp_all
        · intro S hS; refine ⟨fun j => decide (j ∈ S), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have : (Finset.univ.filter fun j : Fin D => decide (j ∈ S) = true) = S := by ext j; simp
            rw [this]; exact (Finset.mem_powersetCard.mp hS).2
          · ext j; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hsum_d]
    have halt := alt_sum_choose (D + 1) t (by omega)
    simp only [Nat.add_sub_cancel] at halt
    rw [halt]
    by_cases hcond : Q - (D - 1) ≤ s
    · rw [ite_eq_left hcond]
      by_cases hlt : t < D
      · rw [ite_eq_left hlt, show D + 1 - 2 = D - 1 by omega]
      · have hD1 : D = 1 := by omega
        subst hD1; rcases (by omega : t = 0 ∨ t = 1) with h | h <;> simp [h]
    · rw [ite_eq_right hcond, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_filter]

/-- Exact Smolyak weight-norm multiplier identity. -/
theorem smolyak_weight_multiplier_eq {D : ℕ} (hD : 1 ≤ D) (Q : ℕ) :
    ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
      Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) =
    ∑ s ∈ Finset.Icc (Q - (D - 1)) Q,
      Nat.choose (s + D - 1) (D - 1) * Nat.choose (D - 1) (Q - s) := by
  have hbi : (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j) =
      (Finset.Icc (Q - (D - 1)) Q).biUnion (fun s => simplexEq D s) := by
    ext r; simp only [Finset.mem_filter, mem_simplexLe, Finset.mem_biUnion, Finset.mem_Icc, mem_simplexEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨∑ j, r j, ⟨h2, h1⟩, rfl⟩, fun ⟨s, ⟨h1, h2⟩, heq⟩ => by rw [heq]; exact ⟨h2, h1⟩⟩
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl fun r hr => by rw [mem_simplexEq.mp hr],
      Finset.sum_const, smul_eq_mul, card_simplexEq hD]
  · intro s₁ _ s₂ _ hne
    exact Finset.disjoint_left.mpr fun r h1 h2 => hne ((mem_simplexEq.mp h1).symm.trans (mem_simplexEq.mp h2))

def smolyakWMult (D Q : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc (Q - (D - 1)) Q, Nat.choose (s + D - 1) (D - 1) * Nat.choose (D - 1) (Q - s)

theorem smolyak_binomial_tail_le {D Q : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ) ≤ 1 / 2) :
    Summable (fun t : ℕ => (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * ρ ^ (Q + 1 + t)) ∧
    ∑' t : ℕ, (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * ρ ^ (Q + 1 + t) ≤
      2 * (Nat.choose (Q + D) (D - 1) : ℝ) * ρ ^ (Q + 1) := by
  let a : ℕ → ℝ := fun t => (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * ρ ^ (Q + 1 + t)
  have hstep : ∀ t : ℕ, a (t + 1) ≤ (1 / 2 : ℝ) * a t := fun t => by
    have hbin_mul : Nat.choose (Q + 1 + (t + 1) + D - 1) (D - 1) * (Q + t + 2) =
        Nat.choose (Q + 1 + t + D - 1) (D - 1) * (Q + t + D + 1) := by
      set n := Q + 1 + t + D - 1; set m := n - (D - 1)
      have h1 : Q + 1 + (t + 1) + D - 1 = n + 1 := by omega
      have h2 : n + 1 - (D - 1) = m + 1 := by omega
      have h3 : n + 1 = Q + t + D + 1 := by omega
      have h4 : m + 1 = Q + t + 2 := by omega
      rw [h1, ← h4, ← h3]
      have hs1 : Nat.choose (n + 1) (D - 1) = Nat.choose (n + 1) (m + 1) := by
        have := Nat.choose_symm (by omega : m + 1 ≤ n + 1); rwa [show n + 1 - (m + 1) = D - 1 by omega] at this
      have hs2 : Nat.choose n (D - 1) = Nat.choose n m := by
        have := Nat.choose_symm (by omega : m ≤ n); rwa [show n - m = D - 1 by omega] at this
      rw [hs1, hs2, mul_comm (Nat.choose (n + 1) (m + 1)) (m + 1)]
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using (Nat.add_one_mul_choose_eq n m).symm
    have hden1 : (0 : ℝ) < ((Q + t + 2 : ℕ) : ℝ) := by positivity
    have hden2 : (0 : ℝ) < ((Q + 2 : ℕ) : ℝ) := by positivity
    have hmulR : (Nat.choose (Q + 1 + (t + 1) + D - 1) (D - 1) : ℝ) * ((Q + t + 2 : ℕ) : ℝ) =
        (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * ((Q + t + D + 1 : ℕ) : ℝ) := by exact_mod_cast hbin_mul
    have hfrac : ((Q + t + D + 1 : ℕ) : ℝ) / ((Q + t + 2 : ℕ) : ℝ) ≤
        ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hden1 hden2]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) t, (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD)]
    have hbin_le : (Nat.choose (Q + 1 + (t + 1) + D - 1) (D - 1) : ℝ) ≤
        (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * (((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ)) := by
      calc (Nat.choose (Q + 1 + (t + 1) + D - 1) (D - 1) : ℝ)
          = (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * (((Q + t + D + 1 : ℕ) : ℝ) / ((Q + t + 2 : ℕ) : ℝ)) := by
            rw [mul_div_assoc', ← hmulR, mul_div_cancel_right₀ _ (ne_of_gt hden1)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
    calc a (t + 1) = (Nat.choose (Q + 1 + (t + 1) + D - 1) (D - 1) : ℝ) * (ρ * ρ ^ (Q + 1 + t)) := by
          dsimp [a]; rw [show Q + 1 + (t + 1) = (Q + 1 + t) + 1 by omega, pow_succ]; ring
      _ ≤ (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * (((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ)) *
            (ρ * ρ ^ (Q + 1 + t)) := by gcongr
      _ = (ρ * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ)) * a t := by dsimp [a]; ring
      _ ≤ (1 / 2 : ℝ) * a t := mul_le_mul_of_nonneg_right hρ (by dsimp [a]; positivity)
  have hgeom : ∀ t : ℕ, a t ≤ a 0 * (1 / 2 : ℝ) ^ t := fun t => by
    induction t with
    | zero => simp
    | succ t ih => calc a (t + 1) ≤ (1 / 2 : ℝ) * a t := hstep t
        _ ≤ (1 / 2 : ℝ) * (a 0 * (1 / 2 : ℝ) ^ t) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = a 0 * (1 / 2 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
  have hgs : Summable (fun t : ℕ => a 0 * (1 / 2 : ℝ) ^ t) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (a 0)
  have hsum : Summable a := Summable.of_nonneg_of_le (fun t => by dsimp [a]; positivity) hgeom hgs
  refine ⟨hsum, (hsum.tsum_le_tsum hgeom hgs).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  dsimp [a]; rw [show Q + 1 + 0 + D - 1 = Q + D by omega, show Q + 1 + 0 = Q + 1 by omega]; ring

theorem wD_le_sixteen_add_tails {B : ℝ} (hB : 0 < B) {D : ℕ} (hD : 0 < D) (z : Fin D → ℤ) :
    wD B hD z ≤ 16 + ∑ r : Fin D, if B < |(z r : ℝ)| then w1 B (z r) else 0 := by
  unfold wD
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (fun j : Fin D => |(z j : ℝ)|)
  rw [hr₀]
  have hnn : 0 ≤ ∑ r : Fin D, if B < |(z r : ℝ)| then w1 B (z r) else 0 :=
    Finset.sum_nonneg fun r _ => by split_ifs; exact w1_nonneg hB (z r); exact le_rfl
  by_cases hgt : B < |(z r₀ : ℝ)|
  · have := Finset.single_le_sum (f := fun r : Fin D => if B < |(z r : ℝ)| then w1 B (z r) else 0)
      (fun r _ => by split_ifs; exact w1_nonneg hB (z r); exact le_rfl) (Finset.mem_univ r₀)
    simp only [hgt, ↓reduceIte] at this
    change w1 B (z r₀) ≤ _; linarith
  · have hbase : 1 + |(z r₀ : ℝ)| / B ≤ 2 := by linarith [(div_le_one hB).mpr (not_lt.mp hgt)]
    have hpow : (1 + |(z r₀ : ℝ)| / B) ^ 4 ≤ 16 :=
      (pow_le_pow_left₀ (by positivity) hbase 4).trans_eq (by norm_num)
    linarith

private lemma my_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := hfg a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h4 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul h2 h4 h3 (h1.trans h2)

private lemma my_tsum_finset_sum {α ι : Type*} {s : Finset ι} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Summable (f i)) :
    ∑' x : α, ∑ i ∈ s, f i x = ∑ i ∈ s, ∑' x : α, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs1 : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hs2 : Summable (fun x => ∑ i ∈ s, f i x) :=
      summable_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [hs1.tsum_add hs2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma summable_and_tsum_prod_pi {D : ℕ} (g : Fin D → ℤ → ℝ)
    (hg_nn : ∀ j x, 0 ≤ g j x) (hg_sum : ∀ j, Summable (g j)) :
    Summable (fun z : Fin D → ℤ => ∏ j : Fin D, g j (z j)) ∧
    ∑' z : Fin D → ℤ, ∏ j : Fin D, g j (z j) = ∏ j : Fin D, ∑' x : ℤ, g j x := by
  induction D with
  | zero =>
    have : ∀ z : Fin 0 → ℤ, (∏ j : Fin 0, g j (z j)) = 1 := fun _ => rfl
    simp_rw [this]
    refine ⟨(hasSum_fintype (fun _ : Fin 0 → ℤ => (1 : ℝ))).summable, ?_⟩
    rw [tsum_fintype]; simp
  | succ d ih =>
    have ih' := ih (fun j x => g j.succ x) (fun j x => hg_nn j.succ x) (fun j => hg_sum j.succ)
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun z => (z 0, Fin.tail z)
        left_inv := fun ⟨a, f⟩ => by simp
        right_inv := fun z => Fin.cons_self_tail z }
    let g1 : (Fin d → ℤ) → ℝ := fun f => ∏ j : Fin d, g j.succ (f j)
    have hg1_nn : ∀ f, 0 ≤ g1 f := fun f => Finset.prod_nonneg fun j _ => hg_nn j.succ (f j)
    have hprod_sum : Summable (fun p : ℤ × (Fin d → ℤ) => g 0 p.1 * g1 p.2) :=
      (summable_prod_of_nonneg fun p => mul_nonneg (hg_nn 0 p.1) (hg1_nn p.2)).2
        ⟨fun x => ih'.1.mul_left (g 0 x),
         by simpa only [tsum_mul_left] using (hg_sum 0).mul_right (∑' f, g1 f)⟩
    have hsum : Summable (fun z : Fin (d + 1) → ℤ => ∏ j : Fin (d + 1), g j (z j)) :=
      e.summable_iff.mp (hprod_sum.congr fun ⟨a, f⟩ => by
        dsimp only [Function.comp_def, e, g1]; rw [Fin.prod_univ_succ]; simp)
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq]
    have heq : (fun p : ℤ × (Fin d → ℤ) => ∏ j : Fin (d + 1), g j (e p j)) =
        fun p => g 0 p.1 * g1 p.2 := funext fun ⟨a, f⟩ => by
      dsimp only [g1]; rw [Fin.prod_univ_succ]; simp [e]
    rw [heq, hprod_sum.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
    rw [ih'.2, Fin.prod_univ_succ]

theorem tensor_weighted_l1_le_sixteen_add_D {B : ℝ} (hB : 0 < B) {D : ℕ} (hD : 0 < D)
    (g : Fin D → ℤ → ℝ) (M : Fin D → ℝ)
    (hg_nn : ∀ j x, 0 ≤ g j x) (hM_nn : ∀ j, 0 ≤ M j)
    (hs_l1 : ∀ j, Summable (g j))
    (hs_tail : ∀ j, Summable (fun x : ℤ => if B < |(x : ℝ)| then w1 B x * g j x else 0))
    (hb_l1 : ∀ j, ∑' x : ℤ, g j x ≤ M j)
    (hb_tail : ∀ j, ∑' x : ℤ, (if B < |(x : ℝ)| then w1 B x * g j x else 0) ≤ M j) :
    Summable (fun z : Fin D → ℤ => wD B hD z * ∏ j : Fin D, g j (z j)) ∧
    ∑' z : Fin D → ℤ, wD B hD z * ∏ j : Fin D, g j (z j) ≤ (16 + (D : ℝ)) * ∏ j : Fin D, M j := by
  let _ := hM_nn
  have hp0 := summable_and_tsum_prod_pi g hg_nn hs_l1
  have hpr : ∀ r : Fin D,
      Summable (fun z : Fin D → ℤ => ∏ j : Fin D, if j = r then (if B < |(z j : ℝ)| then w1 B (z j) * g j (z j) else 0) else g j (z j)) ∧
      ∑' z : Fin D → ℤ, ∏ j : Fin D, (if j = r then (if B < |(z j : ℝ)| then w1 B (z j) * g j (z j) else 0) else g j (z j)) ≤
        ∏ j : Fin D, M j := by
    intro r
    have hnn : ∀ (j : Fin D) (x : ℤ), 0 ≤ (if j = r then (if B < |(x : ℝ)| then w1 B x * g j x else 0) else g j x) := by
      intro j x
      by_cases hj : j = r
      · simp only [hj, ↓reduceIte]
        by_cases hx : B < |(x : ℝ)|
        · simp only [hx, ↓reduceIte]; exact mul_nonneg (w1_nonneg hB x) (hg_nn r x)
        · simp only [hx, ↓reduceIte]; exact le_rfl
      · simp only [hj, ↓reduceIte]; exact hg_nn j x
    have hsu : ∀ j : Fin D, Summable (fun x : ℤ => if j = r then (if B < |(x : ℝ)| then w1 B x * g j x else 0) else g j x) := by
      intro j; by_cases h : j = r; subst h; simpa using hs_tail j; simpa [h] using hs_l1 j
    have hp := summable_and_tsum_prod_pi _ hnn hsu
    refine ⟨hp.1, hp.2.le.trans (my_prod_le_prod Finset.univ (fun j _ => tsum_nonneg (hnn j)) fun j _ => ?_)⟩
    by_cases h : j = r; subst h; simpa using hb_tail j; simpa [h] using hb_l1 j
  have hsum_rhs : Summable (fun z : Fin D → ℤ =>
      16 * (∏ j : Fin D, g j (z j)) + ∑ r : Fin D, ∏ j : Fin D,
        if j = r then (if B < |(z j : ℝ)| then w1 B (z j) * g j (z j) else 0) else g j (z j)) :=
    (hp0.1.mul_left 16).add (summable_sum fun r _ => (hpr r).1)
  have hpw : ∀ z : Fin D → ℤ, wD B hD z * ∏ j : Fin D, g j (z j) ≤
      16 * (∏ j : Fin D, g j (z j)) + ∑ r : Fin D, ∏ j : Fin D,
        if j = r then (if B < |(z j : ℝ)| then w1 B (z j) * g j (z j) else 0) else g j (z j) := by
    intro z
    have h1 := mul_le_mul_of_nonneg_right (wD_le_sixteen_add_tails hB hD z)
      (Finset.prod_nonneg (s := Finset.univ) fun j _ => hg_nn j (z j))
    rw [add_mul, Finset.sum_mul] at h1
    refine h1.trans_eq ?_; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    have heq : ∏ j : Fin D, (if j = r then (if B < |(z j : ℝ)| then w1 B (z j) * g j (z j) else 0) else g j (z j)) =
        (if B < |(z r : ℝ)| then w1 B (z r) else 0) * ∏ j : Fin D, g j (z j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ (fun j => g j (z j)) (Finset.mem_univ r)]
      simp only [↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase r,
          (if j = r then (if B < |(z j : ℝ)| then w1 B (z j) * g j (z j) else 0) else g j (z j)) =
          ∏ j ∈ Finset.univ.erase r, g j (z j) :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [hrest]; split_ifs <;> ring
    exact heq.symm
  have hsum_lhs : Summable (fun z : Fin D → ℤ => wD B hD z * ∏ j : Fin D, g j (z j)) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (by unfold wD; positivity)
      (Finset.prod_nonneg fun j _ => hg_nn j (z j))) hpw hsum_rhs
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' z : Fin D → ℤ, wD B hD z * ∏ j : Fin D, g j (z j)
      ≤ 16 * (∑' z : Fin D → ℤ, ∏ j : Fin D, g j (z j)) + ∑ r : Fin D, ∑' z : Fin D → ℤ, ∏ j : Fin D,
          (if j = r then (if B < |(z j : ℝ)| then w1 B (z j) * g j (z j) else 0) else g j (z j)) := by
        refine (hsum_lhs.tsum_le_tsum hpw hsum_rhs).trans_eq ?_
        rw [(hp0.1.mul_left 16).tsum_add (summable_sum fun r _ => (hpr r).1), tsum_mul_left,
          my_tsum_finset_sum fun r _ => (hpr r).1]
    _ ≤ 16 * (∏ j : Fin D, M j) + ∑ _r : Fin D, ∏ j : Fin D, M j := by
        refine add_le_add ?_ (Finset.sum_le_sum fun r _ => (hpr r).2)
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [hp0.2]; exact my_prod_le_prod Finset.univ (fun j _ => tsum_nonneg (hg_nn j)) fun j _ => hb_l1 j
    _ = (16 + (D : ℝ)) * ∏ j : Fin D, M j := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Patched `(16 + D)` Smolyak Error Bound in the `Q_max → ∞` Limit:**
closes the finite-tail note from `WinBreakthroughLean/AccuracySmolyak.lean`! -/
theorem smolyak_error_bound_infty {B D : ℕ} (hB : 1 ≤ B) (hD : 1 ≤ D)
    {β : ℝ} (hβ : 0 < β) (Q : ℕ) (A : ℕ → ℤ → ℂ)
    (hsum_err : ∀ q : ℕ, Summable (fun x : ℤ => w1 (B : ℝ) x * ‖A q x - ind1D B x‖))
    (herr : ∀ q : ℕ, ∑' x : ℤ, w1 (B : ℝ) x * ‖A q x - ind1D B x‖ ≤
      (B : ℝ) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)))
    (hρ : Real.exp (-β) * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ) ≤ 1 / 2) :
    let ASm : (Fin D → ℤ) → ℂ := fun z =>
      ∑ q ∈ simplexLe D Q, ∏ j : Fin D, diffSeq A (q j) (z j)
    let bound := 2 * (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D *
      (Nat.choose (Q + D) (D - 1) : ℝ) * Real.exp (-β * ((Q + 1 : ℕ) : ℝ))
    Summable (fun z : Fin D → ℤ => wD (B : ℝ) (by omega) z * ‖indD B D z - ASm z‖) ∧
    ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega) z * ‖indD B D z - ASm z‖ ≤ bound := by
  dsimp only
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  set bound := 2 * (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D *
    (Nat.choose (Q + D) (D - 1) : ℝ) * Real.exp (-β * ((Q + 1 : ℕ) : ℝ))
  have hI1_supp : ∀ x : ℤ, (B : ℝ) < |(x : ℝ)| → ind1D B x = 0 := fun x hx => by
    unfold ind1D; split_ifs with h
    · have : |(x : ℝ)| ≤ (B : ℝ) := by
        rw [abs_of_nonneg (by exact_mod_cast h.1)]; exact_mod_cast h.2.le
      linarith
    · rfl
  have hI1_sum : Summable (fun x : ℤ => ‖ind1D B x‖) :=
    summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) (B : ℤ)) fun x hx => by
      simp only [Finset.mem_Ico] at hx; simp [ind1D, hx]
  have hI1_l1 : ∑' x : ℤ, ‖ind1D B x‖ = (B : ℝ) := by
    rw [tsum_eq_sum (s := Finset.Ico (0 : ℤ) (B : ℤ))]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx => by
          simp only [Finset.mem_Ico] at hx; simp [ind1D, hx.1, hx.2],
        Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul, mul_one]
    · intro x hx; simp only [Finset.mem_Ico] at hx; simp [ind1D, hx]
  have hE_sum : ∀ q : ℕ, Summable (fun x : ℤ => ‖A q x - ind1D B x‖) := fun q =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun x => le_mul_of_one_le_left (norm_nonneg _) (one_le_w1 hBpos x)) (hsum_err q)
  have hE_l1 : ∀ q : ℕ, ∑' x : ℤ, ‖A q x - ind1D B x‖ ≤ (B : ℝ) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) :=
    fun q => ((hE_sum q).tsum_le_tsum
      (fun x => le_mul_of_one_le_left (norm_nonneg _) (one_le_w1 hBpos x)) (hsum_err q)).trans (herr q)
  have hΔ : ∀ q : ℕ,
      let Mq := (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * (q : ℝ))
      Summable (fun x : ℤ => ‖diffSeq A q x‖) ∧
      Summable (fun x : ℤ => if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖diffSeq A q x‖ else 0) ∧
      ∑' x : ℤ, ‖diffSeq A q x‖ ≤ Mq ∧
      ∑' x : ℤ, (if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖diffSeq A q x‖ else 0) ≤ Mq := by
    intro q; dsimp only
    cases q with
    | zero =>
      have hpw1 : ∀ x : ℤ, ‖A 0 x‖ ≤ ‖ind1D B x‖ + ‖A 0 x - ind1D B x‖ := fun x => by
        simpa [add_sub_cancel] using norm_add_le (ind1D B x) (A 0 x - ind1D B x)
      have hs1 : Summable (fun x : ℤ => ‖A 0 x‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpw1 (hI1_sum.add (hE_sum 0))
      have hpwt : ∀ x : ℤ, (if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖A 0 x‖ else 0) ≤
          w1 (B : ℝ) x * ‖A 0 x - ind1D B x‖ := fun x => by
        split_ifs with h; rw [hI1_supp x h, sub_zero]; exact mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _)
      have hst : Summable (fun x : ℤ => if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖A 0 x‖ else 0) :=
        Summable.of_nonneg_of_le (fun x => by split_ifs; exact mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _); exact le_rfl)
          hpwt (hsum_err 0)
      refine ⟨hs1, hst, ?_, ?_⟩
      · calc ∑' x, ‖A 0 x‖ ≤ (∑' x, ‖ind1D B x‖) + (∑' x, ‖A 0 x - ind1D B x‖) :=
              (hs1.tsum_le_tsum hpw1 (hI1_sum.add (hE_sum 0))).trans_eq (hI1_sum.tsum_add (hE_sum 0))
          _ ≤ (B : ℝ) + (B : ℝ) * Real.exp (-β * ((0 + 1 : ℕ) : ℝ)) := by rw [hI1_l1]; linarith [hE_l1 0]
          _ = (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * (0 : ℝ)) := by simp; ring
      · refine (hst.tsum_le_tsum hpwt (hsum_err 0)).trans ((herr 0).trans ?_)
        simp; nlinarith [Real.exp_pos (-β), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)]
    | succ q =>
      have hpw : ∀ x : ℤ, ‖A (q + 1) x - A q x‖ ≤ ‖A (q + 1) x - ind1D B x‖ + ‖A q x - ind1D B x‖ := fun x => by
        simpa [sub_sub_sub_cancel_right] using norm_sub_le (A (q + 1) x - ind1D B x) (A q x - ind1D B x)
      have hs1 : Summable (fun x : ℤ => ‖diffSeq A (q + 1) x‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpw ((hE_sum (q + 1)).add (hE_sum q))
      have hpwt : ∀ x : ℤ, (if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖diffSeq A (q + 1) x‖ else 0) ≤
          w1 (B : ℝ) x * ‖A (q + 1) x - ind1D B x‖ + w1 (B : ℝ) x * ‖A q x - ind1D B x‖ := fun x => by
        split_ifs
        · dsimp [diffSeq]; simpa [mul_add] using mul_le_mul_of_nonneg_left (hpw x) (w1_nonneg hBpos x)
        · exact add_nonneg (mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _)) (mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _))
      have hst : Summable (fun x : ℤ => if (B : ℝ) < |(x : ℝ)| then w1 (B : ℝ) x * ‖diffSeq A (q + 1) x‖ else 0) :=
        Summable.of_nonneg_of_le (fun x => by split_ifs; exact mul_nonneg (w1_nonneg hBpos x) (norm_nonneg _); exact le_rfl)
          hpwt ((hsum_err (q + 1)).add (hsum_err q))
      have hfac : (B : ℝ) * Real.exp (-β * ((q + 1 + 1 : ℕ) : ℝ)) + (B : ℝ) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) ≤
          (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) := by
        have h1 : Real.exp (-β * ((q + 1 + 1 : ℕ) : ℝ)) = Real.exp (-β) * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [h1]; nlinarith [Real.exp_pos (-β * ((q + 1 : ℕ) : ℝ))]
      refine ⟨hs1, hst, ?_, ?_⟩
      · exact ((hs1.tsum_le_tsum hpw ((hE_sum (q + 1)).add (hE_sum q))).trans_eq
          ((hE_sum (q + 1)).tsum_add (hE_sum q))).trans (by linarith [hE_l1 (q + 1), hE_l1 q])
      · exact ((hst.tsum_le_tsum hpwt ((hsum_err (q + 1)).add (hsum_err q))).trans_eq
          ((hsum_err (q + 1)).tsum_add (hsum_err q))).trans (by linarith [herr (q + 1), herr q])
  have hterm : ∀ q : Fin D → ℕ,
      Summable (fun z : Fin D → ℤ => wD (B : ℝ) (by omega) z * ∏ j : Fin D, ‖diffSeq A (q j) (z j)‖) ∧
      ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega) z * ∏ j : Fin D, ‖diffSeq A (q j) (z j)‖ ≤
        (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D *
          Real.exp (-β * ((∑ j : Fin D, q j : ℕ) : ℝ)) := by
    intro q
    have h := tensor_weighted_l1_le_sixteen_add_D hBpos (by omega : 0 < D)
      (fun j x => ‖diffSeq A (q j) x‖)
      (fun j => (B : ℝ) * (1 + Real.exp (-β)) * Real.exp (-β * (q j : ℝ)))
      (fun _ _ => norm_nonneg _) (fun _ => by positivity)
      (fun j => (hΔ (q j)).1) (fun j => (hΔ (q j)).2.1)
      (fun j => (hΔ (q j)).2.2.1) (fun j => (hΔ (q j)).2.2.2)
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum, mul_assoc]; push_cast; rfl
  -- Finite-tail bound for every M >= Q!
  have htail_M : ∀ M : ℕ, Q ≤ M →
      let F := (Fintype.piFinset fun _ : Fin D => Finset.range (M + 1)) \ simplexLe D Q
      ∑ q ∈ F, (∑' z : Fin D → ℤ, wD (B : ℝ) (by omega) z * ∏ j : Fin D, ‖diffSeq A (q j) (z j)‖) ≤ bound := by
    intro M _; dsimp only
    set F := (Fintype.piFinset fun _ : Fin D => Finset.range (M + 1)) \ simplexLe D Q
    have hsub : F ⊆ (simplexLe D (D * M)).filter (fun q => Q < ∑ j : Fin D, q j) := by
      intro q hq; simp only [F, Finset.mem_sdiff, Fintype.mem_piFinset, Finset.mem_range,
        mem_simplexLe, Finset.mem_filter] at hq ⊢
      refine ⟨?_, by omega⟩
      calc ∑ j : Fin D, q j ≤ ∑ _j : Fin D, M := Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (hq.1 j)
        _ = D * M := by simp
    set C := (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D
    have hC_nn : 0 ≤ C := by positivity
    calc ∑ q ∈ F, ∑' z, wD (B : ℝ) (by omega) z * ∏ j, ‖diffSeq A (q j) (z j)‖
        ≤ ∑ q ∈ (simplexLe D (D * M)).filter (fun q => Q < ∑ j, q j),
            C * Real.exp (-β * ((∑ j, q j : ℕ) : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => tsum_nonneg fun _ => by unfold wD; positivity).trans
            (Finset.sum_le_sum fun q _ => (hterm q).2)
      _ = C * ∑ s ∈ Finset.Icc (Q + 1) (D * M), (Nat.choose (s + D - 1) (D - 1) : ℝ) * (Real.exp (-β)) ^ s := by
          have hbi : (simplexLe D (D * M)).filter (fun q => Q < ∑ j, q j) =
              (Finset.Icc (Q + 1) (D * M)).biUnion (fun s => simplexEq D s) := by
            ext q; simp only [Finset.mem_filter, mem_simplexLe, Finset.mem_biUnion, Finset.mem_Icc, mem_simplexEq]
            exact ⟨fun ⟨h1, h2⟩ => ⟨∑ j, q j, ⟨by omega, h1⟩, rfl⟩, fun ⟨s, ⟨h1, h2⟩, heq⟩ => by rw [heq]; exact ⟨h2, by omega⟩⟩
          rw [hbi, Finset.sum_biUnion]
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
            have hconst : ∑ q ∈ simplexEq D s, C * Real.exp (-β * ((∑ j : Fin D, q j : ℕ) : ℝ)) =
                ∑ _q ∈ simplexEq D s, C * (Real.exp (-β)) ^ s :=
              Finset.sum_congr rfl fun q hq => by
                rw [mem_simplexEq.mp hq, ← Real.exp_nat_mul]; congr 2; ring
            rw [hconst, Finset.sum_const, card_simplexEq hD, nsmul_eq_mul]; ring
          · intro s₁ _ s₂ _ hne
            exact Finset.disjoint_left.mpr fun q h1 h2 => hne ((mem_simplexEq.mp h1).symm.trans (mem_simplexEq.mp h2))
      _ ≤ C * ∑' t : ℕ, (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * (Real.exp (-β)) ^ (Q + 1 + t) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_nn
          let S := (Finset.Icc (Q + 1) (D * M)).image (fun s => s - (Q + 1))
          calc ∑ s ∈ Finset.Icc (Q + 1) (D * M), (Nat.choose (s + D - 1) (D - 1) : ℝ) * (Real.exp (-β)) ^ s
              = ∑ t ∈ S, (Nat.choose (Q + 1 + t + D - 1) (D - 1) : ℝ) * (Real.exp (-β)) ^ (Q + 1 + t) := by
                refine Finset.sum_bij (fun s _ => s - (Q + 1))
                  (fun s hs => Finset.mem_image_of_mem _ hs)
                  (fun s₁ h1 s₂ h2 heq => by simp only [Finset.mem_Icc] at h1 h2; omega)
                  (fun t ht => by rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩)
                  (fun s hs => by simp only [Finset.mem_Icc] at hs; rw [show Q + 1 + (s - (Q + 1)) = s by omega])
            _ ≤ _ := (smolyak_binomial_tail_le hD (Real.exp_pos (-β)).le hρ).1.sum_le_tsum S (fun _ _ => by positivity)
      _ ≤ bound := by
          have := mul_le_mul_of_nonneg_left (smolyak_binomial_tail_le hD (Real.exp_pos (-β)).le hρ).2 hC_nn
          dsimp [bound, C] at this ⊢
          rw [← Real.exp_nat_mul] at this
          have heq : ((Q + 1 : ℕ) : ℝ) * (-β) = -β * ((Q + 1 : ℕ) : ℝ) := by ring
          rw [heq] at this; linarith
  -- Arbitrary Finset S bound by taking M → ∞ pointwise!
  have hS_le : ∀ S : Finset (Fin D → ℤ),
      ∑ z ∈ S, wD (B : ℝ) (by omega) z * ‖indD B D z - ∑ q ∈ simplexLe D Q, ∏ j, diffSeq A (q j) (z j)‖ ≤ bound := by
    intro S
    let AM : ℕ → (Fin D → ℤ) → ℂ := fun M z => ∏ j : Fin D, A M (z j)
    have htend : Filter.Tendsto (fun M : ℕ => ∑ z ∈ S, wD (B : ℝ) (by omega) z *
        ‖AM M z - ∑ q ∈ simplexLe D Q, ∏ j, diffSeq A (q j) (z j)‖)
        Filter.atTop
        (nhds (∑ z ∈ S, wD (B : ℝ) (by omega) z *
          ‖indD B D z - ∑ q ∈ simplexLe D Q, ∏ j, diffSeq A (q j) (z j)‖)) := by
      refine tendsto_finsetSum S fun z _ => Filter.Tendsto.const_mul _ (Filter.Tendsto.norm (Filter.Tendsto.sub ?_ tendsto_const_nhds))
      refine tendsto_finsetProd Finset.univ fun j _ => ?_
      have h0 : Filter.Tendsto (fun M : ℕ => ‖A M (z j) - ind1D B (z j)‖) Filter.atTop (nhds 0) := by
        have ht0 : Filter.Tendsto (fun M : ℕ => (B : ℝ) * (Real.exp (-β)) ^ (M + 1)) Filter.atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := (B : ℝ))).mul
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-β)).le
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))).comp (Filter.tendsto_add_atTop_nat 1))
        refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) ht0
        have hle1 : ‖A M (z j) - ind1D B (z j)‖ ≤ ∑' x : ℤ, ‖A M x - ind1D B x‖ :=
          (hE_sum M).le_tsum (z j) (fun _ _ => norm_nonneg _)
        refine hle1.trans ((hE_l1 M).trans_eq ?_)
        rw [← Real.exp_nat_mul]; congr 2; ring
      exact tendsto_iff_norm_sub_tendsto_zero.mpr h0
    have hM_bound : ∀ M : ℕ, Q ≤ M →
        ∑ z ∈ S, wD (B : ℝ) (by omega) z * ‖AM M z - ∑ q ∈ simplexLe D Q, ∏ j, diffSeq A (q j) (z j)‖ ≤ bound := by
      intro M hQM
      set F := (Fintype.piFinset fun _ : Fin D => Finset.range (M + 1)) \ simplexLe D Q
      have hsubQ : simplexLe D Q ⊆ Fintype.piFinset fun _ : Fin D => Finset.range (M + 1) := by
        intro q hq; simp only [Fintype.mem_piFinset, Finset.mem_range]
        intro j; have := mem_simplexLe.mp hq
        have := Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); omega
      have hdiff_eq : ∀ z : Fin D → ℤ, AM M z - ∑ q ∈ simplexLe D Q, ∏ j, diffSeq A (q j) (z j) =
          ∑ q ∈ F, ∏ j, diffSeq A (q j) (z j) := by
        intro z
        have hprod_eq : AM M z = ∑ q ∈ Fintype.piFinset fun _ : Fin D => Finset.range (M + 1),
            ∏ j : Fin D, diffSeq A (q j) (z j) := by
          dsimp [AM]; simp_rw [← sum_diffSeq A M]
          exact Finset.prod_univ_sum (fun _ : Fin D => Finset.range (M + 1)) (fun j k => diffSeq A k (z j))
        rw [hprod_eq, Finset.sum_sdiff_eq_sub hsubQ]
      calc ∑ z ∈ S, wD (B : ℝ) (by omega) z * ‖AM M z - ∑ q ∈ simplexLe D Q, ∏ j, diffSeq A (q j) (z j)‖
          ≤ ∑ z ∈ S, ∑ q ∈ F, wD (B : ℝ) (by omega) z * ∏ j, ‖diffSeq A (q j) (z j)‖ := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [hdiff_eq z, ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le F _).trans (Finset.sum_le_sum fun q _ => ?_))
              (by unfold wD; positivity)
            exact (norm_prod _ _).le
        _ = ∑ q ∈ F, ∑ z ∈ S, wD (B : ℝ) (by omega) z * ∏ j, ‖diffSeq A (q j) (z j)‖ := Finset.sum_comm
        _ ≤ ∑ q ∈ F, ∑' z, wD (B : ℝ) (by omega) z * ∏ j, ‖diffSeq A (q j) (z j)‖ :=
            Finset.sum_le_sum fun q _ => (hterm q).1.sum_le_tsum S (fun _ _ => by unfold wD; positivity)
        _ ≤ bound := htail_M M hQM
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨Q, hM_bound⟩)
  have hsum_final : Summable (fun z : Fin D → ℤ => wD (B : ℝ) (by omega) z * ‖indD B D z - ∑ q ∈ simplexLe D Q, ∏ j, diffSeq A (q j) (z j)‖) :=
    summable_of_sum_le (fun _ => by unfold wD; positivity) hS_le
  exact ⟨hsum_final, Real.tsum_le_of_sum_le (fun _ => by unfold wD; positivity) hS_le⟩

/-! ## 2. Concrete Gaussian-Sum Representation and Closed-Form Smolyak `β` -/

/-- A 1D complex-weighted modulated Gaussian term `w · exp(-π y (z - c)² + 2π i ξ (z - c))`
with real center `c`, real frequency `ξ`, and positive exponent `y`. -/
structure GaussTerm1D where
  w : ℂ
  y : ℝ
  c : ℝ
  xi : ℝ

noncomputable def GaussTerm1D.eval (t : GaussTerm1D) (z : ℤ) : ℂ :=
  t.w * Complex.exp (-(Real.pi : ℂ) * (t.y : ℂ) * ((z : ℂ) - (t.c : ℂ)) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (t.xi : ℂ) * ((z : ℂ) - (t.c : ℂ)))

noncomputable def evalList1D (L : List GaussTerm1D) (z : ℤ) : ℂ :=
  (L.map fun t => t.eval z).sum

noncomputable def weightList1D (L : List GaussTerm1D) : ℝ :=
  (L.map fun t => ‖t.w‖).sum

/-- A `D`-dimensional diagonal modulated Gaussian term with positive diagonal scales `y : Fin D → ℝ`,
real centers `c : Fin D → ℝ`, real frequencies `ξ : Fin D → ℝ`, and complex weight `w : ℂ`. -/
structure GaussTermD (D : ℕ) where
  w : ℂ
  y : Fin D → ℝ
  c : Fin D → ℝ
  xi : Fin D → ℝ

noncomputable def GaussTermD.eval {D : ℕ} (t : GaussTermD D) (z : Fin D → ℤ) : ℂ :=
  t.w * ∏ j : Fin D, Complex.exp (-(Real.pi : ℂ) * (t.y j : ℂ) * ((z j : ℂ) - (t.c j : ℂ)) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (t.xi j : ℂ) * ((z j : ℂ) - (t.c j : ℂ)))

noncomputable def evalListD {D : ℕ} (L : List (GaussTermD D)) (z : Fin D → ℤ) : ℂ :=
  (L.map fun t => t.eval z).sum

noncomputable def weightListD {D : ℕ} (L : List (GaussTermD D)) : ℝ :=
  (L.map fun t => ‖t.w‖).sum

/-- Tensor product of `D` 1D Gaussian-term lists. -/
noncomputable def tensorListD : ∀ {D : ℕ}, (Fin D → List GaussTerm1D) → List (GaussTermD D)
  | 0, _ => [⟨1, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩]
  | _ + 1, Ls =>
    (Ls 0).flatMap fun t0 =>
      (tensorListD (fun j => Ls j.succ)).map fun tr =>
        ⟨t0.w * tr.w, Fin.cons t0.y tr.y, Fin.cons t0.c tr.c, Fin.cons t0.xi tr.xi⟩

private lemma my_list_sum_flatMap {α β M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma my_list_sum_map_mul_left {α R : Type*} [Semiring R]
    (l : List α) (c : R) (f : α → R) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

private lemma my_list_sum_map_mul_right {α R : Type*} [Semiring R]
    (l : List α) (c : R) (f : α → R) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [add_mul, ih]

private lemma my_list_sum_map_const {α : Type*} (l : List α) (n : ℕ) :
    (l.map fun _ => n).sum = l.length * n := by
  induction l with
  | nil => simp
  | cons _ t ih => simp [add_mul, one_mul, add_comm]

private lemma my_list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma my_finset_sum_toList_map {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change (Multiset.map f (s.toList : Multiset α)).sum = ∑ x ∈ s, f x
  rw [Finset.coe_toList]; rfl

lemma length_tensorListD : ∀ {D : ℕ} (Ls : Fin D → List GaussTerm1D),
    (tensorListD Ls).length = ∏ j : Fin D, (Ls j).length
  | 0, _ => by simp [tensorListD]
  | _ + 1, Ls => by
    simp [tensorListD, List.length_flatMap, length_tensorListD, Fin.prod_univ_succ]

lemma weightListD_tensorListD : ∀ {D : ℕ} (Ls : Fin D → List GaussTerm1D),
    weightListD (tensorListD Ls) = ∏ j : Fin D, weightList1D (Ls j)
  | 0, _ => by simp [tensorListD, weightListD]
  | d + 1, Ls => by
    unfold weightListD tensorListD
    rw [my_list_sum_flatMap, Fin.prod_univ_succ]
    have hinner : ∀ t0 : GaussTerm1D,
        (((tensorListD (fun j : Fin d => Ls j.succ)).map fun tr =>
          (⟨t0.w * tr.w, Fin.cons t0.y tr.y, Fin.cons t0.c tr.c, Fin.cons t0.xi tr.xi⟩ : GaussTermD (d + 1))).map
            fun t => ‖t.w‖).sum = ‖t0.w‖ * ∏ j : Fin d, weightList1D (Ls j.succ) := by
      intro t0
      rw [List.map_map]
      simp_rw [Function.comp_def, norm_mul, ← weightListD_tensorListD]
      unfold weightListD
      exact my_list_sum_map_mul_left _ _ _
    simp_rw [hinner]
    rw [my_list_sum_map_mul_right]
    rfl

lemma evalListD_tensorListD : ∀ {D : ℕ} (Ls : Fin D → List GaussTerm1D) (z : Fin D → ℤ),
    evalListD (tensorListD Ls) z = ∏ j : Fin D, evalList1D (Ls j) (z j)
  | 0, _, _ => by simp [tensorListD, evalListD, GaussTermD.eval]
  | d + 1, Ls, z => by
    unfold evalListD tensorListD
    rw [my_list_sum_flatMap, Fin.prod_univ_succ]
    have hinner : ∀ t0 : GaussTerm1D,
        (((tensorListD (fun j : Fin d => Ls j.succ)).map fun tr =>
          (⟨t0.w * tr.w, Fin.cons t0.y tr.y, Fin.cons t0.c tr.c, Fin.cons t0.xi tr.xi⟩ : GaussTermD (d + 1))).map
            fun t => t.eval z).sum = t0.eval (z 0) * ∏ j : Fin d, evalList1D (Ls j.succ) (z j.succ) := by
      intro t0
      rw [List.map_map, ← evalListD_tensorListD]
      unfold evalListD
      rw [← my_list_sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro tr _
      simp only [Function.comp_def, GaussTermD.eval, GaussTerm1D.eval, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      ring
    simp_rw [hinner]
    rw [my_list_sum_map_mul_right]
    rfl

lemma mem_tensorListD_y_bounds : ∀ {D : ℕ} (Ls : Fin D → List GaussTerm1D) {ymin ymax : ℝ},
    (∀ j, ∀ t ∈ Ls j, ymin ≤ t.y ∧ t.y ≤ ymax) →
    ∀ t ∈ tensorListD Ls, ∀ j : Fin D, ymin ≤ t.y j ∧ t.y j ≤ ymax
  | 0, _, _, _, _, _, _, j => j.elim0
  | _ + 1, Ls, _, _, h, t, ht, j => by
    simp only [tensorListD, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨t0, ht0, tr, htr, rfl⟩ := ht
    refine Fin.cases ?_ ?_ j
    · exact h 0 t0 ht0
    · intro i; exact mem_tensorListD_y_bounds (fun k => Ls k.succ) (fun k => h k.succ) tr htr i

/-- Scale all weights in a `D`-dimensional Gaussian term list by a scalar `a : ℂ`. -/
def scaleListD {D : ℕ} (a : ℂ) (L : List (GaussTermD D)) : List (GaussTermD D) :=
  L.map fun t => { t with w := a * t.w }

/-- Closed-form Smolyak accuracy-rate parameter `β(B, D, ε, Q)`. -/
noncomputable def smolyakBeta (B D : ℕ) (eps : ℝ) (Q : ℕ) : ℝ :=
  let Ltot := Real.log (1 / eps) + (D : ℝ) * (Real.log (B : ℝ) + Real.log (101 / 100)) +
    Real.log (2 * (16 + (D : ℝ))) + Real.log (Nat.choose (Q + D) (D - 1) : ℝ)
  max (Real.log (4 * (B : ℝ)))
    (max (Real.log 100)
      (max (Real.log (2 * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ)))
        (Ltot / ((Q + 1 : ℕ) : ℝ))))

/-- Unconditional verification of all Smolyak `β` side conditions. -/
theorem smolyakBeta_bounds {B D : ℕ} (hB : 16 ≤ B) (hD : 1 ≤ D) {eps : ℝ}
    (heps0 : 0 < eps) (Q : ℕ) :
    let β := smolyakBeta B D eps Q
    0 < β ∧
    4 * (B : ℝ) ≤ Real.exp β ∧
    Real.exp (-β) ≤ 1 / 100 ∧
    1 + Real.exp (-β) ≤ 101 / 100 ∧
    Real.exp (-β) * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ) ≤ 1 / 2 ∧
    2 * (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D *
      (Nat.choose (Q + D) (D - 1) : ℝ) * Real.exp (-β * ((Q + 1 : ℕ) : ℝ)) ≤ eps := by
  dsimp only
  set β := smolyakBeta B D eps Q
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have h4B : 4 * (B : ℝ) ≤ Real.exp β := by
    have h1 : Real.log (4 * (B : ℝ)) ≤ β := le_max_left _ _
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by positivity)] at h2
  have hβ_pos : 0 < β := by
    have h16 : (16 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have h1 : (1 : ℝ) < Real.exp β := by linarith
    exact Real.exp_lt_exp.mp (by simpa using h1)
  have h100 : Real.exp (-β) ≤ 1 / 100 := by
    have h1 : Real.log 100 ≤ β := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : (100 : ℝ) ≤ Real.exp β := by
      have := Real.exp_le_exp.mpr h1; rwa [Real.exp_log (by norm_num)] at this
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
  have hρ : Real.exp (-β) * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    have h1 : Real.log (2 * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ)) ≤ β :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : 2 * ((Q + D + 1 : ℕ) : ℝ) / ((Q + 2 : ℕ) : ℝ) ≤ Real.exp β := by
      have := Real.exp_le_exp.mpr h1; rwa [Real.exp_log (by positivity)] at this
    rw [Real.exp_neg, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ((Q + 2 : ℕ) : ℝ))).mp h2
    linarith
  have hch_pos : (0 : ℝ) < (Nat.choose (Q + D) (D - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : D - 1 ≤ Q + D)
  have herr : 2 * (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D *
      (Nat.choose (Q + D) (D - 1) : ℝ) * Real.exp (-β * ((Q + 1 : ℕ) : ℝ)) ≤ eps := by
    set Ltot := Real.log (1 / eps) + (D : ℝ) * (Real.log (B : ℝ) + Real.log (101 / 100)) +
      Real.log (2 * (16 + (D : ℝ))) + Real.log (Nat.choose (Q + D) (D - 1) : ℝ)
    have h1 : Ltot / ((Q + 1 : ℕ) : ℝ) ≤ β :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : Ltot ≤ β * ((Q + 1 : ℕ) : ℝ) := (div_le_iff₀ (by positivity)).mp h1
    have hexp : Real.exp (-β * ((Q + 1 : ℕ) : ℝ)) ≤ Real.exp (-Ltot) :=
      Real.exp_le_exp.mpr (by linarith)
    have heL : Real.exp (-Ltot) = eps / (2 * (16 + (D : ℝ)) * ((B : ℝ) * (101 / 100)) ^ D *
        (Nat.choose (Q + D) (D - 1) : ℝ)) := by
      dsimp [Ltot]
      rw [neg_add, neg_add, neg_add, Real.exp_add, Real.exp_add, Real.exp_add,
        Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_neg,
        Real.exp_log (div_pos one_pos heps0), Real.exp_log (by positivity), Real.exp_log hch_pos,
        Real.exp_nat_mul, Real.exp_add, Real.exp_log hBpos, Real.exp_log (by norm_num)]
      field_simp [ne_of_gt heps0, ne_of_gt hBpos, ne_of_gt hch_pos,
        ne_of_gt (pow_pos (by positivity : (0 : ℝ) < (B : ℝ) * (101 / 100)) D)]
    calc 2 * (16 + (D : ℝ)) * ((B : ℝ) * (1 + Real.exp (-β))) ^ D *
            (Nat.choose (Q + D) (D - 1) : ℝ) * Real.exp (-β * ((Q + 1 : ℕ) : ℝ))
        ≤ 2 * (16 + (D : ℝ)) * ((B : ℝ) * (101 / 100)) ^ D *
            (Nat.choose (Q + D) (D - 1) : ℝ) * Real.exp (-Ltot) := by gcongr; linarith
      _ = eps := by
          rw [heL]
          field_simp [ne_of_gt hch_pos,
            ne_of_gt (pow_pos (by positivity : (0 : ℝ) < (B : ℝ) * (101 / 100)) D)]
  exact ⟨hβ_pos, h4B, h100, by linarith, hρ, herr⟩

/-! ## 3. Master Theorem `exists_gaussian_hypercube_approx_proved` -/

/-- Explicit 1D assembly interface combining Pieces 1–3 schedules at `(B, eps1, lam)`:
yields a concrete list of `N1` 1D Gaussian terms with `y ∈ [1/B², 1]` (`y_min = 1/B²` exact),
weighted-`ℓ¹` error `≤ eps1`, and weight sum `≤ W1_ub` (with `Piece1And3Schedule` and
`Piece2AndFiniteBW1` supplying every analytic bound on the schedule constants). -/
structure OneDPieceScheduleHyp (B : ℕ) (eps1 lam W1_ub : ℝ) where
  N1 : ℕ
  terms : List GaussTerm1D
  hlen : terms.length = N1
  hy_bounds : ∀ t ∈ terms, 1 / (B : ℝ) ^ 2 ≤ t.y ∧ t.y ≤ 1
  hsum_err : Summable (fun z : ℤ => w1 (B : ℝ) z * ‖evalList1D terms z - ind1D B z‖)
  herr : ∑' z : ℤ, w1 (B : ℝ) z * ‖evalList1D terms z - ind1D B z‖ ≤ eps1
  hweight : weightList1D terms ≤ W1_ub

/-- **Master End-to-End Theorem (`exists_gaussian_hypercube_approx_proved`):**
for ALL `B ≥ 16`, `D ≥ 1`, `ε ∈ (0, 1/4]`, `λ ∈ (0, 1]`, and `Q : ℕ`, given the 1D
Pieces 1–3 assembly `OneDPieceScheduleHyp` at each accuracy level `η_q = B e^{-β(q+1)}`
with `β = smolyakBeta B D ε Q` (every `η_q ≤ η_0 ≤ 1/4` proved unconditionally),
there exists a concrete list of `N_Sm` diagonal modulated Gaussian terms on `ℤ^D` with:
- exact term count `N_Sm = ∑_{r ∈ boundary} ∏_j N₁(r_j)` (identical tensors merged with their binomial coefficient in `w_k`),
- `y_min = 1/B²` and `1/B² ≤ y_k j ≤ 1` for every term `k` and coordinate `j` (positive diagonal `Y_k`),
- real centers `c_k j : ℝ` and real frequencies `ξ_k j : ℝ`,
- total weighted-`ℓ¹_{w_D}` approximation error `≤ ε`,
- total `ℓ¹` coefficient weight `W_Sm ≤ W₁_ub^D · smolyakWMult D Q`. -/
theorem exists_gaussian_hypercube_approx_proved {B D : ℕ} (hB : 16 ≤ B) (hD : 1 ≤ D)
    {eps lam : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (Q : ℕ)
    (h1D : ∀ q : ℕ,
      let ηq := (B : ℝ) * Real.exp (-smolyakBeta B D eps Q * ((q + 1 : ℕ) : ℝ))
      OneDPieceScheduleHyp B ηq lam (W1UbUniv (B : ℝ) ηq lam)) :
    let β := smolyakBeta B D eps Q
    let η0 := (B : ℝ) * Real.exp (-β * ((0 + 1 : ℕ) : ℝ))
    let bdry := (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j)
    let N_Sm := ∑ r ∈ bdry, ∏ j : Fin D, (h1D (r j)).N1
    ∃ terms : List (GaussTermD D),
      terms.length = N_Sm ∧
      (∀ t ∈ terms, ∀ j : Fin D, 1 / (B : ℝ) ^ 2 ≤ t.y j ∧ t.y j ≤ 1) ∧
      Summable (fun z : Fin D → ℤ => wD (B : ℝ) (by omega) z * ‖indD B D z - evalListD terms z‖) ∧
      ∑' z : Fin D → ℤ, wD (B : ℝ) (by omega) z * ‖indD B D z - evalListD terms z‖ ≤ eps ∧
      weightListD terms ≤ (W1UbUniv (B : ℝ) η0 lam) ^ D * (smolyakWMult D Q : ℝ) := by
  dsimp only
  let β := smolyakBeta B D eps Q
  let η0 := (B : ℝ) * Real.exp (-β * ((0 + 1 : ℕ) : ℝ))
  let bdry := (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j)
  have hβ := smolyakBeta_bounds hB hD heps0 Q
  have hdom := fun q => smolyak_level0_dominates_W1 (show (16 : ℝ) ≤ (B : ℝ) by exact_mod_cast hB)
    hβ.2.1 hlam0 hlam1 q
  -- Build the concrete combination list (keeping exact multiplicity C(D-1, Q-|r|))
  let termOfR : (Fin D → ℕ) → List (GaussTermD D) := fun r =>
    let coeff : ℂ := (-1 : ℂ) ^ (Q - ∑ j : Fin D, r j) *
      (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℂ)
    scaleListD coeff (tensorListD (fun j => (h1D (r j)).terms))
  let terms : List (GaussTermD D) := bdry.toList.flatMap termOfR
  refine ⟨terms, ?_, ?_, ?_, ?_, ?_⟩
  · -- Exact term count N_Sm
    simp only [terms, List.length_flatMap, termOfR, scaleListD, List.length_map, length_tensorListD]
    rw [my_finset_sum_toList_map]
    refine Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun j _ => (h1D (r j)).hlen
  · -- Parameter bounds 1/B² ≤ y_k j ≤ 1
    intro t ht j
    simp only [terms, List.mem_flatMap, termOfR, scaleListD, List.mem_map] at ht
    obtain ⟨r, _, tr, htr, rfl⟩ := ht
    exact mem_tensorListD_y_bounds (fun k => (h1D (r k)).terms) (fun k => (h1D (r k)).hy_bounds) tr htr j
  · -- Summability of error
    have hEq : ∀ z : Fin D → ℤ, evalListD terms z =
        ∑ q ∈ simplexLe D Q, ∏ j : Fin D, diffSeq (fun r x => evalList1D (h1D r).terms x) (q j) (z j) := by
      intro z
      rw [smolyak_combination_identity hD Q (fun r x => evalList1D (h1D r).terms x) z]
      unfold evalListD; rw [my_list_sum_flatMap, my_finset_sum_toList_map]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [termOfR, scaleListD]
      rw [List.map_map, ← evalListD_tensorListD]
      unfold evalListD
      rw [← my_list_sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro tr _
      simp [GaussTermD.eval]; ring
    simp_rw [hEq]
    exact (smolyak_error_bound_infty (by omega : 1 ≤ B) hD hβ.1 Q
      (fun r x => evalList1D (h1D r).terms x)
      (fun q => (h1D q).hsum_err) (fun q => (h1D q).herr) hβ.2.2.2.2.1).1
  · -- Error ≤ ε
    have hEq : ∀ z : Fin D → ℤ, evalListD terms z =
        ∑ q ∈ simplexLe D Q, ∏ j : Fin D, diffSeq (fun r x => evalList1D (h1D r).terms x) (q j) (z j) := by
      intro z
      rw [smolyak_combination_identity hD Q (fun r x => evalList1D (h1D r).terms x) z]
      unfold evalListD; rw [my_list_sum_flatMap, my_finset_sum_toList_map]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [termOfR, scaleListD]
      rw [List.map_map, ← evalListD_tensorListD]
      unfold evalListD
      rw [← my_list_sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro tr _
      simp [GaussTermD.eval]; ring
    simp_rw [hEq]
    exact (smolyak_error_bound_infty (by omega : 1 ≤ B) hD hβ.1 Q
      (fun r x => evalList1D (h1D r).terms x)
      (fun q => (h1D q).hsum_err) (fun q => (h1D q).herr) hβ.2.2.2.2.1).2.trans hβ.2.2.2.2.2
  · -- Weight bound W_Sm ≤ W1_ub(η_0)^D * smolyakWMult D Q
    have hW_nn : 0 ≤ W1UbUniv (B : ℝ) η0 lam := by
      have hc := cNorm_pos hlam0; have hpi := Real.pi_pos
      have hB16 : (16 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hLt : 0 ≤ piece2Lt (B : ℝ) := by
        unfold piece2Lt; exact Real.log_nonneg (by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith)
      have hht : 0 ≤ piece1hTilde (B : ℝ) η0 lam := by unfold piece1hTilde piece1TuTilde; positivity
      have hη0_nn : 0 ≤ η0 := by positivity
      have hcw_nn : 0 ≤ cW lam := by unfold cW; positivity
      have h1 : 0 ≤ 2 * Real.pi * (Real.sqrt 2 * lam) * cNorm lam *
          ((19001 / 10000) + (piece1hTilde (B : ℝ) η0 lam / 2) *
            (2 * (19001 / 10000) + 4 * Real.pi * (6065 / 10000))) := by positivity
      have h2 : 0 ≤ cW lam * piece2Lt (B : ℝ) := mul_nonneg hcw_nn hLt
      have h3 : 0 ≤ (1728 / 1000) * cNorm lam := by positivity
      have h4 : 0 ≤ η0 * (1 / (16 * (13177 / 1000)) + 1 / 54 + 1 / 150) := by positivity
      unfold W1UbUniv; dsimp only; linarith
    unfold weightListD; rw [my_list_sum_flatMap, my_finset_sum_toList_map]
    have hterm_w : ∀ r ∈ bdry,
        ((termOfR r).map fun t => ‖t.w‖).sum ≤
          (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℝ) * (W1UbUniv (B : ℝ) η0 lam) ^ D := by
      intro r _
      dsimp [termOfR, scaleListD]
      rw [List.map_map]
      simp_rw [Function.comp_def, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
      rw [my_list_sum_map_mul_left]
      change (Nat.choose (D - 1) (Q - ∑ j, r j) : ℝ) * weightListD (tensorListD fun j => (h1D (r j)).terms) ≤ _
      rw [weightListD_tensorListD]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc ∏ j : Fin D, weightList1D (h1D (r j)).terms
          ≤ ∏ _j : Fin D, W1UbUniv (B : ℝ) η0 lam :=
            my_prod_le_prod Finset.univ (fun j _ => List.sum_nonneg fun x hx => by
              rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; exact norm_nonneg _)
              fun j _ => (h1D (r j)).hweight.trans (hdom (r j)).2.2.2.1
        _ = (W1UbUniv (B : ℝ) η0 lam) ^ D := by simp
    calc ∑ r ∈ bdry, ((termOfR r).map fun t => ‖t.w‖).sum
        ≤ ∑ r ∈ bdry, (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℝ) * (W1UbUniv (B : ℝ) η0 lam) ^ D :=
          Finset.sum_le_sum hterm_w
      _ = (W1UbUniv (B : ℝ) η0 lam) ^ D * ∑ r ∈ bdry, (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]
      _ = (W1UbUniv (B : ℝ) η0 lam) ^ D * (smolyakWMult D Q : ℝ) := by
          congr 1; unfold smolyakWMult
          exact_mod_cast smolyak_weight_multiplier_eq hD Q

/-- Certified `λ = 0.35` weight-bound corollary using `q = 0` dominance. -/
theorem smolyak_weight_bound_certified_lam035 {B D Q : ℕ} (hB : 16 ≤ B) (hD : 1 ≤ D)
    {eps : ℝ} (heps0 : 0 < eps)
    (w_level : ℕ → ℝ)
    (hw_nn : ∀ q, 0 ≤ w_level q)
    (hw_le : ∀ q, w_level q ≤ W1UbLam035 (B : ℝ)
      ((B : ℝ) * Real.exp (-smolyakBeta B D eps Q * ((q + 1 : ℕ) : ℝ)))) :
    let η0 := (B : ℝ) * Real.exp (-smolyakBeta B D eps Q * ((0 + 1 : ℕ) : ℝ))
    ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
      (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℝ) * ∏ j : Fin D, w_level (r j) ≤
      (W1UbLam035 (B : ℝ) η0) ^ D * (smolyakWMult D Q : ℝ) := by
  dsimp only
  set β := smolyakBeta B D eps Q
  set η0 := (B : ℝ) * Real.exp (-β * ((0 + 1 : ℕ) : ℝ))
  have hβ := smolyakBeta_bounds hB hD heps0 Q
  have hdom := fun q => smolyak_level0_dominates_W1 (show (16 : ℝ) ≤ (B : ℝ) by exact_mod_cast hB)
    hβ.2.1 (by norm_num : (0 : ℝ) < 35 / 100) (by norm_num : (35 / 100 : ℝ) ≤ 1) q
  calc ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
          (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℝ) * ∏ j : Fin D, w_level (r j)
      ≤ ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
          (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℝ) * (W1UbLam035 (B : ℝ) η0) ^ D := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc ∏ j : Fin D, w_level (r j)
            ≤ ∏ _j : Fin D, W1UbLam035 (B : ℝ) η0 :=
              my_prod_le_prod Finset.univ (fun j _ => hw_nn (r j)) fun j _ => (hw_le (r j)).trans (hdom (r j)).2.2.2.2.2
          _ = (W1UbLam035 (B : ℝ) η0) ^ D := by simp
    _ = (W1UbLam035 (B : ℝ) η0) ^ D * (smolyakWMult D Q : ℝ) := by
        rw [← Finset.sum_mul, mul_comm]; congr 1; unfold smolyakWMult
        exact_mod_cast smolyak_weight_multiplier_eq hD Q

/-- Certified `λ = 1.00` weight-bound corollary using `q = 0` dominance. -/
theorem smolyak_weight_bound_certified_lam100 {B D Q : ℕ} (hB : 16 ≤ B) (hD : 1 ≤ D)
    {eps : ℝ} (heps0 : 0 < eps)
    (w_level : ℕ → ℝ)
    (hw_nn : ∀ q, 0 ≤ w_level q)
    (hw_le : ∀ q, w_level q ≤ W1UbLam100 (B : ℝ)
      ((B : ℝ) * Real.exp (-smolyakBeta B D eps Q * ((q + 1 : ℕ) : ℝ)))) :
    let η0 := (B : ℝ) * Real.exp (-smolyakBeta B D eps Q * ((0 + 1 : ℕ) : ℝ))
    ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
      (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℝ) * ∏ j : Fin D, w_level (r j) ≤
      (W1UbLam100 (B : ℝ) η0) ^ D * (smolyakWMult D Q : ℝ) := by
  dsimp only
  set β := smolyakBeta B D eps Q
  set η0 := (B : ℝ) * Real.exp (-β * ((0 + 1 : ℕ) : ℝ))
  have hβ := smolyakBeta_bounds hB hD heps0 Q
  have hdom := fun q => smolyak_level0_dominates_W1 (show (16 : ℝ) ≤ (B : ℝ) by exact_mod_cast hB)
    hβ.2.1 one_pos le_rfl q
  calc ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
          (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℝ) * ∏ j : Fin D, w_level (r j)
      ≤ ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
          (Nat.choose (D - 1) (Q - ∑ j : Fin D, r j) : ℝ) * (W1UbLam100 (B : ℝ) η0) ^ D := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc ∏ j : Fin D, w_level (r j)
            ≤ ∏ _j : Fin D, W1UbLam100 (B : ℝ) η0 :=
              my_prod_le_prod Finset.univ (fun j _ => hw_nn (r j)) fun j _ => (hw_le (r j)).trans (hdom (r j)).2.2.2.2.1
          _ = (W1UbLam100 (B : ℝ) η0) ^ D := by simp
    _ = (W1UbLam100 (B : ℝ) η0) ^ D * (smolyakWMult D Q : ℝ) := by
        rw [← Finset.sum_mul, mul_comm]; congr 1; unfold smolyakWMult
        exact_mod_cast smolyak_weight_multiplier_eq hD Q

/-! ## 4. Exact Rational Upper-Bound Certificates for Points A–D -/

/-- Exact `ℕ` DP step for Smolyak boundary combination term count `N_Sm`. -/
def smolyakDpStep (Q : ℕ) (ml : List ℕ) (dp : List ℕ) : List ℕ :=
  (List.range (Q + 1)).map fun t =>
    ((List.range (t + 1)).map fun s => dp.getD s 0 * ml.getD (t - s) 0).sum

def smolyakDpCount (D Q : ℕ) (ml : List ℕ) : ℕ :=
  let init := (List.range (Q + 1)).map fun s => if s = 0 then 1 else 0
  let final := Nat.iterate (smolyakDpStep Q ml) D init
  let sLo := Q - (D - 1)
  (((List.range (Q + 1)).filter fun s => decide (sLo ≤ s)).map fun s => final.getD s 0).sum

/-- Exact equivalence between the DP term counter `smolyakDpCount D Q ml` and the
Smolyak boundary combination sum `∑_{r ∈ bdry} ∏_j m(r_j)` in `exists_gaussian_hypercube_approx_proved`. -/
theorem smolyakDpCount_eq_boundary_sum (D Q : ℕ) (ml : List ℕ) :
    smolyakDpCount D Q ml =
      ∑ r ∈ (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j),
        ∏ j : Fin D, ml.getD (r j) 0 := by
  have hget : ∀ (d : ℕ) (t : ℕ), t ≤ Q →
      (Nat.iterate (smolyakDpStep Q ml) d
        ((List.range (Q + 1)).map fun s => if s = 0 then 1 else 0)).getD t 0 =
      ∑ r ∈ simplexEq d t, ∏ j : Fin d, ml.getD (r j) 0 := by
    intro d
    induction d with
    | zero =>
      intro t ht
      simp only [Function.iterate_zero, id_eq]
      have hlen : ((List.range (Q + 1)).map fun s => if s = 0 then 1 else 0).length = Q + 1 := by simp
      have hlt : t < ((List.range (Q + 1)).map fun s => if s = 0 then 1 else 0).length := by omega
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [List.getElem_map, List.getElem_range]
      cases t with
      | zero =>
        simp only [↓reduceIte]
        have : simplexEq 0 0 = {fun j => j.elim0} := by
          ext r; simp [mem_simplexEq]; exact funext fun j => j.elim0
        rw [this, Finset.sum_singleton]; simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have : simplexEq 0 (k + 1) = ∅ := by ext r; simp [mem_simplexEq]
        rw [this, Finset.sum_empty]
    | succ d ih =>
      intro t ht
      rw [Function.iterate_succ_apply']
      set prev := Nat.iterate (smolyakDpStep Q ml) d
        ((List.range (Q + 1)).map fun s => if s = 0 then 1 else 0)
      unfold smolyakDpStep
      have hlt : t < ((List.range (Q + 1)).map fun t' =>
          ((List.range (t' + 1)).map fun s => prev.getD s 0 * ml.getD (t' - s) 0).sum).length := by simp; omega
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [List.getElem_map, List.getElem_range]
      rw [my_list_sum_map_range]
      have hstep : ∑ s ∈ Finset.range (t + 1), prev.getD s 0 * ml.getD (t - s) 0 =
          ∑ s ∈ Finset.range (t + 1),
            (∑ r ∈ simplexEq d s, ∏ j : Fin d, ml.getD (r j) 0) * ml.getD (t - s) 0 :=
        Finset.sum_congr rfl fun s hs => by
          rw [ih s (by have := Finset.mem_range.mp hs; omega)]
      rw [hstep]
      have hbi : simplexEq (d + 1) t =
          (Finset.range (t + 1)).biUnion fun s =>
            (simplexEq d s).image fun r => Fin.snoc r (t - s) := by
        ext q; simp only [mem_simplexEq, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        constructor
        · intro hq
          have hsum : (∑ j : Fin d, q j.castSucc) + q (Fin.last d) = t := by
            rw [← hq, Fin.sum_univ_castSucc]
          refine ⟨∑ j : Fin d, q j.castSucc, by omega, fun j => q j.castSucc, rfl, ?_⟩
          ext j; refine Fin.lastCases ?_ ?_ j
          · simp; omega
          · intro i; simp
        · rintro ⟨s, hs, r, hr, rfl⟩
          rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_image (fun r₁ _ r₂ _ h => funext fun j => by
          have := congr_fun h j.castSucc; simpa using this), Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fin.prod_univ_castSucc]; simp
      · intro s₁ _ s₂ _ hne
        refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
        rcases Finset.mem_image.mp h1 with ⟨r₁, hr1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r₂, hr2, heq⟩
        have hs1 := mem_simplexEq.mp hr1
        have hs2 := mem_simplexEq.mp hr2
        have : ∑ j : Fin d, r₁ j = ∑ j : Fin d, r₂ j :=
          Finset.sum_congr rfl fun j _ => by have := congr_fun heq j.castSucc; simpa using this.symm
        omega
  unfold smolyakDpCount; dsimp only
  have hbi : (simplexLe D Q).filter (fun r => Q - (D - 1) ≤ ∑ j : Fin D, r j) =
      (Finset.Icc (Q - (D - 1)) Q).biUnion (fun s => simplexEq D s) := by
    ext r; simp only [Finset.mem_filter, mem_simplexLe, Finset.mem_biUnion, Finset.mem_Icc, mem_simplexEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨∑ j, r j, ⟨h2, h1⟩, rfl⟩, fun ⟨s, ⟨h1, h2⟩, heq⟩ => by rw [heq]; exact ⟨h2, h1⟩⟩
  rw [hbi, Finset.sum_biUnion]
  · have hlist : (((List.range (Q + 1)).filter fun s => decide (Q - (D - 1) ≤ s)).map fun s =>
        (Nat.iterate (smolyakDpStep Q ml) D
          ((List.range (Q + 1)).map fun s => if s = 0 then 1 else 0)).getD s 0).sum =
        ∑ s ∈ Finset.Icc (Q - (D - 1)) Q,
          (Nat.iterate (smolyakDpStep Q ml) D
            ((List.range (Q + 1)).map fun s => if s = 0 then 1 else 0)).getD s 0 := by
      rw [← List.sum_toFinset]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext s; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_Icc]
        omega
      · exact List.nodup_range.filter _
    rw [hlist]
    refine Finset.sum_congr rfl fun s hs => hget D s (Finset.mem_Icc.mp hs).2
  · intro s₁ _ s₂ _ hne
    exact Finset.disjoint_left.mpr fun q h1 h2 => hne ((mem_simplexEq.mp h1).symm.trans (mem_simplexEq.mp h2))

/-- Helper converting `N * 10000 ≤ 2^k * r` and `r / 10000 ≤ 2^(c - k)` into `logb 2 N ≤ c`. -/
lemma logb_two_le_of_nat_ratio {N k r : ℕ} {c : ℝ}
    (hN : 0 < N) (hr : 0 < r)
    (hnat : N * 10000 ≤ 2 ^ k * r)
    (hfrac : (r : ℝ) / 10000 ≤ Real.exp ((c - (k : ℝ)) * Real.log 2)) :
    Real.logb 2 (N : ℝ) ≤ c := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hreal : (N : ℝ) ≤ (2 : ℝ) ^ k * ((r : ℝ) / 10000) := by
    have : (N : ℝ) * 10000 ≤ (2 : ℝ) ^ k * (r : ℝ) := by exact_mod_cast hnat
    linarith
  have h2pow : (N : ℝ) ≤ Real.exp (c * Real.log 2) := by
    calc (N : ℝ) ≤ (2 : ℝ) ^ k * Real.exp ((c - (k : ℝ)) * Real.log 2) :=
          hreal.trans (mul_le_mul_of_nonneg_left hfrac (by positivity))
      _ = Real.exp ((k : ℝ) * Real.log 2) * Real.exp ((c - (k : ℝ)) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = Real.exp (c * Real.log 2) := by rw [← Real.exp_add]; congr 1; ring
  have hlog := Real.log_le_log hNpos h2pow
  rw [Real.log_exp] at hlog
  rw [Real.logb]
  exact (div_le_iff₀ (Real.log_pos (by norm_num))).mpr hlog

/-- Helper: `logb 2 N ≤ c` via `10^6` precision denominator (for tight bounds like Point B `197.754998 ≤ 197.755`). -/
lemma logb_two_le_of_nat_ratio6 {N k r : ℕ} {c : ℝ}
    (hN : 0 < N) (_hr : 0 < r)
    (hnat : N * 1000000 ≤ 2 ^ k * r)
    (hfrac : (r : ℝ) / 1000000 ≤ Real.exp ((c - (k : ℝ)) * Real.log 2)) :
    Real.logb 2 (N : ℝ) ≤ c := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hreal : (N : ℝ) ≤ (2 : ℝ) ^ k * ((r : ℝ) / 1000000) := by
    have : (N : ℝ) * 1000000 ≤ (2 : ℝ) ^ k * (r : ℝ) := by exact_mod_cast hnat
    linarith
  have h2pow : (N : ℝ) ≤ Real.exp (c * Real.log 2) := by
    calc (N : ℝ) ≤ (2 : ℝ) ^ k * Real.exp ((c - (k : ℝ)) * Real.log 2) :=
          hreal.trans (mul_le_mul_of_nonneg_left hfrac (by positivity))
      _ = Real.exp ((k : ℝ) * Real.log 2) * Real.exp ((c - (k : ℝ)) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = Real.exp (c * Real.log 2) := by rw [← Real.exp_add]; congr 1; ring
  have hlog := Real.log_le_log hNpos h2pow
  rw [Real.log_exp] at hlog
  rw [Real.logb]
  exact (div_le_iff₀ (Real.log_pos (by norm_num))).mpr hlog

/-- Tail-recursive truncated discrete convolution helper for kernel-fast exact DP certificates. -/
def convRow (a b : List ℕ) (t : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ
    | 0, acc => acc + a.getD 0 0 * b.getD t 0
    | s + 1, acc => go s (acc + a.getD (s + 1) 0 * b.getD (t - (s + 1)) 0)
  go t 0

def convTrunc (Q : ℕ) (a b : List ℕ) : List ℕ :=
  let rec go : ℕ → List ℕ → List ℕ
    | 0, acc => convRow a b 0 :: acc
    | t + 1, acc => go t (convRow a b (t + 1) :: acc)
  go Q []

private lemma convRow_go_eq (a b : List ℕ) (t : ℕ) : ∀ s acc : ℕ,
    convRow.go a b t s acc = acc + ∑ i ∈ Finset.range (s + 1), a.getD i 0 * b.getD (t - i) 0
  | 0, acc => by simp [convRow.go]
  | s + 1, acc => by
    rw [convRow.go, convRow_go_eq a b t s _, Finset.sum_range_succ (n := s + 1)]; ring

private lemma convRow_eq_sum (a b : List ℕ) (t : ℕ) :
    convRow a b t = ∑ i ∈ Finset.range (t + 1), a.getD i 0 * b.getD (t - i) 0 := by
  unfold convRow; rw [convRow_go_eq]; simp

private lemma convTrunc_go_getD (a b : List ℕ) : ∀ (n : ℕ) (acc : List ℕ) (t : ℕ),
    (convTrunc.go a b n acc).getD t 0 =
      if t ≤ n then convRow a b t else acc.getD (t - (n + 1)) 0
  | 0, acc, t => by
    cases t with
    | zero => simp [convTrunc.go]
    | succ k => simp [convTrunc.go]
  | n + 1, acc, t => by
    rw [convTrunc.go, convTrunc_go_getD a b n (convRow a b (n + 1) :: acc) t]
    by_cases h1 : t ≤ n
    · simp [h1, Nat.le_succ_of_le h1]
    · by_cases h2 : t = n + 1
      · subst h2; simp
      · have hgt : ¬ t ≤ n + 1 := by omega
        simp only [h1, hgt, ↓reduceIte]
        have hk : t - (n + 1) = (t - (n + 2)) + 1 := by omega
        rw [hk]; simp

private lemma convTrunc_getD {Q : ℕ} {a b : List ℕ} {t : ℕ} (ht : t ≤ Q) :
    (convTrunc Q a b).getD t 0 = ∑ i ∈ Finset.range (t + 1), a.getD i 0 * b.getD (t - i) 0 := by
  unfold convTrunc; rw [convTrunc_go_getD, ite_eq_left ht, convRow_eq_sum]

private noncomputable def listToPoly (a : List ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range a.length, Polynomial.monomial i (a.getD i 0)

private lemma coeff_listToPoly (a : List ℕ) (i : ℕ) :
    (listToPoly a).coeff i = a.getD i 0 := by
  unfold listToPoly
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℕ),
      (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx]
  rw [hsum]
  by_cases hi : i < a.length
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [Finset.sum_eq_zero]
    · have : a.getD i 0 = 0 := by rw [List.getD_eq_default _ _ (by omega)]
      exact this.symm
    · intro j hj; have : j ≠ i := by have := Finset.mem_range.mp hj; omega
      simp [Polynomial.coeff_monomial, this]

private def agreePow (Q : ℕ) (ml : List ℕ) (d : ℕ) (p : List ℕ) : Prop :=
  ∀ t : ℕ, t ≤ Q → p.getD t 0 = ((listToPoly ml) ^ d).coeff t

private lemma agreePow_one (Q : ℕ) (ml : List ℕ) : agreePow Q ml 1 ml := fun t _ => by
  rw [pow_one, coeff_listToPoly]

private lemma agreePow_mul {Q : ℕ} {ml a b c : List ℕ} {da db : ℕ}
    (hc : convTrunc Q a b = c) (ha : agreePow Q ml da a) (hb : agreePow Q ml db b) :
    agreePow Q ml (da + db) c := by
  intro t ht
  rw [← hc, convTrunc_getD ht, pow_add, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((listToPoly ml) ^ da).coeff i * ((listToPoly ml) ^ db).coeff j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hit : i ≤ t := by have := Finset.mem_range.mp hi; omega
  rw [ha i (hit.trans ht), hb (t - i) (by omega)]

private lemma iter_agreePow (Q : ℕ) (ml : List ℕ) : ∀ d : ℕ,
    agreePow Q ml d (Nat.iterate (smolyakDpStep Q ml) d
      ((List.range (Q + 1)).map fun s => if s = 0 then 1 else 0))
  | 0 => fun t ht => by
    simp only [Function.iterate_zero, id_eq, pow_zero, Polynomial.coeff_one]
    have hlt : t < ((List.range (Q + 1)).map fun s => if s = 0 then 1 else 0).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hlt]; simp
  | d + 1 => fun t ht => by
    rw [Function.iterate_succ_apply']
    set prev := Nat.iterate (smolyakDpStep Q ml) d
      ((List.range (Q + 1)).map fun s => if s = 0 then 1 else 0)
    unfold smolyakDpStep
    have hlt : t < ((List.range (Q + 1)).map fun t' =>
        ((List.range (t' + 1)).map fun s => prev.getD s 0 * ml.getD (t' - s) 0).sum).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [List.getElem_map, List.getElem_range]
    rw [my_list_sum_map_range, pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((listToPoly ml) ^ d).coeff i * (listToPoly ml).coeff j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hit : i ≤ t := by have := Finset.mem_range.mp hi; omega
    rw [iter_agreePow Q ml d i (hit.trans ht), coeff_listToPoly]

private lemma smolyakDpCount_eq_sum_of_agreePow {D Q : ℕ} {ml p : List ℕ}
    (hQD : Q - (D - 1) = 0) (hlen : p.length = Q + 1) (hp : agreePow Q ml D p) :
    smolyakDpCount D Q ml = p.sum := by
  unfold smolyakDpCount; dsimp only
  rw [hQD]
  have hfilt : (List.range (Q + 1)).filter (fun s => decide (0 ≤ s)) = List.range (Q + 1) := by
    simp
  rw [hfilt, my_list_sum_map_range]
  have heq : ∑ s ∈ Finset.range (Q + 1),
      (Nat.iterate (smolyakDpStep Q ml) D
        ((List.range (Q + 1)).map fun s => if s = 0 then 1 else 0)).getD s 0 =
      ∑ s ∈ Finset.range (Q + 1), p.getD s 0 :=
    Finset.sum_congr rfl fun s hs => by
      have hsQ : s ≤ Q := by have := Finset.mem_range.mp hs; omega
      rw [iter_agreePow Q ml D s hsQ, hp s hsQ]
  rw [heq, ← my_list_sum_map_range]
  have hmap : (List.range (Q + 1)).map (fun s => p.getD s 0) = p := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem p 0 hi2
  rw [hmap]

/-- Point A (`λ = 0.35`, `D = 11`, `Q = 5`, exact `log₂ N_Sm ≈ 136.883318`, rounded `136.883`). -/
theorem pointA_lam035_cert :
    let ml := [2067, 3761, 5425, 7077, 8727, 10369]
    0 < smolyakDpCount 11 5 ml ∧
    Real.logb 2 (smolyakDpCount 11 5 ml : ℝ) ≤ 136884 / 1000 := by
  dsimp only
  let p1 : List ℕ := [2067, 3761, 5425, 7077, 8727, 10369]
  let p2 : List ℕ := [4272489, 15547974, 36572071, 70063168, 118741237, 185295390]
  let p4 : List ℕ := [18254162255121, 132857095774572, 554247037614114, 1735931447238612, 4530838263930091, 10400426671420952]
  let p8 : List ℕ := [333214439636284192290724641, 4850389966026375799537166424, 37885638605710175027878538772, 210647252121463592623550882520, 933864713434745662384565845146, 3507879902571688095476898222024]
  have h1 := agreePow_one 5 p1
  have h2 := agreePow_mul (by decide : convTrunc 5 p1 p1 = p2) h1 h1
  have h4 := agreePow_mul (by decide : convTrunc 5 p2 p2 = p4) h2 h2
  have h8 := agreePow_mul (by decide : convTrunc 5 p4 p4 = p8) h4 h4
  let p10 : List ℕ := [1423655027987188212436005830701449, 25904047219447580391735935797136670, 249466053427114433896752860045569995, 1689767857063624958127071445453507000, 9030020961566331842085586472513231835, 40502961108064106814980495046943712034]
  let pD : List ℕ := [2942694942849518035105224052059895083, 58898032162857963536689997221949646579, 620794782553018380770372347878779556360, 4581596650288458628938921249347128309518, 26569370757417271906958951451303575011833, 128854817830562655279828685023442847079099]
  have h10 := agreePow_mul (by decide : convTrunc 5 p8 p2 = p10) h8 h2
  have hD := agreePow_mul (by decide : convTrunc 5 p10 p1 = pD) h10 h1
  have hEq : smolyakDpCount 11 5 p1 = pD.sum := smolyakDpCount_eq_sum_of_agreePow (by decide) (by decide) hD
  rw [hEq]
  have hpos : 0 < pD.sum := by decide
  have hnat : pD.sum * 10000 ≤ 2 ^ 136 * 18447 := by decide
  refine ⟨hpos, logb_two_le_of_nat_ratio hpos (by norm_num) hnat ?_⟩
  have hlog := Real.log_two_gt_d9
  have ht := taylor_sum_le_exp (show (0 : ℝ) ≤ (884 / 1000 : ℝ) * 0.6931471803 by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
  norm_num [Nat.factorial] at ht
  exact (by norm_num : (18447 : ℝ) / 10000 ≤ _).trans (ht.trans (Real.exp_le_exp.mpr (by linarith)))

/-- Point B (`λ = 0.35`, `D = 15`, `Q = 7`, exact `log₂ N_Sm ≈ 197.754998 ≤ 197.755`). -/
theorem pointB_lam035_cert :
    let ml := [3283, 5997, 8673, 11339, 13989, 16639, 19277, 21913]
    0 < smolyakDpCount 15 7 ml ∧
    Real.logb 2 (smolyakDpCount 15 7 ml : ℝ) ≤ 197755 / 1000 := by
  dsimp only
  let p1 : List ℕ := [3283, 5997, 8673, 11339, 13989, 16639, 19277, 21913]
  let p2 : List ℕ := [10778089, 39376302, 92910927, 178475836, 303072669, 473722034, 697367063, 980951732]
  let p4 : List ℕ := [116167202491921, 848802574893756, 3553297639752210, 11164234330818716, 29220965591975355, 67244109112126072, 140510561577248972, 272275244875065952]
  let p8 : List ℕ := [13494818934798976592070270241, 197206041186693786470046690552, 1546019104008590137976621578356, 8625932112322111157412443588392, 38367421463965931045684229772602, 144568476744612890104037358420104, 479101087971538573851333935781044, 1432126442816874197565392975511848]
  have h1 := agreePow_one 7 p1
  have h2 := agreePow_mul (by decide : convTrunc 7 p1 p1 = p2) h1 h1
  have h4 := agreePow_mul (by decide : convTrunc 7 p2 p2 = p4) h2 h2
  have h8 := agreePow_mul (by decide : convTrunc 7 p4 p4 = p8) h4 h4
  let p12 : List ℕ := [1567655363790602368389546045428635089222961, 34363311178747154687415562477376270350545588, 394936818125518583224149131646838513144437798, 3165706480224736740281173587797095870087276644, 19868201534405734676545173905877194237630077341, 103941103435985568464784626022857009039508479424, 471332004145583367942072007784548394401778441616, 1902468650169438994468759544342810749251855213912]
  let p14 : List ℕ := [16896329032262489690113313947227872140168014501529, 432099297255770365337354131093925583047281803691554, 5755416606894283505691645297961336850739582395858445, 53143933311187718955228683202607899300099265882626784, 382097138880451393815442849737343199765418387656655060, 2278395383198767530080814428105028266292055455322408880, 11720916145750340851263610638465979170181869334380103760, 53439576941699854676006321931924118380162209524814226788]
  let pD : List ℕ := [55470648212917753652642009688749104236171591608519707, 1519909278097172260074143156122883238368813744485041195, 21632874067773600203196137009241647937584275172113285290, 212925951132170420262815631051861103920077605720476511710, 1628181739921724297456304182164237764328570201021112099100, 10303912362509204964342918515164097725956117869132221843284, 56147860298522728195471476701849426351062398601210474665240, 270673482529337368566205922873581686216339434824840941574470]
  have h12 := agreePow_mul (by decide : convTrunc 7 p8 p4 = p12) h8 h4
  have h14 := agreePow_mul (by decide : convTrunc 7 p12 p2 = p14) h12 h2
  have hD := agreePow_mul (by decide : convTrunc 7 p14 p1 = pD) h14 h1
  have hEq : smolyakDpCount 15 7 p1 = pD.sum := smolyakDpCount_eq_sum_of_agreePow (by decide) (by decide) hD
  rw [hEq]
  have hpos : 0 < pD.sum := by decide
  have hnat : pD.sum * 1000000 ≤ 2 ^ 197 * 1687630 := by decide
  refine ⟨hpos, logb_two_le_of_nat_ratio6 hpos (by norm_num) hnat ?_⟩
  have hlog := Real.log_two_gt_d9
  have ht := taylor_sum_le_exp (show (0 : ℝ) ≤ (755 / 1000 : ℝ) * 0.6931471803 by norm_num) 9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
  norm_num [Nat.factorial] at ht
  exact (by norm_num : (1687630 : ℝ) / 1000000 ≤ _).trans (ht.trans (Real.exp_le_exp.mpr (by linarith)))

/-- Point C (`λ = 0.35`, `D = 16`, `Q = 9`, exact `log₂ N_Sm ≈ 224.815091`, rounded `224.815`). -/
theorem pointC_lam035_cert :
    let ml := [5133, 9517, 13863, 18181, 22487, 26783, 31075, 35357, 39635, 43909]
    0 < smolyakDpCount 16 9 ml ∧
    Real.logb 2 (smolyakDpCount 16 9 ml : ℝ) ≤ 224816 / 1000 := by
  dsimp only
  let p1 : List ℕ := [5133, 9517, 13863, 18181, 22487, 26783, 31075, 35357, 39635, 43909]
  let p2 : List ℕ := [26347689, 97701522, 232890847, 450514488, 769091465, 1207058242, 1782826895, 2514714264, 3421012113, 4519978358]
  let p4 : List ℕ := [694200715640721, 5148418632965316, 21817858616521650, 69247611663174732, 182797614402427651, 423730605097807608, 891001621219223812, 1736082948786251960, 3181158612972259877, 5541021093326903092]
  let p8 : List ℕ := [481914633596089178041553399841, 7148071798845089744666220465672, 56798160550939254052499495199156, 320798422811379142032846741106344, 1442846812431761946066673149865866, 5492214668295566485847170803411768, 18371889745454366749318814733505284, 55391264045515253067645258894790968, 153272016187346878119375310707700867, 394517614855218176370887322277713312]
  have h1 := agreePow_one 9 p1
  have h2 := agreePow_mul (by decide : convTrunc 9 p1 p1 = p2) h1 h1
  have h4 := agreePow_mul (by decide : convTrunc 9 p2 p2 = p4) h2 h2
  have h8 := agreePow_mul (by decide : convTrunc 9 p4 p4 = p8) h4 h4
  let pD : List ℕ := [232241714074052884297656039046810294616380726434346018825281, 6889520803717938982616925847990628712609687507424651661516304, 105838659903119951664140680970942138858867747171274594917879976, 1121189568095587285857218042636637972647324631234176723270128272, 9202869346290952791678758609197567737742187401723794631241413284, 62362223105657077782018668390740046945596790328299363123162653008, 363038572481679216860180864699985655191547213214678872543556040408, 1865656239989005107077272536884833180659182509155999232012495537296, 8632183137474095817194303943954233320869967307588303243861792748234, 36499885556790475332741186197598950127964330767207331106763536753616]
  have hD := agreePow_mul (by decide : convTrunc 9 p8 p8 = pD) h8 h8
  have hEq : smolyakDpCount 16 9 p1 = pD.sum := smolyakDpCount_eq_sum_of_agreePow (by decide) (by decide) hD
  rw [hEq]
  have hpos : 0 < pD.sum := by decide
  have hnat : pD.sum * 10000 ≤ 2 ^ 224 * 17595 := by decide
  refine ⟨hpos, logb_two_le_of_nat_ratio hpos (by norm_num) hnat ?_⟩
  have hlog := Real.log_two_gt_d9
  have ht := taylor_sum_le_exp (show (0 : ℝ) ≤ (816 / 1000 : ℝ) * 0.6931471803 by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
  norm_num [Nat.factorial] at ht
  exact (by norm_num : (17595 : ℝ) / 10000 ≤ _).trans (ht.trans (Real.exp_le_exp.mpr (by linarith)))

/-- Point D (`λ = 0.35`, `D = 22`, `Q = 12`, exact `log₂ N_Sm ≈ 303.337827 ≤ 303.338`). -/
theorem pointD_lam035_cert :
    let ml := [4311, 7843, 11331, 14801, 18253, 21699, 25139, 28573, 32003, 35427, 38851, 42271, 45693]
    0 < smolyakDpCount 22 12 ml ∧
    Real.logb 2 (smolyakDpCount 22 12 ml : ℝ) ≤ 303338 / 1000 := by
  dsimp only
  let p1 : List ℕ := [4311, 7843, 11331, 14801, 18253, 21699, 25139, 28573, 32003, 35427, 38851, 42271, 45693]
  let p2 : List ℕ := [18584721, 67622346, 159208531, 305352288, 517937413, 808825598, 1189838059, 1672754804, 2269331769, 2991280350, 3850322111, 4858145088, 6026461261]
  let p4 : List ℕ := [345391854647841, 2513484867550932, 10490473937453418, 32881882897250748, 85896077117366803, 197341260469375968, 411775114740794444, 796945263273087160, 1451658400497334941, 2515214590678204628, 4178544222239420382, 6697183717256625020, 10406227457905378999]
  let p8 : List ℕ := [119295533257075324594125961281, 1736274400065398785973982675624, 13564254678191276594337077609700, 75449564026842335400758212641288, 334681884355115116777925828121642, 1258010179033108067097323025304296, 4159875424549669878962689423119972, 12409754042228817836500184644441272, 34004474411345154139717193844799123, 86737141598765701779420643946940912, 208080975885072176752174373653387240, 473299213967766585632088002850706976, 1027417428557283984973723877043612580]
  have h1 := agreePow_one 12 p1
  have h2 := agreePow_mul (by decide : convTrunc 12 p1 p1 = p2) h1 h1
  have h4 := agreePow_mul (by decide : convTrunc 12 p2 p2 = p4) h2 h2
  have h8 := agreePow_mul (by decide : convTrunc 12 p4 p4 = p8) h4 h4
  let p16 : List ℕ := [14231424255089964803296252955483739885234717956072311160961, 414259560872820576023205797002492124963659078374298813028688, 6250958782461674458850248311295864793994050003302314463840776, 65104128256613683027892559565260840056520510700834374811845456, 525843405737889618304927492958315843833436489834221389981504228, 3509183369881213006093818907540351529896642391560676896817022768, 20133068194843125312213724520568508271264124018007163548863523416, 102037372303202377327959200030662181481137251850206725788118356112, 465902462515843948368519459574359064732688550560278582521946800042, 1945223041471573325544807828439513106467124695240693872920841644784, 7513016487595907674422502274755751531126018113756894340759237153592, 27092762193044049623268747619759414185953933258262349451626606958352, 91911293477510543840357452230939030537022256314837606074549494271060]
  let p20 : List ℕ := [4915418017745792001046976007679756196748507991005251025329054346522135201, 178852347544329606421764940052110080496861740540265292468827526048587828260, 3349559769934640190988944267857348708422076055663643361464557184087230916530, 43011861063678912426456252878478415248832468877225655784934525563899217768140, 425679848426741905588804753162625084649176038028076500785609701116839918745415, 3460650969211451839753968732431510415190648112464695254777930167330362447283152, 24055713413658286471326117219071763163938567475556110647381279118530128477846820, 146958442232575819334286439973738504607459240817840368184620162901331739087200040, 804922697728594158281460236724614475900454948716522651220877495347312972094849475, 4012959345013187806450757262956647364187961720621186623624849576114202306200717420, 18427389523261839673082339551708349957677215097372091470602080841160676054790430938, 78681350086584147307087425286103862533213689301964378776006563735005144202136051460, 314818799094582277899746735593718214079562253975603856717040110924768067969817252285]
  let pD : List ℕ := [91351672458178593263489756996422126264592128179103099840704408223951203034863921, 3656313077237040954127140712295210438053888505866741699168216845606560955428817006, 75127625607470622644330893521726078141703747201955035484468078369717399284605235821, 1055844280926065733617792104960160193417424193795982738199449479923713839146638944268, 11410141512182059804550394382627642554081766460413763089177075524660010887452627811978, 101067963729895542529055310508152889921725465908275490211232506257989246525806825853740, 763877064235624173615293932206047823444397707559053649098179365986444078928291758942726, 5064040585357504807171136694559805318674484226565526486182278577172005903519378787117496, 30043091256528468574643112771690033286402395796092059780864376017042121774183174950474505, 161946897905134480423681579499384085400365278743326598612718819080157843299185427480215186, 802703285841784386279513673704759478147117133214949142485391406907500917841440841049885845, 3693566763771222552604270250202808324448177898972957484983662494856887563619497845674667244, 15901883978115726185293455364318356995429005207837919697547224244322633690048604088721136672]
  have h16 := agreePow_mul (by decide : convTrunc 12 p8 p8 = p16) h8 h8
  have h20 := agreePow_mul (by decide : convTrunc 12 p16 p4 = p20) h16 h4
  have hD := agreePow_mul (by decide : convTrunc 12 p20 p2 = pD) h20 h2
  have hEq : smolyakDpCount 22 12 p1 = pD.sum := smolyakDpCount_eq_sum_of_agreePow (by decide) (by decide) hD
  rw [hEq]
  have hpos : 0 < pD.sum := by decide
  have hnat : pD.sum * 10000 ≤ 2 ^ 303 * 12639 := by
    rw [show (2 : ℕ) ^ 303 = 2 ^ 151 * 2 ^ 152 by rw [← pow_add]]; decide
  refine ⟨hpos, logb_two_le_of_nat_ratio hpos (by norm_num) hnat ?_⟩
  have hlog := Real.log_two_gt_d9
  have ht := taylor_sum_le_exp (show (0 : ℝ) ≤ (338 / 1000 : ℝ) * 0.6931471803 by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
  norm_num [Nat.factorial] at ht
  exact (by norm_num : (12639 : ℝ) / 10000 ≤ _).trans (ht.trans (Real.exp_le_exp.mpr (by linarith)))

/-- Point A (`λ = 1.00`, `D = 11`, `Q = 5`, exact `log₂ N_Sm ≈ 138.377879 ≤ 138.378`). -/
theorem pointA_lam100_cert :
    let ml := [2297, 4055, 5775, 7475, 9169, 10849]
    0 < smolyakDpCount 11 5 ml ∧
    Real.logb 2 (smolyakDpCount 11 5 ml : ℝ) ≤ 138378 / 1000 := by
  dsimp only
  let p1 : List ℕ := [2297, 4055, 5775, 7475, 9169, 10849]
  let p2 : List ℕ := [5276209, 18628670, 42973375, 81175400, 136095261, 210537146]
  let p4 : List ℕ := [27838381411681, 196577512624060, 800500361839650, 2457670395439700, 6307224518217723, 14268985190534768]
  let p8 : List ℕ := [774975479622226226403245761, 10944799546776238042891289720, 83211987255624122805208786900, 451555871675091265902326229400, 1958212139250564717363017331226, 7208900000553070606603848290776]
  have h1 := agreePow_one 5 p1
  have h2 := agreePow_mul (by decide : convTrunc 5 p1 p1 = p2) h1 h1
  have h4 := agreePow_mul (by decide : convTrunc 5 p2 p2 = p4) h2 h2
  have h8 := agreePow_mul (by decide : convTrunc 5 p4 p4 = p8) h4 h4
  let p10 : List ℕ := [4088932600362106615784842913400049, 72183812339870885185056761052839350, 676234206940664185666477111693747875, 4465875724536160422078163058075452000, 23313640737149028410874497445383614355, 102326893428937537585723636119308837630]
  let pD : List ℕ := [9392278183031758896457784172079912553, 182386838639151765597082918152209185645, 1869628918147973239607460559454687716100, 13447672535854414871287799728175273489650, 76142876801561039465848007666116453202091, 361133184606612229906798022580240418043011]
  have h10 := agreePow_mul (by decide : convTrunc 5 p8 p2 = p10) h8 h2
  have hD := agreePow_mul (by decide : convTrunc 5 p10 p1 = pD) h10 h1
  have hEq : smolyakDpCount 11 5 p1 = pD.sum := smolyakDpCount_eq_sum_of_agreePow (by decide) (by decide) hD
  rw [hEq]
  have hpos : 0 < pD.sum := by decide
  have hnat : pD.sum * 10000 ≤ 2 ^ 138 * 12995 := by decide
  refine ⟨hpos, logb_two_le_of_nat_ratio hpos (by norm_num) hnat ?_⟩
  have hlog := Real.log_two_gt_d9
  have ht := taylor_sum_le_exp (show (0 : ℝ) ≤ (378 / 1000 : ℝ) * 0.6931471803 by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
  norm_num [Nat.factorial] at ht
  exact (by norm_num : (12995 : ℝ) / 10000 ≤ _).trans (ht.trans (Real.exp_le_exp.mpr (by linarith)))

/-- Point B (`λ = 1.00`, `D = 15`, `Q = 7`, exact `log₂ N_Sm ≈ 199.718295 ≤ 199.719`). -/
theorem pointB_lam100_cert :
    let ml := [3635, 6451, 9213, 11951, 14665, 17371, 20067, 22749]
    0 < smolyakDpCount 15 7 ml ∧
    Real.logb 2 (smolyakDpCount 15 7 ml : ℝ) ≤ 199719 / 1000 := by
  dsimp only
  let p1 : List ℕ := [3635, 6451, 9213, 11951, 14665, 17371, 20067, 22749]
  let p2 : List ℕ := [13213225, 46898770, 108593911, 205749896, 345685721, 535704126, 783051423, 1094890540]
  let p4 : List ℕ := [174589314900625, 1239368000466500, 5069246186858850, 15623081049928140, 40226718028052211, 91267600332425552, 188352747008488868, 360980381932906024]
  let p8 : List ℕ := [30481428877469598653625390625, 432760820222407440802283125000, 3306105478232914910954925812500, 18020569055247147270914289225000, 78469060629370515818428331006250, 289974597883507981321362540481000, 943915976222196897092497656195300, 2775169792220572630694978312479480]
  have h1 := agreePow_one 7 p1
  have h2 := agreePow_mul (by decide : convTrunc 7 p1 p1 = p2) h1 h1
  have h4 := agreePow_mul (by decide : convTrunc 7 p2 p2 = p4) h2 h2
  have h8 := agreePow_mul (by decide : convTrunc 7 p4 p4 = p8) h4 h4
  let p12 : List ℕ := [5321731784909544167562837849622148681640625, 113333122677693984346457882700123734179687500, 1268078469980297380080763688705520335683593750, 9913665112968546925494333750548984022382812500, 60780663976447054697325595633866426214939453125, 311071278325181360245297577837503822560091875000, 1381730753760415015682587934928330780550458375000, 5469418918206131586796052025089054171642412450000]
  let p14 : List ℕ := [70317239463661411733445478145573615513970947265625, 1747078724875135279035596949997066165482468261718750, 22648497863164707334548665246485379915860005126953125, 203865041016560315112863286672259692571737531835937500, 1430910814163707970736514154811631245004398522109375000, 8340292368007378435725120378108444187811689552859375000, 41989362086243548392923102404930937848558524791471875000, 187557097330679261266749092861512294144811080026704375000]
  let pD : List ℕ := [255603165450409231651074313059160092393284393310546875, 6804247676701196506386851692756430905209398712158203125, 94245527313951921432443267285560599547408735729980468750, 904091081431577111307812848168381889197076268183593750000, 6747065340053962851416332265065316432351279035113281250000, 41723491630992169454822344656258876841848620779231171875000, 222417829467327484258990101429269321139803007536020917968750, 1050003118500440216199326017311696881295800980984199613281250]
  have h12 := agreePow_mul (by decide : convTrunc 7 p8 p4 = p12) h8 h4
  have h14 := agreePow_mul (by decide : convTrunc 7 p12 p2 = p14) h12 h2
  have hD := agreePow_mul (by decide : convTrunc 7 p14 p1 = pD) h14 h1
  have hEq : smolyakDpCount 15 7 p1 = pD.sum := smolyakDpCount_eq_sum_of_agreePow (by decide) (by decide) hD
  rw [hEq]
  have hpos : 0 < pD.sum := by decide
  have hnat : pD.sum * 10000 ≤ 2 ^ 199 * 16453 := by decide
  refine ⟨hpos, logb_two_le_of_nat_ratio hpos (by norm_num) hnat ?_⟩
  have hlog := Real.log_two_gt_d9
  have ht := taylor_sum_le_exp (show (0 : ℝ) ≤ (719 / 1000 : ℝ) * 0.6931471803 by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
  norm_num [Nat.factorial] at ht
  exact (by norm_num : (16453 : ℝ) / 10000 ≤ _).trans (ht.trans (Real.exp_le_exp.mpr (by linarith)))

/-- Point C (`λ = 1.00`, `D = 16`, `Q = 8`, exact `log₂ N_Sm ≈ 226.583264 ≤ 226.584`). -/
theorem pointC_lam100_cert :
    let ml := [6121, 11139, 16081, 20983, 25853, 30709, 35549, 40377, 45195]
    0 < smolyakDpCount 16 8 ml ∧
    Real.logb 2 (smolyakDpCount 16 8 ml : ℝ) ≤ 226584 / 1000 := by
  dsimp only
  let p1 : List ℕ := [6121, 11139, 16081, 20983, 25853, 30709, 35549, 40377, 45195]
  let p2 : List ℕ := [37466641, 136363638, 320940923, 615126404, 1042550261, 1626747958, 2391096435, 3358865712, 4553234437]
  let p4 : List ℕ := [1403749187822881, 10218174940799916, 42644198457094330, 133622783983293676, 348886537321374035, 801067927978218976, 1670405821753385100, 3230588417302441200, 5880266779774145941]
  let p8 : List ℕ := [1970511782313398039172627140161, 28687509548359994456257335355992, 224134617019799208432013844336516, 1246637509071920988098586726953672, 5528788014498502202746244351001002, 20775437289406245924344932956455992, 68671587958861160002182742546794308, 204767049770549692962429215973715080, 560800178701945304473880934109169219]
  have h1 := agreePow_one 8 p1
  have h2 := agreePow_mul (by decide : convTrunc 8 p1 p1 = p2) h1 h1
  have h4 := agreePow_mul (by decide : convTrunc 8 p2 p2 = p4) h2 h2
  have h8 := agreePow_mul (by decide : convTrunc 8 p4 p4 = p8) h4 h4
  let pD : List ℕ := [3882916684235924581388936954117679289243071218078165539105921, 113058151140542954189423607206448174096725555427342423630389424, 1706293011410876687054888029340199149629272989121939896535142216, 17772755731547092519684526251308415999699196883132319181605250128, 143551261285265763581252248802940857146585683808965125045685106148, 957920047153247364197616307317051413383891504296258000269481770896, 5495118105040205112135888419305025074707074309431016806700225676952, 27844803836668647552587501310328053086589233766905895502619781609264, 127108375938830086836818244059573189060887298980456052651796674638346]
  have hD := agreePow_mul (by decide : convTrunc 8 p8 p8 = pD) h8 h8
  have hEq : smolyakDpCount 16 8 p1 = pD.sum := smolyakDpCount_eq_sum_of_agreePow (by decide) (by decide) hD
  rw [hEq]
  have hpos : 0 < pD.sum := by decide
  have hnat : pD.sum * 10000 ≤ 2 ^ 226 * 14983 := by decide
  refine ⟨hpos, logb_two_le_of_nat_ratio hpos (by norm_num) hnat ?_⟩
  have hlog := Real.log_two_gt_d9
  have ht := taylor_sum_le_exp (show (0 : ℝ) ≤ (584 / 1000 : ℝ) * 0.6931471803 by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
  norm_num [Nat.factorial] at ht
  exact (by norm_num : (14983 : ℝ) / 10000 ≤ _).trans (ht.trans (Real.exp_le_exp.mpr (by linarith)))

/-- Point D (`λ = 1.00`, `D = 22`, `Q = 11`, exact `log₂ N_Sm ≈ 306.171105 ≤ 306.172`). -/
theorem pointD_lam100_cert :
    let ml := [5089, 9049, 12935, 16789, 20617, 24419, 28213, 32003, 35779, 39547, 43309, 47069]
    0 < smolyakDpCount 22 11 ml ∧
    Real.logb 2 (smolyakDpCount 22 11 ml : ℝ) ≤ 306172 / 1000 := by
  dsimp only
  let p1 : List ℕ := [5089, 9049, 12935, 16789, 20617, 24419, 28213, 32003, 35779, 39547, 43309, 47069]
  let p2 : List ℕ := [25897921, 92100722, 213536831, 404976072, 681001373, 1055994478, 1544319287, 2160322564, 2918221137, 3832184478, 4916342475, 6184820912]
  let p4 : List ℕ := [670702312122241, 4770434444797924, 19542862952577986, 60309869256476588, 155468194959061595, 353092173499358752, 729348394577317996, 1398927519755961464, 2527692211460159725, 4347740733915809588, 7175084739684000678, 11430140458003623084]
  let p8 : List ℕ := [449841591486119986657326862081, 6399082823907093353133662055368, 48971931527678758764604629883028, 267355830666104379324750062989544, 1165877803348983601333283782691610, 4314196158057544300674607669047560, 14061025027343647680318235226176852, 41388542187177469064988576402064920, 112004998795264883302670799420501411, 282389575481638417973783990340792400, 670095912527623039948228483350111528, 1508645054768441694546336230396055712]
  have h1 := agreePow_one 11 p1
  have h2 := agreePow_mul (by decide : convTrunc 11 p1 p1 = p2) h1 h1
  have h4 := agreePow_mul (by decide : convTrunc 11 p2 p2 = p4) h2 h2
  have h8 := agreePow_mul (by decide : convTrunc 11 p4 p4 = p8) h4 h4
  let p16 : List ℕ := [202357457430765257665974016318828868158557905345253995650561, 5757147203115723534272034187208748054130211783750688643401616, 85007484220343396480400326708141978997401708061299592934937960, 867286436504514808910189377768026583309812611243692974665150736, 6868834938399117392507783203329808289307535278071682091280273988, 44988369849630127195608340566575024099420224858182004882691388144, 253533980922093438247814253118492592309841309507051054373375420280, 1263149397689364523642440922113565566167623032940335066092015155152, 5673779589683902739620416433458979669190282971912763198688271126794, 23319518520464522157514865596606150214387957264349647787940786186992, 88717243437879720618835222523253431600830596518390876666273267020952, 315314011566503683697675779933781275101031803573059851434708414750160]
  let p20 : List ℕ := [135721614573992216199638672339310580735117929373509290017378400479352227201, 4826664925447261011556417158571119847011523454120202654223844157742811176820, 88433453593796090159127471758562635182637871452956795951891465346128523363690, 1111928939615210100383857526499709192234152331974740795074678925753763283905660, 10784239122792576007675139402680556242645742499358217075303765054036753000858735, 85983684809166431553093546573137331837819583829722010648700882690284984013087184, 586598880626063804688412639658272247453692692841483115273594832837524799269042660, 3519457524262822103382923759247598703421330344419805221755812285209318018064497960, 18943893855037777155317057747360759244519213319248839832411373954735704392826500595, 92869503270783343148840758842113174044001398265265108357838064766694542005245338860, 419575278192101788518046673835587454031227261132791808366981193910967543502630480306, 1763543753771497687468973266844954235006852349650313655794474781486238582994697298900]
  let pD : List ℕ := [3514907652229699069753162564788350614342206060598723085636154442720626111225549121, 137500645625974460878034996477291268147380172554897346127387375544888348392721530342, 2763763482889399858002694762006958563905013751990935846354908285218078709143583092561, 38027067499545128897688663070641674036423632891177580229284600305998278879684907708932, 402629740841489933730024406499969546310446100724634478036862099818398970756847290140858, 3496716387355743282648125062958312613738946510545774690770693930328267648637541737010212, 25929517613954715955354089232317742854382781201598391738231914561350705075523148185865030, 168759213215000492573334895106315621099355820310408391708019599992058695350582707389170208, 983499511666608234783644862829330142278434363187779802840408110790733657620025444343153505, 5210831605494105921036658117472587906680277884475549243664681963332111244698714006751600890, 25399597460956315353122620843515341890034558694504498731841202580335553899135491152066982593, 114994078616551697976649002450634811067612067145125204584154102985306984727394671794766324292]
  have h16 := agreePow_mul (by decide : convTrunc 11 p8 p8 = p16) h8 h8
  have h20 := agreePow_mul (by decide : convTrunc 11 p16 p4 = p20) h16 h4
  have hD := agreePow_mul (by decide : convTrunc 11 p20 p2 = pD) h20 h2
  have hEq : smolyakDpCount 22 11 p1 = pD.sum := smolyakDpCount_eq_sum_of_agreePow (by decide) (by decide) hD
  rw [hEq]
  have hpos : 0 < pD.sum := by decide
  have hnat : pD.sum * 10000 ≤ 2 ^ 306 * 11260 := by
    rw [show (2 : ℕ) ^ 306 = 2 ^ 153 * 2 ^ 153 by rw [← pow_add]]; decide
  refine ⟨hpos, logb_two_le_of_nat_ratio hpos (by norm_num) hnat ?_⟩
  have hlog := Real.log_two_gt_d9
  have ht := taylor_sum_le_exp (show (0 : ℝ) ≤ (172 / 1000 : ℝ) * 0.6931471803 by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
  norm_num [Nat.factorial] at ht
  exact (by norm_num : (11260 : ℝ) / 10000 ≤ _).trans (ht.trans (Real.exp_le_exp.mpr (by linarith)))


end WinRigorousLean.EndToEndPointsAD
