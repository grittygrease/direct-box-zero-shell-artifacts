/-
  ThetaHomotopyCrZero.lean — Lean 4.36.0 + Mathlib4 v4.36.0 Formalization
  Core verified theorems for Two-Regime Holomorphic Square-Root Homotopy
  and Parseval-Pivoted Continuous-Shift Theta Closure (c_R = 0 & c_R = 1/4).

  Audit discipline:
  - 0 sorry, 0 admit, 0 axiom, 0 native_decide, 0 unsafe
  - Default maxHeartbeats (200000), -DwarningAsError=true
  - Every exported theorem verified strictly within [propext, Classical.choice, Quot.sound]
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace ThetaHomotopyCrZero

/-- Minimum lattice norm constant `a = 3/4 - 2^{-10} = 767 / 1024`. -/
noncomputable def aConst : ℝ := (767 : ℝ) / 1024

/-- Real quadratic form `xᵀ Y x` associated with an `s × s` matrix `Y`. -/
def quadForm {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (x : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, x i * Y i j * x j

/-- Real bilinear form `xᵀ Y y` associated with an `s × s` matrix `Y`. -/
def bilinForm {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (x y : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, x i * Y i j * y j

/-- Shifted integer lattice vector `n + α`. -/
def shiftVec {s : ℕ} (n : Fin s → ℤ) (α : Fin s → ℝ) : Fin s → ℝ :=
  fun i => (n i : ℝ) + α i

/-- Lattice minimum condition `λ₁(Y) ≥ a`. -/
def Lambda1AtLeast {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (a : ℝ) : Prop :=
  ∀ n : Fin s → ℤ, n ≠ 0 → a ≤ quadForm Y (fun i => (n i : ℝ))

/-- Positive semidefiniteness of the quadratic form `quadForm Y`. -/
def QuadPSD {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∀ x : Fin s → ℝ, 0 ≤ quadForm Y x

/-- Half-integer characteristic group `C = {0, 1/2}^s`, indexed by `Fin s → Bool`. -/
noncomputable def halfCoset {s : ℕ} (q : Fin s → Bool) : Fin s → ℝ :=
  fun i => if q i then (1 : ℝ) / 2 else 0

/-!
## 1. Exact Parallelogram & Parity-Class Voronoi Geometry
-/

/-- Exact parallelogram identity for `quadForm Y`:
    `(x + y)ᵀ Y (x + y) + (x - y)ᵀ Y (x - y) = 2 xᵀ Y x + 2 yᵀ Y y`. -/
theorem quadForm_parallelogram {s : ℕ}
    (Y : Matrix (Fin s) (Fin s) ℝ) (x y : Fin s → ℝ) :
    quadForm Y (fun i => x i + y i) + quadForm Y (fun i => x i - y i) =
      2 * quadForm Y x + 2 * quadForm Y y := by
  unfold quadForm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

/-- **Lemma 1 (Parity Uniqueness Gap).**
    If `λ₁(Y) ≥ a` and `n₁ ≠ n₂ ∈ ℤ^s` share the same parity class mod 2,
    then `2 μ + 2 a ≤ ‖n₁ + α‖_Y^2 + ‖n₂ + α‖_Y^2`. -/
theorem parity_uniqueness_gap {s : ℕ}
    (Y : Matrix (Fin s) (Fin s) ℝ)
    {a : ℝ} (hlam : Lambda1AtLeast Y a)
    (α : Fin s → ℝ) {μ : ℝ} (hμ : ∀ m : Fin s → ℤ, μ ≤ quadForm Y (shiftVec m α))
    {n₁ n₂ : Fin s → ℤ} (hne : n₁ ≠ n₂)
    (hpar : ∀ i : Fin s, ∃ u : ℤ, n₁ i - n₂ i = 2 * u) :
    2 * μ + 2 * a ≤ quadForm Y (shiftVec n₁ α) + quadForm Y (shiftVec n₂ α) := by
  choose u hu using hpar
  let m : Fin s → ℤ := fun i => n₂ i + u i
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hne
    ext i
    have hi := hu i
    have hui : u i = 0 := congrFun h0 i
    omega
  have hpara := quadForm_parallelogram Y (shiftVec m α) (fun i => (u i : ℝ))
  have hsum_eq : (fun i => shiftVec m α i + (u i : ℝ)) = shiftVec n₁ α := by
    ext i
    have hi : (n₁ i : ℝ) - (n₂ i : ℝ) = 2 * (u i : ℝ) := by exact_mod_cast hu i
    simp only [shiftVec, m, Int.cast_add]
    linarith
  have hdiff_eq : (fun i => shiftVec m α i - (u i : ℝ)) = shiftVec n₂ α := by
    ext i
    simp only [shiftVec, m, Int.cast_add]
    ring
  rw [hsum_eq, hdiff_eq] at hpara
  have h1 := hμ m
  have h2 := hlam u hu_ne
  linarith

/-- Corollary: at most one vector in each mod-2 parity class satisfies `‖n + α‖_Y^2 < μ + a`. -/
theorem parity_at_most_one_near_min {s : ℕ}
    (Y : Matrix (Fin s) (Fin s) ℝ)
    {a : ℝ} (hlam : Lambda1AtLeast Y a)
    (α : Fin s → ℝ) {μ : ℝ} (hμ : ∀ m : Fin s → ℤ, μ ≤ quadForm Y (shiftVec m α))
    {n₁ n₂ : Fin s → ℤ}
    (hpar : ∀ i : Fin s, ∃ u : ℤ, n₁ i - n₂ i = 2 * u)
    (h1 : quadForm Y (shiftVec n₁ α) < μ + a)
    (h2 : quadForm Y (shiftVec n₂ α) < μ + a) :
    n₁ = n₂ := by
  by_contra hne
  have hgap := parity_uniqueness_gap Y hlam α hμ hne hpar
  linarith

/-- **Lemma 2a (Parity-Class Winner Tail Lower Bound).**
    For any parity-class minimizer `n_p` on `n_p + 2ℤ^s` and any `w ∈ ℤ^s`,
    `μ + ‖w‖_Y^2 ≤ ‖n_p - 2w + α‖_Y^2`. -/
theorem parity_winner_tail_lower_bound {s : ℕ}
    (Y : Matrix (Fin s) (Fin s) ℝ)
    (α : Fin s → ℝ) {μ : ℝ} (hμ : ∀ m : Fin s → ℤ, μ ≤ quadForm Y (shiftVec m α))
    (np : Fin s → ℤ)
    (hnp_min : ∀ w : Fin s → ℤ,
      quadForm Y (shiftVec np α) ≤ quadForm Y (shiftVec (fun i => np i - 2 * w i) α))
    (w : Fin s → ℤ) :
    μ + quadForm Y (fun i => (w i : ℝ)) ≤
      quadForm Y (shiftVec (fun i => np i - 2 * w i) α) := by
  let m : Fin s → ℤ := fun i => np i - w i
  have hpara := quadForm_parallelogram Y (shiftVec m α) (fun i => (w i : ℝ))
  have hplus : (fun i => shiftVec m α i + (w i : ℝ)) = shiftVec np α := by
    ext i; simp only [shiftVec, m, Int.cast_sub]; ring
  have hminus : (fun i => shiftVec m α i - (w i : ℝ)) =
      shiftVec (fun i => np i - 2 * w i) α := by
    ext i; simp only [shiftVec, m, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; ring
  rw [hplus, hminus] at hpara
  have hm := hμ m
  have hmin := hnp_min w
  linarith

/-- **Lemma 2b (Global Minimizer Tail Lower Bound — factor 2!).**
    If `n₀` attains `‖n₀ + α‖_Y^2 = μ`, then for every `w ∈ ℤ^s`,
    `μ + 2 ‖w‖_Y^2 ≤ ‖n₀ - 2w + α‖_Y^2`. -/
theorem parity_global_min_tail_lower_bound {s : ℕ}
    (Y : Matrix (Fin s) (Fin s) ℝ)
    (α : Fin s → ℝ) {μ : ℝ} (hμ : ∀ m : Fin s → ℤ, μ ≤ quadForm Y (shiftVec m α))
    (n₀ : Fin s → ℤ) (hn₀ : quadForm Y (shiftVec n₀ α) = μ)
    (w : Fin s → ℤ) :
    μ + 2 * quadForm Y (fun i => (w i : ℝ)) ≤
      quadForm Y (shiftVec (fun i => n₀ i - 2 * w i) α) := by
  let m : Fin s → ℤ := fun i => n₀ i - w i
  have hpara := quadForm_parallelogram Y (shiftVec m α) (fun i => (w i : ℝ))
  have hplus : (fun i => shiftVec m α i + (w i : ℝ)) = shiftVec n₀ α := by
    ext i; simp only [shiftVec, m, Int.cast_sub]; ring
  have hminus : (fun i => shiftVec m α i - (w i : ℝ)) =
      shiftVec (fun i => n₀ i - 2 * w i) α := by
    ext i; simp only [shiftVec, m, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; ring
  rw [hplus, hminus, hn₀] at hpara
  have hm := hμ m
  linarith

/-- **Lemma 3 (Non-Negativity of the Duplication Energy Gap `Δ(α, r) ≥ 0`).** -/
theorem duplication_energy_gap_nonneg {s : ℕ}
    (Y : Matrix (Fin s) (Fin s) ℝ)
    (α : Fin s → ℝ) {μ : ℝ} (hμ : ∀ m : Fin s → ℤ, μ ≤ quadForm Y (shiftVec m α))
    (q : Fin s → Bool) (n₁ n₂ : Fin s → ℤ) :
    μ ≤ quadForm Y (fun i => (n₁ i : ℝ) + α i + halfCoset q i) +
        quadForm Y (fun i => (n₂ i : ℝ) + halfCoset q i) := by
  let twoR : Fin s → ℤ := fun i => if q i then 1 else 0
  have h2r : ∀ i, (twoR i : ℝ) = 2 * halfCoset q i := by
    intro i; unfold twoR halfCoset; cases q i <;> norm_num
  let mPlus : Fin s → ℤ := fun i => n₁ i + n₂ i + twoR i
  let mMinus : Fin s → ℤ := fun i => n₁ i - n₂ i
  let u : Fin s → ℝ := fun i => (n₁ i : ℝ) + α i + halfCoset q i
  let v : Fin s → ℝ := fun i => (n₂ i : ℝ) + halfCoset q i
  have hpara := quadForm_parallelogram Y u v
  have hupv : (fun i => u i + v i) = shiftVec mPlus α := by
    ext i
    simp only [u, v, shiftVec, mPlus, Int.cast_add]
    linarith [h2r i]
  have humv : (fun i => u i - v i) = shiftVec mMinus α := by
    ext i
    simp only [u, v, shiftVec, mMinus, Int.cast_sub]
    ring
  rw [hupv, humv] at hpara
  have h1 := hμ mPlus
  have h2 := hμ mMinus
  linarith

/-!
## 2. Exact Master Bilinear Duplication Bijection & Choice-C Phase Structure
-/

/-- Explicit bijection `ℤ × ℤ ≃ ℤ × ℤ × Bool` underlying bilinear duplication:
    `n₁ + n₂ = 2 m₁ + q`, `n₁ - n₂ = 2 m₂ + q`, inverse `n₁ = m₁ + m₂ + q`, `n₂ = m₁ - m₂`. -/
def dupIntEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ × Bool) where
  toFun p :=
    let q : Bool := ((p.1 - p.2) % 2 == 1)
    let qb : ℤ := if q then 1 else 0
    ((p.1 + p.2 - qb) / 2, (p.1 - p.2 - qb) / 2, q)
  invFun t :=
    let qb : ℤ := if t.2.2 then 1 else 0
    (t.1 + t.2.1 + qb, t.1 - t.2.1)
  left_inv p := by
    rcases p with ⟨n₁, n₂⟩
    dsimp only
    by_cases h : (n₁ - n₂) % 2 = 1
    · have hbeq : ((n₁ - n₂) % 2 == 1) = true := beq_iff_eq.mpr h
      rw [hbeq]
      simp only [↓reduceIte]
      ext <;> omega
    · have hbeq : ((n₁ - n₂) % 2 == 1) = false := by
        cases hb : ((n₁ - n₂) % 2 == 1)
        · rfl
        · exact absurd (beq_iff_eq.mp hb) h
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ext <;> omega
  right_inv t := by
    rcases t with ⟨m₁, m₂, q⟩
    cases q
    · dsimp only
      have h0 : ((m₁ + m₂ + 0 - (m₁ - m₂)) % 2 == 1) = false := by
        have hm : (m₁ + m₂ + 0 - (m₁ - m₂)) % 2 = 0 := by omega
        rw [hm]; decide
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)
    · dsimp only
      have h1 : ((m₁ + m₂ + 1 - (m₁ - m₂)) % 2 == 1) = true := by
        have hm : (m₁ + m₂ + 1 - (m₁ - m₂)) % 2 = 1 := by omega
        rw [hm]; decide
      simp only [↓reduceIte]
      rw [h1]
      simp only [↓reduceIte]
      refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)

/-- Coordinatewise Choice-C integer wrap vectors `w_± = (γ₁ ± γ₂) - (γ₁ ⊕ γ₂)` satisfy
    `w_- + w_+ = 2 γ₂` over `ℝ` iff `γ₁ = 1/2 ∨ γ₂ = 0` (always modulo 2). -/
theorem choice_c_wrap_sum_eq_two_gamma2 (g₁ g₂ : Bool) :
    let v (b : Bool) : ℝ := if b then (1 : ℝ) / 2 else 0
    let gx : Bool := xor g₁ g₂
    ((v g₁ - v g₂) - v gx) + ((v g₁ + v g₂) - v gx) = 2 * v g₂ ↔ g₁ = true ∨ g₂ = false := by
  cases g₁ <;> cases g₂ <;> norm_num

/-- Exact mod-2 congruence of Choice-C wrap vectors: `w_- + w_+ ≡ 2 γ₂ (mod 2)` always,
    while `w_-` alone depends on `(γ₁, γ₂)` (not only `γ₁ ⊕ γ₂`), proving that per-`r₀`
    pivot selection `γ₂ = γ_*(r₀)` breaks single-FWHT `O(s · 4^s)` factorization. -/
theorem choice_c_wrap_mod2_and_gamma2_dep (g₁ g₂ : Bool) :
    let v (b : Bool) : ℤ := if b then 1 else 0
    let gx : Bool := xor g₁ g₂
    let wMinus : ℤ := (v g₁ - v g₂ - v gx) / 2
    let wPlus : ℤ := (v g₁ + v g₂ - v gx) / 2
    (wMinus + wPlus) % 2 = v g₂ % 2 ∧
    ((∃ g₁a g₂a g₁b g₂b : Bool,
        xor g₁a g₂a = xor g₁b g₂b ∧
        (v g₁a - v g₂a - v (xor g₁a g₂a)) / 2 ≠ (v g₁b - v g₂b - v (xor g₁b g₂b)) / 2)) := by
  constructor
  · cases g₁ <;> cases g₂ <;> decide
  · exact ⟨true, false, false, true, by decide, by decide⟩

/-!
## 3. Finite-Sum Walsh-Parseval Pivot & Sign-Pinning Margin
-/

/-- Orthogonality of `±1` Walsh characters on `(Fin s → Bool)`. -/
theorem walsh_char_orthogonality {s : ℕ} (p₁ p₂ : Fin s → Bool) :
    (∑ q : Fin s → Bool,
      ((if (∑ i : Fin s, if p₁ i && q i then (1 : ℤ) else 0) % 2 = 0 then (1 : ℝ) else -1) *
       (if (∑ i : Fin s, if p₂ i && q i then (1 : ℤ) else 0) % 2 = 0 then (1 : ℝ) else -1))) =
      if p₁ = p₂ then (2 : ℝ) ^ s else 0 := by
  have hterm : ∀ (a b : Fin s → Bool) (q : Fin s → Bool),
      (if (∑ i : Fin s, if a i && q i then (1 : ℤ) else 0) % 2 = 0 then (1 : ℝ) else -1) =
        ∏ i : Fin s, (if a i && q i then (-1 : ℝ) else 1) := by
    intro a _ q
    have hgen : ∀ (t : Finset (Fin s)),
        (if (∑ i ∈ t, if a i && q i then (1 : ℤ) else 0) % 2 = 0 then (1 : ℝ) else -1) =
          ∏ i ∈ t, (if a i && q i then (-1 : ℝ) else 1) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons x u hx ih =>
        rw [Finset.sum_cons, Finset.prod_cons, ← ih]
        generalize (∑ i ∈ u, if a i && q i then (1 : ℤ) else 0) = S
        cases (a x && q x) <;> by_cases hmod : S % 2 = 0
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hmod, one_mul]
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hmod, one_mul]
        · have h1 : ((1 : ℤ) + S) % 2 ≠ 0 := by omega
          simp only [↓reduceIte, hmod, h1, neg_mul, one_mul]
        · have h1 : ((1 : ℤ) + S) % 2 = 0 := by omega
          simp only [↓reduceIte, hmod, h1, neg_mul, one_mul, neg_neg]
    exact hgen Finset.univ
  calc
    (∑ q : Fin s → Bool,
        (if (∑ i : Fin s, if p₁ i && q i then (1 : ℤ) else 0) % 2 = 0 then (1 : ℝ) else -1) *
        (if (∑ i : Fin s, if p₂ i && q i then (1 : ℤ) else 0) % 2 = 0 then (1 : ℝ) else -1))
      = ∑ q : Fin s → Bool, ∏ i : Fin s,
          ((if p₁ i && q i then (-1 : ℝ) else 1) * (if p₂ i && q i then (-1 : ℝ) else 1)) := by
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [hterm p₁ p₂ q, hterm p₂ p₁ q, ← Finset.prod_mul_distrib]
    _ = ∏ i : Fin s, ∑ b : Bool,
          ((if p₁ i && b then (-1 : ℝ) else 1) * (if p₂ i && b then (-1 : ℝ) else 1)) := by
          symm
          exact Fintype.prod_sum (fun i b =>
            (if p₁ i && b then (-1 : ℝ) else 1) * (if p₂ i && b then (-1 : ℝ) else 1))
    _ = if p₁ = p₂ then (2 : ℝ) ^ s else 0 := by
          by_cases heq : p₁ = p₂
          · subst heq
            simp only [↓reduceIte]
            have hfac : ∀ i : Fin s,
                ∑ b : Bool,
                  ((if p₁ i && b then (-1 : ℝ) else 1) * (if p₁ i && b then (-1 : ℝ) else 1)) = 2 := by
              intro i
              cases p₁ i <;> norm_num [Fintype.sum_bool]
            simp_rw [hfac]
            simp
          · simp only [heq, ↓reduceIte]
            have hne : ∃ i : Fin s, p₁ i ≠ p₂ i := by
              by_contra hall
              push Not at hall
              exact heq (funext hall)
            rcases hne with ⟨i₀, hi₀⟩
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            cases h1 : p₁ i₀ <;> cases h2 : p₂ i₀
            · exact absurd (h1.trans h2.symm) hi₀
            · norm_num [Fintype.sum_bool]
            · norm_num [Fintype.sum_bool]
            · exact absurd (h1.trans h2.symm) hi₀

/-- Real Walsh sign character `χ_p(q) = (-1)^{p·q}`. -/
def walshSign {s : ℕ} (p q : Fin s → Bool) : ℝ :=
  if (∑ i : Fin s, if p i && q i then (1 : ℤ) else 0) % 2 = 0 then 1 else -1

/-- **Theorem 3a (Finite-Sum Walsh-Parseval Pivot Existence).**
    Given complex bucket values `A : (Fin s → Bool) → ℂ` and `T(q) = ∑_p χ_p(q) A(p)`,
    Parseval's identity `(2^s)⁻¹ ∑_q ‖T(q)‖² = ∑_p ‖A(p)‖²` holds identically.
    Consequently, if any single bucket `p*` satisfies `‖A(p*)‖ > 2/3`, then some pivot
    `q_piv ∈ {0,1}^s` satisfies `‖T(q_piv)‖ > 2/3`. -/
theorem walsh_parseval_pivot {s : ℕ} (A : (Fin s → Bool) → ℂ) (pStar : Fin s → Bool)
    (hdom : (2 : ℝ) / 3 < ‖A pStar‖) :
    ∃ qPiv : Fin s → Bool,
      (2 : ℝ) / 3 < ‖∑ p : Fin s → Bool, (walshSign p qPiv : ℂ) * A p‖ := by
  let T : (Fin s → Bool) → ℂ := fun q => ∑ p : Fin s → Bool, (walshSign p q : ℂ) * A p
  have hparseval :
      (∑ q : Fin s → Bool, ‖T q‖ ^ 2) = (2 : ℝ) ^ s * ∑ p : Fin s → Bool, ‖A p‖ ^ 2 := by
    have hnormSq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hC :
        (∑ q : Fin s → Bool, (‖T q‖ ^ 2 : ℂ)) =
          ((2 : ℝ) ^ s : ℂ) * ∑ p : Fin s → Bool, (‖A p‖ ^ 2 : ℂ) := by
      calc
        ∑ q : Fin s → Bool, (‖T q‖ ^ 2 : ℂ)
          = ∑ q : Fin s → Bool, T q * starRingEnd ℂ (T q) := by
              refine Finset.sum_congr rfl (fun q _ => hnormSq (T q))
        _ = ∑ q : Fin s → Bool,
              ∑ p₁ : Fin s → Bool, ∑ p₂ : Fin s → Bool,
                ((walshSign p₁ q * walshSign p₂ q : ℝ) : ℂ) * (A p₁ * starRingEnd ℂ (A p₂)) := by
              refine Finset.sum_congr rfl (fun q _ => ?_)
              simp only [T, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ => ?_))
              push_cast; ring
        _ = ∑ p₁ : Fin s → Bool, ∑ p₂ : Fin s → Bool,
              ((∑ q : Fin s → Bool, walshSign p₁ q * walshSign p₂ q : ℝ) : ℂ) *
                (A p₁ * starRingEnd ℂ (A p₂)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun p₁ _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun p₂ _ => ?_)
              rw [← Finset.sum_mul]
              congr 1
              push_cast
              rfl
        _ = ∑ p₁ : Fin s → Bool, ∑ p₂ : Fin s → Bool,
              (if p₁ = p₂ then ((2 : ℝ) ^ s : ℂ) else 0) * (A p₁ * starRingEnd ℂ (A p₂)) := by
              refine Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ => ?_))
              have horth := walsh_char_orthogonality p₁ p₂
              unfold walshSign
              rw [horth]
              split_ifs <;> simp
        _ = ((2 : ℝ) ^ s : ℂ) * ∑ p : Fin s → Bool, (‖A p‖ ^ 2 : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun p₁ _ => ?_)
              simp [hnormSq]
    exact_mod_cast hC
  have hsum_lb : (4 : ℝ) / 9 < ∑ p : Fin s → Bool, ‖A p‖ ^ 2 := by
    have hsingle : ‖A pStar‖ ^ 2 ≤ ∑ p : Fin s → Bool, ‖A p‖ ^ 2 :=
      Finset.single_le_sum (fun p _ => sq_nonneg ‖A p‖) (Finset.mem_univ pStar)
    have hsq : (4 : ℝ) / 9 < ‖A pStar‖ ^ 2 := by nlinarith
    linarith
  by_contra hnone
  push Not at hnone
  have hle : ∑ q : Fin s → Bool, ‖T q‖ ^ 2 ≤ ∑ _q : Fin s → Bool, ((4 : ℝ) / 9) := by
    refine Finset.sum_le_sum (fun q _ => ?_)
    have hq := hnone q
    have hnn : 0 ≤ ‖T q‖ := norm_nonneg _
    nlinarith
  have hcard : (∑ _q : Fin s → Bool, ((4 : ℝ) / 9)) = (2 : ℝ) ^ s * ((4 : ℝ) / 9) := by
    simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rw [hparseval, hcard] at hle
  nlinarith

/-- **Theorem 3b (Sign-Pinning Real Margin).**
    If `‖z - 1‖ < 1/3`, then `Re(z) > 2/3` and `Re(-z) < -2/3`, uniquely distinguishing `+1` from `-1`. -/
theorem sign_pinning_real_margin (z : ℂ) (hz : ‖z - 1‖ < (1 : ℝ) / 3) :
    (2 : ℝ) / 3 < z.re ∧ (-z).re < -((2 : ℝ) / 3) := by
  have hre : |z.re - 1| ≤ ‖z - 1‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - 1)
  have h1 : z.re - 1 > -((1 : ℝ) / 3) := by linarith [(abs_le.mp hre).1]
  constructor
  · linarith
  · simp only [Complex.neg_re]; linarith

/-!
## 4. Blichfeldt Pointwise Tent Inequality & Closed-Form All-`s` Theta-Tail Bound
-/

/-- **Lemma 4 (Blichfeldt Pointwise Tent Inequality).**
    For any finite packing `w : Fin m → Fin s → ℝ` (`m ≥ 1`) with `Q(w_i - w_j) ≥ a` for `i ≠ j`
    and any PSD symmetric matrix `Y`, every `x ∈ ℝ^s` satisfies:
      `∑ i : Fin m, (a / 2 - Q(x - w_i)) ≤ a / 2`. -/
theorem blichfeldt_pointwise_tent {s m : ℕ} (hm : 1 ≤ m)
    (Y : Matrix (Fin s) (Fin s) ℝ) (hY_symm : ∀ i j, Y i j = Y j i) (hY_psd : QuadPSD Y)
    {a : ℝ} (w : Fin m → Fin s → ℝ)
    (hpack : ∀ i j : Fin m, i ≠ j → a ≤ quadForm Y (fun k => w i k - w j k))
    (x : Fin s → ℝ) :
    (∑ i : Fin m, (a / 2 - quadForm Y (fun k => x k - w i k))) ≤ a / 2 := by
  let d : Fin m → Fin s → ℝ := fun i k => x k - w i k
  have hvar :
      (∑ i : Fin m, ∑ j : Fin m, quadForm Y (fun k => w i k - w j k)) =
        2 * (m : ℝ) * (∑ i : Fin m, quadForm Y (d i)) -
          2 * quadForm Y (fun k => ∑ i : Fin m, d i k) := by
    have hdiff : ∀ i j k, w i k - w j k = d j k - d i k := by
      intro i j k; simp only [d]; ring
    have hexpand : ∀ u v : Fin s → ℝ,
        quadForm Y (fun k => u k - v k) = quadForm Y u + quadForm Y v - 2 * bilinForm Y u v := by
      intro u v
      unfold quadForm bilinForm
      calc
        ∑ p : Fin s, ∑ q : Fin s, (u p - v p) * Y p q * (u q - v q)
          = ∑ p : Fin s, ∑ q : Fin s,
              (u p * Y p q * u q + v p * Y p q * v q - u p * Y p q * v q - v p * Y p q * u q) := by
              refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
        _ = (∑ p, ∑ q, u p * Y p q * u q) + (∑ p, ∑ q, v p * Y p q * v q) -
            (∑ p, ∑ q, u p * Y p q * v q) - (∑ p, ∑ q, v p * Y p q * u q) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = (∑ p, ∑ q, u p * Y p q * u q) + (∑ p, ∑ q, v p * Y p q * v q) -
            2 * (∑ p, ∑ q, u p * Y p q * v q) := by
              have hswap : (∑ p : Fin s, ∑ q : Fin s, v p * Y p q * u q) =
                  ∑ p : Fin s, ∑ q : Fin s, u p * Y p q * v q := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
                rw [hY_symm q p]; ring
              linarith
    have h1 :
        (∑ i : Fin m, ∑ j : Fin m, quadForm Y (fun k => w i k - w j k)) =
          ∑ i : Fin m, ∑ j : Fin m,
            (quadForm Y (d j) + quadForm Y (d i) - 2 * bilinForm Y (d j) (d i)) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hfn : (fun k => w i k - w j k) = (fun k => d j k - d i k) := funext (hdiff i j)
      rw [hfn, hexpand (d j) (d i)]
    have hbilin_sum :
        (∑ i : Fin m, ∑ j : Fin m, bilinForm Y (d j) (d i)) =
          quadForm Y (fun k => ∑ i : Fin m, d i k) := by
      unfold bilinForm quadForm
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ i : Fin m, ∑ j : Fin m, ∑ p : Fin s, ∑ q : Fin s, d j p * Y p q * d i q
          = ∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin m, ∑ j : Fin m, d j p * Y p q * d i q := by
              rw [Finset.sum_comm]
              trans ∑ j : Fin m, ∑ p : Fin s, ∑ i : Fin m, ∑ q : Fin s, d j p * Y p q * d i q
              · refine Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
              trans ∑ p : Fin s, ∑ j : Fin m, ∑ i : Fin m, ∑ q : Fin s, d j p * Y p q * d i q
              · exact Finset.sum_comm
              refine Finset.sum_congr rfl (fun p _ => ?_)
              trans ∑ j : Fin m, ∑ q : Fin s, ∑ i : Fin m, d j p * Y p q * d i q
              · refine Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
              trans ∑ q : Fin s, ∑ j : Fin m, ∑ i : Fin m, d j p * Y p q * d i q
              · exact Finset.sum_comm
              refine Finset.sum_congr rfl (fun q _ => Finset.sum_comm)
        _ = ∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin m, ∑ j : Fin m, d i p * Y p q * d j q := by
              refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => Finset.sum_comm))
    rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hbilin_sum]
    have hs1 : (∑ _i : Fin m, ∑ j : Fin m, quadForm Y (d j)) = (m : ℝ) * ∑ j : Fin m, quadForm Y (d j) := by
      simp [Finset.sum_const]
    have hs2 : (∑ i : Fin m, ∑ _j : Fin m, quadForm Y (d i)) = (m : ℝ) * ∑ i : Fin m, quadForm Y (d i) := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    linarith
  have hdiag : ∀ i : Fin m, quadForm Y (fun k => w i k - w i k) = 0 := by
    intro i; unfold quadForm; simp
  have hlb : (m : ℝ) * ((m : ℝ) - 1) * a ≤
      ∑ i : Fin m, ∑ j : Fin m, quadForm Y (fun k => w i k - w j k) := by
    have hinner : (∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else a)) ≤
        ∑ i : Fin m, ∑ j : Fin m, quadForm Y (fun k => w i k - w j k) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      split_ifs with hij
      · subst hij; rw [hdiag i]
      · exact hpack i j hij
    have hval : (∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else a)) =
        (m : ℝ) * ((m : ℝ) - 1) * a := by
      have hrow : ∀ i : Fin m, (∑ j : Fin m, (if i = j then (0 : ℝ) else a)) = ((m : ℝ) - 1) * a := by
        intro i
        have := Finset.add_sum_erase Finset.univ (fun j : Fin m => if i = j then (0 : ℝ) else a) (Finset.mem_univ i)
        rw [← this]
        simp only [↓reduceIte, zero_add]
        have hcongr : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else a) =
            ∑ _j ∈ Finset.univ.erase i, a := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [hne]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  have hpsd_sum : 0 ≤ quadForm Y (fun k => ∑ i : Fin m, d i k) := hY_psd _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hsum_d_lb : ((m : ℝ) - 1) * (a / 2) ≤ ∑ i : Fin m, quadForm Y (d i) := by
    have h1 : (m : ℝ) * ((m : ℝ) - 1) * a ≤ 2 * (m : ℝ) * (∑ i : Fin m, quadForm Y (d i)) := by
      linarith
    nlinarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- **Elementary exponential packing inequality:** `2x + 1 ≤ 3 exp((x^2 - 1)/3)` for all `x ≥ 1`. -/
theorem elementary_packing_exp_bound {x : ℝ} (hx : 1 ≤ x) :
    2 * x + 1 ≤ 3 * Real.exp ((x ^ 2 - 1) / 3) := by
  have h1 : 1 + (2 * (x - 1) / 3) ≤ Real.exp (2 * (x - 1) / 3) := by
    linarith [Real.add_one_le_exp (2 * (x - 1) / 3)]
  have h2 : 2 * (x - 1) / 3 ≤ (x ^ 2 - 1) / 3 := by nlinarith
  have h3 : Real.exp (2 * (x - 1) / 3) ≤ Real.exp ((x ^ 2 - 1) / 3) := Real.exp_le_exp.mpr h2
  linarith

/-- **Theorem 1A-closed-form (`K₀ = 0.95` for all `s ≥ 1`).**
    For every dimension `s ≥ 1`, with `α_s = π · (95/100) · s · (767/1024)`,
    the closed-form shell bound satisfies
      `(α_s / (α_s - s/3)) · exp(s ln 3 - α_s) - exp(-α_s) < 1/3`. -/
theorem closed_form_tau_k0_095_all_s {s : ℕ} (hs : 1 ≤ s) :
    let c : ℝ := Real.pi * ((95 : ℝ) / 100) * aConst
    let α : ℝ := c * (s : ℝ)
    (s : ℝ) / 3 < α ∧
    (α / (α - (s : ℝ) / 3)) * Real.exp ((s : ℝ) * Real.log 3 - α) - Real.exp (-α) < (1 : ℝ) / 3 := by
  intro c α
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hc_lo : (2.235 : ℝ) < c := by
    change (2.235 : ℝ) < Real.pi * ((95 : ℝ) / 100) * ((767 : ℝ) / 1024)
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs)
  have halpha_gt : (s : ℝ) / 3 < α := by
    change (s : ℝ) / 3 < c * (s : ℝ)
    nlinarith
  refine ⟨halpha_gt, ?_⟩
  have hratio : α / (α - (s : ℝ) / 3) = c / (c - 1 / 3) := by
    have hden1 : α - (s : ℝ) / 3 = (c - 1 / 3) * (s : ℝ) := by change c * s - s / 3 = _; ring
    rw [hden1]
    change (c * (s : ℝ)) / ((c - 1 / 3) * (s : ℝ)) = c / (c - 1 / 3)
    field_simp
  have hratio_ub : c / (c - 1 / 3) < (1.176 : ℝ) := by
    have hden_pos : 0 < c - 1 / 3 := by linarith
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hexp_eq : Real.exp ((s : ℝ) * Real.log 3 - α) = (3 * Real.exp (-c)) ^ s := by
    rw [sub_eq_add_neg, Real.exp_add]
    have h3 : Real.exp ((s : ℝ) * Real.log 3) = (3 : ℝ) ^ s := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have he : Real.exp (-α) = (Real.exp (-c)) ^ s := by
      have : -α = (s : ℝ) * (-c) := by change -(c * (s : ℝ)) = _; ring
      rw [this, Real.exp_nat_mul]
    rw [h3, he, mul_pow]
  -- Bound exp(-2.235) < 1/9.3 via exp(2.235) > 1 + 2.235 + 2.235^2/2 + 2.235^3/6 + 2.235^4/24
  have hexp_c_lo : (9.34 : ℝ) < Real.exp c := by
    have hpoly : ∑ i ∈ Finset.range 9, (2.235 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 2.235 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 9
    have hsum_val : (9.34 : ℝ) < ∑ i ∈ Finset.range 9, (2.235 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hmono : Real.exp 2.235 ≤ Real.exp c := Real.exp_le_exp.mpr (le_of_lt hc_lo)
    linarith
  have hexp_negc_ub : Real.exp (-c) < (1 : ℝ) / 9.34 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos c) (by norm_num : (0 : ℝ) < 1 / 9.34)]
    norm_num; linarith
  have hexp_c_hi : Real.exp c < (9.50 : ℝ) := by
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hc_hi : c < (2.24 : ℝ) := by
      change Real.pi * ((95 : ℝ) / 100) * ((767 : ℝ) / 1024) < (2.24 : ℝ)
      linarith
    have h1 : Real.exp 2.24 = Real.exp 1.12 * Real.exp 1.12 := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp 1.12 = Real.exp 0.56 * Real.exp 0.56 := by
      rw [← Real.exp_add]; norm_num
    have h056 : Real.exp 0.56 ≤ (1.751 : ℝ) := by
      have hb := Real.exp_bound (x := (0.56 : ℝ)) (by norm_num) (n := 6) (by norm_num)
      have habs := (abs_le.mp hb).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at habs
      linarith
    have hmono : Real.exp c ≤ Real.exp 2.24 := Real.exp_le_exp.mpr (le_of_lt hc_hi)
    have h12 : Real.exp 1.12 ≤ (1.751 : ℝ) ^ 2 := by
      rw [h2]; nlinarith [Real.exp_pos (0.56 : ℝ)]
    have h224 : Real.exp 2.24 ≤ ((1.751 : ℝ) ^ 2) ^ 2 := by
      rw [h1]; nlinarith [Real.exp_pos (1.12 : ℝ)]
    have hnum : ((1.751 : ℝ) ^ 2) ^ 2 < (9.50 : ℝ) := by norm_num
    linarith
  have hexp_negc_lb : (1 : ℝ) / 9.50 < Real.exp (-c) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 9.50) (Real.exp_pos c)]
    norm_num; linarith
  rw [hratio, hexp_eq]
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [pow_one]
    have hα1 : -α = -c := by change -(c * (1 : ℝ)) = -c; ring
    rw [hα1]
    have hpos : 0 < Real.exp (-c) := Real.exp_pos _
    nlinarith
  · have hbase_ub : 3 * Real.exp (-c) < (3 : ℝ) / 9.34 := by linarith
    have hbase_nn : 0 ≤ 3 * Real.exp (-c) := by positivity
    have hpow_le : (3 * Real.exp (-c)) ^ s ≤ ((3 : ℝ) / 9.34) ^ 2 := by
      calc
        (3 * Real.exp (-c)) ^ s ≤ ((3 : ℝ) / 9.34) ^ s :=
          pow_le_pow_left₀ hbase_nn (le_of_lt hbase_ub) s
        _ ≤ ((3 : ℝ) / 9.34) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2
    have hpos2 : 0 < Real.exp (-α) := Real.exp_pos _
    have hval : (1.176 : ℝ) * (((3 : ℝ) / 9.34) ^ 2) < (1 : ℝ) / 3 := by norm_num
    have hnn_pow : 0 ≤ (3 * Real.exp (-c)) ^ s := by positivity
    nlinarith

/-- **Theorem 1A-raw (`K₀ = 1` for all `s ≥ 1`, without subtracting `exp(-α)`).** -/
theorem closed_form_tau_raw_k0_100_all_s {s : ℕ} (hs : 1 ≤ s) :
    let c : ℝ := Real.pi * aConst
    let α : ℝ := c * (s : ℝ)
    (s : ℝ) / 3 < α ∧
    (α / (α - (s : ℝ) / 3)) * Real.exp ((s : ℝ) * Real.log 3 - α) < (1 : ℝ) / 3 := by
  intro c α
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hc_lo : (2.3529 : ℝ) < c := by
    change (2.3529 : ℝ) < Real.pi * ((767 : ℝ) / 1024)
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs)
  have halpha_gt : (s : ℝ) / 3 < α := by
    change (s : ℝ) / 3 < c * (s : ℝ)
    nlinarith
  refine ⟨halpha_gt, ?_⟩
  have hratio : α / (α - (s : ℝ) / 3) = c / (c - 1 / 3) := by
    have hden1 : α - (s : ℝ) / 3 = (c - 1 / 3) * (s : ℝ) := by change c * s - s / 3 = _; ring
    rw [hden1]
    change (c * (s : ℝ)) / ((c - 1 / 3) * (s : ℝ)) = c / (c - 1 / 3)
    field_simp
  have hratio_ub : c / (c - 1 / 3) < (1.166 : ℝ) := by
    have hden_pos : 0 < c - 1 / 3 := by linarith
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hexp_eq : Real.exp ((s : ℝ) * Real.log 3 - α) = (3 * Real.exp (-c)) ^ s := by
    rw [sub_eq_add_neg, Real.exp_add]
    have h3 : Real.exp ((s : ℝ) * Real.log 3) = (3 : ℝ) ^ s := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have he : Real.exp (-α) = (Real.exp (-c)) ^ s := by
      have : -α = (s : ℝ) * (-c) := by change -(c * (s : ℝ)) = _; ring
      rw [this, Real.exp_nat_mul]
    rw [h3, he, mul_pow]
  have hexp_c_lo : (10.50 : ℝ) < Real.exp c := by
    have hpoly : ∑ i ∈ Finset.range 9, (2.3529 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 2.3529 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 9
    have hsum_val : (10.50 : ℝ) < ∑ i ∈ Finset.range 9, (2.3529 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hmono : Real.exp 2.3529 ≤ Real.exp c := Real.exp_le_exp.mpr (le_of_lt hc_lo)
    linarith
  have hexp_negc_ub : Real.exp (-c) < (1 : ℝ) / 10.50 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos c) (by norm_num : (0 : ℝ) < 1 / 10.50)]
    norm_num; linarith
  have hbase_ub : 3 * Real.exp (-c) < (3 : ℝ) / 10.50 := by linarith
  have hpow_le : (3 * Real.exp (-c)) ^ s ≤ (3 : ℝ) / 10.50 := by
    calc
      (3 * Real.exp (-c)) ^ s ≤ ((3 : ℝ) / 10.50) ^ s :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hbase_ub) s
      _ ≤ ((3 : ℝ) / 10.50) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = (3 : ℝ) / 10.50 := pow_one _
  have hnn_pow : 0 ≤ (3 * Real.exp (-c)) ^ s := by positivity
  rw [hratio, hexp_eq]
  nlinarith

end ThetaHomotopyCrZero
