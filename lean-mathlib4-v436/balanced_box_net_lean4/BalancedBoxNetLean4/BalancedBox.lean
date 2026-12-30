import Mathlib

namespace BalancedBoxNetLean4

/-!
# Balanced-Box Symmetric-Net Vectors (Priority 6)

For `a : ℕ` and integer coordinate functions `u k : Fin a → ℤ`, we form the
two length-`2a` vectors on the disjoint halves

  `v₁ = (u, -k)`,  `v₂ = (k, u)`   in `Fin (2*a) → ℤ`.

The matching coordinate pair at `m : Fin a` is `((u m, -k m), (k m, u m))`.
We prove the exact diagonal cross-term cancellation `∑ i, v₁ i * v₂ i = 0`,
the pair-level cancellation identities, the exact squared-norm identities and
the coordinate bounds with `p_max = 2` and `D_m = 2a`.
-/

/-- Index of the first-half coordinate `m` (value `m`) in `Fin (2*a)`. -/
def firstIdx {a : ℕ} (m : Fin a) : Fin (2 * a) :=
  ⟨m.val, by omega⟩

/-- Index of the second-half coordinate paired with `m` (value `a + m`). -/
def secondIdx {a : ℕ} (m : Fin a) : Fin (2 * a) :=
  ⟨a + m.val, by omega⟩

/-- `v₁ = (u, -k)` on the two disjoint halves of `Fin (2*a)`. -/
def v1 {a : ℕ} (u k : Fin a → ℤ) : Fin (2 * a) → ℤ :=
  fun i => if h : i.val < a then u ⟨i.val, h⟩ else -k ⟨i.val - a, by omega⟩

/-- `v₂ = (k, u)` on the two disjoint halves of `Fin (2*a)`. -/
def v2 {a : ℕ} (u k : Fin a → ℤ) : Fin (2 * a) → ℤ :=
  fun i => if h : i.val < a then k ⟨i.val, h⟩ else u ⟨i.val - a, by omega⟩

/-- `s = 2a` is the number of columns of the symmetric net. -/
def sCols (a : ℕ) : ℤ := 2 * (a : ℤ)

/-- Diagonal multiplicity `D_m = 2a = s`. -/
def Dm (a : ℕ) : ℤ := 2 * (a : ℤ)

/-- Cross-letter maximum `p_max = 2`. -/
def pMax : ℤ := 2

lemma Dm_eq_sCols (a : ℕ) : Dm a = sCols a := rfl

lemma pMax_eq_two : pMax = 2 := rfl

@[simp] lemma v1_first {a : ℕ} (u k : Fin a → ℤ) (m : Fin a) :
    v1 u k (firstIdx m) = u m := by
  unfold v1 firstIdx
  simp [m.isLt]

@[simp] lemma v1_second {a : ℕ} (u k : Fin a → ℤ) (m : Fin a) :
    v1 u k (secondIdx m) = -k m := by
  unfold v1 secondIdx
  have hnot : ¬ a + m.val < a := by omega
  simp [hnot]

@[simp] lemma v2_first {a : ℕ} (u k : Fin a → ℤ) (m : Fin a) :
    v2 u k (firstIdx m) = k m := by
  unfold v2 firstIdx
  simp [m.isLt]

@[simp] lemma v2_second {a : ℕ} (u k : Fin a → ℤ) (m : Fin a) :
    v2 u k (secondIdx m) = u m := by
  unfold v2 secondIdx
  have hnot : ¬ a + m.val < a := by omega
  simp [hnot]

/-- Split a sum over `Fin (2*a)` into the two halves `Fin a`. -/
lemma sum_fin_two_mul {a : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (2 * a) → M) :
    (∑ i : Fin (2 * a), f i) =
      (∑ m : Fin a, f (firstIdx m)) + (∑ m : Fin a, f (secondIdx m)) := by
  let e : Fin (a + a) ≃ Fin (2 * a) := finCongr (by omega : a + a = 2 * a)
  calc
    (∑ i : Fin (2 * a), f i)
        = ∑ i : Fin (a + a), f (e i) := by
            symm
            exact Fintype.sum_equiv e (fun i => f (e i)) f (fun i => rfl)
    _ = (∑ i : Fin a, f (e (Fin.castAdd a i))) +
          (∑ i : Fin a, f (e (Fin.natAdd a i))) :=
            Fin.sum_univ_add (fun i : Fin (a + a) => f (e i))
    _ = (∑ m : Fin a, f (firstIdx m)) + (∑ m : Fin a, f (secondIdx m)) := rfl

/-- Exact diagonal cross-term cancellation: `v₁ · v₂ = 0` identically. -/
lemma dot_v1_v2_eq_zero {a : ℕ} (u k : Fin a → ℤ) :
    (∑ i : Fin (2 * a), v1 u k i * v2 u k i) = 0 := by
  rw [sum_fin_two_mul]
  simp only [v1_first, v1_second, v2_first, v2_second]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun m _ => by ring)

/-- Pair-level diagonal cancellation for each matched pair `(m, a+m)`. -/
lemma pair_diag_cross_cancel {a : ℕ} (u k : Fin a → ℤ) (m : Fin a) :
    v1 u k (firstIdx m) * v2 u k (firstIdx m) +
      v1 u k (secondIdx m) * v2 u k (secondIdx m) = 0 := by
  simp only [v1_first, v1_second, v2_first, v2_second]
  ring

/-- Pair-level skew cancellation: `u*(-k) + k*u = 0` for each matched pair. -/
lemma pair_skew_cancel {a : ℕ} (u k : Fin a → ℤ) (m : Fin a) :
    v1 u k (firstIdx m) * v1 u k (secondIdx m) +
      v2 u k (firstIdx m) * v2 u k (secondIdx m) = 0 := by
  simp only [v1_first, v1_second, v2_first, v2_second]
  ring

/-- Squared norm of `v₁ = (u, -k)`. -/
lemma sum_v1_sq {a : ℕ} (u k : Fin a → ℤ) :
    (∑ i : Fin (2 * a), v1 u k i ^ 2) =
      ∑ m : Fin a, (u m ^ 2 + k m ^ 2) := by
  rw [sum_fin_two_mul]
  simp only [v1_first, v1_second]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Squared norm of `v₂ = (k, u)`. -/
lemma sum_v2_sq {a : ℕ} (u k : Fin a → ℤ) :
    (∑ i : Fin (2 * a), v2 u k i ^ 2) =
      ∑ m : Fin a, (k m ^ 2 + u m ^ 2) := by
  rw [sum_fin_two_mul]
  simp only [v2_first, v2_second]
  rw [← Finset.sum_add_distrib]

/-- Sum of both squared norms: `||v₁||² + ||v₂||² = 2 ∑_m (u_m² + k_m²)`. -/
lemma sum_v1_sq_add_v2_sq {a : ℕ} (u k : Fin a → ℤ) :
    (∑ i : Fin (2 * a), v1 u k i ^ 2) + (∑ i : Fin (2 * a), v2 u k i ^ 2) =
      2 * ∑ m : Fin a, (u m ^ 2 + k m ^ 2) := by
  rw [sum_v1_sq, sum_v2_sq]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Componentwise `x² ≤ M_b²` from `|x| ≤ M_b` with `0 ≤ M_b`. -/
lemma sq_le_sq_of_abs_le {M_b x : ℤ} (hM : 0 ≤ M_b) (hx : |x| ≤ M_b) :
    x ^ 2 ≤ M_b ^ 2 := by
  have h1 : |x| ^ 2 ≤ M_b ^ 2 := by
    exact (sq_le_sq).mpr (by simpa [abs_of_nonneg hM] using hx)
  simpa [sq_abs] using h1

/-- Sum of squared norms bounded by `4 a M_b² = 2 s M_b²`. -/
lemma sum_v1_sq_add_v2_sq_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hM : 0 ≤ M_b)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    (∑ i : Fin (2 * a), v1 u k i ^ 2) + (∑ i : Fin (2 * a), v2 u k i ^ 2) ≤
      4 * (a : ℤ) * M_b ^ 2 := by
  rw [sum_v1_sq_add_v2_sq]
  have hcoord : ∀ m : Fin a, (u m ^ 2 + k m ^ 2) ≤ 2 * M_b ^ 2 := by
    intro m
    have hu2 := sq_le_sq_of_abs_le hM (hu m)
    have hk2 := sq_le_sq_of_abs_le hM (hk m)
    linarith
  have hsum : (∑ m : Fin a, (u m ^ 2 + k m ^ 2)) ≤ ∑ _m : Fin a, (2 * M_b ^ 2) :=
    Finset.sum_le_sum (fun m _ => hcoord m)
  have hconst : (∑ _m : Fin a, (2 * M_b ^ 2)) = (a : ℤ) * (2 * M_b ^ 2) := by
    simp [Finset.sum_const]
  have hbound : (∑ m : Fin a, (u m ^ 2 + k m ^ 2)) ≤ 2 * (a : ℤ) * M_b ^ 2 := by
    linarith
  linarith

/-- Every coordinate of `v₁` satisfies `|v₁ i| ≤ M_b`. -/
lemma abs_v1_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    ∀ i : Fin (2 * a), |v1 u k i| ≤ M_b := by
  intro i
  unfold v1
  split_ifs with h
  · exact hu ⟨i.val, h⟩
  · simpa [abs_neg] using hk ⟨i.val - a, by omega⟩

/-- Every coordinate of `v₂` satisfies `|v₂ i| ≤ M_b`. -/
lemma abs_v2_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    ∀ i : Fin (2 * a), |v2 u k i| ≤ M_b := by
  intro i
  unfold v2
  split_ifs with h
  · exact hk ⟨i.val, h⟩
  · exact hu ⟨i.val - a, by omega⟩

/-- Cross-letter column bound `p_max = 2`: `|v₁ i| + |v₂ i| ≤ 2 M_b` per column. -/
lemma col_pmax_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    ∀ i : Fin (2 * a), |v1 u k i| + |v2 u k i| ≤ 2 * M_b := by
  intro i
  unfold v1 v2
  split_ifs with h
  · have hu' := hu ⟨i.val, h⟩
    have hk' := hk ⟨i.val, h⟩
    linarith
  · have hu' := hu ⟨i.val - a, by omega⟩
    have hk' := hk ⟨i.val - a, by omega⟩
    simp only [abs_neg]
    linarith

/-- Cross-letter bound stated with the named constant `p_max = 2`. -/
lemma col_pmax_le_pMax {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    ∀ i : Fin (2 * a), |v1 u k i| + |v2 u k i| ≤ pMax * M_b := by
  simpa [pMax] using col_pmax_le u k hu hk

/-- Exact `ℓ₁` norm of `v₁`: `∑ |v₁ i| = ∑_m (|u_m| + |k_m|)`. -/
lemma sum_abs_v1 {a : ℕ} (u k : Fin a → ℤ) :
    (∑ i : Fin (2 * a), |v1 u k i|) = ∑ m : Fin a, (|u m| + |k m|) := by
  rw [sum_fin_two_mul]
  simp only [v1_first, v1_second, abs_neg]
  rw [← Finset.sum_add_distrib]

/-- Exact `ℓ₁` norm of `v₂`: `∑ |v₂ i| = ∑_m (|k_m| + |u_m|)`. -/
lemma sum_abs_v2 {a : ℕ} (u k : Fin a → ℤ) :
    (∑ i : Fin (2 * a), |v2 u k i|) = ∑ m : Fin a, (|k m| + |u m|) := by
  rw [sum_fin_two_mul]
  simp only [v2_first, v2_second]
  rw [← Finset.sum_add_distrib]

/-- The two vectors have identical `ℓ₁` norm. -/
lemma sum_abs_v1_eq_sum_abs_v2 {a : ℕ} (u k : Fin a → ℤ) :
    (∑ i : Fin (2 * a), |v1 u k i|) = ∑ i : Fin (2 * a), |v2 u k i| := by
  rw [sum_abs_v1, sum_abs_v2]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Exact column-sum identity: `∑_i (|v₁ i| + |v₂ i|) = 2 ∑_m (|u_m| + |k_m|)`. -/
lemma sum_col_abs {a : ℕ} (u k : Fin a → ℤ) :
    (∑ i : Fin (2 * a), (|v1 u k i| + |v2 u k i|)) =
      2 * ∑ m : Fin a, (|u m| + |k m|) := by
  rw [Finset.sum_add_distrib, sum_abs_v1, sum_abs_v2]
  have h : (∑ m : Fin a, (|k m| + |u m|)) = ∑ m : Fin a, (|u m| + |k m|) := by
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [h]
  ring

/-- Cross-letter `p_max = 2` total bound: `∑_i (|v₁ i| + |v₂ i|) ≤ 4 a M_b`. -/
lemma sum_col_abs_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    (∑ i : Fin (2 * a), (|v1 u k i| + |v2 u k i|)) ≤ 4 * (a : ℤ) * M_b := by
  rw [sum_col_abs]
  have h1 : (∑ m : Fin a, (|u m| + |k m|)) ≤ ∑ _m : Fin a, (2 * M_b) := by
    apply Finset.sum_le_sum
    intro m _
    have hu' := hu m
    have hk' := hk m
    linarith
  have h2 : (∑ _m : Fin a, (2 * M_b)) = (a : ℤ) * (2 * M_b) := by
    simp [Finset.sum_const]
  have h3 : (∑ m : Fin a, (|u m| + |k m|)) ≤ 2 * (a : ℤ) * M_b := by
    linarith
  linarith

end BalancedBoxNetLean4
