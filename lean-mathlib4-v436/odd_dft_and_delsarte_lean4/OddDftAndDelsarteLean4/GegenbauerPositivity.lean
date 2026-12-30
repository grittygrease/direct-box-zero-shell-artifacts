import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace OddDftAndDelsarteLean4

open Polynomial

open scoped BigOperators

noncomputable section

/-! ### Normalized Gegenbauer polynomials -/

/-- Normalized Gegenbauer polynomials on the sphere of dimension `s`.
They satisfy `P_0 = 1`, `P_1 = X`, and
`(k + s - 2) P_{k+1} = (2k + s - 2) X P_k - k P_{k-1}`. -/
def gegenbauerPoly (s : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 =>
      Polynomial.C (((n : ℝ) + s - 1)⁻¹) *
        (Polynomial.C ((2 * (n : ℝ) + s : ℝ)) * Polynomial.X * gegenbauerPoly s (n + 1)
          - Polynomial.C ((n + 1 : ℕ) : ℝ) * gegenbauerPoly s n)

@[simp] lemma gegenbauerPoly_zero (s : ℕ) : gegenbauerPoly s 0 = 1 := rfl

@[simp] lemma gegenbauerPoly_one (s : ℕ) : gegenbauerPoly s 1 = Polynomial.X := rfl

lemma gegenbauerPoly_succ_succ (s n : ℕ) :
    gegenbauerPoly s (n + 2) =
      Polynomial.C (((n : ℝ) + s - 1)⁻¹) *
        (Polynomial.C ((2 * (n : ℝ) + s : ℝ)) * Polynomial.X * gegenbauerPoly s (n + 1)
          - Polynomial.C ((n + 1 : ℕ) : ℝ) * gegenbauerPoly s n) := rfl

/-- The three-term recurrence in its standard form. -/
lemma gegenbauerPoly_recur {s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    Polynomial.C ((k : ℝ) + s - 2) * gegenbauerPoly s (k + 1) =
      Polynomial.C (2 * (k : ℝ) + s - 2) * Polynomial.X * gegenbauerPoly s k
        - Polynomial.C (k : ℝ) * gegenbauerPoly s (k - 1) := by
  have hsreal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  cases k with
  | zero =>
      simp
  | succ n =>
      have hn : ((n : ℝ) + s - 1) ≠ 0 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      rw [show n + 1 + 1 = n + 2 by omega, show n + 1 - 1 = n by omega]
      rw [gegenbauerPoly_succ_succ s n]
      have hA : (((n + 1 : ℕ) : ℝ) + s - 2) = (n : ℝ) + s - 1 := by push_cast; ring
      rw [hA, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hn, Polynomial.C_1, one_mul]
      have h2 : 2 * ((n + 1 : ℕ) : ℝ) + s - 2 = 2 * (n : ℝ) + s := by push_cast; ring
      rw [h2]

/-- Indexed form of the three-term recurrence. -/
lemma gegenbauerPoly_recur' {s : ℕ} (hs : 2 ≤ s) (n : ℕ) :
    Polynomial.C ((n : ℝ) + (s : ℝ) - 1) * gegenbauerPoly s (n + 2) =
      Polynomial.C (2 * (n : ℝ) + (s : ℝ)) * Polynomial.X * gegenbauerPoly s (n + 1)
        - Polynomial.C ((n + 1 : ℕ) : ℝ) * gegenbauerPoly s n := by
  have h := gegenbauerPoly_recur hs (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 - 1 = n by omega] at h
  have h1 : ((n + 1 : ℕ) : ℝ) + (s : ℝ) - 2 = (n : ℝ) + (s : ℝ) - 1 := by push_cast; ring
  have h2 : 2 * ((n + 1 : ℕ) : ℝ) + (s : ℝ) - 2 = 2 * (n : ℝ) + (s : ℝ) := by push_cast; ring
  rwa [h1, h2] at h

lemma gegenbauerPoly_eval_one {s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    (gegenbauerPoly s k).eval 1 = 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have hsreal : (2 : ℝ) ≤ s := by exact_mod_cast hs
      have hn : ((n : ℝ) + s - 1) ≠ 0 := by nlinarith
      rw [gegenbauerPoly_succ_succ]
      simp only [eval_mul, eval_C, eval_sub, eval_X]
      rw [ih n (by omega), ih (n + 1) (by omega)]
      field_simp [hn]
      push_cast
      ring

/-! ### Multi-indices and the Fischer inner product -/

/-- Squared Euclidean norm on `Fin s → ℝ`. -/
def normSq {s : ℕ} (x : Fin s → ℝ) : ℝ := ∑ i : Fin s, (x i) ^ 2

/-- Multi-indices of total degree `m` in `Fin s → ℕ`. -/
def multiIdxFinset (s m : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s => Finset.range (m + 1)).filter (fun α => ∑ i : Fin s, α i = m)

/-- Factorial weight of a multi-index. -/
def multiIdxWeight (s : ℕ) (α : Fin s → ℕ) : ℝ :=
  ∏ i : Fin s, ((α i).factorial : ℝ)

/-- Fischer inner product on homogeneous functions of degree `m`. -/
def fischerInner (s m : ℕ) (P Q : (Fin s → ℕ) → ℝ) : ℝ :=
  ∑ α ∈ multiIdxFinset s m, multiIdxWeight s α * P α * Q α

/-- Coefficient function of `exp (∑ i, x_i y_i)`: `y^α / α!`. -/
def K (s : ℕ) (y : Fin s → ℝ) : (Fin s → ℕ) → ℝ :=
  fun α => (∏ i : Fin s, (y i) ^ (α i)) / multiIdxWeight s α

/-- Multiplication by `∑ x_i^2` on coefficient functions. -/
def mulR2 {s : ℕ} (P : (Fin s → ℕ) → ℝ) : (Fin s → ℕ) → ℝ :=
  fun β => ∑ i : Fin s, if 2 ≤ β i then P (Function.update β i (β i - 2)) else 0

/-- Coordinate Laplacian on coefficient functions. -/
def laplacian {s : ℕ} (Q : (Fin s → ℕ) → ℝ) : (Fin s → ℕ) → ℝ :=
  fun α => ∑ i : Fin s, (((α i + 2) * (α i + 1) : ℕ) : ℝ) * Q (Function.update α i (α i + 2))

/-- Diagonal weight `(α_i + 2)(α_i + 1)` in the Laplacian. -/
def lapWeight {s : ℕ} (α : Fin s → ℕ) (i : Fin s) : ℝ :=
  (((α i + 2) * (α i + 1) : ℕ) : ℝ)

/-- Evaluation of a homogeneous coefficient function at `x`. -/
def evalPoly (s m : ℕ) (P : (Fin s → ℕ) → ℝ) (x : Fin s → ℝ) : ℝ :=
  ∑ α ∈ multiIdxFinset s m, P α * ∏ i : Fin s, (x i) ^ (α i)

/-- Coefficients `b_j` in the zonal polynomial construction. -/
def zonalCoef (s m : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      - zonalCoef s m j /
        (2 * ((j + 1 : ℕ) : ℝ) *
          (2 * (m : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) + (s : ℝ) - 2))

/-- Zonal polynomial coefficient function. -/
def Z (s m : ℕ) (y : Fin s → ℝ) : (Fin s → ℕ) → ℝ :=
  fun α => ∑ j ∈ Finset.range (m / 2 + 1),
    zonalCoef s m j * (normSq y) ^ j * (mulR2^[j] (K s y)) α

/-- Quotient used to show `Z s m y - K s y` lies in the image of `mulR2`. -/
def W (s m : ℕ) (y : Fin s → ℝ) : (Fin s → ℕ) → ℝ :=
  fun β => ∑ j ∈ Finset.range (m / 2),
    zonalCoef s m (j + 1) * (normSq y) ^ (j + 1) * (mulR2^[j] (K s y)) β

/-- The polynomial `Q_m(t) = ∑_j (b_{m,j}/(m-2j)!) t^{m-2j}`. -/
def Qpoly (s m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (m / 2 + 1),
    Polynomial.C (zonalCoef s m j / ((m - 2 * j).factorial : ℝ)) * Polynomial.X ^ (m - 2 * j)

/-- Evaluation of `Qpoly`. -/
def Q (s m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m / 2 + 1),
    (zonalCoef s m j / ((m - 2 * j).factorial : ℝ)) * t ^ (m - 2 * j)

/-- Product `∏_{q=0}^{M-2} (2q + s)`, empty for `M = 0, 1`. -/
def prodA (s M : ℕ) : ℝ :=
  ∏ q ∈ Finset.range (M - 1), (2 * (q : ℝ) + (s : ℝ))

/-- Product `∏_{q=0}^{M-2} (q + s - 1)`, empty for `M = 0, 1`. -/
def prodD (s M : ℕ) : ℝ :=
  ∏ q ∈ Finset.range (M - 1), ((q : ℝ) + (s : ℝ) - 1)

/-- Scaling coefficients `α_m` such that `Q_m = α_m * gegenbauerPoly s m`. -/
def alpha (s : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
      (((k : ℝ) + (s : ℝ) - 1) /
        (((k + 2 : ℕ) : ℝ) * (2 * (k : ℝ) + (s : ℝ)))) * alpha s (k + 1)

/-- Explicit coefficients of `X^(m - 2r)` in the normalized Gegenbauer polynomials. -/
def dcoef (s m r : ℕ) : ℝ :=
  if 2 * r ≤ m then
    ((-1 : ℝ) ^ r * (m.factorial : ℝ) /
        (((2 : ℝ) ^ r) * (r.factorial : ℝ) * ((m - 2 * r).factorial : ℝ))) *
      (prodA s (m - r) / prodD s m)
  else 0

/-- Polynomial with coefficients `dcoef s m r` at `X^(m - 2r)`. -/
def Pform (s m : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (m / 2 + 1), Polynomial.C (dcoef s m r) * Polynomial.X ^ (m - 2 * r)

/-! ### Basic algebraic lemmas -/

lemma mem_multiIdxFinset {s m : ℕ} {α : Fin s → ℕ} :
    α ∈ multiIdxFinset s m ↔ ∑ i : Fin s, α i = m := by
  rw [multiIdxFinset, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨_, hsum⟩
    exact hsum
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    rw [Finset.mem_range]
    have hle : α i ≤ ∑ j : Fin s, α j := by
      exact Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

lemma multiIdxFinset_eq_piAntidiag (s m : ℕ) :
    multiIdxFinset s m = Finset.piAntidiag (Finset.univ : Finset (Fin s)) m := by
  ext α
  rw [mem_multiIdxFinset, Finset.mem_piAntidiag]
  simp

lemma multiIdxWeight_pos (s : ℕ) (α : Fin s → ℕ) : 0 < multiIdxWeight s α := by
  unfold multiIdxWeight
  exact Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _))

lemma fischerInner_comm (s m : ℕ) (P Q : (Fin s → ℕ) → ℝ) :
    fischerInner s m P Q = fischerInner s m Q P := by
  unfold fischerInner
  refine Finset.sum_congr rfl ?_
  intro α _
  ring

lemma fischerInner_add_left (s m : ℕ) (P₁ P₂ Q : (Fin s → ℕ) → ℝ) :
    fischerInner s m (fun α => P₁ α + P₂ α) Q =
      fischerInner s m P₁ Q + fischerInner s m P₂ Q := by
  unfold fischerInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro α _
  ring

lemma fischerInner_const_mul_left (s m : ℕ) (c : ℝ) (P Q : (Fin s → ℕ) → ℝ) :
    fischerInner s m (fun α => c * P α) Q = c * fischerInner s m P Q := by
  unfold fischerInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro α _
  ring

lemma fischerInner_sum_left {s m : ℕ} {ι : Type*} (t : Finset ι)
    (P : ι → (Fin s → ℕ) → ℝ) (Q : (Fin s → ℕ) → ℝ) :
    fischerInner s m (fun α => ∑ i ∈ t, P i α) Q =
      ∑ i ∈ t, fischerInner s m (P i) Q := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold fischerInner
      refine Finset.sum_eq_zero ?_
      intro α _
      ring
  | insert a t ha ih =>
      have hfun : (fun α => ∑ i ∈ insert a t, P i α) = fun α => P a α + ∑ i ∈ t, P i α := by
        funext α
        rw [Finset.sum_insert ha]
      rw [hfun, fischerInner_add_left, ih, Finset.sum_insert ha]

lemma fischerInner_self_nonneg (s m : ℕ) (P : (Fin s → ℕ) → ℝ) :
    0 ≤ fischerInner s m P P := by
  unfold fischerInner
  refine Finset.sum_nonneg ?_
  intro α _
  have hw : 0 ≤ multiIdxWeight s α := le_of_lt (multiIdxWeight_pos s α)
  have hsq : multiIdxWeight s α * P α * P α = multiIdxWeight s α * (P α) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg hw (sq_nonneg _)

lemma sum_update_add_two {s : ℕ} (α : Fin s → ℕ) (i : Fin s) :
    ∑ j : Fin s, Function.update α i (α i + 2) j = (∑ j : Fin s, α j) + 2 := by
  classical
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
  rw [Finset.sdiff_singleton_eq_erase]
  rw [← hsplit]
  omega

lemma sum_update_sub_two {s : ℕ} (β : Fin s → ℕ) (i : Fin s) (hi : 2 ≤ β i) :
    ∑ j : Fin s, Function.update β i (β i - 2) j = (∑ j : Fin s, β j) - 2 := by
  classical
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  have hsplit := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
  rw [Finset.sdiff_singleton_eq_erase]
  rw [← hsplit]
  omega

lemma update_add_sub_cancel {s : ℕ} (α : Fin s → ℕ) (i : Fin s) :
    Function.update (Function.update α i (α i + 2)) i
      ((Function.update α i (α i + 2)) i - 2) = α := by
  classical
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

lemma update_sub_add_cancel {s : ℕ} (β : Fin s → ℕ) (i : Fin s) (hi : 2 ≤ β i) :
    Function.update (Function.update β i (β i - 2)) i
      ((Function.update β i (β i - 2)) i + 2) = β := by
  classical
  funext j
  by_cases hj : j = i
  · subst hj
    simp [Nat.sub_add_cancel hi]
  · simp [Function.update_of_ne hj]

lemma multiIdxWeight_update_add_two (s : ℕ) (α : Fin s → ℕ) (i : Fin s) :
    multiIdxWeight s (Function.update α i (α i + 2)) =
      multiIdxWeight s α * (((α i + 2) * (α i + 1) : ℕ) : ℝ) := by
  classical
  unfold multiIdxWeight
  have hfun : (fun j : Fin s => ((Function.update α i (α i + 2) j).factorial : ℝ))
      = Function.update (fun j : Fin s => ((α j).factorial : ℝ)) i
          (((α i + 2).factorial : ℕ) : ℝ) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  have hfact_nat : (α i + 2).factorial = (α i + 2) * (α i + 1) * (α i).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfact_cast : (((α i + 2).factorial : ℕ) : ℝ)
      = (((α i + 2) * (α i + 1) : ℕ) : ℝ) * ((α i).factorial : ℝ) := by
    rw [hfact_nat]
    push_cast
    ring
  rw [hfact_cast]
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin s => ((α j).factorial : ℝ))
    (Finset.mem_univ i)]
  ring

lemma mulR2_add {s : ℕ} (P Q : (Fin s → ℕ) → ℝ) (β : Fin s → ℕ) :
    mulR2 (fun α => P α + Q α) β = mulR2 P β + mulR2 Q β := by
  unfold mulR2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : 2 ≤ β i
  · simp [h]
  · simp [h]

lemma mulR2_const_mul {s : ℕ} (c : ℝ) (P : (Fin s → ℕ) → ℝ) (β : Fin s → ℕ) :
    mulR2 (fun α => c * P α) β = c * mulR2 P β := by
  unfold mulR2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : 2 ≤ β i
  · simp [h]
  · simp [h]

lemma mulR2_sum {s : ℕ} {ι : Type*} (t : Finset ι)
    (P : ι → (Fin s → ℕ) → ℝ) (β : Fin s → ℕ) :
    mulR2 (fun α => ∑ j ∈ t, P j α) β = ∑ j ∈ t, mulR2 (P j) β := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold mulR2
      refine Finset.sum_eq_zero ?_
      intro i _
      split_ifs <;> simp
  | insert a t ha ih =>
      have hfun : (fun α => ∑ j ∈ insert a t, P j α) = fun α => P a α + ∑ j ∈ t, P j α := by
        funext α
        rw [Finset.sum_insert ha]
      rw [hfun, mulR2_add, ih, Finset.sum_insert ha]

lemma mulR2_iter_const_mul {s : ℕ} (j : ℕ) (c : ℝ) (P : (Fin s → ℕ) → ℝ) :
    mulR2^[j] (fun α => c * P α) = fun α => c * mulR2^[j] P α := by
  induction j with
  | zero => simp
  | succ j ih =>
      funext β
      rw [Function.iterate_succ_apply' (mulR2) j (fun α => c * P α), ih]
      rw [mulR2_const_mul]
      rw [← Function.iterate_succ_apply' (mulR2) j P]

lemma laplacian_add {s : ℕ} (P Q : (Fin s → ℕ) → ℝ) (α : Fin s → ℕ) :
    laplacian (fun β => P β + Q β) α = laplacian P α + laplacian Q α := by
  unfold laplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma laplacian_const_mul {s : ℕ} (c : ℝ) (P : (Fin s → ℕ) → ℝ) (α : Fin s → ℕ) :
    laplacian (fun β => c * P β) α = c * laplacian P α := by
  unfold laplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma laplacian_sum {s : ℕ} {ι : Type*} (t : Finset ι)
    (P : ι → (Fin s → ℕ) → ℝ) (α : Fin s → ℕ) :
    laplacian (fun β => ∑ j ∈ t, P j β) α = ∑ j ∈ t, laplacian (P j) α := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold laplacian
      refine Finset.sum_eq_zero ?_
      intro i _
      ring
  | insert a t ha ih =>
      have hfun : (fun β => ∑ j ∈ insert a t, P j β) = fun β => P a β + ∑ j ∈ t, P j β := by
        funext β
        rw [Finset.sum_insert ha]
      rw [hfun, laplacian_add, ih, Finset.sum_insert ha]

/-! ### Fischer inner product against `K` and evaluation identities -/

lemma fischerInner_K (s m : ℕ) (x : Fin s → ℝ) (P : (Fin s → ℕ) → ℝ) :
    fischerInner s m (K s x) P = evalPoly s m P x := by
  unfold fischerInner evalPoly K
  refine Finset.sum_congr rfl ?_
  intro α _
  have hw : multiIdxWeight s α ≠ 0 := ne_of_gt (multiIdxWeight_pos s α)
  calc
    multiIdxWeight s α * ((∏ i : Fin s, (x i) ^ (α i)) / multiIdxWeight s α) * P α
        = (multiIdxWeight s α * (multiIdxWeight s α)⁻¹) *
            ((∏ i : Fin s, (x i) ^ (α i)) * P α) := by
          rw [div_eq_mul_inv]
          ring
    _ = (∏ i : Fin s, (x i) ^ (α i)) * P α := by rw [mul_inv_cancel₀ hw, one_mul]
    _ = P α * ∏ i : Fin s, (x i) ^ (α i) := by ring

lemma evalPoly_mulR2 (s m : ℕ) (P : (Fin s → ℕ) → ℝ) (x : Fin s → ℝ) :
    evalPoly s (m + 2) (mulR2 P) x = normSq x * evalPoly s m P x := by
  classical
  unfold evalPoly normSq mulR2
  have hleft : (∑ β ∈ multiIdxFinset s (m + 2),
        (∑ i : Fin s, if 2 ≤ β i then P (Function.update β i (β i - 2)) else 0) *
          ∏ j : Fin s, (x j) ^ (β j))
      = ∑ i : Fin s, ∑ β ∈ multiIdxFinset s (m + 2),
          (if 2 ≤ β i then P (Function.update β i (β i - 2)) else 0) *
            ∏ j : Fin s, (x j) ^ (β j) := by
    calc
      ∑ β ∈ multiIdxFinset s (m + 2),
          (∑ i : Fin s, if 2 ≤ β i then P (Function.update β i (β i - 2)) else 0) *
            ∏ j : Fin s, (x j) ^ (β j)
          = ∑ β ∈ multiIdxFinset s (m + 2), ∑ i : Fin s,
              (if 2 ≤ β i then P (Function.update β i (β i - 2)) else 0) *
                ∏ j : Fin s, (x j) ^ (β j) := by
              refine Finset.sum_congr rfl ?_
              intro β _
              rw [Finset.sum_mul]
      _ = ∑ i : Fin s, ∑ β ∈ multiIdxFinset s (m + 2),
              (if 2 ≤ β i then P (Function.update β i (β i - 2)) else 0) *
                ∏ j : Fin s, (x j) ^ (β j) := by
              rw [Finset.sum_comm]
  rw [hleft]
  have hrow : ∀ i : Fin s,
      (∑ β ∈ multiIdxFinset s (m + 2),
        (if 2 ≤ β i then P (Function.update β i (β i - 2)) else 0) *
          ∏ j : Fin s, (x j) ^ (β j))
      = (x i) ^ 2 * ∑ α ∈ multiIdxFinset s m, P α * ∏ j : Fin s, (x j) ^ (α j) := by
    intro i
    have h1 : (∑ β ∈ multiIdxFinset s (m + 2),
        (if 2 ≤ β i then P (Function.update β i (β i - 2)) else 0) *
          ∏ j : Fin s, (x j) ^ (β j))
        = ∑ β ∈ (multiIdxFinset s (m + 2)).filter (fun β => 2 ≤ β i),
            P (Function.update β i (β i - 2)) * ∏ j : Fin s, (x j) ^ (β j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro β _
      by_cases h2 : 2 ≤ β i
      · simp only [ite_eq_left h2]
      · simp only [ite_eq_right h2, zero_mul]
    rw [h1]
    have hbij : (∑ α ∈ multiIdxFinset s m,
          (x i) ^ 2 * (P α * ∏ j : Fin s, (x j) ^ (α j)))
        = ∑ β ∈ (multiIdxFinset s (m + 2)).filter (fun β => 2 ≤ β i),
            P (Function.update β i (β i - 2)) * ∏ j : Fin s, (x j) ^ (β j) := by
      refine Finset.sum_nbij'
        (fun α : Fin s → ℕ => Function.update α i (α i + 2))
        (fun β : Fin s → ℕ => Function.update β i (β i - 2)) ?_ ?_ ?_ ?_ ?_
      · intro α hα
        rw [Finset.mem_filter]
        refine ⟨mem_multiIdxFinset.mpr ?_, ?_⟩
        · rw [sum_update_add_two α i, mem_multiIdxFinset.mp hα]
        · simp
      · intro β hβ
        rw [Finset.mem_filter] at hβ
        refine mem_multiIdxFinset.mpr ?_
        rw [sum_update_sub_two β i hβ.2, mem_multiIdxFinset.mp hβ.1]
        omega
      · intro α _
        exact update_add_sub_cancel α i
      · intro β hβ
        exact update_sub_add_cancel β i (Finset.mem_filter.mp hβ).2
      · intro α _
        have hprod : ∏ j : Fin s, (x j) ^ (Function.update α i (α i + 2) j)
            = (x i) ^ 2 * ∏ j : Fin s, (x j) ^ (α j) := by
          classical
          have hfun : (fun j : Fin s => (x j) ^ (Function.update α i (α i + 2) j))
              = Function.update (fun j : Fin s => (x j) ^ (α j)) i ((x i) ^ (α i + 2)) := by
            funext j
            by_cases hj : j = i
            · subst hj
              simp
            · simp [Function.update_of_ne hj]
          rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
          rw [show (x i) ^ (α i + 2) = (x i) ^ (α i) * (x i) ^ 2 by rw [pow_add]]
          rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin s => (x j) ^ (α j))
            (Finset.mem_univ i)]
          ring
        rw [update_add_sub_cancel α i, hprod]
        ring
    rw [← hbij, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => hrow i)]
  rw [Finset.sum_mul]

lemma evalPoly_mulR2_iter (s m j : ℕ) (P : (Fin s → ℕ) → ℝ) (x : Fin s → ℝ)
    (hj : 2 * j ≤ m) :
    evalPoly s m (mulR2^[j] P) x = (normSq x) ^ j * evalPoly s (m - 2 * j) P x := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
      have hstep : evalPoly s m (mulR2 (mulR2^[j] P)) x =
          normSq x * evalPoly s (m - 2) (mulR2^[j] P) x := by
        have h := evalPoly_mulR2 s (m - 2) (mulR2^[j] P) x
        rwa [show m - 2 + 2 = m by omega] at h
      rw [Function.iterate_succ_apply' (mulR2) j P, hstep, ih (m - 2) (by omega)]
      rw [show m - 2 - 2 * j = m - 2 * (j + 1) by omega]
      rw [pow_succ']
      ring

lemma evalPoly_K (s m : ℕ) (y x : Fin s → ℝ) :
    evalPoly s m (K s y) x = (∑ i : Fin s, x i * y i) ^ m / (m.factorial : ℝ) := by
  classical
  have hmul : evalPoly s m (K s y) x * (m.factorial : ℝ) =
      ∑ α ∈ multiIdxFinset s m, (Nat.multinomial Finset.univ α : ℝ) *
        ∏ i : Fin s, (x i * y i) ^ (α i) := by
    unfold evalPoly K
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro α hα
    have hsum : (∑ i : Fin s, α i) = m := mem_multiIdxFinset.mp hα
    have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin s)) α
    have hspecR : multiIdxWeight s α * (Nat.multinomial Finset.univ α : ℝ) =
        (m.factorial : ℝ) := by
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hspec
      simp only [Nat.cast_mul, Nat.cast_prod, hsum] at hcast
      simpa [multiIdxWeight] using hcast
    have hw : multiIdxWeight s α ≠ 0 := ne_of_gt (multiIdxWeight_pos s α)
    have hprod : (∏ i : Fin s, (x i * y i) ^ (α i)) =
        (∏ i : Fin s, (y i) ^ (α i)) * ∏ i : Fin s, (x i) ^ (α i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro i _
      rw [mul_pow]
      ring
    rw [hprod, ← hspecR]
    field_simp [hw]
  have hsum_pow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s))
    (fun i : Fin s => x i * y i) m
  have hmain : evalPoly s m (K s y) x * (m.factorial : ℝ) = (∑ i : Fin s, x i * y i) ^ m := by
    rw [hmul, hsum_pow, multiIdxFinset_eq_piAntidiag]
  have hmfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  calc
    evalPoly s m (K s y) x = evalPoly s m (K s y) x * (m.factorial : ℝ) / (m.factorial : ℝ) := by
      field_simp [hmfac]
    _ = (∑ i : Fin s, x i * y i) ^ m / (m.factorial : ℝ) := by rw [hmain]

/-! ### Laplacian of `K` and commutators -/

lemma laplacian_K (s : ℕ) (y : Fin s → ℝ) (α : Fin s → ℕ) :
    laplacian (K s y) α = normSq y * K s y α := by
  classical
  have hterm : ∀ i : Fin s,
      (((α i + 2) * (α i + 1) : ℕ) : ℝ) * K s y (Function.update α i (α i + 2))
        = (y i) ^ 2 * K s y α := by
    intro i
    have hprodY : ∏ j : Fin s, (y j) ^ (Function.update α i (α i + 2) j)
        = (y i) ^ (α i + 2) *
            ∏ j ∈ (Finset.univ : Finset (Fin s)).erase i, (y j) ^ (α j) := by
      have hfun : (fun j : Fin s => (y j) ^ (Function.update α i (α i + 2) j))
          = Function.update (fun j : Fin s => (y j) ^ (α j)) i ((y i) ^ (α i + 2)) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [Function.update_of_ne hj]
      rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    have hprodW : ∏ j : Fin s, ((Function.update α i (α i + 2) j).factorial : ℝ)
        = (((α i + 2).factorial : ℕ) : ℝ) *
            ∏ j ∈ (Finset.univ : Finset (Fin s)).erase i, ((α j).factorial : ℝ) := by
      have hfun : (fun j : Fin s => ((Function.update α i (α i + 2) j).factorial : ℝ))
          = Function.update (fun j : Fin s => ((α j).factorial : ℝ)) i
              (((α i + 2).factorial : ℕ) : ℝ) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [Function.update_of_ne hj]
      rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    have hYα : ∏ j : Fin s, (y j) ^ (α j)
        = (y i) ^ (α i) * ∏ j ∈ (Finset.univ : Finset (Fin s)).erase i, (y j) ^ (α j) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin s => (y j) ^ (α j))
        (Finset.mem_univ i)]
    have hWα : ∏ j : Fin s, ((α j).factorial : ℝ)
        = ((α i).factorial : ℝ) *
            ∏ j ∈ (Finset.univ : Finset (Fin s)).erase i, ((α j).factorial : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin s => ((α j).factorial : ℝ))
        (Finset.mem_univ i)]
    have hfact_nat : (α i + 2).factorial = (α i + 2) * (α i + 1) * (α i).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hfact_cast : (((α i + 2).factorial : ℕ) : ℝ)
        = (((α i + 2) * (α i + 1) : ℕ) : ℝ) * ((α i).factorial : ℝ) := by
      rw [hfact_nat]
      push_cast
      ring
    have hfactR_ne : ∏ j ∈ (Finset.univ : Finset (Fin s)).erase i, ((α j).factorial : ℝ) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro j _
      exact_mod_cast Nat.factorial_ne_zero (α j)
    have hfi_ne : ((α i).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (α i)
    have hw_ne : (((α i + 2) * (α i + 1) : ℕ) : ℝ) ≠ 0 := by
      have hpos : 0 < (α i + 2) * (α i + 1) := by
        exact Nat.mul_pos (by omega) (by omega)
      exact_mod_cast (ne_of_gt hpos)
    unfold K multiIdxWeight
    rw [hprodY, hprodW, hYα, hWα, hfact_cast]
    rw [show (y i) ^ (α i + 2) = (y i) ^ (α i) * (y i) ^ 2 by rw [pow_add]]
    field_simp [hfi_ne, hfactR_ne, hw_ne]
  unfold laplacian
  calc
    ∑ i : Fin s, (((α i + 2) * (α i + 1) : ℕ) : ℝ) * K s y (Function.update α i (α i + 2))
        = ∑ i : Fin s, (y i) ^ 2 * K s y α := Finset.sum_congr rfl (fun i _ => hterm i)
    _ = (∑ i : Fin s, (y i) ^ 2) * K s y α := by rw [Finset.sum_mul]
    _ = normSq y * K s y α := by rw [normSq]

lemma fischerInner_mulR2 (s m : ℕ) (P Q : (Fin s → ℕ) → ℝ) :
    fischerInner s (m + 2) (mulR2 P) Q = fischerInner s m P (laplacian Q) := by
  classical
  unfold fischerInner mulR2 laplacian
  calc
    ∑ β ∈ multiIdxFinset s (m + 2),
        multiIdxWeight s β *
          (∑ i : Fin s, if 2 ≤ β i then P (Function.update β i (β i - 2)) else 0) * Q β
        = ∑ β ∈ multiIdxFinset s (m + 2), ∑ i : Fin s,
            if 2 ≤ β i then multiIdxWeight s β * P (Function.update β i (β i - 2)) * Q β
            else 0 := by
          refine Finset.sum_congr rfl ?_
          intro β _
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro i _
          by_cases h2 : 2 ≤ β i
          · simp only [ite_eq_left h2]
          · simp only [ite_eq_right h2, mul_zero, zero_mul]
    _ = ∑ i : Fin s, ∑ β ∈ multiIdxFinset s (m + 2),
            if 2 ≤ β i then multiIdxWeight s β * P (Function.update β i (β i - 2)) * Q β
            else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin s, ∑ α ∈ multiIdxFinset s m,
            multiIdxWeight s α * P α *
              ((((α i + 2) * (α i + 1) : ℕ) : ℝ) * Q (Function.update α i (α i + 2))) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          have hfilter : (∑ β ∈ multiIdxFinset s (m + 2),
              if 2 ≤ β i then multiIdxWeight s β * P (Function.update β i (β i - 2)) * Q β
              else 0)
              = ∑ β ∈ (multiIdxFinset s (m + 2)).filter (fun β => 2 ≤ β i),
                  multiIdxWeight s β * P (Function.update β i (β i - 2)) * Q β := by
            rw [← Finset.sum_filter]
          rw [hfilter]
          symm
          refine Finset.sum_nbij'
            (f := fun α => multiIdxWeight s α * P α *
              ((((α i + 2) * (α i + 1) : ℕ) : ℝ) * Q (Function.update α i (α i + 2))))
            (g := fun β => multiIdxWeight s β * P (Function.update β i (β i - 2)) * Q β)
            (fun α : Fin s → ℕ => Function.update α i (α i + 2))
            (fun β : Fin s → ℕ => Function.update β i (β i - 2)) ?_ ?_ ?_ ?_ ?_
          · intro α hα
            rw [Finset.mem_filter]
            refine ⟨mem_multiIdxFinset.mpr ?_, ?_⟩
            · rw [sum_update_add_two α i, mem_multiIdxFinset.mp hα]
            · simp
          · intro β hβ
            rw [Finset.mem_filter] at hβ
            refine mem_multiIdxFinset.mpr ?_
            rw [sum_update_sub_two β i hβ.2, mem_multiIdxFinset.mp hβ.1]
            omega
          · intro α _
            exact update_add_sub_cancel α i
          · intro β hβ
            exact update_sub_add_cancel β i (Finset.mem_filter.mp hβ).2
          · intro α _
            rw [update_add_sub_cancel α i, multiIdxWeight_update_add_two s α i]
            ring
    _ = ∑ α ∈ multiIdxFinset s m,
          multiIdxWeight s α * P α *
            (∑ i : Fin s, (((α i + 2) * (α i + 1) : ℕ) : ℝ) * Q (Function.update α i (α i + 2))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro α _
          rw [Finset.mul_sum]

lemma mulR2_iter_eq_zero_of_sum_lt {s : ℕ} (P : (Fin s → ℕ) → ℝ) {j : ℕ} {α : Fin s → ℕ}
    (h : ∑ i : Fin s, α i < 2 * j) : (mulR2^[j] P) α = 0 := by
  classical
  induction j generalizing α with
  | zero => omega
  | succ j ih =>
      rw [Function.iterate_succ_apply' (mulR2) j P]
      unfold mulR2
      refine Finset.sum_eq_zero ?_
      intro i _
      by_cases h2 : 2 ≤ α i
      · rw [ite_eq_left h2]
        apply ih
        rw [sum_update_sub_two α i h2]
        have hle : α i ≤ ∑ k : Fin s, α k :=
          Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · simp only [ite_eq_right h2]

lemma laplacian_mulR2_sub (s : ℕ) (P : (Fin s → ℕ) → ℝ) (α : Fin s → ℕ) :
    laplacian (mulR2 P) α - mulR2 (laplacian P) α =
      (4 * ((∑ i : Fin s, α i : ℕ) : ℝ) + 2 * (s : ℝ)) * P α := by
  classical
  have hL : laplacian (mulR2 P) α =
      ∑ i : Fin s, ∑ j : Fin s,
        if j = i then lapWeight α i * P α
        else if 2 ≤ α j then
          lapWeight α i * P (Function.update (Function.update α j (α j - 2)) i (α i + 2))
        else 0 := by
    unfold laplacian mulR2 lapWeight
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_ite, mul_zero]
    by_cases hji : j = i
    · subst hji
      have htrue : 2 ≤ (Function.update α j (α j + 2)) j := by simp
      rw [ite_eq_left htrue]
      have harg : Function.update (Function.update α j (α j + 2)) j
            ((Function.update α j (α j + 2)) j - 2) = α := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp
        · simp [Function.update_of_ne hk]
      rw [harg]
      simp
    · have hne : i ≠ j := Ne.symm hji
      have hval : Function.update α i (α i + 2) j = α j :=
        Function.update_of_ne hji (α i + 2) α
      rw [ite_eq_right hji]
      by_cases h2 : 2 ≤ α j
      · have h2' : 2 ≤ (Function.update α i (α i + 2)) j := by rw [hval]; exact h2
        rw [ite_eq_left h2', ite_eq_left h2]
        have harg : Function.update (Function.update α i (α i + 2)) j
              ((Function.update α i (α i + 2)) j - 2)
            = Function.update (Function.update α j (α j - 2)) i (α i + 2) := by
          rw [hval]
          exact Function.update_comm hne (α i + 2) (α j - 2) α
        rw [harg]
      · have h2' : ¬ 2 ≤ (Function.update α i (α i + 2)) j := by rw [hval]; exact h2
        simp only [ite_eq_right h2', ite_eq_right h2]
  have hR : mulR2 (laplacian P) α =
      ∑ i : Fin s, ∑ j : Fin s,
        if 2 ≤ α j then
          (if j = i then ((α j * (α j - 1) : ℕ) : ℝ) * P α
           else lapWeight α i * P (Function.update (Function.update α j (α j - 2)) i (α i + 2)))
        else 0 := by
    unfold mulR2 laplacian lapWeight
    have hstep : ∀ j : Fin s,
        (if 2 ≤ α j then
          ∑ i : Fin s,
            ((((Function.update α j (α j - 2)) i + 2) *
              ((Function.update α j (α j - 2)) i + 1) : ℕ) : ℝ) *
              P (Function.update (Function.update α j (α j - 2)) i
                ((Function.update α j (α j - 2)) i + 2))
         else 0)
        = ∑ i : Fin s, if 2 ≤ α j then
            ((((Function.update α j (α j - 2)) i + 2) *
              ((Function.update α j (α j - 2)) i + 1) : ℕ) : ℝ) *
              P (Function.update (Function.update α j (α j - 2)) i
                ((Function.update α j (α j - 2)) i + 2))
          else 0 := by
      intro j
      by_cases h2 : 2 ≤ α j <;> simp [h2]
    rw [Finset.sum_congr rfl (fun j _ => hstep j)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases h2 : 2 ≤ α j
    · simp only [ite_eq_left h2]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl]
        have hw_eq : ((((Function.update α j (α j - 2)) j + 2) *
              ((Function.update α j (α j - 2)) j + 1) : ℕ) : ℝ)
            = ((α j * (α j - 1) : ℕ) : ℝ) := by
          simp only [Function.update_apply]
          rw [ite_true]
          rw [show α j - 2 + 2 = α j by omega, show α j - 2 + 1 = α j - 1 by omega]
        have harg : Function.update (Function.update α j (α j - 2)) j
              ((Function.update α j (α j - 2)) j + 2) = α := by
          have hv : (Function.update α j (α j - 2)) j + 2 = α j := by
            simp only [Function.update_apply]
            rw [ite_true]
            omega
          rw [hv, Function.update_idem, Function.update_eq_self]
        simp only [hw_eq, harg]
      · simp only [ite_eq_right hji]
        have hne : i ≠ j := fun h => hji h.symm
        have hvi : (Function.update α j (α j - 2)) i = α i :=
          Function.update_of_ne hne (α j - 2) α
        have hv1 : (Function.update α j (α j - 2)) i + 2 = α i + 2 := by rw [hvi]
        have hv2 : (Function.update α j (α j - 2)) i + 1 = α i + 1 := by rw [hvi]
        simp only [hv1, hv2]
    · simp only [ite_eq_right h2]
  have hinner : ∀ i j : Fin s,
      (if j = i then lapWeight α i * P α
       else if 2 ≤ α j then
         lapWeight α i * P (Function.update (Function.update α j (α j - 2)) i (α i + 2))
       else 0)
      - (if 2 ≤ α j then
          (if j = i then ((α j * (α j - 1) : ℕ) : ℝ) * P α
           else lapWeight α i * P (Function.update (Function.update α j (α j - 2)) i (α i + 2)))
         else 0)
      = if j = i then (4 * ((α i : ℕ) : ℝ) + 2) * P α else 0 := by
    intro i j
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl]
      by_cases h2 : 2 ≤ α j
      · simp only [ite_eq_left h2]
        have hdiag : lapWeight α j - ((α j * (α j - 1) : ℕ) : ℝ)
            = 4 * ((α j : ℕ) : ℝ) + 2 := by
          unfold lapWeight
          have hcast : ((α j * (α j - 1) : ℕ) : ℝ) = (α j : ℝ) * ((α j : ℝ) - 1) := by
            have h1 : ((α j - 1 : ℕ) : ℝ) = (α j : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ α j)]
              norm_num
            rw [Nat.cast_mul, h1]
          rw [hcast]
          push_cast
          ring
        calc
          lapWeight α j * P α - ((α j * (α j - 1) : ℕ) : ℝ) * P α
              = (lapWeight α j - ((α j * (α j - 1) : ℕ) : ℝ)) * P α := by ring
          _ = (4 * ((α j : ℕ) : ℝ) + 2) * P α := by rw [hdiag]
      · simp only [ite_eq_right h2, sub_zero]
        have hlt : α j < 2 := by omega
        rcases (by omega : α j = 0 ∨ α j = 1) with h0 | h1
        · unfold lapWeight
          rw [h0]
          norm_num
        · unfold lapWeight
          rw [h1]
          norm_num
    · simp only [ite_eq_right hji]
      by_cases h2 : 2 ≤ α j
      · simp only [ite_eq_left h2]
        rw [sub_self]
      · simp only [ite_eq_right h2]
        rw [sub_self]
  have hsum_sub : laplacian (mulR2 P) α - mulR2 (laplacian P) α =
      ∑ i : Fin s, ∑ j : Fin s,
        ((if j = i then lapWeight α i * P α
          else if 2 ≤ α j then
            lapWeight α i * P (Function.update (Function.update α j (α j - 2)) i (α i + 2))
          else 0)
         - (if 2 ≤ α j then
             (if j = i then ((α j * (α j - 1) : ℕ) : ℝ) * P α
              else lapWeight α i * P (Function.update (Function.update α j (α j - 2)) i (α i + 2)))
            else 0)) := by
    rw [hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_sub_distrib]
  rw [hsum_sub]
  have hsum_rewrite : ∀ i : Fin s,
      (∑ j : Fin s,
        ((if j = i then lapWeight α i * P α
          else if 2 ≤ α j then
            lapWeight α i * P (Function.update (Function.update α j (α j - 2)) i (α i + 2))
          else 0)
         - (if 2 ≤ α j then
             (if j = i then ((α j * (α j - 1) : ℕ) : ℝ) * P α
              else lapWeight α i * P (Function.update (Function.update α j (α j - 2)) i (α i + 2)))
            else 0)))
      = (4 * ((α i : ℕ) : ℝ) + 2) * P α := by
    intro i
    rw [Finset.sum_congr rfl (fun j _ => hinner i j)]
    rw [Finset.sum_ite_eq']
    simp
  rw [Finset.sum_congr rfl (fun i _ => hsum_rewrite i)]
  calc
    ∑ i : Fin s, (4 * ((α i : ℕ) : ℝ) + 2) * P α
        = (∑ i : Fin s, (4 * ((α i : ℕ) : ℝ) + 2)) * P α := by rw [Finset.sum_mul]
    _ = (4 * ((∑ i : Fin s, α i : ℕ) : ℝ) + 2 * (s : ℝ)) * P α := by
          congr 1
          rw [Finset.sum_add_distrib]
          have h1 : (∑ i : Fin s, 4 * ((α i : ℕ) : ℝ)) =
              4 * ((∑ i : Fin s, α i : ℕ) : ℝ) := by
            rw [Nat.cast_sum, Finset.mul_sum]
          have h2 : (∑ _i : Fin s, (2 : ℝ)) = 2 * (s : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [h1, h2]

lemma laplacian_mulR2_iter (s j : ℕ) (P : (Fin s → ℕ) → ℝ) (α : Fin s → ℕ) :
    laplacian (mulR2^[j] P) α =
      mulR2^[j] (laplacian P) α +
        2 * (j : ℝ) *
          (2 * ((∑ i : Fin s, α i : ℕ) : ℝ) - 2 * (j : ℝ) + (s : ℝ) + 2) *
          mulR2^[j - 1] P α := by
  classical
  induction j generalizing α with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply' (mulR2) j P]
      have hcomm := laplacian_mulR2_sub s (mulR2^[j] P) α
      rw [sub_eq_iff_eq_add.mp hcomm]
      let S : ℕ := ∑ i : Fin s, α i
      let C : ℝ := 2 * (j : ℝ) * (2 * (S : ℝ) - 2 * (j : ℝ) + (s : ℝ) - 2)
      have hStep : mulR2 (laplacian (mulR2^[j] P)) α =
          mulR2 (mulR2^[j] (laplacian P)) α + C * mulR2 (mulR2^[j - 1] P) α := by
        change (∑ i : Fin s, if 2 ≤ α i then
            laplacian (mulR2^[j] P) (Function.update α i (α i - 2)) else 0)
          = (∑ i : Fin s, if 2 ≤ α i then
              mulR2^[j] (laplacian P) (Function.update α i (α i - 2)) else 0)
            + C * (∑ i : Fin s, if 2 ≤ α i then
              mulR2^[j - 1] P (Function.update α i (α i - 2)) else 0)
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        by_cases h2 : 2 ≤ α i
        · have hsum : ∑ k : Fin s, Function.update α i (α i - 2) k = S - 2 :=
            sum_update_sub_two α i h2
          have hSge : 2 ≤ S := by
            have hle : α i ≤ ∑ k : Fin s, α k :=
              Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            dsimp [S]
            omega
          have hS2 : ((∑ k : Fin s, Function.update α i (α i - 2) k : ℕ) : ℝ) =
              (S : ℝ) - 2 := by
            rw [hsum]
            exact Nat.cast_sub hSge
          have hcoeff :
              2 * (j : ℝ) *
                  (2 * (((∑ k : Fin s, Function.update α i (α i - 2) k : ℕ) : ℝ)) -
                    2 * (j : ℝ) + (s : ℝ) + 2) = C := by
            rw [hS2]
            dsimp [C]
            ring
          simp only [ite_eq_left h2]
          rw [ih (Function.update α i (α i - 2)), hcoeff]
        · simp only [ite_eq_right h2, mul_zero, zero_add]
      rw [hStep, ← Function.iterate_succ_apply' (mulR2) j (laplacian P)]
      by_cases hj0 : j = 0
      · subst j
        have hC0 : C = 0 := by dsimp [C]; ring
        rw [hC0, zero_mul, zero_add]
        have hP0 : mulR2^[0] P = P := Function.iterate_zero_apply mulR2 P
        rw [hP0]
        simp only [Nat.cast_one]
        ring
      · have hj_eq : j = (j - 1) + 1 := by omega
        have hiter : mulR2 (mulR2^[j - 1] P) = mulR2^[j] P := by
          rw [← Function.iterate_succ_apply' (mulR2) (j - 1) P]
          rw [show (j - 1).succ = j by omega]
        rw [hiter]
        have hcoef : C + (4 * ((∑ i : Fin s, α i : ℕ) : ℝ) + 2 * (s : ℝ)) =
            2 * ((j + 1 : ℕ) : ℝ) *
              (2 * ((∑ i : Fin s, α i : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) + (s : ℝ) + 2) := by
          dsimp [C, S]
          push_cast
          ring
        calc
          (4 * ((∑ i : Fin s, α i : ℕ) : ℝ) + 2 * (s : ℝ)) * mulR2^[j] P α +
              (mulR2^[j + 1] (laplacian P) α + C * mulR2^[j] P α)
              = mulR2^[j + 1] (laplacian P) α +
                  (C + (4 * ((∑ i : Fin s, α i : ℕ) : ℝ) + 2 * (s : ℝ))) * mulR2^[j] P α := by ring
          _ = mulR2^[j + 1] (laplacian P) α +
                2 * ((j + 1 : ℕ) : ℝ) *
                  (2 * ((∑ i : Fin s, α i : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) + (s : ℝ) + 2) *
                  mulR2^[j] P α := by rw [hcoef]

/-! ### Harmonicity of the zonal polynomial -/

lemma zonalCoef_zero (s m : ℕ) : zonalCoef s m 0 = 1 := rfl

lemma zonalCoef_succ (s m j : ℕ) :
    zonalCoef s m (j + 1) =
      - zonalCoef s m j /
        (2 * ((j + 1 : ℕ) : ℝ) *
          (2 * (m : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) + (s : ℝ) - 2)) := rfl

lemma zonalCoef_mul_denom {s : ℕ} (hs : 2 ≤ s) (m k : ℕ) (hk : 2 * (k + 1) ≤ m) :
    zonalCoef s m (k + 1) *
      (2 * ((k + 1 : ℕ) : ℝ) *
        (2 * (m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) + (s : ℝ) - 2))
      = - zonalCoef s m k := by
  rw [zonalCoef_succ]
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hk' : 2 * ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
  have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have h2 : 0 < 2 * (m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) + (s : ℝ) - 2 := by nlinarith
  have hden : (2 * ((k + 1 : ℕ) : ℝ) *
      (2 * (m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) + (s : ℝ) - 2)) ≠ 0 := by
    have : 0 < 2 * ((k + 1 : ℕ) : ℝ) *
        (2 * (m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) + (s : ℝ) - 2) :=
      mul_pos (by nlinarith) h2
    exact ne_of_gt this
  exact div_mul_cancel₀ (- zonalCoef s m k) hden

lemma Z_eq_K_add_mulR2 (s m : ℕ) (y : Fin s → ℝ) :
    Z s m y = fun α => K s y α + mulR2 (W s m y) α := by
  funext α
  unfold Z
  have hW : mulR2 (W s m y) α =
      ∑ k ∈ Finset.range (m / 2),
        zonalCoef s m (k + 1) * (normSq y) ^ (k + 1) *
          (mulR2^[k + 1] (K s y)) α := by
    unfold W
    rw [mulR2_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [mulR2_const_mul]
    rw [← Function.iterate_succ_apply' (mulR2) k (K s y)]
  rw [Finset.sum_range_succ']
  have h0 : zonalCoef s m 0 * (normSq y) ^ 0 * (mulR2^[0] (K s y)) α = K s y α := by
    simp [zonalCoef]
  rw [h0, hW]
  ring

lemma laplacian_Z_eq_zero {s m : ℕ} (hs : 2 ≤ s) (hm : 2 ≤ m) (y : Fin s → ℝ)
    {α : Fin s → ℕ} (hα : α ∈ multiIdxFinset s (m - 2)) :
    laplacian (Z s m y) α = 0 := by
  classical
  have hαsum : ∑ i : Fin s, α i = m - 2 := mem_multiIdxFinset.mp hα
  let q : ℝ := normSq y
  let N : ℕ := m / 2
  have hN : m - 2 < 2 * N := by
    have hdiv := Nat.div_add_mod m 2
    have hmod := Nat.mod_lt m (by norm_num : 0 < 2)
    dsimp [N]
    omega
  have hΔZ : laplacian (Z s m y) α =
      ∑ j ∈ Finset.range (N + 1),
        zonalCoef s m j * q ^ j * laplacian (mulR2^[j] (K s y)) α := by
    unfold Z
    rw [laplacian_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact laplacian_const_mul (zonalCoef s m j * q ^ j) (mulR2^[j] (K s y)) α
  have hterm : ∀ j ∈ Finset.range (N + 1),
      zonalCoef s m j * q ^ j * laplacian (mulR2^[j] (K s y)) α =
        q * (zonalCoef s m j * q ^ j * (mulR2^[j] (K s y)) α)
        - (if j = 0 then 0 else
            q * (zonalCoef s m (j - 1) * q ^ (j - 1) * (mulR2^[j - 1] (K s y)) α)) := by
    intro j hj
    have hiter := laplacian_mulR2_iter s j (K s y) α
    rw [hiter]
    have hlapK : mulR2^[j] (laplacian (K s y)) α = q * mulR2^[j] (K s y) α := by
      have hlah : laplacian (K s y) = fun β => q * K s y β := by
        funext β
        exact laplacian_K s y β
      rw [hlah]
      simpa using congrFun (mulR2_iter_const_mul j q (K s y)) α
    rw [hlapK]
    have hcoef_cast : ((∑ i : Fin s, α i : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [hαsum]
      exact Nat.cast_sub hm
    rw [hcoef_cast]
    by_cases hj0 : j = 0
    · subst j
      simp [zonalCoef_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have h2k : 2 * (k + 1) ≤ m := by
        rw [Finset.mem_range] at hj
        dsimp [N] at hj
        omega
      have hb := zonalCoef_mul_denom hs m k h2k
      have hne0 : (k + 1 : ℕ) ≠ 0 := by omega
      rw [ite_eq_right hne0]
      rw [show k + 1 - 1 = k by omega]
      rw [pow_succ' q k]
      have hgoal :
          zonalCoef s m (k + 1) * (q * q ^ k) *
              (q * (mulR2^[k + 1] (K s y)) α +
                (2 * ((k + 1 : ℕ) : ℝ) *
                  (2 * ((m : ℝ) - 2) - 2 * ((k + 1 : ℕ) : ℝ) + (s : ℝ) + 2)) *
                  (mulR2^[k] (K s y)) α)
            = q * (zonalCoef s m (k + 1) * (q * q ^ k) * (mulR2^[k + 1] (K s y)) α) -
              q * (zonalCoef s m k * q ^ k * (mulR2^[k] (K s y)) α) := by
        calc
          zonalCoef s m (k + 1) * (q * q ^ k) *
                (q * (mulR2^[k + 1] (K s y)) α +
                  (2 * ((k + 1 : ℕ) : ℝ) *
                    (2 * ((m : ℝ) - 2) - 2 * ((k + 1 : ℕ) : ℝ) + (s : ℝ) + 2)) *
                    (mulR2^[k] (K s y)) α)
              = q * (zonalCoef s m (k + 1) * (q * q ^ k) * (mulR2^[k + 1] (K s y)) α) +
                q * ((zonalCoef s m (k + 1) *
                  (2 * ((k + 1 : ℕ) : ℝ) *
                    (2 * (m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) + (s : ℝ) - 2))) *
                  (q ^ k * (mulR2^[k] (K s y)) α)) := by ring
          _ = q * (zonalCoef s m (k + 1) * (q * q ^ k) * (mulR2^[k + 1] (K s y)) α) -
                q * (zonalCoef s m k * q ^ k * (mulR2^[k] (K s y)) α) := by
                rw [hb]
                ring
      exact hgoal
  have htele : (∑ j ∈ Finset.range (N + 1),
      (q * (zonalCoef s m j * q ^ j * (mulR2^[j] (K s y)) α)
        - (if j = 0 then 0 else
            q * (zonalCoef s m (j - 1) * q ^ (j - 1) * (mulR2^[j - 1] (K s y)) α)))) = 0 := by
    let S : ℕ → ℝ := fun j => zonalCoef s m j * q ^ j * (mulR2^[j] (K s y)) α
    change (∑ j ∈ Finset.range (N + 1),
      (q * S j - (if j = 0 then 0 else q * S (j - 1)))) = 0
    calc
      ∑ j ∈ Finset.range (N + 1), (q * S j - (if j = 0 then 0 else q * S (j - 1)))
          = q * (∑ j ∈ Finset.range (N + 1), S j) -
              q * (∑ j ∈ Finset.range (N + 1), (if j = 0 then 0 else S (j - 1))) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro j _
              by_cases hj : j = 0 <;> simp [hj]
      _ = q * (∑ j ∈ Finset.range (N + 1), S j) - q * (∑ j ∈ Finset.range N, S j) := by
              have hshift : (∑ j ∈ Finset.range (N + 1), (if j = 0 then 0 else S (j - 1)))
                  = ∑ j ∈ Finset.range N, S j := by
                rw [Finset.sum_range_succ']
                simp
              rw [hshift]
      _ = q * S N := by
              rw [Finset.sum_range_succ (fun j => S j) N]
              ring
      _ = 0 := by
              have hR0 : (mulR2^[N] (K s y)) α = 0 := by
                apply mulR2_iter_eq_zero_of_sum_lt
                rw [hαsum]
                exact hN
              dsimp [S]
              rw [hR0]
              ring
  rw [hΔZ, Finset.sum_congr rfl hterm, htele]

/-! ### Reproducing kernel identity for the zonal polynomial -/

lemma evalPoly_Z (s m : ℕ) (y x : Fin s → ℝ) :
    evalPoly s m (Z s m y) x =
      ∑ j ∈ Finset.range (m / 2 + 1),
        zonalCoef s m j * (normSq y) ^ j * evalPoly s m (mulR2^[j] (K s y)) x := by
  unfold Z evalPoly
  calc
    ∑ α ∈ multiIdxFinset s m,
        (∑ j ∈ Finset.range (m / 2 + 1),
          zonalCoef s m j * normSq y ^ j * mulR2^[j] (K s y) α) * ∏ i : Fin s, (x i) ^ (α i)
        = ∑ α ∈ multiIdxFinset s m, ∑ j ∈ Finset.range (m / 2 + 1),
            zonalCoef s m j * normSq y ^ j *
              (mulR2^[j] (K s y) α * ∏ i : Fin s, (x i) ^ (α i)) := by
          refine Finset.sum_congr rfl ?_
          intro α _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
    _ = ∑ j ∈ Finset.range (m / 2 + 1), ∑ α ∈ multiIdxFinset s m,
            zonalCoef s m j * normSq y ^ j *
              (mulR2^[j] (K s y) α * ∏ i : Fin s, (x i) ^ (α i)) := by
          rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range (m / 2 + 1),
          zonalCoef s m j * normSq y ^ j * evalPoly s m (mulR2^[j] (K s y)) x := by
          refine Finset.sum_congr rfl ?_
          intro j _
          unfold evalPoly
          rw [Finset.mul_sum]

lemma fischerInner_Z_Z {s m : ℕ} (hs : 2 ≤ s) (hm : 2 ≤ m)
    (x y : Fin s → ℝ) (hx : normSq x = 1) (hy : normSq y = 1) :
    fischerInner s m (Z s m x) (Z s m y) = Q s m (∑ i : Fin s, x i * y i) := by
  classical
  have hinner1 : fischerInner s m (Z s m x) (Z s m y) =
      fischerInner s m (K s x) (Z s m y) := by
    rw [Z_eq_K_add_mulR2 s m x, fischerInner_add_left]
    have hadj := fischerInner_mulR2 s (m - 2) (W s m x) (Z s m y)
    have hsub : m - 2 + 2 = m := by omega
    rw [hsub] at hadj
    rw [hadj]
    have hzero : fischerInner s (m - 2) (W s m x) (laplacian (Z s m y)) = 0 := by
      unfold fischerInner
      refine Finset.sum_eq_zero ?_
      intro α hα
      have hlap : laplacian (Z s m y) α = 0 := laplacian_Z_eq_zero hs hm y hα
      rw [hlap, mul_zero]
    rw [hzero, add_zero]
  rw [hinner1, fischerInner_K, evalPoly_Z]
  unfold Q
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjle : 2 * j ≤ m := by
    have hlt : j < m / 2 + 1 := Finset.mem_range.mp hj
    omega
  rw [evalPoly_mulR2_iter s m j (K s y) x hjle, evalPoly_K]
  rw [hx, hy]
  simp only [one_pow, mul_one]
  have hfact : ((m - 2 * j).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (m - 2 * j)
  field_simp [hfact]

/-! ### Explicit coefficients of normalized Gegenbauer polynomials -/

@[simp] lemma prodA_zero (s : ℕ) : prodA s 0 = 1 := by simp [prodA]
@[simp] lemma prodA_one (s : ℕ) : prodA s 1 = 1 := by simp [prodA]
@[simp] lemma prodD_zero (s : ℕ) : prodD s 0 = 1 := by simp [prodD]
@[simp] lemma prodD_one (s : ℕ) : prodD s 1 = 1 := by simp [prodD]
lemma prodD_two (s : ℕ) : prodD s 2 = (s : ℝ) - 1 := by simp [prodD]

lemma prodA_two_base (s M : ℕ) :
    prodA s (M + 2) = prodA s (M + 1) * (2 * (M : ℝ) + (s : ℝ)) := by
  unfold prodA
  rw [show M + 2 - 1 = M + 1 by omega, show M + 1 - 1 = M by omega,
    Finset.prod_range_succ]

lemma prodD_two_base (s M : ℕ) :
    prodD s (M + 2) = prodD s (M + 1) * ((M : ℝ) + (s : ℝ) - 1) := by
  unfold prodD
  rw [show M + 2 - 1 = M + 1 by omega, show M + 1 - 1 = M by omega,
    Finset.prod_range_succ]

lemma prodA_pos {s : ℕ} (hs : 2 ≤ s) (M : ℕ) : 0 < prodA s M := by
  unfold prodA
  refine Finset.prod_pos ?_
  intro q _
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

lemma prodD_pos {s : ℕ} (hs : 2 ≤ s) (M : ℕ) : 0 < prodD s M := by
  unfold prodD
  refine Finset.prod_pos ?_
  intro q _
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

lemma alpha_zero (s : ℕ) : alpha s 0 = 1 := rfl
lemma alpha_one (s : ℕ) : alpha s 1 = 1 := rfl
lemma alpha_succ_succ (s k : ℕ) :
    alpha s (k + 2) =
      (((k : ℝ) + (s : ℝ) - 1) /
        (((k + 2 : ℕ) : ℝ) * (2 * (k : ℝ) + (s : ℝ)))) * alpha s (k + 1) := rfl

lemma alpha_pos {s : ℕ} (hs : 2 ≤ s) (m : ℕ) : 0 < alpha s m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [alpha]
    | 1 => simp [alpha]
    | k + 2 =>
        rw [alpha_succ_succ]
        have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hnum : 0 < (k : ℝ) + (s : ℝ) - 1 := by nlinarith
        have h1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 2)
        have h2 : 0 < 2 * (k : ℝ) + (s : ℝ) := by nlinarith
        have ihpos : 0 < alpha s (k + 1) := ih (k + 1) (by omega)
        exact mul_pos (div_pos hnum (mul_pos h1 h2)) ihpos

lemma alpha_eq {s : ℕ} (hs : 2 ≤ s) (m : ℕ) :
    alpha s m = prodD s m / ((m.factorial : ℝ) * prodA s m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [alpha, prodA, prodD]
    | 1 => simp [alpha, prodA, prodD]
    | k + 2 =>
        rw [alpha_succ_succ, ih (k + 1) (by omega)]
        have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hA := prodA_two_base s k
        have hD := prodD_two_base s k
        have hfact : ((k + 2).factorial : ℝ) =
            ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        rw [hA, hD, hfact]
        have hks : (k : ℝ) + (s : ℝ) - 1 ≠ 0 := by nlinarith
        have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
        have h2ks : 2 * (k : ℝ) + (s : ℝ) ≠ 0 := by nlinarith
        have hfac : (((k + 1).factorial : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (k + 1)
        have hAne : prodA s (k + 1) ≠ 0 := ne_of_gt (prodA_pos hs (k + 1))
        have hDne : prodD s (k + 1) ≠ 0 := ne_of_gt (prodD_pos hs (k + 1))
        field_simp [hks, hk2, h2ks, hfac, hAne, hDne]

lemma dcoef_zero (s m : ℕ) : dcoef s m 0 = prodA s m / prodD s m := by
  rw [dcoef, ite_eq_left (by omega : 2 * 0 ≤ m)]
  have hm : ((m.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  field_simp [hm]

lemma dcoef_recur_zero {s : ℕ} (hs : 2 ≤ s) (n : ℕ) :
    ((n : ℝ) + (s : ℝ) - 1) * dcoef s (n + 2) 0 =
      (2 * (n : ℝ) + (s : ℝ)) * dcoef s (n + 1) 0 := by
  rw [dcoef_zero, dcoef_zero, prodA_two_base s n, prodD_two_base s n]
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hns : (n : ℝ) + (s : ℝ) - 1 ≠ 0 := by nlinarith
  have hD : prodD s (n + 1) ≠ 0 := ne_of_gt (prodD_pos hs (n + 1))
  field_simp [hns, hD]

lemma dcoef_recur_succ_case1 {s : ℕ} (hs : 2 ≤ s) {n r : ℕ}
    (h1 : 2 * (r + 1) ≤ n + 2) (hcase : 2 * (r + 1) ≤ n + 1) :
    ((n : ℝ) + (s : ℝ) - 1) * dcoef s (n + 2) (r + 1) =
      (2 * (n : ℝ) + (s : ℝ)) * dcoef s (n + 1) (r + 1)
        - ((n + 1 : ℕ) : ℝ) * dcoef s n r := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2r : 2 * r ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hne_r : r + 1 ≠ 0 := by omega
  have hfn : ∀ k : ℕ, ((k.factorial : ℕ) : ℝ) ≠ 0 := fun k => by
    exact_mod_cast Nat.factorial_ne_zero k
  have h2pow : ∀ k : ℕ, ((2 : ℝ) ^ k) ≠ 0 := fun k => by positivity
  have hD0 : prodD s n ≠ 0 := ne_of_gt (prodD_pos hs n)
  have hD1 : prodD s (n + 1) ≠ 0 := ne_of_gt (prodD_pos hs (n + 1))
  have hD2 : prodD s (n + 2) ≠ 0 := ne_of_gt (prodD_pos hs (n + 2))
  have hA0 : prodA s (n - r) ≠ 0 := ne_of_gt (prodA_pos hs (n - r))
  have hns1 : (n : ℝ) + (s : ℝ) - 1 ≠ 0 := by nlinarith
  have hns2 : (n : ℝ) + (s : ℝ) - 2 ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hn1ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (n + 1 : ℕ) ≠ 0)
  have h2ns : 2 * (n : ℝ) + (s : ℝ) ≠ 0 := by nlinarith
  have hArel : prodA s (n + 1 - r) =
      prodA s (n - r) * (2 * (n : ℝ) - 2 * (r : ℝ) - 2 + (s : ℝ)) := by
    have hM := prodA_two_base s (n - r - 1)
    have he1 : n - r - 1 + 2 = n + 1 - r := by omega
    have he2 : n - r - 1 + 1 = n - r := by omega
    rw [he1, he2] at hM
    rw [hM]
    congr 1
    have hsub_cast : ((n - r - 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - 1 := by
      have h1' : n - r - 1 = n - (r + 1) := by omega
      rw [h1', Nat.cast_sub (by omega : r + 1 ≤ n)]
      push_cast
      ring
    rw [hsub_cast]
    ring
  have hDrel2 : prodD s (n + 2) = prodD s (n + 1) * ((n : ℝ) + (s : ℝ) - 1) :=
    prodD_two_base s n
  have hDrel1 : prodD s (n + 1) = prodD s n * ((n : ℝ) + (s : ℝ) - 2) := by
    have h := prodD_two_base s (n - 1)
    have he1 : n - 1 + 2 = n + 1 := by omega
    have he2 : n - 1 + 1 = n := by omega
    rw [he1, he2] at h
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hnpos
    rw [hcast] at h
    rw [h]
    congr 1
    ring
  simp only [dcoef, ite_eq_left h1, ite_eq_left hcase, ite_eq_left h2r]
  rw [show n + 2 - (r + 1) = n + 1 - r by omega,
      show n + 1 - (r + 1) = n - r by omega,
      show n + 2 - 2 * (r + 1) = n - 2 * r by omega,
      show n + 1 - 2 * (r + 1) = n - 2 * r - 1 by omega]
  have hfn2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    have hEq : n + 2 = (n + 1) + 1 := by omega
    rw [hEq, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hfn1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfsub : ((n - 2 * r).factorial : ℝ) =
      ((n : ℝ) - 2 * (r : ℝ)) * ((n - 2 * r - 1).factorial : ℝ) := by
    have hEq : n - 2 * r = (n - 2 * r - 1) + 1 := by omega
    rw [hEq, Nat.factorial_succ]
    have hcast : ((n - 2 * r - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (r : ℝ) - 1 := by
      have h1 : n - 2 * r - 1 = n - (2 * r + 1) := by omega
      rw [h1, Nat.cast_sub (by omega : 2 * r + 1 ≤ n)]
      push_cast
      ring
    push_cast
    rw [hcast]
    ring
  rw [pow_succ (-1 : ℝ) r, pow_succ (2 : ℝ) r, Nat.factorial_succ r]
  push_cast
  rw [hfn2, hfn1, hfsub, hArel, hDrel2, hDrel1]
  have hn2r_ne : (n : ℝ) - 2 * (r : ℝ) ≠ 0 := by
    have h1 : 0 < n - 2 * r := by omega
    have h2 : ((n - 2 * r : ℕ) : ℝ) > 0 := by exact_mod_cast h1
    rw [Nat.cast_sub h2r] at h2
    push_cast at h2
    linarith
  field_simp [hD0, hD1, hD2, hA0, hfn, h2pow, hns1, hns2, hn1ne, h2ns, hn2r_ne]
  ring

lemma dcoef_recur_succ_case2 {s : ℕ} (hs : 2 ≤ s) {n r : ℕ}
    (hn : n = 2 * r) :
    ((n : ℝ) + (s : ℝ) - 1) * dcoef s (n + 2) (r + 1) =
      (2 * (n : ℝ) + (s : ℝ)) * dcoef s (n + 1) (r + 1)
        - ((n + 1 : ℕ) : ℝ) * dcoef s n r := by
  subst n
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hfn : ∀ k : ℕ, ((k.factorial : ℕ) : ℝ) ≠ 0 := fun k => by
    exact_mod_cast Nat.factorial_ne_zero k
  have h2pow : ∀ k : ℕ, ((2 : ℝ) ^ k) ≠ 0 := fun k => by positivity
  by_cases hr0 : r = 0
  · subst r
    simp only [Nat.mul_zero, zero_add]
    rw [dcoef, ite_eq_left (by omega : 2 * 1 ≤ 2)]
    rw [dcoef, ite_eq_right (by omega : ¬ 2 * 1 ≤ 1)]
    rw [dcoef, ite_eq_left (by omega : 2 * 0 ≤ 0)]
    simp only [prodA_one, prodD_two, prodA_zero, prodD_zero,
      show 2 - 1 = 1 by omega, show 2 - 2 * 1 = 0 by omega,
      Nat.factorial_zero, Nat.factorial_succ,
      Nat.cast_zero, Nat.cast_one, pow_one, pow_zero, one_mul, mul_one]
    have hsne : (s : ℝ) - 1 ≠ 0 := by nlinarith
    field_simp [hsne]
    ring
  · have hrpos : 0 < r := by omega
    have h1 : 2 * (r + 1) ≤ 2 * r + 2 := by omega
    have h2 : 2 * r ≤ 2 * r := by omega
    have hnot1 : ¬ 2 * (r + 1) ≤ 2 * r + 1 := by omega
    have hArel : prodA s (r + 1) = prodA s r * (2 * (r : ℝ) + (s : ℝ) - 2) := by
      have hM := prodA_two_base s (r - 1)
      have he1 : r - 1 + 2 = r + 1 := by omega
      have he2 : r - 1 + 1 = r := by omega
      rw [he1, he2] at hM
      rw [hM]
      congr 1
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_pred hrpos
      rw [hcast]
      ring
    have hDrel2 : prodD s (2 * r + 2) = prodD s (2 * r + 1) * (2 * (r : ℝ) + (s : ℝ) - 1) := by
      rw [prodD_two_base s (2 * r)]
      congr 1
      push_cast
      ring
    have hDrel1 : prodD s (2 * r + 1) =
        prodD s (2 * r) * (2 * (r : ℝ) + (s : ℝ) - 2) := by
      have h := prodD_two_base s (2 * r - 1)
      have he1 : 2 * r - 1 + 2 = 2 * r + 1 := by omega
      have he2 : 2 * r - 1 + 1 = 2 * r := by omega
      rw [he1, he2] at h
      have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
        push_cast
        ring
      rw [hcast] at h
      rw [h]
      congr 1
      ring
    have hfact2 : ((2 * r + 2).factorial : ℝ) =
        (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1) * ((2 * r).factorial : ℝ) := by
      have hEq : 2 * r + 2 = (2 * r + 1) + 1 := by omega
      rw [hEq, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hD0 : prodD s (2 * r) ≠ 0 := ne_of_gt (prodD_pos hs (2 * r))
    have hD1 : prodD s (2 * r + 1) ≠ 0 := ne_of_gt (prodD_pos hs (2 * r + 1))
    have hD2 : prodD s (2 * r + 2) ≠ 0 := ne_of_gt (prodD_pos hs (2 * r + 2))
    have hA0 : prodA s r ≠ 0 := ne_of_gt (prodA_pos hs r)
    have hn1ne : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (2 * r + 1 : ℕ) ≠ 0)
    have h2ns : 2 * (2 * (r : ℝ)) + (s : ℝ) ≠ 0 := by
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have hns1 : (2 * (r : ℝ)) + (s : ℝ) - 1 ≠ 0 := by
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have hns2 : (2 * (r : ℝ)) + (s : ℝ) - 2 ≠ 0 := by
      have hr : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
      nlinarith
    simp only [dcoef, ite_eq_left h1, ite_eq_right hnot1, ite_eq_left h2]
    rw [show 2 * r + 2 - (r + 1) = r + 1 by omega,
        show 2 * r - r = r by omega,
        show 2 * r + 2 - 2 * (r + 1) = 0 by omega,
        show 2 * r - 2 * r = 0 by omega]
    rw [pow_succ (-1 : ℝ) r, pow_succ (2 : ℝ) r, Nat.factorial_succ r]
    push_cast
    rw [hfact2, hArel, hDrel2, hDrel1]
    field_simp [hD0, hD1, hD2, hA0, hfn, h2pow, hn1ne, h2ns, hns1, hns2]
    ring

lemma dcoef_recur_succ {s : ℕ} (hs : 2 ≤ s) (n r : ℕ) :
    ((n : ℝ) + (s : ℝ) - 1) * dcoef s (n + 2) (r + 1) =
      (2 * (n : ℝ) + (s : ℝ)) * dcoef s (n + 1) (r + 1)
        - ((n + 1 : ℕ) : ℝ) * dcoef s n r := by
  by_cases hcase1 : 2 * (r + 1) ≤ n + 1
  · exact dcoef_recur_succ_case1 hs (by omega) hcase1
  · by_cases hcase2 : 2 * (r + 1) ≤ n + 2
    · have hn : n = 2 * r := by omega
      exact dcoef_recur_succ_case2 hs hn
    · have hnot1 : ¬ 2 * (r + 1) ≤ n + 2 := hcase2
      have hnot2 : ¬ 2 * (r + 1) ≤ n + 1 := hcase1
      have hnot3 : ¬ 2 * r ≤ n := by omega
      simp only [dcoef, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, mul_zero, sub_zero]

lemma zonalCoef_div_factorial_eq {s : ℕ} (hs : 2 ≤ s) (m r : ℕ) (hr : 2 * r ≤ m) :
    zonalCoef s m r / ((m - 2 * r).factorial : ℝ) = alpha s m * dcoef s m r := by
  induction r with
  | zero =>
      rw [zonalCoef_zero, dcoef_zero, alpha_eq hs m]
      simp only [Nat.mul_zero, Nat.sub_zero]
      have hm : ((m.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have hA : prodA s m ≠ 0 := ne_of_gt (prodA_pos hs m)
      have hD : prodD s m ≠ 0 := ne_of_gt (prodD_pos hs m)
      field_simp [hm, hA, hD]
  | succ r ih =>
      have hr' : 2 * r ≤ m := by omega
      have ihval := ih hr'
      have hfr : ((m - 2 * r).factorial : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (m - 2 * r)
      have hzr : zonalCoef s m r = alpha s m * dcoef s m r * ((m - 2 * r).factorial : ℝ) := by
        rw [← ihval]
        field_simp [hfr]
      have hden_ne : (2 * ((r + 1 : ℕ) : ℝ) *
          (2 * (m : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + (s : ℝ) - 2)) ≠ 0 := by
        have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
        have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + 1)
        have hle : 2 * ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
        have h2 : 0 < 2 * (m : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + (s : ℝ) - 2 := by nlinarith
        have : 0 < 2 * ((r + 1 : ℕ) : ℝ) *
            (2 * (m : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + (s : ℝ) - 2) :=
          mul_pos (by nlinarith) h2
        exact ne_of_gt this
      have hfr1 : ((m - 2 * (r + 1)).factorial : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (m - 2 * (r + 1))
      have hfact_rel : ((m - 2 * r).factorial : ℝ) =
          ((m - 2 * (r + 1)).factorial : ℝ) *
            (((m : ℝ) - 2 * (r : ℝ)) * ((m : ℝ) - 2 * (r : ℝ) - 1)) := by
        have hN : m - 2 * r = (m - 2 * (r + 1)) + 2 := by omega
        have hEq2 : (m - 2 * (r + 1)) + 2 = ((m - 2 * (r + 1)) + 1) + 1 := by omega
        have hNcast : ((m - 2 * (r + 1) : ℕ) : ℝ) = (m : ℝ) - 2 * (r : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 * (r + 1) ≤ m)]
          push_cast
          ring
        rw [hN, hEq2, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        rw [hNcast]
        ring
      have hfac_r : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hArel : prodA s (m - r) =
          prodA s (m - r - 1) * (2 * (m : ℝ) - 2 * (r : ℝ) - 4 + (s : ℝ)) := by
        have hM := prodA_two_base s (m - r - 2)
        have he1 : m - r - 2 + 2 = m - r := by omega
        have he2 : m - r - 2 + 1 = m - r - 1 := by omega
        rw [he1, he2] at hM
        rw [hM]
        congr 1
        have hsub_cast : ((m - r - 2 : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) - 2 := by
          have h1' : m - r - 2 = m - (r + 2) := by omega
          rw [h1', Nat.cast_sub (by omega : r + 2 ≤ m)]
          push_cast
          ring
        rw [hsub_cast]
        ring
      have hL : zonalCoef s m (r + 1) / ((m - 2 * (r + 1)).factorial : ℝ) =
          alpha s m *
            (-(dcoef s m r * ((m - 2 * r).factorial : ℝ)) /
              (2 * ((r + 1 : ℕ) : ℝ) *
                (2 * (m : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + (s : ℝ) - 2) *
                ((m - 2 * (r + 1)).factorial : ℝ))) := by
        rw [zonalCoef_succ, hzr]
        field_simp [hden_ne, hfr1]
      rw [hL]
      refine mul_left_cancel₀ (ne_of_gt (alpha_pos hs m)) ?_
      simp only [dcoef, ite_eq_left hr, ite_eq_left hr']
      rw [pow_succ (-1 : ℝ) r, pow_succ (2 : ℝ) r, hfact_rel, hArel, hfac_r]
      have hx_ge : (2 : ℝ) ≤ (m : ℝ) - 2 * (r : ℝ) := by
        have hcast : (2 * ((r + 1 : ℕ) : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hr
        push_cast at hcast
        linarith
      have hx1 : (m : ℝ) - 2 * (r : ℝ) ≠ 0 := by nlinarith
      have hx2 : (m : ℝ) - 2 * (r : ℝ) - 1 ≠ 0 := by nlinarith
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      have hD0 : (2 * (m : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + (s : ℝ) - 2) ≠ 0 := by
        have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        push_cast
        have : 0 < 2 * (m : ℝ) - 2 * ((r : ℝ) + 1) + (s : ℝ) - 2 := by nlinarith
        exact ne_of_gt this
      have h2pow : ((2 : ℝ) ^ r) ≠ 0 := by positivity
      have hrfac : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
      rw [show m - (r + 1) = m - r - 1 by omega]
      field_simp [hden_ne, hfr1, hfr, h2pow, hrfac, hx1, hx2, hr1, hD0,
        ne_of_gt (alpha_pos hs m),
        ne_of_gt (prodD_pos hs m), ne_of_gt (prodA_pos hs (m - r - 1))]
      push_cast
      have hD0' : 2 * ((m : ℝ) - (r : ℝ)) - 4 + (s : ℝ) ≠ 0 := by
        have hEq : 2 * ((m : ℝ) - (r : ℝ)) - 4 + (s : ℝ) =
            2 * (m : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + (s : ℝ) - 2 := by
          push_cast
          ring
        rw [hEq]
        exact hD0
      rw [show 2 * ((m : ℝ) - ((r : ℝ) + 1)) + (s : ℝ) - 2 =
          2 * ((m : ℝ) - (r : ℝ)) - 4 + (s : ℝ) by ring]
      field_simp [hD0']

lemma Qpoly_eq_alpha_mul_Pform {s m : ℕ} (hs : 2 ≤ s) :
    Qpoly s m = Polynomial.C (alpha s m) * Pform s m := by
  unfold Qpoly Pform
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have h2r : 2 * r ≤ m := by
    have hlt : r < m / 2 + 1 := Finset.mem_range.mp hr
    have hdiv := Nat.div_add_mod m 2
    have hmod := Nat.mod_lt m (by norm_num : 0 < 2)
    omega
  have hC : Polynomial.C (zonalCoef s m r / ((m - 2 * r).factorial : ℝ)) =
      Polynomial.C (alpha s m) * Polynomial.C (dcoef s m r) := by
    rw [← Polynomial.C_mul, zonalCoef_div_factorial_eq hs m r h2r]
  rw [hC, mul_assoc]

lemma Pform_eval_ext (s m N : ℕ) (hN : m / 2 + 1 ≤ N) (t : ℝ) :
    (Pform s m).eval t = ∑ r ∈ Finset.range N, dcoef s m r * t ^ (m - 2 * r) := by
  unfold Pform
  rw [Polynomial.eval_finsetSum]
  have hterm : ∀ r : ℕ,
      (Polynomial.C (dcoef s m r) * Polynomial.X ^ (m - 2 * r)).eval t
        = dcoef s m r * t ^ (m - 2 * r) := by
    intro r
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  refine Finset.sum_subset ?_ ?_
  · intro r hr
    have hlt : r < m / 2 + 1 := Finset.mem_range.mp hr
    exact Finset.mem_range.mpr (by omega)
  · intro r hrN hrNot
    have hge : m / 2 + 1 ≤ r := by
      have hlt : r < N := Finset.mem_range.mp hrN
      have hnot : ¬ r < m / 2 + 1 := by
        intro hlt'
        exact hrNot (Finset.mem_range.mpr hlt')
      omega
    have h2r : ¬ 2 * r ≤ m := by
      have hdiv := Nat.div_add_mod m 2
      have hmod := Nat.mod_lt m (by norm_num : 0 < 2)
      omega
    rw [dcoef, ite_eq_right h2r, zero_mul]

lemma Pform_recur {s : ℕ} (hs : 2 ≤ s) (n : ℕ) :
    Polynomial.C ((n : ℝ) + (s : ℝ) - 1) * Pform s (n + 2) =
      Polynomial.C (2 * (n : ℝ) + (s : ℝ)) * Polynomial.X * Pform s (n + 1)
        - Polynomial.C ((n + 1 : ℕ) : ℝ) * Pform s n := by
  apply Polynomial.funext
  intro t
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  let N : ℕ := n / 2 + 2
  have hN2 : (n + 2) / 2 + 1 ≤ N := by dsimp [N]; omega
  have hN1 : (n + 1) / 2 + 1 ≤ N := by dsimp [N]; omega
  have hN0 : n / 2 + 1 ≤ N := by dsimp [N]; omega
  have heval2 := Pform_eval_ext s (n + 2) N hN2 t
  have heval1 := Pform_eval_ext s (n + 1) N hN1 t
  have heval0 := Pform_eval_ext s n N hN0 t
  have hRHS1 : t * (Pform s (n + 1)).eval t =
      ∑ r ∈ Finset.range N, dcoef s (n + 1) r * t ^ (n + 2 - 2 * r) := by
    rw [heval1, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    by_cases hle : 2 * r ≤ n + 1
    · have hexp : (n + 1) - 2 * r + 1 = n + 2 - 2 * r := by omega
      calc
        t * (dcoef s (n + 1) r * t ^ ((n + 1) - 2 * r))
            = dcoef s (n + 1) r * (t * t ^ ((n + 1) - 2 * r)) := by ring
        _ = dcoef s (n + 1) r * t ^ ((n + 1) - 2 * r + 1) := by rw [← pow_succ']
        _ = dcoef s (n + 1) r * t ^ (n + 2 - 2 * r) := by rw [hexp]
    · have hzero : dcoef s (n + 1) r = 0 := by rw [dcoef, ite_eq_right hle]
      simp only [hzero, zero_mul, mul_zero]
  have hRHS2 : (Pform s n).eval t =
      ∑ r' ∈ Finset.range N,
        (if r' = 0 then (0 : ℝ) else dcoef s n (r' - 1)) * t ^ (n + 2 - 2 * r') := by
    rw [heval0]
    have hN_eq : N = (n / 2 + 1) + 1 := rfl
    have hsum0 : (∑ r ∈ Finset.range N, dcoef s n r * t ^ (n - 2 * r))
        = ∑ k ∈ Finset.range (n / 2 + 1), dcoef s n k * t ^ (n - 2 * k) := by
      rw [hN_eq, Finset.sum_range_succ]
      have hlast : ¬ 2 * (n / 2 + 1) ≤ n := by
        have hdiv := Nat.div_add_mod n 2
        have hmod := Nat.mod_lt n (by norm_num : 0 < 2)
        omega
      have hz : dcoef s n (n / 2 + 1) = 0 := by rw [dcoef, ite_eq_right hlast]
      rw [hz, zero_mul, add_zero]
    have hshift : (∑ k ∈ Finset.range (n / 2 + 1), dcoef s n k * t ^ (n - 2 * k))
        = ∑ r' ∈ Finset.range N,
          (if r' = 0 then (0 : ℝ) else dcoef s n (r' - 1)) * t ^ (n + 2 - 2 * r') := by
      rw [hN_eq, Finset.sum_range_succ'
        (fun r' => (if r' = 0 then (0 : ℝ) else dcoef s n (r' - 1)) * t ^ (n + 2 - 2 * r'))
        (n / 2 + 1)]
      have hf0 : (if (0 : ℕ) = 0 then (0 : ℝ) else dcoef s n (0 - 1)) * t ^ (n + 2 - 2 * 0) = 0 := by
        simp
      rw [hf0, add_zero]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hklt : k < n / 2 + 1 := Finset.mem_range.mp hk
      have h2k : 2 * k ≤ n := by
        have hdiv := Nat.div_add_mod n 2
        have hmod := Nat.mod_lt n (by norm_num : 0 < 2)
        omega
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [ite_eq_right hne, show (k + 1) - 1 = k by omega,
        show n + 2 - 2 * (k + 1) = n - 2 * k by omega]
    rw [hsum0, hshift]
  have hterm_zero : ∀ r ∈ Finset.range N,
      (((n : ℝ) + (s : ℝ) - 1) * dcoef s (n + 2) r
        - (2 * (n : ℝ) + (s : ℝ)) * dcoef s (n + 1) r
        + ((n + 1 : ℕ) : ℝ) * (if r = 0 then (0 : ℝ) else dcoef s n (r - 1))) = 0 := by
    intro r _
    by_cases hr0 : r = 0
    · subst hr0
      simp
      rw [dcoef_recur_zero hs n]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      simp
      rw [dcoef_recur_succ hs n k]
      push_cast
      ring
  have hzero_sum : (∑ r ∈ Finset.range N,
      (((n : ℝ) + (s : ℝ) - 1) * dcoef s (n + 2) r
        - (2 * (n : ℝ) + (s : ℝ)) * dcoef s (n + 1) r
        + ((n + 1 : ℕ) : ℝ) * (if r = 0 then (0 : ℝ) else dcoef s n (r - 1))) *
        t ^ (n + 2 - 2 * r)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro r hr
    rw [hterm_zero r hr, zero_mul]
  have hsplit : (∑ r ∈ Finset.range N,
      (((n : ℝ) + (s : ℝ) - 1) * dcoef s (n + 2) r
        - (2 * (n : ℝ) + (s : ℝ)) * dcoef s (n + 1) r
        + ((n + 1 : ℕ) : ℝ) * (if r = 0 then (0 : ℝ) else dcoef s n (r - 1))) *
        t ^ (n + 2 - 2 * r))
      = ((n : ℝ) + (s : ℝ) - 1) * (∑ r ∈ Finset.range N,
          dcoef s (n + 2) r * t ^ (n + 2 - 2 * r))
        - (2 * (n : ℝ) + (s : ℝ)) * (∑ r ∈ Finset.range N,
          dcoef s (n + 1) r * t ^ (n + 2 - 2 * r))
        + ((n + 1 : ℕ) : ℝ) * (∑ r ∈ Finset.range N,
          (if r = 0 then (0 : ℝ) else dcoef s n (r - 1)) * t ^ (n + 2 - 2 * r)) := by
    have e1 : (∑ r ∈ Finset.range N,
        (((n : ℝ) + (s : ℝ) - 1) * dcoef s (n + 2) r) * t ^ (n + 2 - 2 * r))
        = ((n : ℝ) + (s : ℝ) - 1) * (∑ r ∈ Finset.range N,
            dcoef s (n + 2) r * t ^ (n + 2 - 2 * r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    have e2 : (∑ r ∈ Finset.range N,
        ((2 * (n : ℝ) + (s : ℝ)) * dcoef s (n + 1) r) * t ^ (n + 2 - 2 * r))
        = (2 * (n : ℝ) + (s : ℝ)) * (∑ r ∈ Finset.range N,
            dcoef s (n + 1) r * t ^ (n + 2 - 2 * r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    have e3 : (∑ r ∈ Finset.range N,
        (((n + 1 : ℕ) : ℝ) * (if r = 0 then (0 : ℝ) else dcoef s n (r - 1))) *
          t ^ (n + 2 - 2 * r))
        = ((n + 1 : ℕ) : ℝ) * (∑ r ∈ Finset.range N,
            (if r = 0 then (0 : ℝ) else dcoef s n (r - 1)) * t ^ (n + 2 - 2 * r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    calc
      ∑ r ∈ Finset.range N,
          (((n : ℝ) + (s : ℝ) - 1) * dcoef s (n + 2) r
            - (2 * (n : ℝ) + (s : ℝ)) * dcoef s (n + 1) r
            + ((n + 1 : ℕ) : ℝ) * (if r = 0 then (0 : ℝ) else dcoef s n (r - 1))) *
            t ^ (n + 2 - 2 * r)
          = (∑ r ∈ Finset.range N, (((n : ℝ) + (s : ℝ) - 1) * dcoef s (n + 2) r) *
                t ^ (n + 2 - 2 * r))
            - (∑ r ∈ Finset.range N, ((2 * (n : ℝ) + (s : ℝ)) * dcoef s (n + 1) r) *
                t ^ (n + 2 - 2 * r))
            + (∑ r ∈ Finset.range N,
                (((n + 1 : ℕ) : ℝ) * (if r = 0 then (0 : ℝ) else dcoef s n (r - 1))) *
                t ^ (n + 2 - 2 * r)) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro r _
            ring
      _ = _ := by rw [e1, e2, e3]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [show (2 * (n : ℝ) + (s : ℝ)) * t * (Pform s (n + 1)).eval t =
      (2 * (n : ℝ) + (s : ℝ)) * (t * (Pform s (n + 1)).eval t) by ring]
  rw [heval2, hRHS1, hRHS2]
  have hmain := hsplit.symm.trans hzero_sum
  linarith

lemma Pform_eq_gegenbauer {s : ℕ} (hs : 2 ≤ s) (m : ℕ) :
    Pform s m = gegenbauerPoly s m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
        simp [Pform, dcoef, prodA, prodD]
    | 1 =>
        simp [Pform, dcoef, prodA, prodD]
    | k + 2 =>
        have hc_ne : Polynomial.C ((k : ℝ) + (s : ℝ) - 1) ≠ 0 := by
          rw [Polynomial.C_ne_zero]
          have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
        apply mul_left_cancel₀ hc_ne
        rw [Pform_recur hs k, ih k (by omega), ih (k + 1) (by omega)]
        exact (gegenbauerPoly_recur' hs k).symm

lemma Qpoly_eq_alpha_mul_gegenbauer {s m : ℕ} (hs : 2 ≤ s) :
    Qpoly s m = Polynomial.C (alpha s m) * gegenbauerPoly s m := by
  rw [Qpoly_eq_alpha_mul_Pform hs, Pform_eq_gegenbauer hs]

lemma Qpoly_eval_eval (s m : ℕ) (t : ℝ) : (Qpoly s m).eval t = Q s m t := by
  unfold Qpoly Q
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

lemma Q_eq_alpha_mul_gegenbauer {s m : ℕ} (hs : 2 ≤ s) (t : ℝ) :
    Q s m t = alpha s m * (gegenbauerPoly s m).eval t := by
  rw [← Qpoly_eval_eval s m t, Qpoly_eq_alpha_mul_gegenbauer hs]
  rw [Polynomial.eval_mul, Polynomial.eval_C]

/-! ### Positive definiteness of normalized Gegenbauer polynomials -/

theorem gegenbauer_psd {s : ℕ} (hs : 2 ≤ s) (m : ℕ) {ι : Type*} [Fintype ι]
    (x : ι → Fin s → ℝ) (hx : ∀ i, ∑ a : Fin s, (x i a) ^ 2 = 1) (w : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, w i * w j *
       (gegenbauerPoly s m).eval (∑ a : Fin s, x i a * x j a) := by
  classical
  match m with
  | 0 =>
      simp only [gegenbauerPoly_zero, Polynomial.eval_one, mul_one]
      have hsq : (∑ i : ι, ∑ j : ι, w i * w j) = (∑ i : ι, w i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.mul_sum]
      rw [hsq]
      exact sq_nonneg _
  | 1 =>
      simp only [gegenbauerPoly_one, Polynomial.eval_X]
      have hsq : (∑ i : ι, ∑ j : ι, w i * w j * (∑ a : Fin s, x i a * x j a))
          = ∑ a : Fin s, (∑ i : ι, w i * x i a) ^ 2 := by
        calc
          ∑ i : ι, ∑ j : ι, w i * w j * (∑ a : Fin s, x i a * x j a)
              = ∑ i : ι, ∑ j : ι, ∑ a : Fin s, w i * w j * (x i a * x j a) := by
                refine Finset.sum_congr rfl ?_
                intro i _
                refine Finset.sum_congr rfl ?_
                intro j _
                rw [Finset.mul_sum]
          _ = ∑ a : Fin s, ∑ i : ι, ∑ j : ι, w i * w j * (x i a * x j a) := by
                rw [Finset.sum_congr rfl
                  (fun i _ => Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                    (f := fun j a => w i * w j * (x i a * x j a)))]
                rw [Finset.sum_comm]
          _ = ∑ a : Fin s, (∑ i : ι, w i * x i a) ^ 2 := by
                refine Finset.sum_congr rfl ?_
                intro a _
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl ?_
                intro i _
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl ?_
                intro j _
                ring
      rw [hsq]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  | k + 2 =>
      let Zx : ι → (Fin s → ℕ) → ℝ := fun i => Z s (k + 2) (x i)
      let Wsum : (Fin s → ℕ) → ℝ := fun α => ∑ i : ι, w i * Zx i α
      have hZZ : ∀ i j : ι,
          fischerInner s (k + 2) (Zx i) (Zx j) =
            Q s (k + 2) (∑ a : Fin s, x i a * x j a) := by
        intro i j
        apply fischerInner_Z_Z hs (by omega) (x i) (x j)
        · simpa [normSq] using hx i
        · simpa [normSq] using hx j
      have hdual : fischerInner s (k + 2) Wsum Wsum =
          ∑ i : ι, ∑ j : ι, w i * w j * fischerInner s (k + 2) (Zx i) (Zx j) := by
        unfold Wsum
        rw [fischerInner_sum_left]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [fischerInner_const_mul_left]
        have h1 : fischerInner s (k + 2) (Zx i) (fun α => ∑ j : ι, w j * Zx j α) =
            ∑ j : ι, w j * fischerInner s (k + 2) (Zx i) (Zx j) := by
          rw [fischerInner_comm, fischerInner_sum_left]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [fischerInner_const_mul_left, fischerInner_comm]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      have hnonneg : 0 ≤ fischerInner s (k + 2) Wsum Wsum := fischerInner_self_nonneg _ _ _
      rw [hdual] at hnonneg
      have hrewrite : (∑ i : ι, ∑ j : ι, w i * w j * fischerInner s (k + 2) (Zx i) (Zx j))
          = alpha s (k + 2) *
              ∑ i : ι, ∑ j : ι, w i * w j *
                (gegenbauerPoly s (k + 2)).eval (∑ a : Fin s, x i a * x j a) := by
        simp only [hZZ]
        simp_rw [Q_eq_alpha_mul_gegenbauer hs]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      rw [hrewrite] at hnonneg
      have hpos : 0 < alpha s (k + 2) := alpha_pos hs (k + 2)
      by_contra hneg
      push Not at hneg
      have : alpha s (k + 2) *
          ∑ i : ι, ∑ j : ι, w i * w j *
            (gegenbauerPoly s (k + 2)).eval (∑ a : Fin s, x i a * x j a) < 0 :=
        mul_neg_of_pos_of_neg hpos hneg
      linarith

lemma gegenbauer_psd_finset {s : ℕ} (hs : 2 ≤ s) (m : ℕ) (C : Finset (Fin s → ℝ))
    (hx : ∀ x ∈ C, ∑ a : Fin s, (x a) ^ 2 = 1) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C,
      (gegenbauerPoly s m).eval (∑ a : Fin s, x a * y a) := by
  classical
  have h := gegenbauer_psd (s := s) hs m (ι := {x // x ∈ C})
    (fun x => x.1) (fun x => hx x.1 x.2) (fun _ => 1)
  have hgoal : (∑ x ∈ C, ∑ y ∈ C,
        (gegenbauerPoly s m).eval (∑ a : Fin s, x a * y a))
      = ∑ x : {x // x ∈ C}, ∑ y : {y // y ∈ C},
          (gegenbauerPoly s m).eval (∑ a : Fin s, x.1 a * y.1 a) := by
    rw [← Finset.sum_coe_sort C
      (fun x => ∑ y ∈ C, (gegenbauerPoly s m).eval (∑ a : Fin s, x a * y a))]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [← Finset.sum_coe_sort C
      (fun y => (gegenbauerPoly s m).eval (∑ a : Fin s, x.1 a * y a))]
  rw [hgoal]
  simpa only [one_mul] using h

theorem gegenbauer_psd_euclidean {s : ℕ} (hs : 2 ≤ s) (m : ℕ) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin s))
    (hx : ∀ i, ‖x i‖ = 1) (w : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, w i * w j *
       (gegenbauerPoly s m).eval (inner ℝ (x i) (x j)) := by
  have hx' : ∀ i, ∑ a : Fin s, ((x i).ofLp a) ^ 2 = 1 := by
    intro i
    have h := hx i
    rw [EuclideanSpace.norm_eq] at h
    have hsq : (∑ a : Fin s, ‖(x i).ofLp a‖ ^ 2) = 1 := by
      have h2 : (√(∑ a : Fin s, ‖(x i).ofLp a‖ ^ 2)) ^ 2 = 1 := by rw [h]; norm_num
      rwa [Real.sq_sqrt (Finset.sum_nonneg (fun a _ => sq_nonneg _))] at h2
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hinner : ∀ i j : ι,
      inner ℝ (x i) (x j) = ∑ a : Fin s, (x i).ofLp a * (x j).ofLp a := by
    intro i j
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl ?_
    intro a _
    simp [mul_comm]
  have h := gegenbauer_psd (s := s) hs m (fun i : ι => (x i).ofLp) hx' w
  simpa [hinner] using h

/-! ### Unconditional Delsarte spherical-code LP bound -/

lemma inner_ge_neg_one {s : ℕ} {x y : Fin s → ℝ}
    (hx : ∑ i : Fin s, (x i) ^ 2 = 1) (hy : ∑ i : Fin s, (y i) ^ 2 = 1) :
    -1 ≤ ∑ i : Fin s, x i * y i := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hsq : (∑ i : Fin s, x i * y i) ^ 2 ≤ 1 := by
    simpa [hx, hy] using hcs
  nlinarith [sq_nonneg (∑ i : Fin s, x i * y i + 1)]

theorem delsarte_spherical_code_bound {s D : ℕ} (hs : 2 ≤ s)
    (C : Finset (Fin s → ℝ)) (γ : ℝ)
    (hunit : ∀ x ∈ C, ∑ i : Fin s, (x i) ^ 2 = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∑ i : Fin s, x i * y i ≤ γ)
    (c : ℕ → ℝ) (f : Polynomial ℝ)
    (hf : f = ∑ k ∈ Finset.range (D + 1), Polynomial.C (c k) * gegenbauerPoly s k)
    (hc0 : 0 < c 0)
    (hc : ∀ k ∈ Finset.Ico 1 (D + 1), 0 ≤ c k)
    (hfneg : ∀ t ∈ Set.Icc (-1) γ, f.eval t ≤ 0) :
    (C.card : ℝ) ≤ f.eval 1 / c 0 := by
  classical
  let S : ℕ → ℝ := fun k =>
    ∑ x ∈ C, ∑ y ∈ C, (gegenbauerPoly s k).eval (∑ i : Fin s, x i * y i)
  have hS0 : S 0 = (C.card : ℝ) ^ 2 := by
    dsimp [S]
    simp only [Polynomial.eval_one]
    have hinner : ∀ x ∈ C, (∑ y ∈ C, (1 : ℝ)) = (C.card : ℝ) := by
      intro x _
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, sq]
  have hS_nonneg : ∀ k : ℕ, 0 ≤ S k := by
    intro k
    dsimp [S]
    apply gegenbauer_psd_finset hs k C hunit
  have hf_eval : ∀ t : ℝ, f.eval t =
      ∑ k ∈ Finset.range (D + 1), c k * (gegenbauerPoly s k).eval t := by
    intro t
    rw [hf, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hdouble_expand :
      (∑ x ∈ C, ∑ y ∈ C, f.eval (∑ i : Fin s, x i * y i))
        = ∑ k ∈ Finset.range (D + 1), c k * S k := by
    simp_rw [hf_eval]
    calc
      ∑ x ∈ C, ∑ y ∈ C, ∑ k ∈ Finset.range (D + 1),
          c k * (gegenbauerPoly s k).eval (∑ i : Fin s, x i * y i)
          = ∑ x ∈ C, ∑ k ∈ Finset.range (D + 1), ∑ y ∈ C,
              c k * (gegenbauerPoly s k).eval (∑ i : Fin s, x i * y i) := by
              refine Finset.sum_congr rfl ?_
              intro x _
              rw [Finset.sum_comm]
      _ = ∑ k ∈ Finset.range (D + 1), ∑ x ∈ C, ∑ y ∈ C,
              c k * (gegenbauerPoly s k).eval (∑ i : Fin s, x i * y i) := by
              rw [Finset.sum_comm]
      _ = ∑ k ∈ Finset.range (D + 1), c k * S k := by
              refine Finset.sum_congr rfl ?_
              intro k _
              dsimp [S]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro x _
              rw [Finset.mul_sum]
  have hlow : c 0 * S 0 ≤ ∑ k ∈ Finset.range (D + 1), c k * S k := by
    rw [Finset.sum_range_succ']
    have htail : 0 ≤ ∑ k ∈ Finset.range D, c (k + 1) * S (k + 1) := by
      refine Finset.sum_nonneg ?_
      intro k hk
      have hk' : k + 1 ∈ Finset.Ico 1 (D + 1) := by
        rw [Finset.mem_Ico]
        have hD : k < D := Finset.mem_range.mp hk
        constructor <;> omega
      exact mul_nonneg (hc (k + 1) hk') (hS_nonneg (k + 1))
    linarith
  have hrow : ∀ x ∈ C,
      (∑ y ∈ C, f.eval (∑ i : Fin s, x i * y i)) ≤ f.eval 1 := by
    intro x hx
    have hdiag : (∑ i : Fin s, x i * x i) = 1 := by
      rw [← hunit x hx]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [← Finset.add_sum_erase C (fun y => f.eval (∑ i : Fin s, x i * y i)) hx]
    have herase : (∑ y ∈ C.erase x, f.eval (∑ i : Fin s, x i * y i)) ≤ 0 := by
      refine Finset.sum_nonpos ?_
      intro y hy
      have hyC : y ∈ C := Finset.mem_of_mem_erase hy
      have hyne : y ≠ x := Finset.ne_of_mem_erase hy
      have hle : (∑ i : Fin s, x i * y i) ≤ γ := hsep x hx y hyC (Ne.symm hyne)
      have hge : -1 ≤ (∑ i : Fin s, x i * y i) :=
        inner_ge_neg_one (hunit x hx) (hunit y hyC)
      exact hfneg (∑ i : Fin s, x i * y i) (Set.mem_Icc.mpr ⟨hge, hle⟩)
    rw [hdiag]
    linarith
  have hup : (∑ x ∈ C, ∑ y ∈ C, f.eval (∑ i : Fin s, x i * y i)) ≤
      (C.card : ℝ) * f.eval 1 := by
    calc
      ∑ x ∈ C, ∑ y ∈ C, f.eval (∑ i : Fin s, x i * y i)
          ≤ ∑ x ∈ C, f.eval 1 := Finset.sum_le_sum hrow
      _ = (C.card : ℝ) * f.eval 1 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hf1 : f.eval 1 = ∑ k ∈ Finset.range (D + 1), c k := by
    rw [hf_eval]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [gegenbauerPoly_eval_one hs k, mul_one]
  have hf1_pos : 0 < f.eval 1 := by
    rw [hf1, Finset.sum_range_succ']
    have htail : 0 ≤ ∑ k ∈ Finset.range D, c (k + 1) := by
      refine Finset.sum_nonneg ?_
      intro k hk
      apply hc
      rw [Finset.mem_Ico]
      have hD : k < D := Finset.mem_range.mp hk
      constructor <;> omega
    linarith
  by_cases hcard : C.card = 0
  · rw [hcard]
    simp only [Nat.cast_zero]
    exact div_nonneg (le_of_lt hf1_pos) (le_of_lt hc0)
  · have hcard_pos : (0 : ℝ) < (C.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard
    have hcomb : c 0 * (C.card : ℝ) ^ 2 ≤ (C.card : ℝ) * f.eval 1 := by
      calc
        c 0 * (C.card : ℝ) ^ 2 = c 0 * S 0 := by rw [hS0]
        _ ≤ ∑ k ∈ Finset.range (D + 1), c k * S k := hlow
        _ = ∑ x ∈ C, ∑ y ∈ C, f.eval (∑ i : Fin s, x i * y i) := hdouble_expand.symm
        _ ≤ (C.card : ℝ) * f.eval 1 := hup
    have hle_mul : c 0 * (C.card : ℝ) ≤ f.eval 1 := by
      have : (C.card : ℝ) * (c 0 * (C.card : ℝ)) ≤ (C.card : ℝ) * f.eval 1 := by
        calc
          (C.card : ℝ) * (c 0 * (C.card : ℝ)) = c 0 * (C.card : ℝ) ^ 2 := by ring
          _ ≤ (C.card : ℝ) * f.eval 1 := hcomb
      exact le_of_mul_le_mul_left this hcard_pos
    rw [le_div_iff₀ hc0]
    linarith

theorem delsarte_spherical_code_bound_odd_sos {s D : ℕ} (hs : 2 ≤ s)
    (C : Finset (Fin s → ℝ)) (γ : ℝ) (f Q : Polynomial ℝ) (c : ℕ → ℝ)
    (hunit : ∀ x ∈ C, ∑ i : Fin s, (x i) ^ 2 = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∑ i : Fin s, x i * y i ≤ γ)
    (hf_sos : f = (Polynomial.X - Polynomial.C γ) * Q ^ 2)
    (hf : f = ∑ k ∈ Finset.range (D + 1), Polynomial.C (c k) * gegenbauerPoly s k)
    (hc0 : 0 < c 0)
    (hc : ∀ k ∈ Finset.Ico 1 (D + 1), 0 ≤ c k) :
    (C.card : ℝ) ≤ f.eval 1 / c 0 := by
  refine delsarte_spherical_code_bound hs C γ hunit hsep c f hf hc0 hc ?_
  intro t ht
  rw [hf_sos]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (sq_nonneg (Q.eval t))

theorem delsarte_spherical_code_bound_even_sos {s D : ℕ} (hs : 2 ≤ s)
    (C : Finset (Fin s → ℝ)) (γ : ℝ) (f Q : Polynomial ℝ) (c : ℕ → ℝ)
    (hunit : ∀ x ∈ C, ∑ i : Fin s, (x i) ^ 2 = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∑ i : Fin s, x i * y i ≤ γ)
    (hf_sos : f = (1 + Polynomial.X) * (Polynomial.X - Polynomial.C γ) * Q ^ 2)
    (hf : f = ∑ k ∈ Finset.range (D + 1), Polynomial.C (c k) * gegenbauerPoly s k)
    (hc0 : 0 < c 0)
    (hc : ∀ k ∈ Finset.Ico 1 (D + 1), 0 ≤ c k) :
    (C.card : ℝ) ≤ f.eval 1 / c 0 := by
  refine delsarte_spherical_code_bound hs C γ hunit hsep c f hf hc0 hc ?_
  intro t ht
  rw [hf_sos]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow]
  have h1 : 0 ≤ 1 + t := by linarith [ht.1]
  have h2 : t - γ ≤ 0 := by linarith [ht.2]
  have h3 : 0 ≤ (Q.eval t) ^ 2 := sq_nonneg _
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3

end

end OddDftAndDelsarteLean4
