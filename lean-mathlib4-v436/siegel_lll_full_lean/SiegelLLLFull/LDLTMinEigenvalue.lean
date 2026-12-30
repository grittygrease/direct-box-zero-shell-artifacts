import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Sharp Minimum-Eigenvalue Lower Bounds for Size-Reduced `LDLᵀ` Factorizations

This module proves:
1. Elementary Euclidean spectral-norm (`opNorm2`) and Frobenius-norm (`frobNormSq`)
   utilities for real `s × s` matrices, avoiding typeclass wrapper overhead.
2. Exact forward-substitution inverse `B = unitLowerInv L` of any unit lower-triangular
   matrix `L`, satisfying `L * B = 1` and `B * L = 1`.
3. Entrywise majorization `|B_{ij}| ≤ (B_*)_{ij}` for every size-reduced unit
   lower-triangular matrix `L` (`|L_{ij}| ≤ 1/2` for `j < i`), where
   `(B_*)_{ii} = 1` and `(B_*)_{ij} = (1/2)(3/2)^{i-j-1}` for `j < i`.
4. Exact Frobenius-norm identity `‖B_*‖_F² = f_s`, where
   `f_s = (4/5) s + (4/25) ((9/4)^s - 1) = (9 (9/4)^{s-1} + 20 s - 4) / 25` (for `s ≥ 1`),
   and the inequality `f_s ≤ (9/4)^{s-1}` for `s ≥ 1`.
5. Sharp minimum-eigenvalue lower bounds for `Y = L diag(d) Lᵀ` with `d_* ≤ d_i`:
   - `λ_min(Y) ≥ d_* / ρ_s` where `ρ_s = ‖B_*‖_2²` (exact, attained at `L = L_*`, `D = d_* I`),
   - `λ_min(Y) ≥ d_* / f_s`,
   - `λ_min(Y) ≥ d_* (4/9)^{s-1}`.
6. Concrete evaluation at `s = 16`: `69043 < f_16 < 69044` (`f_16 ≤ 69044`, ~`16.0752` bits).
-/

namespace SiegelLLLFull

open scoped BigOperators Matrix

noncomputable section

/-! ## 1. Quadratic Forms, Frobenius Norm, and Spectral Operator Norm -/

/-- Squared Euclidean norm `‖v‖₂² = ∑_i v_i²` on `Fin s → ℝ`. -/
def normSq {s : ℕ} (v : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, (v i) ^ 2

/-- Quadratic form `vᵀ Y v = ∑_i ∑_j v_i Y_{ij} v_j`. -/
def quadForm {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, v i * Y i j * v j

/-- Squared Frobenius norm `‖A‖_F² = ∑_i ∑_j A_{ij}²`. -/
def frobNormSq {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, (A i j) ^ 2

/-- Euclidean spectral operator norm `‖A‖₂ = sup { ‖Av‖₂ : ‖v‖₂ ≤ 1 }`. -/
def opNorm2 {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin s → ℝ, normSq v ≤ 1 ∧ r = Real.sqrt (normSq (A.mulVec v)) }

lemma normSq_nonneg {s : ℕ} (v : Fin s → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma normSq_zero {s : ℕ} : normSq (0 : Fin s → ℝ) = 0 := by
  simp [normSq]

lemma normSq_smul {s : ℕ} (c : ℝ) (v : Fin s → ℝ) : normSq (c • v) = c ^ 2 * normSq v := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma normSq_eq_zero_iff {s : ℕ} (v : Fin s → ℝ) : normSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi : (v i) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j : Fin s => (v j) ^ 2)
        (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      have hnn := sq_nonneg (v i)
      linarith [show normSq v = ∑ j : Fin s, (v j) ^ 2 from rfl]
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; exact normSq_zero

lemma normSq_eq_dotProduct {s : ℕ} (v : Fin s → ℝ) : normSq v = dotProduct v v := by
  unfold normSq dotProduct
  refine Finset.sum_congr rfl fun i _ => by ring

lemma quadForm_eq_dotProduct_mulVec {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    quadForm Y v = dotProduct v (Y.mulVec v) := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobNormSq_nonneg {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNormSq_transpose {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    frobNormSq Aᵀ = frobNormSq A := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  rfl

lemma abs_dotProduct_le {s : ℕ} (u v : Fin s → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (normSq u) * Real.sqrt (normSq v) := by
  have hsq : (dotProduct u v) ^ 2 ≤ normSq u * normSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hnn : 0 ≤ Real.sqrt (normSq u) * Real.sqrt (normSq v) := by positivity
  rw [← Real.sqrt_mul (normSq_nonneg u)]
  calc |dotProduct u v|
      = Real.sqrt ((dotProduct u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (normSq u * normSq v) := Real.sqrt_le_sqrt hsq

lemma sqrt_normSq_add_le {s : ℕ} (u v : Fin s → ℝ) :
    Real.sqrt (normSq (u + v)) ≤ Real.sqrt (normSq u) + Real.sqrt (normSq v) := by
  have hsq : normSq (u + v) = normSq u + 2 * dotProduct u v + normSq v := by
    unfold normSq dotProduct
    have : ∀ i : Fin s, (u i + v i) ^ 2 = u i ^ 2 + 2 * (u i * v i) + v i ^ 2 := fun i => by ring
    simp only [Pi.add_apply, this, Finset.sum_add_distrib, Finset.mul_sum]
  have hcs := le_trans (le_abs_self _) (abs_dotProduct_le u v)
  have hle : normSq (u + v) ≤ (Real.sqrt (normSq u) + Real.sqrt (normSq v)) ^ 2 := by
    rw [hsq, add_sq, Real.sq_sqrt (normSq_nonneg u), Real.sq_sqrt (normSq_nonneg v)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩

lemma normSq_mulVec_le_frobNormSq {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    normSq (A.mulVec v) ≤ frobNormSq A * normSq v := by
  unfold normSq frobNormSq Matrix.mulVec dotProduct
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v

private lemma opNorm2_set_nonempty {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    { r : ℝ | ∃ v : Fin s → ℝ, normSq v ≤ 1 ∧ r = Real.sqrt (normSq (A.mulVec v)) }.Nonempty :=
  ⟨0, 0, by simp [normSq_zero], by simp [normSq_zero]⟩

private lemma opNorm2_set_bddAbove {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    BddAbove { r : ℝ | ∃ v : Fin s → ℝ, normSq v ≤ 1 ∧ r = Real.sqrt (normSq (A.mulVec v)) } := by
  refine ⟨Real.sqrt (frobNormSq A), ?_⟩
  rintro r ⟨v, hv, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  calc normSq (A.mulVec v)
      ≤ frobNormSq A * normSq v := normSq_mulVec_le_frobNormSq A v
    _ ≤ frobNormSq A * 1 := mul_le_mul_of_nonneg_left hv (frobNormSq_nonneg A)
    _ = frobNormSq A := mul_one _

lemma opNorm2_nonneg {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) : 0 ≤ opNorm2 A :=
  le_csSup (opNorm2_set_bddAbove A) ⟨0, by simp [normSq_zero], by simp [normSq_zero]⟩

lemma opNorm2_le_frobNorm {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    opNorm2 A ≤ Real.sqrt (frobNormSq A) := by
  refine csSup_le (opNorm2_set_nonempty A) ?_
  rintro r ⟨v, hv, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  calc normSq (A.mulVec v)
      ≤ frobNormSq A * normSq v := normSq_mulVec_le_frobNormSq A v
    _ ≤ frobNormSq A * 1 := mul_le_mul_of_nonneg_left hv (frobNormSq_nonneg A)
    _ = frobNormSq A := mul_one _

lemma opNorm2_sq_le_frobNormSq {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    (opNorm2 A) ^ 2 ≤ frobNormSq A := by
  have h := opNorm2_le_frobNorm A
  calc (opNorm2 A) ^ 2
      ≤ (Real.sqrt (frobNormSq A)) ^ 2 := pow_le_pow_left₀ (opNorm2_nonneg A) h 2
    _ = frobNormSq A := Real.sq_sqrt (frobNormSq_nonneg A)

lemma opNorm2_le_of_mulVec_sq {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v : Fin s → ℝ, normSq (A.mulVec v) ≤ C ^ 2 * normSq v) :
    opNorm2 A ≤ C := by
  refine csSup_le (opNorm2_set_nonempty A) ?_
  rintro r ⟨v, hv, rfl⟩
  refine Real.sqrt_le_iff.mpr ⟨hC, ?_⟩
  calc normSq (A.mulVec v)
      ≤ C ^ 2 * normSq v := h v
    _ ≤ C ^ 2 * 1 := mul_le_mul_of_nonneg_left hv (sq_nonneg C)
    _ = C ^ 2 := mul_one _

lemma opNorm2_mulVec_le {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    Real.sqrt (normSq (A.mulVec v)) ≤ opNorm2 A * Real.sqrt (normSq v) := by
  by_cases hv : normSq v = 0
  · have hv0 : v = 0 := (normSq_eq_zero_iff v).mp hv
    simp [hv0, normSq_zero]
  · have hvpos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv)
    set n : ℝ := Real.sqrt (normSq v)
    have hnpos : 0 < n := Real.sqrt_pos.mpr hvpos
    set w : Fin s → ℝ := n⁻¹ • v
    have hw : normSq w ≤ 1 := by
      rw [normSq_smul, inv_pow, Real.sq_sqrt hvpos.le, inv_mul_cancel₀ hvpos.ne']
    have hmem : Real.sqrt (normSq (A.mulVec w)) ≤ opNorm2 A :=
      le_csSup (opNorm2_set_bddAbove A) ⟨w, hw, rfl⟩
    have hscale : Real.sqrt (normSq (A.mulVec w)) = n⁻¹ * Real.sqrt (normSq (A.mulVec v)) := by
      rw [Matrix.mulVec_smul, normSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hscale] at hmem
    have := mul_le_mul_of_nonneg_left hmem hnpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul, mul_comm] at this
    exact this

lemma opNorm2_mulVec_sq_le {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    normSq (A.mulVec v) ≤ (opNorm2 A) ^ 2 * normSq v := by
  have h := opNorm2_mulVec_le A v
  calc normSq (A.mulVec v)
      = (Real.sqrt (normSq (A.mulVec v))) ^ 2 := (Real.sq_sqrt (normSq_nonneg _)).symm
    _ ≤ (opNorm2 A * Real.sqrt (normSq v)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    _ = (opNorm2 A) ^ 2 * normSq v := by rw [mul_pow, Real.sq_sqrt (normSq_nonneg v)]

lemma opNorm2_sq_ge_of_witness {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) {v : Fin s → ℝ}
    (hv : 0 < normSq v) :
    normSq (A.mulVec v) / normSq v ≤ (opNorm2 A) ^ 2 := by
  rw [div_le_iff₀ hv]
  exact opNorm2_mulVec_sq_le A v

lemma opNorm2_le_iff {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} {C : ℝ} (hC : 0 ≤ C) :
    opNorm2 A ≤ C ↔ ∀ v : Fin s → ℝ, normSq (A.mulVec v) ≤ C ^ 2 * normSq v := by
  constructor
  · intro h v
    exact (opNorm2_mulVec_sq_le A v).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm2_nonneg A) h 2) (normSq_nonneg v))
  · exact opNorm2_le_of_mulVec_sq hC

lemma abs_quadForm_le_opNorm2 {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    |quadForm A v| ≤ opNorm2 A * normSq v := by
  rw [quadForm_eq_dotProduct_mulVec]
  calc |dotProduct v (A.mulVec v)|
      ≤ Real.sqrt (normSq v) * Real.sqrt (normSq (A.mulVec v)) := abs_dotProduct_le v _
    _ ≤ Real.sqrt (normSq v) * (opNorm2 A * Real.sqrt (normSq v)) :=
        mul_le_mul_of_nonneg_left (opNorm2_mulVec_le A v) (Real.sqrt_nonneg _)
    _ = opNorm2 A * (Real.sqrt (normSq v)) ^ 2 := by ring
    _ = opNorm2 A * normSq v := by rw [Real.sq_sqrt (normSq_nonneg v)]

lemma opNorm2_transpose_le {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    opNorm2 Aᵀ ≤ opNorm2 A := by
  refine opNorm2_le_of_mulVec_sq (opNorm2_nonneg A) fun v => ?_
  set w : Fin s → ℝ := Aᵀ.mulVec v
  by_cases hw : normSq w = 0
  · rw [hw]; exact mul_nonneg (sq_nonneg _) (normSq_nonneg v)
  · have hwpos : 0 < normSq w := lt_of_le_of_ne (normSq_nonneg w) (Ne.symm hw)
    have hid : normSq w = dotProduct (A.mulVec w) v := by
      rw [normSq_eq_dotProduct]
      calc dotProduct w (Aᵀ.mulVec v)
          = dotProduct (Matrix.vecMul w Aᵀ) v := Matrix.dotProduct_mulVec w Aᵀ v
        _ = dotProduct (A.mulVec w) v := by rw [Matrix.vecMul_transpose]
    have hcs : normSq w ≤ opNorm2 A * Real.sqrt (normSq w) * Real.sqrt (normSq v) := by
      calc normSq w
          = dotProduct (A.mulVec w) v := hid
        _ ≤ |dotProduct (A.mulVec w) v| := le_abs_self _
        _ ≤ Real.sqrt (normSq (A.mulVec w)) * Real.sqrt (normSq v) := abs_dotProduct_le _ _
        _ ≤ (opNorm2 A * Real.sqrt (normSq w)) * Real.sqrt (normSq v) :=
            mul_le_mul_of_nonneg_right (opNorm2_mulVec_le A w) (Real.sqrt_nonneg _)
    have hsqrt_pos : 0 < Real.sqrt (normSq w) := Real.sqrt_pos.mpr hwpos
    have hsqrt_le : Real.sqrt (normSq w) ≤ opNorm2 A * Real.sqrt (normSq v) := by
      have hsq : Real.sqrt (normSq w) * Real.sqrt (normSq w) ≤
          Real.sqrt (normSq w) * (opNorm2 A * Real.sqrt (normSq v)) := by
        calc Real.sqrt (normSq w) * Real.sqrt (normSq w)
            = normSq w := Real.mul_self_sqrt hwpos.le
          _ ≤ opNorm2 A * Real.sqrt (normSq w) * Real.sqrt (normSq v) := hcs
          _ = Real.sqrt (normSq w) * (opNorm2 A * Real.sqrt (normSq v)) := by ring
      exact le_of_mul_le_mul_left hsq hsqrt_pos
    calc normSq w
        = (Real.sqrt (normSq w)) ^ 2 := (Real.sq_sqrt hwpos.le).symm
      _ ≤ (opNorm2 A * Real.sqrt (normSq v)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      _ = (opNorm2 A) ^ 2 * normSq v := by rw [mul_pow, Real.sq_sqrt (normSq_nonneg v)]

lemma opNorm2_transpose {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    opNorm2 Aᵀ = opNorm2 A :=
  le_antisymm (opNorm2_transpose_le A) (by simpa using opNorm2_transpose_le Aᵀ)

lemma opNorm2_add_le {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ) :
    opNorm2 (A + B) ≤ opNorm2 A + opNorm2 B := by
  refine opNorm2_le_of_mulVec_sq (add_nonneg (opNorm2_nonneg A) (opNorm2_nonneg B)) fun v => ?_
  have h1 : Real.sqrt (normSq ((A + B).mulVec v)) ≤
      (opNorm2 A + opNorm2 B) * Real.sqrt (normSq v) := by
    rw [Matrix.add_mulVec]
    calc Real.sqrt (normSq (A.mulVec v + B.mulVec v))
        ≤ Real.sqrt (normSq (A.mulVec v)) + Real.sqrt (normSq (B.mulVec v)) :=
            sqrt_normSq_add_le _ _
      _ ≤ opNorm2 A * Real.sqrt (normSq v) + opNorm2 B * Real.sqrt (normSq v) :=
            add_le_add (opNorm2_mulVec_le A v) (opNorm2_mulVec_le B v)
      _ = (opNorm2 A + opNorm2 B) * Real.sqrt (normSq v) := by ring
  calc normSq ((A + B).mulVec v)
      = (Real.sqrt (normSq ((A + B).mulVec v))) ^ 2 := (Real.sq_sqrt (normSq_nonneg _)).symm
    _ ≤ ((opNorm2 A + opNorm2 B) * Real.sqrt (normSq v)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ = (opNorm2 A + opNorm2 B) ^ 2 * normSq v := by rw [mul_pow, Real.sq_sqrt (normSq_nonneg v)]

lemma opNorm2_neg {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) : opNorm2 (-A) = opNorm2 A := by
  unfold opNorm2
  congr 1
  ext r
  constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, hv, ?_⟩ <;>
    simp [Matrix.neg_mulVec, normSq]

lemma opNorm2_sub_le {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ) :
    opNorm2 (A - B) ≤ opNorm2 A + opNorm2 B := by
  rw [sub_eq_add_neg]
  exact (opNorm2_add_le A (-B)).trans (by rw [opNorm2_neg])

lemma opNorm2_mul_le {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ) :
    opNorm2 (A * B) ≤ opNorm2 A * opNorm2 B := by
  refine opNorm2_le_of_mulVec_sq (mul_nonneg (opNorm2_nonneg A) (opNorm2_nonneg B)) fun v => ?_
  rw [← Matrix.mulVec_mulVec]
  calc normSq (A.mulVec (B.mulVec v))
      ≤ (opNorm2 A) ^ 2 * normSq (B.mulVec v) := opNorm2_mulVec_sq_le A _
    _ ≤ (opNorm2 A) ^ 2 * ((opNorm2 B) ^ 2 * normSq v) :=
        mul_le_mul_of_nonneg_left (opNorm2_mulVec_sq_le B v) (sq_nonneg _)
    _ = (opNorm2 A * opNorm2 B) ^ 2 * normSq v := by ring

lemma opNorm2_congruence_le {s : ℕ} (U E : Matrix (Fin s) (Fin s) ℝ) :
    opNorm2 (Uᵀ * E * U) ≤ (opNorm2 U) ^ 2 * opNorm2 E := by
  calc opNorm2 (Uᵀ * E * U)
      ≤ opNorm2 (Uᵀ * E) * opNorm2 U := opNorm2_mul_le _ _
    _ ≤ (opNorm2 Uᵀ * opNorm2 E) * opNorm2 U :=
        mul_le_mul_of_nonneg_right (opNorm2_mul_le _ _) (opNorm2_nonneg U)
    _ = (opNorm2 U) ^ 2 * opNorm2 E := by rw [opNorm2_transpose]; ring

lemma opNorm2_le_s_mul_entry {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hent : ∀ i j : Fin s, |A i j| ≤ δ) :
    opNorm2 A ≤ (s : ℝ) * δ := by
  have hF : frobNormSq A ≤ ((s : ℝ) * δ) ^ 2 := by
    unfold frobNormSq
    calc ∑ i : Fin s, ∑ j : Fin s, (A i j) ^ 2
        ≤ ∑ _i : Fin s, ∑ _j : Fin s, δ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [← sq_abs (A i j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
      _ = ((s : ℝ) * δ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc opNorm2 A
      ≤ Real.sqrt (frobNormSq A) := opNorm2_le_frobNorm A
    _ ≤ Real.sqrt (((s : ℝ) * δ) ^ 2) := Real.sqrt_le_sqrt hF
    _ = (s : ℝ) * δ := Real.sqrt_sq (by positivity)

lemma opNorm2_one {s : ℕ} (hs : 1 ≤ s) : opNorm2 (1 : Matrix (Fin s) (Fin s) ℝ) = 1 := by
  have hle : opNorm2 (1 : Matrix (Fin s) (Fin s) ℝ) ≤ 1 :=
    opNorm2_le_of_mulVec_sq (by norm_num) fun v => by simp
  let e0 : Fin s → ℝ := fun i => if i = ⟨0, hs⟩ then 1 else 0
  have he0 : normSq e0 = 1 := by
    simp [normSq, e0]
  have hge : 1 ≤ opNorm2 (1 : Matrix (Fin s) (Fin s) ℝ) :=
    le_csSup (opNorm2_set_bddAbove 1) ⟨e0, he0.le, by simp [he0]⟩
  exact le_antisymm hle hge

lemma opNorm2_zero {s : ℕ} : opNorm2 (0 : Matrix (Fin s) (Fin s) ℝ) = 0 :=
  le_antisymm (opNorm2_le_of_mulVec_sq le_rfl fun v => by simp [normSq_zero]) (opNorm2_nonneg 0)

/-! ## 2. Unit Lower-Triangular `LDLᵀ` Factorizations and Forward-Substitution Inverse -/

/-- A square matrix `L` is unit lower triangular: `L_{ii} = 1` and `L_{ij} = 0` for `i < j`. -/
def IsUnitLowerTri {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  (∀ i : Fin s, L i i = 1) ∧ (∀ i j : Fin s, i < j → L i j = 0)

/-- A unit lower-triangular matrix is size-reduced if `|L_{ij}| ≤ 1/2` for all `j < i`. -/
def IsSizeReducedLower {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  IsUnitLowerTri L ∧ ∀ i j : Fin s, j < i → |L i j| ≤ 1 / 2

/-- `LDLᵀ` factorization `Y = L diag(d) Lᵀ`. -/
def IsLDLT {s : ℕ} (Y L : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℝ) : Prop :=
  Y = L * Matrix.diagonal d * Lᵀ

/-- Forward-substitution entries of `B = L⁻¹` for a unit lower-triangular matrix `L`. -/
def unitLowerInvEntry {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) (j : Fin s) :
    ∀ i : ℕ, i < s → ℝ
  | i, hi =>
      if _hlt : i < j.val then 0
      else if _heq : i = j.val then 1
      else - ∑ k : Fin s,
        if _hk : j.val ≤ k.val ∧ k.val < i then
          L ⟨i, hi⟩ k * unitLowerInvEntry L j k.val k.isLt
        else 0
termination_by i => i

/-- Explicit inverse `B = L⁻¹` of a unit lower-triangular matrix `L`. -/
def unitLowerInv {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => unitLowerInvEntry L j i.val i.isLt

lemma unitLowerInv_lt {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) {i j : Fin s} (hij : i < j) :
    unitLowerInv L i j = 0 := by
  unfold unitLowerInv
  rw [Matrix.of_apply, unitLowerInvEntry]
  simp [Fin.lt_def.mp hij]

lemma unitLowerInv_diag {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) (i : Fin s) :
    unitLowerInv L i i = 1 := by
  unfold unitLowerInv
  rw [Matrix.of_apply, unitLowerInvEntry]
  simp

lemma unitLowerInv_gt {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) {i j : Fin s} (hji : j < i) :
    unitLowerInv L i j =
      - ∑ k : Fin s,
        if j.val ≤ k.val ∧ k.val < i.val then L i k * unitLowerInv L k j else 0 := by
  unfold unitLowerInv
  conv_lhs => rw [Matrix.of_apply, unitLowerInvEntry]
  have h1 : ¬ i.val < j.val := not_lt.mpr (le_of_lt (Fin.lt_def.mp hji))
  have h2 : ¬ i.val = j.val := ne_of_gt (Fin.lt_def.mp hji)
  simp [h1, h2]

lemma unitLowerInv_isUnitLowerTri {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) :
    IsUnitLowerTri (unitLowerInv L) :=
  ⟨unitLowerInv_diag L, fun _ _ h => unitLowerInv_lt L h⟩

theorem mul_unitLowerInv {s : ℕ} {L : Matrix (Fin s) (Fin s) ℝ} (hL : IsUnitLowerTri L) :
    L * unitLowerInv L = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i < j
  · have : ¬ i = j := ne_of_lt hij
    simp only [this, ite_false]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i < k
    · rw [hL.2 i k hik, zero_mul]
    · have hkj : k < j := lt_of_le_of_lt (not_lt.mp hik) hij
      rw [unitLowerInv_lt L hkj, mul_zero]
  · by_cases heq : i = j
    · subst heq
      simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · rw [hL.1 i, unitLowerInv_diag L i, mul_one]
      · intro k _ hki
        by_cases hik : i < k
        · rw [hL.2 i k hik, zero_mul]
        · have hki' : k < i := lt_of_le_of_ne (not_lt.mp hik) hki
          rw [unitLowerInv_lt L hki', mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq)
      simp only [heq, ite_false]
      have hsplit : ∑ k : Fin s, L i k * unitLowerInv L k j =
          unitLowerInv L i j +
            ∑ k : Fin s,
              if j.val ≤ k.val ∧ k.val < i.val then L i k * unitLowerInv L k j else 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun k => L i k * unitLowerInv L k j)
          (Finset.mem_univ i), hL.1 i, one_mul]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ
          (fun k => if j.val ≤ k.val ∧ k.val < i.val then L i k * unitLowerInv L k j else 0)
          (Finset.mem_univ i)]
        simp only [lt_self_iff_false, and_false, ite_false, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki_ne : k ≠ i := Finset.ne_of_mem_erase hk
        by_cases hik : i < k
        · simp [hL.2 i k hik]
        · have hki_lt : k.val < i.val := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hik) hki_ne)
          by_cases hjk : j.val ≤ k.val
          · simp [hjk, hki_lt]
          · have hkj : k < j := Fin.lt_def.mpr (not_le.mp hjk)
            simp [hjk, unitLowerInv_lt L hkj]
      rw [hsplit, unitLowerInv_gt L hji]
      ring

theorem unitLowerInv_mul {s : ℕ} {L : Matrix (Fin s) (Fin s) ℝ} (hL : IsUnitLowerTri L) :
    unitLowerInv L * L = 1 :=
  mul_eq_one_comm.mp (mul_unitLowerInv hL)

/-! ## 3. Extremal Matrix `B_*`, Sharp Entrywise Bound, and Closed-Form `f_s` -/

/-- Entry `(B_*)_{ij}`: `0` for `i < j`, `1` for `i = j`, and `(1/2)(3/2)^{i-j-1}` for `i > j`. -/
def BstarEntry (i j : ℕ) : ℝ :=
  if i < j then 0
  else if i = j then 1
  else (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (i - j - 1)

/-- Extremal inverse matrix `B_* = L_*⁻¹` of size `s × s`. -/
def BstarMat (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => BstarEntry i.val j.val

/-- Extremal size-reduced unit lower-triangular matrix `L_*` (`-1/2` strictly below diagonal). -/
def LstarMat (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j =>
    if i < j then 0 else if i = j then 1 else -(1 / 2 : ℝ)

lemma LstarMat_isSizeReducedLower (s : ℕ) : IsSizeReducedLower (LstarMat s) := by
  refine ⟨⟨fun i => by simp [LstarMat], fun i j h => by simp [LstarMat, h]⟩, ?_⟩
  intro i j hji
  have h1 : ¬ i < j := not_lt.mpr hji.le
  have h2 : ¬ i = j := ne_of_gt hji
  simp [LstarMat, h1, h2]

lemma BstarEntry_nonneg (i j : ℕ) : 0 ≤ BstarEntry i j := by
  unfold BstarEntry
  split_ifs <;> positivity

lemma half_sum_BstarEntry {j i : ℕ} (hji : j < i) :
    (1 / 2 : ℝ) * (∑ k ∈ Finset.Ico j i, BstarEntry k j) = BstarEntry i j := by
  induction i with
  | zero => omega
  | succ m ih =>
      by_cases hjm : j = m
      · subst hjm
        simp [BstarEntry]
      · have hjm' : j < m := by omega
        have hstep := ih hjm'
        rw [Finset.sum_Ico_succ_top (by omega : j ≤ m)]
        have hm_val : BstarEntry m j = (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - j - 1) := by
          unfold BstarEntry
          have h1 : ¬ m < j := by omega
          have h2 : ¬ m = j := by omega
          simp [h1, h2]
        have hms_val : BstarEntry (m + 1) j = (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - j) := by
          unfold BstarEntry
          have h1 : ¬ m + 1 < j := by omega
          have h2 : ¬ m + 1 = j := by omega
          have hsub : m + 1 - j - 1 = m - j := by omega
          simp [h1, h2, hsub]
        rw [mul_add, hstep, hm_val, hms_val]
        have hstep_pow : (3 / 2 : ℝ) ^ (m - j) = (3 / 2 : ℝ) ^ (m - j - 1) * (3 / 2 : ℝ) := by
          conv_lhs => rw [show m - j = (m - j - 1) + 1 by omega, pow_succ]
        rw [hstep_pow]
        ring

lemma sum_Ico_eq_fin_filter {s : ℕ} (j i : Fin s) (f : ℕ → ℝ) :
    (∑ k : Fin s, if j.val ≤ k.val ∧ k.val < i.val then f k.val else 0) =
      ∑ k ∈ Finset.Ico j.val i.val, f k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_Ico.mpr hk
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨⟨k, lt_trans hk.2 i.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hk.1, hk.2⟩
  · intro _ _; rfl

/-- Sharp entrywise bound: for any size-reduced unit lower-triangular `L`,
    `|(L⁻¹)_{ij}| ≤ (B_*)_{ij}` for all `i, j`. -/
theorem abs_unitLowerInv_le_Bstar {s : ℕ} {L : Matrix (Fin s) (Fin s) ℝ}
    (hL : IsSizeReducedLower L) (i j : Fin s) :
    |unitLowerInv L i j| ≤ BstarEntry i.val j.val := by
  have hmain : ∀ n : ℕ, ∀ hn : n < s, |unitLowerInv L ⟨n, hn⟩ j| ≤ BstarEntry n j.val := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn
        by_cases hlt : n < j.val
        · have : (⟨n, hn⟩ : Fin s) < j := Fin.lt_def.mpr hlt
          rw [unitLowerInv_lt L this, abs_zero]
          simp [BstarEntry, hlt]
        · by_cases heq : n = j.val
          · have : (⟨n, hn⟩ : Fin s) = j := Fin.ext heq
            rw [this, unitLowerInv_diag L j, abs_one]
            simp [BstarEntry, heq]
          · have hjn : j.val < n := by omega
            have hji : j < (⟨n, hn⟩ : Fin s) := Fin.lt_def.mpr hjn
            rw [unitLowerInv_gt L hji, abs_neg]
            calc |∑ k : Fin s,
                    if j.val ≤ k.val ∧ k.val < n
                    then L ⟨n, hn⟩ k * unitLowerInv L k j else 0|
                ≤ ∑ k : Fin s,
                    |if j.val ≤ k.val ∧ k.val < n
                    then L ⟨n, hn⟩ k * unitLowerInv L k j else 0| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k : Fin s,
                    if j.val ≤ k.val ∧ k.val < n
                    then (1 / 2 : ℝ) * BstarEntry k.val j.val else 0 := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    split_ifs with hk
                    · rw [abs_mul]
                      have hkn : k < (⟨n, hn⟩ : Fin s) := Fin.lt_def.mpr hk.2
                      exact mul_le_mul (hL.2 ⟨n, hn⟩ k hkn) (ih k.val hk.2 k.isLt)
                        (abs_nonneg _) (by norm_num)
                    · simp
              _ = (1 / 2 : ℝ) * ∑ k : Fin s,
                    if j.val ≤ k.val ∧ k.val < n then BstarEntry k.val j.val else 0 := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
              _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico j.val n, BstarEntry k j.val := by
                    rw [sum_Ico_eq_fin_filter j ⟨n, hn⟩ (fun k => BstarEntry k j.val)]
              _ = BstarEntry n j.val := half_sum_BstarEntry hjn
  exact hmain i.val i.isLt

theorem unitLowerInv_Lstar_eq_Bstar (s : ℕ) : unitLowerInv (LstarMat s) = BstarMat s := by
  ext i j
  have hmain : ∀ n : ℕ, ∀ hn : n < s, unitLowerInv (LstarMat s) ⟨n, hn⟩ j = BstarEntry n j.val := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn
        by_cases hlt : n < j.val
        · have : (⟨n, hn⟩ : Fin s) < j := Fin.lt_def.mpr hlt
          rw [unitLowerInv_lt _ this]
          simp [BstarEntry, hlt]
        · by_cases heq : n = j.val
          · have : (⟨n, hn⟩ : Fin s) = j := Fin.ext heq
            rw [this, unitLowerInv_diag]
            simp [BstarEntry, heq]
          · have hjn : j.val < n := by omega
            have hji : j < (⟨n, hn⟩ : Fin s) := Fin.lt_def.mpr hjn
            rw [unitLowerInv_gt _ hji]
            have hrew : ∑ k : Fin s,
                (if j.val ≤ k.val ∧ k.val < n
                  then LstarMat s ⟨n, hn⟩ k * unitLowerInv (LstarMat s) k j else 0) =
                - ((1 / 2 : ℝ) * ∑ k : Fin s,
                  if j.val ≤ k.val ∧ k.val < n then BstarEntry k.val j.val else 0) := by
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs with hk
              · have h1 : ¬ (⟨n, hn⟩ : Fin s) < k := not_lt.mpr (Fin.le_def.mpr hk.2.le)
                have h2 : ¬ (⟨n, hn⟩ : Fin s) = k := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hLval : LstarMat s ⟨n, hn⟩ k = -(1 / 2 : ℝ) := by
                  simp [LstarMat, h1, h2]
                rw [hLval, ih k.val hk.2 k.isLt]
                ring
              · simp
            rw [hrew, neg_neg, sum_Ico_eq_fin_filter j ⟨n, hn⟩ (fun k => BstarEntry k j.val)]
            exact half_sum_BstarEntry hjn
  exact hmain i.val i.isLt

theorem Lstar_mul_Bstar (s : ℕ) : LstarMat s * BstarMat s = 1 := by
  rw [← unitLowerInv_Lstar_eq_Bstar s]
  exact mul_unitLowerInv (LstarMat_isSizeReducedLower s).1

theorem Bstar_mul_Lstar (s : ℕ) : BstarMat s * LstarMat s = 1 :=
  mul_eq_one_comm.mp (Lstar_mul_Bstar s)

/-- Closed-form Frobenius upper bound `f_s = (4/5) s + (4/25) ((9/4)^s - 1)`. -/
def fBound (s : ℕ) : ℝ :=
  (4 : ℝ) / 5 * (s : ℝ) + (4 : ℝ) / 25 * ((9 / 4 : ℝ) ^ s - 1)

/-- Equivalent closed form `f_s = (9 (9/4)^{s-1} + 20 s - 4) / 25` for `s ≥ 1`. -/
theorem fBound_eq_closed {s : ℕ} (hs : 1 ≤ s) :
    fBound s = (9 * (9 / 4 : ℝ) ^ (s - 1) + 20 * (s : ℝ) - 4) / 25 := by
  unfold fBound
  have hpow : (9 / 4 : ℝ) ^ s = (9 / 4 : ℝ) * (9 / 4 : ℝ) ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
  rw [hpow]
  ring

private lemma row_Bstar_sq_sum (m : ℕ) :
    (∑ j : Fin (m + 1), (BstarEntry m j.val) ^ 2) =
      (4 / 5 : ℝ) + (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ m := by
  induction m with
  | zero =>
      simp [BstarEntry]
      norm_num
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hlast : (BstarEntry (k + 1) (k + 1)) ^ 2 = 1 := by simp [BstarEntry]
      rw [Fin.val_last, hlast]
      rw [Fin.sum_univ_succ]
      have h0 : (BstarEntry (k + 1) 0) ^ 2 = (1 / 4 : ℝ) * (9 / 4 : ℝ) ^ k := by
        unfold BstarEntry
        simp only [Nat.not_lt_zero, ite_false, Nat.succ_ne_zero, Nat.sub_zero,
          Nat.add_sub_cancel]
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      have hshift : (∑ j : Fin k, (BstarEntry (k + 1) (j.succ.val)) ^ 2) =
          (∑ j : Fin k, (BstarEntry k (j.val)) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold BstarEntry
        simp only [Fin.val_succ]
        have h1 : ¬ k + 1 < j.val + 1 := by omega
        have h3 : ¬ k < j.val := by omega
        have h4 : ¬ k = j.val := by omega
        simp [h1, h3, h4]
      have hih_split : (∑ j : Fin k, (BstarEntry k (j.val)) ^ 2) + 1 =
          (4 / 5 : ℝ) + (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ k := by
        have := ih
        rw [Fin.sum_univ_castSucc] at this
        have hlk : (BstarEntry k k) ^ 2 = 1 := by simp [BstarEntry]
        simp only [Fin.val_castSucc, Fin.val_last, hlk] at this
        exact this
      change (BstarEntry (k + 1) 0) ^ 2 + (∑ j : Fin k, (BstarEntry (k + 1) (j.succ.val)) ^ 2) + 1 =
        (4 / 5 : ℝ) + (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ (k + 1)
      rw [h0, hshift, pow_succ]
      linarith

/-- Exact Frobenius-norm identity: `‖B_*‖_F² = f_s` for all `s : ℕ`. -/
theorem frobNormSq_BstarMat_eq_fBound (s : ℕ) : frobNormSq (BstarMat s) = fBound s := by
  induction s with
  | zero =>
      simp [frobNormSq, fBound]
  | succ m ih =>
      unfold frobNormSq BstarMat
      rw [Fin.sum_univ_castSucc]
      have hprev : (∑ i : Fin m, ∑ j : Fin (m + 1), (BstarEntry i.val j.val) ^ 2) =
          frobNormSq (BstarMat m) := by
        unfold frobNormSq BstarMat
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_castSucc]
        have hzero : BstarEntry i.val m = 0 := by
          unfold BstarEntry
          simp [i.isLt]
        simp [hzero]
      simp only [Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
      rw [show (∑ i : Fin m, ∑ j : Fin (m + 1), (BstarEntry i.val j.val) ^ 2) =
            frobNormSq (BstarMat m) from hprev, ih, row_Bstar_sq_sum m]
      unfold fBound
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      ring

lemma fBound_pos {s : ℕ} (hs : 1 ≤ s) : 0 < fBound s := by
  rw [← frobNormSq_BstarMat_eq_fBound s]
  have hdiag : (BstarMat s ⟨0, hs⟩ ⟨0, hs⟩) ^ 2 = 1 := by simp [BstarMat, BstarEntry]
  have h1 := Finset.single_le_sum
    (f := fun j : Fin s => (BstarMat s ⟨0, hs⟩ j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ (⟨0, hs⟩ : Fin s))
  have h2 := Finset.single_le_sum
    (f := fun i : Fin s => ∑ j : Fin s, (BstarMat s i j) ^ 2)
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ (⟨0, hs⟩ : Fin s))
  unfold frobNormSq
  linarith

/-- Weakening to the classic exponential factor: `f_s ≤ (9/4)^{s-1}` for all `s ≥ 1`
    (with equality at `s = 1` and `s = 2`). -/
theorem fBound_le_nine_fourths_pow {s : ℕ} (hs : 1 ≤ s) :
    fBound s ≤ (9 / 4 : ℝ) ^ (s - 1) := by
  induction s with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num [fBound]
      · have hih := ih (by omega)
        have hstep : fBound (m + 1) - fBound m = (4 / 5 : ℝ) + (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ m := by
          unfold fBound; rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
        have hpow_ge : (1 : ℝ) ≤ (9 / 4 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
        have hpow_m : (9 / 4 : ℝ) ^ m = (9 / 4 : ℝ) * (9 / 4 : ℝ) ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        rw [Nat.add_sub_cancel, hpow_m]
        rw [hpow_m] at hstep
        linarith

theorem frobNormSq_unitLowerInv_le_fBound {s : ℕ} {L : Matrix (Fin s) (Fin s) ℝ}
    (hL : IsSizeReducedLower L) :
    frobNormSq (unitLowerInv L) ≤ fBound s := by
  rw [← frobNormSq_BstarMat_eq_fBound s]
  unfold frobNormSq BstarMat
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← sq_abs (unitLowerInv L i j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_unitLowerInv_le_Bstar hL i j) 2

/-- Sharp operator-norm comparison: `‖L⁻¹‖₂ ≤ ‖B_*‖₂` for any size-reduced unit
    lower-triangular `L` (by entrywise majorization `|B| ≤ B_*`). -/
theorem opNorm2_unitLowerInv_le_Bstar {s : ℕ} {L : Matrix (Fin s) (Fin s) ℝ}
    (hL : IsSizeReducedLower L) :
    opNorm2 (unitLowerInv L) ≤ opNorm2 (BstarMat s) := by
  refine opNorm2_le_of_mulVec_sq (opNorm2_nonneg (BstarMat s)) fun v => ?_
  set va : Fin s → ℝ := fun j => |v j|
  have hcoord : ∀ i : Fin s, |((unitLowerInv L).mulVec v) i| ≤ ((BstarMat s).mulVec va) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, BstarMat, Matrix.of_apply, va]
    calc |∑ j : Fin s, unitLowerInv L i j * v j|
        ≤ ∑ j : Fin s, |unitLowerInv L i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin s, BstarEntry i.val j.val * |v j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_unitLowerInv_le_Bstar hL i j) (abs_nonneg _)
  calc normSq ((unitLowerInv L).mulVec v)
      = ∑ i : Fin s, |((unitLowerInv L).mulVec v) i| ^ 2 := by
        unfold normSq; simp_rw [sq_abs]
    _ ≤ ∑ i : Fin s, (((BstarMat s).mulVec va) i) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = normSq ((BstarMat s).mulVec va) := rfl
    _ ≤ (opNorm2 (BstarMat s)) ^ 2 * normSq va := opNorm2_mulVec_sq_le (BstarMat s) va
    _ = (opNorm2 (BstarMat s)) ^ 2 * normSq v := by
        congr 1; unfold normSq va; simp_rw [sq_abs]

/-- Exact spectral constant `ρ_s = ‖B_*‖₂²`. -/
def rhoConst (s : ℕ) : ℝ :=
  (opNorm2 (BstarMat s)) ^ 2

theorem rhoConst_pos {s : ℕ} (hs : 1 ≤ s) : 0 < rhoConst s := by
  let e0 : Fin s → ℝ := fun i => if i = ⟨0, hs⟩ then 1 else 0
  have he0 : normSq e0 = 1 := by simp [normSq, e0]
  have hval : ((BstarMat s).mulVec e0) ⟨0, hs⟩ = 1 := by
    simp [Matrix.mulVec, dotProduct, e0, BstarMat, BstarEntry]
  have hns : 1 ≤ normSq ((BstarMat s).mulVec e0) := by
    have := Finset.single_le_sum (f := fun i : Fin s => (((BstarMat s).mulVec e0) i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨0, hs⟩ : Fin s))
    rw [hval] at this
    unfold normSq
    linarith
  have hle := opNorm2_sq_ge_of_witness (BstarMat s) (v := e0) (by linarith)
  rw [he0, div_one] at hle
  unfold rhoConst
  linarith

theorem rhoConst_le_fBound (s : ℕ) : rhoConst s ≤ fBound s := by
  rw [← frobNormSq_BstarMat_eq_fBound s]
  exact opNorm2_sq_le_frobNormSq (BstarMat s)

/-! ## 4. Sharp Minimum-Eigenvalue Lower Bounds for `Y = L diag(d) Lᵀ` -/

private lemma quadForm_ldlt {s : ℕ} {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (v : Fin s → ℝ) :
    quadForm Y v = ∑ k : Fin s, d k * ((Lᵀ.mulVec v) k) ^ 2 := by
  rw [quadForm_eq_dotProduct_mulVec, hY]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc dotProduct v (L.mulVec ((Matrix.diagonal d).mulVec (Lᵀ.mulVec v)))
      = dotProduct (Matrix.vecMul v L) ((Matrix.diagonal d).mulVec (Lᵀ.mulVec v)) :=
        Matrix.dotProduct_mulVec v L _
    _ = dotProduct (Lᵀ.mulVec v) ((Matrix.diagonal d).mulVec (Lᵀ.mulVec v)) := by
        rw [← Matrix.mulVec_transpose]
    _ = ∑ k : Fin s, d k * ((Lᵀ.mulVec v) k) ^ 2 := by
        unfold dotProduct
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mulVec_diagonal]
        ring

/-- **Sharp worst-case minimum-eigenvalue lower bound**:
    if `Y = L diag(d) Lᵀ` is size-reduced with `0 ≤ d_* ≤ d_i`, then
    `vᵀ Y v ≥ (d_* / ρ_s) ‖v‖₂²` for all `v`, where `ρ_s = ‖B_*‖₂²`. -/
theorem ldlt_lambda_min_ge_rho {s : ℕ} (hs : 1 ≤ s)
    {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ} {dStar : ℝ}
    (hY : IsLDLT Y L d) (hL : IsSizeReducedLower L)
    (hdStar : 0 ≤ dStar) (hd : ∀ i : Fin s, dStar ≤ d i) (v : Fin s → ℝ) :
    (dStar / rhoConst s) * normSq v ≤ quadForm Y v := by
  set B := unitLowerInv L
  set w := Lᵀ.mulVec v
  have hBL : Bᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, mul_unitLowerInv hL.1, Matrix.transpose_one]
  have hv_eq : Bᵀ.mulVec w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hBL, Matrix.one_mulVec]
  have hnorm : normSq v ≤ rhoConst s * normSq w := by
    rw [← hv_eq]
    calc normSq (Bᵀ.mulVec w)
        ≤ (opNorm2 Bᵀ) ^ 2 * normSq w := opNorm2_mulVec_sq_le Bᵀ w
      _ = (opNorm2 B) ^ 2 * normSq w := by rw [opNorm2_transpose]
      _ ≤ (opNorm2 (BstarMat s)) ^ 2 * normSq w :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (opNorm2_nonneg B) (opNorm2_unitLowerInv_le_Bstar hL) 2)
            (normSq_nonneg w)
      _ = rhoConst s * normSq w := rfl
  have hρpos : 0 < rhoConst s := rhoConst_pos hs
  have hw_lo : normSq v / rhoConst s ≤ normSq w := (div_le_iff₀ hρpos).mpr (by linarith)
  rw [quadForm_ldlt hY v]
  calc (dStar / rhoConst s) * normSq v
      = dStar * (normSq v / rhoConst s) := by ring
    _ ≤ dStar * normSq w := mul_le_mul_of_nonneg_left hw_lo hdStar
    _ = ∑ k : Fin s, dStar * (w k) ^ 2 := by unfold normSq; rw [Finset.mul_sum]
    _ ≤ ∑ k : Fin s, d k * (w k) ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hd k) (sq_nonneg _)

/-- **Explicit `f_s` minimum-eigenvalue lower bound**:
    `vᵀ Y v ≥ (d_* / f_s) ‖v‖₂²` for all `v`, where `f_s = (9 (9/4)^{s-1} + 20 s - 4) / 25`. -/
theorem ldlt_lambda_min_ge_fBound {s : ℕ} (hs : 1 ≤ s)
    {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ} {dStar : ℝ}
    (hY : IsLDLT Y L d) (hL : IsSizeReducedLower L)
    (hdStar : 0 ≤ dStar) (hd : ∀ i : Fin s, dStar ≤ d i) (v : Fin s → ℝ) :
    (dStar / fBound s) * normSq v ≤ quadForm Y v := by
  have hdiv : dStar / fBound s ≤ dStar / rhoConst s :=
    div_le_div_of_nonneg_left hdStar (rhoConst_pos hs) (rhoConst_le_fBound s)
  exact (mul_le_mul_of_nonneg_right hdiv (normSq_nonneg v)).trans
    (ldlt_lambda_min_ge_rho hs hY hL hdStar hd v)

/-- **Classic `(4/9)^{s-1}` minimum-eigenvalue lower bound**:
    `vᵀ Y v ≥ d_* (4/9)^{s-1} ‖v‖₂²` for all `v`. -/
theorem ldlt_lambda_min_ge_four_ninths {s : ℕ} (hs : 1 ≤ s)
    {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ} {dStar : ℝ}
    (hY : IsLDLT Y L d) (hL : IsSizeReducedLower L)
    (hdStar : 0 ≤ dStar) (hd : ∀ i : Fin s, dStar ≤ d i) (v : Fin s → ℝ) :
    dStar * (4 / 9 : ℝ) ^ (s - 1) * normSq v ≤ quadForm Y v := by
  have hinv : (4 / 9 : ℝ) ^ (s - 1) ≤ (fBound s)⁻¹ := by
    rw [← one_div, le_div_iff₀ (fBound_pos hs)]
    calc (4 / 9 : ℝ) ^ (s - 1) * fBound s
        ≤ (4 / 9 : ℝ) ^ (s - 1) * (9 / 4 : ℝ) ^ (s - 1) :=
          mul_le_mul_of_nonneg_left (fBound_le_nine_fourths_pow hs) (by positivity)
      _ = ((4 / 9 : ℝ) * (9 / 4 : ℝ)) ^ (s - 1) := (mul_pow _ _ _).symm
      _ = 1 := by norm_num
  have hcoef : dStar * (4 / 9 : ℝ) ^ (s - 1) ≤ dStar / fBound s := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hdStar
  exact (mul_le_mul_of_nonneg_right hcoef (normSq_nonneg v)).trans
    (ldlt_lambda_min_ge_fBound hs hY hL hdStar hd v)

/-- **Exact sharpness of `ρ_s`**: at `Y_* = L_* (d_* I) L_*ᵀ`, for every `μ` that is a valid
    lower bound on `vᵀ Y_* v / ‖v‖₂²`, necessarily `μ ≤ d_* / ρ_s`. -/
theorem ldlt_lambda_min_sharp_at_Lstar {s : ℕ} (hs : 1 ≤ s) {dStar μ : ℝ}
    (hdStar : 0 < dStar)
    (hμ : ∀ v : Fin s → ℝ,
      μ * normSq v ≤ quadForm (LstarMat s * Matrix.diagonal (fun _ => dStar) * (LstarMat s)ᵀ) v) :
    μ ≤ dStar / rhoConst s := by
  have hLB : (BstarMat s)ᵀ * (LstarMat s)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Lstar_mul_Bstar s, Matrix.transpose_one]
  have hBL : (LstarMat s)ᵀ * (BstarMat s)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Bstar_mul_Lstar s, Matrix.transpose_one]
  have hbound : ∀ u : Fin s → ℝ, normSq ((BstarMat s)ᵀ.mulVec u) ≤ (dStar / μ) * normSq u ∨ μ ≤ 0 := by
    intro u
    by_cases hμpos : 0 < μ
    · left
      set v := (BstarMat s)ᵀ.mulVec u
      have hv := hμ v
      rw [quadForm_ldlt (Y := LstarMat s * Matrix.diagonal (fun _ => dStar) * (LstarMat s)ᵀ)
        rfl v] at hv
      have hLu : (LstarMat s)ᵀ.mulVec v = u := by
        dsimp only [v]
        rw [Matrix.mulVec_mulVec, hBL, Matrix.one_mulVec]
      rw [hLu, ← Finset.mul_sum] at hv
      change μ * normSq v ≤ dStar * normSq u at hv
      rw [div_mul_eq_mul_div, le_div_iff₀ hμpos]
      linarith
    · right; linarith
  by_cases hμpos : 0 < μ
  · have hρle : rhoConst s ≤ dStar / μ := by
      unfold rhoConst
      rw [← opNorm2_transpose (BstarMat s)]
      have hC : 0 ≤ Real.sqrt (dStar / μ) := Real.sqrt_nonneg _
      have hop : opNorm2 (BstarMat s)ᵀ ≤ Real.sqrt (dStar / μ) := by
        refine opNorm2_le_of_mulVec_sq hC fun u => ?_
        rw [Real.sq_sqrt (div_nonneg hdStar.le hμpos.le)]
        exact (hbound u).resolve_right (not_le.mpr hμpos)
      calc (opNorm2 (BstarMat s)ᵀ) ^ 2
          ≤ (Real.sqrt (dStar / μ)) ^ 2 := pow_le_pow_left₀ (opNorm2_nonneg _) hop 2
        _ = dStar / μ := Real.sq_sqrt (div_nonneg hdStar.le hμpos.le)
    have hρpos : 0 < rhoConst s := rhoConst_pos hs
    rw [le_div_iff₀ hρpos]
    rw [le_div_iff₀ hμpos] at hρle
    linarith
  · exact le_trans (not_lt.mp hμpos) (div_nonneg hdStar.le (rhoConst_pos hs).le)

/-- Diagonal-bound specialization: if `d_i ≥ 2^{-m_y}`, then
    `λ_min(Y) ≥ 2^{-m_y} / f_s ≥ 2^{-m_y} (4/9)^{s-1}`. -/
theorem ldlt_lambda_min_ge_pow_neg_my {s m_y : ℕ} (hs : 1 ≤ s)
    {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (hL : IsSizeReducedLower L)
    (hd : ∀ i : Fin s, (2 : ℝ) ^ (-(m_y : ℤ)) ≤ d i) (v : Fin s → ℝ) :
    ((2 : ℝ) ^ (-(m_y : ℤ)) / fBound s) * normSq v ≤ quadForm Y v ∧
    (2 : ℝ) ^ (-(m_y : ℤ)) * (4 / 9 : ℝ) ^ (s - 1) * normSq v ≤ quadForm Y v :=
  ⟨ldlt_lambda_min_ge_fBound hs hY hL (by positivity) hd v,
   ldlt_lambda_min_ge_four_ninths hs hY hL (by positivity) hd v⟩

/-! ## 5. Concrete Evaluation at `s = 16` -/

/-- Exact rational bracket at `s = 16`: `69043 < f_16 < 69044` (and `f_16 ≤ 69044`). -/
theorem fBound_16_bounds :
    (69043 : ℝ) < fBound 16 ∧ fBound 16 < (69044 : ℝ) ∧ fBound 16 ≤ (69044 : ℝ) := by
  unfold fBound
  norm_num

/-- `f_16` expressed via the `(9/4)^15` closed form matches `69043 < f_16 < 69044`. -/
theorem fBound_16_closed_form :
    fBound 16 = (9 * (9 / 4 : ℝ) ^ 15 + 316) / 25 := by
  rw [fBound_eq_closed (by decide : 1 ≤ 16)]
  norm_num

/-- Bit-loss bracket at `s = 16`: `2^{16.075} < f_16 < 2^{16.076}` (exact `16.0752` bits),
    strictly tighter than `(9/4)^15 = 191751.059... ≤ 2^{18}`. -/
theorem fBound_16_bit_bracket :
    (2 : ℝ) ^ 16 < fBound 16 ∧
    fBound 16 < (2 : ℝ) ^ 17 ∧
    fBound 16 < (9 / 4 : ℝ) ^ 15 ∧
    (9 / 4 : ℝ) ^ 15 < (2 : ℝ) ^ 18 := by
  have hb := fBound_16_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · unfold fBound; norm_num
  · norm_num

/-- Exact bit bracket for `f_16`: `16.075 < log₂(f_16) < 16.076` (with exact integer
    power certificates `2^{16075} < 69043^{1000}` and `69044^{1000} < 2^{16076}`). -/
theorem fBound_16_log2_approx :
    (2 : ℕ) ^ 16075 < (69043 : ℕ) ^ 1000 ∧
    (69044 : ℕ) ^ 1000 < (2 : ℕ) ^ 16076 ∧
    (16075 : ℝ) / 1000 < Real.log (fBound 16) / Real.log 2 ∧
    Real.log (fBound 16) / Real.log 2 < (16076 : ℝ) / 1000 := by
  have hlo_nat : (2 : ℕ) ^ 16075 < (69043 : ℕ) ^ 1000 := by
    have h1 : 12977 * 65536 ^ 5 < 10000 * 69043 ^ 5 := by norm_num
    have h2 : 368 * 10000 ^ 5 < 100 * 12977 ^ 5 := by norm_num
    have h3 : 368 * 65536 ^ 25 < 100 * 69043 ^ 25 := by
      have ha : 368 * (10000 * 65536 ^ 5) ^ 5 < 100 * (12977 * 65536 ^ 5) ^ 5 := by
        calc 368 * (10000 * 65536 ^ 5) ^ 5
            = (368 * 10000 ^ 5) * (65536 ^ 5) ^ 5 := by ring
          _ < (100 * 12977 ^ 5) * (65536 ^ 5) ^ 5 :=
              Nat.mul_lt_mul_of_pos_right h2 (by positivity)
          _ = 100 * (12977 * 65536 ^ 5) ^ 5 := by ring
      have hb : (12977 * 65536 ^ 5) ^ 5 < (10000 * 69043 ^ 5) ^ 5 :=
        Nat.pow_lt_pow_left h1 (by omega)
      have hc : 368 * 10000 ^ 5 * 65536 ^ 25 < 100 * 10000 ^ 5 * 69043 ^ 25 := by
        calc 368 * 10000 ^ 5 * 65536 ^ 25
            = 368 * (10000 * 65536 ^ 5) ^ 5 := by ring
          _ < 100 * (12977 * 65536 ^ 5) ^ 5 := ha
          _ < 100 * (10000 * 69043 ^ 5) ^ 5 := Nat.mul_lt_mul_of_pos_left hb (by omega)
          _ = 100 * 10000 ^ 5 * 69043 ^ 25 := by ring
      exact Nat.lt_of_mul_lt_mul_left (a := 10000 ^ 5) (by linarith)
    have h4 : 183 * 100 ^ 4 < 368 ^ 4 := by norm_num
    have h5 : 205 * 10 ^ 9 < 183 ^ 5 := by norm_num
    have h6 : 2 ^ 75 < (205 * 10 ^ 9) ^ 2 := by norm_num
    have h7 : 2 ^ 75 * 100 ^ 40 < 368 ^ 40 := by
      have h7a : 183 ^ 5 * 100 ^ 20 < 368 ^ 20 := by
        calc 183 ^ 5 * 100 ^ 20
            = (183 * 100 ^ 4) ^ 5 := by ring
          _ < (368 ^ 4) ^ 5 := Nat.pow_lt_pow_left h4 (by omega)
          _ = 368 ^ 20 := by rw [← pow_mul]
      have h7b : (205 * 10 ^ 9) * 100 ^ 20 < 368 ^ 20 :=
        (Nat.mul_lt_mul_of_pos_right h5 (by positivity)).trans h7a
      calc 2 ^ 75 * 100 ^ 40
          < (205 * 10 ^ 9) ^ 2 * 100 ^ 40 := Nat.mul_lt_mul_of_pos_right h6 (by positivity)
        _ = ((205 * 10 ^ 9) * 100 ^ 20) ^ 2 := by ring
        _ < (368 ^ 20) ^ 2 := Nat.pow_lt_pow_left h7b (by omega)
        _ = 368 ^ 40 := by rw [← pow_mul]
    have h8 : 2 ^ 75 * (65536 ^ 25) ^ 40 < (69043 ^ 25) ^ 40 := by
      have h8a : 368 ^ 40 * (65536 ^ 25) ^ 40 < 100 ^ 40 * (69043 ^ 25) ^ 40 := by
        calc 368 ^ 40 * (65536 ^ 25) ^ 40
            = (368 * 65536 ^ 25) ^ 40 := by ring
          _ < (100 * 69043 ^ 25) ^ 40 := Nat.pow_lt_pow_left h3 (by omega)
          _ = 100 ^ 40 * (69043 ^ 25) ^ 40 := by ring
      have h8b : 100 ^ 40 * (2 ^ 75 * (65536 ^ 25) ^ 40) < 100 ^ 40 * (69043 ^ 25) ^ 40 :=
        calc 100 ^ 40 * (2 ^ 75 * (65536 ^ 25) ^ 40)
            = (2 ^ 75 * 100 ^ 40) * (65536 ^ 25) ^ 40 := by ring
          _ < 368 ^ 40 * (65536 ^ 25) ^ 40 := Nat.mul_lt_mul_of_pos_right h7 (by positivity)
          _ < 100 ^ 40 * (69043 ^ 25) ^ 40 := h8a
      exact Nat.lt_of_mul_lt_mul_left h8b
    calc (2 : ℕ) ^ 16075
        = 2 ^ 75 * ((2 ^ 16) ^ 25) ^ 40 := by simp only [← pow_mul, ← pow_add]
      _ = 2 ^ 75 * (65536 ^ 25) ^ 40 := by rw [show (65536 : ℕ) = 2 ^ 16 by norm_num]
      _ < (69043 ^ 25) ^ 40 := h8
      _ = 69043 ^ 1000 := by rw [← pow_mul]
  have hhi_nat : (69044 : ℕ) ^ 1000 < (2 : ℕ) ^ 16076 := by
    have h1 : 1000 * 69044 ^ 5 < 1299 * 65536 ^ 5 := by norm_num
    have h2 : 100 * 1299 ^ 5 < 370 * 1000 ^ 5 := by norm_num
    have h3 : 100 * 69044 ^ 25 < 370 * 65536 ^ 25 := by
      have ha : 100 * (1000 * 69044 ^ 5) ^ 5 < 100 * (1299 * 65536 ^ 5) ^ 5 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h1 (by omega)) (by omega)
      have hb : 100 * (1299 * 65536 ^ 5) ^ 5 < 370 * (1000 * 65536 ^ 5) ^ 5 := by
        calc 100 * (1299 * 65536 ^ 5) ^ 5
            = (100 * 1299 ^ 5) * (65536 ^ 5) ^ 5 := by ring
          _ < (370 * 1000 ^ 5) * (65536 ^ 5) ^ 5 :=
              Nat.mul_lt_mul_of_pos_right h2 (by positivity)
          _ = 370 * (1000 * 65536 ^ 5) ^ 5 := by ring
      have hc : 1000 ^ 5 * (100 * 69044 ^ 25) < 1000 ^ 5 * (370 * 65536 ^ 25) := by
        calc 1000 ^ 5 * (100 * 69044 ^ 25)
            = 100 * (1000 * 69044 ^ 5) ^ 5 := by ring
          _ < 370 * (1000 * 65536 ^ 5) ^ 5 := ha.trans hb
          _ = 1000 ^ 5 * (370 * 65536 ^ 25) := by ring
      exact Nat.lt_of_mul_lt_mul_left hc
    have h4 : 370 ^ 5 < 694 * 100 ^ 5 := by norm_num
    have h5 : 694 ^ 2 < 482000 := by norm_num
    have h6 : 482000 ^ 2 < 233000000000 := by norm_num
    have h7 : 233000000000 ^ 2 < 2 ^ 76 := by norm_num
    have h8 : 370 ^ 40 < 2 ^ 76 * 100 ^ 40 := by
      have h8a : 370 ^ 10 < 482000 * 100 ^ 10 := by
        calc 370 ^ 10 = (370 ^ 5) ^ 2 := by rw [← pow_mul]
          _ < (694 * 100 ^ 5) ^ 2 := Nat.pow_lt_pow_left h4 (by omega)
          _ = 694 ^ 2 * 100 ^ 10 := by ring
          _ < 482000 * 100 ^ 10 := Nat.mul_lt_mul_of_pos_right h5 (by positivity)
      have h8b : 370 ^ 20 < 233000000000 * 100 ^ 20 := by
        calc 370 ^ 20 = (370 ^ 10) ^ 2 := by rw [← pow_mul]
          _ < (482000 * 100 ^ 10) ^ 2 := Nat.pow_lt_pow_left h8a (by omega)
          _ = 482000 ^ 2 * 100 ^ 20 := by ring
          _ < 233000000000 * 100 ^ 20 := Nat.mul_lt_mul_of_pos_right h6 (by positivity)
      calc 370 ^ 40 = (370 ^ 20) ^ 2 := by rw [← pow_mul]
        _ < (233000000000 * 100 ^ 20) ^ 2 := Nat.pow_lt_pow_left h8b (by omega)
        _ = 233000000000 ^ 2 * 100 ^ 40 := by ring
        _ < 2 ^ 76 * 100 ^ 40 := Nat.mul_lt_mul_of_pos_right h7 (by positivity)
    have h9 : (69044 ^ 25) ^ 40 < 2 ^ 76 * (65536 ^ 25) ^ 40 := by
      have h9a : 100 ^ 40 * (69044 ^ 25) ^ 40 < 100 ^ 40 * (2 ^ 76 * (65536 ^ 25) ^ 40) := by
        calc 100 ^ 40 * (69044 ^ 25) ^ 40
            = (100 * 69044 ^ 25) ^ 40 := by ring
          _ < (370 * 65536 ^ 25) ^ 40 := Nat.pow_lt_pow_left h3 (by omega)
          _ = 370 ^ 40 * (65536 ^ 25) ^ 40 := by ring
          _ < (2 ^ 76 * 100 ^ 40) * (65536 ^ 25) ^ 40 :=
              Nat.mul_lt_mul_of_pos_right h8 (by positivity)
          _ = 100 ^ 40 * (2 ^ 76 * (65536 ^ 25) ^ 40) := by ring
      exact Nat.lt_of_mul_lt_mul_left h9a
    calc (69044 : ℕ) ^ 1000
        = (69044 ^ 25) ^ 40 := by rw [← pow_mul]
      _ < 2 ^ 76 * (65536 ^ 25) ^ 40 := h9
      _ = 2 ^ 76 * ((2 ^ 16) ^ 25) ^ 40 := by rw [show (65536 : ℕ) = 2 ^ 16 by norm_num]
      _ = 2 ^ 16076 := by simp only [← pow_mul, ← pow_add]
  have hb := fBound_16_bounds
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lo : (16075 : ℝ) / 1000 < Real.log (fBound 16) / Real.log 2 := by
    have hpos : (0 : ℝ) < (((2 : ℕ) ^ 16075 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos (Nat.succ_pos 1) 16075)
    have hlog := Real.log_lt_log hpos ((Nat.cast_lt (α := ℝ)).mpr hlo_nat)
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have hmono : Real.log 69043 < Real.log (fBound 16) := Real.log_lt_log (by norm_num) hb.1
    rw [div_lt_div_iff₀ (by norm_num) hlog2]
    linarith
  have hlog_hi : Real.log (fBound 16) / Real.log 2 < (16076 : ℝ) / 1000 := by
    have hpos : (0 : ℝ) < (((69044 : ℕ) ^ 1000 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos (Nat.succ_pos 69043) 1000)
    have hlog := Real.log_lt_log hpos ((Nat.cast_lt (α := ℝ)).mpr hhi_nat)
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have hmono : Real.log (fBound 16) < Real.log 69044 :=
      Real.log_lt_log (by linarith [hb.1]) hb.2.1
    rw [div_lt_div_iff₀ hlog2 (by norm_num)]
    linarith
  exact ⟨hlo_nat, hhi_nat, hlog_lo, hlog_hi⟩

end

end SiegelLLLFull
