import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

namespace OddDftAndDelsarteLean4

open scoped BigOperators ENNReal
open Complex Real MeasureTheory

noncomputable section

/-! ### Part 2.3: Multidimensional Gaussian Poisson Summation & Banaszczyk Lemma 1.5 -/

/-- Real quadratic form `vᵀ Y v`. -/
def quadForm {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) : ℝ :=
  dotProduct v (Y.mulVec v)

/-- Real linear term `∑ i, y i * v i`. -/
def linDot {s : ℕ} (v w : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, v i * w i

lemma quadForm_nonneg_of_posDef {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    (v : Fin s → ℝ) : 0 ≤ quadForm Y v := by
  by_cases hv : v = 0
  · subst hv; simp [quadForm]
  · exact le_of_lt (by simpa [quadForm] using hY.dotProduct_mulVec_pos hv)

private lemma posDef_zero_zero_pos {s : ℕ} {Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hY : Y.PosDef) : 0 < Y 0 0 := by
  have hne : (Pi.single (0 : Fin (s + 1)) (1 : ℝ) : Fin (s + 1) → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have h := hY.dotProduct_mulVec_pos hne
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

lemma quadForm_smul {s : ℕ} (c : ℝ) (Y : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    quadForm (c • Y) v = c * quadForm Y v := by
  simp [quadForm, Matrix.smul_mulVec, dotProduct_smul]

lemma quadForm_inv_smul {s : ℕ} {c : ℝ} (hc : c ≠ 0) {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : IsUnit Y.det) (v : Fin s → ℝ) :
    quadForm (c • Y)⁻¹ v = c⁻¹ * quadForm Y⁻¹ v := by
  have hinv : (c • Y)⁻¹ = c⁻¹ • Y⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv Y hY,
      smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [hinv, quadForm_smul]

/-- Block decomposition of a symmetric quadratic form `quadForm Y (Fin.cons x v)`. -/
lemma quadForm_fin_cons {s : ℕ} (Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (hY : Y.IsHermitian) (x : ℝ) (v : Fin s → ℝ) :
    quadForm Y (Fin.cons x v) =
      Y 0 0 * x ^ 2 + 2 * x * linDot (fun i : Fin s => Y 0 i.succ) v +
        quadForm (fun i j : Fin s => Y i.succ j.succ) v := by
  have hsymm : ∀ i j : Fin (s + 1), Y i j = Y j i := fun i j => by
    simpa using (hY.apply i j).symm
  have hcol : ∀ i : Fin s, Y i.succ 0 = Y 0 i.succ := fun i => hsymm i.succ 0
  simp only [quadForm, linDot, dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  simp_rw [hcol]
  have h1 : x * (Y 0 0 * x + ∑ i : Fin s, Y 0 i.succ * v i) =
      Y 0 0 * x ^ 2 + ∑ i : Fin s, x * Y 0 i.succ * v i := by
    rw [mul_add, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl (fun i _ => by ring)
  have h2 : (∑ i : Fin s, v i * (Y 0 i.succ * x + ∑ j : Fin s, Y i.succ j.succ * v j)) =
      (∑ i : Fin s, x * Y 0 i.succ * v i) +
        ∑ i : Fin s, ∑ j : Fin s, v i * (Y i.succ j.succ * v j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [mul_add, Finset.mul_sum]; congr 1; ring)
  have hS : (∑ i : Fin s, x * Y 0 i.succ * v i) + (∑ i : Fin s, x * Y 0 i.succ * v i) =
      ∑ i : Fin s, 2 * x * (Y 0 i.succ * v i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, h2]
  calc Y 0 0 * x ^ 2 + (∑ i : Fin s, x * Y 0 i.succ * v i) +
        ((∑ i : Fin s, x * Y 0 i.succ * v i) +
          ∑ i : Fin s, ∑ j : Fin s, v i * (Y i.succ j.succ * v j))
      = Y 0 0 * x ^ 2 +
          ((∑ i : Fin s, x * Y 0 i.succ * v i) + (∑ i : Fin s, x * Y 0 i.succ * v i)) +
          ∑ i : Fin s, ∑ j : Fin s, v i * (Y i.succ j.succ * v j) := by abel
    _ = Y 0 0 * x ^ 2 + (∑ i : Fin s, 2 * x * (Y 0 i.succ * v i)) +
          ∑ i : Fin s, ∑ j : Fin s, v i * (Y i.succ j.succ * v j) := by rw [hS]
    _ = Y 0 0 * x ^ 2 + 2 * x * ∑ i : Fin s, Y 0 i.succ * v i +
          ∑ i : Fin s, v i * ∑ j : Fin s, Y i.succ j.succ * v j := by
        simp_rw [← Finset.mul_sum]

/-- Schur complement of the `(0, 0)` entry of `Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ`. -/
def schurComp {s : ℕ} (Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  fun i j => Y i.succ j.succ - (Y 0 0)⁻¹ * (Y 0 i.succ * Y 0 j.succ)

/-- Completing the square on `Fin (s + 1)` via the Schur complement. -/
lemma quadForm_schur_split {s : ℕ} (Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (hY : Y.IsHermitian) (hd : Y 0 0 ≠ 0) (x : ℝ) (v : Fin s → ℝ) :
    quadForm Y (Fin.cons x v) =
      Y 0 0 * (x + (Y 0 0)⁻¹ * linDot (fun i : Fin s => Y 0 i.succ) v) ^ 2 +
        quadForm (schurComp Y) v := by
  rw [quadForm_fin_cons Y hY x v]
  have hS : quadForm (schurComp Y) v =
      quadForm (fun i j : Fin s => Y i.succ j.succ) v -
        (Y 0 0)⁻¹ * (linDot (fun i : Fin s => Y 0 i.succ) v) ^ 2 := by
    simp only [quadForm, schurComp, dotProduct, Matrix.mulVec, linDot]
    have hlhs : (∑ i : Fin s, v i * ∑ j : Fin s,
          (Y i.succ j.succ - (Y 0 0)⁻¹ * (Y 0 i.succ * Y 0 j.succ)) * v j) =
        (∑ i : Fin s, v i * ∑ j : Fin s, Y i.succ j.succ * v j) -
          (Y 0 0)⁻¹ * (∑ i : Fin s, v i * Y 0 i.succ) * (∑ j : Fin s, Y 0 j.succ * v j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
      congr 1
      calc (∑ i : Fin s, v i * ∑ j : Fin s, (Y 0 0)⁻¹ * (Y 0 i.succ * Y 0 j.succ) * v j)
          = ∑ i : Fin s, ((Y 0 0)⁻¹ * (v i * Y 0 i.succ)) * ∑ j : Fin s, Y 0 j.succ * v j := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => by ring)
        _ = (∑ i : Fin s, (Y 0 0)⁻¹ * (v i * Y 0 i.succ)) * ∑ j : Fin s, Y 0 j.succ * v j := by
            rw [Finset.sum_mul]
        _ = ((Y 0 0)⁻¹ * ∑ i : Fin s, v i * Y 0 i.succ) * ∑ j : Fin s, Y 0 j.succ * v j := by
            rw [← Finset.mul_sum]
    rw [hlhs]
    have hcomm : (∑ i : Fin s, v i * Y 0 i.succ) = ∑ i : Fin s, Y 0 i.succ * v i :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hcomm]
    ring
  rw [hS]
  field_simp [hd]
  ring

lemma schurComp_posDef {s : ℕ} {Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hY : Y.PosDef) :
    (schurComp Y).PosDef := by
  have hd_pos : 0 < Y 0 0 := posDef_zero_zero_pos hY
  have hsymm : (schurComp Y).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, schurComp]
    have h := hY.isHermitian.apply j.succ i.succ
    simp only [star_trivial] at h
    rw [h]
    ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm ?_
  intro v hv
  let x : ℝ := -(Y 0 0)⁻¹ * linDot (fun i : Fin s => Y 0 i.succ) v
  have hw_ne : (Fin.cons x v : Fin (s + 1) → ℝ) ≠ 0 := by
    intro h0
    apply hv
    funext i
    have := congrFun h0 i.succ
    simpa using this
  have hpos : 0 < quadForm Y (Fin.cons x v) := by
    simpa [quadForm] using hY.dotProduct_mulVec_pos hw_ne
  rw [quadForm_schur_split Y hY.isHermitian hd_pos.ne' x v] at hpos
  have hx0 : x + (Y 0 0)⁻¹ * linDot (fun i : Fin s => Y 0 i.succ) v = 0 := by
    dsimp [x]; ring
  rw [hx0] at hpos
  simpa [quadForm] using hpos

/-- Explicit block inverse of `Y` via its Schur complement `S = schurComp Y`. -/
def schurBlockInv {s : ℕ} (Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  let d := Y 0 0
  let b : Fin s → ℝ := fun i => Y 0 i.succ
  let Sinv := (schurComp Y)⁻¹
  let Sb : Fin s → ℝ := Sinv.mulVec b
  fun i j =>
    Fin.cases
      (Fin.cases (d⁻¹ + d⁻¹ ^ 2 * dotProduct b Sb) (fun j' => -d⁻¹ * Sb j') j)
      (fun i' => Fin.cases (-d⁻¹ * Sb i') (fun j' => Sinv i' j') j)
      i

lemma mul_schurBlockInv_eq_one {s : ℕ} {Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hY : Y.PosDef) :
    Y * schurBlockInv Y = 1 := by
  have hd_pos : 0 < Y 0 0 := posDef_zero_zero_pos hY
  have hd : Y 0 0 ≠ 0 := hd_pos.ne'
  have hS_pd : (schurComp Y).PosDef := schurComp_posDef hY
  have hS_det : (schurComp Y).det ≠ 0 := hS_pd.det_pos.ne'
  have hS_unit : IsUnit (schurComp Y).det := isUnit_iff_ne_zero.mpr hS_det
  have hS_mul : schurComp Y * (schurComp Y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS_unit
  have hsymm : ∀ i j : Fin (s + 1), Y i j = Y j i := fun i j => by
    simpa using (hY.isHermitian.apply i j).symm
  let b : Fin s → ℝ := fun i => Y 0 i.succ
  let S := schurComp Y
  let Sinv := S⁻¹
  let Sb : Fin s → ℝ := Sinv.mulVec b
  have hS_Sb : S.mulVec Sb = b := by
    dsimp [Sb]
    rw [Matrix.mulVec_mulVec, hS_mul, Matrix.one_mulVec]
  have hYsub_Sb : ∀ i : Fin s,
      (∑ k : Fin s, Y i.succ k.succ * Sb k) =
        b i * (1 + (Y 0 0)⁻¹ * dotProduct b Sb) := by
    intro i
    have hi := congrFun hS_Sb i
    simp only [S, schurComp, Matrix.mulVec, dotProduct] at hi
    have hsplit : (∑ k : Fin s, (Y i.succ k.succ - (Y 0 0)⁻¹ * (Y 0 i.succ * Y 0 k.succ)) * Sb k) =
        (∑ k : Fin s, Y i.succ k.succ * Sb k) -
          (Y 0 0)⁻¹ * Y 0 i.succ * (∑ k : Fin s, Y 0 k.succ * Sb k) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsplit] at hi
    change _ = Y 0 i.succ * (1 + (Y 0 0)⁻¹ * ∑ k : Fin s, Y 0 k.succ * Sb k)
    linarith
  have hYsub_Sinv : ∀ i j : Fin s,
      (∑ k : Fin s, Y i.succ k.succ * Sinv k j) =
        (1 : Matrix (Fin s) (Fin s) ℝ) i j + (Y 0 0)⁻¹ * b i * Sb j := by
    intro i j
    have hij := congrFun (congrFun hS_mul i) j
    simp only [Matrix.mul_apply, schurComp] at hij
    have hsplit : (∑ k : Fin s, (Y i.succ k.succ - (Y 0 0)⁻¹ * (Y 0 i.succ * Y 0 k.succ)) * Sinv k j) =
        (∑ k : Fin s, Y i.succ k.succ * Sinv k j) -
          (Y 0 0)⁻¹ * Y 0 i.succ * (∑ k : Fin s, Y 0 k.succ * Sinv k j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsplit] at hij
    have hSb_symm : (∑ k : Fin s, Y 0 k.succ * Sinv k j) = Sb j := by
      have hSinv_symm : Sinv.IsHermitian := by
        simpa [Sinv] using hS_pd.isHermitian.inv
      dsimp [Sb, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl ?_
      intro k _
      have hk := hSinv_symm.apply k j
      simp only [star_trivial] at hk
      rw [hk]
      dsimp [b]; ring
    rw [hSb_symm] at hij
    dsimp [b]
    linarith
  ext i j
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_eq]
      have h00 : schurBlockInv Y 0 0 = (Y 0 0)⁻¹ + (Y 0 0)⁻¹ ^ 2 * dotProduct b Sb := rfl
      have hs0 : ∀ k : Fin s, schurBlockInv Y k.succ 0 = -(Y 0 0)⁻¹ * Sb k := fun _ => rfl
      rw [h00]; simp_rw [hs0]
      have hdot : (∑ k : Fin s, Y 0 k.succ * (-(Y 0 0)⁻¹ * Sb k)) =
          -(Y 0 0)⁻¹ * dotProduct b Sb := by
        dsimp [dotProduct, b]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [hdot]
      field_simp [hd]
      ring
    · intro j'
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
      have h0s : schurBlockInv Y 0 j'.succ = -(Y 0 0)⁻¹ * Sb j' := rfl
      have hss : ∀ k : Fin s, schurBlockInv Y k.succ j'.succ = Sinv k j' := fun _ => rfl
      rw [h0s]; simp_rw [hss]
      have hSinv_symm : Sinv.IsHermitian := by
        simpa [Sinv] using hS_pd.isHermitian.inv
      have hdot : (∑ k : Fin s, Y 0 k.succ * Sinv k j') = Sb j' := by
        dsimp [Sb, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl ?_
        intro k _
        have hk := hSinv_symm.apply k j'
        simp only [star_trivial] at hk
        rw [hk]
        dsimp [b]; ring
      rw [hdot]
      field_simp [hd]
      ring
  · intro i'
    refine Fin.cases ?_ ?_ j
    · rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      have h00 : schurBlockInv Y 0 0 = (Y 0 0)⁻¹ + (Y 0 0)⁻¹ ^ 2 * dotProduct b Sb := rfl
      have hs0 : ∀ k : Fin s, schurBlockInv Y k.succ 0 = -(Y 0 0)⁻¹ * Sb k := fun _ => rfl
      rw [h00]; simp_rw [hs0]; rw [show Y i'.succ 0 = b i' from hsymm i'.succ 0]
      have hdot : (∑ k : Fin s, Y i'.succ k.succ * (-(Y 0 0)⁻¹ * Sb k)) =
          -(Y 0 0)⁻¹ * ∑ k : Fin s, Y i'.succ k.succ * Sb k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [hdot, hYsub_Sb i']
      dsimp [b]
      field_simp [hd]
      ring
    · intro j'
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have h0s : schurBlockInv Y 0 j'.succ = -(Y 0 0)⁻¹ * Sb j' := rfl
      have hss : ∀ k : Fin s, schurBlockInv Y k.succ j'.succ = Sinv k j' := fun _ => rfl
      rw [h0s]; simp_rw [hss]; rw [show Y i'.succ 0 = b i' from hsymm i'.succ 0, hYsub_Sinv i' j']
      have hone : (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) i'.succ j'.succ =
          (1 : Matrix (Fin s) (Fin s) ℝ) i' j' := by
        simp [Matrix.one_apply]
      rw [hone]
      dsimp [b]
      field_simp [hd]
      ring

lemma inv_eq_schurBlockInv {s : ℕ} {Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hY : Y.PosDef) :
    Y⁻¹ = schurBlockInv Y := by
  have hunit : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY.det_pos.ne'
  exact Matrix.inv_eq_right_inv (mul_schurBlockInv_eq_one hY)

/-- Determinant identity `det Y = Y 0 0 * det (schurComp Y)`. -/
lemma det_eq_mul_det_schurComp {s : ℕ} {Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hY : Y.PosDef) :
    Y.det = Y 0 0 * (schurComp Y).det := by
  have hd_pos : 0 < Y 0 0 := posDef_zero_zero_pos hY
  have hd : Y 0 0 ≠ 0 := hd_pos.ne'
  let e : (Fin 1 ⊕ Fin s) ≃ Fin (s + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let M : Matrix (Fin 1 ⊕ Fin s) (Fin 1 ⊕ Fin s) ℝ := Y.reindex e.symm e.symm
  have hdetM : M.det = Y.det := Matrix.det_reindex_self e.symm Y
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => Y 0 0
  let B : Matrix (Fin 1) (Fin s) ℝ := Matrix.of fun _ j => Y 0 j.succ
  let C : Matrix (Fin s) (Fin 1) ℝ := Matrix.of fun i _ => Y i.succ 0
  let D : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j => Y i.succ j.succ
  have hM_eq : M = Matrix.fromBlocks A B C D := by
    ext i j
    cases i with
    | inl i1 =>
      cases j with
      | inl j1 =>
        have hi : i1 = 0 := Subsingleton.elim _ _
        have hj : j1 = 0 := Subsingleton.elim _ _
        subst hi; subst hj
        simp only [M, A, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, e, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
        rfl
      | inr j2 =>
        have hi : i1 = 0 := Subsingleton.elim _ _
        subst hi
        simp only [M, B, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, e, Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply]
        congr 1; exact Fin.ext (by simp)
    | inr i2 =>
      cases j with
      | inl j1 =>
        have hj : j1 = 0 := Subsingleton.elim _ _
        subst hj
        simp only [M, C, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, e, Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply]
        congr 1; exact Fin.ext (by simp)
      | inr j2 =>
        simp [M, D, e]
  have hA_inv : A⁻¹ = Matrix.of fun _ _ => (Y 0 0)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    simp [Matrix.mul_apply, A, hd]
  have hschur_eq : D - C * A⁻¹ * B = schurComp Y := by
    ext i j
    have hsymm : Y i.succ 0 = Y 0 i.succ := by
      simpa using (hY.isHermitian.apply i.succ 0).symm
    simp only [D, C, B, hA_inv, schurComp, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_one, hsymm]
    ring
  have hdetA : A.det = Y 0 0 := by
    simp [A]
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (by rw [hdetA]; exact isUnit_iff_ne_zero.mpr hd)
  have hdet_fb := Matrix.det_fromBlocks₁₁ A B C D
  rw [← hdetM, hM_eq, hdet_fb, hdetA, show ⅟A = A⁻¹ from rfl, hschur_eq]

/-- Quadratic form of `Y⁻¹` in terms of `Y 0 0` and `(schurComp Y)⁻¹`. -/
lemma quadForm_inv_fin_cons {s : ℕ} {Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hY : Y.PosDef)
    (w₀ : ℝ) (w' : Fin s → ℝ) :
    quadForm Y⁻¹ (Fin.cons w₀ w') =
      (Y 0 0)⁻¹ * w₀ ^ 2 +
        quadForm (schurComp Y)⁻¹ (fun i => w' i - w₀ * (Y 0 0)⁻¹ * Y 0 i.succ) := by
  have hd_pos : 0 < Y 0 0 := posDef_zero_zero_pos hY
  have hd : Y 0 0 ≠ 0 := hd_pos.ne'
  rw [inv_eq_schurBlockInv hY]
  let b : Fin s → ℝ := fun i => Y 0 i.succ
  let Sinv := (schurComp Y)⁻¹
  let Sb : Fin s → ℝ := Sinv.mulVec b
  have hS_pd : (schurComp Y).PosDef := schurComp_posDef hY
  have hSinv_symm : ∀ i j : Fin s, Sinv i j = Sinv j i := fun i j => by
    have h := hS_pd.isHermitian.inv.apply i j
    simpa [Sinv] using h.symm
  have hdot_symm : dotProduct w' Sb = dotProduct Sb w' := by
    simp only [dotProduct]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hlhs : quadForm (schurBlockInv Y) (Fin.cons w₀ w') =
      w₀ ^ 2 * ((Y 0 0)⁻¹ + (Y 0 0)⁻¹ ^ 2 * dotProduct b Sb) -
        2 * w₀ * (Y 0 0)⁻¹ * dotProduct w' Sb + quadForm Sinv w' := by
    simp only [quadForm, dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have h00 : schurBlockInv Y 0 0 = (Y 0 0)⁻¹ + (Y 0 0)⁻¹ ^ 2 * dotProduct b Sb := rfl
    have h0s : ∀ j : Fin s, schurBlockInv Y 0 j.succ = -(Y 0 0)⁻¹ * Sb j := fun _ => rfl
    have hs0 : ∀ i : Fin s, schurBlockInv Y i.succ 0 = -(Y 0 0)⁻¹ * Sb i := fun _ => rfl
    have hss : ∀ i j : Fin s, schurBlockInv Y i.succ j.succ = Sinv i j := fun _ _ => rfl
    simp_rw [h00, h0s, hs0, hss]
    have h2 : (∑ i : Fin s, (-(Y 0 0)⁻¹ * Sb i) * w' i) = -(Y 0 0)⁻¹ * dotProduct w' Sb := by
      rw [hdot_symm, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have h3 : (∑ i : Fin s, w' i * (-(Y 0 0)⁻¹ * Sb i * w₀)) =
        -(Y 0 0)⁻¹ * w₀ * dotProduct w' Sb := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have h4 : (∑ i : Fin s, w' i * (-(Y 0 0)⁻¹ * Sb i * w₀ + ∑ j : Fin s, Sinv i j * w' j)) =
        (∑ i : Fin s, w' i * (-(Y 0 0)⁻¹ * Sb i * w₀)) +
          ∑ i : Fin s, w' i * ∑ j : Fin s, Sinv i j * w' j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => mul_add _ _ _)
    rw [h4, h3, h2]; dsimp [dotProduct, b]
    ring
  have hrhs : quadForm Sinv (fun i => w' i - w₀ * (Y 0 0)⁻¹ * b i) =
      quadForm Sinv w' - 2 * w₀ * (Y 0 0)⁻¹ * dotProduct w' Sb +
        w₀ ^ 2 * (Y 0 0)⁻¹ ^ 2 * dotProduct b Sb := by
    let c := w₀ * (Y 0 0)⁻¹
    have hvec : (fun i => w' i - c * b i) = w' - c • b := by funext i; simp [c]
    change quadForm Sinv (fun i => w' i - c * b i) = _
    rw [hvec]
    simp only [quadForm, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsym_cross : dotProduct b (Sinv.mulVec w') = dotProduct w' (Sinv.mulVec b) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [hSinv_symm j i]
      ring
    rw [hsym_cross]
    have hSb_def : Sinv.mulVec b = Sb := rfl
    rw [hSb_def]
    dsimp [c]
    ring
  rw [hlhs, hrhs]
  ring

/-- 1D shifted Gaussian Poisson summation with phase:
`∑' k : ℤ, exp(-π d (k + a)^2 + 2π i y (k + a)) = d^{-1/2} ∑' m : ℤ, exp(2π i m a - π d^{-1} (m - y)^2)`. -/
theorem gaussian_poisson_1d {d : ℝ} (hd : 0 < d) (a y : ℝ) :
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (d : ℂ) * ((k : ℝ) + a : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * ((k : ℝ) + a : ℂ))) =
      (((Real.sqrt d)⁻¹ : ℝ) : ℂ) *
        ∑' m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (a : ℂ) -
          (Real.pi : ℂ) * ((d⁻¹ : ℝ) : ℂ) * ((m : ℝ) - y : ℂ) ^ 2) := by
  let f : ℝ → ℂ := fun x =>
    Complex.exp (-(Real.pi : ℂ) * (d : ℂ) * (x : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ))
  have hc : Continuous f := by
    dsimp [f]; fun_prop
  have hd_re : 0 < ((d : ℂ)).re := by simpa using hd
  have hfourier : ∀ t : ℝ,
      FourierTransform.fourier f t =
        (((Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * ((d⁻¹ : ℝ) : ℂ) * ((t : ℝ) - y : ℂ) ^ 2) := by
    intro t
    have hfg := congrFun (fourier_gaussian_pi' hd_re (Complex.I * (y : ℂ))) t
    have hfeq : (fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * (d : ℂ) * (x : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ)) * (x : ℂ))) = f := by
      funext x; dsimp [f]; congr 1; ring
    rw [hfeq] at hfg
    rw [hfg]
    have hsqrt : (1 : ℂ) / (d : ℂ) ^ (1 / 2 : ℂ) = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) := by
      have h1 : (d : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt d : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hd.le]
        norm_num
      rw [h1, one_div, ← Complex.ofReal_inv]
    rw [hsqrt]
    refine congrArg ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * ·) (congrArg Complex.exp ?_)
    have hI2 : Complex.I * (Complex.I * (y : ℂ)) = -(y : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [hI2]
    push_cast
    ring
  have hnorm_gauss : ∀ (a0 : ℝ) (_ha0 : 0 < a0) (sh : ℝ) (c0 : ℝ),
      (fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * (a0 : ℂ) * ((x : ℝ) - sh : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (c0 : ℂ) * (x : ℂ)))
        =O[Filter.cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    intro a0 ha0 sh c0
    have hre_pos : 0 < ((Real.pi * a0 / 2 : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]; positivity
    have ho := (isLittleO_exp_neg_mul_sq_cocompact (a := ((Real.pi * a0 / 2 : ℝ) : ℂ)) hre_pos (-2 : ℝ)).isBigO
    refine Asymptotics.IsBigO.trans ?_ ho
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.exp (Real.pi * a0 * sh ^ 2), Filter.Eventually.of_forall ?_⟩
    intro x
    rw [Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-(Real.pi : ℂ) * (a0 : ℂ) * ((x : ℝ) - sh : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (c0 : ℂ) * (x : ℂ)).re =
        -Real.pi * a0 * (x - sh) ^ 2 := by
      simp [sq]
    have hre2 : (-((Real.pi * a0 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2).re =
        -(Real.pi * a0 / 2) * x ^ 2 := by
      simp [sq]
    rw [hre1, hre2, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ Real.pi * a0 * (x - 2 * sh) ^ 2 / 2 := by positivity
    have hdiff : -Real.pi * a0 * (x - sh) ^ 2 =
        Real.pi * a0 * sh ^ 2 + -(Real.pi * a0 / 2) * x ^ 2 -
          Real.pi * a0 * (x - 2 * sh) ^ 2 / 2 := by ring
    linarith [hdiff, hsq]
  have hnorm_f : f =O[Filter.cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    have hg := hnorm_gauss d hd 0 y
    have hfeq : f = fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * (d : ℂ) * ((x : ℝ) - 0 : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ)) := by
      funext x; dsimp [f]; simp
    rwa [hfeq]
  have hnorm_Ff : (FourierTransform.fourier f) =O[Filter.cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    have hfeq : FourierTransform.fourier f =
        fun t : ℝ => (((Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * ((d⁻¹ : ℝ) : ℂ) * ((t : ℝ) - y : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) := by
      funext t
      rw [hfourier t]
      congr 1; congr 1; push_cast; ring
    rw [hfeq]
    exact (hnorm_gauss d⁻¹ (inv_pos.mpr hd) y 0).const_mul_left _
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hc (by norm_num : (1 : ℝ) < 2)
    hnorm_f hnorm_Ff a
  have hlhs : (∑' k : ℤ, f (a + (k : ℝ))) =
      ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (d : ℂ) * ((k : ℝ) + a : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * ((k : ℝ) + a : ℂ)) := by
    refine tsum_congr (fun k => ?_)
    dsimp [f]
    congr 1
    push_cast
    ring
  rw [← hlhs, hpois]
  rw [← tsum_mul_left]
  refine tsum_congr ?_
  intro m
  rw [hfourier (m : ℝ)]
  have hfour : fourier m (a : UnitAddCircle) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (a : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hfour]
  have hexp :
      Complex.exp (-(Real.pi : ℂ) * ((d⁻¹ : ℝ) : ℂ) * ((m : ℝ) - y : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (a : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (a : ℂ) -
        (Real.pi : ℂ) * ((d⁻¹ : ℝ) : ℂ) * ((m : ℝ) - y : ℂ) ^ 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc (((Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * ((d⁻¹ : ℝ) : ℂ) * ((m : ℝ) - y : ℂ) ^ 2) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (a : ℂ))
      = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-(Real.pi : ℂ) * ((d⁻¹ : ℝ) : ℂ) * ((m : ℝ) - y : ℂ) ^ 2) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (a : ℂ))) := by ring
    _ = _ := by rw [hexp]

private lemma summable_exp_neg_pi_mul_shift_sq {d : ℝ} (hd : 0 < d) (u : ℝ) :
    Summable (fun k : ℤ => Real.exp (-Real.pi * d * ((k : ℝ) + u) ^ 2)) := by
  have hlin : Summable (fun k : ℤ => Real.exp (-Real.pi * d / 2 * (k : ℝ) ^ 2)) := by
    have hpos : 0 < Real.pi * d / 2 := by positivity
    have hnat : Summable (fun n : ℕ => Real.exp (-Real.pi * d / 2 * (n : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith : -(Real.pi * d / 2) < 0)))
      intro n
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases n with _ | n
        · norm_num
        · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by simpa using hnat⟩
  refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) ?_
    (hlin.mul_left (Real.exp (Real.pi * d * u ^ 2)))
  intro k
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ Real.pi * d * ((k : ℝ) + 2 * u) ^ 2 / 2 := by positivity
  linarith

/-- Summability of shifted Gaussian theta series for any positive-definite `Y`. -/
theorem summable_exp_neg_pi_quadForm_shift :
    ∀ {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}, Y.PosDef → ∀ (a : Fin s → ℝ),
      Summable (fun n : Fin s → ℤ =>
        Real.exp (-Real.pi * quadForm Y (fun i => (n i : ℝ) + a i)))
  | 0, _, _, _ => by
      have : Finite (Fin 0 → ℤ) := inferInstance
      exact Summable.of_finite
  | s + 1, Y, hY, a => by
      have hd_pos : 0 < Y 0 0 := posDef_zero_zero_pos hY
      have hS_pd : (schurComp Y).PosDef := schurComp_posDef hY
      have hsplit : ∀ (k : ℤ) (n' : Fin s → ℤ),
          Real.exp (-Real.pi * quadForm Y (fun i => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i)) =
            Real.exp (-Real.pi * Y 0 0 *
              ((k : ℝ) + (a 0 + (Y 0 0)⁻¹ *
                linDot (fun i : Fin s => Y 0 i.succ) (fun i => (n' i : ℝ) + a i.succ))) ^ 2) *
            Real.exp (-Real.pi * quadForm (schurComp Y) (fun i => (n' i : ℝ) + a i.succ)) := by
        intro k n'
        have harg : (fun i : Fin (s + 1) => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i) =
            Fin.cons ((k : ℝ) + a 0) (fun i : Fin s => (n' i : ℝ) + a i.succ) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [harg, quadForm_schur_split Y hY.isHermitian hd_pos.ne', ← Real.exp_add]
        congr 1; ring
      -- Uniform upper bound on the 1D shifted Gaussian sum over all real shifts `u`
      let C1 : ℝ := ∑' k : ℤ, Real.exp (-Real.pi * Y 0 0 * (k : ℝ) ^ 2)
      have hC1_bound : ∀ u : ℝ,
          (∑' k : ℤ, Real.exp (-Real.pi * Y 0 0 * ((k : ℝ) + u) ^ 2)) ≤
            (Real.sqrt (Y 0 0))⁻¹ * (∑' m : ℤ, Real.exp (-Real.pi * (Y 0 0)⁻¹ * (m : ℝ) ^ 2)) := by
        intro u
        have h1d := gaussian_poisson_1d hd_pos u 0
        have hre := congrArg Complex.re h1d
        have hsum_lhs : Summable (fun k : ℤ =>
            Complex.exp (-(Real.pi : ℂ) * (Y 0 0 : ℂ) * ((k : ℝ) + u : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (0 : ℂ) * ((k : ℝ) + u : ℂ))) := by
          refine Summable.of_norm ?_
          refine (summable_exp_neg_pi_mul_shift_sq hd_pos u).congr (fun k => ?_)
          rw [Complex.norm_exp]; simp [sq]
        have hsum_rhs : Summable (fun m : ℤ =>
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ) -
              (Real.pi : ℂ) * (((Y 0 0)⁻¹ : ℝ) : ℂ) * ((m : ℝ) - 0 : ℂ) ^ 2)) := by
          refine Summable.of_norm ?_
          refine (summable_exp_neg_pi_mul_shift_sq (inv_pos.mpr hd_pos) 0).congr (fun m => ?_)
          rw [Complex.norm_exp]; simp [sq]
        have hlhs_eq :
            (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (Y 0 0 : ℂ) * ((k : ℝ) + u : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (0 : ℂ) * ((k : ℝ) + u : ℂ))).re =
            ∑' k : ℤ, Real.exp (-Real.pi * Y 0 0 * ((k : ℝ) + u) ^ 2) := by
          rw [Complex.re_tsum hsum_lhs]
          refine tsum_congr (fun k => ?_)
          simp only [mul_zero, zero_mul, add_zero]
          rw [show (-(Real.pi : ℂ) * (Y 0 0 : ℂ) * ((k : ℝ) + u : ℂ) ^ 2) =
            ((-Real.pi * Y 0 0 * ((k : ℝ) + u) ^ 2 : ℝ) : ℂ) by push_cast; ring]
          exact Complex.exp_ofReal_re _
        have hrhs_le :
            ((((Real.sqrt (Y 0 0))⁻¹ : ℝ) : ℂ) *
              ∑' m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ) -
                (Real.pi : ℂ) * (((Y 0 0)⁻¹ : ℝ) : ℂ) * ((m : ℝ) - 0 : ℂ) ^ 2)).re ≤
            (Real.sqrt (Y 0 0))⁻¹ *
              ∑' m : ℤ, Real.exp (-Real.pi * (Y 0 0)⁻¹ * (m : ℝ) ^ 2) := by
          have hnorm := Complex.re_le_norm
            ((((Real.sqrt (Y 0 0))⁻¹ : ℝ) : ℂ) *
              ∑' m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ) -
                (Real.pi : ℂ) * (((Y 0 0)⁻¹ : ℝ) : ℂ) * ((m : ℝ) - 0 : ℂ) ^ 2))
          refine le_trans hnorm ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
          refine le_trans (norm_tsum_le_tsum_norm hsum_rhs.norm) ?_
          refine le_of_eq (tsum_congr (fun m => ?_))
          rw [Complex.norm_exp]; simp [sq]
        have hre' := hlhs_eq.symm.trans hre
        exact le_trans hre'.le hrhs_le
      let e : (ℤ × (Fin s → ℤ)) ≃ (Fin (s + 1) → ℤ) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun n => (n 0, fun i => n i.succ)
          left_inv := fun ⟨k, n'⟩ => by ext <;> simp
          right_inv := fun n => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      have hih : Summable (fun n' : Fin s → ℤ =>
          Real.exp (-Real.pi * quadForm (schurComp Y) (fun i => (n' i : ℝ) + a i.succ))) :=
        summable_exp_neg_pi_quadForm_shift hS_pd (fun i => a i.succ)
      let e' : ((Fin s → ℤ) × ℤ) ≃ (Fin (s + 1) → ℤ) :=
        (Equiv.prodComm (Fin s → ℤ) ℤ).trans e
      rw [← Equiv.summable_iff e']
      change Summable (fun p : (Fin s → ℤ) × ℤ =>
        Real.exp (-Real.pi * quadForm Y (fun i => ((Fin.cons (α := fun _ => ℤ) p.2 p.1 i : ℤ) : ℝ) + a i)))
      rw [summable_prod_of_nonneg (fun p => (Real.exp_pos _).le)]
      let u_fn : (Fin s → ℤ) → ℝ := fun n' =>
        a 0 + (Y 0 0)⁻¹ * linDot (fun i : Fin s => Y 0 i.succ) (fun i => (n' i : ℝ) + a i.succ)
      refine ⟨?_, ?_⟩
      · intro n'
        refine ((summable_exp_neg_pi_mul_shift_sq hd_pos (u_fn n')).mul_right
          (Real.exp (-Real.pi * quadForm (schurComp Y) (fun i => (n' i : ℝ) + a i.succ)))).congr ?_
        intro k
        exact (hsplit k n').symm
      · let M1 : ℝ := (Real.sqrt (Y 0 0))⁻¹ *
          (∑' m : ℤ, Real.exp (-Real.pi * (Y 0 0)⁻¹ * (m : ℝ) ^ 2))
        refine Summable.of_nonneg_of_le
          (fun n' => tsum_nonneg (fun k => (Real.exp_pos _).le)) ?_
          (hih.mul_left M1)
        intro n'
        calc (∑' k : ℤ, Real.exp (-Real.pi * quadForm Y (fun i => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i)))
            = ∑' k : ℤ, Real.exp (-Real.pi * Y 0 0 * ((k : ℝ) + u_fn n') ^ 2) *
                Real.exp (-Real.pi * quadForm (schurComp Y) (fun i => (n' i : ℝ) + a i.succ)) :=
              tsum_congr (fun k => hsplit k n')
          _ = (∑' k : ℤ, Real.exp (-Real.pi * Y 0 0 * ((k : ℝ) + u_fn n') ^ 2)) *
                Real.exp (-Real.pi * quadForm (schurComp Y) (fun i => (n' i : ℝ) + a i.succ)) :=
              tsum_mul_right
          _ ≤ M1 * Real.exp (-Real.pi * quadForm (schurComp Y) (fun i => (n' i : ℝ) + a i.succ)) :=
              mul_le_mul_of_nonneg_right (hC1_bound (u_fn n')) (Real.exp_pos _).le

private lemma summable_cexp_neg_pi_quadForm_shift_phase {s : ℕ}
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) (a y : Fin s → ℝ) :
    Summable (fun n : Fin s → ℤ =>
      Complex.exp (-(Real.pi : ℂ) * (quadForm Y (fun i => (n i : ℝ) + a i) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (linDot y (fun i => (n i : ℝ) + a i) : ℂ))) := by
  refine Summable.of_norm ?_
  refine (summable_exp_neg_pi_quadForm_shift hY a).congr (fun n => ?_)
  rw [Complex.norm_exp]
  congr 1
  simp [linDot]

private lemma summable_cexp_phase_neg_pi_quadForm {s : ℕ}
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) (a y : Fin s → ℝ) :
    Summable (fun m : Fin s → ℤ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (linDot (fun i => (m i : ℝ)) a : ℂ) -
        (Real.pi : ℂ) * (quadForm Y⁻¹ (fun i => (m i : ℝ) - y i) : ℂ))) := by
  refine Summable.of_norm ?_
  refine (summable_exp_neg_pi_quadForm_shift hY.inv (fun i => -y i)).congr (fun m => ?_)
  rw [Complex.norm_exp]
  congr 1
  have harg : (fun i : Fin s => (m i : ℝ) + -y i) = (fun i : Fin s => (m i : ℝ) - y i) := by
    funext i; ring
  rw [harg]
  simp [linDot]

/-- **Multidimensional Gaussian Poisson Summation Formula** (with shift `a` and phase `y`):
For every dimension `s : ℕ`, every positive-definite symmetric `Y : Matrix (Fin s) (Fin s) ℝ`,
and all `a, y : Fin s → ℝ`:
`∑' n : Fin s → ℤ, exp(-π Q_Y(n + a) + 2πi ⟨y, n + a⟩)`
`= (det Y)^{-1/2} ∑' m : Fin s → ℤ, exp(2πi ⟨m, a⟩ - π Q_{Y⁻¹}(m - y))`. -/
theorem gaussian_poisson_posDef :
    ∀ {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}, Y.PosDef → ∀ (a y : Fin s → ℝ),
      (∑' n : Fin s → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (quadForm Y (fun i => (n i : ℝ) + a i) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (linDot y (fun i => (n i : ℝ) + a i) : ℂ))) =
      (((Real.sqrt Y.det)⁻¹ : ℝ) : ℂ) *
        ∑' m : Fin s → ℤ,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (linDot (fun i => (m i : ℝ)) a : ℂ) -
            (Real.pi : ℂ) * (quadForm Y⁻¹ (fun i => (m i : ℝ) - y i) : ℂ))
  | 0, Y, _, a, y => by
      have hdet : Y.det = 1 := Matrix.det_isEmpty
      simp [quadForm, linDot, hdet]
  | s + 1, Y, hY, a, y => by
      have hd_pos : 0 < Y 0 0 := posDef_zero_zero_pos hY
      have hS_pd : (schurComp Y).PosDef := schurComp_posDef hY
      have hdet_eq : Y.det = Y 0 0 * (schurComp Y).det := det_eq_mul_det_schurComp hY
      have hsqrt_det : (Real.sqrt Y.det)⁻¹ = (Real.sqrt (Y 0 0))⁻¹ * (Real.sqrt (schurComp Y).det)⁻¹ := by
        rw [hdet_eq, Real.sqrt_mul hd_pos.le, mul_inv]
      let d := Y 0 0
      let b : Fin s → ℝ := fun i => Y 0 i.succ
      let S := schurComp Y
      let a' : Fin s → ℝ := fun i => a i.succ
      let y' : Fin s → ℝ := fun i => y i.succ
      let e : ((Fin s → ℤ) × ℤ) ≃ (Fin (s + 1) → ℤ) :=
        { toFun := fun p => Fin.cons p.2 p.1
          invFun := fun n => (fun i => n i.succ, n 0)
          left_inv := fun ⟨n', k⟩ => by ext <;> simp
          right_inv := fun n => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      let u : (Fin s → ℤ) → ℝ := fun n' => a 0 + d⁻¹ * linDot b (fun i => (n' i : ℝ) + a' i)
      let F : (Fin s → ℤ) → ℤ → ℂ := fun n' m₀ =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₀ : ℂ) * (a 0 : ℂ) -
          (Real.pi : ℂ) * ((d⁻¹ : ℝ) : ℂ) * ((m₀ : ℝ) - y 0 : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (quadForm S (fun i => (n' i : ℝ) + a' i) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (linDot (fun i => y' i + ((m₀ : ℝ) - y 0) * d⁻¹ * b i)
              (fun i => (n' i : ℝ) + a' i) : ℂ))
      have hF_summable : Summable (Function.uncurry F) := by
        have hF_norm : ∀ (n' : Fin s → ℤ) (m₀ : ℤ), ‖F n' m₀‖ =
            Real.exp (-Real.pi * d⁻¹ * ((m₀ : ℝ) + -y 0) ^ 2) *
              Real.exp (-Real.pi * quadForm S (fun i => (n' i : ℝ) + a' i)) := by
          intro n' m₀
          dsimp [F]
          rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
          congr 1
          · congr 1
            simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, sq, sub_im]
            ring
          · congr 1
            simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Complex.re_ofNat, Complex.im_ofNat]
            ring
        refine Summable.of_norm ?_
        rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
        have hs_n' := summable_exp_neg_pi_quadForm_shift hS_pd a'
        have hs_m0 := summable_exp_neg_pi_mul_shift_sq (inv_pos.mpr hd_pos) (-y 0)
        refine ⟨?_, ?_⟩
        · intro n'
          exact (hs_m0.mul_right _).congr (fun m₀ => (hF_norm n' m₀).symm)
        · refine (hs_n'.mul_left
            (∑' m₀ : ℤ, Real.exp (-Real.pi * d⁻¹ * ((m₀ : ℝ) + -y 0) ^ 2))).congr ?_
          intro n'
          rw [← tsum_mul_right]
          exact tsum_congr (fun m₀ => (hF_norm n' m₀).symm)
      have hstep1 :
          (∑' n : Fin (s + 1) → ℤ,
            Complex.exp (-(Real.pi : ℂ) * (quadForm Y (fun i => (n i : ℝ) + a i) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (linDot y (fun i => (n i : ℝ) + a i) : ℂ))) =
          ∑' n' : Fin s → ℤ, ∑' k : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (quadForm Y (fun i => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (linDot y (fun i => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i) : ℂ)) := by
        rw [← Equiv.tsum_eq e]
        exact Summable.tsum_prod
          ((Equiv.summable_iff e).mpr (summable_cexp_neg_pi_quadForm_shift_phase hY a y))
      have hstep2 : ∀ n' : Fin s → ℤ,
          (∑' k : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (quadForm Y (fun i => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (linDot y (fun i => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i) : ℂ))) =
          (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * ∑' m₀ : ℤ, F n' m₀ := by
        intro n'
        have hlin_shift : ∀ k : ℤ,
            linDot y (fun i => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i) =
              y 0 * ((k : ℝ) + u n') +
                (linDot y' (fun i => (n' i : ℝ) + a' i) -
                  y 0 * d⁻¹ * linDot b (fun i => (n' i : ℝ) + a' i)) := by
          intro k
          have hu_def : u n' = a 0 + d⁻¹ * linDot b (fun i => (n' i : ℝ) + a' i) := rfl
          rw [hu_def]
          simp only [linDot, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          change y 0 * ((k : ℝ) + a 0) + _ = _
          dsimp [a', y', b]
          ring
        have hq_shift : ∀ k : ℤ,
            quadForm Y (fun i => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i) =
              d * ((k : ℝ) + u n') ^ 2 + quadForm S (fun i => (n' i : ℝ) + a' i) := by
          intro k
          have harg : (fun i : Fin (s + 1) => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i) =
              Fin.cons ((k : ℝ) + a 0) (fun i => (n' i : ℝ) + a' i) := by
            funext i; refine Fin.cases ?_ ?_ i
            · simp [Fin.cons_zero]
            · intro j; simp [Fin.cons_succ, a']
          rw [harg, quadForm_schur_split Y hY.isHermitian hd_pos.ne']
          exact congrArg (· + quadForm S (fun i => (n' i : ℝ) + a' i)) (by dsimp [d, u, b]; ring)
        let tail := Complex.exp (-(Real.pi : ℂ) * (quadForm S (fun i => (n' i : ℝ) + a' i) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((linDot y' (fun i => (n' i : ℝ) + a' i) -
              y 0 * d⁻¹ * linDot b (fun i => (n' i : ℝ) + a' i) : ℝ) : ℂ))
        have hfactor : ∀ k : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (quadForm Y (fun i => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (linDot y (fun i => ((Fin.cons (α := fun _ => ℤ) k n' i : ℤ) : ℝ) + a i) : ℂ)) =
            Complex.exp (-(Real.pi : ℂ) * (d : ℂ) * ((k : ℝ) + u n' : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (y 0 : ℂ) * ((k : ℝ) + u n' : ℂ)) * tail := by
          intro k
          rw [hq_shift k, hlin_shift k]
          dsimp [tail]
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        simp_rw [hfactor]
        rw [tsum_mul_right, gaussian_poisson_1d hd_pos (u n') (y 0), mul_assoc, ← tsum_mul_right]
        refine congrArg ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * ·) ?_
        refine tsum_congr (fun m₀ => ?_)
        dsimp [F, tail]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hlin_comb : linDot (fun i => y' i + ((m₀ : ℝ) - y 0) * d⁻¹ * b i)
            (fun i => (n' i : ℝ) + a' i) =
            linDot y' (fun i => (n' i : ℝ) + a' i) +
              ((m₀ : ℝ) - y 0) * d⁻¹ * linDot b (fun i => (n' i : ℝ) + a' i) := by
          simp only [linDot, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hlin_comb]
        dsimp [u]
        push_cast; ring
      rw [hstep1]
      simp_rw [hstep2]
      rw [tsum_mul_left, ← Summable.tsum_comm hF_summable]
      have hstep3 : ∀ m₀ : ℤ,
          (∑' n' : Fin s → ℤ, F n' m₀) =
          (((Real.sqrt S.det)⁻¹ : ℝ) : ℂ) *
            ∑' m' : Fin s → ℤ,
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (linDot (fun i => ((Fin.cons (α := fun _ => ℤ) m₀ m' i : ℤ) : ℝ)) a : ℂ) -
                (Real.pi : ℂ) * (quadForm Y⁻¹ (fun i => ((Fin.cons (α := fun _ => ℤ) m₀ m' i : ℤ) : ℝ) - y i) : ℂ)) := by
        intro m₀
        have hpull : (∑' n' : Fin s → ℤ, F n' m₀) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₀ : ℂ) * (a 0 : ℂ) -
              (Real.pi : ℂ) * ((d⁻¹ : ℝ) : ℂ) * ((m₀ : ℝ) - y 0 : ℂ) ^ 2) *
            ∑' n' : Fin s → ℤ,
              Complex.exp (-(Real.pi : ℂ) * (quadForm S (fun i => (n' i : ℝ) + a' i) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  (linDot (fun i => y' i + ((m₀ : ℝ) - y 0) * d⁻¹ * b i)
                    (fun i => (n' i : ℝ) + a' i) : ℂ)) :=
          tsum_mul_left
        rw [hpull, gaussian_poisson_posDef hS_pd a' (fun i => y' i + ((m₀ : ℝ) - y 0) * d⁻¹ * b i)]
        rw [← mul_assoc, mul_comm _ (((Real.sqrt S.det)⁻¹ : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
        refine congrArg ((((Real.sqrt S.det)⁻¹ : ℝ) : ℂ) * ·) ?_
        refine tsum_congr (fun m' => ?_)
        rw [← Complex.exp_add]
        congr 1
        have harg : (fun i : Fin (s + 1) => ((Fin.cons (α := fun _ => ℤ) m₀ m' i : ℤ) : ℝ) - y i) =
            Fin.cons ((m₀ : ℝ) - y 0) (fun i => (m' i : ℝ) - y' i) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [y']
        have hqinv := quadForm_inv_fin_cons hY ((m₀ : ℝ) - y 0) (fun i => (m' i : ℝ) - y' i)
        have hsub : (fun i : Fin s => (m' i : ℝ) - (y' i + ((m₀ : ℝ) - y 0) * d⁻¹ * b i)) =
            (fun i : Fin s => ((m' i : ℝ) - y' i) - ((m₀ : ℝ) - y 0) * d⁻¹ * b i) := by
          funext i; ring
        have hlin : linDot (fun i => ((Fin.cons (α := fun _ => ℤ) m₀ m' i : ℤ) : ℝ)) a =
            (m₀ : ℝ) * a 0 + linDot (fun i => (m' i : ℝ)) a' := by
          simp [linDot, Fin.sum_univ_succ, a']
        rw [harg, hqinv, hsub, hlin]
        dsimp [d, b, S]; push_cast; ring
      simp_rw [hstep3]
      rw [tsum_mul_left, ← mul_assoc, hsqrt_det, Complex.ofReal_mul]
      congr 1
      let eR : (ℤ × (Fin s → ℤ)) ≃ (Fin (s + 1) → ℤ) :=
        (Equiv.prodComm ℤ (Fin s → ℤ)).trans e
      rw [← Equiv.tsum_eq eR]
      have hsum_rhs := (Equiv.summable_iff eR).mpr (summable_cexp_phase_neg_pi_quadForm hY a y)
      exact (Summable.tsum_prod hsum_rhs).symm

/-- Real specialization of multidimensional Gaussian Poisson summation (`a = 0, y = 0`):
`∑' n, exp(-π Q_Y(n)) = (det Y)^{-1/2} ∑' m, exp(-π Q_{Y⁻¹}(m))`. -/
theorem theta_poisson_real {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) :
    (∑' n : Fin s → ℤ, Real.exp (-Real.pi * quadForm Y (fun i => (n i : ℝ)))) =
      (Real.sqrt Y.det)⁻¹ *
        ∑' m : Fin s → ℤ, Real.exp (-Real.pi * quadForm Y⁻¹ (fun i => (m i : ℝ))) := by
  have h := congrArg Complex.re (gaussian_poisson_posDef hY 0 0)
  have hsumL : Summable (fun n : Fin s → ℤ =>
      Complex.exp (-(Real.pi : ℂ) * (quadForm Y (fun i => (n i : ℝ) + (0 : Fin s → ℝ) i) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          (linDot (0 : Fin s → ℝ) (fun i => (n i : ℝ) + (0 : Fin s → ℝ) i) : ℂ))) := by
    refine Summable.of_norm ?_
    refine (summable_exp_neg_pi_quadForm_shift hY 0).congr (fun n => ?_)
    rw [Complex.norm_exp]; simp [linDot]
  have hsumR : Summable (fun m : Fin s → ℤ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (linDot (fun i => (m i : ℝ)) (0 : Fin s → ℝ) : ℂ) -
        (Real.pi : ℂ) * (quadForm Y⁻¹ (fun i => (m i : ℝ) - (0 : Fin s → ℝ) i) : ℂ))) := by
    refine Summable.of_norm ?_
    refine (summable_exp_neg_pi_quadForm_shift hY.inv 0).congr (fun m => ?_)
    rw [Complex.norm_exp]; simp [linDot]
  have hlhs : (∑' n : Fin s → ℤ,
      Complex.exp (-(Real.pi : ℂ) * (quadForm Y (fun i => (n i : ℝ) + (0 : Fin s → ℝ) i) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          (linDot (0 : Fin s → ℝ) (fun i => (n i : ℝ) + (0 : Fin s → ℝ) i) : ℂ))).re =
      ∑' n : Fin s → ℤ, Real.exp (-Real.pi * quadForm Y (fun i => (n i : ℝ))) := by
    rw [Complex.re_tsum hsumL]
    refine tsum_congr (fun n => ?_)
    simp only [Pi.zero_apply, add_zero, linDot, zero_mul, Finset.sum_const_zero,
      Complex.ofReal_zero, mul_zero]
    rw [show (-(Real.pi : ℂ) * (quadForm Y (fun i => (n i : ℝ)) : ℂ)) =
      ((-Real.pi * quadForm Y (fun i => (n i : ℝ)) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.exp_ofReal_re _
  have hrhs : ((((Real.sqrt Y.det)⁻¹ : ℝ) : ℂ) * ∑' m : Fin s → ℤ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (linDot (fun i => (m i : ℝ)) (0 : Fin s → ℝ) : ℂ) -
        (Real.pi : ℂ) * (quadForm Y⁻¹ (fun i => (m i : ℝ) - (0 : Fin s → ℝ) i) : ℂ))).re =
      (Real.sqrt Y.det)⁻¹ *
        ∑' m : Fin s → ℤ, Real.exp (-Real.pi * quadForm Y⁻¹ (fun i => (m i : ℝ))) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_tsum hsumR]
    refine congrArg ((Real.sqrt Y.det)⁻¹ * ·) ?_
    refine tsum_congr (fun m => ?_)
    simp only [Pi.zero_apply, sub_zero, linDot, mul_zero, Finset.sum_const_zero,
      Complex.ofReal_zero, zero_sub]
    rw [show -((Real.pi : ℂ) * (quadForm Y⁻¹ (fun i => (m i : ℝ)) : ℂ)) =
      ((-Real.pi * quadForm Y⁻¹ (fun i => (m i : ℝ)) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.exp_ofReal_re (-Real.pi * quadForm Y⁻¹ (fun i => (m i : ℝ)))
  linarith [h, hlhs, hrhs]

/-- **Gaussian theta scaling inequality** (key step of Banaszczyk Lemma 1.5):
For any positive-definite `Y` in dimension `s` and any `0 < t ≤ 1`:
`t^(s/2) * ∑' n, exp(-π t Q_Y(n)) ≤ ∑' n, exp(-π Q_Y(n))`. -/
theorem theta_scaling_ineq {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ ((s : ℝ) / 2) *
        (∑' n : Fin s → ℤ, Real.exp (-Real.pi * t * quadForm Y (fun i => (n i : ℝ)))) ≤
      ∑' n : Fin s → ℤ, Real.exp (-Real.pi * quadForm Y (fun i => (n i : ℝ))) := by
  have hY_t : (t • Y).PosDef := hY.smul ht0
  have hdet_t : (t • Y).det = t ^ s * Y.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hsqrt_t : Real.sqrt (t • Y).det = t ^ ((s : ℝ) / 2) * Real.sqrt Y.det := by
    rw [hdet_t, Real.sqrt_mul (pow_nonneg ht0.le s)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1; ring
  have hpois_t := theta_poisson_real hY_t
  have hpois_1 := theta_poisson_real hY
  have hsum_t_eq :
      (∑' n : Fin s → ℤ, Real.exp (-Real.pi * t * quadForm Y (fun i => (n i : ℝ)))) =
        (Real.sqrt (t • Y).det)⁻¹ *
          ∑' m : Fin s → ℤ, Real.exp (-Real.pi * t⁻¹ * quadForm Y⁻¹ (fun i => (m i : ℝ))) := by
    have hYu : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY.det_pos.ne'
    rw [show (∑' n : Fin s → ℤ, Real.exp (-Real.pi * t * quadForm Y (fun i => (n i : ℝ)))) =
        ∑' n : Fin s → ℤ, Real.exp (-Real.pi * quadForm (t • Y) (fun i => (n i : ℝ))) from
        tsum_congr (fun n => by rw [quadForm_smul]; congr 1; ring)]
    rw [hpois_t]
    refine congrArg ((Real.sqrt (t • Y).det)⁻¹ * ·) (tsum_congr (fun m => congrArg Real.exp ?_))
    rw [quadForm_inv_smul ht0.ne' hYu]; ring
  have ht_rpow_pos : 0 < t ^ ((s : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
  have hmono :
      (∑' m : Fin s → ℤ, Real.exp (-Real.pi * t⁻¹ * quadForm Y⁻¹ (fun i => (m i : ℝ)))) ≤
        ∑' m : Fin s → ℤ, Real.exp (-Real.pi * quadForm Y⁻¹ (fun i => (m i : ℝ))) := by
    have hsL : Summable (fun m : Fin s → ℤ =>
        Real.exp (-Real.pi * t⁻¹ * quadForm Y⁻¹ (fun i => (m i : ℝ)))) := by
      have hYu : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY.det_pos.ne'
      have hraw := summable_exp_neg_pi_quadForm_shift hY_t.inv 0
      refine hraw.congr (fun m => ?_)
      simp only [Pi.zero_apply, add_zero, quadForm_inv_smul ht0.ne' hYu]; congr 1; ring
    have hsR : Summable (fun m : Fin s → ℤ =>
        Real.exp (-Real.pi * quadForm Y⁻¹ (fun i => (m i : ℝ)))) := by
      simpa using summable_exp_neg_pi_quadForm_shift hY.inv 0
    refine hsL.tsum_le_tsum (fun m => ?_) hsR
    apply Real.exp_le_exp.mpr
    have hinv_ge : 1 ≤ t⁻¹ := by
      rwa [le_inv_comm₀ zero_lt_one ht0, inv_one]
    have hq_nn : 0 ≤ quadForm Y⁻¹ (fun i => (m i : ℝ)) :=
      quadForm_nonneg_of_posDef hY.inv _
    have hmul := mul_le_mul_of_nonneg_right hinv_ge (mul_nonneg Real.pi_pos.le hq_nn)
    linarith
  rw [hsum_t_eq, hsqrt_t, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ ht_rpow_pos.ne', one_mul, hpois_1]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- **Banaszczyk's Lemma 1.5** (exact scaled form for any positive-definite `Y`, `α > 0`, `R > 0`):
Let `β := α * R^2 / s`. Whenever `1/2 < β`,
`∑_{n ∈ ℤ^s, R^2 ≤ Q_Y(n)} exp(-α Q_Y(n)) ≤ (2 β exp(1 - 2 β))^(s/2) * ∑_{n ∈ ℤ^s} exp(-α Q_Y(n))`. -/
theorem banaszczyk_lemma_1_5 {s : ℕ} (hs : 1 ≤ s) {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R)
    (hβ : (1 : ℝ) / 2 < α * R ^ 2 / (s : ℝ)) :
    let β := α * R ^ 2 / (s : ℝ)
    (∑' n : {n : Fin s → ℤ // R ^ 2 ≤ quadForm Y (fun i => (n i : ℝ))},
        Real.exp (-α * quadForm Y (fun i => (n.1 i : ℝ)))) ≤
      (2 * β * Real.exp (1 - 2 * β)) ^ ((s : ℝ) / 2) *
        ∑' n : Fin s → ℤ, Real.exp (-α * quadForm Y (fun i => (n i : ℝ))) := by
  dsimp only
  let β : ℝ := α * R ^ 2 / (s : ℝ)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := lt_trans (by norm_num) hβ
  let t : ℝ := (2 * β)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith)
  have ht_le : t ≤ 1 := by
    dsimp [t]
    exact inv_le_one_of_one_le₀ (by linarith)
  let Yα : Matrix (Fin s) (Fin s) ℝ := (α / Real.pi) • Y
  have hYα_pd : Yα.PosDef := hY.smul (div_pos hα Real.pi_pos)
  have hqYα : ∀ n : Fin s → ℤ,
      Real.pi * quadForm Yα (fun i => (n i : ℝ)) = α * quadForm Y (fun i => (n i : ℝ)) := by
    intro n
    dsimp [Yα]
    rw [quadForm_smul]
    field_simp [Real.pi_pos.ne']
  have hscale := theta_scaling_ineq hYα_pd ht_pos ht_le
  have hscale' :
      t ^ ((s : ℝ) / 2) *
          (∑' n : Fin s → ℤ, Real.exp (-t * α * quadForm Y (fun i => (n i : ℝ)))) ≤
        ∑' n : Fin s → ℤ, Real.exp (-α * quadForm Y (fun i => (n i : ℝ))) := by
    refine le_of_eq_of_le ?_ (le_of_le_of_eq hscale ?_)
    · refine congrArg (t ^ ((s : ℝ) / 2) * ·) (tsum_congr (fun n => congrArg Real.exp ?_))
      rw [show -Real.pi * t * quadForm Yα (fun i => (n i : ℝ)) = -t * (Real.pi * quadForm Yα (fun i => (n i : ℝ))) by ring, hqYα n]; ring
    · refine tsum_congr (fun n => congrArg Real.exp ?_)
      rw [neg_mul, hqYα n, ← neg_mul]
  have hsum_t : Summable (fun n : Fin s → ℤ =>
      Real.exp (-t * α * quadForm Y (fun i => (n i : ℝ)))) := by
    refine (summable_exp_neg_pi_quadForm_shift (hYα_pd.smul ht_pos) 0).congr (fun n => congrArg Real.exp ?_)
    simp only [Pi.zero_apply, add_zero, quadForm_smul]
    rw [show -Real.pi * (t * quadForm Yα (fun i => (n i : ℝ))) =
      -t * (Real.pi * quadForm Yα (fun i => (n i : ℝ))) by ring, hqYα n]; ring
  let pref : ℝ := Real.exp (-α * (1 - t) * R ^ 2)
  have hmarkov : ∀ n : {n : Fin s → ℤ // R ^ 2 ≤ quadForm Y (fun i => (n i : ℝ))},
      Real.exp (-α * quadForm Y (fun i => (n.1 i : ℝ))) ≤
        pref * Real.exp (-t * α * quadForm Y (fun i => (n.1 i : ℝ))) := by
    intro n
    dsimp [pref]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_le
    have hmul := mul_le_mul_of_nonneg_left n.2 (mul_nonneg hα.le h1t)
    linarith
  have hsub_sum :
      (∑' n : {n : Fin s → ℤ // R ^ 2 ≤ quadForm Y (fun i => (n i : ℝ))},
          Real.exp (-t * α * quadForm Y (fun i => (n.1 i : ℝ)))) ≤
        ∑' n : Fin s → ℤ, Real.exp (-t * α * quadForm Y (fun i => (n i : ℝ))) :=
    (hsum_t.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) hsum_t
  have hfactor_eq : pref * t ^ (-(s : ℝ) / 2) = (2 * β * Real.exp (1 - 2 * β)) ^ ((s : ℝ) / 2) := by
    have h2β_pos : 0 < 2 * β := by linarith
    have ht_pow : t ^ (-(s : ℝ) / 2) = (2 * β) ^ ((s : ℝ) / 2) := by
      dsimp [t]
      rw [Real.inv_rpow h2β_pos.le, ← Real.rpow_neg h2β_pos.le]
      congr 1; ring
    have hpref_eq : pref = (Real.exp (1 - 2 * β)) ^ ((s : ℝ) / 2) := by
      dsimp [pref, t]
      rw [← Real.exp_mul]
      congr 1
      have hαR : α * R ^ 2 = (s : ℝ) * β := by dsimp [β]; field_simp [hs_pos.ne']
      field_simp [h2β_pos.ne']
      nlinarith [hαR]
    rw [ht_pow, hpref_eq, mul_comm, ← Real.mul_rpow h2β_pos.le (Real.exp_pos _).le]
  have htsum_bound :
      (∑' n : Fin s → ℤ, Real.exp (-t * α * quadForm Y (fun i => (n i : ℝ)))) ≤
        t ^ (-(s : ℝ) / 2) * ∑' n : Fin s → ℤ, Real.exp (-α * quadForm Y (fun i => (n i : ℝ))) := by
    have hpos : 0 < t ^ ((s : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
    have hmul : t ^ (-(s : ℝ) / 2) * t ^ ((s : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht_pos, show -(s : ℝ) / 2 + (s : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc _ = t ^ (-(s : ℝ) / 2) * (t ^ ((s : ℝ) / 2) * _) := by rw [← mul_assoc, hmul, one_mul]
      _ ≤ t ^ (-(s : ℝ) / 2) * _ :=
          mul_le_mul_of_nonneg_left hscale' (Real.rpow_nonneg ht_pos.le _)
  calc (∑' n : {n : Fin s → ℤ // R ^ 2 ≤ quadForm Y (fun i => (n i : ℝ))},
          Real.exp (-α * quadForm Y (fun i => (n.1 i : ℝ))))
      ≤ ∑' n : {n : Fin s → ℤ // R ^ 2 ≤ quadForm Y (fun i => (n i : ℝ))},
          pref * Real.exp (-t * α * quadForm Y (fun i => (n.1 i : ℝ))) :=
        Summable.tsum_le_tsum hmarkov
          (Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hmarkov
            ((hsum_t.subtype _).mul_left pref))
          ((hsum_t.subtype _).mul_left pref)
    _ = pref * ∑' n : {n : Fin s → ℤ // R ^ 2 ≤ quadForm Y (fun i => (n i : ℝ))},
          Real.exp (-t * α * quadForm Y (fun i => (n.1 i : ℝ))) := tsum_mul_left
    _ ≤ pref * ∑' n : Fin s → ℤ, Real.exp (-t * α * quadForm Y (fun i => (n i : ℝ))) :=
        mul_le_mul_of_nonneg_left hsub_sum (Real.exp_pos _).le
    _ ≤ pref * (t ^ (-(s : ℝ) / 2) *
          ∑' n : Fin s → ℤ, Real.exp (-α * quadForm Y (fun i => (n i : ℝ)))) :=
        mul_le_mul_of_nonneg_left htsum_bound (Real.exp_pos _).le
    _ = (pref * t ^ (-(s : ℝ) / 2)) *
          ∑' n : Fin s → ℤ, Real.exp (-α * quadForm Y (fun i => (n i : ℝ))) := by ring
    _ = (2 * β * Real.exp (1 - 2 * β)) ^ ((s : ℝ) / 2) *
          ∑' n : Fin s → ℤ, Real.exp (-α * quadForm Y (fun i => (n i : ℝ))) := by
        rw [hfactor_eq]

end

end OddDftAndDelsarteLean4
