import SiegelGeomP1.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Symplectic block normal form and determinant bounds

This file proves the integer Smith-diagonal reduction, symplectic block normal form,
and the sharp determinant bounds for the Siegel upper half-space action.
-/

namespace SiegelGeomP1

open Matrix

/-! ## Integer diagonalization -/

/-- Lift an integer matrix into a rational matrix. -/
def intToRat {m n : Type*} (M : Matrix m n ℤ) : Matrix m n ℚ :=
  M.map (Int.castRingHom ℚ)

private lemma intToRat_mul {m k n : Type*} [Fintype k]
    (A : Matrix m k ℤ) (B : Matrix k n ℤ) :
    intToRat (A * B) = intToRat A * intToRat B := by
  ext i j
  simp [intToRat, Matrix.mul_apply]

private lemma intToRat_one {n : Type*} [DecidableEq n] :
    intToRat (1 : Matrix n n ℤ) = (1 : Matrix n n ℚ) := by
  ext i j
  simp [intToRat, Matrix.one_apply]

private lemma intToRat_zero {m n : Type*} :
    intToRat (0 : Matrix m n ℤ) = (0 : Matrix m n ℚ) := by
  ext i j
  simp [intToRat]

private lemma intToRat_diagonal {n : Type*} [DecidableEq n] (d : n → ℤ) :
    intToRat (diagonal d) = diagonal (fun i => (d i : ℚ)) := by
  rw [intToRat, diagonal_map (by simp)]
  rfl

private lemma isUnit_det_intToRat {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (h : IsUnit M.det) : IsUnit (intToRat M).det := by
  rw [intToRat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact h.map (Int.castRingHom ℚ)

private lemma intToRat_rank_eq_rank_mul {n : ℕ} {Q C V : Matrix (Fin n) (Fin n) ℤ}
    (hQ : IsUnit Q.det) (hV : IsUnit V.det) :
    (intToRat (Q * C * V)).rank = (intToRat C).rank := by
  rw [intToRat_mul, intToRat_mul]
  have hQ' := isUnit_det_intToRat hQ
  have hV' := isUnit_det_intToRat hV
  rw [Matrix.rank_mul_eq_left_of_isUnit_det (intToRat V) (intToRat Q * intToRat C) hV',
      Matrix.rank_mul_eq_right_of_isUnit_det (intToRat Q) (intToRat C) hQ']

private def rowPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  (1 : Matrix (Fin n) (Fin n) ℤ).submatrix e id

private def colPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id e

private lemma rowPerm_mul {n : ℕ} (e : Equiv.Perm (Fin n)) (C : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : (rowPerm e * C) i j = C (e i) j := by
  rw [rowPerm, Matrix.mul_apply]
  simp [Matrix.one_apply, Matrix.submatrix_apply]

private lemma mul_colPerm {n : ℕ} (e : Equiv.Perm (Fin n)) (C : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : (C * colPerm e) i j = C i (e j) := by
  rw [colPerm, Matrix.mul_apply]
  simp [Matrix.one_apply, Matrix.submatrix_apply]

private lemma rowPerm_mul_self_inv {n : ℕ} (e : Equiv.Perm (Fin n)) :
    rowPerm e * rowPerm e.symm = 1 := by
  ext i j
  rw [rowPerm_mul]
  simp [rowPerm, Matrix.one_apply, Matrix.submatrix_apply]

private lemma colPerm_self_inv_mul {n : ℕ} (e : Equiv.Perm (Fin n)) :
    colPerm e.symm * colPerm e = 1 := by
  ext i j
  rw [mul_colPerm]
  simp [colPerm, Matrix.one_apply, Matrix.submatrix_apply]

private lemma isUnit_det_rowPerm {n : ℕ} (e : Equiv.Perm (Fin n)) :
    IsUnit (rowPerm e).det :=
  Matrix.isUnit_det_of_right_inverse (rowPerm_mul_self_inv e)

private lemma isUnit_det_colPerm {n : ℕ} (e : Equiv.Perm (Fin n)) :
    IsUnit (colPerm e).det :=
  Matrix.isUnit_det_of_left_inverse (colPerm_self_inv_mul e)

private lemma isUnit_det_transvection {n : Type*} [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) (c : ℤ) :
    IsUnit (Matrix.transvection i j c).det := by
  have hdet : (Matrix.transvection i j c).det = 1 := Matrix.det_transvection_of_ne i j hij c
  rw [hdet]
  exact isUnit_one

private lemma exists_move_entry {m : ℕ} (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (i0 j0 : Fin (m + 1)) :
    ∃ Q V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      IsUnit Q.det ∧ IsUnit V.det ∧ (Q * C * V) 0 0 = C i0 j0 := by
  let e1 : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i0
  let e2 : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j0
  refine ⟨rowPerm e1, colPerm e2, isUnit_det_rowPerm e1, isUnit_det_colPerm e2, ?_⟩
  rw [mul_colPerm, rowPerm_mul]
  simp [e1, e2]

private lemma exists_row_reduction {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (a : ℤ) (_ha : a ≠ 0) (ha0 : C 0 0 = a)
    (hrem : ∀ i : Fin (m + 1), i ≠ 0 → C i 0 % a = 0) :
    ∃ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      IsUnit Q.det ∧
      (∀ i : Fin (m + 1), (Q * C) i 0 = if i = 0 then a else 0) ∧
      (∀ j : Fin (m + 1), (Q * C) 0 j = C 0 j) := by
  let q : Fin (m + 1) → ℤ := fun i => if i = 0 then 0 else -(C i 0 / a)
  let e0 : Fin (m + 1) → ℤ := Pi.single 0 1
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := vecMulVec q e0
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := 1 + A
  have hA2 : A * A = 0 := by
    have hdot : e0 ⬝ᵥ q = 0 := by
      rw [dotProduct, Finset.sum_eq_single 0]
      · simp [e0, q]
      · intro x _ hx
        simp [e0, hx]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    have h := Matrix.vecMulVec_mul_vecMulVec q e0 q e0
    rw [hdot] at h
    simpa using h
  have hQinv : Q * (1 - A) = 1 := by
    dsimp [Q]
    calc
      (1 + A) * (1 - A) = (1 + A) * 1 - (1 + A) * A := by rw [Matrix.mul_sub]
      _ = (1 + A) - (1 * A + A * A) := by rw [Matrix.mul_one, Matrix.add_mul]
      _ = (1 + A) - (A + 0) := by rw [hA2, Matrix.one_mul]
      _ = 1 := by abel
  have hQ : IsUnit Q.det := Matrix.isUnit_det_of_right_inverse hQinv
  have hmul : ∀ i j, (Q * C) i j = C i j + q i * C 0 j := by
    intro i j
    dsimp [Q, A]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul]
    rw [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMul_apply_eq_sum]
    simp [e0, Pi.single_apply]
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro i
    rw [hmul]
    by_cases hi : i = 0
    · subst hi
      simp [q, ha0]
    · simp only [hi, ↓reduceIte]
      have hq : q i = -(C i 0 / a) := by simp [q, hi]
      rw [hq, ha0]
      set q' : ℤ := C i 0 / a with hq'
      set r : ℤ := C i 0 % a with hr
      have hdiv : q' * a + r = C i 0 := by
        rw [hq']
        rw [hr]
        exact Int.ediv_mul_add_emod (C i 0) a
      have hr0 : r = 0 := by
        rw [hr]
        exact hrem i hi
      rw [hr0] at hdiv
      change C i 0 + (-q') * a = 0
      rw [← hdiv]
      ring
  · intro j
    rw [hmul]
    simp [q]

private lemma exists_col_reduction {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (a : ℤ) (_ha : a ≠ 0) (ha0 : C 0 0 = a)
    (hcol0 : ∀ i : Fin (m + 1), i ≠ 0 → C i 0 = 0)
    (hrem : ∀ j : Fin (m + 1), j ≠ 0 → C 0 j % a = 0) :
    ∃ V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      IsUnit V.det ∧
      (∀ i : Fin (m + 1), (C * V) i 0 = C i 0) ∧
      (∀ j : Fin (m + 1), j ≠ 0 → (C * V) 0 j = 0) ∧
      (∀ i : Fin (m + 1), i ≠ 0 → ∀ j : Fin (m + 1), j ≠ 0 → (C * V) i j = C i j) := by
  let w : Fin (m + 1) → ℤ := fun j => if j = 0 then 0 else -(C 0 j / a)
  let e0 : Fin (m + 1) → ℤ := Pi.single 0 1
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := vecMulVec e0 w
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := 1 + A
  have hA2 : A * A = 0 := by
    have hdot : w ⬝ᵥ e0 = 0 := by
      rw [dotProduct, Finset.sum_eq_single 0]
      · simp [w, e0]
      · intro x _ hx
        simp [e0, hx]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    have h := Matrix.vecMulVec_mul_vecMulVec e0 w e0 w
    rw [hdot] at h
    simpa using h
  have hVinv : V * (1 - A) = 1 := by
    dsimp [V]
    calc
      (1 + A) * (1 - A) = (1 + A) * 1 - (1 + A) * A := by rw [Matrix.mul_sub]
      _ = (1 + A) - (1 * A + A * A) := by rw [Matrix.mul_one, Matrix.add_mul]
      _ = (1 + A) - (A + 0) := by rw [hA2, Matrix.one_mul]
      _ = 1 := by abel
  have hV : IsUnit V.det := Matrix.isUnit_det_of_right_inverse hVinv
  have hmul : ∀ i j, (C * V) i j = C i j + C i 0 * w j := by
    intro i j
    dsimp [V, A]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec]
    rw [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mulVec_apply_eq_sum]
    simp [e0, Pi.single_apply]
  refine ⟨V, hV, ?_, ?_, ?_⟩
  · intro i
    rw [hmul]
    simp [w]
  · intro j hj
    rw [hmul, ha0]
    have hw : w j = -(C 0 j / a) := by simp [w, hj]
    rw [hw]
    set q' : ℤ := C 0 j / a with hq'
    set r : ℤ := C 0 j % a with hr
    have hdiv : q' * a + r = C 0 j := by
      rw [hq']
      rw [hr]
      exact Int.ediv_mul_add_emod (C 0 j) a
    have hr0 : r = 0 := by
      rw [hr]
      exact hrem j hj
    rw [hr0] at hdiv
    change C 0 j + a * (-q') = 0
    rw [← hdiv]
    ring
  · intro i hi j hj
    rw [hmul, hcol0 i hi]
    ring

private def finSuccEquiv (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n :=
  (finCongr (Nat.add_comm n 1)).trans finSumFinEquiv.symm

private lemma finSuccEquiv_zero (n : ℕ) : finSuccEquiv n 0 = Sum.inl 0 := by
  have h : finCongr (Nat.add_comm n 1) (0 : Fin (n + 1)) =
      finSumFinEquiv (Sum.inl (0 : Fin 1)) := by
    ext
    simp [finCongr_apply, finSumFinEquiv_apply_left]
  change finSumFinEquiv.symm (finCongr (Nat.add_comm n 1) 0) = Sum.inl 0
  rw [h]
  exact Equiv.symm_apply_apply finSumFinEquiv (Sum.inl (0 : Fin 1))

private lemma finSuccEquiv_succ (n : ℕ) (i : Fin n) :
    finSuccEquiv n i.succ = Sum.inr i := by
  have h : finCongr (Nat.add_comm n 1) i.succ =
      finSumFinEquiv (Sum.inr i) := by
    apply Fin.ext
    simp [finCongr_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
    exact Nat.add_comm i.val 1
  change finSumFinEquiv.symm (finCongr (Nat.add_comm n 1) i.succ) = Sum.inr i
  rw [h]
  exact Equiv.symm_apply_apply finSumFinEquiv (Sum.inr i)

private lemma finSuccEquiv_symm_inl (n : ℕ) :
    (finSuccEquiv n).symm (Sum.inl 0) = 0 := by
  rw [← finSuccEquiv_zero n, Equiv.symm_apply_apply]

private lemma finSuccEquiv_symm_inr (n : ℕ) (i : Fin n) :
    (finSuccEquiv n).symm (Sum.inr i) = i.succ := by
  rw [← finSuccEquiv_succ n i, Equiv.symm_apply_apply]

private def DiagForm (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (Q V : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (k : ℕ),
    k ≤ n ∧ IsUnit Q.det ∧ IsUnit V.det ∧
    Q * C * V = diagonal d ∧
    (∀ i : Fin n, d i ≠ 0 ↔ i.val < k)

private lemma diagForm_zero (n : ℕ) : DiagForm n 0 := by
  refine ⟨1, 1, 0, 0, Nat.zero_le n, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_one]
    exact isUnit_one
  · rw [Matrix.det_one]
    exact isUnit_one
  · ext i j
    simp
  · intro i
    simp

private lemma rank_intToRat_eq_of_diag {n k : ℕ} (hk : k ≤ n)
    {C : Matrix (Fin n) (Fin n) ℤ} {Q V : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hQ : IsUnit Q.det) (hV : IsUnit V.det)
    (hdiag : Q * C * V = diagonal d)
    (hd : ∀ i : Fin n, d i ≠ 0 ↔ i.val < k) :
    (intToRat C).rank = k := by
  have hrank : (intToRat C).rank = (intToRat (diagonal d)).rank := by
    rw [← hdiag]
    exact (intToRat_rank_eq_rank_mul hQ hV).symm
  rw [hrank, intToRat_diagonal, Matrix.rank_diagonal]
  have hsub : {i : Fin n // (d i : ℚ) ≠ 0} ≃ {i : Fin n // i.val < k} := by
    refine Equiv.subtypeEquivRight ?_
    intro i
    rw [Int.cast_ne_zero]
    exact hd i
  rw [Fintype.card_congr hsub]
  let f : {i : Fin n // i.val < k} → Fin k := fun x => ⟨x.1.val, x.2⟩
  let g : Fin k → {i : Fin n // i.val < k} := fun y =>
    ⟨⟨y.val, lt_of_lt_of_le y.2 hk⟩, y.2⟩
  let e : {i : Fin n // i.val < k} ≃ Fin k :=
    { toFun := f
      invFun := g
      left_inv := fun x => by
        apply Subtype.ext
        apply Fin.ext
        rfl
      right_inv := fun y => by
        apply Fin.ext
        rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma natAbs_emod_lt {a b : ℤ} (hb : b ≠ 0) :
    (a % b).natAbs < b.natAbs := by
  have hnn : 0 ≤ a % b := Int.emod_nonneg a hb
  have hlt : a % b < |b| := Int.emod_lt_abs a hb
  have h1 : ((a % b).natAbs : ℤ) < (b.natAbs : ℤ) := by
    rw [Int.natAbs_of_nonneg hnn, ← Int.abs_eq_natAbs]
    exact hlt
  exact_mod_cast h1

private lemma diagForm_succ (n : ℕ) (ihn : ∀ C : Matrix (Fin n) (Fin n) ℤ, DiagForm n C)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : DiagForm (n + 1) C := by
  classical
  by_cases hC : ∃ i j, C i j ≠ 0
  · obtain ⟨i0, j0, hne0⟩ := hC
    have aux : ∀ m : ℕ, ∀ C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
        (∃ i j, C i j ≠ 0 ∧ (C i j).natAbs ≤ m) → DiagForm (n + 1) C := by
      intro m
      induction m with
      | zero =>
          intro C' ⟨i, j, hne, hle⟩
          have h0 : (C' i j).natAbs = 0 := Nat.le_zero.mp hle
          exact absurd (Int.natAbs_eq_zero.mp h0) hne
      | succ m ihm =>
          intro C' ⟨i0', j0', hne0', hle0'⟩
          obtain ⟨Q1, V1, hQ1, hV1, hmove⟩ := exists_move_entry C' i0' j0'
          let C1 := Q1 * C' * V1
          let a := C1 0 0
          have ha : a ≠ 0 := by
            dsimp [a, C1]
            rw [hmove]
            exact hne0'
          have ha_abs : a.natAbs ≤ m + 1 := by
            dsimp [a, C1]
            rw [hmove]
            exact hle0'
          by_cases hrow : ∃ i : Fin (n + 1), i ≠ 0 ∧ C1 i 0 % a ≠ 0
          · obtain ⟨i, hi, hri⟩ := hrow
            let Qop := Matrix.transvection i 0 (-(C1 i 0 / a))
            let C2 := Qop * C1
            have hQop : IsUnit Qop.det := isUnit_det_transvection hi _
            have hC2entry : C2 i 0 = C1 i 0 % a := by
              dsimp [C2, Qop]
              rw [Matrix.transvection_mul_apply_same]
              set q' : ℤ := C1 i 0 / a with hq'
              set r : ℤ := C1 i 0 % a with hr
              have hdiv : q' * a + r = C1 i 0 := by
                rw [hq']
                rw [hr]
                exact Int.ediv_mul_add_emod (C1 i 0) a
              change C1 i 0 + (-q') * a = r
              calc
                C1 i 0 + (-q') * a = (q' * a + r) + (-q') * a := by rw [hdiv]
                _ = r := by ring
            have hsmall : (C1 i 0 % a).natAbs ≤ m := by
              have hlt := natAbs_emod_lt (a := C1 i 0) ha
              have hle : (C1 i 0 % a).natAbs < m + 1 :=
                lt_of_lt_of_le hlt ha_abs
              exact Nat.lt_succ_iff.mp hle
            have hC2_nz : C2 i 0 ≠ 0 := by
              rw [hC2entry]
              exact hri
            have hsmall2 : (C2 i 0).natAbs ≤ m := by
              rw [hC2entry]
              exact hsmall
            obtain ⟨Q2, V2, d, k, hk, hQ2, hV2, hdiag, hd⟩ :=
              ihm C2 ⟨i, 0, hC2_nz, hsmall2⟩
            refine ⟨Q2 * Qop * Q1, V1 * V2, d, k, hk, ?_, ?_, ?_, hd⟩
            · rw [Matrix.det_mul, Matrix.det_mul]
              exact IsUnit.mul (IsUnit.mul hQ2 hQop) hQ1
            · rw [Matrix.det_mul]
              exact IsUnit.mul hV1 hV2
            · dsimp [C2, C1] at hdiag ⊢
              calc
                (Q2 * Qop * Q1) * C' * (V1 * V2)
                    = Q2 * (Qop * (Q1 * C' * V1)) * V2 := by
                      simp only [Matrix.mul_assoc]
                _ = diagonal d := hdiag
          · have hcolrem : ∀ i : Fin (n + 1), i ≠ 0 → C1 i 0 % a = 0 := by
              intro i hi
              by_contra h
              exact hrow ⟨i, hi, h⟩
            obtain ⟨Qc, hQc, hQccol, hQcrow⟩ :=
              exists_row_reduction C1 a ha rfl hcolrem
            let C2 := Qc * C1
            have hC2col : ∀ i : Fin (n + 1), C2 i 0 = if i = 0 then a else 0 := hQccol
            have hC2row0 : ∀ j : Fin (n + 1), C2 0 j = C1 0 j := hQcrow
            by_cases hcol : ∃ j : Fin (n + 1), j ≠ 0 ∧ C2 0 j % a ≠ 0
            · obtain ⟨j, hj, hrj⟩ := hcol
              let Vop := Matrix.transvection 0 j (-(C2 0 j / a))
              let C3 := C2 * Vop
              have hVop : IsUnit Vop.det := isUnit_det_transvection (Ne.symm hj) _
              have hC3entry : C3 0 j = C2 0 j % a := by
                dsimp [C3, Vop]
                rw [Matrix.mul_transvection_apply_same]
                have hC200 : C2 0 0 = a := by simpa using hC2col 0
                rw [hC200]
                set q' : ℤ := C2 0 j / a with hq'
                set r : ℤ := C2 0 j % a with hr
                have hdiv : q' * a + r = C2 0 j := by
                  rw [hq']
                  rw [hr]
                  exact Int.ediv_mul_add_emod (C2 0 j) a
                change C2 0 j + (-q') * a = r
                calc
                  C2 0 j + (-q') * a = (q' * a + r) + (-q') * a := by rw [hdiv]
                  _ = r := by ring
              have hsmall : (C2 0 j % a).natAbs ≤ m := by
                have hlt := natAbs_emod_lt (a := C2 0 j) ha
                have hle : (C2 0 j % a).natAbs < m + 1 :=
                  lt_of_lt_of_le hlt ha_abs
                exact Nat.lt_succ_iff.mp hle
              have hC3_nz : C3 0 j ≠ 0 := by
                rw [hC3entry]
                exact hrj
              have hsmall3 : (C3 0 j).natAbs ≤ m := by
                rw [hC3entry]
                exact hsmall
              obtain ⟨Q3, V3, d, k, hk, hQ3, hV3, hdiag, hd⟩ :=
                ihm C3 ⟨0, j, hC3_nz, hsmall3⟩
              refine ⟨Q3 * Qc * Q1, V1 * Vop * V3, d, k, hk, ?_, ?_, ?_, hd⟩
              · rw [Matrix.det_mul, Matrix.det_mul]
                exact IsUnit.mul (IsUnit.mul hQ3 hQc) hQ1
              · rw [Matrix.det_mul, Matrix.det_mul]
                exact IsUnit.mul (IsUnit.mul hV1 hVop) hV3
              · dsimp [C3, C2, C1] at hdiag ⊢
                calc
                  (Q3 * Qc * Q1) * C' * (V1 * Vop * V3)
                      = Q3 * ((Qc * (Q1 * C' * V1)) * Vop) * V3 := by
                        simp only [Matrix.mul_assoc]
                  _ = diagonal d := hdiag
            · have hrowrem : ∀ j : Fin (n + 1), j ≠ 0 → C2 0 j % a = 0 := by
                intro j hj
                by_contra h
                exact hcol ⟨j, hj, h⟩
              have hC200 : C2 0 0 = a := by simpa using hC2col 0
              have hC2col0 : ∀ i : Fin (n + 1), i ≠ 0 → C2 i 0 = 0 := by
                intro i hi
                rw [hC2col i]
                simp [hi]
              obtain ⟨Vr, hVr, hVrcol, hVrrow, hVrtail⟩ :=
                exists_col_reduction C2 a ha hC200 hC2col0 hrowrem
              let Cb := C2 * Vr
              have hCb00 : Cb 0 0 = a := by
                dsimp [Cb]
                rw [hVrcol 0, hC200]
              have hCbcol : ∀ i : Fin (n + 1), i ≠ 0 → Cb i 0 = 0 := by
                intro i hi
                dsimp [Cb]
                rw [hVrcol i, hC2col0 i hi]
              have hCbrow : ∀ j : Fin (n + 1), j ≠ 0 → Cb 0 j = 0 := by
                intro j hj
                dsimp [Cb]
                exact hVrrow j hj
              have hCbtail : ∀ i j : Fin n, Cb i.succ j.succ = Cb i.succ j.succ :=
                fun _ _ => rfl
              let Ct : Matrix (Fin n) (Fin n) ℤ := Cb.submatrix Fin.succ Fin.succ
              obtain ⟨Qt, Vt, dt, kt, hkt, hQt, hVt, hdiag_t, hd_t⟩ := ihn Ct
              let e := finSuccEquiv n
              let Da : Matrix (Fin 1) (Fin 1) ℤ := diagonal (fun _ => a)
              let M0 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℤ :=
                fromBlocks Da 0 0 Ct
              have he_inl : e.symm (Sum.inl (0 : Fin 1)) = 0 := by
                dsimp [e]
                exact finSuccEquiv_symm_inl n
              have he_inr : ∀ i, e.symm (Sum.inr i) = i.succ := by
                intro i
                dsimp [e]
                exact finSuccEquiv_symm_inr n i
              have hCb_sub : Cb.submatrix e.symm e.symm = M0 := by
                ext x y
                rcases x with u | i
                · rcases y with v | j
                  · have hu : u = 0 := Subsingleton.elim u 0
                    have hv : v = 0 := Subsingleton.elim v 0
                    subst hu
                    subst hv
                    simp [Matrix.submatrix_apply, he_inl, M0, Da, Matrix.fromBlocks_apply₁₁, hCb00]
                  · have hu : u = 0 := Subsingleton.elim u 0
                    subst hu
                    simp [Matrix.submatrix_apply, he_inl, he_inr, M0, Matrix.fromBlocks_apply₁₂,
                      hCbrow j.succ j.succ_ne_zero]
                · rcases y with v | j
                  · have hv : v = 0 := Subsingleton.elim v 0
                    subst hv
                    simp [Matrix.submatrix_apply, he_inl, he_inr, M0, Matrix.fromBlocks_apply₂₁,
                      hCbcol i.succ i.succ_ne_zero]
                  · simp [Matrix.submatrix_apply, he_inr, M0, Matrix.fromBlocks_apply₂₂, Ct]
              have hCb_eq : Cb = M0.submatrix e e := by
                ext i j
                have h' := congrFun (congrFun hCb_sub (e i)) (e j)
                simpa [Matrix.submatrix_apply] using h'
              let QL : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℤ := fromBlocks 1 0 0 Qt
              let VR : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℤ := fromBlocks 1 0 0 Vt
              let Qt_big : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := QL.submatrix e e
              let Vt_big : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := VR.submatrix e e
              have hQt_big : IsUnit Qt_big.det := by
                have hdet1 : Qt_big.det = QL.det := by
                  dsimp [Qt_big]
                  exact Matrix.det_submatrix_equiv_self e QL
                rw [hdet1]
                dsimp [QL]
                rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
                exact hQt
              have hVt_big : IsUnit Vt_big.det := by
                have hdet1 : Vt_big.det = VR.det := by
                  dsimp [Vt_big]
                  exact Matrix.det_submatrix_equiv_self e VR
                rw [hdet1]
                dsimp [VR]
                rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
                exact hVt
              have hmul_sub : ∀ (A B : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℤ),
                  (A.submatrix e e) * (B.submatrix e e) = (A * B).submatrix e e := by
                intro A B
                exact (Matrix.submatrix_mul A B e e e (Equiv.bijective e)).symm
              have hprod_big : Qt_big * Cb * Vt_big =
                  (QL * M0 * VR).submatrix e e := by
                rw [hCb_eq]
                dsimp [Qt_big, Vt_big]
                rw [hmul_sub, hmul_sub]
              have hblocks : QL * M0 * VR = fromBlocks Da 0 0 (diagonal dt) := by
                dsimp [QL, M0, VR]
                rw [Matrix.fromBlocks_multiply]
                simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
                  add_zero, zero_add]
                rw [Matrix.fromBlocks_multiply]
                simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
                  add_zero, zero_add]
                rw [hdiag_t]
              have hdiag_big : Qt_big * Cb * Vt_big =
                  diagonal (fun i : Fin (n + 1) => (Sum.elim (fun _ : Fin 1 => a) dt) (e i)) := by
                rw [hprod_big, hblocks]
                have hdb : fromBlocks Da 0 0 (diagonal dt) =
                    diagonal (Sum.elim (fun _ : Fin 1 => a) dt) := by
                  dsimp [Da]
                  rw [Matrix.fromBlocks_diagonal]
                rw [hdb]
                exact Matrix.submatrix_diagonal_equiv _ e
              refine ⟨Qt_big * Qc * Q1, V1 * Vr * Vt_big,
                fun i => (Sum.elim (fun _ : Fin 1 => a) dt) (e i), 1 + kt,
                by rw [Nat.add_comm 1 kt]; exact Nat.add_le_add_right hkt 1,
                ?_, ?_, ?_, ?_⟩
              · rw [Matrix.det_mul, Matrix.det_mul]
                exact IsUnit.mul (IsUnit.mul hQt_big hQc) hQ1
              · rw [Matrix.det_mul, Matrix.det_mul]
                exact IsUnit.mul (IsUnit.mul hV1 hVr) hVt_big
              · dsimp [Cb, C2, C1] at hdiag_big ⊢
                calc
                  (Qt_big * Qc * Q1) * C' * (V1 * Vr * Vt_big)
                      = Qt_big * ((Qc * (Q1 * C' * V1)) * Vr) * Vt_big := by
                        simp only [Matrix.mul_assoc]
                  _ = diagonal (fun i : Fin (n + 1) =>
                        (Sum.elim (fun _ : Fin 1 => a) dt) (e i)) := hdiag_big
              · intro i
                refine Fin.cases ?_ ?_ i
                · simp [e, finSuccEquiv_zero, ha]
                · intro j
                  dsimp [e]
                  rw [finSuccEquiv_succ]
                  simp only [Sum.elim_inr]
                  change (dt j ≠ 0) ↔ j.val + 1 < 1 + kt
                  rw [hd_t j, Nat.add_comm 1 kt, Nat.add_lt_add_iff_right]
    obtain ⟨m, hm⟩ : ∃ m, (C i0 j0).natAbs ≤ m := ⟨(C i0 j0).natAbs, le_rfl⟩
    exact aux m C ⟨i0, j0, hne0, hm⟩
  · have hC0 : C = 0 := by
      ext i j
      by_contra h
      exact hC ⟨i, j, h⟩
    rw [hC0]
    exact diagForm_zero (n + 1)

theorem exists_gl_diag_of_int_matrix {s : ℕ} (C : Matrix (Fin s) (Fin s) ℤ) :
    ∃ (Q V : Matrix (Fin s) (Fin s) ℤ) (d : Fin s → ℤ),
      IsUnit Q.det ∧ IsUnit V.det ∧
      Q * C * V = diagonal d ∧
      ∀ i : Fin s, d i ≠ 0 ↔ i.val < (intToRat C).rank := by
  have hdiag : DiagForm s C := by
    induction s with
    | zero =>
        refine ⟨1, 1, fun i => Fin.elim0 i, 0, Nat.zero_le 0, ?_, ?_, ?_, ?_⟩
        · rw [Matrix.det_one]
          exact isUnit_one
        · rw [Matrix.det_one]
          exact isUnit_one
        · ext i
          exact Fin.elim0 i
        · intro i
          exact Fin.elim0 i
    | succ n ihn =>
        exact diagForm_succ n ihn C
  obtain ⟨Q, V, d, k, hk, hQ, hV, hdiag, hd⟩ := hdiag
  have hrank : (intToRat C).rank = k :=
    rank_intToRat_eq_of_diag hk hQ hV hdiag hd
  refine ⟨Q, V, d, hQ, hV, hdiag, ?_⟩
  intro i
  rw [hrank]
  exact hd i

/-! ## Determinant inequality for `S + i P` -/

private lemma exists_posDef_sqrt {r : ℕ} {P : Matrix (Fin r) (Fin r) ℝ} (hP : P.PosDef) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ, Rᵀ = R ∧ R * R = P ∧ IsUnit R.det := by
  have hPh : P.IsHermitian := hP.isHermitian
  let U : Matrix (Fin r) (Fin r) ℝ := hPh.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    have hmem := hPh.eigenvectorUnitary.2
    have h := Matrix.mem_unitaryGroup_iff.mp hmem
    dsimp [U]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hUt : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  let lam : Fin r → ℝ := hPh.eigenvalues
  have hlam : ∀ i, 0 < lam i := fun i => hP.eigenvalues_pos i
  let sq : Fin r → ℝ := fun i => Real.sqrt (lam i)
  have hsq : ∀ i, sq i * sq i = lam i := fun i =>
    Real.mul_self_sqrt (le_of_lt (hlam i))
  let D : Matrix (Fin r) (Fin r) ℝ := diagonal sq
  let R : Matrix (Fin r) (Fin r) ℝ := U * D * Uᵀ
  have hspec : P = U * diagonal lam * Uᵀ := by
    have h := hPh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa [U, lam, Function.comp_def, RCLike.ofReal] using h
  refine ⟨R, ?_, ?_, ?_⟩
  · have hDT : Dᵀ = D := by
      dsimp [D]
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, Matrix.transpose_apply, h, Ne.symm h]
    dsimp [R]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDT,
      ← Matrix.mul_assoc]
  · dsimp [R, D]
    have hD2 : diagonal sq * diagonal sq = diagonal lam := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact hsq i
    calc
      U * diagonal sq * Uᵀ * (U * diagonal sq * Uᵀ)
          = U * diagonal sq * (Uᵀ * U) * diagonal sq * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * diagonal sq * 1 * diagonal sq * Uᵀ := by rw [hUt]
      _ = U * (diagonal sq * diagonal sq) * Uᵀ := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * diagonal lam * Uᵀ := by rw [hD2]
      _ = P := hspec.symm
  · have hRR : R * R = P := by
      dsimp [R, D]
      have hD2 : diagonal sq * diagonal sq = diagonal lam := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        exact hsq i
      calc
        U * diagonal sq * Uᵀ * (U * diagonal sq * Uᵀ)
            = U * diagonal sq * (Uᵀ * U) * diagonal sq * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * diagonal sq * 1 * diagonal sq * Uᵀ := by rw [hUt]
        _ = U * (diagonal sq * diagonal sq) * Uᵀ := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * diagonal lam * Uᵀ := by rw [hD2]
        _ = P := hspec.symm
    have hdet2 : R.det * R.det = P.det := by
      rw [← Matrix.det_mul, hRR]
    have hne : R.det ≠ 0 := by
      intro h0
      have hz : P.det = 0 := by rw [← hdet2, h0, zero_mul]
      exact (ne_of_gt hP.det_pos) hz
    exact isUnit_iff_ne_zero.mpr hne

private lemma unitary_conj_add_I {r : ℕ} (U M : Matrix (Fin r) (Fin r) ℂ)
    (hU : U * Uᴴ = 1) :
    U * M * Uᴴ + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) =
      U * (M + Complex.I • 1) * Uᴴ := by
  have h1 : (1 : Matrix (Fin r) (Fin r) ℂ) = U * 1 * Uᴴ := by
    rw [Matrix.mul_one, hU]
  have hI : Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) =
      (U * (Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ))) * Uᴴ := by
    calc
      Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) =
          Complex.I • (U * 1 * Uᴴ) :=
        congrArg (fun X : Matrix (Fin r) (Fin r) ℂ => Complex.I • X) h1
      _ = (Complex.I • (U * 1)) * Uᴴ :=
        (smul_mul Complex.I (U * 1) Uᴴ).symm
      _ = (U * (Complex.I • 1)) * Uᴴ := by rw [Matrix.mul_smul]
  conv_lhs => rw [hI]
  calc
    U * M * Uᴴ + U * (Complex.I • 1) * Uᴴ
        = (U * M + U * (Complex.I • 1)) * Uᴴ := by rw [Matrix.add_mul]
    _ = U * (M + Complex.I • 1) * Uᴴ := by rw [← Matrix.mul_add]

private lemma spectral_realToComplex_symm {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsSymm) :
    ∃ (U : Matrix (Fin r) (Fin r) ℂ) (lam : Fin r → ℝ),
      U * Uᴴ = 1 ∧ realToComplex S = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
  let A : Matrix (Fin r) (Fin r) ℂ := realToComplex S
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp [A]
    rw [realToComplex_conjTranspose]
    rw [show Sᵀ = S from hS]
  let U : Matrix (Fin r) (Fin r) ℂ := hA.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := by
    have hmem := hA.eigenvectorUnitary.2
    have h := Matrix.mem_unitaryGroup_iff.mp hmem
    dsimp [U]
    rw [← Matrix.star_eq_conjTranspose]
    exact h
  let lam : Fin r → ℝ := hA.eigenvalues
  have hspec : A = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    have hcomp : (RCLike.ofReal ∘ hA.eigenvalues : Fin r → ℂ) =
        fun i => (lam i : ℂ) := by
      funext i
      simp [lam, RCLike.ofReal]
    rw [hcomp] at h
    exact h
  exact ⟨U, lam, hU, hspec⟩

private lemma one_le_norm_det_diagonal_add_I {r : ℕ} (lam : Fin r → ℝ) :
    (1 : ℝ) ≤ ‖(diagonal (fun i => (lam i : ℂ)) +
      Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)).det‖ := by
  have hdiag : diagonal (fun i => (lam i : ℂ)) +
      Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) =
      diagonal (fun i => (lam i : ℂ) + Complex.I) := by
    rw [smul_one_eq_diagonal, Matrix.diagonal_add]
  rw [hdiag, Matrix.det_diagonal, norm_prod]
  have hfac : ∀ i : Fin r, (1 : ℝ) ≤ ‖(lam i : ℂ) + Complex.I‖ := by
    intro i
    rw [← Complex.one_le_normSq_iff, Complex.normSq_apply]
    have hre : (((lam i : ℂ) + Complex.I).re) = lam i := by simp
    have him : (((lam i : ℂ) + Complex.I).im) = 1 := by simp
    rw [hre, him]
    nlinarith [sq_nonneg (lam i)]
  refine Finset.induction_on (Finset.univ : Finset (Fin r)) ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha]
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ‖(lam a : ℂ) + Complex.I‖ * ∏ x ∈ s, ‖(lam x : ℂ) + Complex.I‖ :=
        mul_le_mul (hfac a) ih zero_le_one (norm_nonneg _)

private lemma one_le_norm_det_realToComplex_symm_add_I {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsSymm) :
    (1 : ℝ) ≤ ‖(realToComplex S + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)).det‖ := by
  obtain ⟨U, lam, hU, hspec⟩ := spectral_realToComplex_symm S hS
  let D : Matrix (Fin r) (Fin r) ℂ := diagonal (fun i => (lam i : ℂ))
  have hfac := unitary_conj_add_I U D hU
  have hdet : (realToComplex S + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)).det =
      (D + Complex.I • 1).det := by
    rw [hspec, hfac]
    have hUU : U.det * Uᴴ.det = 1 := by
      rw [← Matrix.det_mul, hU, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul]
    calc
      U.det * (D + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)).det * Uᴴ.det
          = (D + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)).det * (U.det * Uᴴ.det) := by ring
      _ = (D + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)).det := by rw [hUU, mul_one]
  rw [hdet]
  simpa [D] using one_le_norm_det_diagonal_add_I lam

theorem det_posDef_le_norm_det_add_I {r : ℕ} (S P : Matrix (Fin r) (Fin r) ℝ)
    (hS : S.IsSymm) (hP : P.PosDef) :
    P.det ≤ ‖(realToComplex S + Complex.I • realToComplex P).det‖ := by
  obtain ⟨R, hRsymm, hRR, hRun⟩ := exists_posDef_sqrt hP
  let Rinv : Matrix (Fin r) (Fin r) ℝ := R⁻¹
  let S' : Matrix (Fin r) (Fin r) ℝ := Rinv * S * Rinv
  have hRinvT : Rinvᵀ = Rinv := by
    dsimp [Rinv]
    rw [Matrix.transpose_nonsing_inv, hRsymm]
  have hS'symm : S'.IsSymm := by
    rw [Matrix.IsSymm]
    dsimp [S']
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hS, hRinvT]
    simp only [Matrix.mul_assoc]
  have hmul_inv : R * Rinv = 1 := Matrix.mul_nonsing_inv R hRun
  have hinv_mul : Rinv * R = 1 := Matrix.nonsing_inv_mul R hRun
  have hS'_eq : realToComplex R * realToComplex S' * realToComplex R =
      realToComplex S := by
    rw [← realToComplex_mul, ← realToComplex_mul]
    congr 1
    dsimp [S', Rinv]
    calc
      R * (R⁻¹ * S * R⁻¹) * R
          = (R * R⁻¹) * S * (R⁻¹ * R) := by
            simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin r) (Fin r) ℝ) * S * 1 := by rw [hmul_inv, hinv_mul]
      _ = S := by simp
  have hI_eq : Complex.I • realToComplex P =
      realToComplex R * (Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)) * realToComplex R := by
    calc
      Complex.I • realToComplex P
          = Complex.I • (realToComplex R * realToComplex R) := by
            rw [← realToComplex_mul, hRR]
      _ = Complex.I • ((realToComplex R * 1) * realToComplex R) := by
            rw [Matrix.mul_one]
      _ = (Complex.I • (realToComplex R * 1)) * realToComplex R := by rw [smul_mul]
      _ = (realToComplex R * (Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ))) *
            realToComplex R := by rw [Matrix.mul_smul]
  have hfactor : realToComplex S + Complex.I • realToComplex P =
      realToComplex R * (realToComplex S' + Complex.I • 1) * realToComplex R := by
    rw [hI_eq, ← hS'_eq]
    calc
      realToComplex R * realToComplex S' * realToComplex R +
          realToComplex R * (Complex.I • 1) * realToComplex R
          = (realToComplex R * realToComplex S' +
              realToComplex R * (Complex.I • 1)) * realToComplex R := by
                rw [Matrix.add_mul]
      _ = realToComplex R * (realToComplex S' + Complex.I • 1) * realToComplex R := by
                rw [← Matrix.mul_add]
  have hnormR : ‖(realToComplex R).det‖ = ‖R.det‖ := by
    rw [realToComplex_det, Complex.norm_real]
  have hdet_norm : ‖(realToComplex S + Complex.I • realToComplex P).det‖ =
      P.det * ‖(realToComplex S' + Complex.I • 1).det‖ := by
    rw [hfactor, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, hnormR]
    have hRRdet : ‖R.det‖ * ‖R.det‖ = P.det := by
      rw [Real.norm_eq_abs, ← pow_two, sq_abs, pow_two, ← Matrix.det_mul, hRR]
    calc
      ‖R.det‖ * ‖(realToComplex S' + Complex.I • 1).det‖ * ‖R.det‖
          = ‖R.det‖ * ‖R.det‖ * ‖(realToComplex S' + Complex.I • 1).det‖ := by ring
      _ = P.det * ‖(realToComplex S' + Complex.I • 1).det‖ := by rw [hRRdet]
  have hmid := one_le_norm_det_realToComplex_symm_add_I S' hS'symm
  have hpos : 0 ≤ P.det := hP.det_pos.le
  have hle : P.det * 1 ≤ P.det * ‖(realToComplex S' + Complex.I • 1).det‖ :=
    mul_le_mul_of_nonneg_left hmid hpos
  rw [mul_one] at hle
  rw [hdet_norm]
  exact hle

/-! ## Symplectic block normal form -/

private lemma intToReal_mul {m k n : Type*} [Fintype k]
    (A : Matrix m k ℤ) (B : Matrix k n ℤ) :
    intToReal (A * B) = intToReal A * intToReal B := by
  simpa [intToReal] using Matrix.map_mul (f := Int.castRingHom ℝ) (L := A) (M := B)

private lemma intToReal_one {n : Type*} [DecidableEq n] :
    intToReal (1 : Matrix n n ℤ) = (1 : Matrix n n ℝ) := by
  ext i j
  simp [intToReal, Matrix.one_apply]

private lemma intToReal_zero {m n : Type*} :
    intToReal (0 : Matrix m n ℤ) = (0 : Matrix m n ℝ) := by
  ext i j
  simp [intToReal]

private lemma intToReal_transpose {m n : Type*} (M : Matrix m n ℤ) :
    intToReal Mᵀ = (intToReal M)ᵀ := by
  ext i j
  simp [intToReal, Matrix.transpose_apply]

private lemma intToReal_det {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) : (intToReal M).det = (M.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) M
  rw [RingHom.mapMatrix_apply] at h
  exact h.symm

private lemma intToReal_fromBlocks {l m n o : Type*}
    (A : Matrix n l ℤ) (B : Matrix n m ℤ) (C : Matrix o l ℤ) (D : Matrix o m ℤ) :
    intToReal (fromBlocks A B C D) =
      fromBlocks (intToReal A) (intToReal B) (intToReal C) (intToReal D) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [intToReal, Matrix.fromBlocks]

private lemma eq_zero_of_mul_transpose_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix n n ℤ) (D : Matrix m n ℤ)
    (hC : C.det ≠ 0) (h : C * Dᵀ = 0) : D = 0 := by
  have h' : Matrix.adjugate C * (C * Dᵀ) = 0 := by rw [h, Matrix.mul_zero]
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul] at h'
  have hsmul : C.det • Dᵀ = 0 := by
    rw [Matrix.smul_mul, Matrix.one_mul] at h'
    exact h'
  rcases smul_eq_zero.mp hsmul with hdet | hzero
  · exact absurd hdet hC
  · rw [← Matrix.transpose_zero, ← hzero, Matrix.transpose_transpose]

private lemma inv_mul_isSymm_of_mul_transpose_eq {n : Type*}
    [Fintype n] [DecidableEq n] (c d : Matrix n n ℝ)
    (hc : c.det ≠ 0) (hcd : c * dᵀ = d * cᵀ) :
    (c⁻¹ * d).IsSymm := by
  rw [Matrix.IsSymm]
  have hcu : IsUnit c.det := isUnit_iff_ne_zero.mpr hc
  have hcTu : IsUnit cᵀ.det := by simpa [Matrix.det_transpose] using hcu
  have hdT : dᵀ = c⁻¹ * d * cᵀ := by
    calc
      dᵀ = 1 * dᵀ := by rw [Matrix.one_mul]
      _ = (c⁻¹ * c) * dᵀ := by rw [Matrix.nonsing_inv_mul c hcu]
      _ = c⁻¹ * (c * dᵀ) := by rw [Matrix.mul_assoc]
      _ = c⁻¹ * (d * cᵀ) := by rw [hcd]
      _ = (c⁻¹ * d) * cᵀ := by rw [Matrix.mul_assoc]
  calc
    (c⁻¹ * d)ᵀ = dᵀ * (c⁻¹)ᵀ := by rw [Matrix.transpose_mul]
    _ = dᵀ * (cᵀ)⁻¹ := by rw [Matrix.transpose_nonsing_inv]
    _ = ((c⁻¹ * d) * cᵀ) * (cᵀ)⁻¹ := by rw [hdT]
    _ = (c⁻¹ * d) * (cᵀ * (cᵀ)⁻¹) := by rw [Matrix.mul_assoc]
    _ = (c⁻¹ * d) * 1 := by rw [Matrix.mul_nonsing_inv cᵀ hcTu]
    _ = c⁻¹ * d := by rw [Matrix.mul_one]

private lemma submatrix_mul_transpose {s r k : ℕ} (e : Fin r ⊕ Fin k ≃ Fin s)
    {R : Type*} [CommRing R] (M N : Matrix (Fin s) (Fin s) R) :
    (M * Nᵀ).submatrix e e = M.submatrix e e * (N.submatrix e e)ᵀ := by
  rw [Matrix.transpose_submatrix]
  exact (Matrix.submatrix_mul_equiv M Nᵀ e e e).symm

private lemma block_normal_form_of_diag {s r : ℕ} (hrlt : r < s) (_hr1 : 1 ≤ r)
    (A B C D Q₀ V : Matrix (Fin s) (Fin s) ℤ) (d : Fin s → ℤ)
    (hΓ : IsSymplectic (fromBlocks A B C D))
    (hQ₀ : IsUnit Q₀.det) (hV : IsUnit V.det)
    (hdiag : Q₀ * C * V = diagonal d)
    (hd : ∀ i : Fin s, d i ≠ 0 ↔ i.val < r) :
    ∃ (Q W : Matrix (Fin s) (Fin s) ℤ) (C₁₁ D₁₁ : Matrix (Fin r) (Fin r) ℤ)
      (D₁₂ : Matrix (Fin r) (Fin (s - r)) ℤ),
      IsUnit Q.det ∧ IsUnit W.det ∧
      let e : Fin r ⊕ Fin (s - r) ≃ Fin s :=
        (finSumFinEquiv (m := r) (n := s - r)).trans
          (finCongr (Nat.add_sub_cancel' (le_of_lt hrlt)))
      let W_invT := (W⁻¹)ᵀ
      (Q * C * W_invT).submatrix e e = fromBlocks C₁₁ 0 0 0 ∧
      (Q * D * W).submatrix e e = fromBlocks D₁₁ D₁₂ 0 1 ∧
      C₁₁.det ≠ 0 ∧
      ((intToReal C₁₁)⁻¹ * intToReal D₁₁).IsSymm := by
  classical
  let e : Fin r ⊕ Fin (s - r) ≃ Fin s :=
    (finSumFinEquiv (m := r) (n := s - r)).trans
      (finCongr (Nat.add_sub_cancel' (le_of_lt hrlt)))
  have he_inl_val : ∀ i : Fin r, (e (Sum.inl i)).val = i.val := by
    intro i
    simp [e, finSumFinEquiv_apply_left, finCongr_apply]
  have he_inr_val : ∀ j : Fin (s - r), (e (Sum.inr j)).val = r + j.val := by
    intro j
    simp [e, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_natAdd]
  let W₀ : Matrix (Fin s) (Fin s) ℤ := (V⁻¹)ᵀ
  have hVinv_unit : IsUnit (V⁻¹).det :=
    IsUnit.of_mul_eq_one V.det (Matrix.det_nonsing_inv_mul_det V hV)
  have hW₀ : IsUnit W₀.det := by
    change IsUnit (((V⁻¹)ᵀ).det)
    rw [Matrix.det_transpose]
    exact hVinv_unit
  have hWinv : W₀⁻¹ᵀ = V := by
    change (((V⁻¹)ᵀ)⁻¹)ᵀ = V
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
    exact Matrix.nonsing_inv_nonsing_inv V hV
  let Q' : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℤ :=
    fromBlocks (Q₀⁻¹)ᵀ 0 0 Q₀
  let W' : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℤ :=
    fromBlocks (W₀⁻¹)ᵀ 0 0 W₀
  have hQ' : IsSymplectic Q' := by
    dsimp [Q']
    apply isSymplectic_blockDiag_invTranspose
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv Q₀ hQ₀, Matrix.transpose_one]
  have hW' : IsSymplectic W' := by
    dsimp [W']
    apply isSymplectic_blockDiag_invTranspose
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv W₀ hW₀, Matrix.transpose_one]
  have hΓ'mem : IsSymplectic (Q' * fromBlocks A B C D * W') :=
    isSymplectic_mul (isSymplectic_mul hQ' hΓ) hW'
  let A' : Matrix (Fin s) (Fin s) ℤ := (Q₀⁻¹)ᵀ * A * (W₀⁻¹)ᵀ
  let B' : Matrix (Fin s) (Fin s) ℤ := (Q₀⁻¹)ᵀ * B * W₀
  let C' : Matrix (Fin s) (Fin s) ℤ := Q₀ * C * (W₀⁻¹)ᵀ
  let D' : Matrix (Fin s) (Fin s) ℤ := Q₀ * D * W₀
  have hΓ'_eq : Q' * fromBlocks A B C D * W' = fromBlocks A' B' C' D' := by
    dsimp [Q', W', A', B', C', D']
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [zero_mul, mul_zero, zero_add, add_zero, Matrix.mul_assoc]
  have hΓ' : IsSymplectic (fromBlocks A' B' C' D') := by
    rw [← hΓ'_eq]
    exact hΓ'mem
  have hcond := (isSymplectic_fromBlocks_row_iff A' B' C' D').mp hΓ'
  have hCD : C' * D'ᵀ = D' * C'ᵀ := hcond.2.1
  have hAD : A' * D'ᵀ - B' * C'ᵀ = 1 := hcond.2.2
  have hC'diag : C' = diagonal d := by
    dsimp [C']
    rw [hWinv, hdiag]
  let C₁₁ : Matrix (Fin r) (Fin r) ℤ := diagonal (fun i : Fin r => d (e (Sum.inl i)))
  have hCblk : (diagonal d).submatrix e e = fromBlocks C₁₁ 0 0 0 := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · by_cases h : i = j
      · subst h
        simp [Matrix.submatrix_apply, C₁₁,
          Matrix.fromBlocks_apply₁₁]
      · have hne : e (Sum.inl i) ≠ e (Sum.inl j) := fun hh =>
          h (Sum.inl.inj (e.injective hh))
        simp [Matrix.submatrix_apply, C₁₁,
          Matrix.fromBlocks_apply₁₁, h, hne]
    · have hne : e (Sum.inl i) ≠ e (Sum.inr j) := fun hh =>
        Sum.inl_ne_inr (e.injective hh)
      simp [Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₂, hne]
    · have hne : e (Sum.inr i) ≠ e (Sum.inl j) := fun hh =>
        Sum.inr_ne_inl (e.injective hh)
      simp [Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₁, hne]
    · have hd0 : d (e (Sum.inr j)) = 0 := by
        by_contra hne
        have hlt := (hd (e (Sum.inr j))).mp hne
        rw [he_inr_val] at hlt
        omega
      by_cases h : i = j
      · subst h
        simp [Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₂, hd0]
      · have hne : e (Sum.inr i) ≠ e (Sum.inr j) := fun hh =>
          h (Sum.inr.inj (e.injective hh))
        simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, hne]
  have hC11det : C₁₁.det ≠ 0 := by
    dsimp [C₁₁]
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i _
    exact (hd (e (Sum.inl i))).mpr (by rw [he_inl_val]; exact i.isLt)
  let Dblk : Matrix (Fin r ⊕ Fin (s - r)) (Fin r ⊕ Fin (s - r)) ℤ :=
    (Q₀ * D * W₀).submatrix e e
  let D₁₁' : Matrix (Fin r) (Fin r) ℤ := Dblk.toBlocks₁₁
  let D₁₂' : Matrix (Fin r) (Fin (s - r)) ℤ := Dblk.toBlocks₁₂
  let D₂₁' : Matrix (Fin (s - r)) (Fin r) ℤ := Dblk.toBlocks₂₁
  let D₂₂' : Matrix (Fin (s - r)) (Fin (s - r)) ℤ := Dblk.toBlocks₂₂
  have hDblk : Dblk = fromBlocks D₁₁' D₁₂' D₂₁' D₂₂' :=
    (Matrix.fromBlocks_toBlocks Dblk).symm
  have hCD_sub : C₁₁ * D₂₁'ᵀ = 0 ∧ C₁₁ * D₁₁'ᵀ = D₁₁' * C₁₁ᵀ := by
    have h := congrArg (fun M => M.submatrix e e) hCD
    rw [submatrix_mul_transpose e C' D', submatrix_mul_transpose e D' C'] at h
    have hC'sub : C'.submatrix e e = fromBlocks C₁₁ 0 0 0 := by
      rw [hC'diag]; exact hCblk
    have hD'sub : D'.submatrix e e = Dblk := rfl
    rw [hC'sub, hD'sub, hDblk] at h
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      add_zero] at h
    have hinj := Matrix.fromBlocks_inj.mp h
    exact ⟨hinj.2.1, hinj.1⟩
  have hC11D21 : C₁₁ * D₂₁'ᵀ = 0 := hCD_sub.1
  have hC11D11 : C₁₁ * D₁₁'ᵀ = D₁₁' * C₁₁ᵀ := hCD_sub.2
  have hD21' : D₂₁' = 0 :=
    eq_zero_of_mul_transpose_eq_zero C₁₁ D₂₁' hC11det hC11D21
  have hC11D11_real : intToReal C₁₁ * (intToReal D₁₁')ᵀ =
      intToReal D₁₁' * (intToReal C₁₁)ᵀ := by
    have h := congrArg intToReal hC11D11
    rwa [intToReal_mul, intToReal_mul, intToReal_transpose, intToReal_transpose] at h
  have hC11Rdet : (intToReal C₁₁).det ≠ 0 := by
    rw [intToReal_det]
    exact Int.cast_ne_zero.mpr hC11det
  have hsymm : ((intToReal C₁₁)⁻¹ * intToReal D₁₁').IsSymm :=
    inv_mul_isSymm_of_mul_transpose_eq _ _ hC11Rdet hC11D11_real
  let Ablk : Matrix (Fin r ⊕ Fin (s - r)) (Fin r ⊕ Fin (s - r)) ℤ :=
    A'.submatrix e e
  let Bblk : Matrix (Fin r ⊕ Fin (s - r)) (Fin r ⊕ Fin (s - r)) ℤ :=
    B'.submatrix e e
  let A₁₁ : Matrix (Fin r) (Fin r) ℤ := Ablk.toBlocks₁₁
  let A₁₂ : Matrix (Fin r) (Fin (s - r)) ℤ := Ablk.toBlocks₁₂
  let A₂₁ : Matrix (Fin (s - r)) (Fin r) ℤ := Ablk.toBlocks₂₁
  let A₂₂ : Matrix (Fin (s - r)) (Fin (s - r)) ℤ := Ablk.toBlocks₂₂
  let B₁₁ : Matrix (Fin r) (Fin r) ℤ := Bblk.toBlocks₁₁
  let B₁₂ : Matrix (Fin r) (Fin (s - r)) ℤ := Bblk.toBlocks₁₂
  let B₂₁ : Matrix (Fin (s - r)) (Fin r) ℤ := Bblk.toBlocks₂₁
  let B₂₂ : Matrix (Fin (s - r)) (Fin (s - r)) ℤ := Bblk.toBlocks₂₂
  have hAblk : A'.submatrix e e = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    dsimp [A₁₁, A₁₂, A₂₁, A₂₂, Ablk]
    exact (Matrix.fromBlocks_toBlocks (A'.submatrix e e)).symm
  have hBblk : B'.submatrix e e = fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    dsimp [B₁₁, B₁₂, B₂₁, B₂₂, Bblk]
    exact (Matrix.fromBlocks_toBlocks (B'.submatrix e e)).symm
  have hA22D22 : A₂₂ * D₂₂'ᵀ = 1 := by
    have h := congrArg (fun M => M.submatrix e e) hAD
    simp only [Matrix.submatrix_sub, Pi.sub_apply, Matrix.submatrix_one_equiv e,
      submatrix_mul_transpose e A' D', submatrix_mul_transpose e B' C'] at h
    have hC'sub : C'.submatrix e e = fromBlocks C₁₁ 0 0 0 := by
      rw [hC'diag]; exact hCblk
    have hD'sub : D'.submatrix e e = Dblk := rfl
    rw [hC'sub, hD'sub, hAblk, hBblk, hDblk, hD21'] at h
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, zero_add, add_zero] at h
    rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add,
      ← Matrix.fromBlocks_one] at h
    have hinj := Matrix.fromBlocks_inj.mp h
    simpa using hinj.2.2.2
  have hD22_det : A₂₂.det * D₂₂'.det = 1 := by
    have h := congrArg Matrix.det hA22D22
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  have hD22_unit : IsUnit D₂₂'.det :=
    IsUnit.of_mul_eq_one_right A₂₂.det hD22_det
  have hD22inv_unit : IsUnit (D₂₂'⁻¹).det := by
    have hdet : D₂₂'.det * (D₂₂'⁻¹).det = 1 := by
      rw [mul_comm]
      exact Matrix.det_nonsing_inv_mul_det D₂₂' hD22_unit
    exact IsUnit.of_mul_eq_one_right D₂₂'.det hdet
  let Sblk : Matrix (Fin r ⊕ Fin (s - r)) (Fin r ⊕ Fin (s - r)) ℤ :=
    fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 0 (D₂₂'⁻¹)
  have hSblk_unit : IsUnit Sblk.det := by
    dsimp [Sblk]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact hD22inv_unit
  let S : Matrix (Fin s) (Fin s) ℤ := Sblk.submatrix e.symm e.symm
  have hS_block : S.submatrix e e = Sblk := by
    dsimp [S]
    rw [Matrix.submatrix_submatrix]
    simp
  have hS_unit : IsUnit S.det := by
    dsimp [S]
    rw [Matrix.det_submatrix_equiv_self]
    exact hSblk_unit
  let Q : Matrix (Fin s) (Fin s) ℤ := S * Q₀
  have hQ : IsUnit Q.det := by
    rw [show Q.det = S.det * Q₀.det by rw [Matrix.det_mul]]
    exact hS_unit.mul hQ₀
  have hSX_mul : ∀ X : Matrix (Fin s) (Fin s) ℤ,
      (S * X).submatrix e e = Sblk * X.submatrix e e := by
    intro X
    rw [← Matrix.submatrix_mul_equiv S X e e e, hS_block]
  have hCfinal : (Q * C * (W₀⁻¹)ᵀ).submatrix e e = fromBlocks C₁₁ 0 0 0 := by
    have hmult : Q * C * (W₀⁻¹)ᵀ = S * (Q₀ * C * V) := by
      dsimp [Q]
      rw [hWinv]
      simp only [Matrix.mul_assoc]
    rw [hmult, hSX_mul]
    have hCsub : (Q₀ * C * V).submatrix e e = fromBlocks C₁₁ 0 0 0 := by
      rw [hdiag]
      exact hCblk
    rw [hCsub]
    dsimp [Sblk]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hDfinal : (Q * D * W₀).submatrix e e = fromBlocks D₁₁' D₁₂' 0 1 := by
    have hmult : Q * D * W₀ = S * (Q₀ * D * W₀) := by
      dsimp [Q]
      simp only [Matrix.mul_assoc]
    rw [hmult, hSX_mul]
    have hDsub : (Q₀ * D * W₀).submatrix e e = Dblk := rfl
    rw [hDsub]
    have hDblk' : Dblk = fromBlocks D₁₁' D₁₂' 0 D₂₂' := by
      rw [hDblk, hD21']
    rw [hDblk']
    dsimp [Sblk]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul D₂₂' hD22_unit]
  refine ⟨Q, W₀, C₁₁, D₁₁', D₁₂', hQ, hW₀, ?_⟩
  dsimp only
  exact ⟨hCfinal, hDfinal, hC11det, hsymm⟩

/-- Symplectic block normal form for `Sp_{2s}(ℤ)`. -/
theorem symplectic_block_normal_form {s : ℕ} (hs : 1 ≤ s)
    (A B C D : Matrix (Fin s) (Fin s) ℤ)
    (hΓ : IsSymplectic (fromBlocks A B C D)) :
    let r := (intToRat C).rank
    r ≤ s ∧
    (r = 0 → C = 0 ∧ IsUnit D.det) ∧
    (∀ (_hr1 : 1 ≤ r) (hrlt : r < s),
      ∃ (Q W : Matrix (Fin s) (Fin s) ℤ) (C₁₁ D₁₁ : Matrix (Fin r) (Fin r) ℤ)
        (D₁₂ : Matrix (Fin r) (Fin (s - r)) ℤ),
        IsUnit Q.det ∧ IsUnit W.det ∧
        let e : Fin r ⊕ Fin (s - r) ≃ Fin s :=
          (finSumFinEquiv (m := r) (n := s - r)).trans
            (finCongr (Nat.add_sub_cancel' (le_of_lt hrlt)))
        let W_invT := (W⁻¹)ᵀ
        (Q * C * W_invT).submatrix e e = fromBlocks C₁₁ 0 0 0 ∧
        (Q * D * W).submatrix e e = fromBlocks D₁₁ D₁₂ 0 1 ∧
        C₁₁.det ≠ 0 ∧
        ((intToReal C₁₁)⁻¹ * intToReal D₁₁).IsSymm) ∧
    (r = s → C.det ≠ 0 ∧ ((intToReal C)⁻¹ * intToReal D).IsSymm) := by
  have _ := hs
  dsimp only
  have hblocks := (isSymplectic_fromBlocks_row_iff A B C D).mp hΓ
  obtain ⟨Q₀, V, d, hQ₀, hV, hdiag, hd⟩ := exists_gl_diag_of_int_matrix C
  have hr_le_s : (intToRat C).rank ≤ s := by
    have hrank_eq : (intToRat C).rank = (intToRat (diagonal d)).rank := by
      rw [← hdiag]
      exact (intToRat_rank_eq_rank_mul hQ₀ hV).symm
    rw [hrank_eq, intToRat_diagonal, Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin s // (d i : ℚ) ≠ 0} =
        Fintype.card {i : Fin s // i.val < (intToRat C).rank} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
      intro i
      rw [Int.cast_ne_zero]
      exact hd i
    rw [hcard]
    simpa using Fintype.card_subtype_le (fun i : Fin s => i.val < (intToRat C).rank)
  refine ⟨hr_le_s, ?_, ?_, ?_⟩
  · intro hr0
    have hd0 : ∀ i : Fin s, d i = 0 := by
      intro i
      by_contra h
      have hlt := (hd i).mp h
      rw [hr0] at hlt
      exact Nat.not_lt_zero _ hlt
    have hdiag0 : diagonal d = 0 := by
      ext i j
      simp [Matrix.diagonal_apply, hd0 i]
    have hC0 : C = 0 := by
      calc
        C = 1 * C * 1 := by simp
        _ = (Q₀⁻¹ * Q₀) * C * (V * V⁻¹) := by
          rw [Matrix.nonsing_inv_mul Q₀ hQ₀, Matrix.mul_nonsing_inv V hV]
        _ = Q₀⁻¹ * (Q₀ * C * V) * V⁻¹ := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hdiag, hdiag0]; simp
    refine ⟨hC0, ?_⟩
    have hAD : A * Dᵀ = 1 := by
      have h := hblocks.2.2
      rw [hC0] at h
      simpa using h
    have hdet : A.det * D.det = 1 := by
      have h := congrArg Matrix.det hAD
      simpa [Matrix.det_mul, Matrix.det_transpose] using h
    exact IsUnit.of_mul_eq_one_right A.det hdet
  · intro hr1 hrlt
    exact block_normal_form_of_diag hrlt hr1 A B C D Q₀ V d hΓ hQ₀ hV hdiag hd
  · intro hrs
    have hdne : ∀ i : Fin s, d i ≠ 0 := by
      intro i
      exact (hd i).mpr (by rw [hrs]; exact i.isLt)
    have hCdet : C.det ≠ 0 := by
      have hdet_eq : Q₀.det * C.det * V.det = (diagonal d).det := by
        rw [← Matrix.det_mul, ← Matrix.det_mul, hdiag]
      have hdprod : (diagonal d).det ≠ 0 := by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdne i)
      intro hC0
      apply hdprod
      rw [← hdet_eq, hC0]
      ring
    refine ⟨hCdet, ?_⟩
    have hCDR : intToReal C * (intToReal D)ᵀ = intToReal D * (intToReal C)ᵀ := by
      have h := congrArg intToReal hblocks.2.1
      rwa [intToReal_mul, intToReal_mul, intToReal_transpose, intToReal_transpose] at h
    have hCRdet : (intToReal C).det ≠ 0 := by
      rw [intToReal_det]
      exact Int.cast_ne_zero.mpr hCdet
    exact inv_mul_isSymm_of_mul_transpose_eq _ _ hCRdet hCDR

/-! ## Determinant bounds for unimodular minors -/

private lemma spectral_real_hermitian {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsHermitian) :
    ∃ U : Matrix (Fin r) (Fin r) ℝ,
      U * Uᵀ = 1 ∧ S = U * diagonal hS.eigenvalues * Uᵀ := by
  let U : Matrix (Fin r) (Fin r) ℝ := hS.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    have hmem := hS.eigenvectorUnitary.2
    have h := Matrix.mem_unitaryGroup_iff.mp hmem
    dsimp [U]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hspec : S = U * diagonal hS.eigenvalues * Uᵀ := by
    have h := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa [U, Function.comp_def, RCLike.ofReal] using h
  exact ⟨U, hU, hspec⟩

private lemma det_one_add_posSemidef_ge_one {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosSemidef) : (1 : ℝ) ≤ (1 + S).det := by
  have hSh : S.IsHermitian := hS.isHermitian
  obtain ⟨U, hU, hspec⟩ := spectral_real_hermitian S hSh
  let lam : Fin r → ℝ := hSh.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := fun i => hS.eigenvalues_nonneg i
  have hd1 : (1 : Matrix (Fin r) (Fin r) ℝ) =
      diagonal (fun _ : Fin r => (1 : ℝ)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hfactor : (1 : Matrix (Fin r) (Fin r) ℝ) + S =
      U * diagonal (fun i => 1 + lam i) * Uᵀ := by
    have h1eq : (1 : Matrix (Fin r) (Fin r) ℝ) = U * 1 * Uᵀ := by
      rw [Matrix.mul_one, hU]
    rw [hspec, h1eq]
    calc
      U * 1 * Uᵀ + U * diagonal lam * Uᵀ
          = (U * 1 + U * diagonal lam) * Uᵀ := by rw [Matrix.add_mul]
      _ = U * (1 + diagonal lam) * Uᵀ := by rw [← Matrix.mul_add]
      _ = U * (diagonal (fun _ : Fin r => (1 : ℝ)) + diagonal lam) * Uᵀ := by rw [hd1]
      _ = U * diagonal (fun i => 1 + lam i) * Uᵀ := by rw [Matrix.diagonal_add]
  have hdet : ((1 : Matrix (Fin r) (Fin r) ℝ) + S).det =
      ∏ i, (1 + lam i) := by
    rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hUU : U.det * Uᵀ.det = 1 := by
      rw [← Matrix.det_mul, hU, Matrix.det_one]
    calc
      U.det * (∏ i, (1 + lam i)) * Uᵀ.det
          = (∏ i, (1 + lam i)) * (U.det * Uᵀ.det) := by ring
      _ = ∏ i, (1 + lam i) := by rw [hUU, mul_one]
  rw [hdet]
  refine Finset.induction_on (Finset.univ : Finset (Fin r)) ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ 1 + lam a := by linarith [hlam a]
    have h := mul_le_mul ha1 ih (zero_le_one : (0 : ℝ) ≤ 1)
      (by linarith [hlam a])
    simpa using h

private lemma det_le_det_add_of_posDef_posSemidef {r : ℕ}
    {Q R : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosDef) (hR : R.PosSemidef) :
    Q.det ≤ (Q + R).det := by
  obtain ⟨T, hTsymm, hTT, hTunit⟩ := exists_posDef_sqrt hQ
  let Tinv : Matrix (Fin r) (Fin r) ℝ := T⁻¹
  have hTinvT : Tinvᵀ = Tinv := by
    dsimp [Tinv]
    rw [Matrix.transpose_nonsing_inv, hTsymm]
  have hTmul : T * Tinv = 1 := Matrix.mul_nonsing_inv T hTunit
  have hTinvMul : Tinv * T = 1 := Matrix.nonsing_inv_mul T hTunit
  let S : Matrix (Fin r) (Fin r) ℝ := Tinv * R * Tinv
  have hSpsd : S.PosSemidef := by
    have hc : (Tinvᴴ * R * Tinv).PosSemidef :=
      Matrix.PosSemidef.conjTranspose_mul_mul_same hR Tinv
    simpa [S, hTinvT, Matrix.conjTranspose_eq_transpose_of_trivial] using hc
  have hTS : T * S * T = R := by
    dsimp [S]
    calc
      T * (Tinv * R * Tinv) * T
          = (T * Tinv) * R * (Tinv * T) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * R * 1 := by rw [hTmul, hTinvMul]
      _ = R := by simp
  have hfactor : Q + R = T * (1 + S) * T := by
    calc
      Q + R = T * T + T * S * T := by rw [hTT, ← hTS]
      _ = (T * 1 + T * S) * T := by
            rw [Matrix.mul_one, Matrix.add_mul]
      _ = T * (1 + S) * T := by rw [← Matrix.mul_add]
  have hdetfactor : (Q + R).det = Q.det * (1 + S).det := by
    rw [hfactor, Matrix.det_mul, Matrix.det_mul]
    calc
      T.det * (1 + S).det * T.det
          = (T.det * T.det) * (1 + S).det := by ring
      _ = (T * T).det * (1 + S).det := by rw [Matrix.det_mul]
      _ = Q.det * (1 + S).det := by rw [hTT]
  have hge : 1 ≤ (1 + S).det := det_one_add_posSemidef_ge_one hSpsd
  have hpos : 0 ≤ Q.det := hQ.det_pos.le
  calc
    Q.det = Q.det * 1 := by ring
    _ ≤ Q.det * (1 + S).det := mul_le_mul_of_nonneg_left hge hpos
    _ = (Q + R).det := hdetfactor.symm

private lemma det_submatrix_le_det_mul_transpose_diag {s r : ℕ}
    (M : Matrix (Fin s) (Fin r) ℝ) (y : Fin s → ℝ) (hy : ∀ i, 0 < y i)
    (I : Fin r ↪o Fin s) (hI : (M.submatrix I id).det ≠ 0) :
    (((M.submatrix I id)ᵀ * diagonal (fun a => y (I a)) * M.submatrix I id).det) ≤
      (Mᵀ * diagonal y * M).det := by
  classical
  let A : Matrix (Fin r) (Fin r) ℝ := M.submatrix I id
  let S : Finset (Fin s) := Finset.univ.image I
  let Q : Matrix (Fin r) (Fin r) ℝ := Aᵀ * diagonal (fun a => y (I a)) * A
  let Rmat : Matrix (Fin r) (Fin r) ℝ :=
    ∑ k ∈ Finset.univ \ S, y k • vecMulVec (M k) (M k)
  have hQpos : Q.PosDef := by
    have hDpos : (diagonal (fun a => y (I a))).PosDef :=
      Matrix.PosDef.diagonal (fun a => hy (I a))
    have h := hDpos.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_det_ne_zero (M := A) hI)
    simpa [Q, A, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hRpsd : Rmat.PosSemidef := by
    dsimp [Rmat]
    refine Matrix.posSemidef_sum _ ?_
    intro k _
    have hvec : (vecMulVec (M k) (M k)).PosSemidef := by
      simpa [Pi.star_apply] using Matrix.posSemidef_vecMulVec_self_star (M k)
    exact hvec.smul (le_of_lt (hy k))
  have hMrep : Mᵀ * diagonal y * M =
      ∑ k : Fin s, y k • vecMulVec (M k) (M k) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, mul_left_comm, mul_comm]
  have hQrep : Q = ∑ k ∈ S, y k • vecMulVec (M k) (M k) := by
    dsimp [Q, A, S]
    rw [Finset.sum_image (fun a _ b _ h => I.injective h)]
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.submatrix_apply,
      mul_left_comm, mul_comm]
  have hsum : Mᵀ * diagonal y * M = Q + Rmat := by
    rw [hMrep, hQrep]
    dsimp [Rmat]
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ S)).symm
  have h := det_le_det_add_of_posDef_posSemidef hQpos hRpsd
  rwa [← hsum] at h

private lemma injective_update_of_not_mem {r s : ℕ} {f : Fin r → Fin s}
    (hf : Function.Injective f) {a : Fin r} {k : Fin s}
    (hk : ∀ b, f b ≠ k) :
    Function.Injective (Function.update f a k) := by
  intro x y hxy
  by_cases hx : x = a <;> by_cases hy : y = a
  · rw [hx, hy]
  · rw [hx] at hxy
    have h1 : Function.update f a k a = k := by simp
    have h2 : Function.update f a k y = f y := by simp [Function.update, hy]
    rw [h1, h2] at hxy
    exact absurd hxy.symm (hk y)
  · rw [hy] at hxy
    have h1 : Function.update f a k x = f x := by simp [Function.update, hx]
    have h2 : Function.update f a k a = k := by simp
    rw [h1, h2] at hxy
    exact absurd hxy (hk x)
  · have h1 : Function.update f a k x = f x := by simp [Function.update, hx]
    have h2 : Function.update f a k y = f y := by simp [Function.update, hy]
    rw [h1, h2] at hxy
    exact hf hxy

private lemma exists_good_f {s r : ℕ}
    (R : Matrix (Fin s) (Fin r) ℝ)
    (hW : ∃ f : Fin r → Fin s, Function.Injective f ∧ (R.submatrix f id).det ≠ 0) :
    ∃ (f : Fin r → Fin s) (_hf : Function.Injective f),
      (R.submatrix f id).det ≠ 0 ∧
      ∀ (k : Fin s), k ∉ Finset.univ.image f →
        ∀ a : Fin r, f a < k →
          ((fun j => R k j) ᵥ* (R.submatrix f id)⁻¹) a = 0 := by
  classical
  let Good : Finset (Fin s) → Prop := fun T =>
    ∃ f : Fin r → Fin s, Function.Injective f ∧
      Finset.univ.image f = T ∧ (R.submatrix f id).det ≠ 0
  let G : Finset (Finset (Fin s)) := Finset.univ.filter Good
  have hGne : G.Nonempty := by
    obtain ⟨f, hf, hdet⟩ := hW
    refine ⟨Finset.univ.image f, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, rfl, hdet⟩
  let mask : Finset (Fin s) → ℕ := fun T => ∑ i ∈ T, 2 ^ i.val
  obtain ⟨S, hSG, hSmax⟩ := Finset.exists_max_image G mask hGne
  have hSGood : Good S := (Finset.mem_filter.mp hSG).2
  obtain ⟨f, hf_inj, hf_img, hf_det⟩ := hSGood
  refine ⟨f, hf_inj, hf_det, ?_⟩
  intro k hkS a hlt
  let f' : Fin r → Fin s := Function.update f a k
  have hk_not_f : ∀ b, f b ≠ k := by
    intro b hb
    exact hkS (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
  have hf'_inj : Function.Injective f' :=
    injective_update_of_not_mem hf_inj hk_not_f
  let T' : Finset (Fin s) := Finset.univ.image f'
  have hmasks : mask S < mask T' := by
    have hmask_f : mask S = ∑ b : Fin r, 2 ^ (f b).val := by
      dsimp [mask]
      rw [← hf_img]
      simpa using Finset.sum_image (s := Finset.univ) (g := f)
        (f := fun x : Fin s => 2 ^ x.val)
        (fun x _ y _ h => hf_inj h)
    have hmask_f' : mask T' = ∑ b : Fin r, 2 ^ (f' b).val := by
      dsimp [T', mask]
      simpa using Finset.sum_image (s := Finset.univ) (g := f')
        (f := fun x : Fin s => 2 ^ x.val)
        (fun x _ y _ h => hf'_inj h)
    have hrest : (∑ b ∈ Finset.univ.erase a, 2 ^ (f' b).val) =
        ∑ b ∈ Finset.univ.erase a, 2 ^ (f b).val := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      simp [f', hba]
    have hltpow : 2 ^ (f a).val < 2 ^ k.val :=
      Nat.pow_lt_pow_right (by norm_num) hlt
    calc
      mask S = ∑ b : Fin r, 2 ^ (f b).val := hmask_f
      _ = 2 ^ (f a).val + ∑ b ∈ Finset.univ.erase a, 2 ^ (f b).val := by
            exact (Finset.add_sum_erase (Finset.univ)
              (fun b : Fin r => 2 ^ (f b).val) (a := a)
              (Finset.mem_univ a)).symm
      _ < 2 ^ k.val + ∑ b ∈ Finset.univ.erase a, 2 ^ (f b).val :=
            Nat.add_lt_add_right hltpow _
      _ = 2 ^ (f' a).val + ∑ b ∈ Finset.univ.erase a, 2 ^ (f' b).val := by
            rw [hrest]
            simp [f']
      _ = ∑ b : Fin r, 2 ^ (f' b).val := by
            exact (Finset.add_sum_erase (Finset.univ)
              (fun b : Fin r => 2 ^ (f' b).val) (a := a)
              (Finset.mem_univ a))
      _ = mask T' := hmask_f'.symm
  let A : Matrix (Fin r) (Fin r) ℝ := R.submatrix f id
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hf_det
  let c : Fin r → ℝ := (fun j => R k j) ᵥ* A⁻¹
  have hcA : c ᵥ* A = fun j => R k j := by
    dsimp [c]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hAunit, Matrix.vecMul_one]
  have hsumrow : (∑ b : Fin r, c b • A b) = fun j => R k j := by
    ext j
    have h := congrFun hcA j
    simpa [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply] using h
  have hA' : R.submatrix f' id = A.updateRow a (∑ b : Fin r, c b • A b) := by
    rw [hsumrow]
    ext b j
    by_cases hba : b = a
    · subst hba
      simp [A, f', Function.update, Matrix.updateRow_apply, Matrix.submatrix_apply]
    · simp [A, f', Function.update, hba, Matrix.updateRow_apply, Matrix.submatrix_apply]
  have hdetA' : (R.submatrix f' id).det = c a * A.det := by
    rw [hA', Matrix.det_updateRow_sum]
    simp [smul_eq_mul]
  by_contra hca
  have hdetT' : (R.submatrix f' id).det ≠ 0 := by
    rw [hdetA']
    exact mul_ne_zero hca hf_det
  have hT'G : T' ∈ G := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f', hf'_inj, rfl, hdetT'⟩
  have hle := hSmax T' hT'G
  omega

private lemma exists_orderEmb_det_eq_of_good_f {s r : ℕ}
    (L₀ : Matrix (Fin s) (Fin s) ℝ)
    (hLdiag : ∀ i, L₀ i i = 1)
    (hLtri : ∀ i j : Fin s, j < i → L₀ i j = 0)
    (R : Matrix (Fin s) (Fin r) ℝ)
    (f : Fin r → Fin s) (hf : Function.Injective f)
    (hfdet : (R.submatrix f id).det ≠ 0)
    (hzero : ∀ (k : Fin s), k ∉ Finset.univ.image f → ∀ a : Fin r, f a < k →
      ((fun j => R k j) ᵥ* (R.submatrix f id)⁻¹) a = 0) :
    ∃ I : Fin r ↪o Fin s,
      (R.submatrix I id).det ≠ 0 ∧
      ((L₀ * R).submatrix I id).det = (R.submatrix I id).det := by
  classical
  let S : Finset (Fin s) := Finset.univ.image f
  have hS_card : S.card = r := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hf]
    simp
  let I : Fin r ↪o Fin s := S.orderEmbOfFin hS_card
  have hI_image : Finset.univ.image I = S := Finset.image_orderEmbOfFin_univ S hS_card
  have hS_I : ∀ k : Fin s, k ∈ S ↔ ∃ c : Fin r, I c = k := by
    intro k
    constructor
    · intro hk
      have hk' : k ∈ Finset.univ.image I := by rwa [hI_image]
      obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hk'
      exact ⟨c, hc⟩
    · rintro ⟨c, rfl⟩
      exact Finset.orderEmbOfFin_mem S hS_card c
  have hS_f : ∀ k : Fin s, k ∈ S ↔ ∃ a : Fin r, f a = k := by
    intro k
    dsimp [S]
    simp [Finset.mem_image]
  have hp_exists : ∀ b : Fin r, ∃ a : Fin r, f a = I b := by
    intro b
    have hbS : I b ∈ S := Finset.orderEmbOfFin_mem S hS_card b
    exact (hS_f (I b)).mp hbS
  let pFun : Fin r → Fin r := fun b => Classical.choose (hp_exists b)
  have hpFun_eq : ∀ b, f (pFun b) = I b := fun b => Classical.choose_spec (hp_exists b)
  have hpFun_inj : Function.Injective pFun := by
    intro b1 b2 h
    apply I.injective
    rw [← hpFun_eq b1, ← hpFun_eq b2, h]
  have hpFun_surj : Function.Surjective pFun := by
    intro a
    have hfaS : f a ∈ S := (hS_f (f a)).mpr ⟨a, rfl⟩
    have hmemI : f a ∈ Finset.univ.image I := by rwa [hI_image]
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmemI
    refine ⟨b, ?_⟩
    apply hf
    rw [hpFun_eq b, hb]
  let p : Equiv.Perm (Fin r) := Equiv.ofBijective pFun ⟨hpFun_inj, hpFun_surj⟩
  have hp_apply : ∀ b, p b = pFun b := fun b => Equiv.ofBijective_apply pFun _ b
  have hI_eq_fp : ∀ b, I b = f (p b) := fun b => by
    rw [hp_apply b]
    exact (hpFun_eq b).symm
  let A : Matrix (Fin r) (Fin r) ℝ := R.submatrix f id
  let B_I : Matrix (Fin r) (Fin r) ℝ := R.submatrix I id
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hfdet
  have hBI : B_I = A.submatrix p id := by
    ext b j
    dsimp [B_I, A, Matrix.submatrix_apply]
    rw [hI_eq_fp b]
  have hBI_det : B_I.det ≠ 0 := by
    rw [hBI, Matrix.det_permute p A]
    have hsign : ((↑(Equiv.Perm.sign p) : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (Equiv.Perm.sign p).ne_zero
    exact mul_ne_zero hsign hfdet
  let Cmat : Matrix (Fin s) (Fin r) ℝ := R * A⁻¹
  have hCmatA : Cmat * A = R := by
    dsimp [Cmat]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAunit, Matrix.mul_one]
  have hCmat_f : Cmat.submatrix f id = 1 := by
    calc
      Cmat.submatrix f id = (R * A⁻¹).submatrix f id := rfl
      _ = A * A⁻¹ := by
            ext b a
            simp [A, Matrix.mul_apply, Matrix.submatrix_apply]
      _ = 1 := Matrix.mul_nonsing_inv A hAunit
  have hCmat_apply : ∀ c a : Fin r, Cmat (f c) a = if c = a then 1 else 0 := by
    intro c a
    have := congrFun (congrFun hCmat_f c) a
    simpa [Matrix.submatrix_apply, Matrix.one_apply] using this
  have hCmat_coeff : ∀ k a, Cmat k a = ((fun j => R k j) ᵥ* A⁻¹) a := by
    intro k a
    simp [Cmat, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  let E : Matrix (Fin s) (Fin r) ℝ := Cmat.submatrix id p
  have hR_eq : R = E * B_I := by
    rw [← hCmatA]
    have h1 : (Cmat.submatrix id p) * (A.submatrix p id) = Cmat * A := by
      have h := Matrix.submatrix_mul_equiv Cmat A id p id
      exact h
    rw [hBI]
    exact h1.symm
  have hE_I : ∀ c b : Fin r, E (I c) b = if c = b then 1 else 0 := by
    intro c b
    dsimp [E, Matrix.submatrix_apply]
    rw [hI_eq_fp c, hCmat_apply (p c) (p b)]
    by_cases h : c = b
    · subst h; simp
    · have hne : p c ≠ p b := fun hh => h (p.injective hh)
      simp [h, hne]
  have hE_zero : ∀ (k : Fin s) (b : Fin r), k ∉ S → I b < k → E k b = 0 := by
    intro k b hkS hlt
    dsimp [E, Matrix.submatrix_apply]
    rw [hCmat_coeff k (p b)]
    refine hzero k ?_ (p b) ?_
    · simpa [S] using hkS
    · rwa [hI_eq_fp b] at hlt
  let F : Matrix (Fin r) (Fin r) ℝ := (L₀.submatrix I id) * E
  have hL_eq : (L₀ * R).submatrix I id = F * B_I := by
    rw [hR_eq, ← Matrix.mul_assoc]
    have h1 : ((L₀ * E) * B_I).submatrix I id = (L₀ * E).submatrix I id * B_I := by
      have h := Matrix.submatrix_mul_equiv (L₀ * E) B_I I (Equiv.refl (Fin r)) id
      simpa using h.symm
    have h2 : (L₀ * E).submatrix I id = (L₀.submatrix I id) * E := by
      have h := Matrix.submatrix_mul_equiv L₀ E I (Equiv.refl (Fin s)) id
      simpa using h.symm
    rw [h1, h2]
  have hF_diag : ∀ a : Fin r, F a a = 1 := by
    intro a
    dsimp [F]
    rw [Matrix.mul_apply, Finset.sum_eq_single (I a)]
    · simp [hLdiag (I a), hE_I a a]
    · intro k _ hk
      by_cases hkS : k ∈ S
      · obtain ⟨c, rfl⟩ := (hS_I k).mp hkS
        by_cases hca : c = a
        · subst hca
          exact absurd rfl hk
        · rw [hE_I c a]
          simp [hca]
      · by_cases hlt : k < I a
        · rw [Matrix.submatrix_apply]
          change L₀ (I a) k * E k a = 0
          rw [hLtri (I a) k hlt, zero_mul]
        · have hne : k ≠ I a := by
            intro h
            apply hkS
            rw [h]
            exact Finset.orderEmbOfFin_mem S hS_card a
          have hgt : I a < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
          rw [hE_zero k a hkS hgt, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ (I a)) hmem
  have hF_upper : F.IsUpperTriangular := by
    intro a b hab
    dsimp [F]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero ?_
    intro k _
    by_cases hkS : k ∈ S
    · obtain ⟨c, rfl⟩ := (hS_I k).mp hkS
      by_cases hcb : c = b
      · rw [hcb]
        have hlt : I b < I a := I.strictMono hab
        rw [Matrix.submatrix_apply]
        change L₀ (I a) (I b) * E (I b) b = 0
        rw [hLtri (I a) (I b) hlt, zero_mul]
      · rw [hE_I c b]
        simp [hcb]
    · by_cases hlt : k < I a
      · rw [Matrix.submatrix_apply]
        change L₀ (I a) k * E k b = 0
        rw [hLtri (I a) k hlt, zero_mul]
      · have hne : k ≠ I a := by
          intro h
          apply hkS
          rw [h]
          exact Finset.orderEmbOfFin_mem S hS_card a
        have hIak : I a < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
        have hIbk : I b < k := lt_trans (I.strictMono hab) hIak
        rw [hE_zero k b hkS hIbk, mul_zero]
  have hFdet : F.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hF_upper]
    simp [hF_diag]
  refine ⟨I, hBI_det, ?_⟩
  rw [hL_eq, Matrix.det_mul, hFdet, one_mul]

theorem det_submatrix_unit_upper_ldlt {s r : ℕ}
    (L₀ : Matrix (Fin s) (Fin s) ℝ) (y : Fin s → ℝ)
    (hLdiag : ∀ i, L₀ i i = 1)
    (hLtri : ∀ i j : Fin s, j < i → L₀ i j = 0)
    (hy : ∀ i, 0 < y i)
    (W₁ : Matrix (Fin s) (Fin r) ℤ)
    (hW : ∃ I : Fin r ↪o Fin s, (W₁.submatrix I id).det ≠ 0) :
    ∃ I : Fin r ↪o Fin s,
      ∏ i, y (I i) ≤
        ((intToReal W₁)ᵀ * (L₀ᵀ * diagonal y * L₀) * intToReal W₁).det := by
  classical
  let R : Matrix (Fin s) (Fin r) ℝ := intToReal W₁
  have hWR : ∃ f : Fin r → Fin s, Function.Injective f ∧ (R.submatrix f id).det ≠ 0 := by
    obtain ⟨I, hI⟩ := hW
    refine ⟨I, I.injective, ?_⟩
    have hsub : R.submatrix I id = intToReal (W₁.submatrix I id) := by
      ext a b
      simp [R, intToReal, Matrix.submatrix_apply]
    rw [hsub, intToReal_det]
    exact Int.cast_ne_zero.mpr hI
  obtain ⟨f, hf, hfdet, hzero⟩ := exists_good_f R hWR
  obtain ⟨I, hI_det_R, hIdet_eq⟩ :=
    exists_orderEmb_det_eq_of_good_f L₀ hLdiag hLtri R f hf hfdet hzero
  let M : Matrix (Fin s) (Fin r) ℝ := L₀ * R
  have hMdet : (M.submatrix I id).det ≠ 0 := by
    rw [hIdet_eq]
    exact hI_det_R
  have hMono := det_submatrix_le_det_mul_transpose_diag M y hy I hMdet
  let A : Matrix (Fin r) (Fin r) ℝ := M.submatrix I id
  let Q : Matrix (Fin r) (Fin r) ℝ := Aᵀ * diagonal (fun a => y (I a)) * A
  have hQdet : Q.det = (A.det) ^ 2 * ∏ a, y (I a) := by
    dsimp [Q]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    ring
  have hRsub : R.submatrix I id = intToReal (W₁.submatrix I id) := by
    ext a b
    simp [R, intToReal, Matrix.submatrix_apply]
  have hAdet_cast : A.det = ((W₁.submatrix I id).det : ℝ) := by
    dsimp [A]
    rw [hIdet_eq, hRsub, intToReal_det]
  have hn : (W₁.submatrix I id).det ≠ 0 := by
    intro h0
    apply hI_det_R
    have h := hAdet_cast
    rw [h0] at h
    dsimp [A, M] at h
    rw [hIdet_eq] at h
    simpa using h
  have hnsq : (1 : ℝ) ≤ ((W₁.submatrix I id).det : ℝ) ^ 2 := by
    let n : ℤ := (W₁.submatrix I id).det
    have hn' : n ≠ 0 := hn
    rcases lt_or_gt_of_ne hn' with hneg | hpos
    · have hR : (n : ℝ) ≤ -1 := by
        have : n ≤ -1 := by omega
        exact_mod_cast this
      nlinarith
    · have hR : (1 : ℝ) ≤ (n : ℝ) := by
        have : (1 : ℤ) ≤ n := by omega
        exact_mod_cast this
      nlinarith
  have hsq : (1 : ℝ) ≤ (A.det) ^ 2 := by
    rw [hAdet_cast]
    exact hnsq
  have hprod_nonneg : (0 : ℝ) ≤ ∏ a, y (I a) :=
    Finset.prod_nonneg (fun a _ => le_of_lt (hy (I a)))
  have hprod_le_Q : ∏ a, y (I a) ≤ Q.det := by
    rw [hQdet]
    calc
      ∏ a, y (I a) = 1 * ∏ a, y (I a) := by ring
      _ ≤ (A.det) ^ 2 * ∏ a, y (I a) :=
            mul_le_mul_of_nonneg_right hsq hprod_nonneg
  have hM_eq : Mᵀ * diagonal y * M =
      Rᵀ * (L₀ᵀ * diagonal y * L₀) * R := by
    dsimp [M]
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨I, ?_⟩
  calc
    ∏ i, y (I i) ≤ Q.det := hprod_le_Q
    _ ≤ (Mᵀ * diagonal y * M).det := hMono
    _ = ((intToReal W₁)ᵀ * (L₀ᵀ * diagonal y * L₀) * intToReal W₁).det := by
          rw [hM_eq]

private lemma exists_orderEmb_det_ne_zero_of_injective_det {s r : ℕ}
    (M : Matrix (Fin s) (Fin r) ℝ) (f : Fin r → Fin s) (hf : Function.Injective f)
    (hdet : (M.submatrix f id).det ≠ 0) :
    ∃ I : Fin r ↪o Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  let S : Finset (Fin s) := Finset.univ.image f
  have hS_card : S.card = r := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hf]
    simp
  let I : Fin r ↪o Fin s := S.orderEmbOfFin hS_card
  have hI_image : Finset.univ.image I = S := Finset.image_orderEmbOfFin_univ S hS_card
  have hS_f : ∀ k : Fin s, k ∈ S ↔ ∃ a : Fin r, f a = k := by
    intro k
    dsimp [S]
    simp [Finset.mem_image]
  have hp_exists : ∀ b : Fin r, ∃ a : Fin r, f a = I b := by
    intro b
    have hbS : I b ∈ S := Finset.orderEmbOfFin_mem S hS_card b
    exact (hS_f (I b)).mp hbS
  let pFun : Fin r → Fin r := fun b => Classical.choose (hp_exists b)
  have hpFun_eq : ∀ b, f (pFun b) = I b := fun b => Classical.choose_spec (hp_exists b)
  have hpFun_inj : Function.Injective pFun := by
    intro b1 b2 h
    apply I.injective
    rw [← hpFun_eq b1, ← hpFun_eq b2, h]
  have hpFun_surj : Function.Surjective pFun := by
    intro a
    have hfaS : f a ∈ S := (hS_f (f a)).mpr ⟨a, rfl⟩
    have hmemI : f a ∈ Finset.univ.image I := by rwa [hI_image]
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmemI
    refine ⟨b, ?_⟩
    apply hf
    rw [hpFun_eq b, hb]
  let p : Equiv.Perm (Fin r) := Equiv.ofBijective pFun ⟨hpFun_inj, hpFun_surj⟩
  have hp_apply : ∀ b, p b = pFun b := fun b => Equiv.ofBijective_apply pFun _ b
  have hI_eq_fp : ∀ b, I b = f (p b) := fun b => by
    rw [hp_apply b]
    exact (hpFun_eq b).symm
  let A : Matrix (Fin r) (Fin r) ℝ := M.submatrix f id
  let B_I : Matrix (Fin r) (Fin r) ℝ := M.submatrix I id
  have hBI : B_I = A.submatrix p id := by
    ext b j
    dsimp [B_I, A, Matrix.submatrix_apply]
    rw [hI_eq_fp b]
  refine ⟨I, ?_⟩
  rw [show M.submatrix I id = B_I from rfl, hBI, Matrix.det_permute p A]
  have hsign : ((↑(Equiv.Perm.sign p) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (Equiv.Perm.sign p).ne_zero
  exact mul_ne_zero hsign hdet

private lemma exists_orderEmb_det_ne_zero_of_mulVec_injective {s r : ℕ}
    (M : Matrix (Fin s) (Fin r) ℝ) (hM : Function.Injective M.mulVec) :
    ∃ I : Fin r ↪o Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcol_li : LinearIndependent ℝ M.col := Matrix.mulVec_injective_iff.mp hM
  have hrank : M.rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols]
    simpa using finrank_span_eq_card hcol_li
  have hrow_rank : Module.finrank ℝ (Submodule.span ℝ (Set.range M.row)) = r := by
    rw [← Matrix.rank_eq_finrank_span_row M, hrank]
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range M.row)
  have hb_fin : b.Finite := (Set.finite_range M.row).subset hb_sub
  let _ : Fintype b := hb_fin.fintype
  have hb_card : Fintype.card b = r := by
    have h1 := finrank_span_eq_card hb_li
    rw [show Set.range (Subtype.val : b → (Fin r → ℝ)) = (b : Set (Fin r → ℝ)) from
      Subtype.range_coe] at h1
    rw [← h1, hb_span, hrow_rank]
  let e : Fin r ≃ b := (Fintype.equivFinOfCardEq hb_card).symm
  have hrow_mem : ∀ a : Fin r, ∃ j : Fin s, M.row j = (e a : b).val := by
    intro a
    exact hb_sub (e a).2
  let f : Fin r → Fin s := fun a => Classical.choose (hrow_mem a)
  have hf_row : ∀ a, M.row (f a) = (e a : b).val :=
    fun a => Classical.choose_spec (hrow_mem a)
  have hA_row : (M.submatrix f id).row = fun a : Fin r => (e a : b).val := by
    funext a
    have h := congrFun (hf_row a)
    funext j
    simpa [Matrix.submatrix_apply, Matrix.row] using h j
  have hA_li : LinearIndependent ℝ (M.submatrix f id).row := by
    rw [hA_row]
    exact hb_li.comp e e.injective
  have hdet : (M.submatrix f id).det ≠ 0 := by
    have hns : (M.submatrix f id).Nonsingular :=
      (Matrix.linearIndependent_row_iff (A := M.submatrix f id)).mp hA_li
    exact (Matrix.nonsingular_iff_det_ne_zero (A := M.submatrix f id)).mp hns
  exact exists_orderEmb_det_ne_zero_of_injective_det M f
    (by
      intro a1 a2 ha12
      have hv : (e a1 : b).val = (e a2 : b).val := by
        rw [← hf_row a1, ← hf_row a2, ha12]
      have hsub : (e a1 : b) = (e a2 : b) := Subtype.ext hv
      exact e.injective hsub)
    hdet

/-! ## Global determinant bounds -/

noncomputable def detBoundTerm (s : ℕ) (my My : ℝ) (r : ℕ) : ℝ :=
  ((s - r : ℕ) : ℝ) * My + (r : ℝ) * my +
    if (r = 0 ∨ r = s) then 0
    else 2 * ((s - r : ℕ) : ℝ) *
      Real.logb 2 ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ)))

private lemma intToReal_submatrix {m n l o : Type*}
    (A : Matrix m n ℤ) (r : l → m) (c : o → n) :
    intToReal (A.submatrix r c) = (intToReal A).submatrix r c := by
  ext i j
  simp [intToReal, Matrix.submatrix_apply]

private lemma intToReal_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hM : IsUnit M.det) :
    intToReal M⁻¹ = (intToReal M)⁻¹ := by
  have hR : IsUnit (intToReal M).det := by
    rw [intToReal_det]
    exact hM.map (Int.castRingHom ℝ)
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← intToReal_mul, Matrix.mul_nonsing_inv M hM, intToReal_one]

private lemma realToComplex_submatrix {m n l o : Type*}
    (A : Matrix m n ℝ) (r : l → m) (c : o → n) :
    realToComplex (A.submatrix r c) = (realToComplex A).submatrix r c := by
  ext i j
  simp [realToComplex, Matrix.submatrix_apply]

private lemma matIm_submatrix {m n l o : Type*}
    (A : Matrix m n ℂ) (r : l → m) (c : o → n) :
    matIm (A.submatrix r c) = (matIm A).submatrix r c := by
  ext i j
  simp [matIm, Matrix.submatrix_apply]

private lemma abs_det_intToReal_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hM : IsUnit M.det) : |(intToReal M).det| = 1 := by
  rw [intToReal_det]
  rcases Int.isUnit_iff.mp hM with h | h <;> rw [h] <;> norm_num

private lemma rpow_two_pow_nat (a : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ a) ^ n = (2 : ℝ) ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hfga hih hfs (le_trans hfa hfga)

private lemma prod_le_rpow_two {s : ℕ} {y : Fin s → ℝ} {My : ℝ}
    (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, y i ≤ (2 : ℝ) ^ My) :
    (∏ i, y i) ≤ (2 : ℝ) ^ ((s : ℝ) * My) := by
  have h := prod_le_prod_of_nonneg (Finset.univ : Finset (Fin s))
    (f := y) (g := fun _ => (2 : ℝ) ^ My)
    (fun i _ => hy0 i) (fun i _ => hy i)
  have hconst : (∏ _i : Fin s, (2 : ℝ) ^ My) = (2 : ℝ) ^ ((s : ℝ) * My) := by
    rw [Finset.prod_const]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [rpow_two_pow_nat, mul_comm]
  simpa [hconst] using h

private lemma prod_ge_rpow_two {s : ℕ} {y : Fin s → ℝ} {my : ℝ}
    (hy : ∀ i, (2 : ℝ) ^ (-my) ≤ y i) :
    (2 : ℝ) ^ (-((s : ℝ) * my)) ≤ ∏ i, y i := by
  have h := prod_le_prod_of_nonneg (Finset.univ : Finset (Fin s))
    (f := fun _ => (2 : ℝ) ^ (-my)) (g := y)
    (fun _ _ => (Real.rpow_pos_of_pos (by norm_num) _).le) (fun i _ => hy i)
  have hconst : (∏ _i : Fin s, (2 : ℝ) ^ (-my)) = (2 : ℝ) ^ (-((s : ℝ) * my)) := by
    rw [Finset.prod_const]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [rpow_two_pow_nat]
    congr 1
    ring
  simpa [hconst] using h

private lemma prod_ratio_le_rpow_two {s r : ℕ} (I : Fin r ↪o Fin s)
    {y : Fin s → ℝ} {my My : ℝ}
    (hy : ∀ i, (2 : ℝ) ^ (-my) ≤ y i ∧ y i ≤ (2 : ℝ) ^ My) :
    (∏ i, y i) / (∏ a, y (I a)) ^ 2 ≤
      (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * My + (r : ℝ) * my) := by
  classical
  let S : Finset (Fin s) := Finset.univ.image I
  have hS_card : S.card = r := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ I.injective]
    simp
  have hypos : ∀ i, 0 < y i := fun i =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hy i).1
  let PI : ℝ := ∏ a, y (I a)
  have hPIpos : 0 < PI := Finset.prod_pos (fun a _ => hypos (I a))
  have hprodS : (∏ i ∈ S, y i) = PI := by
    dsimp [S, PI]
    exact Finset.prod_image (fun a _ b _ h => I.injective h)
  have hcard_compl : Sᶜ.card = s - r := by
    have h := Finset.card_compl S
    rw [hS_card] at h
    simpa using h
  have hcomp_le : (∏ i ∈ Sᶜ, y i) ≤ (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * My) := by
    have h := prod_le_prod_of_nonneg (Sᶜ) (f := y) (g := fun _ => (2 : ℝ) ^ My)
      (fun i _ => (hypos i).le) (fun i _ => (hy i).2)
    have hconst : (∏ _i ∈ Sᶜ, (2 : ℝ) ^ My) = (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * My) := by
      rw [Finset.prod_const, hcard_compl, rpow_two_pow_nat, mul_comm]
    simpa [hconst] using h
  have hPI_ge : (2 : ℝ) ^ (-((r : ℝ) * my)) ≤ PI := by
    have h := prod_le_prod_of_nonneg (Finset.univ : Finset (Fin r))
      (f := fun _ => (2 : ℝ) ^ (-my)) (g := fun a => y (I a))
      (fun _ _ => (Real.rpow_pos_of_pos (by norm_num) _).le)
      (fun a _ => (hy (I a)).1)
    have hconst : (∏ _a : Fin r, (2 : ℝ) ^ (-my)) = (2 : ℝ) ^ (-((r : ℝ) * my)) := by
      rw [Finset.prod_const]
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [rpow_two_pow_nat]
      congr 1
      ring
    simpa [PI, hconst] using h
  have hall : (∏ i : Fin s, y i) = (∏ i ∈ Sᶜ, y i) * PI := by
    have h := Finset.prod_mul_prod_compl S (fun i => y i)
    rw [hprodS] at h
    rw [← h, mul_comm]
  have hratio_eq : (∏ i, y i) / PI ^ 2 = (∏ i ∈ Sᶜ, y i) / PI := by
    rw [hall]
    field_simp [hPIpos.ne']
  have hBpos : 0 < (2 : ℝ) ^ (-((r : ℝ) * my)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hinv_le : PI⁻¹ ≤ ((2 : ℝ) ^ (-((r : ℝ) * my)))⁻¹ :=
    (inv_le_inv₀ hPIpos hBpos).mpr hPI_ge
  have hApos : 0 < (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * My) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hBinv : ((2 : ℝ) ^ (-((r : ℝ) * my)))⁻¹ = (2 : ℝ) ^ ((r : ℝ) * my) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  have hAB : (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * My) * (2 : ℝ) ^ ((r : ℝ) * my) =
      (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * My + (r : ℝ) * my) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  calc
    (∏ i, y i) / (∏ a, y (I a)) ^ 2 =
        (∏ i, y i) / PI ^ 2 := rfl
    _ = (∏ i ∈ Sᶜ, y i) / PI := hratio_eq
    _ = (∏ i ∈ Sᶜ, y i) * PI⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * My) *
          ((2 : ℝ) ^ (-((r : ℝ) * my)))⁻¹ :=
        mul_le_mul hcomp_le hinv_le (inv_nonneg.mpr hPIpos.le) hApos.le
    _ = (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * My) * (2 : ℝ) ^ ((r : ℝ) * my) := by rw [hBinv]
    _ = (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * My + (r : ℝ) * my) := hAB

theorem det_imPart_siegelAction_le_sharp {s : ℕ} (hs : 1 ≤ s)
    (A B C D : Matrix (Fin s) (Fin s) ℤ)
    (hΓ : IsSymplectic (fromBlocks A B C D))
    (Ω₀ : Matrix (Fin s) (Fin s) ℂ) (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (L₀ : Matrix (Fin s) (Fin s) ℝ) (y : Fin s → ℝ)
    (hLdiag : ∀ i, L₀ i i = 1)
    (hLtri : ∀ i j : Fin s, j < i → L₀ i j = 0)
    (hΩim : matIm Ω₀ = L₀ᵀ * diagonal y * L₀)
    (my My : ℝ)
    (hy : ∀ i, (2 : ℝ) ^ (-my) ≤ y i ∧ y i ≤ (2 : ℝ) ^ My) :
    (matIm (siegelAction (intToReal (fromBlocks A B C D)) Ω₀)).det ≤
      (2 : ℝ) ^ (((s - (intToRat C).rank : ℕ) : ℝ) * My +
        ((intToRat C).rank : ℝ) * my) := by
  classical
  set r : ℕ := (intToRat C).rank with hr_def
  let ΓR : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
    intToReal (fromBlocks A B C D)
  have hΓR : IsSymplectic ΓR := isSymplectic_map (Int.castRingHom ℝ) hΓ
  let Y : Matrix (Fin s) (Fin s) ℝ := matIm Ω₀
  have hYpos : Y.PosDef := hΩ₀.2
  have hypos : ∀ i, 0 < y i := fun i =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hy i).1
  have hLdet : L₀.det = 1 := by
    have hup : L₀.IsUpperTriangular := fun i j h => hLtri i j h
    rw [Matrix.det_of_isUpperTriangular hup]
    simp [hLdiag]
  have hdetY : Y.det = ∏ i, y i := by
    dsimp [Y]
    rw [hΩim, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_diagonal, hLdet]
    simp
  let C_R : Matrix (Fin s) (Fin s) ℝ := intToReal C
  let D_R : Matrix (Fin s) (Fin s) ℝ := intToReal D
  let C_C : Matrix (Fin s) (Fin s) ℂ := realToComplex C_R
  let D_C : Matrix (Fin s) (Fin s) ℂ := realToComplex D_R
  have hM_real : siegelM ΓR Ω₀ = C_C * Ω₀ + D_C := by
    have h21 : ΓR.toBlocks₂₁ = C_R := by
      dsimp [ΓR, C_R]
      rw [intToReal_fromBlocks]
      ext i j
      simp [Matrix.toBlocks₂₁, Matrix.fromBlocks]
    have h22 : ΓR.toBlocks₂₂ = D_R := by
      dsimp [ΓR, D_R]
      rw [intToReal_fromBlocks]
      ext i j
      simp [Matrix.toBlocks₂₂, Matrix.fromBlocks]
    dsimp [siegelM, C_C, D_C]
    rw [h21, h22]
  have hNF := symplectic_block_normal_form hs A B C D hΓ
  dsimp only at hNF
  rw [← hr_def] at hNF
  by_cases hr0 : r = 0
  · obtain ⟨hC0, hDunit⟩ := hNF.2.1 hr0
    have hCR0 : C_R = 0 := by
      dsimp [C_R]
      rw [hC0]
      exact intToReal_zero
    have hC0C : C_C = 0 := by
      dsimp [C_C]
      rw [hCR0]
      ext i j
      simp [realToComplex]
    have hM0 : siegelM ΓR Ω₀ = D_C := by
      rw [hM_real, hC0C, Matrix.zero_mul, zero_add]
    have hnormD : ‖(siegelM ΓR Ω₀).det‖ = 1 := by
      rw [hM0]
      dsimp [D_C, D_R]
      rw [realToComplex_det, Complex.norm_real, Real.norm_eq_abs]
      exact abs_det_intToReal_eq_one hDunit
    have hdet_le : (matIm (siegelAction ΓR Ω₀)).det ≤ Y.det := by
      rw [det_imPart_siegelAction_eq hΓR hΩ₀, hnormD]
      simp [Y]
    have hYbound : Y.det ≤ (2 : ℝ) ^ ((s : ℝ) * My) := by
      rw [hdetY]
      exact prod_le_rpow_two (fun i => (hypos i).le) (fun i => (hy i).2)
    have hbound := le_trans hdet_le hYbound
    rw [hr0]
    simpa using hbound
  · have hr1 : 1 ≤ r := by omega
    by_cases hrs : r = s
    · obtain ⟨hCdet, hSsymm⟩ := hNF.2.2.2 hrs
      have hCdetR : C_R.det ≠ 0 := by
        dsimp [C_R]
        rw [intToReal_det]
        exact Int.cast_ne_zero.mpr hCdet
      have hCunitR : IsUnit C_R.det := isUnit_iff_ne_zero.mpr hCdetR
      let Smat : Matrix (Fin s) (Fin s) ℝ := C_R⁻¹ * D_R
      have hSmat_eq : C_R * Smat = D_R := by
        dsimp [Smat]
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C_R hCunitR, Matrix.one_mul]
      have hCDfac : C_C * realToComplex Smat = D_C := by
        dsimp [C_C, D_C]
        rw [← realToComplex_mul]
        exact congrArg realToComplex hSmat_eq
      have hMfac : siegelM ΓR Ω₀ = C_C * (Ω₀ + realToComplex Smat) := by
        rw [hM_real, ← hCDfac, ← Matrix.mul_add]
      let S0 : Matrix (Fin s) (Fin s) ℝ := matRe Ω₀ + Smat
      have hReT : (matRe Ω₀)ᵀ = matRe Ω₀ := by
        have h := hΩ₀.1
        rwa [Matrix.IsSymm] at h
      have hSt : Smatᵀ = Smat := by
        have h := hSsymm
        rwa [Matrix.IsSymm] at h
      have hS0symm : S0.IsSymm := by
        rw [Matrix.IsSymm]
        dsimp [S0]
        rw [Matrix.transpose_add, hReT, hSt]
      have hΩ_decomp : Ω₀ + realToComplex Smat =
          realToComplex S0 + Complex.I • realToComplex (matIm Ω₀) := by
        conv_lhs => rw [mat_eq_re_add_I_im Ω₀]
        dsimp [S0]
        rw [realToComplex_add]
        abel
      have hmid := det_posDef_le_norm_det_add_I S0 (matIm Ω₀) hS0symm hΩ₀.2
      have hbase : Y.det ≤ ‖(Ω₀ + realToComplex Smat).det‖ := by
        have h := hmid
        rw [← hΩ_decomp] at h
        exact h
      have hfac_ge : 1 ≤ ‖C_C.det‖ := by
        dsimp [C_C, C_R]
        rw [realToComplex_det, Complex.norm_real, Real.norm_eq_abs, intToReal_det]
        rcases lt_or_gt_of_ne
            (show (C.det : ℝ) ≠ 0 from Int.cast_ne_zero.mpr hCdet) with hneg | hpos
        · have hneg' : C.det < 0 := by exact_mod_cast hneg
          have hle : (C.det : ℝ) ≤ -1 := by
            have hInt : C.det ≤ -1 := by omega
            exact_mod_cast hInt
          rw [abs_of_neg (lt_of_le_of_lt hle (by norm_num))]
          linarith
        · have hpos' : (0 : ℤ) < C.det := by exact_mod_cast hpos
          have hge : (1 : ℝ) ≤ (C.det : ℝ) := by
            have hInt : (1 : ℤ) ≤ C.det := by omega
            exact_mod_cast hInt
          rw [abs_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hge)]
          linarith
      have hnorm_ge : Y.det ≤ ‖(siegelM ΓR Ω₀).det‖ := by
        rw [hMfac, Matrix.det_mul, norm_mul]
        exact le_trans hbase (le_mul_of_one_le_left (norm_nonneg _) hfac_ge)
      have hdet_le : (matIm (siegelAction ΓR Ω₀)).det ≤ 1 / Y.det := by
        rw [det_imPart_siegelAction_eq hΓR hΩ₀]
        have hNpos : 0 < ‖(siegelM ΓR Ω₀).det‖ := lt_of_lt_of_le hYpos.det_pos hnorm_ge
        have hsq : Y.det ^ 2 ≤ ‖(siegelM ΓR Ω₀).det‖ ^ 2 :=
          pow_le_pow_left₀ hYpos.det_pos.le hnorm_ge 2
        rw [div_le_div_iff₀ (by positivity : 0 < ‖(siegelM ΓR Ω₀).det‖ ^ 2) hYpos.det_pos]
        simpa [pow_two] using hsq
      have hprod_ge : (2 : ℝ) ^ (-((s : ℝ) * my)) ≤ Y.det := by
        rw [hdetY]
        exact prod_ge_rpow_two (fun i => (hy i).1)
      have hpowpos : 0 < (2 : ℝ) ^ ((s : ℝ) * my) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hmul : 1 ≤ (2 : ℝ) ^ ((s : ℝ) * my) * Y.det := by
        calc
          1 = (2 : ℝ) ^ ((s : ℝ) * my) * (2 : ℝ) ^ (-((s : ℝ) * my)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                have hsum : ((s : ℝ) * my) + -((s : ℝ) * my) = 0 := by ring
                rw [hsum, Real.rpow_zero]
          _ ≤ (2 : ℝ) ^ ((s : ℝ) * my) * Y.det :=
                mul_le_mul_of_nonneg_left hprod_ge hpowpos.le
      have h1Y : 1 / Y.det ≤ (2 : ℝ) ^ ((s : ℝ) * my) :=
        (div_le_iff₀ hYpos.det_pos).mpr hmul
      have hbound := le_trans hdet_le h1Y
      rw [hrs]
      simpa [Nat.sub_self] using hbound
    · have hrlt : r < s := lt_of_le_of_ne hNF.1 hrs
      let e : Fin r ⊕ Fin (s - r) ≃ Fin s :=
        (finSumFinEquiv (m := r) (n := s - r)).trans
          (finCongr (Nat.add_sub_cancel' (le_of_lt hrlt)))
      obtain ⟨Q, W, C₁₁, D₁₁, D₁₂, hQ, hW, hCsub, hDsub, hC11det, hsymm⟩ :=
        hNF.2.2.1 hr1 hrlt
      let Q_R : Matrix (Fin s) (Fin s) ℝ := intToReal Q
      let W_R : Matrix (Fin s) (Fin s) ℝ := intToReal W
      let C₁₁R : Matrix (Fin r) (Fin r) ℝ := intToReal C₁₁
      let D₁₁R : Matrix (Fin r) (Fin r) ℝ := intToReal D₁₁
      let D₁₂R : Matrix (Fin r) (Fin (s - r)) ℝ := intToReal D₁₂
      let C₁₁C : Matrix (Fin r) (Fin r) ℂ := realToComplex C₁₁R
      let D₁₁C : Matrix (Fin r) (Fin r) ℂ := realToComplex D₁₁R
      let D₁₂C : Matrix (Fin r) (Fin (s - r)) ℂ := realToComplex D₁₂R
      let Q_C : Matrix (Fin s) (Fin s) ℂ := realToComplex Q_R
      let W_C : Matrix (Fin s) (Fin s) ℂ := realToComplex W_R
      have hQ_R_unit : IsUnit Q_R.det := by
        rw [show Q_R.det = (Q.det : ℝ) from intToReal_det Q]
        exact hQ.map (Int.castRingHom ℝ)
      have hW_R_unit : IsUnit W_R.det := by
        rw [show W_R.det = (W.det : ℝ) from intToReal_det W]
        exact hW.map (Int.castRingHom ℝ)
      have hC'_R_sub : (Q_R * C_R * (W_R⁻¹)ᵀ).submatrix e e =
          fromBlocks C₁₁R 0 0 0 := by
        have h := congrArg intToReal hCsub
        rw [intToReal_submatrix] at h
        have hleft : intToReal (Q * C * (W⁻¹)ᵀ) = Q_R * C_R * (W_R⁻¹)ᵀ := by
          dsimp [Q_R, C_R, W_R]
          rw [intToReal_mul, intToReal_mul, intToReal_transpose, intToReal_inv_of_isUnit hW]
        rw [hleft, intToReal_fromBlocks] at h
        simpa [e, Q_R, C_R, W_R, C₁₁R, intToReal_zero] using h
      have hD'_R_sub : (Q_R * D_R * W_R).submatrix e e =
          fromBlocks D₁₁R D₁₂R 0 1 := by
        have h := congrArg intToReal hDsub
        rw [intToReal_submatrix] at h
        rw [intToReal_mul, intToReal_mul, intToReal_fromBlocks] at h
        simpa [e, Q_R, D_R, W_R, D₁₁R, D₁₂R, intToReal_zero, intToReal_one] using h
      let C'_C : Matrix (Fin s) (Fin s) ℂ := realToComplex (Q_R * C_R * (W_R⁻¹)ᵀ)
      let D'_C : Matrix (Fin s) (Fin s) ℂ := realToComplex (Q_R * D_R * W_R)
      have hC'_C_sub : C'_C.submatrix e e = fromBlocks C₁₁C 0 0 0 := by
        have h := congrArg realToComplex hC'_R_sub
        rw [realToComplex_submatrix] at h
        have hR : realToComplex (fromBlocks C₁₁R
            (0 : Matrix (Fin r) (Fin (s - r)) ℝ)
            (0 : Matrix (Fin (s - r)) (Fin r) ℝ)
            (0 : Matrix (Fin (s - r)) (Fin (s - r)) ℝ)) =
            fromBlocks C₁₁C
            (0 : Matrix (Fin r) (Fin (s - r)) ℂ)
            (0 : Matrix (Fin (s - r)) (Fin r) ℂ)
            (0 : Matrix (Fin (s - r)) (Fin (s - r)) ℂ) := by
          ext i j
          rcases i with i | i <;> rcases j with j | j <;>
            simp [realToComplex, C₁₁C, Matrix.fromBlocks]
        simpa [hR] using h
      have hD'_C_sub : D'_C.submatrix e e = fromBlocks D₁₁C D₁₂C 0 1 := by
        have h := congrArg realToComplex hD'_R_sub
        rw [realToComplex_submatrix] at h
        have hR : realToComplex (fromBlocks D₁₁R D₁₂R
            (0 : Matrix (Fin (s - r)) (Fin r) ℝ)
            (1 : Matrix (Fin (s - r)) (Fin (s - r)) ℝ)) =
            fromBlocks D₁₁C D₁₂C
            (0 : Matrix (Fin (s - r)) (Fin r) ℂ)
            (1 : Matrix (Fin (s - r)) (Fin (s - r)) ℂ) := by
          ext i j
          rcases i with i | i <;> rcases j with j | j <;>
            simp [realToComplex, D₁₁C, D₁₂C, Matrix.fromBlocks, Matrix.one_apply]
        simpa [hR] using h
      have hC'_C_eq : C'_C = Q_C * C_C * (W_C⁻¹)ᵀ := by
        dsimp [C'_C, Q_C, W_C, C_C]
        rw [realToComplex_mul, realToComplex_mul, realToComplex_transpose, realToComplex_inv]
      have hD'_C_eq : D'_C = Q_C * D_C * W_C := by
        dsimp [D'_C, Q_C, W_C, D_C]
        rw [realToComplex_mul, realToComplex_mul]
      let Ωtilde : Matrix (Fin s) (Fin s) ℂ := W_Cᵀ * Ω₀ * W_C
      have hW_C_mul_inv : W_C * W_C⁻¹ = 1 := by
        dsimp [W_C]
        rw [← realToComplex_inv, ← realToComplex_mul,
          Matrix.mul_nonsing_inv W_R hW_R_unit, realToComplex_one]
      have hW_C_invT : ((W_C⁻¹)ᵀ) * W_Cᵀ = 1 := by
        rw [← Matrix.transpose_mul, hW_C_mul_inv, Matrix.transpose_one]
      have hMtilde_eq : C'_C * Ωtilde + D'_C = Q_C * (C_C * Ω₀ + D_C) * W_C := by
        rw [hC'_C_eq, hD'_C_eq]
        dsimp [Ωtilde]
        calc
          (Q_C * C_C * (W_C⁻¹)ᵀ) * (W_Cᵀ * Ω₀ * W_C) + Q_C * D_C * W_C
              = Q_C * C_C * (((W_C⁻¹)ᵀ * W_Cᵀ) * Ω₀) * W_C +
                  Q_C * D_C * W_C := by
                simp only [Matrix.mul_assoc]
          _ = Q_C * C_C * Ω₀ * W_C + Q_C * D_C * W_C := by
                rw [hW_C_invT, Matrix.one_mul]
          _ = Q_C * (C_C * Ω₀ + D_C) * W_C := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      have hQnorm : ‖Q_C.det‖ = 1 := by
        dsimp [Q_C, Q_R]
        rw [realToComplex_det, Complex.norm_real, Real.norm_eq_abs]
        exact abs_det_intToReal_eq_one hQ
      have hWnorm : ‖W_C.det‖ = 1 := by
        dsimp [W_C, W_R]
        rw [realToComplex_det, Complex.norm_real, Real.norm_eq_abs]
        exact abs_det_intToReal_eq_one hW
      have hnorm_eq : ‖(siegelM ΓR Ω₀).det‖ = ‖(C'_C * Ωtilde + D'_C).det‖ := by
        rw [hM_real]
        calc
          ‖(C_C * Ω₀ + D_C).det‖
              = ‖Q_C.det‖ * ‖(C_C * Ω₀ + D_C).det‖ * ‖W_C.det‖ := by
                rw [hQnorm, hWnorm]; ring
          _ = ‖(Q_C * (C_C * Ω₀ + D_C) * W_C).det‖ := by
                rw [Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul]
          _ = ‖(C'_C * Ωtilde + D'_C).det‖ := by rw [← hMtilde_eq]
      let Ωs : Matrix (Fin r ⊕ Fin (s - r)) (Fin r ⊕ Fin (s - r)) ℂ :=
        Ωtilde.submatrix e e
      let Ω11 : Matrix (Fin r) (Fin r) ℂ := Ωs.toBlocks₁₁
      let Ω12 : Matrix (Fin r) (Fin (s - r)) ℂ := Ωs.toBlocks₁₂
      let Ω21 : Matrix (Fin (s - r)) (Fin r) ℂ := Ωs.toBlocks₂₁
      let Ω22 : Matrix (Fin (s - r)) (Fin (s - r)) ℂ := Ωs.toBlocks₂₂
      have hΩblk : Ωs = fromBlocks Ω11 Ω12 Ω21 Ω22 :=
        (Matrix.fromBlocks_toBlocks Ωs).symm
      have hsub_eq : (C'_C * Ωtilde + D'_C).submatrix e e =
          C'_C.submatrix e e * Ωs + D'_C.submatrix e e := by
        have hmul := Matrix.submatrix_mul_equiv C'_C Ωtilde e e e
        dsimp [Ωs]
        simp only [Matrix.submatrix_add, Pi.add_apply]
        rw [← hmul]
      have hmat_sub : (C'_C * Ωtilde + D'_C).submatrix e e =
          fromBlocks (C₁₁C * Ω11 + D₁₁C) (C₁₁C * Ω12 + D₁₂C) 0 1 := by
        rw [hsub_eq, hC'_C_sub, hD'_C_sub, hΩblk]
        rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
        simp [C₁₁C, D₁₁C, D₁₂C]
      have hdet_sub : (C'_C * Ωtilde + D'_C).det =
          (C₁₁C * Ω11 + D₁₁C).det := by
        have hdet_e := Matrix.det_submatrix_equiv_self e (C'_C * Ωtilde + D'_C)
        rw [hmat_sub, Matrix.det_fromBlocks_zero₂₁] at hdet_e
        simpa using hdet_e.symm
      let W₁ : Matrix (Fin s) (Fin r) ℤ :=
        W.submatrix id (fun a : Fin r => e (Sum.inl a))
      let W₁R : Matrix (Fin s) (Fin r) ℝ := intToReal W₁
      have hW1R_sub : W₁R = W_R.submatrix id (fun a : Fin r => e (Sum.inl a)) := by
        dsimp [W₁R, W₁, W_R]
        exact intToReal_submatrix W id (fun a => e (Sum.inl a))
      have hΩtilde_t : Ωtildeᵀ = Ωtilde := by
        dsimp [Ωtilde]
        rw [Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hΩ₀.transpose]
        simp only [Matrix.mul_assoc]
      have hΩs_t : Ωsᵀ = Ωs := by
        dsimp [Ωs]
        rw [Matrix.transpose_submatrix, hΩtilde_t]
      have hΩ11_t : Ω11ᵀ = Ω11 := by
        ext i j
        have h := congrFun (congrFun hΩs_t (Sum.inl j)) (Sum.inl i)
        simpa [Ω11, Matrix.toBlocks₁₁, Matrix.transpose_apply] using h.symm
      have hX11t : (matRe Ω11)ᵀ = matRe Ω11 := by
        rw [← matRe_transpose, hΩ11_t]
      have hΩtilde_im : matIm Ωtilde = W_Rᵀ * Y * W_R := by
        dsimp [Ωtilde, W_C, Y]
        rw [← realToComplex_transpose W_R, Matrix.mul_assoc,
          matIm_mul_real_left, matIm_mul_real_right, ← Matrix.mul_assoc]
      have hY11_eq : matIm Ω11 = W₁Rᵀ * Y * W₁R := by
        dsimp [Ω11, Ωs]
        rw [show matIm (Ωtilde.submatrix e e).toBlocks₁₁ =
            (matIm (Ωtilde.submatrix e e)).toBlocks₁₁ from by
              ext i j; simp [matIm, Matrix.toBlocks₁₁]]
        rw [matIm_submatrix, hΩtilde_im]
        ext i j
        simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Matrix.submatrix_apply,
          W₁R, W₁, hW1R_sub]
      have hWcol_li : LinearIndependent ℝ W_R.col :=
        Matrix.linearIndependent_cols_of_det_ne_zero (isUnit_iff_ne_zero.mp hW_R_unit)
      have hW1col_li : LinearIndependent ℝ W₁R.col := by
        have hcomp := hWcol_li.comp (fun a : Fin r => e (Sum.inl a))
          (fun a b h => Sum.inl.inj (e.injective h))
        have hfun : W₁R.col = (fun a : Fin r => W_R.col (e (Sum.inl a))) := by
          funext a i
          simp [hW1R_sub, Matrix.col, Matrix.submatrix_apply]
        rw [hfun]
        exact hcomp
      have hW1inj : Function.Injective W₁R.mulVec := Matrix.mulVec_injective_iff.mpr hW1col_li
      let Smat : Matrix (Fin r) (Fin r) ℝ := C₁₁R⁻¹ * D₁₁R
      have hC11detR : C₁₁R.det ≠ 0 := by
        dsimp [C₁₁R]
        rw [intToReal_det]
        exact Int.cast_ne_zero.mpr hC11det
      have hC11unit : IsUnit C₁₁R.det := isUnit_iff_ne_zero.mpr hC11detR
      have hSmat_eq : C₁₁R * Smat = D₁₁R := by
        dsimp [Smat]
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C₁₁R hC11unit, Matrix.one_mul]
      have hCDfac11 : C₁₁C * realToComplex Smat = D₁₁C := by
        dsimp [C₁₁C, D₁₁C]
        rw [← realToComplex_mul]
        exact congrArg realToComplex hSmat_eq
      have hM11fac : C₁₁C * Ω11 + D₁₁C =
          C₁₁C * (Ω11 + realToComplex Smat) := by
        rw [← hCDfac11, ← Matrix.mul_add]
      have hSt : Smatᵀ = Smat := by
        have h := hsymm
        dsimp [Smat, C₁₁R, D₁₁R]
        rwa [Matrix.IsSymm] at h
      have hS0symm11 : (matRe Ω11 + Smat).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_add, hX11t, hSt]
      have hΩ11_decomp : Ω11 + realToComplex Smat =
          realToComplex (matRe Ω11 + Smat) +
            Complex.I • realToComplex (matIm Ω11) := by
        conv_lhs => rw [mat_eq_re_add_I_im Ω11]
        rw [realToComplex_add]
        abel
      have hY11pos : (matIm Ω11).PosDef := by
        rw [hY11_eq]
        have h := hYpos.conjTranspose_mul_mul_same hW1inj
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
      have hmid11 := det_posDef_le_norm_det_add_I (matRe Ω11 + Smat) (matIm Ω11)
        hS0symm11 hY11pos
      have hbase11 : (matIm Ω11).det ≤ ‖(Ω11 + realToComplex Smat).det‖ := by
        have h := hmid11
        rw [← hΩ11_decomp] at h
        exact h
      have hfac11_ge : 1 ≤ ‖C₁₁C.det‖ := by
        dsimp [C₁₁C, C₁₁R]
        rw [realToComplex_det, Complex.norm_real, Real.norm_eq_abs, intToReal_det]
        rcases lt_or_gt_of_ne
            (show (C₁₁.det : ℝ) ≠ 0 from Int.cast_ne_zero.mpr hC11det) with hneg | hpos
        · have hneg' : C₁₁.det < 0 := by exact_mod_cast hneg
          have hle : (C₁₁.det : ℝ) ≤ -1 := by
            have hInt : C₁₁.det ≤ -1 := by omega
            exact_mod_cast hInt
          rw [abs_of_neg (lt_of_le_of_lt hle (by norm_num))]
          linarith
        · have hpos' : (0 : ℤ) < C₁₁.det := by exact_mod_cast hpos
          have hge : (1 : ℝ) ≤ (C₁₁.det : ℝ) := by
            have hInt : (1 : ℤ) ≤ C₁₁.det := by omega
            exact_mod_cast hInt
          rw [abs_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hge)]
          linarith
      have hC11norm : (matIm Ω11).det ≤ ‖(C₁₁C * Ω11 + D₁₁C).det‖ := by
        rw [hM11fac, Matrix.det_mul, norm_mul]
        exact le_trans hbase11 (le_mul_of_one_le_left (norm_nonneg _) hfac11_ge)
      have hnorm_ge : (matIm Ω11).det ≤ ‖(siegelM ΓR Ω₀).det‖ := by
        rw [hnorm_eq, hdet_sub]
        exact hC11norm
      have hdet_le_Y11 : (matIm (siegelAction ΓR Ω₀)).det ≤ Y.det / (matIm Ω11).det ^ 2 := by
        rw [det_imPart_siegelAction_eq hΓR hΩ₀]
        have hNpos : 0 < ‖(siegelM ΓR Ω₀).det‖ :=
          lt_of_lt_of_le hY11pos.det_pos hnorm_ge
        have hsq : (matIm Ω11).det ^ 2 ≤ ‖(siegelM ΓR Ω₀).det‖ ^ 2 :=
          pow_le_pow_left₀ hY11pos.det_pos.le hnorm_ge 2
        rw [div_le_div_iff₀ (pow_pos hNpos 2) (pow_pos hY11pos.det_pos 2)]
        exact mul_le_mul_of_nonneg_left hsq hYpos.det_pos.le
      have hY11_eq' : matIm Ω11 = W₁Rᵀ * Y * W₁R := hY11_eq
      have hW1mul : Function.Injective W₁R.mulVec := hW1inj
      have hW1int : ∃ I : Fin r ↪o Fin s, (W₁.submatrix I id).det ≠ 0 := by
        obtain ⟨I0, hI0⟩ :=
          exists_orderEmb_det_ne_zero_of_mulVec_injective (intToReal W₁) (by simpa [W₁R] using hW1mul)
        refine ⟨I0, ?_⟩
        have hsub : (intToReal W₁).submatrix I0 id = intToReal (W₁.submatrix I0 id) :=
          (intToReal_submatrix W₁ I0 id).symm
        rw [hsub, intToReal_det] at hI0
        exact Int.cast_ne_zero.mp hI0
      obtain ⟨I0, hI0bound⟩ := det_submatrix_unit_upper_ldlt L₀ y hLdiag hLtri hypos W₁ hW1int
      have hI0bound' : ∏ i, y (I0 i) ≤ (matIm Ω11).det := by
        simpa [hY11_eq', Y, W₁R, hΩim] using hI0bound
      have hPIpos : 0 < ∏ i, y (I0 i) :=
        Finset.prod_pos (fun i _ => hypos (I0 i))
      have hPI_le_sq : (∏ i, y (I0 i)) ^ 2 ≤ (matIm Ω11).det ^ 2 :=
        pow_le_pow_left₀ hPIpos.le hI0bound' 2
      have hdiv_bound : Y.det / (matIm Ω11).det ^ 2 ≤
          Y.det / (∏ i, y (I0 i)) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hY11pos.det_pos 2) (pow_pos hPIpos 2)]
        exact mul_le_mul_of_nonneg_left hPI_le_sq hYpos.det_pos.le
      have hratio := prod_ratio_le_rpow_two I0 hy
      calc
        (matIm (siegelAction ΓR Ω₀)).det ≤ Y.det / (matIm Ω11).det ^ 2 := hdet_le_Y11
        _ ≤ Y.det / (∏ i, y (I0 i)) ^ 2 := hdiv_bound
        _ = (∏ i, y i) / (∏ i, y (I0 i)) ^ 2 := by rw [hdetY]
        _ ≤ (2 : ℝ) ^ (((s - r : ℕ) : ℝ) * My + (r : ℝ) * my) := hratio

theorem log2_det_imPart_siegelAction_le_sharp {s : ℕ} (hs : 1 ≤ s)
    (A B C D : Matrix (Fin s) (Fin s) ℤ)
    (hΓ : IsSymplectic (fromBlocks A B C D))
    (Ω₀ : Matrix (Fin s) (Fin s) ℂ) (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (L₀ : Matrix (Fin s) (Fin s) ℝ) (y : Fin s → ℝ)
    (hLdiag : ∀ i, L₀ i i = 1)
    (hLtri : ∀ i j : Fin s, j < i → L₀ i j = 0)
    (hΩim : matIm Ω₀ = L₀ᵀ * diagonal y * L₀)
    (my My : ℝ)
    (hy : ∀ i, (2 : ℝ) ^ (-my) ≤ y i ∧ y i ≤ (2 : ℝ) ^ My) :
    Real.logb 2 (matIm (siegelAction (intToReal (fromBlocks A B C D)) Ω₀)).det ≤
      ((s - (intToRat C).rank : ℕ) : ℝ) * My + ((intToRat C).rank : ℝ) * my := by
  have hle := det_imPart_siegelAction_le_sharp hs A B C D hΓ Ω₀ hΩ₀ L₀ y
    hLdiag hLtri hΩim my My hy
  have hypos : ∀ i, 0 < y i := fun i =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hy i).1
  have hdetY : (matIm Ω₀).det = ∏ i, y i := by
    have hLdet : L₀.det = 1 := by
      have hup : L₀.IsUpperTriangular := fun i j h => hLtri i j h
      rw [Matrix.det_of_isUpperTriangular hup]
      simp [hLdiag]
    rw [hΩim, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_diagonal, hLdet]
    simp
  have hdetpos : 0 < (matIm (siegelAction (intToReal (fromBlocks A B C D)) Ω₀)).det :=
    (isSiegelUpperHalf_siegelAction (isSymplectic_map (Int.castRingHom ℝ) hΓ) hΩ₀).2.det_pos
  have := Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hdetpos |>.mpr hle
  simpa using this

theorem log2_det_imPart_siegelAction_le {s : ℕ} (hs : 1 ≤ s)
    (A B C D : Matrix (Fin s) (Fin s) ℤ)
    (hΓ : IsSymplectic (fromBlocks A B C D))
    (Ω₀ : Matrix (Fin s) (Fin s) ℂ) (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (L₀ : Matrix (Fin s) (Fin s) ℝ) (y : Fin s → ℝ)
    (hLdiag : ∀ i, L₀ i i = 1)
    (hLtri : ∀ i j : Fin s, j < i → L₀ i j = 0)
    (hΩim : matIm Ω₀ = L₀ᵀ * diagonal y * L₀)
    (my My : ℝ)
    (hy : ∀ i, (2 : ℝ) ^ (-my) ≤ y i ∧ y i ≤ (2 : ℝ) ^ My) :
    Real.logb 2 (matIm (siegelAction (intToReal (fromBlocks A B C D)) Ω₀)).det ≤
      ((s - (intToRat C).rank : ℕ) : ℝ) * My + ((intToRat C).rank : ℝ) * my +
        (if ((intToRat C).rank = 0 ∨ (intToRat C).rank = s) then 0
         else 2 * ((s - (intToRat C).rank : ℕ) : ℝ) *
           Real.logb 2 ((s : ℝ) * ((s : ℝ) + 7) /
             (8 * ((s - (intToRat C).rank : ℕ) : ℝ)))) := by
  have hsharp := log2_det_imPart_siegelAction_le_sharp hs A B C D hΓ Ω₀ hΩ₀ L₀ y
    hLdiag hLtri hΩim my My hy
  refine le_trans hsharp ?_
  set r := (intToRat C).rank with hr
  have hr_le : r ≤ s := by
    have h := (symplectic_block_normal_form hs A B C D hΓ).1
    simpa [hr] using h
  by_cases hcase : r = 0 ∨ r = s
  · simp [hcase]
  · have hne0 : r ≠ 0 := fun h => hcase (Or.inl h)
    have hnes : r ≠ s := fun h => hcase (Or.inr h)
    have hr1 : 1 ≤ r := by omega
    have hrlt : r < s := lt_of_le_of_ne hr_le hnes
    have hsr : 0 < s - r := by omega
    have hratio_ge : 1 ≤ (s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((s - r : ℕ) : ℝ))]
      have hs2 : (2 : ℝ) ≤ s := by
        have h2 : 2 ≤ s := by omega
        exact_mod_cast h2
      have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have hle_r : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hr_le
      have hcast : ((s - r : ℕ) : ℝ) = (s : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub hr_le]
      rw [hcast]
      have hmul : (0 : ℝ) ≤ ((s : ℝ) - 2) * ((s : ℝ) + 1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hmul, hs2, hr1R]
    have hlog_nonneg : 0 ≤ Real.logb 2 ((s : ℝ) * ((s : ℝ) + 7) /
        (8 * ((s - r : ℕ) : ℝ))) :=
      Real.logb_nonneg (by norm_num) hratio_ge
    have hextra : 0 ≤ if (r = 0 ∨ r = s) then 0
        else 2 * ((s - r : ℕ) : ℝ) *
          Real.logb 2 ((s : ℝ) * ((s : ℝ) + 7) / (8 * ((s - r : ℕ) : ℝ))) := by
      rw [ite_eq_right hcase]
      exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hlog_nonneg
    have := add_le_add_left hextra (((s - r : ℕ) : ℝ) * My + (r : ℝ) * my)
    simpa [hr] using this

theorem log2_det_imPart_siegelAction_le_sup {s : ℕ} (hs : 1 ≤ s)
    (A B C D : Matrix (Fin s) (Fin s) ℤ)
    (hΓ : IsSymplectic (fromBlocks A B C D))
    (Ω₀ : Matrix (Fin s) (Fin s) ℂ) (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (L₀ : Matrix (Fin s) (Fin s) ℝ) (y : Fin s → ℝ)
    (hLdiag : ∀ i, L₀ i i = 1)
    (hLtri : ∀ i j : Fin s, j < i → L₀ i j = 0)
    (hΩim : matIm Ω₀ = L₀ᵀ * diagonal y * L₀)
    (my My : ℝ)
    (hy : ∀ i, (2 : ℝ) ^ (-my) ≤ y i ∧ y i ≤ (2 : ℝ) ^ My) :
    Real.logb 2 (matIm (siegelAction (intToReal (fromBlocks A B C D)) Ω₀)).det ≤
      (Finset.range (s + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos s)⟩
        (fun r => detBoundTerm s my My r) := by
  have hle := log2_det_imPart_siegelAction_le hs A B C D hΓ Ω₀ hΩ₀ L₀ y
    hLdiag hLtri hΩim my My hy
  have hr_le : (intToRat C).rank ≤ s :=
    (symplectic_block_normal_form hs A B C D hΓ).1
  have hmem : (intToRat C).rank ∈ Finset.range (s + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le)
  exact le_trans hle
    (Finset.le_sup' (s := Finset.range (s + 1))
      (f := fun r => detBoundTerm s my My r) hmem)

end SiegelGeomP1
