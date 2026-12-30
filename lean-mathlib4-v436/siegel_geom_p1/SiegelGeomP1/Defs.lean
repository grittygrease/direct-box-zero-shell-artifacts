import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

/-!
# Shared Definitions for `SiegelGeomP1`

Core definitions for the symplectic group `Sp_{2s}(ℤ)` / `Sp_{2s}(ℝ)`, the Siegel upper
half-space `ℍ_s`, and the Möbius action `Γ · Ω = (A Ω + B)(C Ω + D)⁻¹`.
-/

namespace SiegelGeomP1

open Matrix
open scoped ComplexOrder

/-- Standard `2s × 2s` symplectic form `J = [[0, I_s], [-I_s, 0]]` over a commutative ring `R`. -/
def sympJ (R : Type*) [CommRing R] (s : ℕ) : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R :=
  fromBlocks 0 1 (-1) 0

/-- Membership in `Sp_{2s}(R)`: `Γᵀ * J * Γ = J`. -/
def IsSymplectic {R : Type*} [CommRing R] {s : ℕ}
    (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) : Prop :=
  Γᵀ * sympJ R s * Γ = sympJ R s

/-- Explicit symplectic inverse `Γ⁻¹ = -J Γᵀ J`. -/
def sympInv {R : Type*} [CommRing R] {s : ℕ}
    (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R :=
  -sympJ R s * Γᵀ * sympJ R s

lemma sympJ_transpose (R : Type*) [CommRing R] (s : ℕ) :
    (sympJ R s)ᵀ = -sympJ R s := by
  simp [sympJ, fromBlocks_transpose, fromBlocks_neg]

lemma sympJ_sq (R : Type*) [CommRing R] (s : ℕ) :
    sympJ R s * sympJ R s = -1 := by
  unfold sympJ
  rw [fromBlocks_multiply]
  ext i j
  cases i <;> cases j <;> simp [fromBlocks, Matrix.one_apply]

lemma neg_sympJ_mul_sympJ (R : Type*) [CommRing R] (s : ℕ) :
    (-sympJ R s) * sympJ R s = 1 := by
  rw [neg_mul, sympJ_sq, neg_neg]

lemma sympJ_mul_neg_sympJ (R : Type*) [CommRing R] (s : ℕ) :
    sympJ R s * (-sympJ R s) = 1 := by
  rw [mul_neg, sympJ_sq, neg_neg]

lemma sympJ_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : ℕ) :
    (sympJ R s).map f = sympJ S s := by
  ext i j
  cases i <;> cases j <;> simp [sympJ, fromBlocks, Matrix.one_apply]

lemma isSymplectic_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hΓ : IsSymplectic Γ) :
    IsSymplectic (Γ.map f) := by
  unfold IsSymplectic at hΓ ⊢
  have h1 : (Γᵀ * sympJ R s * Γ).map f = (sympJ R s).map f := congrArg (Matrix.map · f) hΓ
  rw [Matrix.map_mul, Matrix.map_mul, sympJ_map] at h1
  simpa [Matrix.transpose_map] using h1

lemma sympInv_mul {R : Type*} [CommRing R] {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hΓ : IsSymplectic Γ) :
    sympInv Γ * Γ = 1 := by
  unfold sympInv IsSymplectic at *
  calc
    (-sympJ R s * Γᵀ * sympJ R s) * Γ
        = (-sympJ R s) * (Γᵀ * sympJ R s * Γ) := by simp [Matrix.mul_assoc]
    _ = (-sympJ R s) * sympJ R s := by rw [hΓ]
    _ = 1 := neg_sympJ_mul_sympJ R s

lemma mul_sympInv {R : Type*} [CommRing R] {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hΓ : IsSymplectic Γ) :
    Γ * sympInv Γ = 1 :=
  mul_eq_one_comm.mp (sympInv_mul hΓ)

lemma isSymplectic_transpose {R : Type*} [CommRing R] {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hΓ : IsSymplectic Γ) :
    IsSymplectic Γᵀ := by
  unfold IsSymplectic
  have h1 : Γ * sympInv Γ = 1 := mul_sympInv hΓ
  unfold sympInv at h1
  have h2 := congrArg (fun M => M * sympJ R s) h1
  simp only [Matrix.mul_assoc, sympJ_sq, Matrix.mul_neg, Matrix.mul_one, one_mul] at h2
  have h3 := congrArg (fun M => -M) h2
  simpa [Matrix.mul_assoc] using h3

lemma isSymplectic_row_iff {R : Type*} [CommRing R] {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} :
    IsSymplectic Γ ↔ Γ * sympJ R s * Γᵀ = sympJ R s := by
  constructor
  · intro h
    have ht := isSymplectic_transpose h
    unfold IsSymplectic at ht
    simpa [transpose_transpose] using ht
  · intro h
    have h' : IsSymplectic Γᵀ := by unfold IsSymplectic; simpa [transpose_transpose] using h
    have ht := isSymplectic_transpose h'
    simpa [transpose_transpose] using ht

lemma isSymplectic_one (R : Type*) [CommRing R] (s : ℕ) :
    IsSymplectic (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) := by
  simp [IsSymplectic]

lemma isSymplectic_sympJ (R : Type*) [CommRing R] (s : ℕ) :
    IsSymplectic (sympJ R s) := by
  unfold IsSymplectic
  rw [sympJ_transpose, neg_sympJ_mul_sympJ, one_mul]

lemma isSymplectic_mul {R : Type*} [CommRing R] {s : ℕ}
    {Γ₁ Γ₂ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R}
    (h₁ : IsSymplectic Γ₁) (h₂ : IsSymplectic Γ₂) :
    IsSymplectic (Γ₁ * Γ₂) := by
  unfold IsSymplectic at *
  calc
    (Γ₁ * Γ₂)ᵀ * sympJ R s * (Γ₁ * Γ₂)
        = Γ₂ᵀ * (Γ₁ᵀ * sympJ R s * Γ₁) * Γ₂ := by
          rw [transpose_mul]; simp [Matrix.mul_assoc]
    _ = Γ₂ᵀ * sympJ R s * Γ₂ := by rw [h₁]
    _ = sympJ R s := h₂

lemma isSymplectic_sympInv {R : Type*} [CommRing R] {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hΓ : IsSymplectic Γ) :
    IsSymplectic (sympInv Γ) := by
  unfold sympInv
  have h1 : IsSymplectic (-sympJ R s) := by
    unfold IsSymplectic
    simp [sympJ_transpose, sympJ_sq]
  exact isSymplectic_mul (isSymplectic_mul h1 (isSymplectic_transpose hΓ)) (isSymplectic_sympJ R s)

lemma isSymplectic_fromBlocks_row_iff {R : Type*} [CommRing R] {s : ℕ}
    (A B C D : Matrix (Fin s) (Fin s) R) :
    IsSymplectic (fromBlocks A B C D) ↔
      A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ ∧ A * Dᵀ - B * Cᵀ = 1 := by
  rw [isSymplectic_row_iff]
  simp only [sympJ, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add, fromBlocks_inj]
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h1)
    · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h4)
    · simpa [sub_eq_add_neg, add_comm] using h2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [neg_mul, h1]; abel
    · simpa [sub_eq_add_neg, add_comm] using h3
    · have h3t := congrArg Matrix.transpose h3
      simp only [transpose_sub, transpose_mul, transpose_transpose, transpose_one] at h3t
      have : C * Bᵀ - D * Aᵀ = -1 := by rw [← h3t]; abel
      simpa [sub_eq_add_neg, add_comm] using this
    · rw [neg_mul, h2]; abel

lemma isSymplectic_blockDiag_invTranspose {R : Type*} [CommRing R] {s : ℕ}
    (U V : Matrix (Fin s) (Fin s) R) (hUV : U * Vᵀ = 1) :
    IsSymplectic (fromBlocks U 0 0 V) := by
  rw [isSymplectic_fromBlocks_row_iff]
  simp [hUV]

lemma isSymplectic_fromBlocks_col_iff {R : Type*} [CommRing R] {s : ℕ}
    (A B C D : Matrix (Fin s) (Fin s) R) :
    IsSymplectic (fromBlocks A B C D) ↔
      Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 := by
  unfold IsSymplectic
  simp only [sympJ, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add, fromBlocks_inj]
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h1)
    · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h4)
    · simpa [sub_eq_add_neg, add_comm] using h2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [neg_mul, h1]; abel
    · simpa [sub_eq_add_neg, add_comm] using h3
    · have h3t := congrArg Matrix.transpose h3
      simp only [transpose_sub, transpose_mul, transpose_transpose, transpose_one] at h3t
      have : Bᵀ * C - Dᵀ * A = -1 := by rw [← h3t]; abel
      simpa [sub_eq_add_neg, add_comm] using this
    · rw [neg_mul, h2]; abel

/-- Real part of a complex matrix. -/
def matRe {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℝ :=
  M.map Complex.re

/-- Imaginary part of a complex matrix. -/
def matIm {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℝ :=
  M.map Complex.im

/-- Lift a real matrix into a complex matrix. -/
def realToComplex {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℂ :=
  M.map Complex.ofRealHom

/-- Lift an integer matrix into a real matrix. -/
def intToReal {m n : Type*} (M : Matrix m n ℤ) : Matrix m n ℝ :=
  M.map (Int.castRingHom ℝ)

/-- Lift an integer matrix into a complex matrix. -/
def intToComplex {m n : Type*} (M : Matrix m n ℤ) : Matrix m n ℂ :=
  M.map (Int.castRingHom ℂ)

lemma realToComplex_intToReal {m n : Type*} (M : Matrix m n ℤ) :
    realToComplex (intToReal M) = intToComplex M := by
  ext i j
  simp [realToComplex, intToReal, intToComplex]

lemma matRe_add {m n : Type*} (A B : Matrix m n ℂ) :
    matRe (A + B) = matRe A + matRe B := by
  ext i j; simp [matRe]

lemma matIm_add {m n : Type*} (A B : Matrix m n ℂ) :
    matIm (A + B) = matIm A + matIm B := by
  ext i j; simp [matIm]

lemma matRe_sub {m n : Type*} (A B : Matrix m n ℂ) :
    matRe (A - B) = matRe A - matRe B := by
  ext i j; simp [matRe]

lemma matIm_sub {m n : Type*} (A B : Matrix m n ℂ) :
    matIm (A - B) = matIm A - matIm B := by
  ext i j; simp [matIm]

lemma mat_eq_re_add_I_im {m n : Type*} (M : Matrix m n ℂ) :
    M = realToComplex (matRe M) + Complex.I • realToComplex (matIm M) := by
  ext i j
  change M i j = (M i j).re + Complex.I * (M i j).im
  rw [mul_comm, Complex.re_add_im]

lemma matRe_realToComplex {m n : Type*} (A : Matrix m n ℝ) :
    matRe (realToComplex A) = A := by
  ext i j; simp [matRe, realToComplex]

lemma matIm_realToComplex {m n : Type*} (A : Matrix m n ℝ) :
    matIm (realToComplex A) = 0 := by
  ext i j; simp [matIm, realToComplex]

lemma matRe_mul_real_left {m k n : Type*} [Fintype k] (A : Matrix m k ℝ) (B : Matrix k n ℂ) :
    matRe (realToComplex A * B) = A * matRe B := by
  ext i j
  change (∑ l : k, (A i l : ℂ) * B l j).re = ∑ l : k, A i l * (B l j).re
  rw [show (∑ l : k, (A i l : ℂ) * B l j).re = ∑ l : k, ((A i l : ℂ) * B l j).re by
    exact map_sum Complex.reAddGroupHom _ _]
  refine Finset.sum_congr rfl fun l _ => by simp

lemma matIm_mul_real_left {m k n : Type*} [Fintype k] (A : Matrix m k ℝ) (B : Matrix k n ℂ) :
    matIm (realToComplex A * B) = A * matIm B := by
  ext i j
  change (∑ l : k, (A i l : ℂ) * B l j).im = ∑ l : k, A i l * (B l j).im
  rw [show (∑ l : k, (A i l : ℂ) * B l j).im = ∑ l : k, ((A i l : ℂ) * B l j).im by
    exact map_sum Complex.imAddGroupHom _ _]
  refine Finset.sum_congr rfl fun l _ => by simp

lemma matRe_mul_real_right {m k n : Type*} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k n ℝ) :
    matRe (A * realToComplex B) = matRe A * B := by
  ext i j
  change (∑ l : k, A i l * (B l j : ℂ)).re = ∑ l : k, (A i l).re * B l j
  rw [show (∑ l : k, A i l * (B l j : ℂ)).re = ∑ l : k, (A i l * (B l j : ℂ)).re by
    exact map_sum Complex.reAddGroupHom _ _]
  refine Finset.sum_congr rfl fun l _ => by simp

lemma matIm_mul_real_right {m k n : Type*} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k n ℝ) :
    matIm (A * realToComplex B) = matIm A * B := by
  ext i j
  change (∑ l : k, A i l * (B l j : ℂ)).im = ∑ l : k, (A i l).im * B l j
  rw [show (∑ l : k, A i l * (B l j : ℂ)).im = ∑ l : k, (A i l * (B l j : ℂ)).im by
    exact map_sum Complex.imAddGroupHom _ _]
  refine Finset.sum_congr rfl fun l _ => by simp

lemma matRe_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    matRe Aᴴ = (matRe A)ᵀ := by
  ext i j; simp [matRe, Matrix.conjTranspose_apply]

lemma matIm_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    matIm Aᴴ = -(matIm A)ᵀ := by
  ext i j; simp [matIm, Matrix.conjTranspose_apply]

lemma matRe_transpose {m n : Type*} (A : Matrix m n ℂ) :
    matRe Aᵀ = (matRe A)ᵀ := by
  ext i j; simp [matRe]

lemma matIm_transpose {m n : Type*} (A : Matrix m n ℂ) :
    matIm Aᵀ = (matIm A)ᵀ := by
  ext i j; simp [matIm]

lemma realToComplex_add {m n : Type*} (A B : Matrix m n ℝ) :
    realToComplex (A + B) = realToComplex A + realToComplex B := by
  ext i j; simp [realToComplex]

lemma realToComplex_sub {m n : Type*} (A B : Matrix m n ℝ) :
    realToComplex (A - B) = realToComplex A - realToComplex B := by
  ext i j; simp [realToComplex]

lemma realToComplex_transpose {m n : Type*} (A : Matrix m n ℝ) :
    realToComplex Aᵀ = (realToComplex A)ᵀ := by
  ext i j; simp [realToComplex]

lemma realToComplex_conjTranspose {m n : Type*} (A : Matrix m n ℝ) :
    (realToComplex A)ᴴ = realToComplex Aᵀ := by
  ext i j; simp [realToComplex, Matrix.conjTranspose_apply]

lemma realToComplex_mul {m k n : Type*} [Fintype k] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    realToComplex (A * B) = realToComplex A * realToComplex B :=
  Matrix.map_mul

lemma realToComplex_one {n : Type*} [DecidableEq n] :
    realToComplex (1 : Matrix n n ℝ) = 1 := by
  ext i j; simp [realToComplex, Matrix.one_apply]

lemma realToComplex_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (realToComplex A).det = (A.det : ℂ) :=
  (Complex.ofRealHom.map_det A).symm

lemma realToComplex_inv {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    realToComplex A⁻¹ = (realToComplex A)⁻¹ := by
  by_cases h : IsUnit A.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← realToComplex_mul, Matrix.mul_nonsing_inv A h, realToComplex_one]
  · have hC : ¬ IsUnit (realToComplex A).det := by
      intro hc
      apply h
      rw [realToComplex_det] at hc
      exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mp (isUnit_iff_ne_zero.mp hc))
    have h1 : A⁻¹ = 0 := by rw [Matrix.nonsing_inv_apply_not_isUnit A h]
    have h2 : (realToComplex A)⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_apply_not_isUnit (realToComplex A) hC]
    rw [h1, h2]; ext i j; simp [realToComplex]

/-- Membership in the Siegel upper half-space `ℍ_s`: `X` real symmetric, `Y` real SPD. -/
def IsSiegelUpperHalf {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) : Prop :=
  (matRe Ω).IsSymm ∧ (matIm Ω).PosDef

lemma IsSiegelUpperHalf.transpose {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) : Ωᵀ = Ω := by
  ext i j
  have hr : (matRe Ω) j i = (matRe Ω) i j := congrFun (congrFun hΩ.1 i) j
  have hi : (matIm Ω) j i = (matIm Ω) i j := congrFun (congrFun hΩ.2.1 i) j
  exact Complex.ext hr hi

/-- Numerator block `A Ω + B`. -/
def siegelN {s : ℕ} (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  realToComplex Γ.toBlocks₁₁ * Ω + realToComplex Γ.toBlocks₁₂

/-- Denominator block `C Ω + D`. -/
def siegelM {s : ℕ} (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  realToComplex Γ.toBlocks₂₁ * Ω + realToComplex Γ.toBlocks₂₂

/-- Möbius action `Γ · Ω = (A Ω + B)(C Ω + D)⁻¹` on complex `s × s` matrices. -/
noncomputable def siegelAction {s : ℕ} (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  siegelN Γ Ω * (siegelM Γ Ω)⁻¹

lemma realToComplex_sympJ (s : ℕ) :
    realToComplex (sympJ ℝ s) = sympJ ℂ s :=
  sympJ_map Complex.ofRealHom s

/-- Complex Hermitian quadratic form expansion for a real symmetric matrix `Y`. -/
lemma star_dotProduct_realToComplex_mulVec {s : ℕ}
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.IsSymm) (v : Fin s → ℂ) :
    star v ⬝ᵥ (realToComplex Y).mulVec v =
      (((fun i => (v i).re) ⬝ᵥ Y.mulVec (fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ Y.mulVec (fun i => (v i).im) : ℝ) : ℂ) := by
  let a : Fin s → ℝ := fun i => (v i).re
  let b : Fin s → ℝ := fun i => (v i).im
  apply Complex.ext
  · change (∑ i : Fin s, starRingEnd ℂ (v i) * ∑ j : Fin s, (Y i j : ℂ) * v j).re =
      a ⬝ᵥ Y.mulVec a + b ⬝ᵥ Y.mulVec b
    rw [show (∑ i : Fin s, starRingEnd ℂ (v i) * ∑ j : Fin s, (Y i j : ℂ) * v j).re =
      ∑ i : Fin s, (starRingEnd ℂ (v i) * ∑ j : Fin s, (Y i j : ℂ) * v j).re from
      map_sum Complex.reAddGroupHom _ _]
    simp only [dotProduct, Matrix.mulVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im,
        show (∑ j : Fin s, (Y i j : ℂ) * v j).re = ∑ j : Fin s, ((Y i j : ℂ) * v j).re from
          map_sum Complex.reAddGroupHom _ _,
        show (∑ j : Fin s, (Y i j : ℂ) * v j).im = ∑ j : Fin s, ((Y i j : ℂ) * v j).im from
          map_sum Complex.imAddGroupHom _ _,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [a, b]
  · change (∑ i : Fin s, starRingEnd ℂ (v i) * ∑ j : Fin s, (Y i j : ℂ) * v j).im = 0
    rw [show (∑ i : Fin s, starRingEnd ℂ (v i) * ∑ j : Fin s, (Y i j : ℂ) * v j).im =
      ∑ i : Fin s, (starRingEnd ℂ (v i) * ∑ j : Fin s, (Y i j : ℂ) * v j).im from
      map_sum Complex.imAddGroupHom _ _]
    have hstep :
        ∑ i : Fin s, (starRingEnd ℂ (v i) * ∑ j : Fin s, (Y i j : ℂ) * v j).im =
          ∑ i : Fin s, ∑ j : Fin s, (a i * (Y i j * b j) - b i * (Y i j * a j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im,
          show (∑ j : Fin s, (Y i j : ℂ) * v j).re = ∑ j : Fin s, ((Y i j : ℂ) * v j).re from
            map_sum Complex.reAddGroupHom _ _,
          show (∑ j : Fin s, (Y i j : ℂ) * v j).im = ∑ j : Fin s, ((Y i j : ℂ) * v j).im from
            map_sum Complex.imAddGroupHom _ _,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [a, b]; ring
    rw [hstep]
    simp_rw [Finset.sum_sub_distrib]
    have hswap : ∑ i : Fin s, ∑ j : Fin s, b i * (Y i j * a j) =
        ∑ i : Fin s, ∑ j : Fin s, a i * (Y i j * b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : Y j i = Y i j := congrFun (congrFun hY i) j
      rw [hij]; ring
    rw [hswap, sub_self]

/-- Fundamental identity: for `Γ ∈ Sp_{2s}(ℝ)` and symmetric `Ω`,
`Mᴴ N - Nᴴ M = 2i Im(Ω)`. -/
lemma siegel_N_M_hermitian_id {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩt : Ωᵀ = Ω) :
    (siegelM Γ Ω)ᴴ * siegelN Γ Ω - (siegelN Γ Ω)ᴴ * siegelM Γ Ω =
      (2 * Complex.I) • realToComplex (matIm Ω) := by
  let A := realToComplex Γ.toBlocks₁₁
  let B := realToComplex Γ.toBlocks₁₂
  let C := realToComplex Γ.toBlocks₂₁
  let D := realToComplex Γ.toBlocks₂₂
  have hcol : Γ.toBlocks₁₁ᵀ * Γ.toBlocks₂₁ = Γ.toBlocks₂₁ᵀ * Γ.toBlocks₁₁ ∧
              Γ.toBlocks₁₂ᵀ * Γ.toBlocks₂₂ = Γ.toBlocks₂₂ᵀ * Γ.toBlocks₁₂ ∧
              Γ.toBlocks₁₁ᵀ * Γ.toBlocks₂₂ - Γ.toBlocks₂₁ᵀ * Γ.toBlocks₁₂ = 1 :=
    (isSymplectic_fromBlocks_col_iff
      Γ.toBlocks₁₁ Γ.toBlocks₁₂ Γ.toBlocks₂₁ Γ.toBlocks₂₂).mp (by rwa [fromBlocks_toBlocks])
  have hAC : Cᴴ * A = Aᴴ * C := by
    simp only [A, C, realToComplex_conjTranspose, ← realToComplex_mul, hcol.1]
  have hBD : Dᴴ * B = Bᴴ * D := by
    simp only [B, D, realToComplex_conjTranspose, ← realToComplex_mul, hcol.2.1]
  have hAD_CB : Aᴴ * D - Cᴴ * B = 1 := by
    simp only [A, B, C, D, realToComplex_conjTranspose, ← realToComplex_mul,
      ← realToComplex_sub, hcol.2.2, realToComplex_one]
  have hDA_BC : Dᴴ * A - Bᴴ * C = 1 := by
    have ht := congrArg Matrix.conjTranspose hAD_CB
    simpa [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one] using ht
  have hΩ_sub : Ω - Ωᴴ = (2 * Complex.I) • realToComplex (matIm Ω) := by
    ext i j
    have hij : Ω j i = Ω i j := congrFun (congrFun hΩt i) j
    simp [Matrix.conjTranspose_apply, hij, realToComplex, matIm]
    apply Complex.ext <;> simp; ring
  change (C * Ω + D)ᴴ * (A * Ω + B) - (A * Ω + B)ᴴ * (C * Ω + D) =
    (2 * Complex.I) • realToComplex (matIm Ω)
  have hexp :
      (C * Ω + D)ᴴ * (A * Ω + B) - (A * Ω + B)ᴴ * (C * Ω + D) =
        Ωᴴ * (Cᴴ * A - Aᴴ * C) * Ω + (Dᴴ * B - Bᴴ * D) +
        (Dᴴ * A - Bᴴ * C) * Ω - Ωᴴ * (Aᴴ * D - Cᴴ * B) := by
    simp only [conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hexp, hAC, hBD, hAD_CB, hDA_BC]
  simp [hΩ_sub]

/-- Invertibility of `C Ω + D` for every `Γ ∈ Sp_{2s}(ℝ)` and `Ω ∈ ℍ_s`. -/
lemma isUnit_siegelM {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : IsSiegelUpperHalf Ω) :
    IsUnit (siegelM Γ Ω) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hid := siegel_N_M_hermitian_id hΓ hΩ.transpose
  have hquad := congrArg (fun M => star v ⬝ᵥ M.mulVec v) hid
  have hlhs :
      star v ⬝ᵥ ((siegelM Γ Ω)ᴴ * siegelN Γ Ω - (siegelN Γ Ω)ᴴ * siegelM Γ Ω).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero, dotProduct_zero, sub_zero,
        Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, hv, star_zero,
        zero_dotProduct]
  rw [hlhs, Matrix.smul_mulVec, dotProduct_smul] at hquad
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hY0 : star v ⬝ᵥ (realToComplex (matIm Ω)).mulVec v = 0 :=
    (smul_eq_zero.mp hquad.symm).resolve_left h2I
  have hY0sym : (matIm Ω).IsSymm := by
    rw [Matrix.IsSymm]; simpa [Matrix.IsHermitian] using hΩ.2.1
  rw [star_dotProduct_realToComplex_mulVec hY0sym v] at hY0
  have hre : (fun i => (v i).re) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).im) = 0 := by
    exact_mod_cast hY0
  have ha_nn : 0 ≤ (fun i => (v i).re) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).re) := by
    simpa using hΩ.2.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hb_nn : 0 ≤ (fun i => (v i).im) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).im) := by
    simpa using hΩ.2.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
  have ha0 : (fun i => (v i).re) = 0 := by
    by_contra hne
    have hpos : 0 < (fun i => (v i).re) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).re) := by
      simpa using hΩ.2.dotProduct_mulVec_pos hne
    linarith
  have hb0 : (fun i => (v i).im) = 0 := by
    by_contra hne
    have hpos : 0 < (fun i => (v i).im) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).im) := by
      simpa using hΩ.2.dotProduct_mulVec_pos hne
    linarith
  apply hv_ne
  ext i
  exact Complex.ext (congrFun ha0 i) (congrFun hb0 i)

/-- Symmetry of `Γ · Ω` for `Γ ∈ Sp_{2s}(ℝ)` and `Ω ∈ ℍ_s`. -/
lemma siegelAction_transpose {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : IsSiegelUpperHalf Ω) :
    (siegelAction Γ Ω)ᵀ = siegelAction Γ Ω := by
  have hMd : IsUnit (siegelM Γ Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siegelM hΓ hΩ)
  let A := realToComplex Γ.toBlocks₁₁
  let B := realToComplex Γ.toBlocks₁₂
  let C := realToComplex Γ.toBlocks₂₁
  let D := realToComplex Γ.toBlocks₂₂
  have hcol : Γ.toBlocks₁₁ᵀ * Γ.toBlocks₂₁ = Γ.toBlocks₂₁ᵀ * Γ.toBlocks₁₁ ∧
              Γ.toBlocks₁₂ᵀ * Γ.toBlocks₂₂ = Γ.toBlocks₂₂ᵀ * Γ.toBlocks₁₂ ∧
              Γ.toBlocks₁₁ᵀ * Γ.toBlocks₂₂ - Γ.toBlocks₂₁ᵀ * Γ.toBlocks₁₂ = 1 :=
    (isSymplectic_fromBlocks_col_iff
      Γ.toBlocks₁₁ Γ.toBlocks₁₂ Γ.toBlocks₂₁ Γ.toBlocks₂₂).mp (by rwa [fromBlocks_toBlocks])
  have hAC : Cᵀ * A = Aᵀ * C := by
    simp only [A, C, ← realToComplex_transpose, ← realToComplex_mul, hcol.1]
  have hBD : Dᵀ * B = Bᵀ * D := by
    simp only [B, D, ← realToComplex_transpose, ← realToComplex_mul, hcol.2.1]
  have hAD_CB : Aᵀ * D - Cᵀ * B = 1 := by
    simp only [A, B, C, D, ← realToComplex_transpose, ← realToComplex_mul,
      ← realToComplex_sub, hcol.2.2, realToComplex_one]
  have hDA_BC : Dᵀ * A - Bᵀ * C = 1 := by
    have ht := congrArg Matrix.transpose hAD_CB
    simpa [transpose_sub, transpose_mul, transpose_transpose, transpose_one] using ht
  have hMN_symm : (siegelM Γ Ω)ᵀ * siegelN Γ Ω = (siegelN Γ Ω)ᵀ * siegelM Γ Ω := by
    have hsub : (siegelM Γ Ω)ᵀ * siegelN Γ Ω - (siegelN Γ Ω)ᵀ * siegelM Γ Ω = 0 := by
      change (C * Ω + D)ᵀ * (A * Ω + B) - (A * Ω + B)ᵀ * (C * Ω + D) = 0
      have hexp :
          (C * Ω + D)ᵀ * (A * Ω + B) - (A * Ω + B)ᵀ * (C * Ω + D) =
            Ωᵀ * (Cᵀ * A - Aᵀ * C) * Ω + (Dᵀ * B - Bᵀ * D) +
            (Dᵀ * A - Bᵀ * C) * Ω - Ωᵀ * (Aᵀ * D - Cᵀ * B) := by
        simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      rw [hexp, hAC, hBD, hAD_CB, hDA_BC, hΩ.transpose]
      simp
    exact sub_eq_zero.mp hsub
  unfold siegelAction
  rw [transpose_mul, transpose_nonsing_inv]
  have hMt : IsUnit (siegelM Γ Ω)ᵀ.det := by simpa [det_transpose] using hMd
  calc
    (siegelM Γ Ω)ᵀ⁻¹ * (siegelN Γ Ω)ᵀ
        = (siegelM Γ Ω)ᵀ⁻¹ * ((siegelN Γ Ω)ᵀ * siegelM Γ Ω) * (siegelM Γ Ω)⁻¹ := by
          simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMd]
    _ = (siegelM Γ Ω)ᵀ⁻¹ * ((siegelM Γ Ω)ᵀ * siegelN Γ Ω) * (siegelM Γ Ω)⁻¹ := by
          rw [← hMN_symm]
    _ = siegelN Γ Ω * (siegelM Γ Ω)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMt, one_mul]

/-- Exact imaginary-part transformation law:
`Im(Γ · Ω) = ((C Ω + D)⁻¹)ᴴ · Im(Ω) · (C Ω + D)⁻¹` (as complex matrices). -/
lemma imPart_siegelAction_eq {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : IsSiegelUpperHalf Ω) :
    realToComplex (matIm (siegelAction Γ Ω)) =
      (siegelM Γ Ω)⁻¹ᴴ * realToComplex (matIm Ω) * (siegelM Γ Ω)⁻¹ := by
  have hMd : IsUnit (siegelM Γ Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siegelM hΓ hΩ)
  have hid := siegel_N_M_hermitian_id hΓ hΩ.transpose
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hdiff : siegelAction Γ Ω - (siegelAction Γ Ω)ᴴ =
      (2 * Complex.I) • realToComplex (matIm (siegelAction Γ Ω)) := by
    have ht := siegelAction_transpose hΓ hΩ
    ext i j
    have hij : siegelAction Γ Ω j i = siegelAction Γ Ω i j := congrFun (congrFun ht i) j
    simp [Matrix.conjTranspose_apply, hij, realToComplex, matIm]
    apply Complex.ext
    · simp
    · simp; ring
  have hmul : (siegelM Γ Ω)⁻¹ᴴ *
      ((siegelM Γ Ω)ᴴ * siegelN Γ Ω - (siegelN Γ Ω)ᴴ * siegelM Γ Ω) * (siegelM Γ Ω)⁻¹ =
      siegelAction Γ Ω - (siegelAction Γ Ω)ᴴ := by
    have hMhd : IsUnit (siegelM Γ Ω)ᴴ.det := by
      rw [det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (isUnit_iff_ne_zero.mp hMd))
    simp only [siegelAction, conjTranspose_mul, conjTranspose_nonsing_inv,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hMd, mul_one]
    rw [← Matrix.mul_assoc (siegelM Γ Ω)ᴴ⁻¹ (siegelM Γ Ω)ᴴ,
        Matrix.nonsing_inv_mul _ hMhd, one_mul]
  have heq : (2 * Complex.I) • realToComplex (matIm (siegelAction Γ Ω)) =
      (2 * Complex.I) • ((siegelM Γ Ω)⁻¹ᴴ * realToComplex (matIm Ω) * (siegelM Γ Ω)⁻¹) := by
    rw [← hdiff, ← hmul, hid, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_right_injective _ h2I heq

/-- The Möbius action preserves the Siegel upper half-space `ℍ_s`. -/
lemma isSiegelUpperHalf_siegelAction {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : IsSiegelUpperHalf Ω) :
    IsSiegelUpperHalf (siegelAction Γ Ω) := by
  have ht := siegelAction_transpose hΓ hΩ
  have hre : (matRe (siegelAction Γ Ω)).IsSymm := by
    rw [Matrix.IsSymm, ← matRe_transpose, ht]
  have hMd : IsUnit (siegelM Γ Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siegelM hΓ hΩ)
  have hMinv : IsUnit (siegelM Γ Ω)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, det_nonsing_inv]
    exact hMd.ringInverse
  have hposC : (realToComplex (matIm (siegelAction Γ Ω))).PosDef := by
    rw [imPart_siegelAction_eq hΓ hΩ]
    have hY0C : (realToComplex (matIm Ω)).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
      · rw [Matrix.IsHermitian, realToComplex_conjTranspose]
        have hT : (matIm Ω)ᵀ = matIm Ω := by simpa [Matrix.IsHermitian] using hΩ.2.1
        rw [hT]
      · intro v hv
        have hY0sym : (matIm Ω).IsSymm := by
          rw [Matrix.IsSymm]; simpa [Matrix.IsHermitian] using hΩ.2.1
        rw [star_dotProduct_realToComplex_mulVec hY0sym v]
        have hab : (fun i => (v i).re) ≠ 0 ∨ (fun i => (v i).im) ≠ 0 := by
          by_contra h
          push Not at h
          apply hv
          ext i
          exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
        have hpos : 0 < (fun i => (v i).re) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).re) +
            (fun i => (v i).im) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).im) := by
          rcases hab with ha | hb
          · have h1 : 0 < (fun i => (v i).re) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).re) := by
              simpa using hΩ.2.dotProduct_mulVec_pos ha
            have h2 : 0 ≤ (fun i => (v i).im) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).im) := by
              simpa using hΩ.2.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
            linarith
          · have h1 : 0 ≤ (fun i => (v i).re) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).re) := by
              simpa using hΩ.2.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
            have h2 : 0 < (fun i => (v i).im) ⬝ᵥ (matIm Ω).mulVec (fun i => (v i).im) := by
              simpa using hΩ.2.dotProduct_mulVec_pos hb
            linarith
        exact Complex.pos_iff.mpr ⟨by simpa using hpos, by simp⟩
    exact hY0C.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hMinv)
  refine ⟨hre, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, ← matIm_transpose, ht]
  · intro x hx
    have hxc : (fun i => (x i : ℂ)) ≠ 0 := fun h =>
      hx (by ext i; exact Complex.ofReal_eq_zero.mp (congrFun h i))
    have hp := hposC.dotProduct_mulVec_pos hxc
    have hcast : star (fun i => (x i : ℂ)) ⬝ᵥ
        (realToComplex (matIm (siegelAction Γ Ω))).mulVec (fun i => (x i : ℂ)) =
        ((x ⬝ᵥ (matIm (siegelAction Γ Ω)).mulVec x : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, realToComplex, map_apply, Complex.ofRealHom_eq_coe,
        Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofRealHom_eq_coe, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by simp
    rw [hcast] at hp
    exact (Complex.pos_iff.mp hp).1

/-- Exact determinant formula: `det Im(Γ · Ω) = det Im(Ω) / ‖det(C Ω + D)‖²`. -/
lemma det_imPart_siegelAction_eq {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : IsSiegelUpperHalf Ω) :
    (matIm (siegelAction Γ Ω)).det =
      (matIm Ω).det / ‖(siegelM Γ Ω).det‖ ^ 2 := by
  have hid := congrArg Matrix.det (imPart_siegelAction_eq hΓ hΩ)
  rw [realToComplex_det, det_mul, det_mul, det_conjTranspose, det_nonsing_inv,
      realToComplex_det, Ring.inverse_eq_inv'] at hid
  have hre := congrArg Complex.re hid
  have hnorm : ((star ((siegelM Γ Ω).det)⁻¹ * (siegelM Γ Ω).det⁻¹) : ℂ) =
      (((‖(siegelM Γ Ω).det‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hcm : (starRingEnd ℂ) (siegelM Γ Ω).det⁻¹ * (siegelM Γ Ω).det⁻¹ =
        ((Complex.normSq ((siegelM Γ Ω).det⁻¹) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [Complex.star_def, hcm, map_inv₀, Complex.normSq_eq_norm_sq]
  have hR' : star ((siegelM Γ Ω).det)⁻¹ * ((matIm Ω).det : ℂ) * (siegelM Γ Ω).det⁻¹ =
      (((matIm Ω).det / ‖(siegelM Γ Ω).det‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_right_comm, hnorm]
    rw [div_eq_mul_inv, Complex.ofReal_mul, mul_comm]
  rw [hR'] at hre
  simpa only [Complex.ofReal_re] using hre

/-- Multiplicativity of `siegelAction`: `(Γ₁ * Γ₂) · Ω = Γ₁ · (Γ₂ · Ω)`. -/
lemma siegelAction_mul {s : ℕ}
    {Γ₁ Γ₂ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ}
    (h₂ : IsSymplectic Γ₂)
    {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : IsSiegelUpperHalf Ω) :
    siegelAction (Γ₁ * Γ₂) Ω = siegelAction Γ₁ (siegelAction Γ₂ Ω) := by
  have hM₂ : IsUnit (siegelM Γ₂ Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siegelM h₂ hΩ)
  have hblkMul : Γ₁ * Γ₂ =
      fromBlocks (Γ₁.toBlocks₁₁ * Γ₂.toBlocks₁₁ + Γ₁.toBlocks₁₂ * Γ₂.toBlocks₂₁)
                 (Γ₁.toBlocks₁₁ * Γ₂.toBlocks₁₂ + Γ₁.toBlocks₁₂ * Γ₂.toBlocks₂₂)
                 (Γ₁.toBlocks₂₁ * Γ₂.toBlocks₁₁ + Γ₁.toBlocks₂₂ * Γ₂.toBlocks₂₁)
                 (Γ₁.toBlocks₂₁ * Γ₂.toBlocks₁₂ + Γ₁.toBlocks₂₂ * Γ₂.toBlocks₂₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks Γ₁, ← fromBlocks_toBlocks Γ₂, fromBlocks_multiply]
  have hNM : siegelAction Γ₂ Ω * siegelM Γ₂ Ω = siegelN Γ₂ Ω := by
    rw [siegelAction, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM₂, mul_one]
  have hN_comp : siegelN (Γ₁ * Γ₂) Ω = siegelN Γ₁ (siegelAction Γ₂ Ω) * siegelM Γ₂ Ω := by
    have h11 : (Γ₁ * Γ₂).toBlocks₁₁ =
        Γ₁.toBlocks₁₁ * Γ₂.toBlocks₁₁ + Γ₁.toBlocks₁₂ * Γ₂.toBlocks₂₁ := by
      simpa using congrArg Matrix.toBlocks₁₁ hblkMul
    have h12 : (Γ₁ * Γ₂).toBlocks₁₂ =
        Γ₁.toBlocks₁₁ * Γ₂.toBlocks₁₂ + Γ₁.toBlocks₁₂ * Γ₂.toBlocks₂₂ := by
      simpa using congrArg Matrix.toBlocks₁₂ hblkMul
    unfold siegelN
    rw [h11, h12]
    rw [Matrix.add_mul, Matrix.mul_assoc, hNM]
    simp only [siegelN, siegelM, realToComplex_add, realToComplex_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel_nf
  have hM_comp : siegelM (Γ₁ * Γ₂) Ω = siegelM Γ₁ (siegelAction Γ₂ Ω) * siegelM Γ₂ Ω := by
    have h21 : (Γ₁ * Γ₂).toBlocks₂₁ =
        Γ₁.toBlocks₂₁ * Γ₂.toBlocks₁₁ + Γ₁.toBlocks₂₂ * Γ₂.toBlocks₂₁ := by
      simpa using congrArg Matrix.toBlocks₂₁ hblkMul
    have h22 : (Γ₁ * Γ₂).toBlocks₂₂ =
        Γ₁.toBlocks₂₁ * Γ₂.toBlocks₁₂ + Γ₁.toBlocks₂₂ * Γ₂.toBlocks₂₂ := by
      simpa using congrArg Matrix.toBlocks₂₂ hblkMul
    change realToComplex (Γ₁ * Γ₂).toBlocks₂₁ * Ω + realToComplex (Γ₁ * Γ₂).toBlocks₂₂ =
      (realToComplex Γ₁.toBlocks₂₁ * siegelAction Γ₂ Ω + realToComplex Γ₁.toBlocks₂₂) * siegelM Γ₂ Ω
    rw [h21, h22, Matrix.add_mul, Matrix.mul_assoc, hNM]
    simp only [siegelN, siegelM, realToComplex_add, realToComplex_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel_nf
  change siegelN (Γ₁ * Γ₂) Ω * (siegelM (Γ₁ * Γ₂) Ω)⁻¹ =
    siegelN Γ₁ (siegelAction Γ₂ Ω) * (siegelM Γ₁ (siegelAction Γ₂ Ω))⁻¹
  rw [hN_comp, hM_comp, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (siegelM Γ₂ Ω),
      Matrix.mul_nonsing_inv _ hM₂, mul_one]

/-- Block-diagonal unimodular action: `diag(U, V) · Ω = U Ω V⁻¹`. -/
lemma siegelAction_blockDiag {s : ℕ} (U V : Matrix (Fin s) (Fin s) ℝ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) :
    siegelAction (fromBlocks U 0 0 V) Ω =
      realToComplex U * Ω * realToComplex V⁻¹ := by
  have h0 : realToComplex (0 : Matrix (Fin s) (Fin s) ℝ) = 0 := by ext i j; simp [realToComplex]
  simp [siegelAction, siegelN, siegelM, h0, realToComplex_inv]

end SiegelGeomP1
