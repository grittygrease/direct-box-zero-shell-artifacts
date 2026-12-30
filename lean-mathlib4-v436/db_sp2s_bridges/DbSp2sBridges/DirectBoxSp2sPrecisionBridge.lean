import Mathlib

/-!
# Direct Box Sp2s Precision Bridge

General genus-`s` symplectic matrices over `ℂ` / `ℝ`, Siegel inversion,
imaginary-part transformation law
`Im(M · Ω) = (C Ω + D)^{-T} Y (C Ω̄ + D)^{-1}`, the inverse quadratic identity
`Y_t⁻¹ = [C_t, -D_t] H(Ω₀) [C_t, -D_t]^T`, cumulative `Sp_{2s}(ℤ)` move-list
cocycle and imaginary-part induction, and the floating-point LLL drift bound.
-/

namespace DbSp2sBridges.DirectBoxSp2sPrecisionBridge

noncomputable section
open Matrix
open scoped BigOperators

/-! ## 1. General `Sp_{2s}(R)` block relations -/

def sympJ (R : Type*) [CommRing R] (s : ℕ) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R :=
  fromBlocks 0 1 (-1) 0

theorem sympJ_transpose (R : Type*) [CommRing R] (s : ℕ) :
    (sympJ R s)ᵀ = -sympJ R s := by
  unfold sympJ
  rw [fromBlocks_transpose, fromBlocks_neg]
  simp

theorem sympJ_sq (R : Type*) [CommRing R] (s : ℕ) :
    sympJ R s * sympJ R s = -1 := by
  unfold sympJ
  rw [fromBlocks_multiply]
  simp only [mul_zero, add_zero, zero_add, mul_neg, mul_one]
  ext i j
  cases i <;> cases j <;> simp [fromBlocks, Matrix.one_apply]

def IsSymplectic {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) : Prop :=
  Mᵀ * sympJ R s * M = sympJ R s

def sympInv {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R :=
  -(sympJ R s * Mᵀ * sympJ R s)

theorem isSymplectic_one (R : Type*) [CommRing R] (s : ℕ) :
    IsSymplectic (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) := by
  simp [IsSymplectic]

theorem isSymplectic_mul {R : Type*} [CommRing R] {s : ℕ}
    {M N : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R}
    (hM : IsSymplectic M) (hN : IsSymplectic N) :
    IsSymplectic (M * N) := by
  unfold IsSymplectic at *
  calc (M * N)ᵀ * sympJ R s * (M * N)
      = Nᵀ * (Mᵀ * sympJ R s * M) * N := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = Nᵀ * sympJ R s * N := by rw [hM]
    _ = sympJ R s := hN

theorem sympInv_mul {R : Type*} [CommRing R] {s : ℕ}
    {M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hM : IsSymplectic M) :
    sympInv M * M = 1 := by
  unfold sympInv
  calc -(sympJ R s * Mᵀ * sympJ R s) * M
      = -(sympJ R s * (Mᵀ * sympJ R s * M)) := by simp only [neg_mul, Matrix.mul_assoc]
    _ = -(sympJ R s * sympJ R s) := by rw [hM]
    _ = 1 := by rw [sympJ_sq, neg_neg]

theorem mul_sympInv {R : Type*} [CommRing R] {s : ℕ}
    {M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hM : IsSymplectic M) :
    M * sympInv M = 1 :=
  mul_eq_one_comm.mp (sympInv_mul hM)

theorem isSymplectic_transpose {R : Type*} [CommRing R] {s : ℕ}
    {M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hM : IsSymplectic M) :
    IsSymplectic Mᵀ := by
  unfold IsSymplectic at *
  rw [transpose_transpose]
  have hR := mul_sympInv hM
  unfold sympInv at hR
  have h1 : M * (-(sympJ R s * Mᵀ * sympJ R s)) * sympJ R s = sympJ R s := by
    rw [hR, one_mul]
  calc M * sympJ R s * Mᵀ
      = M * sympJ R s * Mᵀ * (-(sympJ R s * sympJ R s)) := by rw [sympJ_sq, neg_neg, mul_one]
    _ = M * (-(sympJ R s * Mᵀ * sympJ R s)) * sympJ R s := by
          simp only [mul_neg, neg_mul, Matrix.mul_assoc]
    _ = sympJ R s := h1

theorem mem_sp2s_iff_blocks {R : Type*} [CommRing R] {s : ℕ}
    (A B C D : Matrix (Fin s) (Fin s) R) :
    IsSymplectic (fromBlocks A B C D) ↔
      Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 := by
  unfold IsSymplectic sympJ
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_mul, fromBlocks_inj]
  constructor
  · rintro ⟨h11, h12, _, h22⟩
    refine ⟨?_, ?_, ?_⟩
    · exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; simpa [add_comm] using h11)
    · exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; simpa [add_comm] using h22)
    · simpa [sub_eq_add_neg, add_comm] using h12
  · rintro ⟨hAC, hBD, hAD⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hAC]; abel
    · simpa [sub_eq_add_neg, add_comm] using hAD
    · have hDA : Dᵀ * A - Bᵀ * C = 1 := by
        have := congr_arg Matrix.transpose hAD
        simpa [transpose_sub, transpose_mul] using this
      rw [← sub_eq_zero]
      calc -(Dᵀ * A) + Bᵀ * C - (-1) = 1 - (Dᵀ * A - Bᵀ * C) := by abel
        _ = 0 := by rw [hDA, sub_self]
    · rw [← hBD]; abel

theorem isSymplectic_block_relations {R : Type*} [CommRing R] {s : ℕ}
    {A B C D : Matrix (Fin s) (Fin s) R}
    (hM : IsSymplectic (fromBlocks A B C D)) :
    Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 :=
  (mem_sp2s_iff_blocks A B C D).mp hM

theorem isSymplectic_block_relations_transpose {R : Type*} [CommRing R] {s : ℕ}
    {A B C D : Matrix (Fin s) (Fin s) R}
    (hM : IsSymplectic (fromBlocks A B C D)) :
    A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ ∧ A * Dᵀ - B * Cᵀ = 1 := by
  have hMT := isSymplectic_transpose hM
  rw [fromBlocks_transpose] at hMT
  have hrel := (mem_sp2s_iff_blocks Aᵀ Cᵀ Bᵀ Dᵀ).mp hMT
  simpa using hrel

/-! ## 2. Complex-real matrix bridge -/

def realToComplex {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ :=
  A.map (algebraMap ℝ ℂ)

@[simp] theorem realToComplex_zero {m n : Type*} :
    realToComplex (0 : Matrix m n ℝ) = 0 := by ext i j; simp [realToComplex]

@[simp] theorem realToComplex_add {m n : Type*} (A B : Matrix m n ℝ) :
    realToComplex (A + B) = realToComplex A + realToComplex B := by
  ext i j; simp [realToComplex]

@[simp] theorem realToComplex_sub {m n : Type*} (A B : Matrix m n ℝ) :
    realToComplex (A - B) = realToComplex A - realToComplex B := by
  ext i j; simp [realToComplex]

@[simp] theorem realToComplex_neg {m n : Type*} (A : Matrix m n ℝ) :
    realToComplex (-A) = -realToComplex A := by
  ext i j; simp [realToComplex]

@[simp] theorem realToComplex_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    realToComplex (A * B) = realToComplex A * realToComplex B := by
  simpa [realToComplex] using
    (Matrix.map_mul (L := A) (M := B) (f := (algebraMap ℝ ℂ : ℝ →+* ℂ)))

@[simp] theorem realToComplex_one {n : Type*} [Fintype n] [DecidableEq n] :
    realToComplex (1 : Matrix n n ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [realToComplex, Matrix.one_apply, h]

@[simp] theorem realToComplex_transpose {m n : Type*} (A : Matrix m n ℝ) :
    realToComplex Aᵀ = (realToComplex A)ᵀ := by
  rw [realToComplex, realToComplex, Matrix.transpose_map]

theorem realToComplex_injective {m n : Type*} : Function.Injective (@realToComplex m n) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)

theorem realToComplex_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsUnit A.det) :
    realToComplex A⁻¹ = (realToComplex A)⁻¹ := by
  have h : realToComplex A * realToComplex A⁻¹ = 1 := by
    rw [← realToComplex_mul, Matrix.mul_nonsing_inv A hA, realToComplex_one]
  exact (Matrix.inv_eq_right_inv h).symm

def conjMat {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℂ :=
  M.map (starRingEnd ℂ)

theorem conjMat_apply {m n : Type*} (M : Matrix m n ℂ) (i j) :
    conjMat M i j = star (M i j) := by
  simp only [conjMat, Matrix.map_apply, starRingEnd_apply]

@[simp] theorem conjMat_zero {m n : Type*} :
    conjMat (0 : Matrix m n ℂ) = 0 := by
  ext i j
  simp only [conjMat, Matrix.map_apply, Matrix.zero_apply, map_zero]

@[simp] theorem conjMat_add {m n : Type*} (A B : Matrix m n ℂ) :
    conjMat (A + B) = conjMat A + conjMat B := by
  ext i j
  simp only [conjMat, Matrix.map_apply, Matrix.add_apply, map_add]

@[simp] theorem conjMat_sub {m n : Type*} (A B : Matrix m n ℂ) :
    conjMat (A - B) = conjMat A - conjMat B := by
  ext i j
  simp only [conjMat, Matrix.map_apply, Matrix.sub_apply, map_sub]

@[simp] theorem conjMat_neg {m n : Type*} (A : Matrix m n ℂ) :
    conjMat (-A) = -conjMat A := by
  ext i j
  simp only [conjMat, Matrix.map_apply, Matrix.neg_apply, map_neg]

@[simp] theorem conjMat_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    conjMat (A * B) = conjMat A * conjMat B := by
  simp [conjMat]

@[simp] theorem conjMat_one {n : Type*} [Fintype n] [DecidableEq n] :
    conjMat (1 : Matrix n n ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]

@[simp] theorem conjMat_transpose {m n : Type*} (A : Matrix m n ℂ) :
    conjMat Aᵀ = (conjMat A)ᵀ := by
  ext i j; simp [conjMat, Matrix.transpose_apply]

@[simp] theorem conjMat_realToComplex {m n : Type*} (A : Matrix m n ℝ) :
    conjMat (realToComplex A) = realToComplex A := by
  ext i j
  change (starRingEnd ℂ) (A i j : ℂ) = (A i j : ℂ)
  exact Complex.conj_ofReal (A i j)

theorem conjMat_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : IsUnit A.det) :
    conjMat A⁻¹ = (conjMat A)⁻¹ := by
  have h : conjMat A * conjMat A⁻¹ = 1 := by
    rw [← conjMat_mul, Matrix.mul_nonsing_inv A hA, conjMat_one]
  exact (Matrix.inv_eq_right_inv h).symm

def rePart {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℝ := M.map Complex.re

def imPart {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℝ := M.map Complex.im

def complexPair {m n : Type*} (X Y : Matrix m n ℝ) : Matrix m n ℂ :=
  realToComplex X + Complex.I • realToComplex Y

@[simp] theorem complexPair_transpose {m n : Type*} (X Y : Matrix m n ℝ) :
    (complexPair X Y)ᵀ = complexPair Xᵀ Yᵀ := by
  unfold complexPair
  rw [Matrix.transpose_add, realToComplex_transpose, Matrix.transpose_smul,
      realToComplex_transpose]

@[simp] theorem imPart_complexPair {m n : Type*} (X Y : Matrix m n ℝ) :
    imPart (complexPair X Y) = Y := by
  ext i j
  simp [complexPair, imPart, realToComplex, Matrix.add_apply, Matrix.smul_apply,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]

theorem conjMat_complexPair {m n : Type*} (X Y : Matrix m n ℝ) :
    conjMat (complexPair X Y) = realToComplex X - Complex.I • realToComplex Y := by
  ext i j
  change (starRingEnd ℂ) ((X i j : ℂ) + Complex.I * (Y i j : ℂ)) =
    (X i j : ℂ) - Complex.I * (Y i j : ℂ)
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem sub_conjMat_eq_two_I_smul_imPart {m n : Type*} (M : Matrix m n ℂ) :
    M - conjMat M = (2 * Complex.I) • realToComplex (imPart M) := by
  ext i j
  change M i j - (starRingEnd ℂ) (M i j) = (2 * Complex.I) * ((M i j).im : ℂ)
  apply Complex.ext
  · simp [Complex.conj_re]
  · simp [Complex.conj_im]; ring

/-! ## 3. `Sp_{2s}(ℤ)` moves and Siegel action -/

def intToReal {m n : Type*} (M : Matrix m n ℤ) : Matrix m n ℝ :=
  M.map (Int.castRingHom ℝ)

@[simp] theorem intToReal_zero {m n : Type*} :
    intToReal (0 : Matrix m n ℤ) = 0 := by ext i j; simp [intToReal]

@[simp] theorem intToReal_one {n : Type*} [Fintype n] [DecidableEq n] :
    intToReal (1 : Matrix n n ℤ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [intToReal, Matrix.one_apply, h]

@[simp] theorem intToReal_add {m n : Type*} (A B : Matrix m n ℤ) :
    intToReal (A + B) = intToReal A + intToReal B := by
  ext i j; simp [intToReal]

@[simp] theorem intToReal_sub {m n : Type*} (A B : Matrix m n ℤ) :
    intToReal (A - B) = intToReal A - intToReal B := by
  ext i j; simp [intToReal]

@[simp] theorem intToReal_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    intToReal (A * B) = intToReal A * intToReal B := by
  simpa [intToReal] using
    (Matrix.map_mul (L := A) (M := B) (f := (Int.castRingHom ℝ : ℤ →+* ℝ)))

@[simp] theorem intToReal_transpose {m n : Type*} (A : Matrix m n ℤ) :
    intToReal Aᵀ = (intToReal A)ᵀ := by
  rw [intToReal, intToReal, Matrix.transpose_map]

theorem intToReal_sympJ (s : ℕ) : intToReal (sympJ ℤ s) = sympJ ℝ s := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases h : i = j <;> simp [intToReal, sympJ, fromBlocks, h]

def IsSymplecticZ {s : ℕ} (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℤ) : Prop :=
  Mᵀ * sympJ ℤ s * M = sympJ ℤ s

theorem IsSymplecticZ.intToReal {s : ℕ}
    {M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℤ} (hM : IsSymplecticZ M) :
    IsSymplectic (DirectBoxSp2sPrecisionBridge.intToReal M) := by
  unfold IsSymplecticZ at hM
  have h := congr_arg (DirectBoxSp2sPrecisionBridge.intToReal) hM
  simp only [intToReal_mul, intToReal_transpose, intToReal_sympJ] at h
  exact h

structure SpMove (s : ℕ) where
  A : Matrix (Fin s) (Fin s) ℤ
  B : Matrix (Fin s) (Fin s) ℤ
  C : Matrix (Fin s) (Fin s) ℤ
  D : Matrix (Fin s) (Fin s) ℤ
  isSymp : IsSymplecticZ (fromBlocks A B C D)

def SpMove.Ar {s : ℕ} (m : SpMove s) : Matrix (Fin s) (Fin s) ℝ := intToReal m.A
def SpMove.Br {s : ℕ} (m : SpMove s) : Matrix (Fin s) (Fin s) ℝ := intToReal m.B
def SpMove.Cr {s : ℕ} (m : SpMove s) : Matrix (Fin s) (Fin s) ℝ := intToReal m.C
def SpMove.Dr {s : ℕ} (m : SpMove s) : Matrix (Fin s) (Fin s) ℝ := intToReal m.D

def SpMove.Mr {s : ℕ} (m : SpMove s) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
  fromBlocks m.Ar m.Br m.Cr m.Dr

theorem SpMove.isSymplectic_real {s : ℕ} (m : SpMove s) : IsSymplectic m.Mr := by
  have h := m.isSymp.intToReal
  simpa [SpMove.Mr, SpMove.Ar, SpMove.Br, SpMove.Cr, SpMove.Dr, intToReal, fromBlocks_map]
    using h

def SpMove.comp {s : ℕ} (m₂ m₁ : SpMove s) : SpMove s where
  A := m₂.A * m₁.A + m₂.B * m₁.C
  B := m₂.A * m₁.B + m₂.B * m₁.D
  C := m₂.C * m₁.A + m₂.D * m₁.C
  D := m₂.C * m₁.B + m₂.D * m₁.D
  isSymp := by
    have hmul : fromBlocks m₂.A m₂.B m₂.C m₂.D * fromBlocks m₁.A m₁.B m₁.C m₁.D =
        fromBlocks (m₂.A * m₁.A + m₂.B * m₁.C) (m₂.A * m₁.B + m₂.B * m₁.D)
                   (m₂.C * m₁.A + m₂.D * m₁.C) (m₂.C * m₁.B + m₂.D * m₁.D) := by
      rw [fromBlocks_multiply]
    change IsSymplecticZ (fromBlocks (m₂.A * m₁.A + m₂.B * m₁.C)
      (m₂.A * m₁.B + m₂.B * m₁.D) (m₂.C * m₁.A + m₂.D * m₁.C)
      (m₂.C * m₁.B + m₂.D * m₁.D))
    rw [← hmul]
    have h₂ : IsSymplectic (fromBlocks m₂.A m₂.B m₂.C m₂.D) := by
      simpa [IsSymplectic, IsSymplecticZ] using m₂.isSymp
    have h₁ : IsSymplectic (fromBlocks m₁.A m₁.B m₁.C m₁.D) := by
      simpa [IsSymplectic, IsSymplecticZ] using m₁.isSymp
    exact isSymplectic_mul h₂ h₁

@[simp] theorem SpMove.comp_Ar {s : ℕ} (m₂ m₁ : SpMove s) :
    (m₂.comp m₁).Ar = m₂.Ar * m₁.Ar + m₂.Br * m₁.Cr := by
  simp [SpMove.comp, SpMove.Ar, SpMove.Br, SpMove.Cr]

@[simp] theorem SpMove.comp_Br {s : ℕ} (m₂ m₁ : SpMove s) :
    (m₂.comp m₁).Br = m₂.Ar * m₁.Br + m₂.Br * m₁.Dr := by
  simp [SpMove.comp, SpMove.Ar, SpMove.Br, SpMove.Dr]

@[simp] theorem SpMove.comp_Cr {s : ℕ} (m₂ m₁ : SpMove s) :
    (m₂.comp m₁).Cr = m₂.Cr * m₁.Ar + m₂.Dr * m₁.Cr := by
  simp [SpMove.comp, SpMove.Ar, SpMove.Cr, SpMove.Dr]

@[simp] theorem SpMove.comp_Dr {s : ℕ} (m₂ m₁ : SpMove s) :
    (m₂.comp m₁).Dr = m₂.Cr * m₁.Br + m₂.Dr * m₁.Dr := by
  simp [SpMove.comp, SpMove.Br, SpMove.Cr, SpMove.Dr]

def SpMove.id (s : ℕ) : SpMove s where
  A := (1 : Matrix (Fin s) (Fin s) ℤ)
  B := (0 : Matrix (Fin s) (Fin s) ℤ)
  C := (0 : Matrix (Fin s) (Fin s) ℤ)
  D := (1 : Matrix (Fin s) (Fin s) ℤ)
  isSymp := by
    have h1 : fromBlocks (1 : Matrix (Fin s) (Fin s) ℤ) 0 0 (1 : Matrix (Fin s) (Fin s) ℤ) = 1 := fromBlocks_one
    rw [h1]
    exact isSymplectic_one ℤ s

@[simp] theorem SpMove.id_Ar (s : ℕ) : (SpMove.id s).Ar = 1 := by
  simp [SpMove.id, SpMove.Ar]
@[simp] theorem SpMove.id_Br (s : ℕ) : (SpMove.id s).Br = 0 := by
  simp [SpMove.id, SpMove.Br]
@[simp] theorem SpMove.id_Cr (s : ℕ) : (SpMove.id s).Cr = 0 := by
  simp [SpMove.id, SpMove.Cr]
@[simp] theorem SpMove.id_Dr (s : ℕ) : (SpMove.id s).Dr = 1 := by
  simp [SpMove.id, SpMove.Dr]

def siegelU {s : ℕ} (m : SpMove s) (Ω : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  realToComplex m.Ar * Ω + realToComplex m.Br

def siegelP {s : ℕ} (m : SpMove s) (Ω : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  realToComplex m.Cr * Ω + realToComplex m.Dr

def siegelAction {s : ℕ} (m : SpMove s) (Ω : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  siegelU m Ω * (siegelP m Ω)⁻¹

def siegelJ {s : ℕ} (m : SpMove s) (Ω : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  ((siegelP m Ω)⁻¹)ᵀ

@[simp] theorem siegelP_id {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    siegelP (SpMove.id s) Ω = 1 := by
  simp [siegelP, SpMove.id_Cr, SpMove.id_Dr]

@[simp] theorem siegelU_id {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    siegelU (SpMove.id s) Ω = Ω := by
  simp [siegelU, SpMove.id_Ar, SpMove.id_Br]

@[simp] theorem siegelAction_id {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    siegelAction (SpMove.id s) Ω = Ω := by
  simp [siegelAction, siegelU_id, siegelP_id]

@[simp] theorem siegelJ_id {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    siegelJ (SpMove.id s) Ω = 1 := by
  simp [siegelJ, siegelP_id]

/-! ## 4. Block algebra and Siegel symmetry -/

theorem realToComplex_block_relations {s : ℕ}
    {A B C D : Matrix (Fin s) (Fin s) ℝ}
    (hM : IsSymplectic (fromBlocks A B C D)) :
    (realToComplex A)ᵀ * realToComplex C = (realToComplex C)ᵀ * realToComplex A ∧
      (realToComplex B)ᵀ * realToComplex D = (realToComplex D)ᵀ * realToComplex B ∧
      (realToComplex A)ᵀ * realToComplex D - (realToComplex C)ᵀ * realToComplex B = 1 := by
  have hrel := isSymplectic_block_relations hM
  refine ⟨?_, ?_, ?_⟩
  · have h := congr_arg realToComplex hrel.1
    simpa [realToComplex_mul, realToComplex_transpose] using h
  · have h := congr_arg realToComplex hrel.2.1
    simpa [realToComplex_mul, realToComplex_transpose] using h
  · have h := congr_arg realToComplex hrel.2.2
    simpa [realToComplex_mul, realToComplex_transpose] using h

theorem siegel_block_relations {s : ℕ} (m : SpMove s) :
    (realToComplex m.Ar)ᵀ * realToComplex m.Cr = (realToComplex m.Cr)ᵀ * realToComplex m.Ar ∧
      (realToComplex m.Br)ᵀ * realToComplex m.Dr = (realToComplex m.Dr)ᵀ * realToComplex m.Br ∧
      (realToComplex m.Ar)ᵀ * realToComplex m.Dr -
        (realToComplex m.Cr)ᵀ * realToComplex m.Br = 1 :=
  realToComplex_block_relations (A := m.Ar) (B := m.Br) (C := m.Cr) (D := m.Dr)
    (by simpa [SpMove.Mr] using m.isSymplectic_real)

theorem siegel_block_relations_t {s : ℕ} (m : SpMove s) :
    realToComplex m.Ar * (realToComplex m.Br)ᵀ = realToComplex m.Br * (realToComplex m.Ar)ᵀ ∧
      realToComplex m.Cr * (realToComplex m.Dr)ᵀ = realToComplex m.Dr * (realToComplex m.Cr)ᵀ ∧
      realToComplex m.Ar * (realToComplex m.Dr)ᵀ -
        realToComplex m.Br * (realToComplex m.Cr)ᵀ = 1 := by
  have hrel := isSymplectic_block_relations_transpose m.isSymplectic_real
  refine ⟨?_, ?_, ?_⟩
  · have h := congr_arg realToComplex hrel.1
    simpa [realToComplex_mul, realToComplex_transpose] using h
  · have h := congr_arg realToComplex hrel.2.1
    simpa [realToComplex_mul, realToComplex_transpose] using h
  · have h := congr_arg realToComplex hrel.2.2
    simpa [realToComplex_mul, realToComplex_transpose] using h

theorem block_cross_difference {s : ℕ}
    {A B C D Ω₁ Ω₂ : Matrix (Fin s) (Fin s) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B)
    (hAD : Aᵀ * D - Cᵀ * B = 1) (hDA : Dᵀ * A - Bᵀ * C = 1) :
    (Ω₁ * Aᵀ + Bᵀ) * (C * Ω₂ + D) - (Ω₁ * Cᵀ + Dᵀ) * (A * Ω₂ + B) = Ω₁ - Ω₂ := by
  have h_expand :
      (Ω₁ * Aᵀ + Bᵀ) * (C * Ω₂ + D) - (Ω₁ * Cᵀ + Dᵀ) * (A * Ω₂ + B)
        = Ω₁ * (Aᵀ * C - Cᵀ * A) * Ω₂ + Ω₁ * (Aᵀ * D - Cᵀ * B)
          + (Bᵀ * C - Dᵀ * A) * Ω₂ + (Bᵀ * D - Dᵀ * B) := by
    noncomm_ring
  rw [h_expand]
  have hAC0 : Aᵀ * C - Cᵀ * A = 0 := sub_eq_zero.mpr hAC
  have hDAneg : Bᵀ * C - Dᵀ * A = -1 := by
    rw [show Bᵀ * C - Dᵀ * A = -(Dᵀ * A - Bᵀ * C) by noncomm_ring, hDA]
  have hBD0 : Bᵀ * D - Dᵀ * B = 0 := sub_eq_zero.mpr hBD
  rw [hAC0, hAD, hDAneg, hBD0]
  simp [sub_eq_add_neg]

theorem siegelAction_symm {s : ℕ} (m : SpMove s) {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : Ωᵀ = Ω) (hP : IsUnit (siegelP m Ω).det) :
    (siegelAction m Ω)ᵀ = siegelAction m Ω := by
  obtain ⟨hAC, hBD, hAD⟩ := siegel_block_relations m
  have hDA : (realToComplex m.Dr)ᵀ * realToComplex m.Ar -
      (realToComplex m.Br)ᵀ * realToComplex m.Cr = 1 := by
    have h := congr_arg Matrix.transpose hAD
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using h
  have hWP : siegelAction m Ω * siegelP m Ω = siegelU m Ω := by
    simp [siegelAction, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP]
  have hPtrans : (siegelP m Ω)ᵀ = Ω * (realToComplex m.Cr)ᵀ + (realToComplex m.Dr)ᵀ := by
    simp [siegelP, Matrix.transpose_add, Matrix.transpose_mul, hΩ]
  have hUtrans : (siegelU m Ω)ᵀ = Ω * (realToComplex m.Ar)ᵀ + (realToComplex m.Br)ᵀ := by
    simp [siegelU, Matrix.transpose_add, Matrix.transpose_mul, hΩ]
  have hz := block_cross_difference (Ω₁ := Ω) (Ω₂ := Ω) hAC hBD hAD hDA
  rw [sub_self] at hz
  have hzero : (siegelU m Ω)ᵀ * siegelP m Ω -
      (siegelP m Ω)ᵀ * siegelU m Ω = 0 := by
    rw [hPtrans, hUtrans]
    exact hz
  have hPt_equal : (siegelP m Ω)ᵀ * siegelU m Ω = (siegelU m Ω)ᵀ * siegelP m Ω :=
    (sub_eq_zero.mp hzero).symm
  have hPtU_symm : ((siegelP m Ω)ᵀ * siegelU m Ω)ᵀ = (siegelP m Ω)ᵀ * siegelU m Ω := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact hPt_equal.symm
  have hWsym_P : (siegelP m Ω)ᵀ * siegelAction m Ω * siegelP m Ω =
      (siegelP m Ω)ᵀ * (siegelAction m Ω)ᵀ * siegelP m Ω := by
    calc (siegelP m Ω)ᵀ * siegelAction m Ω * siegelP m Ω
        = (siegelP m Ω)ᵀ * siegelU m Ω := by
            rw [Matrix.mul_assoc, hWP]
      _ = ((siegelP m Ω)ᵀ * siegelU m Ω)ᵀ := hPtU_symm.symm
      _ = ((siegelP m Ω)ᵀ * siegelAction m Ω * siegelP m Ω)ᵀ := by
            rw [Matrix.mul_assoc, hWP]
      _ = (siegelP m Ω)ᵀ * (siegelAction m Ω)ᵀ * siegelP m Ω := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hPtP : (siegelP m Ω)ᵀ * ((siegelAction m Ω)ᵀ - siegelAction m Ω) *
      siegelP m Ω = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hWsym_P, sub_self]
  have hPt_unit : IsUnit ((siegelP m Ω)ᵀ).det := by
    simpa [Matrix.det_transpose] using hP
  have hcancel : (siegelAction m Ω)ᵀ - siegelAction m Ω = 0 := by
    calc (siegelAction m Ω)ᵀ - siegelAction m Ω
        = ((siegelP m Ω)ᵀ)⁻¹ *
            ((siegelP m Ω)ᵀ * ((siegelAction m Ω)ᵀ - siegelAction m Ω) * siegelP m Ω) *
            (siegelP m Ω)⁻¹ := by
            rw [show ((siegelP m Ω)ᵀ)⁻¹ *
                ((siegelP m Ω)ᵀ * ((siegelAction m Ω)ᵀ - siegelAction m Ω) * siegelP m Ω) *
                (siegelP m Ω)⁻¹ = ((siegelP m Ω)ᵀ)⁻¹ * (siegelP m Ω)ᵀ *
                ((siegelAction m Ω)ᵀ - siegelAction m Ω) * (siegelP m Ω * (siegelP m Ω)⁻¹) by
                  noncomm_ring]
            rw [Matrix.nonsing_inv_mul _ hPt_unit, Matrix.mul_nonsing_inv _ hP]
            simp
      _ = ((siegelP m Ω)ᵀ)⁻¹ * 0 * (siegelP m Ω)⁻¹ := by rw [hPtP]
      _ = 0 := by simp
  exact sub_eq_zero.mp hcancel

/-! ## 5. Imaginary-part transformation law -/

theorem conjMat_siegelP_eq {s : ℕ} (m : SpMove s) (Ω : Matrix (Fin s) (Fin s) ℂ) :
    conjMat (siegelP m Ω) =
      realToComplex m.Cr * conjMat Ω + realToComplex m.Dr := by
  simp [siegelP]

theorem imPart_siegelAction_eq_J_imPart_Jstar {s : ℕ} (m : SpMove s)
    {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : Ωᵀ = Ω)
    (hP : IsUnit (siegelP m Ω).det) :
    realToComplex (imPart (siegelAction m Ω)) =
      siegelJ m Ω * realToComplex (imPart Ω) * (siegelJ m Ω)ᴴ := by
  obtain ⟨hAC, hBD, hAD⟩ := siegel_block_relations m
  have hDA : (realToComplex m.Dr)ᵀ * realToComplex m.Ar -
      (realToComplex m.Br)ᵀ * realToComplex m.Cr = 1 := by
    have h := congr_arg Matrix.transpose hAD
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using h
  have hWsym : (siegelAction m Ω)ᵀ = siegelAction m Ω := siegelAction_symm m hΩ hP
  have hWP : siegelAction m Ω * siegelP m Ω = siegelU m Ω := by
    simp [siegelAction, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP]
  have hPbar_mul : conjMat (siegelP m Ω) * conjMat (siegelP m Ω)⁻¹ = 1 := by
    rw [← conjMat_mul, Matrix.mul_nonsing_inv _ hP, conjMat_one]
  have hPbar_mul' : conjMat (siegelP m Ω) * (conjMat (siegelP m Ω))⁻¹ = 1 := by
    rw [← conjMat_inv _ hP]; exact hPbar_mul
  have hPtrans : (siegelP m Ω)ᵀ = Ω * (realToComplex m.Cr)ᵀ + (realToComplex m.Dr)ᵀ := by
    simp [siegelP, Matrix.transpose_add, Matrix.transpose_mul, hΩ]
  have hUtrans : (siegelU m Ω)ᵀ = Ω * (realToComplex m.Ar)ᵀ + (realToComplex m.Br)ᵀ := by
    simp [siegelU, Matrix.transpose_add, Matrix.transpose_mul, hΩ]
  have hconjP : conjMat (siegelP m Ω) =
      realToComplex m.Cr * conjMat Ω + realToComplex m.Dr :=
    conjMat_siegelP_eq m Ω
  have hconjU : conjMat (siegelU m Ω) =
      realToComplex m.Ar * conjMat Ω + realToComplex m.Br := by
    simp [siegelU]
  have hPtW : (siegelP m Ω)ᵀ * siegelAction m Ω = (siegelU m Ω)ᵀ := by
    rw [← hWsym, ← Matrix.transpose_mul, hWP]
  have hcross := block_cross_difference (Ω₁ := Ω) (Ω₂ := conjMat Ω) hAC hBD hAD hDA
  have h_main : (siegelP m Ω)ᵀ * (siegelAction m Ω - conjMat (siegelAction m Ω)) *
      conjMat (siegelP m Ω) = Ω - conjMat Ω := by
    have h1 : (siegelP m Ω)ᵀ * (siegelAction m Ω - conjMat (siegelAction m Ω)) *
        conjMat (siegelP m Ω) =
        (siegelP m Ω)ᵀ * siegelAction m Ω * conjMat (siegelP m Ω) -
        (siegelP m Ω)ᵀ * conjMat (siegelAction m Ω) * conjMat (siegelP m Ω) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [h1, hPtW]
    have h2 : (siegelP m Ω)ᵀ * conjMat (siegelAction m Ω) * conjMat (siegelP m Ω) =
        (siegelP m Ω)ᵀ * conjMat (siegelU m Ω) := by
      rw [Matrix.mul_assoc, ← conjMat_mul, hWP]
    rw [h2, hPtrans, hUtrans, hconjP, hconjU]
    exact hcross
  have hPt_unit : IsUnit ((siegelP m Ω)ᵀ).det := by
    simpa [Matrix.det_transpose] using hP
  have hWdiff : siegelAction m Ω - conjMat (siegelAction m Ω) =
      ((siegelP m Ω)ᵀ)⁻¹ * (Ω - conjMat Ω) * (conjMat (siegelP m Ω))⁻¹ := by
    calc siegelAction m Ω - conjMat (siegelAction m Ω)
        = (((siegelP m Ω)ᵀ)⁻¹ * (siegelP m Ω)ᵀ) *
            (siegelAction m Ω - conjMat (siegelAction m Ω)) *
            (conjMat (siegelP m Ω) * (conjMat (siegelP m Ω))⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hPt_unit, hPbar_mul']; simp
      _ = ((siegelP m Ω)ᵀ)⁻¹ *
            ((siegelP m Ω)ᵀ * (siegelAction m Ω - conjMat (siegelAction m Ω)) *
              conjMat (siegelP m Ω)) * (conjMat (siegelP m Ω))⁻¹ := by noncomm_ring
      _ = ((siegelP m Ω)ᵀ)⁻¹ * (Ω - conjMat Ω) * (conjMat (siegelP m Ω))⁻¹ := by rw [h_main]
  have hJ_eq_Pt : siegelJ m Ω = ((siegelP m Ω)ᵀ)⁻¹ := by
    simp [siegelJ, Matrix.transpose_nonsing_inv]
  have hmap_conj : conjMat (siegelP m Ω) = ((siegelP m Ω)ᵀ)ᴴ := by
    rw [Matrix.transpose_conjTranspose]
    ext i j
    simp only [conjMat, Matrix.map_apply, starRingEnd_apply]
  have hJstar : (conjMat (siegelP m Ω))⁻¹ = (siegelJ m Ω)ᴴ := by
    rw [hJ_eq_Pt, Matrix.conjTranspose_nonsing_inv, ← hmap_conj]
  have hΩdiff : Ω - conjMat Ω = (2 * Complex.I) • realToComplex (imPart Ω) :=
    sub_conjMat_eq_two_I_smul_imPart Ω
  have hWdiff_eq : siegelAction m Ω - conjMat (siegelAction m Ω) =
      (2 * Complex.I) • realToComplex (imPart (siegelAction m Ω)) :=
    sub_conjMat_eq_two_I_smul_imPart (siegelAction m Ω)
  have hscalar : (2 * Complex.I) • realToComplex (imPart (siegelAction m Ω)) =
      ((siegelP m Ω)ᵀ)⁻¹ * ((2 * Complex.I) • realToComplex (imPart Ω)) *
        (conjMat (siegelP m Ω))⁻¹ := by
    rw [← hWdiff_eq, hWdiff, hΩdiff]
  have hfac : ((siegelP m Ω)ᵀ)⁻¹ * ((2 * Complex.I) • realToComplex (imPart Ω)) *
        (conjMat (siegelP m Ω))⁻¹ =
      (2 * Complex.I) • (((siegelP m Ω)ᵀ)⁻¹ * realToComplex (imPart Ω) *
        (conjMat (siegelP m Ω))⁻¹) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hc : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hEq : realToComplex (imPart (siegelAction m Ω)) =
      ((siegelP m Ω)ᵀ)⁻¹ * realToComplex (imPart Ω) * (conjMat (siegelP m Ω))⁻¹ := by
    have h := hscalar
    rw [hfac] at h
    have hmul := congr_arg (fun X => (2 * Complex.I)⁻¹ • X) h
    simpa [smul_smul, inv_mul_cancel₀ hc] using hmul
  calc realToComplex (imPart (siegelAction m Ω))
      = ((siegelP m Ω)ᵀ)⁻¹ * realToComplex (imPart Ω) * (conjMat (siegelP m Ω))⁻¹ := hEq
    _ = siegelJ m Ω * realToComplex (imPart Ω) * (siegelJ m Ω)ᴴ := by
        have hJstar' : (conjMat (siegelP m Ω))⁻¹ = (siegelJ m Ω)ᴴ := hJstar
        rw [← hJ_eq_Pt, hJstar']

/-! ## 6. Composition, cocycle, list induction -/

theorem siegelP_comp_eq {s : ℕ} (m₂ m₁ : SpMove s)
    (Ω : Matrix (Fin s) (Fin s) ℂ) (h₁ : IsUnit (siegelP m₁ Ω).det) :
    siegelP (m₂.comp m₁) Ω = siegelP m₂ (siegelAction m₁ Ω) * siegelP m₁ Ω := by
  have hP₁inv : (siegelP m₁ Ω)⁻¹ * siegelP m₁ Ω = 1 := Matrix.nonsing_inv_mul _ h₁
  symm
  calc siegelP m₂ (siegelAction m₁ Ω) * siegelP m₁ Ω
      = (realToComplex m₂.Cr * siegelU m₁ Ω * (siegelP m₁ Ω)⁻¹ + realToComplex m₂.Dr) *
          siegelP m₁ Ω := by simp [siegelP, siegelAction, Matrix.mul_assoc]
    _ = realToComplex m₂.Cr * siegelU m₁ Ω + realToComplex m₂.Dr * siegelP m₁ Ω := by
        rw [Matrix.add_mul, Matrix.mul_assoc, hP₁inv]
        simp
    _ = siegelP (m₂.comp m₁) Ω := by
        simp only [siegelP, siegelU, SpMove.comp_Cr, SpMove.comp_Dr, realToComplex_add,
          realToComplex_mul]
        noncomm_ring

theorem siegelU_comp_eq {s : ℕ} (m₂ m₁ : SpMove s)
    (Ω : Matrix (Fin s) (Fin s) ℂ) (h₁ : IsUnit (siegelP m₁ Ω).det) :
    siegelU (m₂.comp m₁) Ω = siegelU m₂ (siegelAction m₁ Ω) * siegelP m₁ Ω := by
  have hP₁inv : (siegelP m₁ Ω)⁻¹ * siegelP m₁ Ω = 1 := Matrix.nonsing_inv_mul _ h₁
  symm
  calc siegelU m₂ (siegelAction m₁ Ω) * siegelP m₁ Ω
      = (realToComplex m₂.Ar * siegelU m₁ Ω * (siegelP m₁ Ω)⁻¹ + realToComplex m₂.Br) *
          siegelP m₁ Ω := by simp [siegelU, siegelAction, Matrix.mul_assoc]
    _ = realToComplex m₂.Ar * siegelU m₁ Ω + realToComplex m₂.Br * siegelP m₁ Ω := by
        rw [Matrix.add_mul, Matrix.mul_assoc, hP₁inv]
        simp
    _ = siegelU (m₂.comp m₁) Ω := by
        simp only [siegelU, siegelP, SpMove.comp_Ar, SpMove.comp_Br, realToComplex_add,
          realToComplex_mul]
        noncomm_ring

theorem siegelAction_comp {s : ℕ} (m₂ m₁ : SpMove s)
    (Ω : Matrix (Fin s) (Fin s) ℂ) (h₁ : IsUnit (siegelP m₁ Ω).det) :
    siegelAction (m₂.comp m₁) Ω = siegelAction m₂ (siegelAction m₁ Ω) := by
  have hU := siegelU_comp_eq m₂ m₁ Ω h₁
  have hP := siegelP_comp_eq m₂ m₁ Ω h₁
  have hInv := Matrix.mul_inv_rev (siegelP m₂ (siegelAction m₁ Ω)) (siegelP m₁ Ω)
  have hcancel : siegelP m₁ Ω * (siegelP m₁ Ω)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h₁
  calc siegelAction (m₂.comp m₁) Ω
      = (siegelU m₂ (siegelAction m₁ Ω) * siegelP m₁ Ω) *
          ((siegelP m₁ Ω)⁻¹ * (siegelP m₂ (siegelAction m₁ Ω))⁻¹) := by
        change siegelU (m₂.comp m₁) Ω * (siegelP (m₂.comp m₁) Ω)⁻¹ = _
        rw [hU, hP, hInv]
    _ = (siegelU m₂ (siegelAction m₁ Ω) * siegelP m₁ Ω * (siegelP m₁ Ω)⁻¹) *
          (siegelP m₂ (siegelAction m₁ Ω))⁻¹ := by noncomm_ring
    _ = siegelU m₂ (siegelAction m₁ Ω) * (siegelP m₂ (siegelAction m₁ Ω))⁻¹ := by
        rw [Matrix.mul_assoc (siegelU m₂ (siegelAction m₁ Ω)), hcancel]; simp
    _ = siegelAction m₂ (siegelAction m₁ Ω) := by rfl

theorem siegelJ_cocycle {s : ℕ} (m₂ m₁ : SpMove s)
    (Ω : Matrix (Fin s) (Fin s) ℂ) (h₁ : IsUnit (siegelP m₁ Ω).det) :
    siegelJ (m₂.comp m₁) Ω = siegelJ m₂ (siegelAction m₁ Ω) * siegelJ m₁ Ω := by
  unfold siegelJ
  rw [siegelP_comp_eq m₂ m₁ Ω h₁, Matrix.mul_inv_rev, Matrix.transpose_mul]

def ListValid {s : ℕ} : List (SpMove s) → Matrix (Fin s) (Fin s) ℂ → Prop
  | [], _ => True
  | m :: ms, Ω => IsUnit (siegelP m Ω).det ∧ ListValid ms (siegelAction m Ω)

def actList {s : ℕ} :
    List (SpMove s) → Matrix (Fin s) (Fin s) ℂ → Matrix (Fin s) (Fin s) ℂ
  | [], Ω => Ω
  | m :: ms, Ω => actList ms (siegelAction m Ω)

def totalJ {s : ℕ} :
    List (SpMove s) → Matrix (Fin s) (Fin s) ℂ → Matrix (Fin s) (Fin s) ℂ
  | [], _ => 1
  | m :: ms, Ω => totalJ ms (siegelAction m Ω) * siegelJ m Ω

def totalMove {s : ℕ} : List (SpMove s) → SpMove s
  | [] => SpMove.id s
  | m :: ms => (totalMove ms).comp m

theorem ListValid.totalMove_P_isUnit {s : ℕ} :
    ∀ (ms : List (SpMove s)) (Ω : Matrix (Fin s) (Fin s) ℂ),
      ListValid ms Ω → IsUnit (siegelP (totalMove ms) Ω).det
  | [], Ω, _ => by
      have h : siegelP (totalMove (s := s) []) Ω = 1 := by simp [totalMove, siegelP_id]
      rw [h, Matrix.det_one]; exact isUnit_one
  | m :: ms, Ω, hvalid => by
      rcases hvalid with ⟨hPm, htail⟩
      have hrest := ListValid.totalMove_P_isUnit ms (siegelAction m Ω) htail
      have hcomp : siegelP (totalMove (m :: ms)) Ω =
          siegelP (totalMove ms) (siegelAction m Ω) * siegelP m Ω := by
        change siegelP ((totalMove ms).comp m) Ω = _
        exact siegelP_comp_eq (totalMove ms) m Ω hPm
      rw [hcomp, Matrix.det_mul]
      exact hrest.mul hPm

theorem totalMove_action_eq_actList {s : ℕ} :
    ∀ (ms : List (SpMove s)) (Ω : Matrix (Fin s) (Fin s) ℂ),
      ListValid ms Ω → siegelAction (totalMove ms) Ω = actList ms Ω
  | [], Ω, _ => by simp [totalMove, actList, siegelAction_id]
  | m :: ms, Ω, hvalid => by
      rcases hvalid with ⟨hPm, htail⟩
      change siegelAction ((totalMove ms).comp m) Ω = actList ms (siegelAction m Ω)
      rw [siegelAction_comp (totalMove ms) m Ω hPm]
      rw [totalMove_action_eq_actList ms (siegelAction m Ω) htail]

theorem totalMove_J_eq_totalJ {s : ℕ} :
    ∀ (ms : List (SpMove s)) (Ω : Matrix (Fin s) (Fin s) ℂ),
      ListValid ms Ω → siegelJ (totalMove ms) Ω = totalJ ms Ω
  | [], Ω, _ => by simp [totalMove, totalJ, siegelJ_id]
  | m :: ms, Ω, hvalid => by
      rcases hvalid with ⟨hPm, htail⟩
      change siegelJ ((totalMove ms).comp m) Ω =
        totalJ ms (siegelAction m Ω) * siegelJ m Ω
      rw [siegelJ_cocycle (totalMove ms) m Ω hPm]
      rw [totalMove_J_eq_totalJ ms (siegelAction m Ω) htail]

theorem imPart_totalMove_eq_totalJ {s : ℕ} :
    ∀ (ms : List (SpMove s)) (Ω : Matrix (Fin s) (Fin s) ℂ),
      ListValid ms Ω → Ωᵀ = Ω →
      realToComplex (imPart (siegelAction (totalMove ms) Ω)) =
        totalJ ms Ω * realToComplex (imPart Ω) * (totalJ ms Ω)ᴴ
  | [], Ω, _, _ => by simp [totalMove, totalJ, siegelAction_id]
  | m :: ms, Ω, hvalid, hΩ => by
      rcases hvalid with ⟨hPm, htail⟩
      have hΩ₁ : (siegelAction m Ω)ᵀ = siegelAction m Ω := siegelAction_symm m hΩ hPm
      have hstep := imPart_siegelAction_eq_J_imPart_Jstar m hΩ hPm
      have hrec := imPart_totalMove_eq_totalJ ms (siegelAction m Ω) htail hΩ₁
      have hact : siegelAction (totalMove (m :: ms)) Ω =
          siegelAction (totalMove ms) (siegelAction m Ω) := by
        change siegelAction ((totalMove ms).comp m) Ω = _
        exact siegelAction_comp (totalMove ms) m Ω hPm
      rw [hact, hrec, hstep]
      change totalJ ms (siegelAction m Ω) *
          (siegelJ m Ω * realToComplex (imPart Ω) * (siegelJ m Ω)ᴴ) *
          (totalJ ms (siegelAction m Ω))ᴴ =
        (totalJ ms (siegelAction m Ω) * siegelJ m Ω) * realToComplex (imPart Ω) *
          (totalJ ms (siegelAction m Ω) * siegelJ m Ω)ᴴ
      rw [Matrix.conjTranspose_mul]
      noncomm_ring

theorem imPart_totalMove_eq_totalJ_of_complexPair {s : ℕ}
    (ms : List (SpMove s)) (X Y : Matrix (Fin s) (Fin s) ℝ)
    (hvalid : ListValid ms (complexPair X Y)) (hX : Xᵀ = X) (hYpd : Y.PosDef) :
    realToComplex (imPart (siegelAction (totalMove ms) (complexPair X Y))) =
      totalJ ms (complexPair X Y) * realToComplex Y * (totalJ ms (complexPair X Y))ᴴ := by
  have hY : Yᵀ = Y := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hYpd.isHermitian.eq
  have hΩ : (complexPair X Y)ᵀ = complexPair X Y := by
    rw [complexPair_transpose, hX, hY]
  have h := imPart_totalMove_eq_totalJ ms (complexPair X Y) hvalid hΩ
  simpa [imPart_complexPair] using h

/-! ## 7. Inverse quadratic identity -/

def rowEmbed {s : ℕ} (C D : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
  fromBlocks C (-D) 0 0

def Hminus {s : ℕ} (X Y : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
  fromBlocks (Y + X * Y⁻¹ * X) (-(X * Y⁻¹)) (-(Y⁻¹ * X)) Y⁻¹

def Hquad {s : ℕ} (C D X Y : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  (rowEmbed C D * Hminus X Y * (rowEmbed C D)ᵀ).toBlocks₁₁

def invR {s : ℕ} (m : SpMove s) (X : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  m.Cr * X + m.Dr

def invS {s : ℕ} (m : SpMove s) (Y : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  m.Cr * Y

theorem rowEmbed_transpose {s : ℕ} (C D : Matrix (Fin s) (Fin s) ℝ) :
    (rowEmbed C D)ᵀ = fromBlocks Cᵀ 0 (-Dᵀ) 0 := by
  unfold rowEmbed
  rw [fromBlocks_transpose]
  simp

theorem Hquad_eq {s : ℕ} (C D X Y : Matrix (Fin s) (Fin s) ℝ) :
    Hquad C D X Y = C * Y * Cᵀ + (C * X + D) * Y⁻¹ * (X * Cᵀ + Dᵀ) := by
  unfold Hquad Hminus
  rw [rowEmbed_transpose]
  unfold rowEmbed
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    toBlocks_fromBlocks₁₁]
  noncomm_ring

theorem complex_factor_product_eq {s : ℕ} (R S Y : Matrix (Fin s) (Fin s) ℝ)
    (hYinv : Y * Y⁻¹ = 1)
    (hRS : R * Y⁻¹ * Sᵀ = S * Y⁻¹ * Rᵀ) :
    (realToComplex R - Complex.I • realToComplex S) * realToComplex (Y⁻¹) *
      (realToComplex Rᵀ + Complex.I • realToComplex Sᵀ)
    = realToComplex (R * Y⁻¹ * Rᵀ + S * Y⁻¹ * Sᵀ) := by
  set Rc := realToComplex R
  set Sc := realToComplex S
  set Yi := realToComplex (Y⁻¹)
  set Rt := realToComplex Rᵀ
  set St := realToComplex Sᵀ
  set I₁ : Matrix (Fin s) (Fin s) ℂ := Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ)
  have hIcomm : ∀ A : Matrix (Fin s) (Fin s) ℂ, I₁ * A = A * I₁ := by
    intro A
    simp only [I₁, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have hI2 : I₁ * I₁ = -1 := by
    simp only [I₁, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      Complex.I_mul_I]
    simp
  have hRS_c : Rc * Yi * St = Sc * Yi * Rt := by
    have h := congr_arg realToComplex hRS
    simpa [Rc, Sc, Yi, Rt, St] using h
  have hsc : Complex.I • realToComplex S = I₁ * Sc := by
    simp [I₁, Sc]
  have hst : Complex.I • realToComplex Sᵀ = I₁ * St := by
    simp [I₁, St]
  rw [hsc, hst]
  have h_expand : (Rc - I₁ * Sc) * Yi * (Rt + I₁ * St)
      = Rc * Yi * Rt + Rc * Yi * (I₁ * St) - (I₁ * Sc) * Yi * Rt
        - (I₁ * Sc) * Yi * (I₁ * St) := by
    noncomm_ring
  rw [h_expand]
  have ht1 : Rc * Yi * (I₁ * St) = (Rc * Yi * St) * I₁ := by
    calc Rc * Yi * (I₁ * St)
        = Rc * Yi * (St * I₁) := by rw [hIcomm St]
      _ = (Rc * Yi * St) * I₁ := by noncomm_ring
  have ht2 : (I₁ * Sc) * Yi * Rt = (Sc * Yi * Rt) * I₁ := by
    calc (I₁ * Sc) * Yi * Rt
        = (Sc * I₁) * Yi * Rt := by rw [hIcomm Sc]
      _ = Sc * (I₁ * (Yi * Rt)) := by noncomm_ring
      _ = Sc * ((Yi * Rt) * I₁) := by rw [hIcomm (Yi * Rt)]
      _ = (Sc * Yi * Rt) * I₁ := by noncomm_ring
  have ht3 : (I₁ * Sc) * Yi * (I₁ * St) = -(Sc * Yi * St) := by
    calc (I₁ * Sc) * Yi * (I₁ * St)
        = (Sc * I₁) * Yi * (St * I₁) := by rw [hIcomm Sc, hIcomm St]
      _ = Sc * (I₁ * (Yi * (St * I₁))) := by noncomm_ring
      _ = Sc * ((Yi * (St * I₁)) * I₁) := by rw [hIcomm (Yi * (St * I₁))]
      _ = Sc * Yi * St * (I₁ * I₁) := by noncomm_ring
      _ = -(Sc * Yi * St) := by rw [hI2]; simp
  rw [ht1, ht2, ht3]
  have hcancel : (Rc * Yi * St - Sc * Yi * Rt) * I₁ = 0 := by
    rw [hRS_c, sub_self, Matrix.zero_mul]
  rw [show Rc * Yi * Rt + (Rc * Yi * St) * I₁ - (Sc * Yi * Rt) * I₁ - (-(Sc * Yi * St))
      = Rc * Yi * Rt + (Rc * Yi * St - Sc * Yi * Rt) * I₁ + Sc * Yi * St by noncomm_ring,
      hcancel, add_zero]
  simp [Rc, Sc, Yi, Rt, St]

theorem inverse_imPart_siegelAction_eq_Hquad {s : ℕ} (m : SpMove s)
    {X Y : Matrix (Fin s) (Fin s) ℝ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hX : Xᵀ = X) (hYpd : Y.PosDef)
    (hΩ : Ω = complexPair X Y) (hP : IsUnit (siegelP m Ω).det) :
    (imPart (siegelAction m Ω))⁻¹ = Hquad m.Cr m.Dr X Y := by
  have hY : Yᵀ = Y := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hYpd.isHermitian.eq
  have hYunit : IsUnit Y.det := isUnit_iff_ne_zero.mpr (ne_of_gt hYpd.det_pos)
  have hΩsymm : Ωᵀ = Ω := by rw [hΩ, complexPair_transpose, hX, hY]
  have hWim : realToComplex (imPart (siegelAction m Ω)) =
      siegelJ m Ω * realToComplex Y * (siegelJ m Ω)ᴴ := by
    have h := imPart_siegelAction_eq_J_imPart_Jstar m (Ω := Ω) hΩsymm hP
    simpa [hΩ, imPart_complexPair] using h
  have hJ_eq_Pt : siegelJ m Ω = ((siegelP m Ω)ᵀ)⁻¹ := by
    simp [siegelJ, Matrix.transpose_nonsing_inv]
  have hmap_conj : conjMat (siegelP m Ω) = ((siegelP m Ω)ᵀ)ᴴ := by
    rw [Matrix.transpose_conjTranspose]
    ext i j
    simp only [conjMat, Matrix.map_apply, starRingEnd_apply]
  have hJstar : (conjMat (siegelP m Ω))⁻¹ = (siegelJ m Ω)ᴴ := by
    rw [hJ_eq_Pt, Matrix.conjTranspose_nonsing_inv, ← hmap_conj]
  have hWim_P : realToComplex (imPart (siegelAction m Ω)) =
      ((siegelP m Ω)ᵀ)⁻¹ * realToComplex Y * (conjMat (siegelP m Ω))⁻¹ := by
    rw [hWim, ← hJstar, hJ_eq_Pt]
  have hPbar_eq : conjMat (siegelP m Ω) =
      realToComplex (invR m X) - Complex.I • realToComplex (invS m Y) := by
    have h : conjMat (siegelP m Ω) =
        realToComplex m.Cr * (realToComplex X - Complex.I • realToComplex Y) +
          realToComplex m.Dr := by
      rw [conjMat_siegelP_eq m Ω, hΩ, conjMat_complexPair]
    calc conjMat (siegelP m Ω)
        = realToComplex m.Cr * (realToComplex X - Complex.I • realToComplex Y) +
            realToComplex m.Dr := h
      _ = (realToComplex m.Cr * realToComplex X - Complex.I •
            (realToComplex m.Cr * realToComplex Y)) + realToComplex m.Dr := by
            rw [Matrix.mul_sub, Matrix.mul_smul]
      _ = realToComplex (m.Cr * X) - Complex.I • realToComplex (m.Cr * Y) +
            realToComplex m.Dr := by
            rw [← realToComplex_mul, ← realToComplex_mul]
      _ = realToComplex (invR m X) - Complex.I • realToComplex (invS m Y) := by
            simp only [invR, invS]
            rw [realToComplex_add]
            abel
  have hRtrans : (invR m X)ᵀ = X * m.Crᵀ + m.Drᵀ := by
    simp [invR, Matrix.transpose_add, Matrix.transpose_mul, hX]
  have hStrans : (invS m Y)ᵀ = Y * m.Crᵀ := by
    simp [invS, Matrix.transpose_mul, hY]
  have hPtrans_eq : (siegelP m Ω)ᵀ =
      realToComplex (invR m X)ᵀ + Complex.I • realToComplex (invS m Y)ᵀ := by
    calc (siegelP m Ω)ᵀ
        = Ωᵀ * (realToComplex m.Cr)ᵀ + (realToComplex m.Dr)ᵀ := by
            simp [siegelP, Matrix.transpose_add, Matrix.transpose_mul]
      _ = Ω * (realToComplex m.Cr)ᵀ + (realToComplex m.Dr)ᵀ := by rw [hΩsymm]
      _ = (realToComplex X + Complex.I • realToComplex Y) *
            (realToComplex m.Cr)ᵀ + (realToComplex m.Dr)ᵀ := by rw [hΩ, complexPair]
      _ = realToComplex (X * m.Crᵀ) + Complex.I • realToComplex (Y * m.Crᵀ) +
            realToComplex m.Drᵀ := by
            rw [Matrix.add_mul, Matrix.smul_mul]
            simp only [← realToComplex_mul, ← realToComplex_transpose]
      _ = realToComplex (X * m.Crᵀ + m.Drᵀ) + Complex.I • realToComplex (Y * m.Crᵀ) := by
            rw [realToComplex_add]; abel
      _ = realToComplex (invR m X)ᵀ + Complex.I • realToComplex (invS m Y)ᵀ := by
            rw [hRtrans, hStrans]
  have hCD : m.Dr * m.Crᵀ = m.Cr * m.Drᵀ := by
    have hC := (siegel_block_relations_t m).2.1.symm
    have h : realToComplex (m.Dr * m.Crᵀ) = realToComplex (m.Cr * m.Drᵀ) := by
      simpa only [realToComplex_mul, realToComplex_transpose] using hC
    ext i j; exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)
  have hYleft := Matrix.nonsing_inv_mul Y hYunit
  have hYright := Matrix.mul_nonsing_inv Y hYunit
  have hRS : invR m X * Y⁻¹ * (invS m Y)ᵀ = invS m Y * Y⁻¹ * (invR m X)ᵀ := by
    rw [hStrans, hRtrans]
    unfold invR invS
    have hlhs : (m.Cr * X + m.Dr) * Y⁻¹ * (Y * m.Crᵀ) =
        m.Cr * X * m.Crᵀ + m.Dr * m.Crᵀ := by
      calc (m.Cr * X + m.Dr) * Y⁻¹ * (Y * m.Crᵀ)
          = (m.Cr * X + m.Dr) * (Y⁻¹ * Y) * m.Crᵀ := by simp only [Matrix.mul_assoc]
        _ = (m.Cr * X + m.Dr) * m.Crᵀ := by rw [hYleft, Matrix.mul_one]
        _ = m.Cr * X * m.Crᵀ + m.Dr * m.Crᵀ := Matrix.add_mul _ _ _
    have hrhs : (m.Cr * Y) * Y⁻¹ * (X * m.Crᵀ + m.Drᵀ) =
        m.Cr * X * m.Crᵀ + m.Cr * m.Drᵀ := by
      calc (m.Cr * Y) * Y⁻¹ * (X * m.Crᵀ + m.Drᵀ)
          = m.Cr * (Y * Y⁻¹) * (X * m.Crᵀ + m.Drᵀ) := by simp only [Matrix.mul_assoc]
        _ = m.Cr * (X * m.Crᵀ + m.Drᵀ) := by rw [hYright, Matrix.mul_one]
        _ = m.Cr * X * m.Crᵀ + m.Cr * m.Drᵀ := by rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
    rw [hlhs, hrhs, hCD]
  have hS_trans : invS m Y * Y⁻¹ * (invS m Y)ᵀ = m.Cr * Y * m.Crᵀ := by
    unfold invS
    rw [Matrix.transpose_mul, hY]
    calc m.Cr * Y * Y⁻¹ * (Y * m.Crᵀ)
        = m.Cr * (Y * Y⁻¹) * (Y * m.Crᵀ) := by simp only [Matrix.mul_assoc]
      _ = m.Cr * Y * m.Crᵀ := by rw [hYright, Matrix.mul_one, Matrix.mul_assoc]
  have hHreal : Hquad m.Cr m.Dr X Y =
      invR m X * Y⁻¹ * (invR m X)ᵀ + invS m Y * Y⁻¹ * (invS m Y)ᵀ := by
    rw [Hquad_eq]
    rw [← hS_trans, ← hRtrans]
    unfold invR
    abel
  have hcomplexProd : conjMat (siegelP m Ω) * realToComplex (Y⁻¹) * (siegelP m Ω)ᵀ =
      realToComplex (invR m X * Y⁻¹ * (invR m X)ᵀ +
        invS m Y * Y⁻¹ * (invS m Y)ᵀ) := by
    rw [hPbar_eq, hPtrans_eq]
    exact complex_factor_product_eq (invR m X) (invS m Y) Y hYright hRS
  have hHembed : realToComplex (Hquad m.Cr m.Dr X Y) =
      conjMat (siegelP m Ω) * (realToComplex Y)⁻¹ * (siegelP m Ω)ᵀ := by
    rw [hHreal, ← hcomplexProd, realToComplex_inv Y hYunit]
  have hPbar_left : (conjMat (siegelP m Ω))⁻¹ * conjMat (siegelP m Ω) = 1 := by
    rw [← conjMat_inv _ hP, ← conjMat_mul, Matrix.nonsing_inv_mul _ hP, conjMat_one]
  have hPt_left : ((siegelP m Ω)ᵀ)⁻¹ * (siegelP m Ω)ᵀ = 1 :=
    Matrix.nonsing_inv_mul _ (by simpa [Matrix.det_transpose] using hP)
  have hYcMul : realToComplex Y * (realToComplex Y)⁻¹ = 1 := by
    rw [← realToComplex_inv Y hYunit, ← realToComplex_mul, Matrix.mul_nonsing_inv Y hYunit,
      realToComplex_one]
  have hprod : realToComplex (imPart (siegelAction m Ω)) *
      realToComplex (Hquad m.Cr m.Dr X Y) = 1 := by
    rw [hWim_P, hHembed]
    calc (((siegelP m Ω)ᵀ)⁻¹ * realToComplex Y * (conjMat (siegelP m Ω))⁻¹) *
          (conjMat (siegelP m Ω) * (realToComplex Y)⁻¹ * (siegelP m Ω)ᵀ)
        = ((siegelP m Ω)ᵀ)⁻¹ * realToComplex Y *
            ((conjMat (siegelP m Ω))⁻¹ * conjMat (siegelP m Ω)) *
            (realToComplex Y)⁻¹ * (siegelP m Ω)ᵀ := by noncomm_ring
      _ = ((siegelP m Ω)ᵀ)⁻¹ * (realToComplex Y * (realToComplex Y)⁻¹) *
            (siegelP m Ω)ᵀ := by
            rw [hPbar_left]
            simp only [Matrix.mul_one]
            noncomm_ring
      _ = ((siegelP m Ω)ᵀ)⁻¹ * 1 * (siegelP m Ω)ᵀ := by rw [hYcMul]
      _ = ((siegelP m Ω)ᵀ)⁻¹ * (siegelP m Ω)ᵀ := by rw [Matrix.mul_one]
      _ = 1 := hPt_left
  have hrealprod : imPart (siegelAction m Ω) * Hquad m.Cr m.Dr X Y = 1 := by
    apply realToComplex_injective
    rw [realToComplex_mul, realToComplex_one]
    exact hprod
  exact Matrix.inv_eq_right_inv hrealprod

/-! ## 8. Floating-point LLL drift bound -/

def quadNormSq {s : ℕ} (v : Fin s → ℝ) : ℝ := ∑ i, (v i) ^ 2

theorem quadNormSq_nonneg {s : ℕ} (v : Fin s → ℝ) : 0 ≤ quadNormSq v := by
  unfold quadNormSq
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

def QuadraticPerturbationBound {s : ℕ} (E : Matrix (Fin s) (Fin s) ℝ) (ε : ℝ) : Prop :=
  ∀ v : Fin s → ℝ, |dotProduct v (E.mulVec v)| ≤ ε * quadNormSq v

def LowerEigenBound {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ v : Fin s → ℝ, lam * quadNormSq v ≤ dotProduct v (Y.mulVec v)

theorem perturbation_lower_bound {s : ℕ}
    {Y E : Matrix (Fin s) (Fin s) ℝ} {lam eps : ℝ}
    (hY : LowerEigenBound Y lam)
    (hE : QuadraticPerturbationBound E eps) (heps : eps ≤ lam / 4) :
    ∀ v : Fin s → ℝ,
      (3 / 4) * lam * quadNormSq v ≤ dotProduct v ((Y + E).mulVec v) := by
  intro v
  have hq := quadNormSq_nonneg v
  have hYv := hY.2 v
  have hEle := (abs_le.mp (hE v)).1
  have hmul : eps * quadNormSq v ≤ (lam / 4) * quadNormSq v :=
    mul_le_mul_of_nonneg_right heps hq
  have hlin : dotProduct v ((Y + E).mulVec v) =
      dotProduct v (Y.mulVec v) + dotProduct v (E.mulVec v) := by
    simp [Matrix.add_mulVec, dotProduct_add]
  rw [hlin]
  linarith

theorem finite_sum_perturbation_lower_bound {s t : ℕ}
    {Y : Matrix (Fin s) (Fin s) ℝ} {lam : ℝ}
    (hY : LowerEigenBound Y lam)
    (E : Fin t → Matrix (Fin s) (Fin s) ℝ) (eps : Fin t → ℝ)
    (hE : ∀ k, QuadraticPerturbationBound (E k) (eps k)) :
    ∀ v : Fin s → ℝ,
      (lam - ∑ k : Fin t, eps k) * quadNormSq v ≤
        dotProduct v ((Y + ∑ k : Fin t, E k).mulVec v) := by
  intro v
  have hq := quadNormSq_nonneg v
  have hYv := hY.2 v
  have hlin : dotProduct v ((Y + ∑ k : Fin t, E k).mulVec v) =
      dotProduct v (Y.mulVec v) + ∑ k : Fin t, dotProduct v ((E k).mulVec v) := by
    rw [Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum]
  have hsum_le : ∑ k : Fin t, (-(eps k * quadNormSq v)) ≤
      ∑ k : Fin t, dotProduct v ((E k).mulVec v) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact (abs_le.mp (hE k v)).1
  have hneg : ∑ k : Fin t, (-(eps k * quadNormSq v)) =
      -((∑ k : Fin t, eps k) * quadNormSq v) := by
    simp only [Finset.sum_neg_distrib, Finset.sum_mul]
  have hsum_ge : -((∑ k : Fin t, eps k) * quadNormSq v) ≤
      ∑ k : Fin t, dotProduct v ((E k).mulVec v) := by
    rwa [← hneg]
  rw [hlin]
  have htarget : (lam - ∑ k : Fin t, eps k) * quadNormSq v =
      lam * quadNormSq v - (∑ k : Fin t, eps k) * quadNormSq v := by ring
  rw [htarget]
  linarith

theorem lll_drift_bound {s t : ℕ}
    {Y : Matrix (Fin s) (Fin s) ℝ} {lam : ℝ}
    (hY : LowerEigenBound Y lam)
    (E : Fin t → Matrix (Fin s) (Fin s) ℝ) (eps : Fin t → ℝ)
    (hE : ∀ k, QuadraticPerturbationBound (E k) (eps k))
    (P_sum : ℝ) (hPsum : (∑ k : Fin t, eps k) ≤ P_sum)
    (hbudget : P_sum ≤ lam / 8) :
    (∀ v : Fin s → ℝ, (3 / 4) * lam * quadNormSq v ≤
        dotProduct v ((Y + ∑ k : Fin t, E k).mulVec v)) ∧
    (∀ v : Fin s → ℝ, (lam - ∑ k : Fin t, eps k) * quadNormSq v ≤
        dotProduct v ((Y + ∑ k : Fin t, E k).mulVec v)) ∧
    ((∑ k : Fin t, eps k) ≤ (1 / 4) * (lam - ∑ k : Fin t, eps k)) ∧
    LowerEigenBound (Y + ∑ k : Fin t, E k) (lam - ∑ k : Fin t, eps k) := by
  have hsum := finite_sum_perturbation_lower_bound hY E eps hE
  have heps_le : (∑ k : Fin t, eps k) ≤ lam / 8 := le_trans hPsum hbudget
  have hpos : 0 < lam - ∑ k : Fin t, eps k := by linarith [hY.1]
  refine ⟨?_, hsum, ?_, ⟨hpos, hsum⟩⟩
  · intro v
    have hq := quadNormSq_nonneg v
    have h1 := hsum v
    have hcoef : (3 / 4) * lam ≤ lam - ∑ k : Fin t, eps k := by linarith
    have h2 := mul_le_mul_of_nonneg_right hcoef hq
    linarith
  · linarith

/-! ## 9. Multi-move inverse quadratic identity & integer lower-bound transfer -/

/-- Cumulative `Sp_{2s}(ℤ)` inverse quadratic identity across any valid move sequence:
    `Y_t⁻¹ = [C_t, -D_t] H(Ω₀) [C_t, -D_t]ᵀ` for `M_t = totalMove ms`. -/
theorem inverse_imPart_totalMove_eq_Hquad {s : ℕ}
    (ms : List (SpMove s)) (X Y : Matrix (Fin s) (Fin s) ℝ)
    (hvalid : ListValid ms (complexPair X Y))
    (hX : Xᵀ = X) (hYpd : Y.PosDef) :
    (imPart (actList ms (complexPair X Y)))⁻¹ =
      Hquad (totalMove ms).Cr (totalMove ms).Dr X Y := by
  have hact := totalMove_action_eq_actList ms (complexPair X Y) hvalid
  have hP := ListValid.totalMove_P_isUnit ms (complexPair X Y) hvalid
  rw [← hact]
  exact inverse_imPart_siegelAction_eq_Hquad (totalMove ms) hX hYpd rfl hP

/-- Quadratic-form equality linking `kᵀ Y_t⁻¹ k` to `vᵀ H(Ω₀) v` with `v = [C_t, -D_t]ᵀ k`. -/
theorem quadForm_inverse_imPart_totalMove_eq_Hminus {s : ℕ}
    (ms : List (SpMove s)) (X Y : Matrix (Fin s) (Fin s) ℝ)
    (hvalid : ListValid ms (complexPair X Y))
    (hX : Xᵀ = X) (hYpd : Y.PosDef) (k : Fin s → ℝ) :
    dotProduct k ((imPart (actList ms (complexPair X Y)))⁻¹.mulVec k) =
      dotProduct ((rowEmbed (totalMove ms).Cr (totalMove ms).Dr)ᵀ.mulVec (Sum.elim k 0))
        ((Hminus X Y).mulVec
          ((rowEmbed (totalMove ms).Cr (totalMove ms).Dr)ᵀ.mulVec (Sum.elim k 0))) := by
  rw [inverse_imPart_totalMove_eq_Hquad ms X Y hvalid hX hYpd]
  unfold Hquad
  set R := rowEmbed (totalMove ms).Cr (totalMove ms).Dr
  set v := Sum.elim k (0 : Fin s → ℝ)
  have hlhs : dotProduct k ((R * Hminus X Y * Rᵀ).toBlocks₁₁.mulVec k) =
      dotProduct v ((R * Hminus X Y * Rᵀ).mulVec v) := by
    simp [v, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.toBlocks₁₁]
  rw [hlhs]
  calc dotProduct v ((R * Hminus X Y * Rᵀ).mulVec v)
      = dotProduct v (R.mulVec ((Hminus X Y).mulVec (Rᵀ.mulVec v))) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = dotProduct (Rᵀ.mulVec v) ((Hminus X Y).mulVec (Rᵀ.mulVec v)) := by
          rw [Matrix.dotProduct_mulVec]
          congr 1; ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- For any `M ∈ Sp_{2s}(ℤ)` and nonzero integer vector `k ∈ ℤ^s \ {0}`, the bottom-block
    row image `v = [C, -D]ᵀ k ∈ ℤ^{2s}` is nonzero (hence `‖v‖² ≥ 1`). -/
theorem spMove_rowEmbed_int_nonzero {s : ℕ} (m : SpMove s)
    (k : Fin s → ℤ) (hk : k ≠ 0) :
    ∃ v : Fin s ⊕ Fin s → ℤ, v ≠ 0 ∧
      (∀ i, v (Sum.inl i) = (m.Cᵀ.mulVec k) i) ∧
      (∀ i, v (Sum.inr i) = -(m.Dᵀ.mulVec k) i) := by
  let v : Fin s ⊕ Fin s → ℤ := Sum.elim (m.Cᵀ.mulVec k) (-(m.Dᵀ.mulVec k))
  refine ⟨v, ?_, fun _ => rfl, fun _ => rfl⟩
  intro hv0
  have hCk : m.Cᵀ.mulVec k = 0 := by
    ext i; exact congr_fun hv0 (Sum.inl i)
  have hDk : m.Dᵀ.mulVec k = 0 := by
    ext i
    have hi : -(m.Dᵀ.mulVec k) i = 0 := congr_fun hv0 (Sum.inr i)
    exact neg_eq_zero.mp hi
  have hAB : m.A * m.Dᵀ - m.B * m.Cᵀ = 1 :=
    (isSymplectic_block_relations_transpose m.isSymp).2.2
  have hk0 : k = 0 := by
    calc k = (1 : Matrix (Fin s) (Fin s) ℤ).mulVec k := by simp
      _ = (m.A * m.Dᵀ - m.B * m.Cᵀ).mulVec k := by rw [← hAB]
      _ = m.A.mulVec (m.Dᵀ.mulVec k) - m.B.mulVec (m.Cᵀ.mulVec k) := by
            rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hDk, hCk]; simp
  exact hk hk0

end

end DbSp2sBridges.DirectBoxSp2sPrecisionBridge
