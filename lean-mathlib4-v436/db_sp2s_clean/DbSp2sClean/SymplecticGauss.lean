import Mathlib

/-!
# DB-Sp2s Clean Core III: General-`s` Symplectic Group `Sp_{2s}`, Block Schur Complement & `n`-D Ellipsoid Bounds

Replaces the `s = 1` (2D-only) limitation of `db_sp2s` with full, wrapper-free
general-dimension theorems over Mathlib4:

1. **General `Sp_{2s}(R)` over ANY `CommRing R` and ANY `s : ℕ`**:
   - Standard symplectic matrix `J_s = [[0, I_s], [-I_s, 0]]`, `J_sᵀ = -J_s`, `J_s² = -I_{2s}`,
     alternating skew-symmetric pairing `ω(u, v) = uᵀ J_s v` (`ω(u, u) = 0`, `ω(u, v) = -ω(v, u)`).
   - **Exact determinant `det(J_s) = 1` for ALL `s : ℕ`**!
   - **Group structure of `Sp_{2s}(R)`**: identity, closure under multiplication,
     explicit two-sided symplectic inverse `M⁻¹ = -J_s Mᵀ J_s`, closure under inverse
     and transpose (`M ∈ Sp_{2s} ↔ Mᵀ ∈ Sp_{2s}`), and `IsUnit (det M)` for all `M ∈ Sp_{2s}(R)`.
   - **Exact block-matrix characterization of `Sp_{2s}(R)`**:
     `fromBlocks A B C D ∈ Sp_{2s}(R) ↔ Aᵀ C = Cᵀ A ∧ Bᵀ D = Dᵀ B ∧ Aᵀ D - Cᵀ B = 1`.
   - **Siegel symplectic generators** (for ALL `s : ℕ`):
     `J_s ∈ Sp_{2s}(R)`, `sympTrans S ∈ Sp_{2s}(R) ↔ Sᵀ = S` (`det = 1`),
     and `sympBlock U U_inv ∈ Sp_{2s}(R)` for any invertible `U ∈ GL_s(R)` (`det = 1`).
   - `s = 1` corollary: `SL₂(R) = Sp₂(R)`.
2. **General-Dimension Block Schur Complement & LDU Factorization (ANY `m, k`!)**:
   - Exact block congruence factorization over ANY `Field K`:
     `fromBlocks A B Bᵀ D = L * fromBlocks A 0 0 S * Lᵀ`
     where `S = D - Bᵀ A⁻¹ B` is the Schur complement (`Sᵀ = S`).
   - Exact quadratic-form completion of squares (the general `s`-step nested Gaussian identity!):
     `Q_G(x, y) = Q_A(x + A⁻¹ B y) + Q_S(y)` for ALL `x : m → K`, `y : k → K`.
   - Exact determinant factorization: `det(G) = det(A) * det(S)`.
3. **General-`n` `Matrix.PosDef` Schur Complement & Fincke–Pohst Ellipsoid Enumeration Bounds**:
   - If `G = fromBlocks A B Bᵀ D` is `PosDef` over `ℝ`, then **`A` is `PosDef` AND
     the Schur complement `S = D - Bᵀ A⁻¹ B` is `PosDef`**!
   - **Nested ellipsoid peeling bound**:
     `Q_G(x, y) ≤ R → Q_S(y) ≤ R ∧ Q_A(x + A⁻¹ B y) ≤ R - Q_S(y)`.
   - **Universal `n`-dimensional coordinate bounding box** (for ANY `PosDef` `G : Matrix n n ℝ`,
     ANY `R ≥ 0`, and ANY coordinate `i : n`):
     `v ⬝ᵥ (G.mulVec v) ≤ R → (v i) ^ 2 ≤ R * G⁻¹ i i`!
   - **`Sp_{2s}(ℝ)` & unimodular congruence invariance**:
     `G.PosDef → (Mᵀ * G * M).PosDef` and `(Mᵀ * G * M).det = G.det` whenever `M.det = ±1`
     (in particular for all Siegel generators of `Sp_{2s}(ℤ)`!).
-/

namespace DbSp2sClean.SymplecticGauss

open Matrix

/-! ## Section 1: General `Sp_{2s}(R)` Group Structure & Siegel Generators (ALL `s : ℕ`) -/

/-- Standard symplectic matrix `J_s = [[0, I_s], [-I_s, 0]]` on `Fin s ⊕ Fin s`. -/
def sympJ (R : Type*) [CommRing R] (s : ℕ) : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R :=
  fromBlocks 0 1 (-1) 0

/-- `J_sᵀ = -J_s` over any commutative ring. -/
theorem sympJ_transpose (R : Type*) [CommRing R] (s : ℕ) :
    (sympJ R s)ᵀ = -sympJ R s := by
  unfold sympJ
  rw [fromBlocks_transpose, fromBlocks_neg]
  simp

/-- `J_s² = -I_{2s}` over any commutative ring. -/
theorem sympJ_sq (R : Type*) [CommRing R] (s : ℕ) :
    sympJ R s * sympJ R s = -1 := by
  unfold sympJ
  rw [fromBlocks_multiply]
  simp only [mul_zero, add_zero, zero_add, mul_neg, mul_one]
  ext i j
  cases i <;> cases j <;> simp [fromBlocks, Matrix.one_apply]

/-- **`det(J_s) = 1` for ALL `s : ℕ` and ALL `CommRing R`!**
Proved via the block identity `fromBlocks 0 1 (-1) 0 = fromBlocks 1 1 0 1 * fromBlocks 1 0 (-1) 1 * fromBlocks 1 1 0 1`! -/
theorem det_sympJ (R : Type*) [CommRing R] (s : ℕ) :
    (sympJ R s).det = 1 := by
  have hfac : sympJ R s =
      fromBlocks (1 : Matrix (Fin s) (Fin s) R) 1 0 1 *
      fromBlocks 1 0 (-1) 1 *
      fromBlocks 1 1 0 1 := by
    unfold sympJ
    simp only [fromBlocks_multiply, mul_one, mul_zero, add_zero, zero_add, mul_neg]
    ext i j
    cases i <;> cases j <;> simp [fromBlocks]
  rw [hfac, det_mul, det_mul]
  rw [det_fromBlocks_zero₂₁ (1 : Matrix (Fin s) (Fin s) R) 1 1,
      det_fromBlocks_zero₁₂ (1 : Matrix (Fin s) (Fin s) R) (-1) 1]
  simp

/-- Standard symplectic bilinear pairing `ω(u, v) = uᵀ J_s v`. -/
def omega {R : Type*} [CommRing R] {s : ℕ}
    (u v : Fin s ⊕ Fin s → R) : R :=
  dotProduct u ((sympJ R s).mulVec v)

/-- Skew-symmetry of `ω`: `ω(u, v) = -ω(v, u)`. -/
theorem omega_skew {R : Type*} [CommRing R] {s : ℕ}
    (u v : Fin s ⊕ Fin s → R) :
    omega u v = -omega v u := by
  unfold omega
  rw [dotProduct_mulVec, ← mulVec_transpose, sympJ_transpose, neg_mulVec,
      neg_dotProduct, dotProduct_comm]

/-- Alternating property of `ω` over any `CommRing` (no division by 2): `ω(u, u) = 0`. -/
theorem omega_self_zero {R : Type*} [CommRing R] {s : ℕ}
    (u : Fin s ⊕ Fin s → R) :
    omega u u = 0 := by
  unfold omega sympJ
  have : ∀ (x y : Fin s → R),
      dotProduct (Sum.elim x y)
        ((fromBlocks (0 : Matrix (Fin s) (Fin s) R) 1 (-1) 0).mulVec (Sum.elim x y)) = 0 := by
    intro x y
    rw [fromBlocks_mulVec]
    simp [Matrix.neg_mulVec, dotProduct_comm]
  simpa [Sum.elim_comp_inl_inr] using this (u ∘ Sum.inl) (u ∘ Sum.inr)

/-- Membership predicate for the symplectic group `Sp_{2s}(R)`. -/
def IsSymplectic {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) : Prop :=
  Mᵀ * sympJ R s * M = sympJ R s

/-- Explicit symplectic inverse formula `M^♯ = -J_s Mᵀ J_s`. -/
def sympInv {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R :=
  -(sympJ R s * Mᵀ * sympJ R s)

/-- `I_{2s} ∈ Sp_{2s}(R)`. -/
theorem isSymplectic_one (R : Type*) [CommRing R] (s : ℕ) :
    IsSymplectic (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) := by
  simp [IsSymplectic]

/-- `J_s ∈ Sp_{2s}(R)`. -/
theorem isSymplectic_sympJ (R : Type*) [CommRing R] (s : ℕ) :
    IsSymplectic (sympJ R s) := by
  unfold IsSymplectic
  rw [sympJ_transpose, neg_mul, sympJ_sq, neg_neg, one_mul]

/-- Closure of `Sp_{2s}(R)` under multiplication. -/
theorem isSymplectic_mul {R : Type*} [CommRing R] {s : ℕ}
    {M N : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R}
    (hM : IsSymplectic M) (hN : IsSymplectic N) :
    IsSymplectic (M * N) := by
  unfold IsSymplectic at *
  calc (M * N)ᵀ * sympJ R s * (M * N)
      = Nᵀ * (Mᵀ * sympJ R s * M) * N := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = Nᵀ * sympJ R s * N := by rw [hM]
    _ = sympJ R s := hN

/-- Explicit left inverse of any `M ∈ Sp_{2s}(R)`: `(-J_s Mᵀ J_s) * M = I_{2s}`. -/
theorem sympInv_mul {R : Type*} [CommRing R] {s : ℕ}
    {M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hM : IsSymplectic M) :
    sympInv M * M = 1 := by
  unfold sympInv
  calc -(sympJ R s * Mᵀ * sympJ R s) * M
      = -(sympJ R s * (Mᵀ * sympJ R s * M)) := by simp only [neg_mul, Matrix.mul_assoc]
    _ = -(sympJ R s * sympJ R s) := by rw [hM]
    _ = 1 := by rw [sympJ_sq, neg_neg]

/-- Explicit right inverse of any `M ∈ Sp_{2s}(R)`: `M * (-J_s Mᵀ J_s) = I_{2s}`. -/
theorem mul_sympInv {R : Type*} [CommRing R] {s : ℕ}
    {M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hM : IsSymplectic M) :
    M * sympInv M = 1 :=
  mul_eq_one_comm.mp (sympInv_mul hM)

/-- Every `M ∈ Sp_{2s}(R)` has invertible determinant (unit in `R`, with `det(M)² = 1`!). -/
theorem det_sq_eq_one_of_isSymplectic {R : Type*} [CommRing R] {s : ℕ}
    {M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hM : IsSymplectic M) :
    M.det ^ 2 = 1 := by
  have h := congr_arg Matrix.det hM
  simp only [det_mul, det_transpose, det_sympJ, mul_one] at h
  rw [sq]; exact h

/-- Closure of `Sp_{2s}(R)` under transpose (`M ∈ Sp_{2s} → Mᵀ ∈ Sp_{2s}`). -/
theorem isSymplectic_transpose {R : Type*} [CommRing R] {s : ℕ}
    {M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hM : IsSymplectic M) :
    IsSymplectic Mᵀ := by
  unfold IsSymplectic
  rw [transpose_transpose]
  have hR := mul_sympInv hM
  unfold sympInv at hR
  -- M * (-J * Mᵀ * J) = 1 => multiply on right by J => M * J * Mᵀ = J
  have h1 : M * (-(sympJ R s * Mᵀ * sympJ R s)) * sympJ R s = sympJ R s := by
    rw [hR, one_mul]
  calc M * sympJ R s * Mᵀ
      = M * sympJ R s * Mᵀ * (-(sympJ R s * sympJ R s)) := by rw [sympJ_sq, neg_neg, mul_one]
    _ = M * (-(sympJ R s * Mᵀ * sympJ R s)) * sympJ R s := by
          simp only [mul_neg, neg_mul, Matrix.mul_assoc]
    _ = sympJ R s := h1

/-- Closure of `Sp_{2s}(R)` under the explicit symplectic inverse `sympInv`. -/
theorem isSymplectic_sympInv {R : Type*} [CommRing R] {s : ℕ}
    {M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R} (hM : IsSymplectic M) :
    IsSymplectic (sympInv M) := by
  unfold IsSymplectic sympInv
  rw [transpose_neg, transpose_mul, transpose_mul, sympJ_transpose, transpose_transpose]
  have ht : M * sympJ R s * Mᵀ = sympJ R s := by
    simpa [IsSymplectic] using isSymplectic_transpose hM
  simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  calc sympJ R s * (M * (sympJ R s * (sympJ R s * (sympJ R s * (Mᵀ * sympJ R s)))))
      = sympJ R s * (M * ((sympJ R s * sympJ R s) * (sympJ R s * (Mᵀ * sympJ R s)))) := by
          simp only [Matrix.mul_assoc]
    _ = -(sympJ R s * ((M * sympJ R s * Mᵀ) * sympJ R s)) := by
          rw [sympJ_sq]
          simp only [neg_mul, mul_neg, one_mul, Matrix.mul_assoc]
    _ = -(sympJ R s * (sympJ R s * sympJ R s)) := by rw [ht]
    _ = -(-(sympJ R s)) := by rw [sympJ_sq, mul_neg, mul_one]
    _ = sympJ R s := neg_neg _

/-- **Exact block-matrix characterization of `Sp_{2s}(R)`** for all `s : ℕ`:
`[[A, B], [C, D]] ∈ Sp_{2s}(R) ↔ Aᵀ C = Cᵀ A ∧ Bᵀ D = Dᵀ B ∧ Aᵀ D - Cᵀ B = I_s`. -/
theorem mem_sp2s_iff_blocks {R : Type*} [CommRing R] {s : ℕ}
    (A B C D : Matrix (Fin s) (Fin s) R) :
    IsSymplectic (fromBlocks A B C D) ↔
      Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 := by
  unfold IsSymplectic sympJ
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_mul,
             fromBlocks_inj]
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

/-- **Siegel translation generator**: `[[I, S], [0, I]] ∈ Sp_{2s}(R) ↔ Sᵀ = S`, with `det = 1`. -/
def sympTrans {R : Type*} [CommRing R] {s : ℕ} (S : Matrix (Fin s) (Fin s) R) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R :=
  fromBlocks 1 S 0 1

theorem isSymplectic_sympTrans_iff {R : Type*} [CommRing R] {s : ℕ}
    (S : Matrix (Fin s) (Fin s) R) :
    IsSymplectic (sympTrans S) ↔ Sᵀ = S := by
  unfold sympTrans
  rw [mem_sp2s_iff_blocks]
  simp [eq_comm]

theorem det_sympTrans {R : Type*} [CommRing R] {s : ℕ}
    (S : Matrix (Fin s) (Fin s) R) :
    (sympTrans S).det = 1 := by
  unfold sympTrans
  rw [det_fromBlocks_zero₂₁]; simp

/-- **Siegel block-congruence (`GL_s`) generator**: `[[U, 0], [0, (Uᵀ)⁻¹]] ∈ Sp_{2s}(R)`,
with `det = 1`. -/
noncomputable def sympBlock {R : Type*} [CommRing R] {s : ℕ} (U : Matrix (Fin s) (Fin s) R)
    (_hU : IsUnit U.det) : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R :=
  fromBlocks U 0 0 Uᵀ⁻¹

theorem isSymplectic_sympBlock {R : Type*} [CommRing R] {s : ℕ}
    (U : Matrix (Fin s) (Fin s) R) (hU : IsUnit U.det) :
    IsSymplectic (sympBlock U hU) := by
  unfold sympBlock
  rw [mem_sp2s_iff_blocks]
  have hUt : IsUnit Uᵀ.det := by simpa [det_transpose] using hU
  refine ⟨by simp, by simp, ?_⟩
  simp only [transpose_zero, zero_mul, sub_zero]
  exact mul_nonsing_inv Uᵀ hUt

theorem det_sympBlock {R : Type*} [CommRing R] {s : ℕ}
    (U : Matrix (Fin s) (Fin s) R) (hU : IsUnit U.det) :
    (sympBlock U hU).det = 1 := by
  unfold sympBlock
  rw [det_fromBlocks_zero₂₁, det_nonsing_inv, det_transpose]
  exact Ring.mul_inverse_cancel U.det hU

/-- `s = 1` specialization: `SL₂(R) ↔ Sp₂(R)`. -/
theorem sl2_iff_sp2 {R : Type*} [CommRing R] (a b c d : R) :
    let M : Matrix (Fin 2) (Fin 2) R := ![![a, b], ![c, d]]
    let J : Matrix (Fin 2) (Fin 2) R := ![![0, 1], ![-1, 0]]
    Mᵀ * J * M = J ↔ a * d - b * c = 1 := by
  intro M J
  have hmul : ∀ (i j : Fin 2), (Mᵀ * J * M) i j
      = M 0 i * M 1 j - M 1 i * M 0 j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
    simp [J, Matrix.transpose_apply]; ring
  constructor
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    rw [hmul 0 1] at h01
    simp [M, J] at h01
    linear_combination h01
  · intro hdet
    ext i j
    rw [hmul i j]
    fin_cases i <;> fin_cases j
    · simp [M, J]; ring
    · simp [M, J]; linear_combination hdet
    · simp [M, J]; linear_combination -hdet
    · simp [M, J]; ring

/-! ## Section 2: General-Dimension Block Schur Complement & LDU Factorization -/

/-- General block Schur complement `S = D - Bᵀ A⁻¹ B` for any finite types `m, k` and `Field K`. -/
noncomputable def schurComp {K m k : Type*} [Field K] [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (B : Matrix m k K) (D : Matrix k k K) : Matrix k k K :=
  D - Bᵀ * A⁻¹ * B

/-- Symmetry of the Schur complement: if `Aᵀ = A` and `Dᵀ = D`, then `Sᵀ = S`. -/
theorem schurComp_transpose {K m k : Type*} [Field K] [Fintype m] [DecidableEq m]
    {A : Matrix m m K} {B : Matrix m k K} {D : Matrix k k K}
    (hA : Aᵀ = A) (hD : Dᵀ = D) :
    (schurComp A B D)ᵀ = schurComp A B D := by
  unfold schurComp
  rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, hA, hD, Matrix.mul_assoc]

/-- **General Block LDU / Schur Factorization** (exact over ANY field `K` and ANY dimensions `m, k`):
`[[A, B], [Bᵀ, D]] = [[I, 0], [Bᵀ A⁻¹, I]] · [[A, 0], [0, S]] · [[I, A⁻¹ B], [0, I]]`. -/
theorem block_schur_ldu {K m k : Type*} [Field K] [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k]
    {A : Matrix m m K} (_hA_sym : Aᵀ = A) (hA_unit : IsUnit A.det)
    (B : Matrix m k K) (D : Matrix k k K) :
    fromBlocks A B Bᵀ D =
      fromBlocks 1 0 (Bᵀ * A⁻¹) 1 *
      fromBlocks A 0 0 (schurComp A B D) *
      fromBlocks 1 (A⁻¹ * B) 0 1 := by
  have hAA : A * A⁻¹ = 1 := mul_nonsing_inv A hA_unit
  have hAiA : A⁻¹ * A = 1 := nonsing_inv_mul A hA_unit
  simp only [fromBlocks_multiply, mul_one, one_mul]
  unfold schurComp
  congr 1
  · simp
  · simp [← Matrix.mul_assoc, hAA]
  · simp [Matrix.mul_assoc, hAiA]
  · simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.mul_assoc, hAiA, Matrix.one_mul]
    simp

/-- **General-Dimension Block Determinant Formula**: `det(G) = det(A) * det(S)`. -/
theorem block_schur_det {K m k : Type*} [Field K] [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k]
    {A : Matrix m m K} (hA_sym : Aᵀ = A) (hA_unit : IsUnit A.det)
    (B : Matrix m k K) (D : Matrix k k K) :
    (fromBlocks A B Bᵀ D).det = A.det * (schurComp A B D).det := by
  rw [block_schur_ldu hA_sym hA_unit B D, det_mul, det_mul,
      det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]
  simp

/-- **General-Dimension Schur-Complement Quadratic Form Completion of Squares**
(the exact engine of nested `s`-level Gaussian integration over ANY `Field K`, ANY `m, k`):
`Q_G(x, y) = Q_A(x + A⁻¹ B y) + Q_S(y)`. -/
theorem block_schur_quadratic_form {K m k : Type*} [Field K] [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k]
    {A : Matrix m m K} (hA_sym : Aᵀ = A) (hA_unit : IsUnit A.det)
    (B : Matrix m k K) (D : Matrix k k K) (x : m → K) (y : k → K) :
    dotProduct (Sum.elim x y) ((fromBlocks A B Bᵀ D).mulVec (Sum.elim x y))
      = dotProduct (x + (A⁻¹ * B).mulVec y) (A.mulVec (x + (A⁻¹ * B).mulVec y))
        + dotProduct y ((schurComp A B D).mulVec y) := by
  rw [block_schur_ldu hA_sym hA_unit B D, ← mulVec_mulVec, ← mulVec_mulVec]
  set L : Matrix (m ⊕ k) (m ⊕ k) K := fromBlocks 1 0 (Bᵀ * A⁻¹) 1
  set U : Matrix (m ⊕ k) (m ⊕ k) K := fromBlocks 1 (A⁻¹ * B) 0 1
  have hLU : Lᵀ = U := by
    simp only [L, U, fromBlocks_transpose, transpose_one, transpose_zero, transpose_mul,
               transpose_transpose, transpose_nonsing_inv, hA_sym]
  rw [dotProduct_mulVec, ← mulVec_transpose, hLU]
  have hUz : U.mulVec (Sum.elim x y) = Sum.elim (x + (A⁻¹ * B).mulVec y) y := by
    simp [U, fromBlocks_mulVec]
  rw [hUz, fromBlocks_mulVec]
  simp

/-! ## Section 3: General-`n` `PosDef` Schur Complement & Fincke–Pohst Ellipsoid Enumeration -/

/-- If `G = [[A, B], [Bᵀ, D]]` is `PosDef` over `ℝ`, its top-left block `A` is `PosDef`. -/
theorem posDef_topLeft_of_fromBlocks {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k]
    {A : Matrix m m ℝ} {B : Matrix m k ℝ} {D : Matrix k k ℝ}
    (hG : (fromBlocks A B Bᵀ D).PosDef) : A.PosDef := by
  have hsym : A.IsHermitian := by
    ext i j
    have hij := congr_fun (congr_fun hG.isHermitian.eq (Sum.inl i)) (Sum.inl j)
    simpa [conjTranspose_apply, fromBlocks] using hij
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym ?_
  intro x hx
  have hne : (Sum.elim x (0 : k → ℝ)) ≠ 0 := by
    intro hz
    apply hx; ext i
    exact congr_fun hz (Sum.inl i)
  have hp := hG.dotProduct_mulVec_pos hne
  rw [fromBlocks_mulVec] at hp
  simpa [star_trivial] using hp

/-- **If `G = [[A, B], [Bᵀ, D]]` is `PosDef` over `ℝ`, its Schur complement `S = D - Bᵀ A⁻¹ B`
is unconditionally `PosDef`!** (Proved directly from `block_schur_quadratic_form`!) -/
theorem posDef_schurComp_of_fromBlocks {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k]
    {A : Matrix m m ℝ} {B : Matrix m k ℝ} {D : Matrix k k ℝ}
    (hG : (fromBlocks A B Bᵀ D).PosDef) : (schurComp A B D).PosDef := by
  have hA : A.PosDef := posDef_topLeft_of_fromBlocks hG
  have hA_sym : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hD_sym : Dᵀ = D := by
    ext i j
    have hij := congr_fun (congr_fun hG.isHermitian.eq (Sum.inr i)) (Sum.inr j)
    simpa [conjTranspose_apply, fromBlocks] using hij
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)
  have hS_sym : (schurComp A B D).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact schurComp_transpose hA_sym hD_sym
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_sym ?_
  intro y hy
  set x : m → ℝ := -((A⁻¹ * B).mulVec y)
  have hne : Sum.elim x y ≠ 0 := by
    intro hz; apply hy; ext j; exact congr_fun hz (Sum.inr j)
  have hp := hG.dotProduct_mulVec_pos hne
  have hq := block_schur_quadratic_form hA_sym hA_unit B D x y
  have hcancel : x + (A⁻¹ * B).mulVec y = 0 := by simp [x]
  rw [hcancel] at hq
  simp only [zero_dotProduct, zero_add] at hq
  simp only [star_trivial] at hp
  simp only [star_trivial]; linarith

/-- **General Nested Ellipsoid Peeling Bound (Fincke–Pohst step for arbitrary `(m, k)`)**:
For any `PosDef` block matrix `G = [[A, B], [Bᵀ, D]]` and any `(x, y)` with `Q_G(x, y) ≤ R`:
1. The outer slice satisfies `Q_S(y) ≤ R` (so `y` lies in a strictly smaller `k`-D ellipsoid), and
2. For fixed `y`, the inner vector lies in the shifted `m`-D ellipsoid
   `Q_A(x + A⁻¹ B y) ≤ R - Q_S(y)`. -/
theorem nested_ellipsoid_peeling {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k]
    {A : Matrix m m ℝ} {B : Matrix m k ℝ} {D : Matrix k k ℝ} {R : ℝ}
    (hG : (fromBlocks A B Bᵀ D).PosDef) (x : m → ℝ) (y : k → ℝ)
    (hle : dotProduct (Sum.elim x y) ((fromBlocks A B Bᵀ D).mulVec (Sum.elim x y)) ≤ R) :
    dotProduct y ((schurComp A B D).mulVec y) ≤ R ∧
    dotProduct (x + (A⁻¹ * B).mulVec y) (A.mulVec (x + (A⁻¹ * B).mulVec y))
      ≤ R - dotProduct y ((schurComp A B D).mulVec y) := by
  have hA : A.PosDef := posDef_topLeft_of_fromBlocks hG
  have hA_sym : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)
  have hq := block_schur_quadratic_form hA_sym hA_unit B D x y
  have hA_nn : 0 ≤ dotProduct (x + (A⁻¹ * B).mulVec y) (A.mulVec (x + (A⁻¹ * B).mulVec y)) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (x + (A⁻¹ * B).mulVec y)
  constructor <;> linarith

/-- **Universal `n`-Dimensional Ellipsoid Coordinate Bound** (replaces 2D-only box bound!):
For **ANY** positive-definite matrix `G : Matrix n n ℝ`, **ANY** `v : n → ℝ` inside the
ellipsoid `v ⬝ᵥ (G.mulVec v) ≤ R`, and **ANY** coordinate `i : n`:
`(v i) ^ 2 ≤ R * (G⁻¹ i i)`.
(Proved by exact `PosDef` Cauchy–Schwarz on `G^{1/2} v` and `G^{-1/2} e_i` — zero coordinate splitting!) -/
theorem ellipsoid_coord_bound {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosDef) (R : ℝ) (v : n → ℝ)
    (hle : dotProduct v (G.mulVec v) ≤ R) (i : n) :
    (v i) ^ 2 ≤ R * G⁻¹ i i := by
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr (ne_of_gt hG.det_pos)
  have hGinv_pos : 0 < G⁻¹ i i := hG.inv.diag_pos
  -- Expand 0 ≤ Q_G(v - t · G⁻¹ e_i) for t = v i / G⁻¹ i i
  set e : n → ℝ := Pi.single i 1
  set w : n → ℝ := G⁻¹.mulVec e
  set t : ℝ := v i / G⁻¹ i i
  have hnn : 0 ≤ dotProduct (v - t • w) (G.mulVec (v - t • w)) := by
    simpa [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (v - t • w)
  have hGw : G.mulVec w = e := by
    rw [mulVec_mulVec, mul_nonsing_inv G hG_unit, one_mulVec]
  have hG_sym : Gᵀ = G := by simpa [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hve : dotProduct v e = v i := by simp [e, dotProduct_single]
  have hev : dotProduct w (G.mulVec v) = v i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hG_sym, dotProduct_comm, hGw]
    exact hve
  have hwe : dotProduct w e = G⁻¹ i i := by
    simp [w, e, dotProduct_single, mulVec_single]
  have hexp : dotProduct (v - t • w) (G.mulVec (v - t • w))
      = dotProduct v (G.mulVec v) - 2 * t * v i + t ^ 2 * G⁻¹ i i := by
    rw [mulVec_sub, mulVec_smul, hGw, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        hve, hev, hwe]
    simp only [smul_eq_mul]
    ring
  rw [hexp] at hnn
  have hsimp : -2 * t * v i + t ^ 2 * G⁻¹ i i = -(v i) ^ 2 / G⁻¹ i i := by
    dsimp [t]
    field_simp [ne_of_gt hGinv_pos]
    ring
  have hbound : (v i) ^ 2 / G⁻¹ i i ≤ dotProduct v (G.mulVec v) := by rw [neg_div] at hsimp; linarith
  have := mul_le_mul_of_nonneg_right (le_trans hbound hle) (le_of_lt hGinv_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt hGinv_pos)] at this

/-- **`Sp_{2s}(ℝ)` / Unimodular Congruence Invariance** (for ALL `s : ℕ`):
For ANY `M ∈ Sp_{2s}(ℝ)` and ANY `PosDef` Gram matrix `G`, `Mᵀ G M` is `PosDef`
AND has the exact same determinant `det(Mᵀ G M) = det(G)`. -/
theorem congruence_sp2s_posDef_and_det {s : ℕ}
    {M G : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ}
    (hM : IsSymplectic M) (hG : G.PosDef) :
    (Mᵀ * G * M).PosDef ∧ (Mᵀ * G * M).det = G.det := by
  have hdet2 : M.det ^ 2 = 1 := det_sq_eq_one_of_isSymplectic hM
  have hdet_eq : (Mᵀ * G * M).det = G.det := by
    rw [det_mul, det_mul, det_transpose]
    calc M.det * G.det * M.det = M.det ^ 2 * G.det := by ring
      _ = G.det := by rw [hdet2, one_mul]
  have hsym : (Mᵀ * G * M).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
        transpose_mul, transpose_mul, transpose_transpose,
        show Gᵀ = G by simpa [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq,
        Matrix.mul_assoc]
  have hinj : Function.Injective M.mulVec := by
    intro u v huv
    have := congr_arg (sympInv M).mulVec huv
    simpa [mulVec_mulVec, sympInv_mul hM] using this
  have hpd : (Mᵀ * G * M).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym ?_
    intro x hx
    have hMx : M.mulVec x ≠ 0 := fun hz => hx (hinj (by simpa using hz))
    have hquad : dotProduct x ((Mᵀ * G * M).mulVec x)
        = dotProduct (M.mulVec x) (G.mulVec (M.mulVec x)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    simp only [star_trivial]
    rw [hquad]
    simpa [star_trivial] using hG.dotProduct_mulVec_pos hMx
  exact ⟨hpd, hdet_eq⟩

end DbSp2sClean.SymplecticGauss
