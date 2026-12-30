import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Symplectic Modular Action, Gram Congruence, Exact `S₁` `LDLᵀ` Invariance, and Flip Termination

Pure-mathematics formalization of Section 1.1 and the exact `S₁` `LDLᵀ` invariance
and hysteresis flip termination bounds:
1. Standard symplectic form `J = [[0, I], [-I, 0]]`, symplectic predicate
   `IsSymplectic Γ` (`Γᵀ J Γ = J`), closure under `1`, `*`, and `Γ J Γᵀ = J`.
2. Elementary generators `deltaU U`, `shearT S`, and `flipS1 m` (rank-1 first-coordinate
   inversion on `Fin 1 ⊕ Fin m`), all proved symplectic.
3. Siegel upper half-space action `Ω' = (A Ω + B)(C Ω + D)⁻¹` for any `Γ ∈ Sp_{2s}(ℝ)`:
   invertibility of `C Ω + D`, symmetry of `Ω'`, exact imaginary-part transformation
   `Y' = (C Ω + D)^{-*} Y (C Ω + D)⁻¹`, positivity `Y'.PosDef`, determinant formula
   `det Y' = det Y / ‖det (C Ω + D)‖²`, and exact symplectic Gram congruence
   `G(Γ · Ω) = Γ G(Ω) Γᵀ` (hence for all generators `δ_U`, `T_S`, `S₁` and their products).
4. Exact `S₁` `LDLᵀ` invariance on `Ω = X + i Y` with `Y = Lᵀ D L`:
   - `(y₁*)' = y₁* / |ω₁₁|²`, `det(Y') = det(Y) / |ω₁₁|²`,
   - `(yⱼ*)' = yⱼ*` and `L'_{i,j} = L_{i,j}` for all `j ≥ 2`,
   - `L'_{1,j} = x₁₁ L_{1,j} - x_{1,j}`, giving `|L'_{1,j}| ≤ 3/4` when
     `|L_{1,j}|, |x₁₁|, |x_{1,j}| ≤ 1/2`.
5. Hysteresis flip-count bound `T ≤ ⌊(s m_y + log₂ det_max) / log₂(1 / θ_flip)⌋₊`
   and stopping bound `y₁* ≥ √(θ_stop - 1/4)`.
-/

namespace HKZSp2s

open scoped Matrix ComplexOrder
open Matrix Complex

/-! ### Helper lemmas for real matrices cast into `ℂ` and real `PosDef` -/

lemma ofReal_map_transpose {m n : Type*} (M : Matrix m n ℝ) :
    (M.map Complex.ofReal)ᵀ = (Mᵀ).map Complex.ofReal := by
  ext i j; rfl

lemma ofReal_map_conjTranspose {m n : Type*} (M : Matrix m n ℝ) :
    (M.map Complex.ofReal)ᴴ = (Mᵀ).map Complex.ofReal := by
  ext i j; simp [conjTranspose_apply, transpose_apply]

lemma ofReal_map_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

lemma ofReal_map_add {m n : Type*} (A B : Matrix m n ℝ) :
    A.map Complex.ofReal + B.map Complex.ofReal = (A + B).map Complex.ofReal := by
  ext i j; simp [Complex.ofReal_add]

lemma ofReal_map_sub {m n : Type*} (A B : Matrix m n ℝ) :
    A.map Complex.ofReal - B.map Complex.ofReal = (A - B).map Complex.ofReal := by
  ext i j; simp [Complex.ofReal_sub]

lemma ofReal_map_neg {m n : Type*} (A : Matrix m n ℝ) :
    -(A.map Complex.ofReal) = (-A).map Complex.ofReal := by
  ext i j; simp

lemma ofReal_map_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

lemma ofReal_map_det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (M.map Complex.ofReal).det = (M.det : ℂ) := by
  have h : M.map Complex.ofReal = M.map (Complex.ofRealHom : ℝ →+* ℂ) := by ext i j; rfl
  rw [h]
  exact (RingHom.map_det Complex.ofRealHom M).symm

private lemma star_mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) (y : m → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
    conjTranspose_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma posDef_quad_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx

lemma posDef_of_symm_quad_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hSym : Aᵀ = A)
    (hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · show Aᴴ = A; rwa [conjTranspose_eq_transpose_of_trivial]
  · simpa [star_trivial] using hpos x hx

private lemma real_symm_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosDef) : Yᵀ = Y := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hY.isHermitian.eq

private lemma star_dot_realMat_re {n : Type*} [Fintype n] (Y : Matrix n n ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ (Y.map Complex.ofReal *ᵥ v)).re =
      (fun i => (v i).re) ⬝ᵥ (Y *ᵥ fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (Y *ᵥ fun i => (v i).im) := by
  simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Pi.star_apply, RCLike.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Matrix.map_apply,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.im_sum,
    Complex.mul_im, Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma quad_realMat_pos_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosDef) {v : n → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (Y.map Complex.ofReal *ᵥ v)).re := by
  rw [star_dot_realMat_re]
  have hr_nn : 0 ≤ (fun i => (v i).re) ⬝ᵥ (Y *ᵥ fun i => (v i).re) := by
    by_cases h : (fun i => (v i).re) = 0
    · simp [h]
    · exact (posDef_quad_pos hY h).le
  have hi_nn : 0 ≤ (fun i => (v i).im) ⬝ᵥ (Y *ᵥ fun i => (v i).im) := by
    by_cases h : (fun i => (v i).im) = 0
    · simp [h]
    · exact (posDef_quad_pos hY h).le
  by_cases hr : (fun i => (v i).re) = 0
  · have hi : (fun i => (v i).im) ≠ 0 := by
      intro h0; apply hv; ext i; exact Complex.ext (congrFun hr i) (congrFun h0 i)
    linarith [posDef_quad_pos hY hi]
  · linarith [posDef_quad_pos hY hr]

private lemma fromBlocks_neg_one_eq {n : Type*} [DecidableEq n] (R : Type*) [Ring R] :
    fromBlocks (-1 : Matrix n n R) 0 0 (-1 : Matrix n n R) = -1 := by
  ext i j; cases i <;> cases j <;> simp [fromBlocks, Matrix.one_apply]

private lemma ringHom_map_transpose {m n R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix m n R) :
    (M.map f)ᵀ = (Mᵀ).map f := by
  ext i j; rfl

private lemma ringHom_map_mul {m n p R S : Type*} [Fintype n] [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix m n R) (B : Matrix n p R) :
    A.map f * B.map f = (A * B).map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

/-- Standard symplectic form `J = [[0, I_n], [-I_n, 0]]` over any ring `R`. -/
def sympJ (n : Type*) [DecidableEq n] (R : Type*) [Ring R] : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 0 1 (-1) 0

@[simp] theorem sympJ_transpose (n : Type*) [DecidableEq n] (R : Type*) [CommRing R] :
    (sympJ n R)ᵀ = -sympJ n R := by
  ext i j
  cases i <;> cases j <;> simp [sympJ, fromBlocks, Matrix.one_apply, eq_comm]

theorem sympJ_mul_self (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [Ring R] :
    sympJ n R * sympJ n R = -1 := by
  rw [sympJ, fromBlocks_multiply]
  simpa using fromBlocks_neg_one_eq (n := n) R

/-- A matrix `Γ` is symplectic if `Γᵀ J Γ = J`. -/
def IsSymplectic {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (Γ : Matrix (n ⊕ n) (n ⊕ n) R) : Prop :=
  Γᵀ * sympJ n R * Γ = sympJ n R

theorem isSymplectic_one (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R] :
    IsSymplectic (1 : Matrix (n ⊕ n) (n ⊕ n) R) := by
  simp [IsSymplectic]

theorem IsSymplectic.mul {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    {Γ₁ Γ₂ : Matrix (n ⊕ n) (n ⊕ n) R} (h₁ : IsSymplectic Γ₁) (h₂ : IsSymplectic Γ₂) :
    IsSymplectic (Γ₁ * Γ₂) := by
  unfold IsSymplectic at *
  rw [transpose_mul]
  calc
    Γ₂ᵀ * Γ₁ᵀ * sympJ n R * (Γ₁ * Γ₂)
        = Γ₂ᵀ * (Γ₁ᵀ * sympJ n R * Γ₁) * Γ₂ := by simp only [Matrix.mul_assoc]
    _ = Γ₂ᵀ * sympJ n R * Γ₂ := by rw [h₁]
    _ = sympJ n R := h₂

/-- Every symplectic matrix also satisfies `Γ * J * Γᵀ = J`. -/
theorem IsSymplectic.mul_J_transpose {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    {Γ : Matrix (n ⊕ n) (n ⊕ n) R} (hΓ : IsSymplectic Γ) :
    Γ * sympJ n R * Γᵀ = sympJ n R := by
  have hleft : (-sympJ n R * Γᵀ * sympJ n R) * Γ = 1 := by
    calc
      (-sympJ n R * Γᵀ * sympJ n R) * Γ
          = -sympJ n R * (Γᵀ * sympJ n R * Γ) := by simp only [Matrix.mul_assoc, neg_mul]
      _ = -(sympJ n R * sympJ n R) := by rw [hΓ, neg_mul]
      _ = 1 := by rw [sympJ_mul_self, neg_neg]
  have hright : Γ * (-sympJ n R * Γᵀ * sympJ n R) = 1 := mul_eq_one_comm.mp hleft
  calc
    Γ * sympJ n R * Γᵀ
        = -(Γ * sympJ n R * Γᵀ * sympJ n R * sympJ n R) := by
            rw [Matrix.mul_assoc (Γ * sympJ n R * Γᵀ), sympJ_mul_self]; simp
    _ = Γ * (-sympJ n R * Γᵀ * sympJ n R) * sympJ n R := by
            simp only [Matrix.mul_assoc, mul_neg, neg_mul]
    _ = sympJ n R := by rw [hright, Matrix.one_mul]

/-- Lifting a symplectic matrix along any ring homomorphism preserves `IsSymplectic`. -/
theorem IsSymplectic.map_ringHom {n : Type*} [Fintype n] [DecidableEq n]
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {Γ : Matrix (n ⊕ n) (n ⊕ n) R} (hΓ : IsSymplectic Γ) :
    IsSymplectic (Γ.map f) := by
  unfold IsSymplectic at *
  have hJ : (sympJ n R).map f = sympJ n S := by
    ext i j; cases i <;> cases j <;> simp [sympJ, fromBlocks, Matrix.one_apply, map_zero, map_one]
  calc
    (Γ.map f)ᵀ * sympJ n S * Γ.map f
        = (Γᵀ * sympJ n R * Γ).map f := by
            rw [← hJ, ringHom_map_transpose, ringHom_map_mul, ringHom_map_mul]
    _ = (sympJ n R).map f := by rw [hΓ]
    _ = sympJ n S := hJ

/-- Block-diagonal unimodular generator `δ_U = [[Uᵀ, 0], [0, U⁻¹]]`. -/
def deltaU {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (U Uinv : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks Uᵀ 0 0 Uinv

theorem isSymplectic_deltaU {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (U Uinv : Matrix n n R) (hinv : U * Uinv = 1) :
    IsSymplectic (deltaU U Uinv) := by
  unfold IsSymplectic deltaU sympJ
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_transpose, transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, neg_mul, Matrix.mul_neg]
  have hinvT : Uinvᵀ * Uᵀ = 1 := by rw [← transpose_mul, hinv, transpose_one]
  simp [hinv, hinvT]

/-- Symmetric shear generator `T_S = [[I, S], [0, I]]`. -/
def shearT {n : Type*} [DecidableEq n] {R : Type*} [CommRing R]
    (S : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 1 S 0 1

theorem isSymplectic_shearT {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (S : Matrix n n R) (hS : Sᵀ = S) :
    IsSymplectic (shearT S) := by
  unfold IsSymplectic shearT sympJ
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [hS]

/-- Rank-1 first-coordinate symplectic inversion `S₁ = [[I', -E₁₁], [E₁₁, I']]`
on `Fin 1 ⊕ Fin m`. -/
def flipS1 (m : ℕ) (R : Type*) [CommRing R] :
    Matrix ((Fin 1 ⊕ Fin m) ⊕ (Fin 1 ⊕ Fin m)) ((Fin 1 ⊕ Fin m) ⊕ (Fin 1 ⊕ Fin m)) R :=
  let E11 : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) R := fromBlocks 1 0 0 0
  let I'  : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) R := fromBlocks 0 0 0 1
  fromBlocks I' (-E11) E11 I'

theorem isSymplectic_flipS1 (m : ℕ) (R : Type*) [CommRing R] :
    IsSymplectic (flipS1 m R) := by
  let E : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) R := fromBlocks 1 0 0 0
  let I' : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) R := fromBlocks 0 0 0 1
  have hET : Eᵀ = E := by simp [E, fromBlocks_transpose]
  have hIT : I'ᵀ = I' := by simp [I', fromBlocks_transpose]
  have hEE : E * E = E := by simp [E, fromBlocks_multiply]
  have hII : I' * I' = I' := by simp [I', fromBlocks_multiply]
  have hEI : E * I' = 0 := by simp [E, I', fromBlocks_multiply]
  have hIE : I' * E = 0 := by simp [E, I', fromBlocks_multiply]
  have hsum : I' + E = 1 := by
    ext i j; cases i <;> cases j <;> simp [I', E, fromBlocks, Matrix.one_apply]
  change (fromBlocks I' (-E) E I')ᵀ * sympJ (Fin 1 ⊕ Fin m) R * fromBlocks I' (-E) E I' =
    sympJ (Fin 1 ⊕ Fin m) R
  rw [sympJ, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [hET, hIT, transpose_neg, hEE, hII, hEI, hIE, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, neg_mul, Matrix.mul_neg, neg_neg, add_zero, zero_add, neg_zero]
  rw [show E + I' = I' + E from add_comm E I', show -I' + -E = -(I' + E) by abel, hsum]

/-- Complex Siegel point `Ω = X + i Y`. -/
def siegelOmega {n : Type*} (X Y : Matrix n n ℝ) : Matrix n n ℂ :=
  X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal

theorem siegelOmega_transpose {n : Type*} {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (siegelOmega X Y)ᵀ = siegelOmega X Y := by
  unfold siegelOmega
  rw [transpose_add, transpose_smul, ofReal_map_transpose, ofReal_map_transpose, hX, hY]

theorem siegelOmega_conjTranspose {n : Type*} {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (siegelOmega X Y)ᴴ = X.map Complex.ofReal - Complex.I • Y.map Complex.ofReal := by
  unfold siegelOmega
  rw [conjTranspose_add, conjTranspose_smul, ofReal_map_conjTranspose, ofReal_map_conjTranspose,
    hX, hY]
  simp [sub_eq_add_neg]

theorem siegelOmega_conjTranspose_sub_self {n : Type*} {X Y : Matrix n n ℝ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (siegelOmega X Y)ᴴ - siegelOmega X Y = (-(2 * Complex.I)) • Y.map Complex.ofReal := by
  rw [siegelOmega_conjTranspose hX hY, siegelOmega]
  ext i j; simp; ring

/-- The `2s × 2s` symplectic Gram matrix `G(Ω) = [[Y + X Y⁻¹ X, X Y⁻¹], [Y⁻¹ X, Y⁻¹]]`. -/
noncomputable def symplecticGram {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (Y + X * Y⁻¹ * X) (X * Y⁻¹) (Y⁻¹ * X) Y⁻¹

/-- Key algebraic identity: `G(Ω) + i J = [Ω; I] * Y⁻¹ * [Ωᴴ, I]`. -/
theorem symplecticGram_add_I_sympJ {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Y.PosDef) :
    (symplecticGram X Y).map Complex.ofReal + Complex.I • sympJ n ℂ =
      fromBlocks (siegelOmega X Y * (Y⁻¹).map Complex.ofReal * (siegelOmega X Y)ᴴ)
                 (siegelOmega X Y * (Y⁻¹).map Complex.ofReal)
                 ((Y⁻¹).map Complex.ofReal * (siegelOmega X Y)ᴴ)
                 ((Y⁻¹).map Complex.ofReal) := by
  have hYinv_mul : Y * Y⁻¹ = 1 := mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY.det_pos.ne')
  have hmul_Yinv : Y⁻¹ * Y = 1 := nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hY.det_pos.ne')
  have hYc_mul : Y.map Complex.ofReal * (Y⁻¹).map Complex.ofReal = 1 := by
    rw [ofReal_map_mul, hYinv_mul, ofReal_map_one]
  have hmul_Yc : (Y⁻¹).map Complex.ofReal * Y.map Complex.ofReal = 1 := by
    rw [ofReal_map_mul, hmul_Yinv, ofReal_map_one]
  have hΩH := siegelOmega_conjTranspose hX (real_symm_of_posDef hY)
  have h11 : siegelOmega X Y * (Y⁻¹).map Complex.ofReal * (siegelOmega X Y)ᴴ =
      (Y + X * Y⁻¹ * X).map Complex.ofReal := by
    rw [hΩH, siegelOmega]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      Matrix.sub_mul, Matrix.mul_sub]
    rw [hmul_Yc, Matrix.mul_one, ← Matrix.mul_assoc (Y.map Complex.ofReal), hYc_mul, Matrix.one_mul]
    rw [← ofReal_map_add, ← ofReal_map_mul, ← ofReal_map_mul, ← Matrix.mul_assoc]
    ext i j
    rw [Matrix.mul_one]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, Complex.ofReal_add]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h12 : siegelOmega X Y * (Y⁻¹).map Complex.ofReal =
      (X * Y⁻¹).map Complex.ofReal + Complex.I • (1 : Matrix n n ℂ) := by
    rw [siegelOmega, Matrix.add_mul, Matrix.smul_mul, hYc_mul, ofReal_map_mul]
  have h21 : (Y⁻¹).map Complex.ofReal * (siegelOmega X Y)ᴴ =
      (Y⁻¹ * X).map Complex.ofReal - Complex.I • (1 : Matrix n n ℂ) := by
    rw [hΩH, Matrix.mul_sub, Matrix.mul_smul, hmul_Yc, ofReal_map_mul]
  ext i j
  cases i <;> cases j
  · simp [symplecticGram, sympJ, fromBlocks, h11]
  · simp [symplecticGram, sympJ, fromBlocks, h12]
  · simp [symplecticGram, sympJ, fromBlocks, h21, sub_eq_add_neg]
  · simp [symplecticGram, sympJ, fromBlocks]

/-- Denominator `C Ω + D` is always invertible for `Γ ∈ Sp_{2s}(ℝ)` and `Y.PosDef`. -/
theorem isUnit_symplectic_denom {n : Type*} [Fintype n] [DecidableEq n]
    {A B C D : Matrix n n ℝ} (hΓ : IsSymplectic (fromBlocks A B C D))
    {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Y.PosDef) :
    IsUnit (C.map Complex.ofReal * siegelOmega X Y + D.map Complex.ofReal) := by
  set M := C.map Complex.ofReal * siegelOmega X Y + D.map Complex.ofReal
  set N := A.map Complex.ofReal * siegelOmega X Y + B.map Complex.ofReal
  have hYsym : Yᵀ = Y := real_symm_of_posDef hY
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hΓc : IsSymplectic ((fromBlocks A B C D).map Complex.ofReal) :=
    hΓ.map_ringHom Complex.ofRealHom
  let w : n ⊕ n → ℂ := Sum.elim (siegelOmega X Y *ᵥ v) v
  let w' : n ⊕ n → ℂ := (fromBlocks A B C D).map Complex.ofReal *ᵥ w
  have hw' : w' = Sum.elim (N *ᵥ v) 0 := by
    ext i
    cases i with
    | inl r =>
      simp only [w', w, N, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.map_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr,
        Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    | inr r =>
      have hr : (M *ᵥ v) r = 0 := congrFun hv0 r
      simp only [w', w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.map_apply, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply]
      simp only [M, Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib] at hr
      have hassoc : ∑ a, (C r a : ℂ) * (∑ x, siegelOmega X Y a x * v x) =
          ∑ a, (C.map Complex.ofReal * siegelOmega X Y) r a * v a := by
        simp_rw [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hassoc]; exact hr
  have hpair_zero : star w' ⬝ᵥ (sympJ n ℂ *ᵥ w') = 0 := by
    rw [hw']; simp [sympJ, fromBlocks, Matrix.mulVec, dotProduct]
  have hΓcH : ((fromBlocks A B C D).map Complex.ofReal)ᴴ =
      ((fromBlocks A B C D).map Complex.ofReal)ᵀ := by
    rw [ofReal_map_conjTranspose, ofReal_map_transpose]
  have hpair_eq : star w' ⬝ᵥ (sympJ n ℂ *ᵥ w') = star w ⬝ᵥ (sympJ n ℂ *ᵥ w) := by
    set Gc := (fromBlocks A B C D).map Complex.ofReal
    have hspec : Gcᵀ * sympJ n ℂ * Gc = sympJ n ℂ := hΓc
    calc
      star w' ⬝ᵥ (sympJ n ℂ *ᵥ w')
          = star w ⬝ᵥ (Gcᴴ *ᵥ (sympJ n ℂ *ᵥ (Gc *ᵥ w))) :=
              star_mulVec_dotProduct_eq Gc w (sympJ n ℂ *ᵥ (Gc *ᵥ w))
      _ = star w ⬝ᵥ ((Gcᵀ * sympJ n ℂ * Gc) *ᵥ w) := by
              rw [hΓcH, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = star w ⬝ᵥ (sympJ n ℂ *ᵥ w) := by rw [hspec]
  have hpair_w : star w ⬝ᵥ (sympJ n ℂ *ᵥ w) =
      (-(2 * Complex.I)) * (star v ⬝ᵥ (Y.map Complex.ofReal *ᵥ v)) := by
    have hJw : sympJ n ℂ *ᵥ w = Sum.elim v (-(siegelOmega X Y *ᵥ v)) := by
      ext i
      cases i with
      | inl a =>
        simp [sympJ, fromBlocks, w, Matrix.mulVec, dotProduct, Matrix.one_apply,
          Finset.sum_ite_eq']
      | inr a =>
        simp [sympJ, fromBlocks, w, Matrix.mulVec, dotProduct, Matrix.one_apply,
          Finset.sum_ite_eq']
    have h1 : star (siegelOmega X Y *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ ((siegelOmega X Y)ᴴ *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
        conjTranspose_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hJw]
    calc
      star w ⬝ᵥ Sum.elim v (-(siegelOmega X Y *ᵥ v))
          = star (siegelOmega X Y *ᵥ v) ⬝ᵥ v - star v ⬝ᵥ (siegelOmega X Y *ᵥ v) := by
              simp [w, dotProduct, sub_eq_add_neg]
      _ = star v ⬝ᵥ ((siegelOmega X Y)ᴴ *ᵥ v) - star v ⬝ᵥ (siegelOmega X Y *ᵥ v) := by rw [h1]
      _ = star v ⬝ᵥ (((siegelOmega X Y)ᴴ - siegelOmega X Y) *ᵥ v) := by
              rw [sub_mulVec, dotProduct_sub]
      _ = (-(2 * Complex.I)) * (star v ⬝ᵥ (Y.map Complex.ofReal *ᵥ v)) := by
              rw [siegelOmega_conjTranspose_sub_self hX hYsym, smul_mulVec, dotProduct_smul,
                smul_eq_mul]
  rw [hpair_eq, hpair_w] at hpair_zero
  have hvYv_zero : star v ⬝ᵥ (Y.map Complex.ofReal *ᵥ v) = 0 :=
    (mul_eq_zero.mp hpair_zero).resolve_left (by simp [Complex.I_ne_zero])
  have hpos := quad_realMat_pos_of_ne_zero hY hv_ne
  rw [hvYv_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Action of a real symplectic block matrix `Γ = [[A, B], [C, D]]` on `Ω = X + i Y`. -/
noncomputable def siegelAct {n : Type*} [Fintype n] [DecidableEq n]
    (A B C D : Matrix n n ℝ) (X Y : Matrix n n ℝ) : Matrix n n ℂ :=
  (A.map Complex.ofReal * siegelOmega X Y + B.map Complex.ofReal) *
    (C.map Complex.ofReal * siegelOmega X Y + D.map Complex.ofReal)⁻¹

/-- Block symplectic identities extracted from `[[A,B],[C,D]]ᵀ J [[A,B],[C,D]] = J`. -/
private lemma symplectic_block_ids {n : Type*} [Fintype n] [DecidableEq n]
    {A B C D : Matrix n n ℝ} (hΓ : IsSymplectic (fromBlocks A B C D)) :
    Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 ∧ Bᵀ * C - Dᵀ * A = -1 := by
  have hblk :
      fromBlocks (Aᵀ * C - Cᵀ * A) (Aᵀ * D - Cᵀ * B)
                 (Bᵀ * C - Dᵀ * A) (Bᵀ * D - Dᵀ * B) = sympJ n ℝ := by
    unfold IsSymplectic sympJ at hΓ
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at hΓ
    ext i j
    have hij := congrFun (congrFun hΓ i) j
    cases i <;> cases j <;> simpa [sympJ, fromBlocks, sub_eq_add_neg, add_comm] using hij
  refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, ?_, ?_⟩
  · ext i j; simpa [sympJ, fromBlocks] using congrFun (congrFun hblk (Sum.inl i)) (Sum.inl j)
  · ext i j; simpa [sympJ, fromBlocks] using congrFun (congrFun hblk (Sum.inr i)) (Sum.inr j)
  · ext i j; simpa [sympJ, fromBlocks] using congrFun (congrFun hblk (Sum.inl i)) (Sum.inr j)
  · ext i j; simpa [sympJ, fromBlocks] using congrFun (congrFun hblk (Sum.inr i)) (Sum.inl j)

/-- Helper: symplectic numerator-denominator commutator identity. -/
private lemma symp_comm_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B C D : Matrix n n ℝ} (hΓ : IsSymplectic (fromBlocks A B C D))
    (P Q : Matrix n n ℂ) :
    (P * (A.map Complex.ofReal)ᵀ + (B.map Complex.ofReal)ᵀ) *
      (C.map Complex.ofReal * Q + D.map Complex.ofReal) -
    (P * (C.map Complex.ofReal)ᵀ + (D.map Complex.ofReal)ᵀ) *
      (A.map Complex.ofReal * Q + B.map Complex.ofReal) = P - Q := by
  obtain ⟨hAC, hBD, hAD, hBC⟩ := symplectic_block_ids hΓ
  set Ac := A.map Complex.ofReal
  set Bc := B.map Complex.ofReal
  set Cc := C.map Complex.ofReal
  set Dc := D.map Complex.ofReal
  have hACc : Acᵀ * Cc = Ccᵀ * Ac := by
    simp only [Ac, Cc, ofReal_map_transpose, ofReal_map_mul, hAC]
  have hBDc : Bcᵀ * Dc = Dcᵀ * Bc := by
    simp only [Bc, Dc, ofReal_map_transpose, ofReal_map_mul, hBD]
  have hADc : Acᵀ * Dc - Ccᵀ * Bc = 1 := by
    simp only [Ac, Bc, Cc, Dc, ofReal_map_transpose, ofReal_map_mul, ofReal_map_sub, hAD,
      ofReal_map_one]
  have hBCc : Bcᵀ * Cc - Dcᵀ * Ac = -1 := by
    simp only [Ac, Bc, Cc, Dc, ofReal_map_transpose, ofReal_map_mul, ofReal_map_sub, hBC,
      ← ofReal_map_neg, ofReal_map_one]
  have hgroup :
      (P * Acᵀ + Bcᵀ) * (Cc * Q + Dc) - (P * Ccᵀ + Dcᵀ) * (Ac * Q + Bc) =
      P * (Acᵀ * Cc - Ccᵀ * Ac) * Q + P * (Acᵀ * Dc - Ccᵀ * Bc) +
      (Bcᵀ * Cc - Dcᵀ * Ac) * Q + (Bcᵀ * Dc - Dcᵀ * Bc) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hgroup, hACc, hBDc, hADc, hBCc, sub_self, sub_self]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]
  abel

/-- Helper: symplectic Gram matrix congruence given `Y' = M⁻ᴴ Y M⁻¹`. -/
private lemma symplecticGram_congr_of_Y' {n : Type*} [Fintype n] [DecidableEq n]
    {A B C D : Matrix n n ℝ} (hΓ : IsSymplectic (fromBlocks A B C D))
    {X Y X' Y' : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Y.PosDef)
    (hX' : X'ᵀ = X') (hY' : Y'.PosDef)
    (hΩ'M : siegelOmega X' Y' * (C.map Complex.ofReal * siegelOmega X Y + D.map Complex.ofReal) =
      A.map Complex.ofReal * siegelOmega X Y + B.map Complex.ofReal)
    (hY'_eq : Y'.map Complex.ofReal =
      ((C.map Complex.ofReal * siegelOmega X Y + D.map Complex.ofReal)⁻¹)ᴴ *
      Y.map Complex.ofReal *
      (C.map Complex.ofReal * siegelOmega X Y + D.map Complex.ofReal)⁻¹) :
    symplecticGram X' Y' = fromBlocks A B C D * symplecticGram X Y * (fromBlocks A B C D)ᵀ := by
  set Ω := siegelOmega X Y
  set Ω' := siegelOmega X' Y'
  set M := C.map Complex.ofReal * Ω + D.map Complex.ofReal
  set N := A.map Complex.ofReal * Ω + B.map Complex.ofReal
  set Yci := (Y⁻¹).map Complex.ofReal
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_symplectic_denom hΓ hX hY)
  have hM_inv : M * M⁻¹ = 1 := mul_nonsing_inv M hM_det
  have hinv_MH : Mᴴ * (M⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul M hM_det, conjTranspose_one]
  have hY'inv : (Y'⁻¹).map Complex.ofReal = M * Yci * Mᴴ := by
    have hY'c_inv : (Y'⁻¹).map Complex.ofReal * Y'.map Complex.ofReal = 1 := by
      rw [ofReal_map_mul, nonsing_inv_mul Y' (isUnit_iff_ne_zero.mpr hY'.det_pos.ne'),
        ofReal_map_one]
    have hcheck : (M * Yci * Mᴴ) * Y'.map Complex.ofReal = 1 := by
      rw [hY'_eq]
      calc
        M * Yci * Mᴴ * ((M⁻¹)ᴴ * Y.map Complex.ofReal * M⁻¹)
            = M * Yci * (Mᴴ * (M⁻¹)ᴴ) * Y.map Complex.ofReal * M⁻¹ := by
                simp only [Matrix.mul_assoc]
        _ = M * (Yci * Y.map Complex.ofReal) * M⁻¹ := by
                rw [hinv_MH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = M * M⁻¹ := by
                rw [ofReal_map_mul, nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hY.det_pos.ne'),
                  ofReal_map_one, Matrix.mul_one]
        _ = 1 := hM_inv
    calc
      (Y'⁻¹).map Complex.ofReal = (Y'⁻¹).map Complex.ofReal * 1 := (Matrix.mul_one _).symm
      _ = (Y'⁻¹).map Complex.ofReal * (Y'.map Complex.ofReal * (M * Yci * Mᴴ)) := by
            rw [mul_eq_one_comm.mp hcheck]
      _ = ((Y'⁻¹).map Complex.ofReal * Y'.map Complex.ofReal) * (M * Yci * Mᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = M * Yci * Mᴴ := by rw [hY'c_inv, Matrix.one_mul]
  suffices hc : (symplecticGram X' Y').map Complex.ofReal + Complex.I • sympJ n ℂ =
      (fromBlocks A B C D * symplecticGram X Y * (fromBlocks A B C D)ᵀ).map Complex.ofReal +
        Complex.I • sympJ n ℂ by
    have hsub := add_right_cancel hc
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun hsub i) j)
  have hΓJT : (fromBlocks A B C D).map Complex.ofReal * sympJ n ℂ *
      ((fromBlocks A B C D).map Complex.ofReal)ᵀ = sympJ n ℂ :=
    (hΓ.map_ringHom Complex.ofRealHom).mul_J_transpose
  rw [← ofReal_map_mul, ← ofReal_map_mul, ← ofReal_map_transpose,
    show (fromBlocks A B C D).map Complex.ofReal * (symplecticGram X Y).map Complex.ofReal *
      ((fromBlocks A B C D).map Complex.ofReal)ᵀ + Complex.I • sympJ n ℂ =
      (fromBlocks A B C D).map Complex.ofReal *
        ((symplecticGram X Y).map Complex.ofReal + Complex.I • sympJ n ℂ) *
        ((fromBlocks A B C D).map Complex.ofReal)ᵀ by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hΓJT]]
  rw [symplecticGram_add_I_sympJ hX hY, symplecticGram_add_I_sympJ hX' hY', hY'inv]
  have hΓc_eq : (fromBlocks A B C D).map Complex.ofReal =
      fromBlocks (A.map Complex.ofReal) (B.map Complex.ofReal)
                 (C.map Complex.ofReal) (D.map Complex.ofReal) := by
    ext i j; cases i <;> cases j <;> rfl
  rw [hΓc_eq, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  have hMHΩ'H : Mᴴ * Ω'ᴴ = Nᴴ := by
    rw [← conjTranspose_mul, hΩ'M]
  have hAcT : (A.map Complex.ofReal)ᵀ = (A.map Complex.ofReal)ᴴ := by
    rw [ofReal_map_conjTranspose, ofReal_map_transpose]
  have hBcT : (B.map Complex.ofReal)ᵀ = (B.map Complex.ofReal)ᴴ := by
    rw [ofReal_map_conjTranspose, ofReal_map_transpose]
  have hCcT : (C.map Complex.ofReal)ᵀ = (C.map Complex.ofReal)ᴴ := by
    rw [ofReal_map_conjTranspose, ofReal_map_transpose]
  have hDcT : (D.map Complex.ofReal)ᵀ = (D.map Complex.ofReal)ᴴ := by
    rw [ofReal_map_conjTranspose, ofReal_map_transpose]
  have h11 :
      (A.map Complex.ofReal * (Ω * Yci * Ωᴴ) + B.map Complex.ofReal * (Yci * Ωᴴ)) *
        (A.map Complex.ofReal)ᵀ +
      (A.map Complex.ofReal * (Ω * Yci) + B.map Complex.ofReal * Yci) *
        (B.map Complex.ofReal)ᵀ = Ω' * (M * Yci * Mᴴ) * Ω'ᴴ := by
    rw [hAcT, hBcT]
    have hN :
        (A.map Complex.ofReal * (Ω * Yci * Ωᴴ) + B.map Complex.ofReal * (Yci * Ωᴴ)) *
          (A.map Complex.ofReal)ᴴ +
        (A.map Complex.ofReal * (Ω * Yci) + B.map Complex.ofReal * Yci) *
          (B.map Complex.ofReal)ᴴ = N * Yci * Nᴴ := by
      dsimp only [N]; rw [conjTranspose_add, conjTranspose_mul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [hN, ← hΩ'M, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h12 :
      (A.map Complex.ofReal * (Ω * Yci * Ωᴴ) + B.map Complex.ofReal * (Yci * Ωᴴ)) *
        (C.map Complex.ofReal)ᵀ +
      (A.map Complex.ofReal * (Ω * Yci) + B.map Complex.ofReal * Yci) *
        (D.map Complex.ofReal)ᵀ = Ω' * (M * Yci * Mᴴ) := by
    rw [hCcT, hDcT]
    have hNM :
        (A.map Complex.ofReal * (Ω * Yci * Ωᴴ) + B.map Complex.ofReal * (Yci * Ωᴴ)) *
          (C.map Complex.ofReal)ᴴ +
        (A.map Complex.ofReal * (Ω * Yci) + B.map Complex.ofReal * Yci) *
          (D.map Complex.ofReal)ᴴ = N * Yci * Mᴴ := by
      dsimp only [N, M]; rw [conjTranspose_add, conjTranspose_mul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [hNM, ← hΩ'M]; simp only [Matrix.mul_assoc]
  have h21 :
      (C.map Complex.ofReal * (Ω * Yci * Ωᴴ) + D.map Complex.ofReal * (Yci * Ωᴴ)) *
        (A.map Complex.ofReal)ᵀ +
      (C.map Complex.ofReal * (Ω * Yci) + D.map Complex.ofReal * Yci) *
        (B.map Complex.ofReal)ᵀ = M * Yci * Mᴴ * Ω'ᴴ := by
    rw [hAcT, hBcT]
    have hMN :
        (C.map Complex.ofReal * (Ω * Yci * Ωᴴ) + D.map Complex.ofReal * (Yci * Ωᴴ)) *
          (A.map Complex.ofReal)ᴴ +
        (C.map Complex.ofReal * (Ω * Yci) + D.map Complex.ofReal * Yci) *
          (B.map Complex.ofReal)ᴴ = M * Yci * Nᴴ := by
      dsimp only [N, M]; rw [conjTranspose_add, conjTranspose_mul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [hMN, ← hMHΩ'H]; simp only [Matrix.mul_assoc]
  have h22 :
      (C.map Complex.ofReal * (Ω * Yci * Ωᴴ) + D.map Complex.ofReal * (Yci * Ωᴴ)) *
        (C.map Complex.ofReal)ᵀ +
      (C.map Complex.ofReal * (Ω * Yci) + D.map Complex.ofReal * Yci) *
        (D.map Complex.ofReal)ᵀ = M * Yci * Mᴴ := by
    rw [hCcT, hDcT]; dsimp only [M]; rw [conjTranspose_add, conjTranspose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  ext i j
  cases i with
  | inl a => cases j with
    | inl b => simpa only [fromBlocks_apply₁₁] using congrFun (congrFun h11.symm a) b
    | inr b => simpa only [fromBlocks_apply₁₂] using congrFun (congrFun h12.symm a) b
  | inr a => cases j with
    | inl b => simpa only [fromBlocks_apply₂₁] using congrFun (congrFun h21.symm a) b
    | inr b => simpa only [fromBlocks_apply₂₂] using congrFun (congrFun h22.symm a) b

/-- Exact real-part / imaginary-part transformation and Gram congruence for ALL
`Γ = [[A, B], [C, D]] ∈ Sp_{2s}(ℝ)` acting on `Ω = X + i Y` (`Xᵀ = X`, `Y.PosDef`). -/
theorem siegelAct_properties {n : Type*} [Fintype n] [DecidableEq n]
    {A B C D : Matrix n n ℝ} (hΓ : IsSymplectic (fromBlocks A B C D))
    {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Y.PosDef) :
    let Ω' := siegelAct A B C D X Y
    let X' := Ω'.map Complex.re
    let Y' := Ω'.map Complex.im
    let M  := C.map Complex.ofReal * siegelOmega X Y + D.map Complex.ofReal
    X'ᵀ = X' ∧
    Y'.PosDef ∧
    Y'.map Complex.ofReal = (M⁻¹)ᴴ * Y.map Complex.ofReal * M⁻¹ ∧
    Y'.det = Y.det / ‖M.det‖ ^ 2 ∧
    symplecticGram X' Y' = fromBlocks A B C D * symplecticGram X Y * (fromBlocks A B C D)ᵀ := by
  intro Ω' X' Y' M
  set N := A.map Complex.ofReal * siegelOmega X Y + B.map Complex.ofReal
  set Ω := siegelOmega X Y
  have hYsym : Yᵀ = Y := real_symm_of_posDef hY
  have hM_det : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_symplectic_denom hΓ hX hY)
  have hM_inv : M * M⁻¹ = 1 := mul_nonsing_inv M hM_det
  have hinv_M : M⁻¹ * M = 1 := nonsing_inv_mul M hM_det
  have hMH_inv : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, hM_inv, conjTranspose_one]
  have hMT_inv : (M⁻¹)ᵀ * Mᵀ = 1 := by rw [← transpose_mul, hM_inv, transpose_one]
  have hNT_M_eq : Nᵀ * M - Mᵀ * N = 0 := by
    have hΩT : Ωᵀ = Ω := siegelOmega_transpose hX hYsym
    have h := symp_comm_eq hΓ Ω Ω
    rw [sub_self] at h
    have hNT : Nᵀ = Ω * (A.map Complex.ofReal)ᵀ + (B.map Complex.ofReal)ᵀ := by
      dsimp only [N]; rw [transpose_add, transpose_mul, hΩT]
    have hMT : Mᵀ = Ω * (C.map Complex.ofReal)ᵀ + (D.map Complex.ofReal)ᵀ := by
      dsimp only [M]; rw [transpose_add, transpose_mul, hΩT]
    rw [hNT, hMT]; exact h
  have hΩ'T : Ω'ᵀ = Ω' := by
    have hdiff : Ω'ᵀ - Ω' = (M⁻¹)ᵀ * (Nᵀ * M - Mᵀ * N) * M⁻¹ := by
      dsimp only [Ω', siegelAct]; rw [transpose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [hM_inv, Matrix.mul_one, ← Matrix.mul_assoc (M⁻¹)ᵀ Mᵀ, hMT_inv, Matrix.one_mul]
    rw [hNT_M_eq, Matrix.mul_zero, Matrix.zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff
  have hX'T : X'ᵀ = X' := by
    ext i j; simpa [X', transpose_apply] using congrArg Complex.re (congrFun (congrFun hΩ'T i) j)
  have hY'T : Y'ᵀ = Y' := by
    ext i j; simpa [Y', transpose_apply] using congrArg Complex.im (congrFun (congrFun hΩ'T i) j)
  have hNH_M_eq : Nᴴ * M - Mᴴ * N = (-(2 * Complex.I)) • Y.map Complex.ofReal := by
    have hAc : (A.map Complex.ofReal)ᴴ = (A.map Complex.ofReal)ᵀ := by
      rw [ofReal_map_conjTranspose, ofReal_map_transpose]
    have hBc : (B.map Complex.ofReal)ᴴ = (B.map Complex.ofReal)ᵀ := by
      rw [ofReal_map_conjTranspose, ofReal_map_transpose]
    have hCc : (C.map Complex.ofReal)ᴴ = (C.map Complex.ofReal)ᵀ := by
      rw [ofReal_map_conjTranspose, ofReal_map_transpose]
    have hDc : (D.map Complex.ofReal)ᴴ = (D.map Complex.ofReal)ᵀ := by
      rw [ofReal_map_conjTranspose, ofReal_map_transpose]
    have hNH : Nᴴ = Ωᴴ * (A.map Complex.ofReal)ᵀ + (B.map Complex.ofReal)ᵀ := by
      dsimp only [N]; rw [conjTranspose_add, conjTranspose_mul, hAc, hBc]
    have hMH : Mᴴ = Ωᴴ * (C.map Complex.ofReal)ᵀ + (D.map Complex.ofReal)ᵀ := by
      dsimp only [M]; rw [conjTranspose_add, conjTranspose_mul, hCc, hDc]
    have hstep : Nᴴ * M - Mᴴ * N = Ωᴴ - Ω := by
      rw [hNH, hMH]; exact symp_comm_eq hΓ Ωᴴ Ω
    rw [hstep, siegelOmega_conjTranspose_sub_self hX hYsym]
  have hΩ'_split : Ω' = siegelOmega X' Y' := by
    ext i j
    simp only [siegelOmega, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, X', Y']
    have := Complex.re_add_im (Ω' i j); linear_combination -this
  have hY'_eq : Y'.map Complex.ofReal = (M⁻¹)ᴴ * Y.map Complex.ofReal * M⁻¹ := by
    have hdiff : Ω'ᴴ - Ω' = (M⁻¹)ᴴ * (Nᴴ * M - Mᴴ * N) * M⁻¹ := by
      dsimp only [Ω', siegelAct]; rw [conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [hM_inv, Matrix.mul_one, ← Matrix.mul_assoc (M⁻¹)ᴴ Mᴴ, hMH_inv, Matrix.one_mul]
    rw [hNH_M_eq, Matrix.mul_smul, Matrix.smul_mul] at hdiff
    conv_lhs at hdiff => rw [hΩ'_split]
    rw [siegelOmega_conjTranspose_sub_self hX'T hY'T] at hdiff
    exact smul_right_injective _ (by simp [Complex.I_ne_zero]) hdiff
  have hY'_posDef : Y'.PosDef := by
    refine posDef_of_symm_quad_pos hY'T fun x hx => ?_
    let xc : n → ℂ := fun i => (x i : ℂ)
    let v : n → ℂ := M⁻¹ *ᵥ xc
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hMv : M *ᵥ v = 0 := by rw [hv0, mulVec_zero]
      rw [show M *ᵥ v = xc by simp [v, mulVec_mulVec, hM_inv]] at hMv
      apply hx; ext i; exact Complex.ofReal_eq_zero.mp (congrFun hMv i)
    have hquad_c : ((x ⬝ᵥ (Y' *ᵥ x) : ℝ) : ℂ) = star v ⬝ᵥ (Y.map Complex.ofReal *ᵥ v) := by
      have hl : ((x ⬝ᵥ (Y' *ᵥ x) : ℝ) : ℂ) = star xc ⬝ᵥ (Y'.map Complex.ofReal *ᵥ xc) := by
        simp [xc, dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hl, hY'_eq]
      have hmv : ((M⁻¹)ᴴ * Y.map Complex.ofReal * M⁻¹) *ᵥ xc =
          (M⁻¹)ᴴ *ᵥ (Y.map Complex.ofReal *ᵥ v) := by
        simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hmv]
      exact (star_mulVec_dotProduct_eq M⁻¹ xc (Y.map Complex.ofReal *ᵥ v)).symm
    have hpos := quad_realMat_pos_of_ne_zero hY hv_ne
    rw [← hquad_c, Complex.ofReal_re] at hpos
    exact hpos
  have hdet_eq : Y'.det = Y.det / ‖M.det‖ ^ 2 := by
    have hc : (Y'.det : ℂ) = (Y.det : ℂ) / ((‖M.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [← ofReal_map_det Y', hY'_eq, det_mul, det_mul, det_conjTranspose, det_nonsing_inv,
        ofReal_map_det Y]
      have hMd_ne : M.det ≠ 0 := hM_det.ne_zero
      have hnorm : star M.det * M.det = ((‖M.det‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, mul_comm]
        exact Complex.mul_conj M.det
      rw [← hnorm, Ring.inverse_eq_inv', star_inv₀]
      have hstar_ne : star M.det ≠ 0 := star_ne_zero.mpr hMd_ne
      field_simp [hMd_ne, hstar_ne]
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_div] using hc)
  have hΩ'M : siegelOmega X' Y' * M = N := by
    rw [← hΩ'_split]; dsimp only [Ω', siegelAct]; rw [Matrix.mul_assoc, hinv_M, Matrix.mul_one]
  exact ⟨hX'T, hY'_posDef, hY'_eq, hdet_eq,
    symplecticGram_congr_of_Y' hΓ hX hY hX'T hY'_posDef hΩ'M hY'_eq⟩

/-- Gram congruence instantiated explicitly for the generator `δ_U`. -/
theorem symplecticGram_deltaU {n : Type*} [Fintype n] [DecidableEq n]
    (U Uinv : Matrix n n ℝ) (hinv : U * Uinv = 1)
    {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Y.PosDef) :
    let Ω' := siegelAct Uᵀ 0 0 Uinv X Y
    symplecticGram (Ω'.map Complex.re) (Ω'.map Complex.im) =
      deltaU U Uinv * symplecticGram X Y * (deltaU U Uinv)ᵀ :=
  (siegelAct_properties (isSymplectic_deltaU U Uinv hinv) hX hY).2.2.2.2

/-- Gram congruence instantiated explicitly for the generator `T_S`. -/
theorem symplecticGram_shearT {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : Sᵀ = S)
    {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Y.PosDef) :
    let Ω' := siegelAct 1 S 0 1 X Y
    symplecticGram (Ω'.map Complex.re) (Ω'.map Complex.im) =
      shearT S * symplecticGram X Y * (shearT S)ᵀ :=
  (siegelAct_properties (isSymplectic_shearT S hS) hX hY).2.2.2.2

/-- Gram congruence instantiated explicitly for the generator `S₁`. -/
theorem symplecticGram_flipS1 (m : ℕ)
    {X Y : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ} (hX : Xᵀ = X) (hY : Y.PosDef) :
    let E11 : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fromBlocks 1 0 0 0
    let I'  : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fromBlocks 0 0 0 1
    let Ω' := siegelAct I' (-E11) E11 I' X Y
    symplecticGram (Ω'.map Complex.re) (Ω'.map Complex.im) =
      flipS1 m ℝ * symplecticGram X Y * (flipS1 m ℝ)ᵀ :=
  (siegelAct_properties (isSymplectic_flipS1 m ℝ) hX hY).2.2.2.2

/-- Exact `S₁` `LDLᵀ` invariance lemma:
writing `Ω = X + i Y` in `1 + m` block form with `X = [[x₁₁, x₁₂], [x₁₂ᵀ, X₂₂]]` and
`Y = [[1, 0], [ℓᵀ, I]] * [[y₁*, 0], [0, Y₂]] * [[1, ℓ], [0, I]]`, applying `S₁` yields
`Y' = [[1, 0], [ℓ'ᵀ, I]] * [[y₁* / |ω₁₁|², 0], [0, Y₂]] * [[1, ℓ'], [0, I]]`
with `ℓ' = x₁₁ ℓ - x₁₂`, preserving `Y₂` (hence all `yⱼ*` and `L_{i,j}` for `i, j ≥ 2`)
identically, and scaling `det(Y)` by `1 / |ω₁₁|²`. -/
theorem flipS1_ldlt_invariance (m : ℕ)
    (x11 : ℝ) (x12 : Matrix (Fin 1) (Fin m) ℝ) (X22 : Matrix (Fin m) (Fin m) ℝ)
    (hX22 : X22ᵀ = X22)
    (y1 : ℝ) (hy1 : 0 < y1) (ℓ : Matrix (Fin 1) (Fin m) ℝ)
    (Y2 : Matrix (Fin m) (Fin m) ℝ) (hY2 : Y2.PosDef) :
    let X : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
      fromBlocks (Matrix.of fun _ _ => x11) x12 x12ᵀ X22
    let Y : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
      fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ℓᵀ 1 *
      fromBlocks (Matrix.of fun _ _ => y1) 0 0 Y2 *
      fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) ℓ 0 1
    let E11 : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fromBlocks 1 0 0 0
    let I'  : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fromBlocks 0 0 0 1
    let ω11 : ℂ := (x11 : ℂ) + Complex.I * (y1 : ℂ)
    let Ω' := siegelAct I' (-E11) E11 I' X Y
    let Y' := Ω'.map Complex.im
    let ℓ' : Matrix (Fin 1) (Fin m) ℝ := x11 • ℓ - x12
    let y1' : ℝ := y1 / (x11 ^ 2 + y1 ^ 2)
    Y' = fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ℓ'ᵀ 1 *
         fromBlocks (Matrix.of fun _ _ => y1') 0 0 Y2 *
         fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) ℓ' 0 1 ∧
    y1' = y1 / ‖ω11‖ ^ 2 ∧
    Y'.det = Y.det / (x11 ^ 2 + y1 ^ 2) := by
  intro X Y E11 I' ω11 Ω' Y' ℓ' y1'
  have hY2sym : Y2ᵀ = Y2 := real_symm_of_posDef hY2
  have hXsym : Xᵀ = X := by
    ext i j
    cases i with
    | inl a => cases j with
      | inl b => simp [X, fromBlocks, transpose_apply]
      | inr b => simp [X, fromBlocks, transpose_apply]
    | inr a => cases j with
      | inl b => simp [X, fromBlocks, transpose_apply]
      | inr b => exact congrFun (congrFun hX22 a) b
  have hY_expand : Y = fromBlocks (Matrix.of fun _ _ => y1) (y1 • ℓ) (y1 • ℓᵀ)
      (ℓᵀ * (Matrix.of fun _ _ => y1) * ℓ + Y2) := by
    rw [show Y = fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ℓᵀ 1 *
        fromBlocks (Matrix.of fun _ _ => y1) 0 0 Y2 *
        fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) ℓ 0 1 from rfl,
      fromBlocks_multiply, fromBlocks_multiply]
    ext i j
    cases i with
    | inl a => cases j with
      | inl b => simp [fromBlocks, Matrix.mul_apply]
      | inr b => simp [fromBlocks, Matrix.mul_apply, mul_comm, Fin.eq_zero a]
    | inr a => cases j with
      | inl b => simp [fromBlocks, Matrix.mul_apply, mul_comm, Fin.eq_zero b]
      | inr b => simp [fromBlocks, Matrix.mul_apply, mul_comm]
  have hY_posDef : Y.PosDef := by
    have hYsym : Yᵀ = Y := by
      have hdT : (fromBlocks (Matrix.of fun _ _ : Fin 1 => y1) (0 : Matrix (Fin 1) (Fin m) ℝ) 0 Y2)ᵀ =
          fromBlocks (Matrix.of fun _ _ : Fin 1 => y1) 0 0 Y2 := by
        ext i j; cases i with
        | inl a => cases j <;> simp [fromBlocks, transpose_apply]
        | inr a => cases j with
          | inl b => simp [fromBlocks, transpose_apply]
          | inr b => exact congrFun (congrFun hY2sym a) b
      simp only [Y, transpose_mul, fromBlocks_transpose, transpose_transpose, transpose_one,
        transpose_zero, hdT, Matrix.mul_assoc]
    refine posDef_of_symm_quad_pos hYsym fun v hv => ?_
    let U : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fromBlocks 1 ℓ 0 1
    let w := U *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro hw0; apply hv
      have hUinv : fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (-ℓ) (0 : Matrix (Fin m) (Fin 1) ℝ)
          (1 : Matrix (Fin m) (Fin m) ℝ) * U = 1 := by
        simp [U, fromBlocks_multiply, fromBlocks_one]
      have : v = fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (-ℓ) (0 : Matrix (Fin m) (Fin 1) ℝ)
          (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ w := by
        simp [w, mulVec_mulVec, hUinv]
      rw [this, hw0, mulVec_zero]
    have hquad : v ⬝ᵥ (Y *ᵥ v) =
        y1 * (w (Sum.inl 0)) ^ 2 + (fun j => w (Sum.inr j)) ⬝ᵥ (Y2 *ᵥ fun j => w (Sum.inr j)) := by
      have hUT : Uᵀ = fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ℓᵀ 1 := by
        simp [U, fromBlocks_transpose]
      have hYeq : Y = Uᵀ * fromBlocks (Matrix.of fun _ _ => y1) 0 0 Y2 * U := by
        simp only [Y, hUT, U]
      rw [hYeq, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
        ← mulVec_mulVec]
      change w ⬝ᵥ (fromBlocks (Matrix.of fun _ _ => y1) 0 0 Y2 *ᵥ w) = _
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      ring
    rw [hquad]
    by_cases h0 : w (Sum.inl 0) = 0
    · have hr : (fun j => w (Sum.inr j)) ≠ 0 := by
        intro hzero; apply hw_ne; ext i
        cases i with
        | inl a => rw [Fin.eq_zero a, h0]; rfl
        | inr j => exact congrFun hzero j
      rw [h0]; linarith [posDef_quad_pos hY2 hr]
    · have hpos1 : 0 < y1 * (w (Sum.inl 0)) ^ 2 := mul_pos hy1 (sq_pos_of_ne_zero h0)
      have hnn2 : 0 ≤ (fun j => w (Sum.inr j)) ⬝ᵥ (Y2 *ᵥ fun j => w (Sum.inr j)) := by
        by_cases h : (fun j => w (Sum.inr j)) = 0
        · simp [h]
        · exact (posDef_quad_pos hY2 h).le
      linarith
  have hω_norm_sq : ‖ω11‖ ^ 2 = x11 ^ 2 + y1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [ω11, sq]
  have hω_ne : ω11 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [ω11] at this; linarith
  have hy1'_eq : y1' = y1 / ‖ω11‖ ^ 2 := by rw [hω_norm_sq]
  have hprops := siegelAct_properties (isSymplectic_flipS1 m ℝ) hXsym hY_posDef
  set M := E11.map Complex.ofReal * siegelOmega X Y + I'.map Complex.ofReal
  set ω12 : Matrix (Fin 1) (Fin m) ℂ := x12.map Complex.ofReal + (Complex.I * y1) • ℓ.map Complex.ofReal
  have hM_eq : M = fromBlocks (Matrix.of fun _ _ => ω11) ω12 0 (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    cases i with
    | inl a => cases j with
      | inl b =>
        simp [M, E11, I', siegelOmega, X, hY_expand, ω11, fromBlocks, Matrix.mul_apply,
          Fin.eq_zero a, Fin.eq_zero b]
      | inr b =>
        simp [M, E11, I', siegelOmega, X, hY_expand, ω12, fromBlocks, Matrix.mul_apply,
          Fin.eq_zero a, mul_assoc]
    | inr a => cases j with
      | inl b => simp [M, E11, I', siegelOmega, X, hY_expand, fromBlocks, Matrix.mul_apply]
      | inr b =>
        simp only [M, E11, I', siegelOmega, X, hY_expand, fromBlocks_apply₂₂,
          Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.map_apply,
          fromBlocks_apply₂₁, Matrix.zero_apply, Complex.ofReal_zero, zero_mul,
          Finset.sum_const_zero, add_zero, zero_add, Matrix.one_apply]
        split_ifs <;> simp
  let Minv : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℂ :=
    fromBlocks (Matrix.of fun _ _ => ω11⁻¹) (-(ω11⁻¹) • ω12) 0 1
  have hM_Minv : M * Minv = 1 := by
    rw [hM_eq]; dsimp only [Minv]; rw [fromBlocks_multiply]
    ext i j
    cases i with
    | inl a => cases j with
      | inl b =>
        simp [fromBlocks, Matrix.mul_apply, Fin.sum_univ_one, Fin.eq_zero a, Fin.eq_zero b,
          Matrix.one_apply, hω_ne]
      | inr b =>
        simp [fromBlocks, Matrix.mul_apply, Fin.sum_univ_one, Fin.eq_zero a, Matrix.one_apply]
        field_simp [hω_ne]; ring
    | inr a => cases j with
      | inl b => simp [fromBlocks]
      | inr b => simp [fromBlocks, Matrix.one_apply]
  have hM_det : M.det = ω11 := by
    rw [hM_eq, det_fromBlocks_zero₂₁, det_one, mul_one, det_fin_one]; rfl
  have hMinv_eq : M⁻¹ = Minv := by
    have hdet_u : IsUnit M.det := by rw [hM_det]; exact isUnit_iff_ne_zero.mpr hω_ne
    calc
      M⁻¹ = M⁻¹ * (M * Minv) := by rw [hM_Minv, Matrix.mul_one]
      _ = (M⁻¹ * M) * Minv := (Matrix.mul_assoc _ _ _).symm
      _ = Minv := by rw [nonsing_inv_mul M hdet_u, Matrix.one_mul]
  let U  : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fromBlocks 1 ℓ 0 1
  let U' : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fromBlocks 1 ℓ' 0 1
  have hU_Minv : U.map Complex.ofReal * Minv =
      fromBlocks (Matrix.of fun _ _ => ω11⁻¹) 0 0 (1 : Matrix (Fin m) (Fin m) ℂ) *
        U'.map Complex.ofReal := by
    ext i j
    cases i with
    | inl a => cases j with
      | inl b => simp [U, U', Minv, fromBlocks, Matrix.mul_apply, Fin.eq_zero a, Fin.eq_zero b]
      | inr b =>
        simp only [U, U', Minv, ω12, ℓ', fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
          zero_mul, Finset.sum_const_zero, add_zero, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_one, Fin.eq_zero a, ↓reduceIte, one_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
        have hcancel : ω11 * (ℓ 0 b : ℂ) - ((x12 0 b : ℂ) + Complex.I * (y1 : ℂ) * (ℓ 0 b : ℂ)) =
            (x11 : ℂ) * (ℓ 0 b : ℂ) - (x12 0 b : ℂ) := by dsimp only [ω11]; ring
        calc
          -ω11⁻¹ * ((x12 0 b : ℂ) + Complex.I * (y1 : ℂ) * (ℓ 0 b : ℂ)) + (ℓ 0 b : ℂ)
              = ω11⁻¹ * (ω11 * (ℓ 0 b : ℂ) - ((x12 0 b : ℂ) + Complex.I * (y1 : ℂ) * (ℓ 0 b : ℂ))) := by
                  field_simp [hω_ne]; ring
          _ = ω11⁻¹ * ((x11 : ℂ) * (ℓ 0 b : ℂ) - (x12 0 b : ℂ)) := by rw [hcancel]
    | inr a => cases j with
      | inl b => simp [U, U', Minv, fromBlocks, Matrix.mul_apply]
      | inr b => simp [U, U', Minv, fromBlocks, Matrix.mul_apply, Matrix.one_apply]
  let D0 : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fromBlocks (Matrix.of fun _ _ : Fin 1 => y1) 0 0 Y2
  let D1 : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fromBlocks (Matrix.of fun _ _ : Fin 1 => y1') 0 0 Y2
  let Sc : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℂ :=
    fromBlocks (Matrix.of fun _ _ : Fin 1 => ω11⁻¹) 0 0 (1 : Matrix (Fin m) (Fin m) ℂ)
  have hY'_c : Y'.map Complex.ofReal = (U'ᵀ * D1 * U').map Complex.ofReal := by
    have hYc : Y.map Complex.ofReal =
        (U.map Complex.ofReal)ᴴ * D0.map Complex.ofReal * U.map Complex.ofReal := by
      have hUT : Uᵀ = fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ℓᵀ 1 := by
        simp [U, fromBlocks_transpose]
      rw [ofReal_map_conjTranspose, ofReal_map_mul, ofReal_map_mul, hUT]
    have hscale : Scᴴ * D0.map Complex.ofReal * Sc = D1.map Complex.ofReal := by
      have hprod : star ω11⁻¹ * (y1 : ℂ) * ω11⁻¹ = (y1' : ℂ) := by
        have hn : star ω11 * ω11 = ((x11 ^ 2 + y1 ^ 2 : ℝ) : ℂ) := by
          rw [← hω_norm_sq, ← Complex.normSq_eq_norm_sq, mul_comm]; exact Complex.mul_conj ω11
        have hst : star ω11 ≠ 0 := star_ne_zero.mpr hω_ne
        dsimp only [y1']; rw [Complex.ofReal_div, ← hn, star_inv₀]; field_simp [hω_ne, hst]
      have hScH : Scᴴ = fromBlocks (Matrix.of fun _ _ : Fin 1 => star ω11⁻¹) 0 0
          (1 : Matrix (Fin m) (Fin m) ℂ) := by
        ext i j; cases i <;> cases j <;> simp [Sc, fromBlocks, conjTranspose_apply, Matrix.one_apply, eq_comm]
      have hD0c : D0.map Complex.ofReal = fromBlocks (Matrix.of fun _ _ : Fin 1 => (y1 : ℂ)) 0 0
          (Y2.map Complex.ofReal) := by ext i j; cases i <;> cases j <;> simp [D0, fromBlocks]
      rw [hScH, hD0c]; dsimp only [Sc]
      rw [fromBlocks_multiply, fromBlocks_multiply]
      ext i j
      cases i with
      | inl a => cases j with
        | inl b => simpa [D1, fromBlocks, Matrix.mul_apply] using hprod
        | inr b => simp [D1, fromBlocks]
      | inr a => cases j with
        | inl b => simp [D1, fromBlocks]
        | inr b => simp [D1, fromBlocks]
    calc
      Y'.map Complex.ofReal = (M⁻¹)ᴴ * Y.map Complex.ofReal * M⁻¹ := hprops.2.2.1
      _ = Minvᴴ * ((U.map Complex.ofReal)ᴴ * D0.map Complex.ofReal *
            U.map Complex.ofReal) * Minv := by rw [hMinv_eq, hYc]
      _ = (U.map Complex.ofReal * Minv)ᴴ * D0.map Complex.ofReal *
            (U.map Complex.ofReal * Minv) := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (U'.map Complex.ofReal)ᴴ * (Scᴴ * D0.map Complex.ofReal * Sc) *
            U'.map Complex.ofReal := by
            rw [hU_Minv, conjTranspose_mul]
            simp only [Sc, Matrix.mul_assoc]
      _ = (U'.map Complex.ofReal)ᴴ * D1.map Complex.ofReal * U'.map Complex.ofReal := by
            rw [hscale]
      _ = (U'ᵀ * D1 * U').map Complex.ofReal := by
            rw [ofReal_map_conjTranspose, ofReal_map_mul, ofReal_map_mul]
  have hY'_real : Y' = fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ℓ'ᵀ 1 *
      fromBlocks (Matrix.of fun _ _ => y1') 0 0 Y2 *
      fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) ℓ' 0 1 := by
    have h1 : Y' = U'ᵀ * D1 * U' := by
      ext i j; exact Complex.ofReal_injective (congrFun (congrFun hY'_c i) j)
    have hU'T : U'ᵀ = fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ℓ'ᵀ 1 := by
      simp [U', fromBlocks_transpose]
    rw [h1, hU'T]
  have hdet' : Y'.det = Y.det / (x11 ^ 2 + y1 ^ 2) := by
    rw [hprops.2.2.2.1, hM_det, hω_norm_sq]
  exact ⟨hY'_real, hy1'_eq, hdet'⟩

/-- Size-reduction bound on the updated first row `L'_{1,j} = x₁₁ L_{1,j} - x_{1,j}` after `S₁`. -/
theorem flipS1_offdiag_bound {x11 lij x1j : ℝ}
    (hx11 : |x11| ≤ 1 / 2) (hlij : |lij| ≤ 1 / 2) (hx1j : |x1j| ≤ 1 / 2) :
    |x11 * lij - x1j| ≤ 3 / 4 := by
  calc
    |x11 * lij - x1j| ≤ |x11 * lij| + |x1j| := abs_sub _ _
    _ = |x11| * |lij| + |x1j| := by rw [abs_mul]
    _ ≤ (1 / 2) * (1 / 2) + 1 / 2 := by nlinarith [abs_nonneg x11, abs_nonneg lij]
    _ = 3 / 4 := by norm_num

/-- Termination bound on `S₁` flips with floating-point hysteresis threshold `θ_flip ∈ (0, 1)`:
if `det_0 ≥ 2^{-s m_y}`, `det_T ≤ det_max`, and every flip multiplies `det` by `≥ 1 / θ_flip`,
then `T ≤ ⌊(s m_y + log₂ det_max) / log₂(1 / θ_flip)⌋₊`. -/
theorem t_max_hysteresis_bound {s T : ℕ} {m_y det_max det0 detT θ_flip : ℝ}
    (hθ0 : 0 < θ_flip) (hθ1 : θ_flip < 1)
    (hdet0 : (2 : ℝ) ^ (-(s * m_y)) ≤ det0)
    (hdet_max : 0 < det_max)
    (hdetT : detT ≤ det_max)
    (hgrow : (1 / θ_flip) ^ T * det0 ≤ detT) :
    T ≤ Nat.floor (((s : ℝ) * m_y + Real.logb 2 det_max) / Real.logb 2 (1 / θ_flip)) := by
  have h1θ : 1 < 1 / θ_flip := one_lt_one_div hθ0 hθ1
  have hlog_pos : 0 < Real.logb 2 (1 / θ_flip) := Real.logb_pos (by norm_num) h1θ
  have hpow_le : (1 / θ_flip) ^ T ≤ (2 : ℝ) ^ ((s : ℝ) * m_y) * det_max := by
    have h1 : (1 / θ_flip) ^ T * (2 : ℝ) ^ (-(s * m_y)) ≤ det_max :=
      le_trans (mul_le_mul_of_nonneg_left hdet0 (pow_nonneg (div_nonneg zero_le_one hθ0.le) T))
        (le_trans hgrow hdetT)
    have hinv : (2 : ℝ) ^ (-(s * m_y)) * (2 : ℝ) ^ ((s : ℝ) * m_y) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    calc
      (1 / θ_flip) ^ T = (1 / θ_flip) ^ T * (2 : ℝ) ^ (-(s * m_y)) * (2 : ℝ) ^ ((s : ℝ) * m_y) := by
          rw [mul_assoc, hinv, mul_one]
      _ ≤ det_max * (2 : ℝ) ^ ((s : ℝ) * m_y) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ ((s : ℝ) * m_y) * det_max := mul_comm _ _
  have hlog_le : Real.logb 2 ((1 / θ_flip) ^ T) ≤
      Real.logb 2 ((2 : ℝ) ^ ((s : ℝ) * m_y) * det_max) :=
    Real.logb_le_logb_of_le (by norm_num) (pow_pos (lt_trans zero_lt_one h1θ) T) hpow_le
  rw [Real.logb_pow,
    Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' hdet_max.ne',
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog_le
  exact Nat.le_floor ((le_div_iff₀ hlog_pos).mpr hlog_le)

/-- Termination lower bound on `y₁*` under stopping threshold `|ω₁₁|² ≥ θ_stop`
and `|x₁₁| ≤ 1/2`: `y₁* ≥ √(θ_stop - 1/4)`. -/
theorem y1_termination_lower_bound {x11 y1 θ_stop : ℝ}
    (hy1 : 0 < y1) (hx11 : |x11| ≤ 1 / 2)
    (hstop : θ_stop ≤ x11 ^ 2 + y1 ^ 2) :
    Real.sqrt (θ_stop - 1 / 4) ≤ y1 := by
  have hxsq : x11 ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x11, sq_abs x11]
  have hysq : θ_stop - 1 / 4 ≤ y1 ^ 2 := by linarith
  exact (Real.sqrt_le_iff).mpr ⟨hy1.le, hysq⟩

/-- Exact stopping threshold corollary: `θ_stop = 3/4` yields `y₁* ≥ √(1/2) = 2^{-1/2}`. -/
theorem y1_termination_exact {x11 y1 : ℝ}
    (hy1 : 0 < y1) (hx11 : |x11| ≤ 1 / 2)
    (hstop : (3 : ℝ) / 4 ≤ x11 ^ 2 + y1 ^ 2) :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ y1 := by
  have h := y1_termination_lower_bound hy1 hx11 hstop
  have heq : Real.sqrt ((3 : ℝ) / 4 - 1 / 4) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (3 : ℝ) / 4 - 1 / 4 = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_eq_rpow,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  rwa [heq] at h

end HKZSp2s
