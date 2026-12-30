import SiegelGeomP1.Defs
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace SiegelGeomP1

open Matrix
open scoped ComplexOrder

attribute [local instance] Matrix.instL2OpNormedAddCommGroup

noncomputable def opNorm2R {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  ContinuousLinearMap.opNorm ((Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap)

noncomputable def opNorm2C {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ :=
  ContinuousLinearMap.opNorm ((Matrix.toEuclideanLin (𝕜 := ℂ) A).toContinuousLinearMap)

lemma opNorm2R_eq_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : opNorm2R A = ‖A‖ := by
  rw [opNorm2R, Matrix.l2_opNorm_def]
  rfl

lemma opNorm2C_eq_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm2C A = ‖A‖ := by
  rw [opNorm2C, Matrix.l2_opNorm_def]
  rfl

noncomputable def Gmat {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
  let X := matRe Ω
  let Y := matIm Ω
  fromBlocks (Y + X * Y⁻¹ * X) (X * Y⁻¹) (Y⁻¹ * X) Y⁻¹

lemma matIm_symm_of_isSiegelUpperHalf {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) : (matIm Ω).IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian] using hΩ.2.1

lemma Gmat_isSymm {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) : (Gmat Ω).IsSymm := by
  have hX : (matRe Ω)ᵀ = matRe Ω := by
    simpa [Matrix.IsSymm] using hΩ.1
  have hY : (matIm Ω)ᵀ = matIm Ω := by
    simpa [Matrix.IsSymm] using matIm_symm_of_isSiegelUpperHalf hΩ
  have hYinv : ((matIm Ω)⁻¹)ᵀ = (matIm Ω)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hY]
  rw [Matrix.IsSymm, Gmat, fromBlocks_transpose]
  simp [hX, hY, hYinv, Matrix.mul_assoc]

lemma Gmat_factor {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) :
    Gmat Ω = fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) (matRe Ω)
        (0 : Matrix (Fin s) (Fin s) ℝ) 1 *
      fromBlocks (matIm Ω) (0 : Matrix (Fin s) (Fin s) ℝ)
        (0 : Matrix (Fin s) (Fin s) ℝ) (matIm Ω)⁻¹ *
      (fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) (matRe Ω)
        (0 : Matrix (Fin s) (Fin s) ℝ) 1)ᵀ := by
  have hX : (matRe Ω)ᵀ = matRe Ω := by simpa [Matrix.IsSymm] using hΩ.1
  have h1 : fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) (matRe Ω)
        (0 : Matrix (Fin s) (Fin s) ℝ) 1 *
      fromBlocks (matIm Ω) (0 : Matrix (Fin s) (Fin s) ℝ)
        (0 : Matrix (Fin s) (Fin s) ℝ) (matIm Ω)⁻¹ =
      fromBlocks (matIm Ω) (matRe Ω * (matIm Ω)⁻¹)
        (0 : Matrix (Fin s) (Fin s) ℝ) (matIm Ω)⁻¹ := by
    rw [fromBlocks_multiply]
    simp
  have h2 : (fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) (matRe Ω)
        (0 : Matrix (Fin s) (Fin s) ℝ) 1)ᵀ =
      fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) (0 : Matrix (Fin s) (Fin s) ℝ)
        (matRe Ω)ᵀ 1 := by
    rw [fromBlocks_transpose]
    simp
  rw [Gmat, h1, h2, fromBlocks_multiply]
  simp [hX, Matrix.mul_assoc]

lemma Gmat_posDef {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) : (Gmat Ω).PosDef := by
  let X := matRe Ω
  let Y := matIm Ω
  let L : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
    fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) X (0 : Matrix (Fin s) (Fin s) ℝ) 1
  let Linv : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
    fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) (-X) (0 : Matrix (Fin s) (Fin s) ℝ) 1
  let D : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
    fromBlocks Y (0 : Matrix (Fin s) (Fin s) ℝ) (0 : Matrix (Fin s) (Fin s) ℝ) Y⁻¹
  have hYpos : Y.PosDef := hΩ.2
  have hYinvpos : Y⁻¹.PosDef := hYpos.inv
  have hD : D.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · have hYt : Yᵀ = Y := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hYpos.isHermitian
      have hYit : (Y⁻¹)ᵀ = Y⁻¹ := by rw [Matrix.transpose_nonsing_inv, hYt]
      change (fromBlocks Y (0 : Matrix (Fin s) (Fin s) ℝ)
        (0 : Matrix (Fin s) (Fin s) ℝ) Y⁻¹).IsHermitian
      rw [Matrix.IsHermitian, fromBlocks_conjTranspose]
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, hYt, hYit]
    · intro x hx
      have hstar : star x = x := by ext i; simp
      rw [hstar]
      have hquad : x ⬝ᵥ (D *ᵥ x) =
          (x ∘ Sum.inl) ⬝ᵥ Y *ᵥ (x ∘ Sum.inl) +
          (x ∘ Sum.inr) ⬝ᵥ Y⁻¹ *ᵥ (x ∘ Sum.inr) := by
        change x ⬝ᵥ ((fromBlocks Y (0 : Matrix (Fin s) (Fin s) ℝ)
            (0 : Matrix (Fin s) (Fin s) ℝ) Y⁻¹) *ᵥ x) = _
        rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
        simp [Matrix.zero_mulVec]
      rw [hquad]
      have ha_or_hb : (x ∘ Sum.inl) ≠ 0 ∨ (x ∘ Sum.inr) ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i
        cases i with
        | inl j => exact congrFun h.1 j
        | inr j => exact congrFun h.2 j
      rcases ha_or_hb with ha | hb
      · have h1 : 0 < (x ∘ Sum.inl) ⬝ᵥ Y *ᵥ (x ∘ Sum.inl) := by
          simpa using hYpos.dotProduct_mulVec_pos ha
        have h2 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ Y⁻¹ *ᵥ (x ∘ Sum.inr) := by
          simpa using hYinvpos.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
        linarith
      · have h1 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ Y *ᵥ (x ∘ Sum.inl) := by
          simpa using hYpos.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
        have h2 : 0 < (x ∘ Sum.inr) ⬝ᵥ Y⁻¹ *ᵥ (x ∘ Sum.inr) := by
          simpa using hYinvpos.dotProduct_mulVec_pos hb
        linarith
  have hLL : L * Linv = 1 := by
    simp [L, Linv, fromBlocks_multiply]
  have hLtLt : Linvᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLL, Matrix.transpose_one]
  have hLt_inj : Function.Injective (Lᵀ).mulVec := by
    intro a b hab
    calc
      a = (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) *ᵥ a := by rw [Matrix.one_mulVec]
      _ = (Linvᵀ * Lᵀ) *ᵥ a := by rw [hLtLt]
      _ = Linvᵀ *ᵥ (Lᵀ *ᵥ a) := by rw [Matrix.mulVec_mulVec]
      _ = Linvᵀ *ᵥ (Lᵀ *ᵥ b) := by rw [hab]
      _ = (Linvᵀ * Lᵀ) *ᵥ b := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) *ᵥ b := by rw [hLtLt]
      _ = b := by rw [Matrix.one_mulVec]
  have hcong := hD.conjTranspose_mul_mul_same (B := Lᵀ) hLt_inj
  have hcong' : (L * D * Lᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hcong
  rw [Gmat_factor hΩ]
  exact hcong'

lemma Gmat_isSymplectic {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) : IsSymplectic (Gmat Ω) := by
  let X := matRe Ω
  let Y := matIm Ω
  have hX : Xᵀ = X := by simpa [X, Matrix.IsSymm] using hΩ.1
  have hY : Yᵀ = Y := by
    simpa [Y, Matrix.IsSymm] using matIm_symm_of_isSiegelUpperHalf hΩ
  have hYpos : Y.PosDef := hΩ.2
  have hYdet : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hYpos.isUnit
  have hYmul : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hYdet
  have hYinvMul : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y hYdet
  have hYinvT : (Y⁻¹)ᵀ = Y⁻¹ := by rw [Matrix.transpose_nonsing_inv, hY]
  have hAt : (Y + X * Y⁻¹ * X)ᵀ = Y + X * Y⁻¹ * X := by
    rw [transpose_add, transpose_mul, transpose_mul, hX, hY, hYinvT]
    simp [Matrix.mul_assoc]
  have hBt : (X * Y⁻¹)ᵀ = Y⁻¹ * X := by
    rw [transpose_mul, hX, hYinvT]
  have hCt : (Y⁻¹ * X)ᵀ = X * Y⁻¹ := by
    rw [transpose_mul, hX, hYinvT]
  have hAC : (Y + X * Y⁻¹ * X) * (Y⁻¹ * X) =
      (X * Y⁻¹) * (Y + X * Y⁻¹ * X) := by
    rw [Matrix.add_mul, Matrix.mul_add]
    have e1 : Y * (Y⁻¹ * X) = X := by
      rw [← Matrix.mul_assoc, hYmul, Matrix.one_mul]
    have e2 : (X * Y⁻¹) * Y = X := by
      rw [Matrix.mul_assoc, hYinvMul, Matrix.mul_one]
    rw [e1, e2]
    simp only [Matrix.mul_assoc]
  have hCD : (Y⁻¹ * X) * Y⁻¹ = Y⁻¹ * (X * Y⁻¹) := by
    simp [Matrix.mul_assoc]
  have hAD : (Y + X * Y⁻¹ * X) * Y⁻¹ - (X * Y⁻¹) * (X * Y⁻¹) = 1 := by
    rw [Matrix.add_mul]
    simp [hYmul, Matrix.mul_assoc]
  have hΓ := (isSymplectic_fromBlocks_row_iff
    (Y + X * Y⁻¹ * X) (X * Y⁻¹) (Y⁻¹ * X) Y⁻¹).mpr ?_
  · simpa [Gmat, X, Y] using hΓ
  · refine ⟨?_, ?_, ?_⟩
    · rw [hBt, hAt]
      exact hAC
    · rw [hYinvT, hCt]
      exact hCD
    · rw [hYinvT, hCt]
      exact hAD

noncomputable def mobiusV {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin s ⊕ Fin s) (Fin s) ℂ :=
  fun i j => match i with
  | Sum.inl k => Ω k j
  | Sum.inr k => (1 : Matrix (Fin s) (Fin s) ℂ) k j

lemma mobiusV_eq_fromRows {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    mobiusV Ω = Matrix.fromRows Ω 1 := by
  ext i j
  cases i with
  | inl k => exact (Matrix.fromRows_apply_inl Ω 1 k j).symm
  | inr k => exact (Matrix.fromRows_apply_inr Ω 1 k j).symm

lemma mobiusV_conjTranspose {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    (mobiusV Ω)ᴴ = Matrix.fromCols (Ωᴴ) (1 : Matrix (Fin s) (Fin s) ℂ) := by
  ext i j
  cases j with
  | inl k =>
      simp [mobiusV, Matrix.conjTranspose_apply, Matrix.fromCols_apply_inl]
  | inr k =>
      by_cases h : k = i
      · subst h; simp [mobiusV, Matrix.conjTranspose_apply, Matrix.fromCols_apply_inr]
      · have h' : i ≠ k := fun hh => h hh.symm
        simp [mobiusV, Matrix.conjTranspose_apply, Matrix.fromCols_apply_inr, h, h']

lemma mobiusV_mul_block {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ)
    (Yc : Matrix (Fin s) (Fin s) ℂ) :
    mobiusV Ω * Yc * (mobiusV Ω)ᴴ =
      fromBlocks (Ω * Yc * Ωᴴ) (Ω * Yc) (Yc * Ωᴴ) Yc := by
  have hconj : (Matrix.fromRows Ω (1 : Matrix (Fin s) (Fin s) ℂ))ᴴ =
      Matrix.fromCols (Ωᴴ) (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [← mobiusV_eq_fromRows, mobiusV_conjTranspose]
  rw [mobiusV_eq_fromRows, hconj, Matrix.fromRows_mul]
  simp only [Matrix.one_mul]
  rw [Matrix.fromRows_mul_fromCols]
  simp [Matrix.mul_assoc]

lemma realToComplex_Gmat {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    realToComplex (Gmat Ω) =
      fromBlocks (realToComplex (matIm Ω + matRe Ω * (matIm Ω)⁻¹ * matRe Ω))
        (realToComplex (matRe Ω * (matIm Ω)⁻¹))
        (realToComplex ((matIm Ω)⁻¹ * matRe Ω))
        (realToComplex (matIm Ω)⁻¹) := by
  unfold Gmat realToComplex
  rw [Matrix.fromBlocks_map]

lemma I_smul_sympJ {s : ℕ} :
    Complex.I • sympJ ℂ s =
      fromBlocks (0 : Matrix (Fin s) (Fin s) ℂ)
        (Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
        (-(Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ)))
        (0 : Matrix (Fin s) (Fin s) ℂ) := by
  rw [sympJ, Matrix.fromBlocks_smul]
  simp [smul_neg]

lemma realToComplex_Gmat_add_J {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ) :
    realToComplex (Gmat Ω) + Complex.I • sympJ ℂ s =
      fromBlocks (realToComplex (matIm Ω + matRe Ω * (matIm Ω)⁻¹ * matRe Ω))
        (realToComplex (matRe Ω * (matIm Ω)⁻¹) + Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
        (realToComplex ((matIm Ω)⁻¹ * matRe Ω) - Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
        (realToComplex (matIm Ω)⁻¹) := by
  rw [realToComplex_Gmat, I_smul_sympJ, Matrix.fromBlocks_add]
  simp [sub_eq_add_neg]

lemma omega_mul_Yinv_eq {s : ℕ} (Ω Xc Yc : Matrix (Fin s) (Fin s) ℂ)
    (hΩdecomp : Ω = Xc + Complex.I • Yc) (hYc_mul : Yc * Yc⁻¹ = 1) :
    Ω * Yc⁻¹ = Xc * Yc⁻¹ + Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ) := by
  rw [hΩdecomp, Matrix.add_mul, Matrix.smul_mul, hYc_mul]

lemma Yinv_mul_omegaH_eq {s : ℕ} (Ω Xc Yc : Matrix (Fin s) (Fin s) ℂ)
    (hΩH : Ωᴴ = Xc - Complex.I • Yc) (hYc_inv_mul : Yc⁻¹ * Yc = 1) :
    Yc⁻¹ * Ωᴴ = Yc⁻¹ * Xc - Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ) := by
  rw [hΩH, Matrix.mul_sub]
  simp only [Matrix.mul_smul, hYc_inv_mul]

lemma omega_mul_Yinv_mul_omegaH_eq {s : ℕ} (Ω Xc Yc : Matrix (Fin s) (Fin s) ℂ)
    (hYc_inv_mul : Yc⁻¹ * Yc = 1)
    (hTR : Ω * Yc⁻¹ = Xc * Yc⁻¹ + Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
    (hΩH : Ωᴴ = Xc - Complex.I • Yc) :
    Ω * Yc⁻¹ * Ωᴴ = Xc * Yc⁻¹ * Xc + Yc := by
  rw [hTR, hΩH, Matrix.add_mul]
  rw [Matrix.mul_sub, Matrix.mul_sub]
  have e1 : Xc * Yc⁻¹ * (Complex.I • Yc) = Complex.I • Xc := by
    rw [Matrix.mul_smul, Matrix.mul_assoc, hYc_inv_mul, Matrix.mul_one]
  have e2 : (Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ)) * Xc = Complex.I • Xc := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have e3 : (Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ)) * (Complex.I • Yc) = -Yc := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.I_mul_I]
    simp
  rw [e1, e2, e3, sub_eq_add_neg, sub_eq_add_neg, neg_neg]
  abel

lemma realToComplex_Y_add_sandwich {s : ℕ} (X Y : Matrix (Fin s) (Fin s) ℝ) :
    realToComplex (Y + X * Y⁻¹ * X) =
      realToComplex Y + realToComplex X * (realToComplex Y)⁻¹ * realToComplex X := by
  rw [realToComplex_add, realToComplex_mul, realToComplex_mul, realToComplex_inv]

lemma realToComplex_mul_inv {s : ℕ} (X Y : Matrix (Fin s) (Fin s) ℝ) :
    realToComplex (X * Y⁻¹) = realToComplex X * (realToComplex Y)⁻¹ := by
  rw [realToComplex_mul, realToComplex_inv]

lemma realToComplex_sandwich_eq {s : ℕ} (X Y : Matrix (Fin s) (Fin s) ℝ) :
    realToComplex (Y + X * Y⁻¹ * X) =
      realToComplex X * (realToComplex Y)⁻¹ * realToComplex X + realToComplex Y := by
  rw [realToComplex_add, realToComplex_mul, realToComplex_mul, realToComplex_inv, add_comm]

lemma realToComplex_inv_mul_eq {s : ℕ} (X Y : Matrix (Fin s) (Fin s) ℝ) :
    realToComplex (Y⁻¹ * X) = (realToComplex Y)⁻¹ * realToComplex X := by
  rw [realToComplex_mul, realToComplex_inv]

lemma realToComplex_mul_inv_eq {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) :
    realToComplex Y * (realToComplex Y)⁻¹ = realToComplex (Y * Y⁻¹) := by
  rw [realToComplex_mul, realToComplex_inv]

lemma realToComplex_inv_mul_eq' {s : ℕ} (Y : Matrix (Fin s) (Fin s) ℝ) :
    (realToComplex Y)⁻¹ * realToComplex Y = realToComplex (Y⁻¹ * Y) := by
  rw [realToComplex_mul, realToComplex_inv]

lemma omega_conjTranspose_eq {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) :
    Ωᴴ = realToComplex (matRe Ω) - Complex.I • realToComplex (matIm Ω) := by
  ext i j
  have hij : Ω j i = Ω i j := congrFun (congrFun hΩ.transpose i) j
  change (starRingEnd ℂ) (Ω j i) = (Ω i j).re - Complex.I * (Ω i j).im
  rw [hij]
  apply Complex.ext <;> simp

lemma realToComplex_im_mul_inv {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) :
    realToComplex (matIm Ω) * (realToComplex (matIm Ω))⁻¹ = 1 := by
  rw [realToComplex_mul_inv_eq]
  have hdet : IsUnit (matIm Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hΩ.2.isUnit
  rw [Matrix.mul_nonsing_inv _ hdet, realToComplex_one]

lemma realToComplex_im_inv_mul {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) :
    (realToComplex (matIm Ω))⁻¹ * realToComplex (matIm Ω) = 1 := by
  rw [realToComplex_inv_mul_eq']
  have hdet : IsUnit (matIm Ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hΩ.2.isUnit
  rw [Matrix.nonsing_inv_mul _ hdet, realToComplex_one]

lemma omega_mul_im_inv_eq {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) :
    Ω * (realToComplex (matIm Ω))⁻¹ =
      realToComplex (matRe Ω) * (realToComplex (matIm Ω))⁻¹ +
        Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ) :=
  omega_mul_Yinv_eq Ω _ _ (mat_eq_re_add_I_im Ω) (realToComplex_im_mul_inv hΩ)

lemma im_inv_mul_omegaH_eq {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) :
    (realToComplex (matIm Ω))⁻¹ * Ωᴴ =
      (realToComplex (matIm Ω))⁻¹ * realToComplex (matRe Ω) -
        Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ) :=
  Yinv_mul_omegaH_eq Ω _ _ (omega_conjTranspose_eq hΩ) (realToComplex_im_inv_mul hΩ)

lemma omega_mul_im_inv_mul_omegaH_eq {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) :
    Ω * (realToComplex (matIm Ω))⁻¹ * Ωᴴ =
      realToComplex (matRe Ω) * (realToComplex (matIm Ω))⁻¹ * realToComplex (matRe Ω) +
        realToComplex (matIm Ω) :=
  omega_mul_Yinv_mul_omegaH_eq Ω _ _ (realToComplex_im_inv_mul hΩ)
    (omega_mul_im_inv_eq hΩ) (omega_conjTranspose_eq hΩ)

lemma Gmat_add_blocks_assemble {s : ℕ} (Ω : Matrix (Fin s) (Fin s) ℂ)
    (X : Matrix (Fin s) (Fin s) ℝ) (Y : Matrix (Fin s) (Fin s) ℝ)
    (Xc Yc : Matrix (Fin s) (Fin s) ℂ)
    (h1 : realToComplex (Y + X * Y⁻¹ * X) = Xc * Yc⁻¹ * Xc + Yc)
    (h2 : realToComplex (X * Y⁻¹) = Xc * Yc⁻¹)
    (h3 : realToComplex (Y⁻¹ * X) = Yc⁻¹ * Xc)
    (hYc_inv : Yc⁻¹ = realToComplex Y⁻¹)
    (hTL : Ω * Yc⁻¹ * Ωᴴ = Xc * Yc⁻¹ * Xc + Yc)
    (hTR : Ω * Yc⁻¹ = Xc * Yc⁻¹ + Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
    (hBL : Yc⁻¹ * Ωᴴ = Yc⁻¹ * Xc - Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
    (hstart : realToComplex (Gmat Ω) + Complex.I • sympJ ℂ s =
      fromBlocks (realToComplex (Y + X * Y⁻¹ * X))
        (realToComplex (X * Y⁻¹) + Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
        (realToComplex (Y⁻¹ * X) - Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
        (realToComplex Y⁻¹))
    (hblock3 : fromBlocks (Ω * Yc⁻¹ * Ωᴴ) (Ω * Yc⁻¹) (Yc⁻¹ * Ωᴴ) Yc⁻¹ =
      mobiusV Ω * Yc⁻¹ * (mobiusV Ω)ᴴ)
    (hfin : mobiusV Ω * Yc⁻¹ * (mobiusV Ω)ᴴ =
      mobiusV Ω * (realToComplex (matIm Ω))⁻¹ * (mobiusV Ω)ᴴ) :
    realToComplex (Gmat Ω) + Complex.I • sympJ ℂ s =
      mobiusV Ω * (realToComplex (matIm Ω))⁻¹ * (mobiusV Ω)ᴴ := by
  have hblock1 : fromBlocks (realToComplex (Y + X * Y⁻¹ * X))
        (realToComplex (X * Y⁻¹) + Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
        (realToComplex (Y⁻¹ * X) - Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
        (realToComplex Y⁻¹) =
      fromBlocks (Xc * Yc⁻¹ * Xc + Yc)
        (Xc * Yc⁻¹ + Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
        (Yc⁻¹ * Xc - Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ)) Yc⁻¹ := by
    rw [Matrix.fromBlocks_inj]
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [h2]
    · rw [h3]
    · exact hYc_inv.symm
  have hblock2 : fromBlocks (Xc * Yc⁻¹ * Xc + Yc)
        (Xc * Yc⁻¹ + Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ))
        (Yc⁻¹ * Xc - Complex.I • (1 : Matrix (Fin s) (Fin s) ℂ)) Yc⁻¹ =
      fromBlocks (Ω * Yc⁻¹ * Ωᴴ) (Ω * Yc⁻¹) (Yc⁻¹ * Ωᴴ) Yc⁻¹ := by
    rw [Matrix.fromBlocks_inj]
    exact ⟨hTL.symm, hTR.symm, hBL.symm, rfl⟩
  exact hstart.trans (hblock1.trans (hblock2.trans (hblock3.trans hfin)))

lemma Gmat_add_I_sympJ_eq {s : ℕ} {Ω : Matrix (Fin s) (Fin s) ℂ}
    (hΩ : IsSiegelUpperHalf Ω) :
    realToComplex (Gmat Ω) + Complex.I • sympJ ℂ s =
      mobiusV Ω * (realToComplex (matIm Ω))⁻¹ * (mobiusV Ω)ᴴ := by
  have hTL := omega_mul_im_inv_mul_omegaH_eq hΩ
  have hTR := omega_mul_im_inv_eq hΩ
  have hBL := im_inv_mul_omegaH_eq hΩ
  rw [realToComplex_Gmat_add_J Ω, mobiusV_mul_block Ω ((realToComplex (matIm Ω))⁻¹),
    Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (realToComplex_sandwich_eq (matRe Ω) (matIm Ω)).trans hTL.symm
  · rw [realToComplex_mul_inv]
    exact hTR.symm
  · rw [realToComplex_inv_mul_eq]
    exact hBL.symm
  · exact realToComplex_inv (matIm Ω)

lemma isUnit_det_realToComplex_of_posDef {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) : IsUnit (realToComplex Y).det := by
  rw [isUnit_iff_ne_zero, realToComplex_det]
  exact Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit))

lemma inv_mul_conj_eq {s : ℕ} (M Y : Matrix (Fin s) (Fin s) ℂ)
    (hM : IsUnit M.det) (hY : IsUnit Y.det) :
    (M⁻¹ᴴ * Y * M⁻¹)⁻¹ = M * Y⁻¹ * Mᴴ := by
  apply Matrix.inv_eq_right_inv
  have hMinvMul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  have hYmul : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hY
  calc
    (M⁻¹ᴴ * Y * M⁻¹) * (M * Y⁻¹ * Mᴴ)
        = M⁻¹ᴴ * Y * (M⁻¹ * M) * Y⁻¹ * Mᴴ := by
          simp only [Matrix.mul_assoc]
    _ = M⁻¹ᴴ * Y * Y⁻¹ * Mᴴ := by rw [hMinvMul, Matrix.mul_one]
    _ = M⁻¹ᴴ * (Y * Y⁻¹) * Mᴴ := by simp only [Matrix.mul_assoc]
    _ = M⁻¹ᴴ * Mᴴ := by rw [hYmul, Matrix.mul_one]
    _ = (M * M⁻¹)ᴴ := by rw [Matrix.conjTranspose_mul]
    _ = 1 := by rw [Matrix.mul_nonsing_inv M hM, Matrix.conjTranspose_one]

lemma inv_imPart_siegelAction_eq {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀) :
    (realToComplex (matIm (siegelAction Γ Ω₀)))⁻¹ =
      siegelM Γ Ω₀ * (realToComplex (matIm Ω₀))⁻¹ * (siegelM Γ Ω₀)ᴴ := by
  have hM : IsUnit (siegelM Γ Ω₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siegelM hΓ hΩ₀)
  have hY : IsUnit (realToComplex (matIm Ω₀)).det :=
    isUnit_det_realToComplex_of_posDef hΩ₀.2
  have hinv := congrArg (fun X : Matrix (Fin s) (Fin s) ℂ => X⁻¹)
    (imPart_siegelAction_eq hΓ hΩ₀)
  rw [inv_mul_conj_eq (siegelM Γ Ω₀) (realToComplex (matIm Ω₀)) hM hY] at hinv
  exact hinv

lemma realToComplex_mul_mobiusV {s : ℕ}
    (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) :
    realToComplex Γ * mobiusV Ω =
      fromRows (siegelN Γ Ω) (siegelM Γ Ω) := by
  have hΓeq : Γ = fromRows (fromCols Γ.toBlocks₁₁ Γ.toBlocks₁₂)
      (fromCols Γ.toBlocks₂₁ Γ.toBlocks₂₂) := by
    rw [Matrix.fromRows_fromCols_eq_fromBlocks, Matrix.fromBlocks_toBlocks]
  rw [mobiusV_eq_fromRows, hΓeq]
  change (Matrix.fromRows _ _).map Complex.ofRealHom * fromRows Ω 1 = _
  rw [Matrix.fromRows_map, Matrix.fromCols_map, Matrix.fromCols_map,
    Matrix.fromRows_mul, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  simp [siegelN, siegelM, realToComplex]

lemma realToComplex_mul_mobiusV_siegelAction {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀) :
    realToComplex Γ * mobiusV Ω₀ =
      mobiusV (siegelAction Γ Ω₀) * siegelM Γ Ω₀ := by
  rw [realToComplex_mul_mobiusV]
  have hMdet : IsUnit (siegelM Γ Ω₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siegelM hΓ hΩ₀)
  have hNM : siegelAction Γ Ω₀ * siegelM Γ Ω₀ = siegelN Γ Ω₀ := by
    rw [siegelAction, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMdet, Matrix.mul_one]
  rw [mobiusV_eq_fromRows, Matrix.fromRows_mul, hNM, Matrix.one_mul]

lemma Gmat_siegelAction {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀) :
    Gmat (siegelAction Γ Ω₀) = Γ * Gmat Ω₀ * Γᵀ := by
  let Ω₁ := siegelAction Γ Ω₀
  let Y₀ := realToComplex (matIm Ω₀)
  let Y₁ := realToComplex (matIm Ω₁)
  let M := siegelM Γ Ω₀
  let V₀ := mobiusV Ω₀
  let V₁ := mobiusV Ω₁
  let T := realToComplex Γ
  have hΩ₁ : IsSiegelUpperHalf Ω₁ := isSiegelUpperHalf_siegelAction hΓ hΩ₀
  have hV : T * V₀ = V₁ * M := realToComplex_mul_mobiusV_siegelAction hΓ hΩ₀
  have hMinv : Y₁⁻¹ = M * Y₀⁻¹ * Mᴴ := inv_imPart_siegelAction_eq hΓ hΩ₀
  have hTt : realToComplex Γᵀ = Tᴴ := (realToComplex_conjTranspose Γ).symm
  have hJ : T * sympJ ℂ s * Tᴴ = sympJ ℂ s := by
    rw [← hTt, ← realToComplex_sympJ, ← realToComplex_mul, ← realToComplex_mul]
    rw [isSymplectic_row_iff.mp hΓ]
  have hL : realToComplex (Γ * Gmat Ω₀ * Γᵀ) + Complex.I • sympJ ℂ s =
      T * (realToComplex (Gmat Ω₀) + Complex.I • sympJ ℂ s) * Tᴴ := by
    rw [realToComplex_mul, realToComplex_mul, hTt]
    rw [Matrix.mul_add, Matrix.add_mul]
    have hsm : T * (Complex.I • sympJ ℂ s) * Tᴴ = Complex.I • sympJ ℂ s := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hJ]
    rw [hsm]
  have hmid : T * (realToComplex (Gmat Ω₀) + Complex.I • sympJ ℂ s) * Tᴴ =
      T * (V₀ * Y₀⁻¹ * V₀ᴴ) * Tᴴ := by
    rw [Gmat_add_I_sympJ_eq hΩ₀]
  have hconj : T * (V₀ * Y₀⁻¹ * V₀ᴴ) * Tᴴ = (T * V₀) * Y₀⁻¹ * (T * V₀)ᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsub : (T * V₀) * Y₀⁻¹ * (T * V₀)ᴴ = (V₁ * M) * Y₀⁻¹ * (V₁ * M)ᴴ := by
    rw [hV]
  have hfin : (V₁ * M) * Y₀⁻¹ * (V₁ * M)ᴴ = V₁ * Y₁⁻¹ * V₁ᴴ := by
    rw [conjTranspose_mul]
    calc
      V₁ * M * Y₀⁻¹ * (Mᴴ * V₁ᴴ) = V₁ * (M * Y₀⁻¹ * Mᴴ) * V₁ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = V₁ * Y₁⁻¹ * V₁ᴴ := by rw [hMinv]
  have hR : V₁ * Y₁⁻¹ * V₁ᴴ = realToComplex (Gmat Ω₁) + Complex.I • sympJ ℂ s :=
    (Gmat_add_I_sympJ_eq hΩ₁).symm
  have hcomplex : realToComplex (Γ * Gmat Ω₀ * Γᵀ) =
      realToComplex (Gmat Ω₁) := by
    apply add_right_cancel (b := Complex.I • sympJ ℂ s)
    exact hL.trans (hmid.trans (hconj.trans (hsub.trans (hfin.trans hR))))
  have hmat := congrArg matRe hcomplex
  simpa [matRe_realToComplex, Ω₁] using hmat.symm

/-! ## Matrix 2-norm toolkit -/

lemma opNorm2R_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ opNorm2R A := by
  rw [opNorm2R_eq_norm]
  exact norm_nonneg A

lemma opNorm2C_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : 0 ≤ opNorm2C A := by
  rw [opNorm2C_eq_norm]
  exact norm_nonneg A

lemma opNorm2R_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : opNorm2R (A + B) ≤ opNorm2R A + opNorm2R B := by
  rw [opNorm2R_eq_norm, opNorm2R_eq_norm, opNorm2R_eq_norm]
  exact norm_add_le A B

lemma opNorm2C_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNorm2C (A + B) ≤ opNorm2C A + opNorm2C B := by
  rw [opNorm2C_eq_norm, opNorm2C_eq_norm, opNorm2C_eq_norm]
  exact norm_add_le A B

lemma opNorm2R_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    opNorm2R (A * B) ≤ opNorm2R A * opNorm2R B := by
  rw [opNorm2R_eq_norm, opNorm2R_eq_norm, opNorm2R_eq_norm]
  exact Matrix.l2_opNorm_mul A B

lemma opNorm2C_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    opNorm2C (A * B) ≤ opNorm2C A * opNorm2C B := by
  rw [opNorm2C_eq_norm, opNorm2C_eq_norm, opNorm2C_eq_norm]
  exact Matrix.l2_opNorm_mul A B

lemma opNorm2R_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    opNorm2R Aᵀ = opNorm2R A := by
  rw [opNorm2R_eq_norm, opNorm2R_eq_norm]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose (𝕜 := ℝ) A

lemma opNorm2C_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm2C Aᴴ = opNorm2C A := by
  rw [opNorm2C_eq_norm, opNorm2C_eq_norm]
  exact Matrix.l2_opNorm_conjTranspose A

lemma ofLp_toEuclideanLin {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ((Matrix.toEuclideanLin (𝕜 := 𝕜) A) x).ofLp = A *ᵥ x.ofLp := by
  change ((Matrix.toLpLin 2 2 A) x).ofLp = _
  rw [Matrix.toLpLin_apply]

lemma norm_sq_toEuclideanLin {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A) x‖ ^ 2 =
      ∑ i, ‖(A *ᵥ x.ofLp) i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofLp_toEuclideanLin]

lemma norm_complexCast {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv n ℂ).symm (fun i => (x.ofLp i : ℂ))‖ = ‖x‖ := by
  let xC : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun i => (x.ofLp i : ℂ))
  have hsq : ‖xC‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxC : xC.ofLp i = (x.ofLp i : ℂ) := rfl
    rw [hxC, ← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]
    ring
  calc
    ‖xC‖ = Real.sqrt (‖xC‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖x‖ ^ 2) := by rw [hsq]
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)

lemma re_mulVec_complexCast {m n : Type*} [Fintype n] (M : Matrix m n ℂ)
    (x : EuclideanSpace ℝ n) (i : m) :
    (((M *ᵥ fun j => (x.ofLp j : ℂ)) i).re) = ((matRe M *ᵥ x.ofLp) i) := by
  calc
    (((M *ᵥ fun j => (x.ofLp j : ℂ)) i).re)
        = (∑ j, M i j * (x.ofLp j : ℂ)).re := rfl
    _ = ∑ j, (M i j * (x.ofLp j : ℂ)).re := map_sum Complex.reAddGroupHom _ _
    _ = ∑ j, (M i j).re * x.ofLp j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Complex.mul_re]
    _ = ((matRe M *ᵥ x.ofLp) i) := rfl

lemma im_mulVec_complexCast {m n : Type*} [Fintype n] (M : Matrix m n ℂ)
    (x : EuclideanSpace ℝ n) (i : m) :
    (((M *ᵥ fun j => (x.ofLp j : ℂ)) i).im) = ((matIm M *ᵥ x.ofLp) i) := by
  calc
    (((M *ᵥ fun j => (x.ofLp j : ℂ)) i).im)
        = (∑ j, M i j * (x.ofLp j : ℂ)).im := rfl
    _ = ∑ j, (M i j * (x.ofLp j : ℂ)).im := map_sum Complex.imAddGroupHom _ _
    _ = ∑ j, (M i j).im * x.ofLp j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Complex.mul_im]
    _ = ((matIm M *ᵥ x.ofLp) i) := rfl

lemma opNorm2R_im_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm2R (matIm A) ≤ opNorm2C A := by
  let TR := (Matrix.toEuclideanLin (𝕜 := ℝ) (matIm A)).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound TR (opNorm2C_nonneg A) ?_
  intro x
  let xC : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun j => (x.ofLp j : ℂ))
  let TC := (Matrix.toEuclideanLin (𝕜 := ℂ) A).toContinuousLinearMap
  have hsq : ‖TR x‖ ^ 2 ≤ ‖TC xC‖ ^ 2 := by
    change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (matIm A)) x‖ ^ 2 ≤
      ‖(Matrix.toEuclideanLin (𝕜 := ℂ) A) xC‖ ^ 2
    rw [norm_sq_toEuclideanLin, norm_sq_toEuclideanLin]
    refine Finset.sum_le_sum fun i _ => ?_
    have hxC : xC.ofLp = fun j => (x.ofLp j : ℂ) := rfl
    rw [hxC]
    have him := im_mulVec_complexCast A x i
    have h1 : ‖(matIm A *ᵥ x.ofLp) i‖ ^ 2 = (((A *ᵥ fun j => (x.ofLp j : ℂ)) i).im) ^ 2 := by
      rw [Real.norm_eq_abs, ← him, sq_abs]
    rw [h1]
    calc
      (((A *ᵥ fun j => (x.ofLp j : ℂ)) i).im) ^ 2
          ≤ Complex.normSq ((A *ᵥ fun j => (x.ofLp j : ℂ)) i) := by
            simpa [sq] using Complex.im_sq_le_normSq ((A *ᵥ fun j => (x.ofLp j : ℂ)) i)
      _ = ‖(A *ᵥ fun j => (x.ofLp j : ℂ)) i‖ ^ 2 :=
            Complex.normSq_eq_norm_sq _
  have hle : ‖TR x‖ ≤ ‖TC xC‖ := by
    have := sq_le_sq.mp hsq
    simpa [abs_of_nonneg (norm_nonneg _)] using this
  calc
    ‖TR x‖ ≤ ‖TC xC‖ := hle
    _ ≤ opNorm2C A * ‖xC‖ := ContinuousLinearMap.le_opNorm TC xC
    _ = opNorm2C A * ‖x‖ := by rw [norm_complexCast]

lemma opNorm2R_re_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm2R (matRe A) ≤ opNorm2C A := by
  let TR := (Matrix.toEuclideanLin (𝕜 := ℝ) (matRe A)).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound TR (opNorm2C_nonneg A) ?_
  intro x
  let xC : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun j => (x.ofLp j : ℂ))
  let TC := (Matrix.toEuclideanLin (𝕜 := ℂ) A).toContinuousLinearMap
  have hsq : ‖TR x‖ ^ 2 ≤ ‖TC xC‖ ^ 2 := by
    change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (matRe A)) x‖ ^ 2 ≤
      ‖(Matrix.toEuclideanLin (𝕜 := ℂ) A) xC‖ ^ 2
    rw [norm_sq_toEuclideanLin, norm_sq_toEuclideanLin]
    refine Finset.sum_le_sum fun i _ => ?_
    have hxC : xC.ofLp = fun j => (x.ofLp j : ℂ) := rfl
    rw [hxC]
    have hre := re_mulVec_complexCast A x i
    have h1 : ‖(matRe A *ᵥ x.ofLp) i‖ ^ 2 = (((A *ᵥ fun j => (x.ofLp j : ℂ)) i).re) ^ 2 := by
      rw [Real.norm_eq_abs, ← hre, sq_abs]
    rw [h1]
    calc
      (((A *ᵥ fun j => (x.ofLp j : ℂ)) i).re) ^ 2
          ≤ Complex.normSq ((A *ᵥ fun j => (x.ofLp j : ℂ)) i) := by
            simpa [sq] using Complex.re_sq_le_normSq ((A *ᵥ fun j => (x.ofLp j : ℂ)) i)
      _ = ‖(A *ᵥ fun j => (x.ofLp j : ℂ)) i‖ ^ 2 :=
            Complex.normSq_eq_norm_sq _
  have hle : ‖TR x‖ ≤ ‖TC xC‖ := by
    have := sq_le_sq.mp hsq
    simpa [abs_of_nonneg (norm_nonneg _)] using this
  calc
    ‖TR x‖ ≤ ‖TC xC‖ := hle
    _ ≤ opNorm2C A * ‖xC‖ := ContinuousLinearMap.le_opNorm TC xC
    _ = opNorm2C A * ‖x‖ := by rw [norm_complexCast]

lemma norm_sq_complexSplit {n : Type*} [Fintype n] (z : EuclideanSpace ℂ n) :
    ‖z‖ ^ 2 =
      ‖(EuclideanSpace.equiv n ℝ).symm (fun i => (z.ofLp i).re)‖ ^ 2 +
      ‖(EuclideanSpace.equiv n ℝ).symm (fun i => (z.ofLp i).im)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖z.ofLp i‖ ^ 2 = (z.ofLp i).re ^ 2 + (z.ofLp i).im ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma mulVec_realToComplex_split {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (z : EuclideanSpace ℂ n) (i : m) :
    ((realToComplex A *ᵥ z.ofLp) i) =
      ((A *ᵥ fun j => (z.ofLp j).re) i : ℂ) +
        Complex.I * ((A *ᵥ fun j => (z.ofLp j).im) i : ℂ) := by
  apply Complex.ext
  · calc
      ((realToComplex A *ᵥ z.ofLp) i).re
          = (∑ j, (A i j : ℂ) * z.ofLp j).re := rfl
      _ = ∑ j, ((A i j : ℂ) * z.ofLp j).re := map_sum Complex.reAddGroupHom _ _
      _ = ∑ j, A i j * (z.ofLp j).re := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Complex.mul_re]
      _ = (A *ᵥ fun j => (z.ofLp j).re) i := rfl
      _ = (((A *ᵥ fun j => (z.ofLp j).re) i : ℂ) +
            Complex.I * ((A *ᵥ fun j => (z.ofLp j).im) i : ℂ)).re := by simp
  · calc
      ((realToComplex A *ᵥ z.ofLp) i).im
          = (∑ j, (A i j : ℂ) * z.ofLp j).im := rfl
      _ = ∑ j, ((A i j : ℂ) * z.ofLp j).im := map_sum Complex.imAddGroupHom _ _
      _ = ∑ j, A i j * (z.ofLp j).im := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Complex.mul_im]
      _ = (A *ᵥ fun j => (z.ofLp j).im) i := rfl
      _ = (((A *ᵥ fun j => (z.ofLp j).re) i : ℂ) +
            Complex.I * ((A *ᵥ fun j => (z.ofLp j).im) i : ℂ)).im := by simp

lemma opNorm2C_realToComplex_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : opNorm2C (realToComplex A) ≤ opNorm2R A := by
  let TC := (Matrix.toEuclideanLin (𝕜 := ℂ) (realToComplex A)).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound TC (opNorm2R_nonneg A) ?_
  intro z
  let xa : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm (fun i => (z.ofLp i).re)
  let xb : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm (fun i => (z.ofLp i).im)
  let TA := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  have hsq : ‖TC z‖ ^ 2 ≤ (opNorm2R A * ‖z‖) ^ 2 := by
    change ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (realToComplex A)) z‖ ^ 2 ≤ _
    rw [norm_sq_toEuclideanLin]
    have hcoord : ∑ i, ‖(realToComplex A *ᵥ z.ofLp) i‖ ^ 2 =
        ‖TA xa‖ ^ 2 + ‖TA xb‖ ^ 2 := by
      change ∑ i, ‖(realToComplex A *ᵥ z.ofLp) i‖ ^ 2 =
        ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) xa‖ ^ 2 +
        ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) xb‖ ^ 2
      rw [norm_sq_toEuclideanLin, norm_sq_toEuclideanLin]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul := mulVec_realToComplex_split A z i
      have hxa : xa.ofLp = fun j => (z.ofLp j).re := rfl
      have hxb : xb.ofLp = fun j => (z.ofLp j).im := rfl
      rw [hxa, hxb, hmul]
      have hnorm : ‖((A *ᵥ fun j => (z.ofLp j).re) i : ℂ) +
          Complex.I * ((A *ᵥ fun j => (z.ofLp j).im) i : ℂ)‖ ^ 2 =
          ‖(A *ᵥ fun j => (z.ofLp j).re) i‖ ^ 2 +
            ‖(A *ᵥ fun j => (z.ofLp j).im) i‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
          Complex.mul_re, Complex.mul_im]
        ring
      rw [hnorm]
    rw [hcoord]
    have h1 : ‖TA xa‖ ≤ opNorm2R A * ‖xa‖ := ContinuousLinearMap.le_opNorm TA xa
    have h2 : ‖TA xb‖ ≤ opNorm2R A * ‖xb‖ := ContinuousLinearMap.le_opNorm TA xb
    have hn : ‖xa‖ ^ 2 + ‖xb‖ ^ 2 = ‖z‖ ^ 2 := by
      simpa [xa, xb] using (norm_sq_complexSplit z).symm
    have hA0 : 0 ≤ opNorm2R A := opNorm2R_nonneg A
    calc
      ‖TA xa‖ ^ 2 + ‖TA xb‖ ^ 2
          ≤ (opNorm2R A * ‖xa‖) ^ 2 + (opNorm2R A * ‖xb‖) ^ 2 := by
            gcongr
      _ = (opNorm2R A) ^ 2 * (‖xa‖ ^ 2 + ‖xb‖ ^ 2) := by ring
      _ = (opNorm2R A) ^ 2 * ‖z‖ ^ 2 := by rw [hn]
      _ = (opNorm2R A * ‖z‖) ^ 2 := by ring
  have hz0 : 0 ≤ opNorm2R A * ‖z‖ := mul_nonneg (opNorm2R_nonneg A) (norm_nonneg z)
  have hle : ‖TC z‖ ≤ opNorm2R A * ‖z‖ := by
    have := sq_le_sq.mp hsq
    simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hz0] using this
  exact hle

lemma opNorm2R_realToComplex_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : opNorm2R A ≤ opNorm2C (realToComplex A) := by
  let TR := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound TR (opNorm2C_nonneg (realToComplex A)) ?_
  intro x
  let xC : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun i => (x.ofLp i : ℂ))
  let TC := (Matrix.toEuclideanLin (𝕜 := ℂ) (realToComplex A)).toContinuousLinearMap
  have hnorm : ‖TC xC‖ = ‖TR x‖ := by
    change ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (realToComplex A)) xC‖ =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖
    have hsq : ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (realToComplex A)) xC‖ ^ 2 =
        ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ ^ 2 := by
      rw [norm_sq_toEuclideanLin, norm_sq_toEuclideanLin]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hxC : xC.ofLp = fun j => (x.ofLp j : ℂ) := rfl
      rw [hxC]
      have hcoord : ((realToComplex A *ᵥ fun j => (x.ofLp j : ℂ)) i) =
          (((A *ᵥ x.ofLp) i : ℝ) : ℂ) := by
        apply Complex.ext
        · calc
            ((realToComplex A *ᵥ fun j => (x.ofLp j : ℂ)) i).re
                = (∑ j, (A i j : ℂ) * (x.ofLp j : ℂ)).re := rfl
            _ = ∑ j, ((A i j : ℂ) * (x.ofLp j : ℂ)).re := map_sum Complex.reAddGroupHom _ _
            _ = ∑ j, A i j * x.ofLp j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp [Complex.mul_re]
            _ = ((A *ᵥ x.ofLp) i : ℝ) := rfl
        · calc
            ((realToComplex A *ᵥ fun j => (x.ofLp j : ℂ)) i).im
                = (∑ j, (A i j : ℂ) * (x.ofLp j : ℂ)).im := rfl
            _ = ∑ j, ((A i j : ℂ) * (x.ofLp j : ℂ)).im := map_sum Complex.imAddGroupHom _ _
            _ = 0 := by
                  refine Finset.sum_eq_zero fun j _ => ?_
                  simp [Complex.mul_im]
            _ = (((A *ᵥ x.ofLp) i : ℝ) : ℂ).im := by simp
      rw [hcoord]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal,
        Real.norm_eq_abs, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  calc
    ‖TR x‖ = ‖TC xC‖ := hnorm.symm
    _ ≤ opNorm2C (realToComplex A) * ‖xC‖ := ContinuousLinearMap.le_opNorm TC xC
    _ = opNorm2C (realToComplex A) * ‖x‖ := by rw [norm_complexCast]

lemma opNorm2_realToComplex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : opNorm2C (realToComplex A) = opNorm2R A :=
  le_antisymm (opNorm2C_realToComplex_le A) (opNorm2R_realToComplex_le A)

lemma norm_sq_sumElim {m n : Type*} [Fintype m] [Fintype n]
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv (m ⊕ n) ℝ).symm (Sum.elim x.ofLp y.ofLp)‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  simp

lemma norm_sq_fromBlocks_inl {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A B C D : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (fromBlocks A B C D))
        ((EuclideanSpace.equiv (n ⊕ n) ℝ).symm (Sum.elim x.ofLp 0))‖ ^ 2 =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ ^ 2 +
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) x‖ ^ 2 := by
  rw [norm_sq_toEuclideanLin, norm_sq_toEuclideanLin, norm_sq_toEuclideanLin]
  have hx : ((EuclideanSpace.equiv (n ⊕ n) ℝ).symm (Sum.elim x.ofLp 0)).ofLp =
      Sum.elim x.ofLp 0 := rfl
  rw [hx, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type]
  simp

lemma norm_sq_fromBlocks_inr {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A B C D : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (fromBlocks A B C D))
        ((EuclideanSpace.equiv (n ⊕ n) ℝ).symm (Sum.elim 0 x.ofLp))‖ ^ 2 =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) B) x‖ ^ 2 +
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) D) x‖ ^ 2 := by
  rw [norm_sq_toEuclideanLin, norm_sq_toEuclideanLin, norm_sq_toEuclideanLin]
  have hx : ((EuclideanSpace.equiv (n ⊕ n) ℝ).symm (Sum.elim 0 x.ofLp)).ofLp =
      Sum.elim (0 : n → ℝ) x.ofLp := rfl
  rw [hx, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type]
  simp

lemma norm_sq_le_sum_norm_sq {m : Type*} [Fintype m] (a b : EuclideanSpace ℝ m) :
    ‖a‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  nlinarith [sq_nonneg ‖b‖]

lemma opNorm2R_fromBlocks_block_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A B C D : Matrix m n ℝ) :
    opNorm2R A ≤ opNorm2R (fromBlocks A B C D) ∧
    opNorm2R B ≤ opNorm2R (fromBlocks A B C D) ∧
    opNorm2R C ≤ opNorm2R (fromBlocks A B C D) ∧
    opNorm2R D ≤ opNorm2R (fromBlocks A B C D) := by
  let M := fromBlocks A B C D
  let TM := (Matrix.toEuclideanLin (𝕜 := ℝ) M).toContinuousLinearMap
  have hM0 : 0 ≤ opNorm2R M := opNorm2R_nonneg M
  have hA : opNorm2R A ≤ opNorm2R M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 ?_
    intro x
    let x' : EuclideanSpace ℝ (n ⊕ n) :=
      (EuclideanSpace.equiv (n ⊕ n) ℝ).symm (Sum.elim x.ofLp 0)
    have hnorm : ‖x'‖ = ‖x‖ := by
      have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
        have := norm_sq_sumElim x (0 : EuclideanSpace ℝ n)
        simpa [x'] using this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hsq1 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ ^ 2 ≤ ‖TM x'‖ ^ 2 := by
      change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ ^ 2 ≤
        ‖(Matrix.toEuclideanLin (𝕜 := ℝ) M) x'‖ ^ 2
      rw [norm_sq_fromBlocks_inl]
      exact norm_sq_le_sum_norm_sq _ _
    have hle1 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ ≤ ‖TM x'‖ := by
      have := sq_le_sq.mp hsq1
      simpa [abs_of_nonneg (norm_nonneg _)] using this
    calc
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap x‖
          = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ := rfl
      _ ≤ ‖TM x'‖ := hle1
      _ ≤ opNorm2R M * ‖x'‖ := ContinuousLinearMap.le_opNorm TM x'
      _ = opNorm2R M * ‖x‖ := by rw [hnorm]
  have hB : opNorm2R B ≤ opNorm2R M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 ?_
    intro x
    let x' : EuclideanSpace ℝ (n ⊕ n) :=
      (EuclideanSpace.equiv (n ⊕ n) ℝ).symm (Sum.elim 0 x.ofLp)
    have hnorm : ‖x'‖ = ‖x‖ := by
      have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
        have := norm_sq_sumElim (0 : EuclideanSpace ℝ n) x
        simpa [x'] using this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hsq1 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) B) x‖ ^ 2 ≤ ‖TM x'‖ ^ 2 := by
      change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) B) x‖ ^ 2 ≤
        ‖(Matrix.toEuclideanLin (𝕜 := ℝ) M) x'‖ ^ 2
      rw [norm_sq_fromBlocks_inr]
      exact norm_sq_le_sum_norm_sq _ _
    have hle1 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) B) x‖ ≤ ‖TM x'‖ := by
      have := sq_le_sq.mp hsq1
      simpa [abs_of_nonneg (norm_nonneg _)] using this
    calc
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) B).toContinuousLinearMap x‖
          = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) B) x‖ := rfl
      _ ≤ ‖TM x'‖ := hle1
      _ ≤ opNorm2R M * ‖x'‖ := ContinuousLinearMap.le_opNorm TM x'
      _ = opNorm2R M * ‖x‖ := by rw [hnorm]
  have hC : opNorm2R C ≤ opNorm2R M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 ?_
    intro x
    let x' : EuclideanSpace ℝ (n ⊕ n) :=
      (EuclideanSpace.equiv (n ⊕ n) ℝ).symm (Sum.elim x.ofLp 0)
    have hnorm : ‖x'‖ = ‖x‖ := by
      have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
        have := norm_sq_sumElim x (0 : EuclideanSpace ℝ n)
        simpa [x'] using this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hsq1 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) x‖ ^ 2 ≤ ‖TM x'‖ ^ 2 := by
      change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) x‖ ^ 2 ≤
        ‖(Matrix.toEuclideanLin (𝕜 := ℝ) M) x'‖ ^ 2
      rw [norm_sq_fromBlocks_inl]
      exact le_add_of_nonneg_left (sq_nonneg ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖)
    have hle1 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) x‖ ≤ ‖TM x'‖ := by
      have := sq_le_sq.mp hsq1
      simpa [abs_of_nonneg (norm_nonneg _)] using this
    calc
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C).toContinuousLinearMap x‖
          = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) x‖ := rfl
      _ ≤ ‖TM x'‖ := hle1
      _ ≤ opNorm2R M * ‖x'‖ := ContinuousLinearMap.le_opNorm TM x'
      _ = opNorm2R M * ‖x‖ := by rw [hnorm]
  have hD : opNorm2R D ≤ opNorm2R M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 ?_
    intro x
    let x' : EuclideanSpace ℝ (n ⊕ n) :=
      (EuclideanSpace.equiv (n ⊕ n) ℝ).symm (Sum.elim 0 x.ofLp)
    have hnorm : ‖x'‖ = ‖x‖ := by
      have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
        have := norm_sq_sumElim (0 : EuclideanSpace ℝ n) x
        simpa [x'] using this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hsq1 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) D) x‖ ^ 2 ≤ ‖TM x'‖ ^ 2 := by
      change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) D) x‖ ^ 2 ≤
        ‖(Matrix.toEuclideanLin (𝕜 := ℝ) M) x'‖ ^ 2
      rw [norm_sq_fromBlocks_inr]
      exact le_add_of_nonneg_left (sq_nonneg ‖(Matrix.toEuclideanLin (𝕜 := ℝ) B) x‖)
    have hle1 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) D) x‖ ≤ ‖TM x'‖ := by
      have := sq_le_sq.mp hsq1
      simpa [abs_of_nonneg (norm_nonneg _)] using this
    calc
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) D).toContinuousLinearMap x‖
          = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) D) x‖ := rfl
      _ ≤ ‖TM x'‖ := hle1
      _ ≤ opNorm2R M * ‖x'‖ := ContinuousLinearMap.le_opNorm TM x'
      _ = opNorm2R M * ‖x‖ := by rw [hnorm]
  exact ⟨hA, hB, hC, hD⟩

lemma opNorm2_fromBlocks_le {s : ℕ} (A B C D : Matrix (Fin s) (Fin s) ℝ) :
    opNorm2R A ≤ opNorm2R (fromBlocks A B C D) ∧
    opNorm2R B ≤ opNorm2R (fromBlocks A B C D) ∧
    opNorm2R C ≤ opNorm2R (fromBlocks A B C D) ∧
    opNorm2R D ≤ opNorm2R (fromBlocks A B C D) :=
  opNorm2R_fromBlocks_block_le A B C D

lemma norm_sq_toEuclideanLin_sympJ {s : ℕ}
    (x : EuclideanSpace ℝ (Fin s ⊕ Fin s)) :
    ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (sympJ ℝ s)) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_toEuclideanLin, EuclideanSpace.real_norm_sq_eq]
  have hx : sympJ ℝ s *ᵥ x.ofLp = Sum.elim (x.ofLp ∘ Sum.inr) (-(x.ofLp ∘ Sum.inl)) := by
    rw [sympJ, Matrix.fromBlocks_mulVec]
    have hneg : (-1 : Matrix (Fin s) (Fin s) ℝ) =
        -(1 : Matrix (Fin s) (Fin s) ℝ) := by simp
    rw [hneg, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec]
    ext i
    cases i <;> simp
  rw [hx, Fintype.sum_sum_type]
  simp [Real.norm_eq_abs, sq_abs, add_comm]

lemma opNorm2R_sympJ_le_one (s : ℕ) : opNorm2R (sympJ ℝ s) ≤ 1 := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (sympJ ℝ s)).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) ?_
  intro x
  have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (sympJ ℝ s)) x‖ ^ 2 = _
    exact norm_sq_toEuclideanLin_sympJ x
  have h : ‖T x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [h, one_mul]

noncomputable def maxEntryNorm {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  if h : 0 < s then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) (fun i =>
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
        (fun j => ‖A i j‖))
  else 0

lemma le_maxEntryNorm {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (i j : Fin s) :
    ‖A i j‖ ≤ maxEntryNorm A := by
  have h : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  unfold maxEntryNorm
  simp only [h, ↓reduceDIte]
  exact le_trans (Finset.le_sup' (fun j => ‖A i j‖) (Finset.mem_univ j))
    (Finset.le_sup' (fun i => Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
      (fun j => ‖A i j‖)) (Finset.mem_univ i))

lemma maxEntryNorm_nonneg {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    0 ≤ maxEntryNorm A := by
  by_cases h : 0 < s
  · have hle := le_maxEntryNorm A ⟨0, h⟩ ⟨0, h⟩
    exact le_trans (norm_nonneg _) hle
  · simp [maxEntryNorm, h]

lemma opNorm_le_frobenius_generic {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_
  intro x
  have hrow : ∀ i, ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤
      (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖x.ofLp j‖ ^ 2) := by
    intro i
    have h1 : ‖(A *ᵥ x.ofLp) i‖ ≤
        Real.sqrt (∑ j, ‖A i j‖ ^ 2) * Real.sqrt (∑ j, ‖x.ofLp j‖ ^ 2) := by
      calc
        ‖(A *ᵥ x.ofLp) i‖ = ‖∑ j, A i j * x.ofLp j‖ := rfl
        _ ≤ ∑ j, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
        _ = ∑ j, ‖A i j‖ * ‖x.ofLp j‖ := by simp [norm_mul]
        _ ≤ Real.sqrt (∑ j, ‖A i j‖ ^ 2) * Real.sqrt (∑ j, ‖x.ofLp j‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    calc
      ‖(A *ᵥ x.ofLp) i‖ ^ 2
          ≤ (Real.sqrt (∑ j, ‖A i j‖ ^ 2) * Real.sqrt (∑ j, ‖x.ofLp j‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖x.ofLp j‖ ^ 2) := by
            rw [mul_pow,
              Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  have hsq : ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap x‖ ^ 2 ≤
      (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
    change ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A) x‖ ^ 2 ≤ _
    have h1 := norm_sq_toEuclideanLin A x
    rw [h1, EuclideanSpace.norm_sq_eq (x := x)]
    calc
      ∑ i, ‖(A *ᵥ x.ofLp) i‖ ^ 2
          ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖x.ofLp j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖x.ofLp j‖ ^ 2) := by
            rw [Finset.sum_mul]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := Real.sqrt_nonneg _
  have hrhs : (Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖x‖) ^ 2 =
      (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _)]
  have hle : ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap x‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖x‖ := by
    have h2 : ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap x‖ ^ 2 ≤
        (Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖x‖) ^ 2 := by
      rw [hrhs]
      exact hsq
    have := sq_le_sq.mp h2
    simpa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hsqrt_nonneg (norm_nonneg _))] using this
  exact hle

lemma opNorm2R_le_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    opNorm2R A ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) :=
  opNorm_le_frobenius_generic (𝕜 := ℝ) A

lemma opNorm2C_le_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    opNorm2C A ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) :=
  opNorm_le_frobenius_generic (𝕜 := ℂ) A

lemma frobenius_le_card_max {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ (s : ℝ) * maxEntryNorm A := by
  have hM : 0 ≤ maxEntryNorm A := maxEntryNorm_nonneg A
  have hsum : ∑ i : Fin s, ∑ j : Fin s, ‖A i j‖ ^ 2 ≤
      (s : ℝ) ^ 2 * (maxEntryNorm A) ^ 2 := by
    calc
      ∑ i : Fin s, ∑ j : Fin s, ‖A i j‖ ^ 2
          ≤ ∑ i : Fin s, ∑ j : Fin s, (maxEntryNorm A) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (le_maxEntryNorm A i j) 2
      _ = (s : ℝ) ^ 2 * (maxEntryNorm A) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]
            ring
  calc
    Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)
        ≤ Real.sqrt ((s : ℝ) ^ 2 * (maxEntryNorm A) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (s : ℝ) * maxEntryNorm A := by
          have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          rw [show (s : ℝ) ^ 2 * (maxEntryNorm A) ^ 2 =
            ((s : ℝ) * maxEntryNorm A) ^ 2 by ring]
          exact Real.sqrt_sq (mul_nonneg hs hM)

lemma opNorm2_le_frobenius {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    opNorm2R A ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) ∧
    Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ (s : ℝ) * maxEntryNorm A :=
  ⟨opNorm2R_le_frobenius A, frobenius_le_card_max A⟩

/-! ## Extreme eigenvalues and Rayleigh inequalities -/

noncomputable def eigMinSym {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

noncomputable def eigMaxSym {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

lemma eigMinSym_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    eigMinSym hA ≤ hA.eigenvalues i :=
  Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)

lemma eigenvalues_le_eigMaxSym {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ eigMaxSym hA :=
  Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)

lemma eigMinSym_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : 0 < eigMinSym hA.isHermitian := by
  rw [eigMinSym, Finset.lt_inf'_iff]
  intro i _
  exact Matrix.PosDef.eigenvalues_pos hA i

lemma eigMaxSym_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : 0 < eigMaxSym hA.isHermitian := by
  let i0 : n := Classical.arbitrary n
  exact lt_of_lt_of_le (Matrix.PosDef.eigenvalues_pos hA i0)
    (eigenvalues_le_eigMaxSym hA.isHermitian i0)

lemma eigMinSym_le_eigMaxSym {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : eigMinSym hA ≤ eigMaxSym hA := by
  let i0 : n := Classical.arbitrary n
  exact le_trans (eigMinSym_le_eigenvalues hA i0)
    (eigenvalues_le_eigMaxSym hA i0)

lemma dotProduct_self_eq_norm_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    x ⬝ᵥ x = ‖(EuclideanSpace.equiv n ℝ).symm x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i * x i = x i ^ 2
  ring

lemma inner_toEuclideanCLM_eigen_expansion {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ n) :
    inner ℝ x ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A) x) =
      ∑ i, hA.eigenvalues i * (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 := by
  let b := hA.eigenvectorBasis
  let c : n → ℝ := fun i => inner ℝ (b i) x
  let C := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A
  have hx : x = ∑ i, c i • b i := (b.sum_repr' x).symm
  have hAb : ∀ i, C (b i) = hA.eigenvalues i • b i := by
    intro i
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM, hA.mulVec_eigenvectorBasis i]
    rfl
  have hCx : C (∑ i, c i • b i) =
      ∑ i, (hA.eigenvalues i * c i) • b i := by
    calc
      C (∑ i, c i • b i)
          = ∑ i, c i • C (b i) := by simp
      _ = ∑ i, c i • (hA.eigenvalues i • b i) := by simp [hAb]
      _ = ∑ i, (hA.eigenvalues i * c i) • b i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, mul_comm]
  conv_lhs => rw [hx]
  rw [hCx]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [c]
    ring
  · intro j _ hij
    simp [hij]
  · intro hi
    simp at hi

lemma rayleigh_eigMin_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    eigMinSym hA * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  let xE : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm x
  have hxdot : x ⬝ᵥ x = ∑ i, (inner ℝ (hA.eigenvectorBasis i) xE) ^ 2 := by
    rw [dotProduct_self_eq_norm_sq]
    exact (OrthonormalBasis.sum_sq_inner_right hA.eigenvectorBasis xE).symm
  have hxquad : x ⬝ᵥ (A *ᵥ x) =
      inner ℝ xE ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A) xE) := by
    simpa [xE, EuclideanSpace.equiv] using (Matrix.inner_toEuclideanCLM A xE xE).symm
  rw [hxdot, hxquad, inner_toEuclideanCLM_eigen_expansion hA xE, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (eigMinSym_le_eigenvalues (A := A) hA i) (sq_nonneg _)

lemma rayleigh_le_eigMax {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ eigMaxSym hA * (x ⬝ᵥ x) := by
  let xE : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm x
  have hxdot : x ⬝ᵥ x = ∑ i, (inner ℝ (hA.eigenvectorBasis i) xE) ^ 2 := by
    rw [dotProduct_self_eq_norm_sq]
    exact (OrthonormalBasis.sum_sq_inner_right hA.eigenvectorBasis xE).symm
  have hxquad : x ⬝ᵥ (A *ᵥ x) =
      inner ℝ xE ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A) xE) := by
    simpa [xE, EuclideanSpace.equiv] using (Matrix.inner_toEuclideanCLM A xE xE).symm
  rw [hxdot, hxquad, inner_toEuclideanCLM_eigen_expansion hA xE, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_eigMaxSym (A := A) hA i) (sq_nonneg _)

/-! ## Symplectic norm identities and the eigen-ratio bound -/

lemma opNorm2_symp_eq_inv {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ) :
    opNorm2R Γ = opNorm2R (sympInv Γ) ∧ opNorm2R Γ = opNorm2R Γ⁻¹ := by
  have hle : ∀ {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ},
      IsSymplectic Γ → opNorm2R (sympInv Γ) ≤ opNorm2R Γ := by
    intro Γ hΓ'
    unfold sympInv
    have hnegJ : opNorm2R (-sympJ ℝ s) = opNorm2R (sympJ ℝ s) := by
      rw [opNorm2R_eq_norm, opNorm2R_eq_norm, norm_neg]
    have hJ : opNorm2R (sympJ ℝ s) ≤ 1 := opNorm2R_sympJ_le_one s
    have hnegJle : opNorm2R (-sympJ ℝ s) ≤ 1 := by rw [hnegJ]; exact hJ
    have hT : opNorm2R Γᵀ = opNorm2R Γ := opNorm2R_transpose Γ
    have h1 : opNorm2R ((-sympJ ℝ s * Γᵀ) * sympJ ℝ s) ≤
        (opNorm2R (-sympJ ℝ s) * opNorm2R Γᵀ) * opNorm2R (sympJ ℝ s) := by
      calc
        opNorm2R ((-sympJ ℝ s * Γᵀ) * sympJ ℝ s)
            ≤ opNorm2R (-sympJ ℝ s * Γᵀ) * opNorm2R (sympJ ℝ s) :=
              opNorm2R_mul_le _ _
        _ ≤ (opNorm2R (-sympJ ℝ s) * opNorm2R Γᵀ) * opNorm2R (sympJ ℝ s) := by
              exact mul_le_mul_of_nonneg_right (opNorm2R_mul_le _ _) (opNorm2R_nonneg _)
    calc
      opNorm2R (-sympJ ℝ s * Γᵀ * sympJ ℝ s)
          ≤ (opNorm2R (-sympJ ℝ s) * opNorm2R Γᵀ) * opNorm2R (sympJ ℝ s) := h1
      _ ≤ (1 * opNorm2R Γ) * 1 := by
            rw [hT]
            exact mul_le_mul (mul_le_mul hnegJle (le_refl _) (opNorm2R_nonneg _)
              (by norm_num)) hJ (opNorm2R_nonneg _)
              (mul_nonneg (by norm_num) (opNorm2R_nonneg Γ))
      _ = opNorm2R Γ := by ring
  have hcomp : sympInv (sympInv Γ) = Γ := by
    exact Matrix.left_inv_eq_left_inv
      (sympInv_mul (isSymplectic_sympInv hΓ)) (mul_sympInv hΓ)
  have hback : opNorm2R Γ ≤ opNorm2R (sympInv Γ) := by
    calc
      opNorm2R Γ = opNorm2R (sympInv (sympInv Γ)) := by rw [hcomp]
      _ ≤ opNorm2R (sympInv Γ) :=
          hle (Γ := sympInv Γ) (isSymplectic_sympInv hΓ)
  have heq1 : opNorm2R Γ = opNorm2R (sympInv Γ) :=
    le_antisymm hback (hle hΓ)
  have hinv : Γ⁻¹ = sympInv Γ := Matrix.inv_eq_left_inv (sympInv_mul hΓ)
  exact ⟨heq1, by rw [hinv]; exact heq1⟩

lemma dotProduct_mulVec_transpose_sandwich {s : ℕ}
    (Γ G0 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (x : Fin s ⊕ Fin s → ℝ) :
    (Γᵀ *ᵥ x) ⬝ᵥ (G0 *ᵥ (Γᵀ *ᵥ x)) =
      x ⬝ᵥ ((Γ * G0 * Γᵀ) *ᵥ x) := by
  have hdot : (Γᵀ *ᵥ x) ⬝ᵥ (G0 *ᵥ (Γᵀ *ᵥ x)) =
      x ⬝ᵥ (Γ *ᵥ (G0 *ᵥ (Γᵀ *ᵥ x))) := by
    let z := G0 *ᵥ (Γᵀ *ᵥ x)
    have h1 : (Γᵀ *ᵥ x) ⬝ᵥ z = z ⬝ᵥ (Γᵀ *ᵥ x) := dotProduct_comm _ _
    have h2 : z ⬝ᵥ (Γᵀ *ᵥ x) = x ⬝ᵥ (Γ *ᵥ z) :=
      Matrix.dotProduct_transpose_mulVec Γ z x
    exact h1.trans h2
  rw [hdot]
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma opNorm2_symp_le_sqrt_eig_ratio {s : ℕ} [NeZero s]
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (hΩ : IsSiegelUpperHalf (siegelAction Γ Ω₀)) :
    opNorm2R Γ ≤ Real.sqrt (
      eigMaxSym (A := Gmat (siegelAction Γ Ω₀)) (Gmat_posDef hΩ).isHermitian /
      eigMinSym (A := Gmat Ω₀) (Gmat_posDef hΩ₀).isHermitian) := by
  let G0 := Gmat Ω₀
  let G1 := Gmat (siegelAction Γ Ω₀)
  have hG0h : (Gmat Ω₀).IsHermitian := (Gmat_posDef hΩ₀).isHermitian
  have hG1h : (Gmat (siegelAction Γ Ω₀)).IsHermitian := (Gmat_posDef hΩ).isHermitian
  let m0 := eigMinSym (A := Gmat Ω₀) hG0h
  let M1 := eigMaxSym (A := Gmat (siegelAction Γ Ω₀)) hG1h
  have hm0 : 0 < m0 := eigMinSym_pos (A := Gmat Ω₀) (Gmat_posDef hΩ₀)
  have hM1 : 0 < M1 := eigMaxSym_pos (A := Gmat (siegelAction Γ Ω₀)) (Gmat_posDef hΩ)
  have hG1 : G1 = Γ * G0 * Γᵀ := Gmat_siegelAction hΓ hΩ₀
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) Γᵀ).toContinuousLinearMap
  have hbound : opNorm2R Γᵀ ≤ Real.sqrt (M1 / m0) := by
    refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) ?_
    intro xE
    let x := xE.ofLp
    let y := Γᵀ *ᵥ x
    have hlower : m0 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G0 *ᵥ y) :=
      rayleigh_eigMin_le (A := Gmat Ω₀) hG0h y
    have hupper : x ⬝ᵥ (G1 *ᵥ x) ≤ M1 * (x ⬝ᵥ x) :=
      rayleigh_le_eigMax (A := Gmat (siegelAction Γ Ω₀)) hG1h x
    have hrel : y ⬝ᵥ (G0 *ᵥ y) = x ⬝ᵥ (G1 *ᵥ x) := by
      rw [hG1]
      exact dotProduct_mulVec_transpose_sandwich Γ G0 x
    have hnormx : x ⬝ᵥ x = ‖xE‖ ^ 2 := by
      exact dotProduct_self_eq_norm_sq x
    have hnormy : y ⬝ᵥ y = ‖T xE‖ ^ 2 := by
      change y ⬝ᵥ y = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) Γᵀ) xE‖ ^ 2
      rw [norm_sq_toEuclideanLin, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hy : y i = (Γᵀ *ᵥ xE.ofLp) i := rfl
      rw [hy, Real.norm_eq_abs, sq_abs, sq]
    have hsq : ‖T xE‖ ^ 2 ≤ (M1 / m0) * ‖xE‖ ^ 2 := by
      have hmul : m0 * ‖T xE‖ ^ 2 ≤ M1 * ‖xE‖ ^ 2 := by
        calc
          m0 * ‖T xE‖ ^ 2 = m0 * (y ⬝ᵥ y) := by rw [hnormy]
          _ ≤ y ⬝ᵥ (G0 *ᵥ y) := hlower
          _ = x ⬝ᵥ (G1 *ᵥ x) := hrel
          _ ≤ M1 * (x ⬝ᵥ x) := hupper
          _ = M1 * ‖xE‖ ^ 2 := by rw [hnormx]
      rw [show (M1 / m0) * ‖xE‖ ^ 2 = (M1 * ‖xE‖ ^ 2) / m0 by ring]
      rw [le_div_iff₀ hm0]
      nlinarith [hmul]
    have hratio : 0 ≤ M1 / m0 := div_nonneg hM1.le hm0.le
    have hrhs : (Real.sqrt (M1 / m0) * ‖xE‖) ^ 2 = (M1 / m0) * ‖xE‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hratio]
    have hsq2 : ‖T xE‖ ^ 2 ≤ (Real.sqrt (M1 / m0) * ‖xE‖) ^ 2 := by
      rw [hrhs]
      exact hsq
    have hle := sq_le_sq.mp hsq2
    simpa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] using hle
  rw [← opNorm2R_transpose Γ]
  exact hbound

/-! ## Finite-precision Möbius evaluation -/

lemma norm_entry_le_opNorm_generic {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) (i : m) (j : n) :
    ‖A i j‖ ≤ ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap‖ := by
  let T := (Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap
  let e : EuclideanSpace 𝕜 n := (EuclideanSpace.equiv n 𝕜).symm (Pi.single j 1)
  have he_ofLp : e.ofLp = Pi.single j (1 : 𝕜) := rfl
  have he_sq : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, he_ofLp]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      simp at hj
  have he : ‖e‖ = 1 := by
    calc
      ‖e‖ = Real.sqrt (‖e‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 1 := by rw [he_sq]
      _ = 1 := Real.sqrt_one
  have hcoord : ‖A i j‖ ^ 2 ≤ ‖T e‖ ^ 2 := by
    change ‖A i j‖ ^ 2 ≤ ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A) e‖ ^ 2
    rw [norm_sq_toEuclideanLin]
    have hrow : (A *ᵥ e.ofLp) i = A i j := by
      rw [he_ofLp, Matrix.mulVec_single_one]
      rfl
    calc
      ‖A i j‖ ^ 2 = ‖(A *ᵥ e.ofLp) i‖ ^ 2 := by rw [hrow]
      _ ≤ ∑ i' : m, ‖(A *ᵥ e.ofLp) i'‖ ^ 2 :=
            Finset.single_le_sum (f := fun i' => ‖(A *ᵥ e.ofLp) i'‖ ^ 2)
              (fun i' _ => sq_nonneg _) (Finset.mem_univ i)
  have hnormT : ‖T e‖ ≤ ‖T‖ * ‖e‖ := ContinuousLinearMap.le_opNorm T e
  have hsq : ‖A i j‖ ^ 2 ≤ (‖T‖ * 1) ^ 2 := by
    calc
      ‖A i j‖ ^ 2 ≤ ‖T e‖ ^ 2 := hcoord
      _ ≤ (‖T‖ * ‖e‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnormT 2
      _ = (‖T‖ * 1) ^ 2 := by rw [he]
  have h := sq_le_sq.mp hsq
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (norm_nonneg _) zero_le_one),
    mul_one] using h

lemma norm_entry_le_opNorm2C {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) (i : m) (j : n) :
    ‖A i j‖ ≤ opNorm2C A := by
  rw [opNorm2C_eq_norm, Matrix.l2_opNorm_def]
  exact norm_entry_le_opNorm_generic (𝕜 := ℂ) A i j

lemma norm_entry_le_opNorm2R {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (i : m) (j : n) :
    ‖A i j‖ ≤ opNorm2R A := by
  rw [opNorm2R_eq_norm, Matrix.l2_opNorm_def]
  exact norm_entry_le_opNorm_generic (𝕜 := ℝ) A i j

lemma frobenius_le_card_mul_opNorm2C {s : ℕ} (A : Matrix (Fin s) (Fin s) ℂ) :
    Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ (s : ℝ) * opNorm2C A := by
  have hA0 : 0 ≤ opNorm2C A := opNorm2C_nonneg A
  have hsum : ∑ i : Fin s, ∑ j : Fin s, ‖A i j‖ ^ 2 ≤
      (s : ℝ) ^ 2 * (opNorm2C A) ^ 2 := by
    calc
      ∑ i : Fin s, ∑ j : Fin s, ‖A i j‖ ^ 2
          ≤ ∑ i : Fin s, ∑ j : Fin s, (opNorm2C A) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_opNorm2C A i j) 2
      _ = (s : ℝ) ^ 2 * (opNorm2C A) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]
            ring
  calc
    Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)
        ≤ Real.sqrt ((s : ℝ) ^ 2 * (opNorm2C A) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (s : ℝ) * opNorm2C A := by
          have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          rw [show (s : ℝ) ^ 2 * (opNorm2C A) ^ 2 = ((s : ℝ) * opNorm2C A) ^ 2 by ring]
          exact Real.sqrt_sq (mul_nonneg hs hA0)

lemma one_add_pow_le_of_mul_le_half {u : ℝ} (hu : 0 ≤ u) :
    ∀ n : ℕ, (n : ℝ) * u ≤ 1 / 2 → (1 + u) ^ n ≤ 1 + 2 * (n : ℝ) * u
  | 0, _ => by simp
  | n + 1, h => by
      have hn : (n : ℝ) * u ≤ 1 / 2 := by
        have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by norm_num
        rw [hcast, add_mul, one_mul] at h
        nlinarith
      have ih := one_add_pow_le_of_mul_le_half hu n hn
      have hnonneg : 0 ≤ 1 + u := by linarith
      have hmul : (1 + u) ^ n * (1 + u) ≤ (1 + 2 * (n : ℝ) * u) * (1 + u) :=
        mul_le_mul_of_nonneg_right ih hnonneg
      have hnu : 2 * (n : ℝ) * u ≤ 1 := by
        have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by norm_num
        rw [hcast, add_mul, one_mul] at h
        nlinarith
      have h2 : 2 * (n : ℝ) * u * u ≤ u := by
        have := mul_le_mul_of_nonneg_right hnu hu
        nlinarith
      have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by norm_num
      rw [pow_succ, hcast]
      nlinarith [hmul, h2]

lemma one_add_pow_sub_one_le {u : ℝ} (hu : 0 ≤ u) {n : ℕ}
    (hn : (n : ℝ) * u ≤ 1 / 2) :
    (1 + u) ^ n - 1 ≤ 2 * (n : ℝ) * u := by
  have := one_add_pow_le_of_mul_le_half hu n hn
  linarith

noncomputable def c1 (s : ℕ) : ℝ :=
  16 * ((s : ℝ) + 2) * (((s : ℝ) ^ 2) + (s : ℝ) + 1)

lemma c1_pos (s : ℕ) : 0 < c1 s := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h1 : 0 < (s : ℝ) + 2 := by linarith
  have h2 : 0 < (s : ℝ) ^ 2 + (s : ℝ) + 1 := by nlinarith [sq_nonneg (s : ℝ)]
  unfold c1
  exact mul_pos (mul_pos (by norm_num) h1) h2

lemma c1_nonneg (s : ℕ) : 0 ≤ c1 s := le_of_lt (c1_pos s)

noncomputable def floatU (P : ℕ) : ℝ := (2 : ℝ) ^ (-(P : ℤ))

structure ScalarRounding (u : ℝ) where
  fl_add : ℂ → ℂ → ℂ
  fl_mul : ℂ → ℂ → ℂ
  h_add : ∀ a b, ‖fl_add a b - (a + b)‖ ≤ u * ‖a + b‖
  h_mul : ∀ a b, ‖fl_mul a b - a * b‖ ≤ u * ‖a * b‖

structure MobiusFloatEval (s : ℕ) (P : ℕ) where
  u : ℝ
  hu : u = (2 : ℝ) ^ (-(P : ℤ))
  N_hat : Matrix (Fin s) (Fin s) ℂ
  M_hat : Matrix (Fin s) (Fin s) ℂ
  Omega_hat : Matrix (Fin s) (Fin s) ℂ

noncomputable def flSumFin (fl_add : ℂ → ℂ → ℂ) : (n : ℕ) → (Fin n → ℂ) → ℂ
  | 0, _ => 0
  | n + 1, f => fl_add (f 0) (flSumFin fl_add n (fun i => f (Fin.succ i)))

lemma flSumFin_err {u : ℝ} (fl_add : ℂ → ℂ → ℂ) (hu : 0 ≤ u)
    (hadd : ∀ a b, ‖fl_add a b - (a + b)‖ ≤ u * ‖a + b‖) :
    ∀ (n : ℕ) (f : Fin n → ℂ),
      ‖flSumFin fl_add n f - ∑ i : Fin n, f i‖ ≤
        ((1 + u) ^ n - 1) * ∑ i : Fin n, ‖f i‖ := by
  intro n
  induction n with
  | zero =>
      intro f
      simp [flSumFin]
  | succ n ih =>
      intro f
      let g : Fin n → ℂ := fun i => f (Fin.succ i)
      let S := flSumFin fl_add n g
      let T := ∑ i : Fin n, g i
      let A := ∑ i : Fin n, ‖g i‖
      have hIH : ‖S - T‖ ≤ ((1 + u) ^ n - 1) * A := ih g
      have hsplit : ∑ i : Fin (n + 1), f i = f 0 + T := by
        rw [Fin.sum_univ_succ]
      have hnormsplit : ∑ i : Fin (n + 1), ‖f i‖ = ‖f 0‖ + A := by
        rw [Fin.sum_univ_succ]
      rw [hsplit, hnormsplit]
      change ‖fl_add (f 0) S - (f 0 + T)‖ ≤
        ((1 + u) ^ (n + 1) - 1) * (‖f 0‖ + A)
      have htri := norm_add_le (fl_add (f 0) S - (f 0 + S)) (S - T)
      have htri' : ‖fl_add (f 0) S - (f 0 + T)‖ ≤
          ‖fl_add (f 0) S - (f 0 + S)‖ + ‖S - T‖ := by
        have heq : (fl_add (f 0) S - (f 0 + S)) + (S - T) =
            fl_add (f 0) S - (f 0 + T) := by abel
        rwa [heq] at htri
      have h1 : ‖fl_add (f 0) S - (f 0 + S)‖ ≤ u * ‖f 0 + S‖ := hadd _ _
      have hTle : ‖T‖ ≤ A := norm_sum_le Finset.univ g
      have hpownonneg : 0 ≤ (1 + u) ^ n - 1 := by
        have hge : 1 ≤ (1 + u) ^ n := one_le_pow₀ (by linarith)
        linarith
      have hST : ‖S‖ ≤ ‖T‖ + ‖S - T‖ := by
        have h := norm_add_le T (S - T)
        have heq : T + (S - T) = S := by abel
        rwa [heq] at h
      have hS : ‖S‖ ≤ (1 + u) ^ n * A := by
        calc
          ‖S‖ ≤ ‖T‖ + ‖S - T‖ := hST
          _ ≤ A + ((1 + u) ^ n - 1) * A := add_le_add hTle hIH
          _ = (1 + u) ^ n * A := by ring
      have h2 : ‖f 0 + S‖ ≤ ‖f 0‖ + (1 + u) ^ n * A :=
        (norm_add_le _ _).trans (add_le_add (le_refl (‖f 0‖)) hS)
      have hb1 : ‖fl_add (f 0) S - (f 0 + T)‖ ≤
          u * (‖f 0‖ + (1 + u) ^ n * A) + ((1 + u) ^ n - 1) * A := by
        have hmul := mul_le_mul_of_nonneg_left h2 hu
        exact htri'.trans (add_le_add (le_trans h1 hmul) hIH)
      have hu_le : u ≤ (1 + u) ^ (n + 1) - 1 := by
        have hge : 1 ≤ (1 + u) ^ n := one_le_pow₀ (by linarith)
        rw [pow_succ]
        nlinarith [hu, hge]
      calc
        ‖fl_add (f 0) S - (f 0 + T)‖
            ≤ u * (‖f 0‖ + (1 + u) ^ n * A) + ((1 + u) ^ n - 1) * A := hb1
        _ = u * ‖f 0‖ + ((1 + u) ^ (n + 1) - 1) * A := by
              rw [pow_succ]
              ring
        _ ≤ ((1 + u) ^ (n + 1) - 1) * ‖f 0‖ +
              ((1 + u) ^ (n + 1) - 1) * A := by
              have hmul := mul_le_mul_of_nonneg_right hu_le (norm_nonneg (f 0))
              nlinarith
        _ = ((1 + u) ^ (n + 1) - 1) * (‖f 0‖ + A) := by ring

noncomputable def flMatMulAdd {s : ℕ} (fl_add fl_mul : ℂ → ℂ → ℂ)
    (A Ω B : Matrix (Fin s) (Fin s) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j => flSumFin fl_add (s + 1)
    (Fin.cons (B i j) (fun k => fl_mul (A i k) (Ω k j)))

lemma flMatMulAdd_entry_err {s : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (fl_add fl_mul : ℂ → ℂ → ℂ)
    (hadd : ∀ a b, ‖fl_add a b - (a + b)‖ ≤ u * ‖a + b‖)
    (hmul : ∀ a b, ‖fl_mul a b - a * b‖ ≤ u * ‖a * b‖)
    (A Ω B : Matrix (Fin s) (Fin s) ℂ) (i j : Fin s) :
    ‖flMatMulAdd fl_add fl_mul A Ω B i j - (A * Ω + B) i j‖ ≤
      ((1 + u) ^ (s + 2) - 1) *
        (‖B i j‖ + ∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖) := by
  let p : Fin s → ℂ := fun k => fl_mul (A i k) (Ω k j)
  let q : Fin s → ℂ := fun k => A i k * Ω k j
  let list : Fin (s + 1) → ℂ := Fin.cons (B i j) p
  let S := flSumFin fl_add (s + 1) list
  have hsum_list : ∑ k : Fin (s + 1), list k = B i j + ∑ k : Fin s, p k := by
    rw [Fin.sum_univ_succ]
    rfl
  have hnorm_list : ∑ k : Fin (s + 1), ‖list k‖ =
      ‖B i j‖ + ∑ k : Fin s, ‖p k‖ := by
    rw [Fin.sum_univ_succ]
    rfl
  have hsum_err : ‖S - (B i j + ∑ k : Fin s, p k)‖ ≤
      ((1 + u) ^ (s + 1) - 1) * (‖B i j‖ + ∑ k : Fin s, ‖p k‖) := by
    have h := flSumFin_err fl_add hu hadd (s + 1) list
    rwa [hsum_list, hnorm_list] at h
  have htarget : flMatMulAdd fl_add fl_mul A Ω B i j = S := rfl
  have hcenter : (A * Ω + B) i j = B i j + ∑ k : Fin s, q k := by
    rw [Matrix.add_apply, Matrix.mul_apply, add_comm]
  rw [htarget, hcenter]
  have hdiff : (B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k) =
      ∑ k : Fin s, (p k - q k) := by
    rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  have htri := norm_add_le (S - (B i j + ∑ k : Fin s, p k))
    ((B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k))
  have htri' : ‖S - (B i j + ∑ k : Fin s, q k)‖ ≤
      ‖S - (B i j + ∑ k : Fin s, p k)‖ +
        ‖(B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k)‖ := by
    have heq : (S - (B i j + ∑ k : Fin s, p k)) +
        ((B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k)) =
        S - (B i j + ∑ k : Fin s, q k) := by abel
    rwa [heq] at htri
  have hpdiff : ‖(B i j + ∑ k : Fin s, p k) - (B i j + ∑ k : Fin s, q k)‖ ≤
      u * ∑ k : Fin s, ‖q k‖ := by
    rw [hdiff]
    calc
      ‖∑ k : Fin s, (p k - q k)‖ ≤ ∑ k : Fin s, ‖p k - q k‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin s, u * ‖q k‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            change ‖fl_mul (A i k) (Ω k j) - A i k * Ω k j‖ ≤ u * ‖A i k * Ω k j‖
            exact hmul _ _
      _ = u * ∑ k : Fin s, ‖q k‖ := by rw [Finset.mul_sum]
  have hp_le : ∑ k : Fin s, ‖p k‖ ≤ (1 + u) * ∑ k : Fin s, ‖q k‖ := by
    have hterm : ∀ k : Fin s, ‖p k‖ ≤ (1 + u) * ‖q k‖ := by
      intro k
      have hm := hmul (A i k) (Ω k j)
      have hpq : ‖p k - q k‖ ≤ u * ‖q k‖ := by
        change ‖fl_mul (A i k) (Ω k j) - A i k * Ω k j‖ ≤ u * ‖A i k * Ω k j‖
        exact hm
      have h := norm_add_le (q k) (p k - q k)
      have heq : q k + (p k - q k) = p k := by abel
      rw [heq] at h
      nlinarith [h, hpq]
    calc
      ∑ k : Fin s, ‖p k‖ ≤ ∑ k : Fin s, (1 + u) * ‖q k‖ :=
        Finset.sum_le_sum fun k _ => hterm k
      _ = (1 + u) * ∑ k : Fin s, ‖q k‖ := by rw [Finset.mul_sum]
  let Aq := ∑ k : Fin s, ‖q k‖
  let Bq := ‖B i j‖
  have hAq0 : 0 ≤ Aq := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hBq0 : 0 ≤ Bq := norm_nonneg _
  have hAq_eq : Aq = ∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖ := by
    change ∑ k : Fin s, ‖q k‖ = _
    refine Finset.sum_congr rfl fun k _ => ?_
    exact norm_mul (A i k) (Ω k j)
  have h1 : ‖S - (B i j + ∑ k : Fin s, q k)‖ ≤
      ((1 + u) ^ (s + 1) - 1) * (Bq + (1 + u) * Aq) + u * Aq := by
    have h := htri'.trans (add_le_add hsum_err hpdiff)
    have hcoef : 0 ≤ (1 + u) ^ (s + 1) - 1 := by
      have hge : 1 ≤ (1 + u) ^ (s + 1) := one_le_pow₀ (by linarith)
      linarith
    have hsumle : ((1 + u) ^ (s + 1) - 1) * (Bq + ∑ k, ‖p k‖) ≤
        ((1 + u) ^ (s + 1) - 1) * (Bq + (1 + u) * Aq) := by
      gcongr
    exact h.trans (add_le_add hsumle le_rfl)
  have halpha_beta : ((1 + u) ^ (s + 2) - 1) =
      (1 + u) * ((1 + u) ^ (s + 1) - 1) + u := by
    rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]
    ring
  have hbeta_ge_alpha : ((1 + u) ^ (s + 1) - 1) ≤ ((1 + u) ^ (s + 2) - 1) := by
    have hnonneg : 0 ≤ (1 + u) ^ (s + 1) := pow_nonneg (by linarith) _
    rw [halpha_beta]
    nlinarith
  calc
    ‖S - (B i j + ∑ k : Fin s, q k)‖
        ≤ ((1 + u) ^ (s + 1) - 1) * (Bq + (1 + u) * Aq) + u * Aq := h1
    _ = ((1 + u) ^ (s + 1) - 1) * Bq + ((1 + u) ^ (s + 2) - 1) * Aq := by
          rw [halpha_beta]
          ring_nf
    _ ≤ ((1 + u) ^ (s + 2) - 1) * Bq + ((1 + u) ^ (s + 2) - 1) * Aq := by
          have hcoef := mul_le_mul_of_nonneg_right hbeta_ge_alpha hBq0
          nlinarith [hcoef]
    _ = ((1 + u) ^ (s + 2) - 1) * (Bq + Aq) := by ring
    _ = ((1 + u) ^ (s + 2) - 1) *
          (‖B i j‖ + ∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖) := by
          rw [hAq_eq]

lemma frob_mul_sq_le {s : ℕ} (A Ω : Matrix (Fin s) (Fin s) ℂ) :
    ∑ i : Fin s, ∑ j : Fin s, (∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖) ^ 2 ≤
      (∑ i : Fin s, ∑ k : Fin s, ‖A i k‖ ^ 2) *
        (∑ j : Fin s, ∑ k : Fin s, ‖Ω k j‖ ^ 2) := by
  calc
    ∑ i : Fin s, ∑ j : Fin s, (∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖) ^ 2
        ≤ ∑ i : Fin s, ∑ j : Fin s,
            (∑ k : Fin s, ‖A i k‖ ^ 2) * (∑ k : Fin s, ‖Ω k j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun k => ‖A i k‖) (fun k => ‖Ω k j‖)
    _ = (∑ i : Fin s, ∑ k : Fin s, ‖A i k‖ ^ 2) *
          (∑ j : Fin s, ∑ k : Fin s, ‖Ω k j‖ ^ 2) := by
          rw [Finset.sum_mul_sum]

lemma frob_add_sq_le {s : ℕ} (a b : Fin s → Fin s → ℝ) :
    ∑ i : Fin s, ∑ j : Fin s, (a i j + b i j) ^ 2 ≤
      2 * ((∑ i : Fin s, ∑ j : Fin s, a i j ^ 2) +
        ∑ i : Fin s, ∑ j : Fin s, b i j ^ 2) := by
  have hterm : ∀ i j : Fin s, (a i j + b i j) ^ 2 ≤
      2 * (a i j ^ 2 + b i j ^ 2) := by
    intro i j
    nlinarith [sq_nonneg (a i j - b i j)]
  calc
    ∑ i, ∑ j, (a i j + b i j) ^ 2
        ≤ ∑ i, ∑ j, 2 * (a i j ^ 2 + b i j ^ 2) := by
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ i, ∑ j, (2 * a i j ^ 2 + 2 * b i j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = 2 * ((∑ i, ∑ j, a i j ^ 2) + ∑ i, ∑ j, b i j ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring

lemma flMatMulAdd_pow_bound {s : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hsu : ((s : ℝ) + 2) * u ≤ 1 / 2) :
    (1 + u) ^ (s + 2) - 1 ≤ 2 * ((s : ℝ) + 2) * u := by
  have hsu' : (((s + 2 : ℕ)) : ℝ) * u ≤ 1 / 2 := by
    simpa [Nat.cast_add] using hsu
  have h := one_add_pow_sub_one_le (n := s + 2) hu hsu'
  simpa [Nat.cast_add] using h

lemma flMatMulAdd_entry_K_bound {s : ℕ} {u K : ℝ} (hu : 0 ≤ u)
    (fl_add fl_mul : ℂ → ℂ → ℂ)
    (hadd : ∀ a b, ‖fl_add a b - (a + b)‖ ≤ u * ‖a + b‖)
    (hmul : ∀ a b, ‖fl_mul a b - a * b‖ ≤ u * ‖a * b‖)
    (A Ω B : Matrix (Fin s) (Fin s) ℂ)
    (hK : (1 + u) ^ (s + 2) - 1 ≤ K) :
    ∀ i j, ‖flMatMulAdd fl_add fl_mul A Ω B i j - (A * Ω + B) i j‖ ≤
      K * (‖B i j‖ + ∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖) := by
  intro i j
  have h := flMatMulAdd_entry_err hu fl_add fl_mul hadd hmul A Ω B i j
  have hB0 : 0 ≤ ‖B i j‖ + ∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖ :=
    add_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_right hK hB0)

lemma flMatMulAdd_frob_sq_le {s : ℕ} {u K : ℝ} (hu : 0 ≤ u)
    (fl_add fl_mul : ℂ → ℂ → ℂ)
    (hadd : ∀ a b, ‖fl_add a b - (a + b)‖ ≤ u * ‖a + b‖)
    (hmul : ∀ a b, ‖fl_mul a b - a * b‖ ≤ u * ‖a * b‖)
    (A Ω B : Matrix (Fin s) (Fin s) ℂ)
    (hK : (1 + u) ^ (s + 2) - 1 ≤ K) :
    ∑ i : Fin s, ∑ j : Fin s,
        ‖flMatMulAdd fl_add fl_mul A Ω B i j - (A * Ω + B) i j‖ ^ 2 ≤
      2 * K ^ 2 * ((∑ i : Fin s, ∑ j : Fin s, ‖B i j‖ ^ 2) +
        (∑ i : Fin s, ∑ k : Fin s, ‖A i k‖ ^ 2) *
          (∑ j : Fin s, ∑ k : Fin s, ‖Ω k j‖ ^ 2)) := by
  let E := flMatMulAdd fl_add fl_mul A Ω B - (A * Ω + B)
  have hentry := flMatMulAdd_entry_K_bound hu fl_add fl_mul hadd hmul A Ω B hK
  have hsum1 : ∑ i : Fin s, ∑ j : Fin s, ‖E i j‖ ^ 2 ≤
      K ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
        (‖B i j‖ + ∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖) ^ 2 := by
    calc
      ∑ i, ∑ j, ‖E i j‖ ^ 2
          ≤ ∑ i, ∑ j, K ^ 2 *
              (‖B i j‖ + ∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hp := pow_le_pow_left₀ (norm_nonneg (E i j)) (hentry i j) 2
            simpa [mul_pow] using hp
      _ = K ^ 2 * ∑ i, ∑ j,
              (‖B i j‖ + ∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
  have houter := frob_add_sq_le (fun i j : Fin s => ‖B i j‖)
    (fun i j : Fin s => ∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖)
  have hQ := frob_mul_sq_le A Ω
  calc
    ∑ i, ∑ j, ‖E i j‖ ^ 2
        ≤ K ^ 2 * ∑ i, ∑ j,
            (‖B i j‖ + ∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖) ^ 2 := hsum1
    _ ≤ K ^ 2 * (2 * ((∑ i, ∑ j, ‖B i j‖ ^ 2) +
          ∑ i, ∑ j, (∑ k : Fin s, ‖A i k‖ * ‖Ω k j‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left houter (sq_nonneg K)
    _ ≤ K ^ 2 * (2 * ((∑ i, ∑ j, ‖B i j‖ ^ 2) +
          (∑ i, ∑ k, ‖A i k‖ ^ 2) * (∑ j, ∑ k, ‖Ω k j‖ ^ 2))) := by
        have hinner := add_le_add (le_refl (∑ i : Fin s, ∑ j : Fin s, ‖B i j‖ ^ 2)) hQ
        have h2 := mul_le_mul_of_nonneg_left hinner (by norm_num : (0:ℝ) ≤ 2)
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
    _ = 2 * K ^ 2 * ((∑ i, ∑ j, ‖B i j‖ ^ 2) +
          (∑ i, ∑ k, ‖A i k‖ ^ 2) * (∑ j, ∑ k, ‖Ω k j‖ ^ 2)) := by ring

lemma sqrt_add_mul_le {B2 A2 O2 : ℝ} (hB : 0 ≤ B2) (hA : 0 ≤ A2) (hO : 0 ≤ O2) :
    Real.sqrt (B2 + A2 * O2) ≤ Real.sqrt B2 + Real.sqrt A2 * Real.sqrt O2 := by
  have hFA0 : 0 ≤ Real.sqrt A2 := Real.sqrt_nonneg A2
  have hFO0 : 0 ≤ Real.sqrt O2 := Real.sqrt_nonneg O2
  have hFB0 : 0 ≤ Real.sqrt B2 := Real.sqrt_nonneg B2
  have hsq : B2 + A2 * O2 ≤ (Real.sqrt B2 + Real.sqrt A2 * Real.sqrt O2) ^ 2 := by
    have h1 : (Real.sqrt A2 * Real.sqrt O2) ^ 2 = A2 * O2 := by
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hO]
    have h2 : (Real.sqrt B2 + Real.sqrt A2 * Real.sqrt O2) ^ 2 =
        B2 + 2 * Real.sqrt B2 * (Real.sqrt A2 * Real.sqrt O2) + A2 * O2 := by
      rw [add_sq, Real.sq_sqrt hB, h1]
    rw [h2]
    have hcross : 0 ≤ 2 * Real.sqrt B2 * (Real.sqrt A2 * Real.sqrt O2) :=
      mul_nonneg (mul_nonneg (by norm_num) hFB0) (mul_nonneg hFA0 hFO0)
    linarith
  calc
    Real.sqrt (B2 + A2 * O2)
        ≤ Real.sqrt ((Real.sqrt B2 + Real.sqrt A2 * Real.sqrt O2) ^ 2) :=
          Real.sqrt_le_sqrt hsq
    _ = Real.sqrt B2 + Real.sqrt A2 * Real.sqrt O2 :=
          Real.sqrt_sq (add_nonneg hFB0 (mul_nonneg hFA0 hFO0))

lemma flMatMulAdd_final_alg {s : ℕ} {u A B O : ℝ}
    (hu : 0 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B) (hO : 0 ≤ O) :
    Real.sqrt 2 * (2 * ((s : ℝ) + 2) * u) *
        ((s : ℝ) * B + ((s : ℝ) * A) * ((s : ℝ) * O)) ≤
      (c1 s / 2) * u * ((A + B) * (O + 1)) := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hO1 : 0 ≤ O + 1 := by linarith
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    calc
      Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
            exact Real.sqrt_sq (by norm_num)
  have hsqrt2K : Real.sqrt 2 * (2 * ((s : ℝ) + 2) * u) ≤ 4 * ((s : ℝ) + 2) * u := by
    have hK0 : 0 ≤ 2 * ((s : ℝ) + 2) * u := by positivity
    calc
      Real.sqrt 2 * (2 * ((s : ℝ) + 2) * u)
          ≤ 2 * (2 * ((s : ℝ) + 2) * u) := mul_le_mul_of_nonneg_right hsqrt2 hK0
      _ = 4 * ((s : ℝ) + 2) * u := by ring
  have hcore : (s : ℝ) * B + ((s : ℝ) * A) * ((s : ℝ) * O) ≤
      ((s : ℝ) ^ 2 + (s : ℝ)) * (A + B) * (O + 1) := by
    have h1 : (s : ℝ) * B ≤ ((s : ℝ) ^ 2 + (s : ℝ)) * B :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (s : ℝ)]) hB
    have hB' : (s : ℝ) * B ≤ ((s : ℝ) ^ 2 + (s : ℝ)) * B * (O + 1) := by
      have hB0 : 0 ≤ (s : ℝ) * B := mul_nonneg hs0 hB
      have hmul : (s : ℝ) * B ≤ (s : ℝ) * B * (O + 1) := by
        nlinarith [hB0, hO1]
      exact hmul.trans (mul_le_mul_of_nonneg_right h1 hO1)
    have hs2 : (s : ℝ) * (s : ℝ) ≤ (s : ℝ) ^ 2 + (s : ℝ) := by
      nlinarith [hs0]
    have hleft : (s : ℝ) * (s : ℝ) * A * O ≤ ((s : ℝ) ^ 2 + (s : ℝ)) * A * O := by
      have h := mul_le_mul_of_nonneg_right hs2 hA
      exact mul_le_mul_of_nonneg_right h hO
    have hright : ((s : ℝ) ^ 2 + (s : ℝ)) * A * O ≤
        ((s : ℝ) ^ 2 + (s : ℝ)) * A * (O + 1) := by
      have hcoef : 0 ≤ ((s : ℝ) ^ 2 + (s : ℝ)) * A :=
        mul_nonneg (add_nonneg (sq_nonneg _) hs0) hA
      exact mul_le_mul_of_nonneg_left (by linarith : O ≤ O + 1) hcoef
    have h2 : ((s : ℝ) * A) * ((s : ℝ) * O) ≤
        ((s : ℝ) ^ 2 + (s : ℝ)) * A * (O + 1) := by
      have hL : ((s : ℝ) * A) * ((s : ℝ) * O) = (s : ℝ) * (s : ℝ) * A * O := by ring
      rw [hL]
      exact hleft.trans hright
    calc
      (s : ℝ) * B + ((s : ℝ) * A) * ((s : ℝ) * O)
          ≤ ((s : ℝ) ^ 2 + (s : ℝ)) * B * (O + 1) +
              ((s : ℝ) ^ 2 + (s : ℝ)) * A * (O + 1) := add_le_add hB' h2
      _ = ((s : ℝ) ^ 2 + (s : ℝ)) * (A + B) * (O + 1) := by ring
  calc
    Real.sqrt 2 * (2 * ((s : ℝ) + 2) * u) *
        ((s : ℝ) * B + ((s : ℝ) * A) * ((s : ℝ) * O))
        ≤ Real.sqrt 2 * (2 * ((s : ℝ) + 2) * u) *
            (((s : ℝ) ^ 2 + (s : ℝ)) * (A + B) * (O + 1)) :=
          mul_le_mul_of_nonneg_left hcore
            (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    _ ≤ 4 * ((s : ℝ) + 2) * u *
          (((s : ℝ) ^ 2 + (s : ℝ)) * (A + B) * (O + 1)) := by
          have hR0 : 0 ≤ ((s : ℝ) ^ 2 + (s : ℝ)) * (A + B) * (O + 1) :=
            mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) hs0) (add_nonneg hA hB)) hO1
          exact mul_le_mul_of_nonneg_right hsqrt2K hR0
    _ ≤ (c1 s / 2) * u * ((A + B) * (O + 1)) := by
          have h4s : 0 ≤ 4 * ((s : ℝ) + 2) := by positivity
          have hcoef : 4 * ((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ)) ≤
              (16 * ((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ) + 1)) / 2 := by
            have hX0 : 0 ≤ ((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ) + 1) := by positivity
            calc
              4 * ((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ))
                  ≤ 4 * ((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) h4s
              _ ≤ 8 * (((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ) + 1)) := by
                    have h1 : 4 * (((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ) + 1)) ≤
                        8 * (((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ) + 1)) :=
                      mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) hX0
                    simpa [mul_assoc] using h1
              _ = (16 * ((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ) + 1)) / 2 := by ring
          have hnonneg : 0 ≤ u * ((A + B) * (O + 1)) :=
            mul_nonneg hu (mul_nonneg (add_nonneg hA hB) hO1)
          have hstep := mul_le_mul_of_nonneg_right hcoef hnonneg
          calc
            4 * ((s : ℝ) + 2) * u * (((s : ℝ) ^ 2 + (s : ℝ)) * (A + B) * (O + 1))
                = (4 * ((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ))) *
                    (u * ((A + B) * (O + 1))) := by ring
            _ ≤ (16 * ((s : ℝ) + 2) * ((s : ℝ) ^ 2 + (s : ℝ) + 1) / 2) *
                    (u * ((A + B) * (O + 1))) := hstep
            _ = (c1 s / 2) * u * ((A + B) * (O + 1)) := by unfold c1; ring

lemma flMatMulAdd_opNorm_err_general {s : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hsu : ((s : ℝ) + 2) * u ≤ 1 / 2)
    (fl_add fl_mul : ℂ → ℂ → ℂ)
    (hadd : ∀ a b, ‖fl_add a b - (a + b)‖ ≤ u * ‖a + b‖)
    (hmul : ∀ a b, ‖fl_mul a b - a * b‖ ≤ u * ‖a * b‖)
    (A Ω B : Matrix (Fin s) (Fin s) ℂ) :
    opNorm2C (flMatMulAdd fl_add fl_mul A Ω B - (A * Ω + B)) ≤
      (c1 s / 2) * u * ((opNorm2C A + opNorm2C B) * (opNorm2C Ω + 1)) := by
  let K := 2 * ((s : ℝ) + 2) * u
  let E := flMatMulAdd fl_add fl_mul A Ω B - (A * Ω + B)
  have hK0 : 0 ≤ K := by positivity
  have hpowK : (1 + u) ^ (s + 2) - 1 ≤ K := by
    simpa [K] using flMatMulAdd_pow_bound hu hsu
  have hfrob : ∑ i : Fin s, ∑ j : Fin s, ‖E i j‖ ^ 2 ≤
      2 * K ^ 2 * ((∑ i : Fin s, ∑ j : Fin s, ‖B i j‖ ^ 2) +
        (∑ i : Fin s, ∑ k : Fin s, ‖A i k‖ ^ 2) *
          (∑ j : Fin s, ∑ k : Fin s, ‖Ω k j‖ ^ 2)) :=
    flMatMulAdd_frob_sq_le hu fl_add fl_mul hadd hmul A Ω B hpowK
  let B2 := ∑ i : Fin s, ∑ j : Fin s, ‖B i j‖ ^ 2
  let A2 := ∑ i : Fin s, ∑ k : Fin s, ‖A i k‖ ^ 2
  let O2 := ∑ j : Fin s, ∑ k : Fin s, ‖Ω k j‖ ^ 2
  let FB := Real.sqrt B2
  let FA := Real.sqrt A2
  let FO := Real.sqrt O2
  have hB2 : 0 ≤ B2 := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA2 : 0 ≤ A2 := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hO2 : 0 ≤ O2 := Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hFB : FB ≤ (s : ℝ) * opNorm2C B := frobenius_le_card_mul_opNorm2C B
  have hFA : FA ≤ (s : ℝ) * opNorm2C A := frobenius_le_card_mul_opNorm2C A
  have hFO : FO ≤ (s : ℝ) * opNorm2C Ω := by
    have hcomm : O2 = ∑ i : Fin s, ∑ j : Fin s, ‖Ω i j‖ ^ 2 := by
      change (∑ j : Fin s, ∑ k : Fin s, ‖Ω k j‖ ^ 2) = _
      rw [Finset.sum_comm]
    change Real.sqrt O2 ≤ _
    rw [hcomm]
    exact frobenius_le_card_mul_opNorm2C Ω
  have hsqrt_total : Real.sqrt (2 * K ^ 2 * (B2 + A2 * O2)) ≤
      Real.sqrt 2 * K * (FB + FA * FO) := by
    have hFB0 : 0 ≤ FB := Real.sqrt_nonneg _
    have hFA0 : 0 ≤ FA := Real.sqrt_nonneg _
    have hFO0 : 0 ≤ FO := Real.sqrt_nonneg _
    have hX0 : 0 ≤ FB + FA * FO := add_nonneg hFB0 (mul_nonneg hFA0 hFO0)
    have hsq : 2 * K ^ 2 * (B2 + A2 * O2) ≤
        (Real.sqrt 2 * K * (FB + FA * FO)) ^ 2 := by
      have hinner : B2 + A2 * O2 ≤ (FB + FA * FO) ^ 2 := by
        change B2 + A2 * O2 ≤ (Real.sqrt B2 + Real.sqrt A2 * Real.sqrt O2) ^ 2
        have hR : (Real.sqrt B2 + Real.sqrt A2 * Real.sqrt O2) ^ 2 =
            B2 + 2 * Real.sqrt B2 * (Real.sqrt A2 * Real.sqrt O2) + A2 * O2 := by
          rw [add_sq, Real.sq_sqrt hB2, mul_pow, Real.sq_sqrt hA2, Real.sq_sqrt hO2]
        rw [hR]
        have hcross : 0 ≤ 2 * Real.sqrt B2 * (Real.sqrt A2 * Real.sqrt O2) :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg B2))
            (mul_nonneg (Real.sqrt_nonneg A2) (Real.sqrt_nonneg O2))
        linarith
      calc
        2 * K ^ 2 * (B2 + A2 * O2)
            ≤ 2 * K ^ 2 * (FB + FA * FO) ^ 2 :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (Real.sqrt 2 * K * (FB + FA * FO)) ^ 2 := by
              have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
              calc
                2 * K ^ 2 * (FB + FA * FO) ^ 2
                    = (Real.sqrt 2) ^ 2 * K ^ 2 * (FB + FA * FO) ^ 2 := by
                      rw [hsqrt2sq]
                _ = (Real.sqrt 2 * K * (FB + FA * FO)) ^ 2 := by ring
    calc
      Real.sqrt (2 * K ^ 2 * (B2 + A2 * O2))
          ≤ Real.sqrt ((Real.sqrt 2 * K * (FB + FA * FO)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * K * (FB + FA * FO) :=
            Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK0) hX0)
  have hop_le : opNorm2C E ≤ Real.sqrt 2 * K * (FB + FA * FO) := by
    exact (opNorm2C_le_frobenius E).trans ((Real.sqrt_le_sqrt hfrob).trans hsqrt_total)
  have hprod_bound : FB + FA * FO ≤
      (s : ℝ) * opNorm2C B + ((s : ℝ) * opNorm2C A) * ((s : ℝ) * opNorm2C Ω) := by
    have hA0 : 0 ≤ (s : ℝ) * opNorm2C A :=
      mul_nonneg (Nat.cast_nonneg s) (opNorm2C_nonneg A)
    have hmul : FA * FO ≤ ((s : ℝ) * opNorm2C A) * ((s : ℝ) * opNorm2C Ω) :=
      mul_le_mul hFA hFO (Real.sqrt_nonneg _) hA0
    exact add_le_add hFB hmul
  calc
    opNorm2C E ≤ Real.sqrt 2 * K * (FB + FA * FO) := hop_le
    _ ≤ Real.sqrt 2 * K * ((s : ℝ) * opNorm2C B +
          ((s : ℝ) * opNorm2C A) * ((s : ℝ) * opNorm2C Ω)) :=
          mul_le_mul_of_nonneg_left hprod_bound
            (mul_nonneg (Real.sqrt_nonneg _) hK0)
    _ ≤ (c1 s / 2) * u * ((opNorm2C A + opNorm2C B) * (opNorm2C Ω + 1)) :=
          flMatMulAdd_final_alg hu (opNorm2C_nonneg A) (opNorm2C_nonneg B)
            (opNorm2C_nonneg Ω)

lemma scalar_float_matMulAdd_opNorm_err {s : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hsu : ((s : ℝ) + 2) * u ≤ 1 / 2)
    (fl_add fl_mul : ℂ → ℂ → ℂ)
    (hadd : ∀ a b, ‖fl_add a b - (a + b)‖ ≤ u * ‖a + b‖)
    (hmul : ∀ a b, ‖fl_mul a b - a * b‖ ≤ u * ‖a * b‖)
    (Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (Ω₀ : Matrix (Fin s) (Fin s) ℂ) :
    opNorm2C (flMatMulAdd fl_add fl_mul (realToComplex Γ.toBlocks₁₁) Ω₀
        (realToComplex Γ.toBlocks₁₂) -
      (realToComplex Γ.toBlocks₁₁ * Ω₀ + realToComplex Γ.toBlocks₁₂)) ≤
      c1 s * u * opNorm2R Γ * (opNorm2C Ω₀ + 1) := by
  have hgen := flMatMulAdd_opNorm_err_general hu hsu fl_add fl_mul hadd hmul
    (realToComplex Γ.toBlocks₁₁) Ω₀ (realToComplex Γ.toBlocks₁₂)
  have hblocks := opNorm2_fromBlocks_le Γ.toBlocks₁₁ Γ.toBlocks₁₂
    Γ.toBlocks₂₁ Γ.toBlocks₂₂
  have hfrom : fromBlocks Γ.toBlocks₁₁ Γ.toBlocks₁₂ Γ.toBlocks₂₁ Γ.toBlocks₂₂ = Γ :=
    Matrix.fromBlocks_toBlocks Γ
  have hA : opNorm2C (realToComplex Γ.toBlocks₁₁) ≤ opNorm2R Γ := by
    rw [opNorm2_realToComplex]
    simpa [hfrom] using hblocks.1
  have hB : opNorm2C (realToComplex Γ.toBlocks₁₂) ≤ opNorm2R Γ := by
    rw [opNorm2_realToComplex]
    simpa [hfrom] using hblocks.2.1
  have hsumAB : opNorm2C (realToComplex Γ.toBlocks₁₁) +
      opNorm2C (realToComplex Γ.toBlocks₁₂) ≤ 2 * opNorm2R Γ := by
    linarith
  have hO1 : 0 ≤ opNorm2C Ω₀ + 1 := by
    have := opNorm2C_nonneg Ω₀; linarith
  have hG0 : 0 ≤ opNorm2R Γ := opNorm2R_nonneg Γ
  calc
    opNorm2C (flMatMulAdd fl_add fl_mul (realToComplex Γ.toBlocks₁₁) Ω₀
        (realToComplex Γ.toBlocks₁₂) -
      (realToComplex Γ.toBlocks₁₁ * Ω₀ + realToComplex Γ.toBlocks₁₂))
        ≤ (c1 s / 2) * u * ((opNorm2C (realToComplex Γ.toBlocks₁₁) +
            opNorm2C (realToComplex Γ.toBlocks₁₂)) * (opNorm2C Ω₀ + 1)) := hgen
    _ ≤ (c1 s / 2) * u * ((2 * opNorm2R Γ) * (opNorm2C Ω₀ + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by have := c1_nonneg s; linarith) hu)
          exact mul_le_mul_of_nonneg_right hsumAB hO1
    _ = c1 s * u * opNorm2R Γ * (opNorm2C Ω₀ + 1) := by ring

lemma opNorm2C_I_smul_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNorm2C (Complex.I • A) ≤ opNorm2C A := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℂ) A).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound _ (opNorm2C_nonneg A) ?_
  intro x
  change ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (Complex.I • A)) x‖ ≤ opNorm2C A * ‖x‖
  have hvec : (Matrix.toEuclideanLin (𝕜 := ℂ) (Complex.I • A)) x =
      Complex.I • (Matrix.toEuclideanLin (𝕜 := ℂ) A) x := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hvec, norm_smul, Complex.norm_I, one_mul]
  exact ContinuousLinearMap.le_opNorm T x

lemma opNorm2R_diagonal_le {s : ℕ} (d : Fin s → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i, |d i| ≤ M) :
    opNorm2R (diagonal d) ≤ Real.sqrt (s : ℝ) * M := by
  have hfri := (opNorm2_le_frobenius (diagonal d)).1
  have hsum : ∑ i : Fin s, ∑ j : Fin s, ‖diagonal d i j‖ ^ 2 ≤ (s : ℝ) * M ^ 2 := by
    have hdiag : ∀ i : Fin s, ∑ j : Fin s, ‖diagonal d i j‖ ^ 2 = ‖d i‖ ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Matrix.diagonal_apply_ne' d hji]
        simp
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    calc
      ∑ i : Fin s, ∑ j : Fin s, ‖diagonal d i j‖ ^ 2
          = ∑ i : Fin s, ‖d i‖ ^ 2 := by
            exact Finset.sum_congr rfl fun i _ => hdiag i
      _ ≤ ∑ i : Fin s, M ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := hd i
            simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg (d i)) hi 2
      _ = (s : ℝ) * M ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]
  calc
    opNorm2R (diagonal d) ≤ Real.sqrt (∑ i, ∑ j, ‖diagonal d i j‖ ^ 2) := hfri
    _ ≤ Real.sqrt ((s : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (s : ℝ) * M := by
          have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          have hsq : (s : ℝ) * M ^ 2 = (Real.sqrt (s : ℝ) * M) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hs]
          rw [hsq]
          exact Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hM)

lemma opNorm2C_omega0_le_of_bounds {s : ℕ}
    (Ω₀ : Matrix (Fin s) (Fin s) ℂ)
    (L₀ : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℝ) (m_y M_y : ℝ)
    (hY : matIm Ω₀ = L₀ᵀ * diagonal d * L₀)
    (hXb : ∀ i j, |(matRe Ω₀) i j| ≤ 1 / 2)
    (hLb : ∀ i j, |L₀ i j| ≤ 1 / 2)
    (hdpos : ∀ i, 0 < d i)
    (_hdlo : ∀ i, (2 : ℝ) ^ (-m_y) ≤ d i)
    (hdhi : ∀ i, d i ≤ (2 : ℝ) ^ M_y) :
    opNorm2C Ω₀ ≤ (s : ℝ) / 2 +
      ((s : ℝ) ^ 2 * Real.sqrt (s : ℝ) / 4) * (2 : ℝ) ^ M_y := by
  let X := matRe Ω₀
  let Y := matIm Ω₀
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hXbound : opNorm2R X ≤ (s : ℝ) / 2 := by
    have h1 := (opNorm2_le_frobenius X).1
    have hsum : ∑ i : Fin s, ∑ j : Fin s, ‖X i j‖ ^ 2 ≤ (s : ℝ) ^ 2 * (1 / 2) ^ 2 := by
      calc
        ∑ i : Fin s, ∑ j : Fin s, ‖X i j‖ ^ 2
            ≤ ∑ i : Fin s, ∑ j : Fin s, (1 / 2 : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have h := hXb i j
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = (s : ℝ) ^ 2 * (1 / 2) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ]
              ring
    calc
      opNorm2R X ≤ Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2) := h1
      _ ≤ Real.sqrt ((s : ℝ) ^ 2 * (1 / 2) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = (s : ℝ) / 2 := by
            rw [show (s : ℝ) ^ 2 * (1 / 2) ^ 2 = ((s : ℝ) / 2) ^ 2 by ring]
            exact Real.sqrt_sq (by positivity)
  have hLbound : opNorm2R L₀ ≤ (s : ℝ) / 2 := by
    have h1 := (opNorm2_le_frobenius L₀).1
    have hsum : ∑ i : Fin s, ∑ j : Fin s, ‖L₀ i j‖ ^ 2 ≤ (s : ℝ) ^ 2 * (1 / 2) ^ 2 := by
      calc
        ∑ i : Fin s, ∑ j : Fin s, ‖L₀ i j‖ ^ 2
            ≤ ∑ i : Fin s, ∑ j : Fin s, (1 / 2 : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have h := hLb i j
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = (s : ℝ) ^ 2 * (1 / 2) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ]
              ring
    calc
      opNorm2R L₀ ≤ Real.sqrt (∑ i, ∑ j, ‖L₀ i j‖ ^ 2) := h1
      _ ≤ Real.sqrt ((s : ℝ) ^ 2 * (1 / 2) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = (s : ℝ) / 2 := by
            rw [show (s : ℝ) ^ 2 * (1 / 2) ^ 2 = ((s : ℝ) / 2) ^ 2 by ring]
            exact Real.sqrt_sq (by positivity)
  have hMpos : 0 ≤ (2 : ℝ) ^ M_y := Real.rpow_nonneg (by norm_num) _
  have hDbound : opNorm2R (diagonal d) ≤ Real.sqrt (s : ℝ) * (2 : ℝ) ^ M_y :=
    opNorm2R_diagonal_le d hMpos (fun i => by
      rw [abs_of_pos (hdpos i)]
      exact hdhi i)
  have hLtr : opNorm2R L₀ᵀ = opNorm2R L₀ := opNorm2R_transpose L₀
  have hYbound : opNorm2R Y ≤ ((s : ℝ) / 2) *
      (Real.sqrt (s : ℝ) * (2 : ℝ) ^ M_y) * ((s : ℝ) / 2) := by
    rw [show Y = L₀ᵀ * diagonal d * L₀ from hY]
    calc
      opNorm2R (L₀ᵀ * diagonal d * L₀)
          ≤ opNorm2R (L₀ᵀ * diagonal d) * opNorm2R L₀ := opNorm2R_mul_le _ _
      _ ≤ (opNorm2R L₀ᵀ * opNorm2R (diagonal d)) * opNorm2R L₀ := by
            exact mul_le_mul_of_nonneg_right (opNorm2R_mul_le _ _) (opNorm2R_nonneg _)
      _ ≤ ((s : ℝ) / 2 * (Real.sqrt (s : ℝ) * (2 : ℝ) ^ M_y)) * ((s : ℝ) / 2) := by
            rw [hLtr]
            exact mul_le_mul (mul_le_mul hLbound hDbound
              (opNorm2R_nonneg (diagonal d)) (by positivity)) hLbound
              (opNorm2R_nonneg L₀) (by positivity)
  have hΩdecomp : Ω₀ = realToComplex X + Complex.I • realToComplex Y :=
    mat_eq_re_add_I_im Ω₀
  have hΩnorm : opNorm2C Ω₀ ≤ opNorm2C (realToComplex X) +
      opNorm2C (Complex.I • realToComplex Y) := by
    rw [hΩdecomp]
    exact opNorm2C_add_le _ _
  have hIsmul : opNorm2C (Complex.I • realToComplex Y) ≤ opNorm2C (realToComplex Y) :=
    opNorm2C_I_smul_le (realToComplex Y)
  rw [opNorm2_realToComplex] at hIsmul
  calc
    opNorm2C Ω₀ ≤ opNorm2R X + opNorm2R Y := by
          calc
            opNorm2C Ω₀ ≤ opNorm2C (realToComplex X) +
                opNorm2C (Complex.I • realToComplex Y) := hΩnorm
            _ ≤ opNorm2R X + opNorm2R Y := by
                  rw [← opNorm2_realToComplex X]
                  exact add_le_add le_rfl hIsmul
    _ ≤ (s : ℝ) / 2 +
          ((s : ℝ) / 2 * (Real.sqrt (s : ℝ) * (2 : ℝ) ^ M_y)) * ((s : ℝ) / 2) :=
        add_le_add hXbound hYbound
    _ = (s : ℝ) / 2 + ((s : ℝ) ^ 2 * Real.sqrt (s : ℝ) / 4) * (2 : ℝ) ^ M_y := by ring

lemma mobius_backward_matrix_identity {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ}
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ}
    {N_hat M_hat Omega_hat E_N E_M E_div : Matrix (Fin s) (Fin s) ℂ}
    (hMdet : IsUnit (siegelM Γ Ω₀).det)
    (hN : N_hat = siegelN Γ Ω₀ + E_N)
    (hM : M_hat = siegelM Γ Ω₀ + E_M)
    (hdiv : Omega_hat = N_hat * M_hat⁻¹ + E_div)
    (hMhat : IsUnit M_hat.det) :
    Omega_hat - siegelAction Γ Ω₀ =
      (E_N - siegelAction Γ Ω₀ * E_M) * M_hat⁻¹ + E_div := by
  let M := siegelM Γ Ω₀
  let N := siegelN Γ Ω₀
  let Ω := siegelAction Γ Ω₀
  have hΩM : Ω * M = N := by
    have hMinvMul : (siegelM Γ Ω₀)⁻¹ * siegelM Γ Ω₀ = 1 :=
      Matrix.nonsing_inv_mul (siegelM Γ Ω₀) hMdet
    change siegelAction Γ Ω₀ * siegelM Γ Ω₀ = siegelN Γ Ω₀
    rw [siegelAction, Matrix.mul_assoc, hMinvMul, Matrix.mul_one]
  have hidentity : N_hat * M_hat⁻¹ - Ω = (E_N - Ω * E_M) * M_hat⁻¹ := by
    have haux : (N + Ω * E_M) * M_hat⁻¹ = Ω := by
      have hMhat_eq : M_hat = M + E_M := by
        dsimp only [M]
        exact hM
      have hsum : N + Ω * E_M = Ω * M_hat := by
        rw [hMhat_eq, Matrix.mul_add, hΩM]
      rw [hsum, Matrix.mul_assoc, Matrix.mul_nonsing_inv M_hat hMhat, Matrix.mul_one]
    have hsplit : N * M_hat⁻¹ + Ω * E_M * M_hat⁻¹ = Ω := by
      rw [← Matrix.add_mul]
      exact haux
    have hsub : N * M_hat⁻¹ - Ω = -(Ω * E_M * M_hat⁻¹) := by
      calc
        N * M_hat⁻¹ - Ω
            = N * M_hat⁻¹ - (N * M_hat⁻¹ + Ω * E_M * M_hat⁻¹) := by
                rw [hsplit]
        _ = -(Ω * E_M * M_hat⁻¹) := by
                rw [sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    have hN_hat : N_hat = N + E_N := by
      dsimp only [N]
      exact hN
    rw [hN_hat, Matrix.add_mul]
    calc
      N * M_hat⁻¹ + E_N * M_hat⁻¹ - Ω
          = E_N * M_hat⁻¹ + (N * M_hat⁻¹ - Ω) := by
            rw [add_comm (N * M_hat⁻¹) (E_N * M_hat⁻¹), add_sub_assoc]
      _ = E_N * M_hat⁻¹ - Ω * E_M * M_hat⁻¹ := by
            rw [hsub, sub_eq_add_neg]
      _ = (E_N - Ω * E_M) * M_hat⁻¹ :=
            (Matrix.sub_mul E_N (Ω * E_M) M_hat⁻¹).symm
  have hEq : Omega_hat - Ω = (E_N - Ω * E_M) * M_hat⁻¹ + E_div := by
    rw [hdiv]
    calc
      N_hat * M_hat⁻¹ + E_div - Ω
          = (N_hat * M_hat⁻¹ - Ω) + E_div := by
            rw [add_comm (N_hat * M_hat⁻¹) E_div, add_sub_assoc,
              add_comm E_div (N_hat * M_hat⁻¹ - Ω)]
      _ = (E_N - Ω * E_M) * M_hat⁻¹ + E_div := by rw [hidentity]
  exact hEq

lemma opNorm2C_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNorm2C (A - B) ≤ opNorm2C A + opNorm2C B := by
  rw [opNorm2C_eq_norm, opNorm2C_eq_norm, opNorm2C_eq_norm]
  exact norm_sub_le _ _

lemma opNorm2C_sub_le_add_mul {s : ℕ} (A B C : Matrix (Fin s) (Fin s) ℂ) :
    opNorm2C (A - B * C) ≤ opNorm2C A + opNorm2C B * opNorm2C C :=
  (opNorm2C_sub_le A (B * C)).trans (add_le_add le_rfl (opNorm2C_mul_le B C))

lemma opNorm2C_mul_le_of_le {s : ℕ} {A M : Matrix (Fin s) (Fin s) ℂ} {c : ℝ}
    (hA : opNorm2C A ≤ c) :
    opNorm2C (A * M) ≤ c * opNorm2C M :=
  (opNorm2C_mul_le A M).trans (mul_le_mul_of_nonneg_right hA (opNorm2C_nonneg M))

lemma opNorm2C_sub_mul_le {s : ℕ}
    (E_N E_M Ω M_hat : Matrix (Fin s) (Fin s) ℂ) :
    opNorm2C ((E_N - Ω * E_M) * M_hat⁻¹) ≤
      (opNorm2C E_N + opNorm2C Ω * opNorm2C E_M) * opNorm2C M_hat⁻¹ := by
  let X := E_N - Ω * E_M
  have h : opNorm2C X ≤ opNorm2C E_N + opNorm2C Ω * opNorm2C E_M :=
    opNorm2C_sub_le_add_mul E_N Ω E_M
  exact opNorm2C_mul_le_of_le (A := X) (M := M_hat⁻¹)
    (c := opNorm2C E_N + opNorm2C Ω * opNorm2C E_M) h

lemma real_backward_combine {a b c d e m : ℝ} (hd : d ≤ 2 * m)
    (habc : 0 ≤ a + b * c) :
    (a + b * c) * d + e ≤ 2 * m * (a + b * c) + e := by
  have := mul_le_mul_of_nonneg_left hd habc
  linarith

lemma opNorm2C_backward_norm {s : ℕ}
    {M M_hat E_N E_M E_div Ω : Matrix (Fin s) (Fin s) ℂ}
    (hMinv : opNorm2C M_hat⁻¹ ≤ 2 * opNorm2C M⁻¹) :
    opNorm2C ((E_N - Ω * E_M) * M_hat⁻¹ + E_div) ≤
      2 * opNorm2C M⁻¹ *
        (opNorm2C E_N + opNorm2C Ω * opNorm2C E_M) + opNorm2C E_div := by
  have hsum := opNorm2C_add_le ((E_N - Ω * E_M) * M_hat⁻¹) E_div
  have hX := opNorm2C_sub_mul_le E_N E_M Ω M_hat
  have h1 : opNorm2C ((E_N - Ω * E_M) * M_hat⁻¹ + E_div) ≤
      (opNorm2C E_N + opNorm2C Ω * opNorm2C E_M) * opNorm2C M_hat⁻¹ +
        opNorm2C E_div :=
    hsum.trans (add_le_add_left hX (opNorm2C E_div))
  have habc : 0 ≤ opNorm2C E_N + opNorm2C Ω * opNorm2C E_M :=
    add_nonneg (opNorm2C_nonneg E_N) (mul_nonneg (opNorm2C_nonneg Ω) (opNorm2C_nonneg E_M))
  exact h1.trans (real_backward_combine hMinv habc)

lemma mobius_backward_error_bound {s : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    {N_hat M_hat Omega_hat E_N E_M E_div : Matrix (Fin s) (Fin s) ℂ}
    (hN : N_hat = siegelN Γ Ω₀ + E_N)
    (hM : M_hat = siegelM Γ Ω₀ + E_M)
    (hdiv : Omega_hat = N_hat * M_hat⁻¹ + E_div)
    (_hsmall : opNorm2C (siegelM Γ Ω₀)⁻¹ * opNorm2C E_M ≤ 1 / 2)
    (hMhat : IsUnit M_hat.det)
    (hMinv : opNorm2C M_hat⁻¹ ≤ 2 * opNorm2C (siegelM Γ Ω₀)⁻¹) :
    opNorm2C (Omega_hat - siegelAction Γ Ω₀) ≤
        2 * opNorm2C (siegelM Γ Ω₀)⁻¹ *
          (opNorm2C E_N + opNorm2C (siegelAction Γ Ω₀) * opNorm2C E_M) +
        opNorm2C E_div ∧
      opNorm2R (matIm Omega_hat - matIm (siegelAction Γ Ω₀)) ≤
        opNorm2C (Omega_hat - siegelAction Γ Ω₀) := by
  have hMdet : IsUnit (siegelM Γ Ω₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siegelM hΓ hΩ₀)
  have hEq := mobius_backward_matrix_identity
    (Γ := Γ) (Ω₀ := Ω₀) (N_hat := N_hat) (M_hat := M_hat)
    (Omega_hat := Omega_hat) (E_N := E_N) (E_M := E_M) (E_div := E_div)
    hMdet hN hM hdiv hMhat
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact opNorm2C_backward_norm (M := siegelM Γ Ω₀) (Ω := siegelAction Γ Ω₀)
      (M_hat := M_hat) (E_N := E_N) (E_M := E_M) (E_div := E_div) hMinv
  · rw [← matIm_sub]
    exact opNorm2R_im_le (Omega_hat - siegelAction Γ Ω₀)

noncomputable def C0 (s : ℕ) : ℝ := Real.logb 2 (256 * c1 s)
noncomputable def C0_solve (s : ℕ) : ℝ := C0 s + 1

lemma floatU_eq_rpow (P : ℕ) : floatU P = (2 : ℝ) ^ (-(P : ℝ)) := by
  unfold floatU
  rw [← Real.rpow_intCast (2 : ℝ) (-(P : ℤ))]
  norm_num

lemma rpow_neg_mul_le_one {P : ℕ} {K : ℝ} (hK : 0 < K)
    (hP : Real.logb 2 K ≤ (P : ℝ)) :
    K * floatU P ≤ 1 := by
  rw [floatU_eq_rpow]
  have hKle : K ≤ (2 : ℝ) ^ (P : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hK).mp hP
  have hpow0 : 0 ≤ (2 : ℝ) ^ (-(P : ℝ)) :=
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hmul := mul_le_mul_of_nonneg_right hKle hpow0
  calc
    K * (2 : ℝ) ^ (-(P : ℝ)) ≤ (2 : ℝ) ^ (P : ℝ) * (2 : ℝ) ^ (-(P : ℝ)) := hmul
    _ = (2 : ℝ) ^ ((P : ℝ) + -(P : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ = (2 : ℝ) ^ (0 : ℝ) := by
      congr 1
      ring
    _ = 1 := Real.rpow_zero 2

lemma logb_prod6_eq {a b c d e f : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    Real.logb 2 (a * b * c * d * e * f) =
      Real.logb 2 a + Real.logb 2 b + Real.logb 2 c + Real.logb 2 d +
        Real.logb 2 e + Real.logb 2 f := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have habc : a * b * c ≠ 0 := mul_ne_zero hab hc
  have habcd : a * b * c * d ≠ 0 := mul_ne_zero habc hd
  have habcde : a * b * c * d * e ≠ 0 := mul_ne_zero habcd he
  rw [Real.logb_mul habcde hf, Real.logb_mul habcd he,
    Real.logb_mul habc hd, Real.logb_mul hab hc, Real.logb_mul ha hb]

lemma max_one_add_one_le (x : ℝ) : x + 1 ≤ 2 * max 1 x := by
  by_cases hx : x ≤ 1
  · rw [max_eq_left hx]; linarith
  · have hx1 : 1 < x := not_le.mp hx
    rw [max_eq_right (le_of_lt hx1)]
    linarith

lemma inv_max_one_inv_le {x : ℝ} (hx : 0 < x) : (max 1 x⁻¹)⁻¹ ≤ x := by
  by_cases hx1 : 1 ≤ x
  · have hin : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    rw [max_eq_left hin]; simpa using hx1
  · have hxlt : x ≤ 1 := le_of_lt (not_le.mp hx1)
    have hge : 1 ≤ x⁻¹ := by
      rw [le_inv_comm₀ zero_lt_one hx]
      simpa using hxlt
    rw [max_eq_right hge]
    exact le_of_eq (inv_inv x)

lemma C0_solve_eq (s : ℕ) : C0_solve s = Real.logb 2 (512 * c1 s) := by
  unfold C0_solve C0
  have hc : (256 * c1 s) ≠ 0 := (mul_pos (by norm_num) (c1_pos s)).ne'
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hsplit : Real.logb 2 (512 * c1 s) = Real.logb 2 (256 * c1 s) + Real.logb 2 2 := by
    rw [show (512 : ℝ) * c1 s = (256 * c1 s) * 2 by ring]
    exact Real.logb_mul hc h2
  have h22 : Real.logb 2 (2 : ℝ) = 1 := by
    rw [Real.logb]
    have hlog : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    field_simp
  rw [hsplit, h22]

lemma opNorm2C_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    opNorm2C (0 : Matrix m n ℂ) = 0 := by
  rw [opNorm2C_eq_norm, norm_zero]

lemma mobius_combine_step {c u γ o o0 mi : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hγ : 0 ≤ γ)
    (ho : 0 ≤ o) (hmi : 0 ≤ mi) :
    2 * mi * (c * u * γ * (o0 + 1) + o * (c * u * γ * (o0 + 1))) ≤
      8 * c * mi * u * γ * max 1 o0 * max 1 o := by
  have h1 : o0 + 1 ≤ 2 * max 1 o0 := max_one_add_one_le o0
  have h2 : o + 1 ≤ 2 * max 1 o := max_one_add_one_le o
  have hm1 : 0 ≤ max 1 o0 := le_trans zero_le_one (le_max_left _ _)
  have hm2 : 0 ≤ max 1 o := le_trans zero_le_one (le_max_left _ _)
  have hstep : (o0 + 1) * (o + 1) ≤ (2 * max 1 o0) * (2 * max 1 o) := by
    exact mul_le_mul h1 h2 (add_nonneg ho zero_le_one)
      (mul_nonneg (by norm_num) hm1)
  have hleft : 2 * mi * (c * u * γ * (o0 + 1) + o * (c * u * γ * (o0 + 1))) =
      (2 * mi * (c * u * γ)) * ((o0 + 1) * (o + 1)) := by ring
  rw [hleft]
  calc
    (2 * mi * (c * u * γ)) * ((o0 + 1) * (o + 1))
        ≤ (2 * mi * (c * u * γ)) * ((2 * max 1 o0) * (2 * max 1 o)) :=
          mul_le_mul_of_nonneg_left hstep
            (mul_nonneg (mul_nonneg (by norm_num) hmi)
              (mul_nonneg (mul_nonneg hc hu) hγ))
    _ = 8 * c * mi * u * γ * max 1 o0 * max 1 o := by ring

lemma mobius_log_bound {s P : ℕ} {u γ o0 o mi lam : ℝ}
    (hu : u = floatU P) (hmi0 : 0 ≤ mi) (hlam0 : 0 < lam)
    (hP : (P : ℝ) ≥
      Real.logb 2 (max 1 γ) +
      Real.logb 2 (max 1 o0) +
      Real.logb 2 (max 1 o) +
      Real.logb 2 (max 1 mi) +
      Real.logb 2 (max 1 lam⁻¹) +
      C0 s) :
    8 * c1 s * mi * u * γ * max 1 o0 * max 1 o ≤ (1 / 4) * lam := by
  let G := max 1 γ
  let Mo0 := max 1 o0
  let Mo := max 1 o
  let Mmi := max 1 mi
  let ML := max 1 lam⁻¹
  have hG0 : 0 < G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMo00 : 0 < Mo0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMo0' : 0 < Mo := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMmi0 : 0 < Mmi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hML0 : 0 < ML := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC0pos : 0 < 256 * c1 s := mul_pos (by norm_num) (c1_pos s)
  have hK0 : 0 < G * Mo0 * Mo * Mmi * ML * (256 * c1 s) := by positivity
  have hlog : Real.logb 2 (G * Mo0 * Mo * Mmi * ML * (256 * c1 s)) =
      Real.logb 2 G + Real.logb 2 Mo0 + Real.logb 2 Mo +
        Real.logb 2 Mmi + Real.logb 2 ML + C0 s := by
    rw [logb_prod6_eq hG0.ne' hMo00.ne' hMo0'.ne' hMmi0.ne' hML0.ne' hC0pos.ne']
    rfl
  have hP' : Real.logb 2 (G * Mo0 * Mo * Mmi * ML * (256 * c1 s)) ≤ (P : ℝ) := by
    rw [hlog]
    simpa [G, Mo0, Mo, Mmi, ML, C0] using hP
  have hKu := rpow_neg_mul_le_one hK0 hP'
  have hKu' : G * Mo0 * Mo * Mmi * ML * (256 * c1 s) * u ≤ 1 := by
    rw [hu]
    exact hKu
  have hu0 : 0 ≤ u := by
    rw [hu, floatU_eq_rpow]
    exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hEq : 8 * c1 s * mi * u * G * Mo0 * Mo =
      (G * Mo0 * Mo * Mmi * ML * (256 * c1 s) * u) *
          (mi / (Mmi * ML * 32)) := by
    field_simp [hMmi0.ne', hML0.ne']
    ring
  have hfrac : mi / (Mmi * ML * 32) ≤ 1 / (ML * 32) := by
    have hmile : mi ≤ Mmi := le_max_right _ _
    have hden : 0 < Mmi * ML * 32 := by positivity
    have hden2 : 0 < ML * 32 := by positivity
    rw [div_le_div_iff₀ hden hden2]
    nlinarith [mul_le_mul_of_nonneg_left hmile (by positivity : 0 ≤ ML * 32),
      mul_nonneg (sub_nonneg.mpr hmile) (by positivity : 0 ≤ Mmi * (ML * 32))]
  have hKu0 : 0 ≤ G * Mo0 * Mo * Mmi * ML * (256 * c1 s) * u :=
    mul_nonneg (by positivity) hu0
  have hprod_le : 8 * c1 s * mi * u * G * Mo0 * Mo ≤ 1 / (ML * 32) := by
    rw [hEq]
    calc
      (G * Mo0 * Mo * Mmi * ML * (256 * c1 s) * u) *
            (mi / (Mmi * ML * 32))
          ≤ (G * Mo0 * Mo * Mmi * ML * (256 * c1 s) * u) *
              (1 / (ML * 32)) :=
        mul_le_mul_of_nonneg_left hfrac hKu0
      _ ≤ 1 * (1 / (ML * 32)) :=
        mul_le_mul_of_nonneg_right hKu' (by positivity)
      _ = 1 / (ML * 32) := one_mul _
  have hinvML : ML⁻¹ ≤ lam := inv_max_one_inv_le hlam0
  have h32 : 1 / (ML * 32) ≤ lam / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hinvML (by norm_num : (0:ℝ) ≤ 1 / 32)
    have heq : 1 / (ML * 32) = ML⁻¹ * (1 / 32) := by
      field_simp [hML0.ne']
    rw [heq]
    nlinarith
  have hmono : 8 * c1 s * mi * u * γ * Mo0 * Mo ≤
      8 * c1 s * mi * u * G * Mo0 * Mo := by
    have hMo00 : 0 ≤ Mo0 := le_of_lt hMo00
    have hMo0' : 0 ≤ Mo := le_of_lt hMo0'
    have hnonneg : 0 ≤ 8 * c1 s * mi * u * Mo0 * Mo := by
      have hc1 : 0 ≤ c1 s := c1_nonneg s
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (by norm_num) hc1) hmi0) hu0) hMo00) hMo0'
    have h := mul_le_mul_of_nonneg_left (le_max_right 1 γ : γ ≤ G) hnonneg
    calc
      8 * c1 s * mi * u * γ * Mo0 * Mo
          = (8 * c1 s * mi * u * Mo0 * Mo) * γ := by ring
      _ ≤ (8 * c1 s * mi * u * Mo0 * Mo) * G := h
      _ = 8 * c1 s * mi * u * G * Mo0 * Mo := by ring
  calc
    8 * c1 s * mi * u * γ * max 1 o0 * max 1 o
        = 8 * c1 s * mi * u * γ * Mo0 * Mo := rfl
    _ ≤ 8 * c1 s * mi * u * G * Mo0 * Mo := hmono
    _ ≤ 1 / (ML * 32) := hprod_le
    _ ≤ lam / 4 := h32
    _ = (1 / 4) * lam := by ring

lemma mobius_precision_sufficient {s : ℕ} [NeZero s] {P : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (hΩ : IsSiegelUpperHalf (siegelAction Γ Ω₀))
    {E : MobiusFloatEval s P}
    (hN_err : opNorm2C (E.N_hat - siegelN Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hM_err : opNorm2C (E.M_hat - siegelM Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hMhat : IsUnit E.M_hat.det)
    (hMinv : opNorm2C E.M_hat⁻¹ ≤ 2 * opNorm2C (siegelM Γ Ω₀)⁻¹)
    (hsmall : opNorm2C (siegelM Γ Ω₀)⁻¹ * opNorm2C (E.M_hat - siegelM Γ Ω₀) ≤ 1 / 2)
    (hOmega : E.Omega_hat = E.N_hat * E.M_hat⁻¹)
    (hP : (P : ℝ) ≥
      Real.logb 2 (max 1 (opNorm2R Γ)) +
      Real.logb 2 (max 1 (opNorm2C Ω₀)) +
      Real.logb 2 (max 1 (opNorm2C (siegelAction Γ Ω₀))) +
      Real.logb 2 (max 1 (opNorm2C (siegelM Γ Ω₀)⁻¹)) +
      Real.logb 2 (max 1 (eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian)⁻¹) +
      C0 s) :
    opNorm2R (matIm E.Omega_hat - matIm (siegelAction Γ Ω₀)) ≤
      (1 / 4) * eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian := by
  let Ω := siegelAction Γ Ω₀
  let M := siegelM Γ Ω₀
  let γ := opNorm2R Γ
  let o0 := opNorm2C Ω₀
  let o := opNorm2C Ω
  let mi := opNorm2C M⁻¹
  let lam := eigMinSym (A := matIm Ω) hΩ.2.isHermitian
  have hlampos : 0 < lam := eigMinSym_pos hΩ.2
  have hbackfull := mobius_backward_error_bound hΓ hΩ₀
    (N_hat := E.N_hat) (M_hat := E.M_hat) (Omega_hat := E.Omega_hat)
    (E_N := E.N_hat - siegelN Γ Ω₀) (E_M := E.M_hat - siegelM Γ Ω₀)
    (E_div := 0) (by rw [add_sub_cancel]) (by rw [add_sub_cancel])
    (by simpa using hOmega) hsmall hMhat hMinv
  have hback : opNorm2C (E.Omega_hat - Ω) ≤
      2 * mi * (opNorm2C (E.N_hat - siegelN Γ Ω₀) +
        o * opNorm2C (E.M_hat - siegelM Γ Ω₀)) := by
    simpa [Ω, mi, o, opNorm2C_zero] using hbackfull.1
  have hmi0 : 0 ≤ mi := opNorm2C_nonneg M⁻¹
  have ho0 : 0 ≤ o := opNorm2C_nonneg Ω
  have hγ0 : 0 ≤ γ := opNorm2R_nonneg Γ
  have hu : E.u = floatU P := E.hu
  have hu0 : 0 ≤ E.u := by
    rw [hu, floatU_eq_rpow]
    exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hPmax : (P : ℝ) ≥
      Real.logb 2 (max 1 γ) +
      Real.logb 2 (max 1 o0) +
      Real.logb 2 (max 1 o) +
      Real.logb 2 (max 1 mi) +
      Real.logb 2 (max 1 lam⁻¹) +
      C0 s := by
    simpa [γ, o0, o, mi, lam, Ω] using hP
  calc
    opNorm2R (matIm E.Omega_hat - matIm Ω)
        ≤ opNorm2C (E.Omega_hat - Ω) := hbackfull.2
    _ ≤ 2 * mi * (opNorm2C (E.N_hat - siegelN Γ Ω₀) +
          o * opNorm2C (E.M_hat - siegelM Γ Ω₀)) := hback
    _ ≤ 2 * mi * (c1 s * E.u * γ * (o0 + 1) +
          o * (c1 s * E.u * γ * (o0 + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hmi0)
          exact add_le_add hN_err (mul_le_mul_of_nonneg_left hM_err ho0)
    _ ≤ 8 * c1 s * mi * E.u * γ * max 1 o0 * max 1 o :=
          mobius_combine_step (c1_nonneg s) hu0 hγ0 ho0 hmi0
    _ ≤ (1 / 4) * lam :=
          mobius_log_bound hu hmi0 hlampos hPmax

lemma opNorm2R_one (s : ℕ) [NeZero s] :
    opNorm2R (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) = 1 := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ)
    (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)).toContinuousLinearMap
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) ?_
    intro x
    have hx : T x = x := by
      apply WithLp.ofLp_injective 2
      funext i
      simp [T, Matrix.toEuclideanLin]
    rw [hx, one_mul]
  · have hpos : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
    let i : Fin s ⊕ Fin s := Sum.inl ⟨0, hpos⟩
    let x : EuclideanSpace ℝ (Fin s ⊕ Fin s) := EuclideanSpace.single i (1 : ℝ)
    have hT : T x = x := by
      apply WithLp.ofLp_injective 2
      funext k
      simp [T, x, Matrix.toEuclideanLin]
    have hx1 : ‖x‖ = 1 := by simp [x]
    have hle := ContinuousLinearMap.le_opNorm T x
    rw [hT, hx1, mul_one] at hle
    change 1 ≤ ‖T‖
    exact hle

lemma one_le_opNorm2R_of_isSymplectic {s : ℕ} [NeZero s]
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ) :
    1 ≤ opNorm2R Γ := by
  have hle : opNorm2R (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) ≤
      opNorm2R (sympInv Γ) * opNorm2R Γ := by
    rw [show (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) = sympInv Γ * Γ from
      (sympInv_mul hΓ).symm]
    exact opNorm2R_mul_le _ _
  have heq : opNorm2R (sympInv Γ) = opNorm2R Γ :=
    (opNorm2_symp_eq_inv hΓ).1.symm
  rw [opNorm2R_one s, heq] at hle
  have h0 : 0 ≤ opNorm2R Γ := opNorm2R_nonneg Γ
  nlinarith [hle, h0, sq_nonneg (opNorm2R Γ - 1)]

lemma mobius_precision_sufficient_ge_one {s : ℕ} [NeZero s] {P : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (hΩ : IsSiegelUpperHalf (siegelAction Γ Ω₀))
    {E : MobiusFloatEval s P}
    (hN_err : opNorm2C (E.N_hat - siegelN Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hM_err : opNorm2C (E.M_hat - siegelM Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hMhat : IsUnit E.M_hat.det)
    (hMinv : opNorm2C E.M_hat⁻¹ ≤ 2 * opNorm2C (siegelM Γ Ω₀)⁻¹)
    (hsmall : opNorm2C (siegelM Γ Ω₀)⁻¹ * opNorm2C (E.M_hat - siegelM Γ Ω₀) ≤ 1 / 2)
    (hOmega : E.Omega_hat = E.N_hat * E.M_hat⁻¹)
    (ho01 : 1 ≤ opNorm2C Ω₀)
    (ho1 : 1 ≤ opNorm2C (siegelAction Γ Ω₀))
    (hmi1 : 1 ≤ opNorm2C (siegelM Γ Ω₀)⁻¹)
    (hlam1 : eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian ≤ 1)
    (hP : (P : ℝ) ≥
      Real.logb 2 (opNorm2R Γ) +
      Real.logb 2 (opNorm2C Ω₀) +
      Real.logb 2 (opNorm2C (siegelAction Γ Ω₀)) +
      Real.logb 2 (opNorm2C (siegelM Γ Ω₀)⁻¹) +
      Real.logb 2 ((eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian)⁻¹) +
      C0 s) :
    opNorm2R (matIm E.Omega_hat - matIm (siegelAction Γ Ω₀)) ≤
      (1 / 4) * eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian := by
  let Ω := siegelAction Γ Ω₀
  let M := siegelM Γ Ω₀
  let γ := opNorm2R Γ
  let o0 := opNorm2C Ω₀
  let o := opNorm2C Ω
  let mi := opNorm2C M⁻¹
  let lam := eigMinSym (A := matIm Ω) hΩ.2.isHermitian
  have hlampos : 0 < lam := eigMinSym_pos hΩ.2
  have hlam0 : 0 < lam := hlampos
  have hbackfull := mobius_backward_error_bound hΓ hΩ₀
    (N_hat := E.N_hat) (M_hat := E.M_hat) (Omega_hat := E.Omega_hat)
    (E_N := E.N_hat - siegelN Γ Ω₀) (E_M := E.M_hat - siegelM Γ Ω₀)
    (E_div := 0) (by rw [add_sub_cancel]) (by rw [add_sub_cancel])
    (by simpa using hOmega) hsmall hMhat hMinv
  have hmax_γ : max 1 γ = γ := max_eq_right (one_le_opNorm2R_of_isSymplectic hΓ)
  have hmax_o0 : max 1 o0 = o0 := max_eq_right ho01
  have hmax_o : max 1 o = o := max_eq_right ho1
  have hmax_mi : max 1 mi = mi := max_eq_right hmi1
  have hmax_lam : max 1 lam⁻¹ = lam⁻¹ := max_eq_right (by
    rw [one_le_inv₀ hlampos]
    exact hlam1)
  have hPmax : (P : ℝ) ≥
      Real.logb 2 (max 1 (opNorm2R Γ)) +
      Real.logb 2 (max 1 (opNorm2C Ω₀)) +
      Real.logb 2 (max 1 (opNorm2C (siegelAction Γ Ω₀))) +
      Real.logb 2 (max 1 (opNorm2C (siegelM Γ Ω₀)⁻¹)) +
      Real.logb 2 (max 1 (eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian)⁻¹) +
      C0 s := by
    change (P : ℝ) ≥ Real.logb 2 (max 1 γ) + Real.logb 2 (max 1 o0) +
      Real.logb 2 (max 1 o) + Real.logb 2 (max 1 mi) +
      Real.logb 2 (max 1 lam⁻¹) + C0 s
    rw [hmax_γ, hmax_o0, hmax_o, hmax_mi, hmax_lam]
    simpa [γ, o0, o, mi, lam, Ω] using hP
  exact mobius_precision_sufficient hΓ hΩ₀ hΩ hN_err hM_err hMhat hMinv
    hsmall hOmega hPmax

lemma ge_add_of_ge_add_le {a b c d : ℝ} (h : a ≥ b + d) (hcd : c ≤ d) :
    a ≥ b + c := by
  linarith

lemma mobius_res_eq {s P : ℕ} {E : MobiusFloatEval s P}
    {DeltaM DeltaN : Matrix (Fin s) (Fin s) ℂ}
    (hres : E.Omega_hat * (E.M_hat + DeltaM) = E.N_hat + DeltaN)
    (hMhat2 : IsUnit (E.M_hat + DeltaM).det) :
    E.Omega_hat = (E.N_hat + DeltaN) * (E.M_hat + DeltaM)⁻¹ := by
  have h := congrArg (fun X => X * (E.M_hat + DeltaM)⁻¹) hres
  simp only [Matrix.mul_assoc] at h
  rw [Matrix.mul_nonsing_inv _ hMhat2, Matrix.mul_one] at h
  exact h

lemma mobius_solve_backward_stable {s : ℕ} [NeZero s] {P : ℕ}
    {Γ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ} (hΓ : IsSymplectic Γ)
    {Ω₀ : Matrix (Fin s) (Fin s) ℂ} (hΩ₀ : IsSiegelUpperHalf Ω₀)
    (hΩ : IsSiegelUpperHalf (siegelAction Γ Ω₀))
    {E : MobiusFloatEval s P}
    {DeltaM DeltaN : Matrix (Fin s) (Fin s) ℂ}
    (_hN_err : opNorm2C (E.N_hat - siegelN Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (_hM_err : opNorm2C (E.M_hat - siegelM Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (_hDeltaN : opNorm2C DeltaN ≤ c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (_hDeltaM : opNorm2C DeltaM ≤ c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hNtot : opNorm2C ((E.N_hat + DeltaN) - siegelN Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hMtot : opNorm2C ((E.M_hat + DeltaM) - siegelM Γ Ω₀) ≤
      c1 s * E.u * opNorm2R Γ * (opNorm2C Ω₀ + 1))
    (hres : E.Omega_hat * (E.M_hat + DeltaM) = E.N_hat + DeltaN)
    (hMhat2 : IsUnit (E.M_hat + DeltaM).det)
    (hMinv2 : opNorm2C (E.M_hat + DeltaM)⁻¹ ≤ 2 * opNorm2C (siegelM Γ Ω₀)⁻¹)
    (hsmall2 : opNorm2C (siegelM Γ Ω₀)⁻¹ * opNorm2C (E.M_hat + DeltaM - siegelM Γ Ω₀) ≤ 1 / 2)
    (hP : (P : ℝ) ≥
      Real.logb 2 (max 1 (opNorm2R Γ)) +
      Real.logb 2 (max 1 (opNorm2C Ω₀)) +
      Real.logb 2 (max 1 (opNorm2C (siegelAction Γ Ω₀))) +
      Real.logb 2 (max 1 (opNorm2C (siegelM Γ Ω₀)⁻¹)) +
      Real.logb 2 (max 1 (eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian)⁻¹) +
      C0_solve s) :
    opNorm2R (matIm E.Omega_hat - matIm (siegelAction Γ Ω₀)) ≤
      (1 / 4) * eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian := by
  have hC : C0 s ≤ C0_solve s := by
    unfold C0_solve
    exact le_add_of_nonneg_right zero_le_one
  have hP' : (P : ℝ) ≥
      Real.logb 2 (max 1 (opNorm2R Γ)) +
      Real.logb 2 (max 1 (opNorm2C Ω₀)) +
      Real.logb 2 (max 1 (opNorm2C (siegelAction Γ Ω₀))) +
      Real.logb 2 (max 1 (opNorm2C (siegelM Γ Ω₀)⁻¹)) +
      Real.logb 2 (max 1 (eigMinSym (A := matIm (siegelAction Γ Ω₀)) hΩ.2.isHermitian)⁻¹) +
      C0 s :=
    ge_add_of_ge_add_le hP hC
  let E2 : MobiusFloatEval s P :=
    { u := E.u
      hu := E.hu
      N_hat := E.N_hat + DeltaN
      M_hat := E.M_hat + DeltaM
      Omega_hat := E.Omega_hat }
  have hNtot2 : opNorm2C (E2.N_hat - siegelN Γ Ω₀) ≤
      c1 s * E2.u * opNorm2R Γ * (opNorm2C Ω₀ + 1) := by
    simpa [E2] using hNtot
  have hMtot2 : opNorm2C (E2.M_hat - siegelM Γ Ω₀) ≤
      c1 s * E2.u * opNorm2R Γ * (opNorm2C Ω₀ + 1) := by
    simpa [E2] using hMtot
  have hMhat2' : IsUnit E2.M_hat.det := by
    simpa [E2] using hMhat2
  have hMinv2' : opNorm2C E2.M_hat⁻¹ ≤ 2 * opNorm2C (siegelM Γ Ω₀)⁻¹ := by
    simpa [E2] using hMinv2
  have hsmall2' : opNorm2C (siegelM Γ Ω₀)⁻¹ *
      opNorm2C (E2.M_hat - siegelM Γ Ω₀) ≤ 1 / 2 := by
    simpa [E2] using hsmall2
  have hOmega2 : E2.Omega_hat = E2.N_hat * E2.M_hat⁻¹ := by
    simpa [E2] using mobius_res_eq hres hMhat2
  exact mobius_precision_sufficient (s := s) (P := P) (Γ := Γ) (Ω₀ := Ω₀) (E := E2)
    hΓ hΩ₀ hΩ hNtot2 hMtot2 hMhat2' hMinv2' hsmall2' hOmega2 hP'

end SiegelGeomP1
