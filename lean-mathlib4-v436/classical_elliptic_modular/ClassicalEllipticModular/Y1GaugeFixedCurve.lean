import ClassicalEllipticModular.ModularCurveY1General
import ClassicalEllipticModular.ModularCurveY1Cleanup
import ClassicalEllipticModular.Rank3EllipticNet

open scoped TensorProduct
open Polynomial Matrix
open ClassicalEllipticModular.ModularCurveY1General

namespace ClassicalEllipticModular.Y1GaugeFixedCurve

/-! ## 1. The minimal gauge-fixed quotient ring `Y1GaugeRing ℓ`

The gauge-fixing slice `A + B = 1` cuts the `𝔾_m`-scaling
`(A, B, x, y) ↦ (u^4 A, u^6 B, u^2 x, u^3 y)` of the universal rigid Weierstrass
moduli ring `Y1RigidRing ℓ` (five variables, three relations).  The resulting
quotient has five variables and four relations. -/

/-- The gauge-fixing slice polynomial `A + B - 1` in `(A, B, x, y, t)`. -/
noncomputable def y1GaugeRel3 (ℓ : ℕ) : MvPolynomial (Fin 5) (baseRingZ16L ℓ) :=
  MvPolynomial.X 0 + MvPolynomial.X 1 - 1

/-- The four gauge-fixed relations. -/
noncomputable def y1GaugeRel (ℓ : ℕ) : Fin 4 → MvPolynomial (Fin 5) (baseRingZ16L ℓ) :=
  ![y1Rel0 ℓ, y1Rel1 ℓ, y1Rel2 ℓ, y1GaugeRel3 ℓ]

/-- The ideal of the four gauge-fixed relations. -/
noncomputable def y1GaugeIdeal (ℓ : ℕ) : Ideal (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) :=
  Ideal.span (Set.range (y1GaugeRel ℓ))

/-- The gauge-fixed universal rigid moduli ring over `R_ℓ = ℤ[1/6, 1/ℓ]`. -/
noncomputable abbrev Y1GaugeRing (ℓ : ℕ) : Type :=
  let : CommRing (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) := inferInstance
  MvPolynomial (Fin 5) (baseRingZ16L ℓ) ⧸ y1GaugeIdeal ℓ

noncomputable instance y1GaugeRingCommRing (ℓ : ℕ) : CommRing (Y1GaugeRing ℓ) := by
  unfold Y1GaugeRing
  let : CommRing (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) := inferInstance
  exact Ideal.Quotient.commRing (y1GaugeIdeal ℓ)

noncomputable instance y1GaugeRingAlgebra (ℓ : ℕ) :
    Algebra (baseRingZ16L ℓ) (Y1GaugeRing ℓ) := by
  unfold Y1GaugeRing
  let : CommRing (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) := inferInstance
  exact Ideal.Quotient.algebra (baseRingZ16L ℓ)

theorem y1Ideal_le_y1GaugeIdeal (ℓ : ℕ) : y1Ideal ℓ ≤ y1GaugeIdeal ℓ := by
  rw [y1Ideal, y1GaugeIdeal, Ideal.span_le]
  rintro x ⟨i, rfl⟩
  refine Ideal.subset_span ⟨i.castSucc, ?_⟩
  fin_cases i <;> simp [y1Rel, y1GaugeRel]

/-- The canonical surjective quotient map `Y1RigidRing ℓ →ₐ Y1GaugeRing ℓ`. -/
noncomputable def y1RigidToGauge (ℓ : ℕ) :
    Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] Y1GaugeRing ℓ :=
  Ideal.Quotient.liftₐ (y1Ideal ℓ)
    (Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1GaugeIdeal ℓ))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (y1Ideal_le_y1GaugeIdeal ℓ hx))

theorem y1RigidToGauge_surjective (ℓ : ℕ) :
    Function.Surjective (y1RigidToGauge ℓ) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1GaugeIdeal ℓ) x
  refine ⟨Ideal.Quotient.mk (y1Ideal ℓ) p, ?_⟩
  change Ideal.Quotient.lift (y1Ideal ℓ)
      (Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1GaugeIdeal ℓ))
      (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (y1Ideal_le_y1GaugeIdeal ℓ hx))
      (Ideal.Quotient.mk (y1Ideal ℓ) p) = Ideal.Quotient.mk (y1GaugeIdeal ℓ) p
  rfl

/-- The gauge slice element `A + B - 1` in `Y1RigidRing ℓ`. -/
noncomputable def y1GaugeSliceElem (ℓ : ℕ) : Y1RigidRing ℓ :=
  Ideal.Quotient.mk (y1Ideal ℓ) (y1GaugeRel3 ℓ)

theorem y1GaugeIdeal_eq_sup (ℓ : ℕ) :
    y1Ideal ℓ ⊔ Ideal.span {y1GaugeRel3 ℓ} = y1GaugeIdeal ℓ := by
  apply le_antisymm
  · refine sup_le (y1Ideal_le_y1GaugeIdeal ℓ) (Ideal.span_le.mpr ?_)
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Ideal.subset_span ⟨3, by simp [y1GaugeRel]⟩
  · rw [y1GaugeIdeal, Ideal.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨0, by simp [y1Rel, y1GaugeRel]⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨1, by simp [y1Rel, y1GaugeRel]⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨2, by simp [y1Rel, y1GaugeRel]⟩)
    · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))

/-- `Y1GaugeRing ℓ` is the minimal one-generator quotient of `Y1RigidRing ℓ`
by the gauge slice `A + B - 1`. -/
noncomputable abbrev Y1GaugeSliceQuot (ℓ : ℕ) : Type :=
  Y1RigidRing ℓ ⧸ Ideal.span {y1GaugeSliceElem ℓ}

noncomputable def y1GaugeSliceQuotToGauge (ℓ : ℕ) :
    Y1GaugeSliceQuot ℓ →ₐ[baseRingZ16L ℓ] Y1GaugeRing ℓ :=
  Ideal.Quotient.liftₐ (Ideal.span {y1GaugeSliceElem ℓ}) (y1RigidToGauge ℓ) (by
    have hker : Ideal.span ({y1GaugeSliceElem ℓ} : Set (Y1RigidRing ℓ)) ≤
        RingHom.ker (y1RigidToGauge ℓ).toRingHom := by
      rw [Ideal.span_le]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      change y1RigidToGauge ℓ (Ideal.Quotient.mk (y1Ideal ℓ) (y1GaugeRel3 ℓ)) = 0
      change Ideal.Quotient.mk (y1GaugeIdeal ℓ) (y1GaugeRel3 ℓ) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span ⟨3, by simp [y1GaugeRel]⟩)
    intro x hx
    exact hker hx)

noncomputable def y1GaugeToSliceQuot (ℓ : ℕ) :
    Y1GaugeRing ℓ →ₐ[baseRingZ16L ℓ] Y1GaugeSliceQuot ℓ := by
  let R := baseRingZ16L ℓ
  let mkRigid : MvPolynomial (Fin 5) R →ₐ[R] Y1RigidRing ℓ :=
    Ideal.Quotient.mkₐ R (y1Ideal ℓ)
  let mkSlice : Y1RigidRing ℓ →ₐ[R] Y1GaugeSliceQuot ℓ :=
    Ideal.Quotient.mkₐ R (Ideal.span {y1GaugeSliceElem ℓ})
  let hom0 : MvPolynomial (Fin 5) R →ₐ[R] Y1GaugeSliceQuot ℓ := mkSlice.comp mkRigid
  have hkill : ∀ p : MvPolynomial (Fin 5) R, p ∈ y1Ideal ℓ → hom0 p = 0 := by
    intro p hp
    change mkSlice (mkRigid p) = 0
    rw [show mkRigid p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have hker : y1GaugeIdeal ℓ ≤ RingHom.ker hom0.toRingHom := by
    rw [y1GaugeIdeal, Ideal.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact hkill (y1GaugeRel ℓ 0)
        (Ideal.subset_span ⟨0, by simp [y1Rel, y1GaugeRel]⟩)
    · exact hkill (y1GaugeRel ℓ 1)
        (Ideal.subset_span ⟨1, by simp [y1Rel, y1GaugeRel]⟩)
    · exact hkill (y1GaugeRel ℓ 2)
        (Ideal.subset_span ⟨2, by simp [y1Rel, y1GaugeRel]⟩)
    · change mkSlice (mkRigid (y1GaugeRel3 ℓ)) = 0
      change Ideal.Quotient.mk (Ideal.span {y1GaugeSliceElem ℓ}) (y1GaugeSliceElem ℓ) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  exact Ideal.Quotient.liftₐ (y1GaugeIdeal ℓ) hom0 (fun x hx => hker hx)

noncomputable def y1GaugeRingEquivQuot (ℓ : ℕ) :
    Y1GaugeSliceQuot ℓ ≃ₐ[baseRingZ16L ℓ] Y1GaugeRing ℓ := by
  refine AlgEquiv.ofAlgHom (y1GaugeSliceQuotToGauge ℓ) (y1GaugeToSliceQuot ℓ) ?_ ?_
  · apply Ideal.Quotient.algHom_ext (R₁ := baseRingZ16L ℓ)
      (A := MvPolynomial (Fin 5) (baseRingZ16L ℓ)) (I := y1GaugeIdeal ℓ)
    ext p
    rfl
  · apply Ideal.Quotient.algHom_ext (R₁ := baseRingZ16L ℓ)
      (A := Y1RigidRing ℓ) (I := Ideal.span {y1GaugeSliceElem ℓ})
    ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1Ideal ℓ) x
    rfl

/-! ## 2. Relative dimension one: standard smoothness of `Y1GaugeRing ℓ` -/

theorem y1GaugeGenerators_aeval_eq_mk (ℓ : ℕ) :
    MvPolynomial.aeval (fun i : Fin 5 =>
      Ideal.Quotient.mk (y1GaugeIdeal ℓ) (MvPolynomial.X i)) =
      Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1GaugeIdeal ℓ) := by
  ext i
  simp

noncomputable def y1GaugeGenerators (ℓ : ℕ) :
    Algebra.Generators (baseRingZ16L ℓ) (Y1GaugeRing ℓ) (Fin 5) :=
  Algebra.Generators.ofSurjective
    (fun i : Fin 5 => Ideal.Quotient.mk (y1GaugeIdeal ℓ) (MvPolynomial.X i))
    (by
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1GaugeIdeal ℓ) x
      refine ⟨p, ?_⟩
      change MvPolynomial.aeval (fun i : Fin 5 =>
        Ideal.Quotient.mk (y1GaugeIdeal ℓ) (MvPolynomial.X i)) p =
          Ideal.Quotient.mk (y1GaugeIdeal ℓ) p
      rw [y1GaugeGenerators_aeval_eq_mk]
      rfl)

theorem y1GaugeGenerators_ker (ℓ : ℕ) :
    (y1GaugeGenerators ℓ).ker = y1GaugeIdeal ℓ := by
  rw [Algebra.Generators.ker_eq_ker_aeval_val]
  have hval : (MvPolynomial.aeval (y1GaugeGenerators ℓ).val :
      MvPolynomial (Fin 5) (baseRingZ16L ℓ) →ₐ[baseRingZ16L ℓ] Y1GaugeRing ℓ) =
      MvPolynomial.aeval (fun i : Fin 5 =>
        Ideal.Quotient.mk (y1GaugeIdeal ℓ) (MvPolynomial.X i)) := rfl
  rw [hval, y1GaugeGenerators_aeval_eq_mk ℓ]
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

noncomputable def y1GaugePresentation (ℓ : ℕ) :
    Algebra.Presentation (baseRingZ16L ℓ) (Y1GaugeRing ℓ) (Fin 5) (Fin 4) :=
  Algebra.Presentation.mk (y1GaugeGenerators ℓ) (y1GaugeRel ℓ) (by
    show y1GaugeIdeal ℓ = (y1GaugeGenerators ℓ).ker
    exact (y1GaugeGenerators_ker ℓ).symm)

def y1GaugeMap : Fin 4 → Fin 5 := ![3, 2, 4, 0]

theorem y1GaugeMap_injective : Function.Injective y1GaugeMap := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [y1GaugeMap] at h ⊢

noncomputable def y1GaugePreSubmersivePresentation (ℓ : ℕ) :
    Algebra.PreSubmersivePresentation (baseRingZ16L ℓ) (Y1GaugeRing ℓ) (Fin 5) (Fin 4) :=
  Algebra.PreSubmersivePresentation.mk (y1GaugePresentation ℓ) y1GaugeMap y1GaugeMap_injective

theorem y1Gauge_jacobiMatrix_00 (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix 0 0 =
      embed4to5 ℓ (2 * MvPolynomial.X 3) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (Fin.castLE (by decide : 4 ≤ 5) (3 : Fin 4))
    (embed4to5 ℓ (curveRel ℓ)) = embed4to5 ℓ (2 * MvPolynomial.X 3)
  rw [pderiv_embed4to5_eq]
  have hp : MvPolynomial.pderiv (3 : Fin 4) (curveRel ℓ) = 2 * MvPolynomial.X 3 := by
    simp [curveRel]
  rw [hp]

theorem y1Gauge_jacobiMatrix_01 (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix 0 1 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (Fin.castLE (by decide : 4 ≤ 5) (3 : Fin 4))
    (embed4to5 ℓ (psiEllPoly ℓ)) = 0
  rw [pderiv_embed4to5_eq, pderiv_psiEllPoly_three]
  simp

theorem y1Gauge_jacobiMatrix_11 (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix 1 1 =
      embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (Fin.castLE (by decide : 4 ≤ 5) (2 : Fin 4))
    (embed4to5 ℓ (psiEllPoly ℓ)) =
      embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ))
  rw [pderiv_embed4to5_eq]

theorem y1Gauge_jacobiMatrix_20 (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix 2 0 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (4 : Fin 5) (embed4to5 ℓ (curveRel ℓ)) = 0
  exact pderiv_embed4to5_eq_zero_of_four ℓ (curveRel ℓ)

theorem y1Gauge_jacobiMatrix_21 (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix 2 1 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (4 : Fin 5) (embed4to5 ℓ (psiEllPoly ℓ)) = 0
  exact pderiv_embed4to5_eq_zero_of_four ℓ (psiEllPoly ℓ)

theorem y1Gauge_jacobiMatrix_22 (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix 2 2 =
      embed4to5 ℓ (smoothLocPoly ℓ) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (4 : Fin 5)
    (MvPolynomial.X 4 * embed4to5 ℓ (smoothLocPoly ℓ) - 1) =
      embed4to5 ℓ (smoothLocPoly ℓ)
  have hzero : MvPolynomial.pderiv (4 : Fin 5) (embed4to5 ℓ (smoothLocPoly ℓ)) = 0 :=
    pderiv_embed4to5_eq_zero_of_four ℓ (smoothLocPoly ℓ)
  simp [hzero]

theorem y1Gauge_jacobiMatrix_03 (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix 0 3 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (3 : Fin 5)
    (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) = 0
  simp

theorem y1Gauge_jacobiMatrix_13 (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix 1 3 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (2 : Fin 5)
    (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) = 0
  simp

theorem y1Gauge_jacobiMatrix_23 (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix 2 3 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (4 : Fin 5)
    (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) = 0
  simp

theorem y1Gauge_jacobiMatrix_33 (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix 3 3 = 1 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (0 : Fin 5)
    (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) = 1
  simp

theorem y1Gauge_jacobiMatrix_det (ℓ : ℕ) :
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix.det =
      embed4to5 ℓ (2 * MvPolynomial.X 3) *
        (embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ))) *
        (embed4to5 ℓ (smoothLocPoly ℓ)) := by
  let M := (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix
  have h03 : M 0 3 = 0 := y1Gauge_jacobiMatrix_03 ℓ
  have h13 : M 1 3 = 0 := y1Gauge_jacobiMatrix_13 ℓ
  have h23 : M 2 3 = 0 := y1Gauge_jacobiMatrix_23 ℓ
  have h33 : M 3 3 = 1 := y1Gauge_jacobiMatrix_33 ℓ
  have h00 : M 0 0 = embed4to5 ℓ (2 * MvPolynomial.X 3) := y1Gauge_jacobiMatrix_00 ℓ
  have h01 : M 0 1 = 0 := y1Gauge_jacobiMatrix_01 ℓ
  have h11 : M 1 1 = embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ)) :=
    y1Gauge_jacobiMatrix_11 ℓ
  have h20 : M 2 0 = 0 := y1Gauge_jacobiMatrix_20 ℓ
  have h21 : M 2 1 = 0 := y1Gauge_jacobiMatrix_21 ℓ
  have h22 : M 2 2 = embed4to5 ℓ (smoothLocPoly ℓ) := y1Gauge_jacobiMatrix_22 ℓ
  rw [Matrix.det_succ_column M 3, Fin.sum_univ_four]
  have hsucc : (Fin.succAbove (3 : Fin 4) : Fin 3 → Fin 4) = Fin.castSucc := by
    ext i
    fin_cases i <;> rfl
  rw [h03, h13, h23, h33, hsucc]
  simp only [mul_zero, zero_mul, zero_add]
  have hneg : (-1 : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) ^
      ((3 : Fin 4).val + (3 : Fin 4).val) = 1 := by norm_num
  rw [hneg, one_mul]
  have h01' : (M.submatrix Fin.castSucc Fin.castSucc) 0 1 = 0 := by
    simpa [Matrix.submatrix_apply] using h01
  have h20' : (M.submatrix Fin.castSucc Fin.castSucc) 2 0 = 0 := by
    simpa [Matrix.submatrix_apply] using h20
  have h21' : (M.submatrix Fin.castSucc Fin.castSucc) 2 1 = 0 := by
    simpa [Matrix.submatrix_apply] using h21
  have hB : (M.submatrix Fin.castSucc Fin.castSucc).det =
      (M.submatrix Fin.castSucc Fin.castSucc) 0 0 *
      (M.submatrix Fin.castSucc Fin.castSucc) 1 1 *
      (M.submatrix Fin.castSucc Fin.castSucc) 2 2 := by
    rw [Matrix.det_fin_three]
    rw [h01', h20', h21']
    ring
  have e00 : (M.submatrix Fin.castSucc Fin.castSucc) 0 0 =
      embed4to5 ℓ (2 * MvPolynomial.X 3) := by
    simpa [Matrix.submatrix_apply] using h00
  have e11 : (M.submatrix Fin.castSucc Fin.castSucc) 1 1 =
      embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ)) := by
    simpa [Matrix.submatrix_apply] using h11
  have e22 : (M.submatrix Fin.castSucc Fin.castSucc) 2 2 =
      embed4to5 ℓ (smoothLocPoly ℓ) := by
    simpa [Matrix.submatrix_apply] using h22
  rw [hB, e00, e11, e22]
  ring

theorem y1GaugePreSubmersivePresentation_jacobian_isUnit (ℓ : ℕ) :
    IsUnit (y1GaugePreSubmersivePresentation ℓ).jacobian := by
  let q : MvPolynomial (Fin 5) (baseRingZ16L ℓ) →+* Y1GaugeRing ℓ :=
    Ideal.Quotient.mk (y1GaugeIdeal ℓ)
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  let : Algebra (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) (Y1GaugeRing ℓ) :=
    (y1GaugeGenerators ℓ).instRing
  change IsUnit (algebraMap (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) (Y1GaugeRing ℓ)
    (y1GaugePreSubmersivePresentation ℓ).jacobiMatrix.det)
  rw [(y1GaugeGenerators ℓ).algebraMap_eq]
  rw [show (MvPolynomial.aeval (y1GaugeGenerators ℓ).val) =
      Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1GaugeIdeal ℓ) from
    y1GaugeGenerators_aeval_eq_mk ℓ]
  change IsUnit (q ((y1GaugePreSubmersivePresentation ℓ).jacobiMatrix.det))
  have hrel : q (y1Rel2 ℓ) = 0 := by
    have hmem : y1Rel2 ℓ ∈ y1GaugeIdeal ℓ := by
      apply Ideal.subset_span
      exact ⟨2, by simp [y1GaugeRel]⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hu : q (MvPolynomial.X 4) * q (embed4to5 ℓ (smoothLocPoly ℓ)) = 1 := by
    have h := hrel
    simp only [y1Rel2, map_sub, map_mul, map_one] at h
    exact sub_eq_zero.mp h
  let J : Y1GaugeRing ℓ := q (embed4to5 ℓ
    ((2 * MvPolynomial.X 3) * MvPolynomial.pderiv 2 (psiEllPoly ℓ)))
  have hSL : q (embed4to5 ℓ (smoothLocPoly ℓ)) =
      q (embed4to5 ℓ (discPoly ℓ)) * J := by
    simp [smoothLocPoly, jacDetPoly, J, map_mul]
  have hJmul : J * (q (embed4to5 ℓ (discPoly ℓ)) * q (MvPolynomial.X 4)) = 1 := by
    calc J * (q (embed4to5 ℓ (discPoly ℓ)) * q (MvPolynomial.X 4))
        = q (MvPolynomial.X 4) * (q (embed4to5 ℓ (discPoly ℓ)) * J) := by ring
      _ = 1 := by rw [← hSL, hu]
  have hunitJ : IsUnit J := by
    refine ⟨⟨J, q (embed4to5 ℓ (discPoly ℓ)) * q (MvPolynomial.X 4), ?_, ?_⟩, rfl⟩
    · exact hJmul
    · rw [mul_comm]
      exact hJmul
  have hunitE : IsUnit (q (embed4to5 ℓ (smoothLocPoly ℓ))) := by
    refine ⟨⟨q (embed4to5 ℓ (smoothLocPoly ℓ)), q (MvPolynomial.X 4), ?_, ?_⟩, rfl⟩
    · rw [mul_comm]
      exact hu
    · exact hu
  have hqdet : q ((y1GaugePreSubmersivePresentation ℓ).jacobiMatrix.det) =
      J * q (embed4to5 ℓ (smoothLocPoly ℓ)) := by
    rw [y1Gauge_jacobiMatrix_det]
    simp only [map_mul, J]
  rw [hqdet]
  exact hunitJ.mul hunitE

noncomputable def y1GaugeSubmersivePresentation (ℓ : ℕ) :
    Algebra.SubmersivePresentation (baseRingZ16L ℓ) (Y1GaugeRing ℓ) (Fin 5) (Fin 4) :=
  Algebra.SubmersivePresentation.mk (y1GaugePreSubmersivePresentation ℓ)
    (y1GaugePreSubmersivePresentation_jacobian_isUnit ℓ)

theorem y1GaugeRing_isStandardSmooth (ℓ : ℕ) :
    Algebra.IsStandardSmooth (baseRingZ16L ℓ) (Y1GaugeRing ℓ) :=
  (y1GaugeSubmersivePresentation ℓ).isStandardSmooth

theorem y1GaugeRing_isStandardSmoothOfRelativeDimension_one (ℓ : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 (baseRingZ16L ℓ) (Y1GaugeRing ℓ) :=
  (y1GaugeSubmersivePresentation ℓ).isStandardSmoothOfRelativeDimension (by
    unfold Algebra.Presentation.dimension
    simp)

theorem y1GaugeRing_smooth (ℓ : ℕ) :
    Algebra.Smooth (baseRingZ16L ℓ) (Y1GaugeRing ℓ) := by
  have hstd := y1GaugeRing_isStandardSmooth ℓ
  have hring : (algebraMap (baseRingZ16L ℓ) (Y1GaugeRing ℓ)).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  exact RingHom.smooth_algebraMap.mp (RingHom.IsStandardSmooth.smooth hring)

theorem y1GaugeRing_flat (ℓ : ℕ) :
    Module.Flat (baseRingZ16L ℓ) (Y1GaugeRing ℓ) := by
  exact @Algebra.Smooth.flat (baseRingZ16L ℓ) (Y1GaugeRing ℓ) _ _ _
    (y1GaugeRing_smooth ℓ)

theorem y1GaugeRing_finiteType (ℓ : ℕ) :
    Algebra.FiniteType (baseRingZ16L ℓ) (Y1GaugeRing ℓ) := by
  have hsurj : Function.Surjective
      (Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1GaugeIdeal ℓ)) := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1GaugeIdeal ℓ) x
    exact ⟨p, rfl⟩
  exact Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1GaugeIdeal ℓ)) hsurj

/-! ## 3. Complex base change and the 3-variable gauge model over `Polynomial ℂ` -/

noncomputable def y1GaugeRel5 (ℓ : ℕ) [NeZero ℓ] (i : Fin 4) : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ) (y1GaugeRel ℓ i)

noncomputable def y1GaugeIdeal5 (ℓ : ℕ) [NeZero ℓ] : Ideal (MvPolynomial (Fin 5) ℂ) :=
  Ideal.map (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)) (y1GaugeIdeal ℓ)

noncomputable abbrev Y1GaugeComplex (ℓ : ℕ) [NeZero ℓ] : Type :=
  ℂ ⊗[baseRingZ16L ℓ] Y1GaugeRing ℓ

noncomputable def y1GaugeComplexBaseChange (ℓ : ℕ) [NeZero ℓ] :
    Y1GaugeComplex ℓ ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ ⧸ y1GaugeIdeal5 ℓ :=
  ClassicalEllipticModular.ModularCurveY1Cleanup.baseChangeMvQuotEquiv
    (R := baseRingZ16L ℓ) (S := ℂ) 5 (y1GaugeIdeal ℓ)

/-- Substitute `A = 1 - B` and identify `(A, B, x, y, t)` with `(x, y, t)` over `ℂ[B]`. -/
noncomputable def y1GaugeSubst :
    MvPolynomial (Fin 5) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) (Polynomial ℂ) :=
  MvPolynomial.aeval ![MvPolynomial.C (1 - Polynomial.X), MvPolynomial.C Polynomial.X,
    MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

noncomputable def y1Gauge3Rel (ℓ : ℕ) [NeZero ℓ] :
    Fin 3 → MvPolynomial (Fin 3) (Polynomial ℂ) :=
  ![y1GaugeSubst (y1GaugeRel5 ℓ 0),
    y1GaugeSubst (y1GaugeRel5 ℓ 1),
    y1GaugeSubst (y1GaugeRel5 ℓ 2)]

noncomputable def y1Gauge3Ideal (ℓ : ℕ) [NeZero ℓ] :
    Ideal (MvPolynomial (Fin 3) (Polynomial ℂ)) :=
  Ideal.span (Set.range (y1Gauge3Rel ℓ))

noncomputable abbrev Y1GaugeModel (ℓ : ℕ) [NeZero ℓ] : Type :=
  let : CommRing (MvPolynomial (Fin 3) (Polynomial ℂ)) := inferInstance
  MvPolynomial (Fin 3) (Polynomial ℂ) ⧸ y1Gauge3Ideal ℓ

noncomputable instance y1GaugeModelCommRing (ℓ : ℕ) [NeZero ℓ] : CommRing (Y1GaugeModel ℓ) := by
  unfold Y1GaugeModel
  let : CommRing (MvPolynomial (Fin 3) (Polynomial ℂ)) := inferInstance
  exact Ideal.Quotient.commRing (y1Gauge3Ideal ℓ)

noncomputable instance y1GaugeModelAlgebra (ℓ : ℕ) [NeZero ℓ] :
    Algebra (Polynomial ℂ) (Y1GaugeModel ℓ) := by
  unfold Y1GaugeModel
  let : CommRing (MvPolynomial (Fin 3) (Polynomial ℂ)) := inferInstance
  exact Ideal.Quotient.algebra (Polynomial ℂ)

noncomputable def fin4EquivSum31 : Fin 4 ≃ Fin 3 ⊕ Fin 1 where
  toFun
    | 0 => Sum.inr 0
    | 1 => Sum.inl 0
    | 2 => Sum.inl 1
    | 3 => Sum.inl 2
  invFun
    | Sum.inl 0 => 1
    | Sum.inl 1 => 2
    | Sum.inl 2 => 3
    | Sum.inr 0 => 0
  left_inv := by
    intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv := by
    intro x
    rcases x with i | j
    · fin_cases i
      · rfl
      · rfl
      · rfl
    · fin_cases j
      rfl

theorem uniqueAlgEquiv_fin1_X :
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)) (MvPolynomial.X 0) = Polynomial.X := by
  ext n
  rw [MvPolynomial.coeff_uniqueAlgEquiv, Polynomial.coeff_X]
  by_cases h : n = 1 <;> simp [h, eq_comm]

noncomputable def mv4EquivMv3Poly :
    MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 3) (Polynomial ℂ) :=
  (MvPolynomial.renameEquiv ℂ fin4EquivSum31).trans
    ((MvPolynomial.sumAlgEquiv ℂ (Fin 3) (Fin 1)).trans
      (MvPolynomial.mapAlgEquiv (Fin 3) (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))))

theorem mv4EquivMv3Poly_X0 :
    mv4EquivMv3Poly (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := by
  simp [mv4EquivMv3Poly, fin4EquivSum31, MvPolynomial.renameEquiv_apply,
    MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.mapAlgEquiv_apply,
    MvPolynomial.map_C]

theorem mv4EquivMv3Poly_X1 :
    mv4EquivMv3Poly (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  simp [mv4EquivMv3Poly, fin4EquivSum31, MvPolynomial.renameEquiv_apply,
    MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.mapAlgEquiv_apply]

theorem mv4EquivMv3Poly_X2 :
    mv4EquivMv3Poly (MvPolynomial.X 2) = MvPolynomial.X 1 := by
  simp [mv4EquivMv3Poly, fin4EquivSum31, MvPolynomial.renameEquiv_apply,
    MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.mapAlgEquiv_apply]

theorem mv4EquivMv3Poly_X3 :
    mv4EquivMv3Poly (MvPolynomial.X 3) = MvPolynomial.X 2 := by
  simp [mv4EquivMv3Poly, fin4EquivSum31, MvPolynomial.renameEquiv_apply,
    MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.mapAlgEquiv_apply]

theorem finSuccEquiv_X_one :
    MvPolynomial.finSuccEquiv ℂ 4 (MvPolynomial.X (1 : Fin 5)) =
      Polynomial.C (MvPolynomial.X 0) := by
  simpa using MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (n := 4) (j := (0 : Fin 4))

theorem finSuccEquiv_X_two :
    MvPolynomial.finSuccEquiv ℂ 4 (MvPolynomial.X (2 : Fin 5)) =
      Polynomial.C (MvPolynomial.X 1) := by
  simpa using MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (n := 4) (j := (1 : Fin 4))

theorem finSuccEquiv_X_three :
    MvPolynomial.finSuccEquiv ℂ 4 (MvPolynomial.X (3 : Fin 5)) =
      Polynomial.C (MvPolynomial.X 2) := by
  simpa using MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (n := 4) (j := (2 : Fin 4))

theorem finSuccEquiv_X_four :
    MvPolynomial.finSuccEquiv ℂ 4 (MvPolynomial.X (4 : Fin 5)) =
      Polynomial.C (MvPolynomial.X 3) := by
  simpa using MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (n := 4) (j := (3 : Fin 4))

noncomputable def gaugeEvalAtOneSubB :
    Polynomial (MvPolynomial (Fin 4) ℂ) →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  (Polynomial.aeval (R := MvPolynomial (Fin 4) ℂ) (1 - MvPolynomial.X 0)).restrictScalars ℂ

theorem gaugeEvalAtOneSubB_X :
    gaugeEvalAtOneSubB Polynomial.X = 1 - MvPolynomial.X 0 := by
  simp [gaugeEvalAtOneSubB]

theorem gaugeEvalAtOneSubB_C (p : MvPolynomial (Fin 4) ℂ) :
    gaugeEvalAtOneSubB (Polynomial.C p) = p := by
  simp [gaugeEvalAtOneSubB]

noncomputable def y1GaugeSubstFactor :
    MvPolynomial (Fin 5) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) (Polynomial ℂ) :=
  mv4EquivMv3Poly.toAlgHom.comp
    (gaugeEvalAtOneSubB.comp (MvPolynomial.finSuccEquiv ℂ 4).toAlgHom)

theorem y1GaugeSubst_eq_factor :
    y1GaugeSubst = y1GaugeSubstFactor := by
  ext i
  fin_cases i
  · simp [y1GaugeSubst, y1GaugeSubstFactor, MvPolynomial.finSuccEquiv_X_zero,
      gaugeEvalAtOneSubB_X, map_sub, map_one, mv4EquivMv3Poly_X0]
  · simp [y1GaugeSubst, y1GaugeSubstFactor, finSuccEquiv_X_one,
      gaugeEvalAtOneSubB_C, mv4EquivMv3Poly_X0]
  · simp [y1GaugeSubst, y1GaugeSubstFactor, finSuccEquiv_X_two,
      gaugeEvalAtOneSubB_C, mv4EquivMv3Poly_X1]
  · simp [y1GaugeSubst, y1GaugeSubstFactor, finSuccEquiv_X_three,
      gaugeEvalAtOneSubB_C, mv4EquivMv3Poly_X2]
  · simp [y1GaugeSubst, y1GaugeSubstFactor, finSuccEquiv_X_four,
      gaugeEvalAtOneSubB_C, mv4EquivMv3Poly_X3]

theorem y1GaugeSubst_ker :
    RingHom.ker y1GaugeSubst.toRingHom =
      Ideal.span {MvPolynomial.X 0 + MvPolynomial.X 1 - 1} := by
  rw [y1GaugeSubst_eq_factor]
  have h1 : RingHom.ker y1GaugeSubstFactor.toRingHom =
      RingHom.ker (gaugeEvalAtOneSubB.comp
        (MvPolynomial.finSuccEquiv ℂ 4).toAlgHom).toRingHom := by
    ext x
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, y1GaugeSubstFactor]
    constructor
    · intro h
      apply mv4EquivMv3Poly.injective
      simpa using h
    · intro h
      change mv4EquivMv3Poly (gaugeEvalAtOneSubB
        ((MvPolynomial.finSuccEquiv ℂ 4) x)) = 0
      rw [show gaugeEvalAtOneSubB ((MvPolynomial.finSuccEquiv ℂ 4) x) = 0 from h, map_zero]
  rw [h1]
  have hker_eval : RingHom.ker (gaugeEvalAtOneSubB :
      Polynomial (MvPolynomial (Fin 4) ℂ) →+* MvPolynomial (Fin 4) ℂ) =
      Ideal.span {Polynomial.X -
        Polynomial.C ((1 : MvPolynomial (Fin 4) ℂ) - MvPolynomial.X 0)} := by
    have hcoe : (gaugeEvalAtOneSubB : Polynomial (MvPolynomial (Fin 4) ℂ) →+*
        MvPolynomial (Fin 4) ℂ) =
        Polynomial.evalRingHom (1 - MvPolynomial.X 0) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [gaugeEvalAtOneSubB]
      · simp [gaugeEvalAtOneSubB]
    rw [hcoe]
    exact Polynomial.ker_evalRingHom ((1 : MvPolynomial (Fin 4) ℂ) - MvPolynomial.X 0)
  have hcomp : RingHom.ker (gaugeEvalAtOneSubB.comp
        (MvPolynomial.finSuccEquiv ℂ 4).toAlgHom).toRingHom =
      (RingHom.ker (gaugeEvalAtOneSubB :
        Polynomial (MvPolynomial (Fin 4) ℂ) →+* MvPolynomial (Fin 4) ℂ)).comap
        (MvPolynomial.finSuccEquiv ℂ 4).toRingHom := by
    apply le_antisymm
    · intro x hx
      change gaugeEvalAtOneSubB (MvPolynomial.finSuccEquiv ℂ 4 x) = 0 at hx
      change gaugeEvalAtOneSubB (MvPolynomial.finSuccEquiv ℂ 4 x) = 0
      exact hx
    · intro x hx
      change gaugeEvalAtOneSubB (MvPolynomial.finSuccEquiv ℂ 4 x) = 0 at hx
      change gaugeEvalAtOneSubB (MvPolynomial.finSuccEquiv ℂ 4 x) = 0
      exact hx
  rw [hcomp, hker_eval]
  let g : MvPolynomial (Fin 5) ℂ →+* Polynomial (MvPolynomial (Fin 4) ℂ) :=
    (MvPolynomial.finSuccEquiv ℂ 4).toRingHom
  have hgp : g (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) =
      Polynomial.X - Polynomial.C ((1 : MvPolynomial (Fin 4) ℂ) - MvPolynomial.X 0) := by
    have h0 : g (MvPolynomial.X 0) = Polynomial.X := by
      change MvPolynomial.finSuccEquiv ℂ 4 (MvPolynomial.X (0 : Fin 5)) = Polynomial.X
      exact MvPolynomial.finSuccEquiv_X_zero
    have h1 : g (MvPolynomial.X (1 : Fin 5)) = Polynomial.C (MvPolynomial.X 0) := by
      change MvPolynomial.finSuccEquiv ℂ 4 (MvPolynomial.X (1 : Fin 5)) =
        Polynomial.C (MvPolynomial.X 0)
      exact finSuccEquiv_X_one
    rw [map_sub, map_add, map_one, h0, h1]
    have hC : Polynomial.C ((1 : MvPolynomial (Fin 4) ℂ) - MvPolynomial.X 0) =
        1 - Polynomial.C (MvPolynomial.X 0) := by
      rw [map_sub, map_one]
    rw [hC]
    ring
  have hmap : Ideal.map g (Ideal.span {MvPolynomial.X 0 + MvPolynomial.X 1 - 1}) =
      Ideal.span {Polynomial.X - Polynomial.C ((1 : MvPolynomial (Fin 4) ℂ) - MvPolynomial.X 0)} := by
    rw [Ideal.map_span, Set.image_singleton, hgp]
  have hsurj : Function.Surjective g := (MvPolynomial.finSuccEquiv ℂ 4).surjective
  have hker0 : RingHom.ker g = ⊥ := by
    exact (RingHom.injective_iff_ker_eq_bot (f := g)).mp
      (MvPolynomial.finSuccEquiv ℂ 4).injective
  rw [← hmap, Ideal.comap_map_of_surjective' g hsurj, hker0, sup_bot_eq]

theorem y1GaugeSubst_X0 :
    y1GaugeSubst (MvPolynomial.X 0) = MvPolynomial.C (1 - Polynomial.X) := by
  simp [y1GaugeSubst]

theorem y1GaugeSubst_X1 :
    y1GaugeSubst (MvPolynomial.X 1) = MvPolynomial.C Polynomial.X := by
  simp [y1GaugeSubst]

theorem y1GaugeSubst_X2 :
    y1GaugeSubst (MvPolynomial.X 2) = MvPolynomial.X 0 := by
  simp [y1GaugeSubst]

theorem y1GaugeSubst_X3 :
    y1GaugeSubst (MvPolynomial.X 3) = MvPolynomial.X 1 := by
  simp [y1GaugeSubst]

theorem y1GaugeSubst_X4 :
    y1GaugeSubst (MvPolynomial.X 4) = MvPolynomial.X 2 := by
  simp [y1GaugeSubst]

def gaugeVarBack : Fin 3 → Fin 5 := ![2, 3, 4]

theorem y1GaugeSubst_gaugeVarBack (n : Fin 3) :
    y1GaugeSubst (MvPolynomial.X (gaugeVarBack n)) = MvPolynomial.X n := by
  fin_cases n <;> simp [gaugeVarBack, y1GaugeSubst_X2, y1GaugeSubst_X3, y1GaugeSubst_X4]

theorem y1GaugeSubst_surjective : Function.Surjective y1GaugeSubst := by
  have hC : ∀ a : Polynomial ℂ, ∃ p : MvPolynomial (Fin 5) ℂ,
      y1GaugeSubst p = MvPolynomial.C a := by
    intro a
    induction a using Polynomial.induction_on with
    | C c =>
        refine ⟨MvPolynomial.C c, ?_⟩
        simp [y1GaugeSubst]
    | add p q hp hq =>
        obtain ⟨pp, hpp⟩ := hp
        obtain ⟨pq, hpq⟩ := hq
        refine ⟨pp + pq, ?_⟩
        rw [map_add, hpp, hpq, map_add]
    | monomial n c ih =>
        obtain ⟨p, hp⟩ := ih
        refine ⟨p * MvPolynomial.X 1, ?_⟩
        rw [map_mul, hp, y1GaugeSubst_X1, ← map_mul]
        congr 1
        rw [pow_succ]
        ring
  intro q
  induction q using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq =>
      obtain ⟨pp, hpp⟩ := hp
      obtain ⟨pq, hpq⟩ := hq
      refine ⟨pp + pq, ?_⟩
      rw [map_add, hpp, hpq]
  | mul_X p n hp =>
      obtain ⟨pp, hpp⟩ := hp
      refine ⟨pp * MvPolynomial.X (gaugeVarBack n), ?_⟩
      rw [map_mul, hpp, y1GaugeSubst_gaugeVarBack]

theorem y1GaugeIdeal5_eq_span (ℓ : ℕ) [NeZero ℓ] :
    y1GaugeIdeal5 ℓ = Ideal.span (Set.range (y1GaugeRel5 ℓ)) := by
  rw [y1GaugeIdeal5, y1GaugeIdeal, Ideal.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨y1GaugeRel ℓ i, ⟨i, rfl⟩, rfl⟩

theorem y1GaugeSubst_gaugeRel5_three (ℓ : ℕ) [NeZero ℓ] :
    y1GaugeSubst (y1GaugeRel5 ℓ 3) = 0 := by
  have hrel : y1GaugeRel5 ℓ 3 = MvPolynomial.X 0 + MvPolynomial.X 1 - 1 := by
    simp [y1GaugeRel5, y1GaugeRel, y1GaugeRel3]
  rw [hrel, map_sub, map_add, map_one, y1GaugeSubst_X0, y1GaugeSubst_X1]
  have h1 : (MvPolynomial.C ((1 : Polynomial ℂ) - Polynomial.X) +
      MvPolynomial.C Polynomial.X : MvPolynomial (Fin 3) (Polynomial ℂ)) = 1 := by
    rw [← map_add]
    have h2 : ((1 : Polynomial ℂ) - Polynomial.X) + Polynomial.X = 1 := by ring
    rw [h2, map_one]
  rw [h1, sub_self]

theorem y1GaugeSubst_map_y1GaugeIdeal5 (ℓ : ℕ) [NeZero ℓ] :
    Ideal.map y1GaugeSubst.toRingHom (y1GaugeIdeal5 ℓ) = y1Gauge3Ideal ℓ := by
  rw [y1GaugeIdeal5_eq_span, Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro y ⟨x, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact Ideal.subset_span ⟨0, rfl⟩
    · exact Ideal.subset_span ⟨1, rfl⟩
    · exact Ideal.subset_span ⟨2, rfl⟩
    · simp [y1GaugeSubst_gaugeRel5_three ℓ]
  · rw [y1Gauge3Ideal, Ideal.span_le]
    rintro y ⟨i, rfl⟩
    refine Ideal.subset_span ⟨y1GaugeRel5 ℓ i.castSucc, ⟨i.castSucc, rfl⟩, ?_⟩
    fin_cases i <;> rfl

theorem y1GaugeIdeal5_le_comap (ℓ : ℕ) [NeZero ℓ] :
    y1GaugeIdeal5 ℓ ≤ (y1Gauge3Ideal ℓ).comap y1GaugeSubst.toRingHom := by
  rw [← y1GaugeSubst_map_y1GaugeIdeal5 ℓ]
  exact Ideal.le_comap_map

noncomputable def y1GaugeQuotEquivModel (ℓ : ℕ) [NeZero ℓ] :
    (MvPolynomial (Fin 5) ℂ ⧸ y1GaugeIdeal5 ℓ) ≃ₐ[ℂ] Y1GaugeModel ℓ := by
  let φ : (MvPolynomial (Fin 5) ℂ ⧸ y1GaugeIdeal5 ℓ) →ₐ[ℂ]
      MvPolynomial (Fin 3) (Polynomial ℂ) ⧸ y1Gauge3Ideal ℓ :=
    Ideal.quotientMapₐ (y1Gauge3Ideal ℓ) y1GaugeSubst (y1GaugeIdeal5_le_comap ℓ)
  have hmapmk : ∀ p : MvPolynomial (Fin 5) ℂ,
      φ (Ideal.Quotient.mk (y1GaugeIdeal5 ℓ) p) =
        Ideal.Quotient.mk (y1Gauge3Ideal ℓ) (y1GaugeSubst p) := by
    intro p
    simpa using (Ideal.quotient_map_mkₐ (f := y1GaugeSubst)
      (H := y1GaugeIdeal5_le_comap ℓ) (x := p))
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1Gauge3Ideal ℓ) y
    obtain ⟨p, hp⟩ := y1GaugeSubst_surjective q
    refine ⟨Ideal.Quotient.mk (y1GaugeIdeal5 ℓ) p, ?_⟩
    rw [hmapmk, hp]
  have hinj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1GaugeIdeal5 ℓ) x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1GaugeIdeal5 ℓ) y
    have hzero : Ideal.Quotient.mk (y1Gauge3Ideal ℓ) (y1GaugeSubst (p - q)) = 0 := by
      have hsub0 : φ (Ideal.Quotient.mk (y1GaugeIdeal5 ℓ) p) -
          φ (Ideal.Quotient.mk (y1GaugeIdeal5 ℓ) q) = 0 := sub_eq_zero.mpr hxy
      rw [← map_sub] at hsub0
      have hsub1 : φ (Ideal.Quotient.mk (y1GaugeIdeal5 ℓ) (p - q)) = 0 := by
        simpa using hsub0
      rw [hmapmk] at hsub1
      simpa using hsub1
    have hmem : y1GaugeSubst (p - q) ∈ y1Gauge3Ideal ℓ :=
      Ideal.Quotient.eq_zero_iff_mem.mp hzero
    have hmem' : y1GaugeSubst (p - q) ∈
        Ideal.map y1GaugeSubst.toRingHom (y1GaugeIdeal5 ℓ) := by
      rwa [y1GaugeSubst_map_y1GaugeIdeal5 ℓ]
    have hcomap := Ideal.comap_map_of_surjective' y1GaugeSubst.toRingHom
      y1GaugeSubst_surjective (y1GaugeIdeal5 ℓ)
    have hpq : p - q ∈ y1GaugeIdeal5 ℓ ⊔ RingHom.ker y1GaugeSubst.toRingHom := by
      rw [← hcomap]
      exact hmem'
    have hker_le : RingHom.ker y1GaugeSubst.toRingHom ≤ y1GaugeIdeal5 ℓ := by
      rw [y1GaugeSubst_ker, Ideal.span_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have hrel3 : y1GaugeRel5 ℓ 3 = MvPolynomial.X 0 + MvPolynomial.X 1 - 1 := by
        simp [y1GaugeRel5, y1GaugeRel, y1GaugeRel3]
      rw [← hrel3, y1GaugeIdeal5_eq_span]
      exact Ideal.subset_span ⟨3, rfl⟩
    have hpq' : p - q ∈ y1GaugeIdeal5 ℓ := by
      rwa [sup_eq_left.mpr hker_le] at hpq
    have hqzero : Ideal.Quotient.mk (y1GaugeIdeal5 ℓ) p -
        Ideal.Quotient.mk (y1GaugeIdeal5 ℓ) q = 0 := by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hpq'
    exact sub_eq_zero.mp hqzero
  exact AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

noncomputable def y1GaugeComplexEquivModel (ℓ : ℕ) [NeZero ℓ] :
    Y1GaugeComplex ℓ ≃ₐ[ℂ] Y1GaugeModel ℓ :=
  (y1GaugeComplexBaseChange ℓ).trans (y1GaugeQuotEquivModel ℓ)

noncomputable def y1Gauge3Map : Fin 3 → Fin 3 := ![1, 0, 2]

theorem y1Gauge3Map_injective : Function.Injective y1Gauge3Map := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [y1Gauge3Map] at h ⊢

theorem y1Gauge3Generators_aeval_eq_mk (ℓ : ℕ) [NeZero ℓ] :
    MvPolynomial.aeval (fun i : Fin 3 =>
      Ideal.Quotient.mk (y1Gauge3Ideal ℓ) (MvPolynomial.X i)) =
      Ideal.Quotient.mkₐ (Polynomial ℂ) (y1Gauge3Ideal ℓ) := by
  ext i
  simp

noncomputable def y1Gauge3Generators (ℓ : ℕ) [NeZero ℓ] :
    Algebra.Generators (Polynomial ℂ) (Y1GaugeModel ℓ) (Fin 3) :=
  Algebra.Generators.ofSurjective
    (fun i : Fin 3 => Ideal.Quotient.mk (y1Gauge3Ideal ℓ) (MvPolynomial.X i))
    (by
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1Gauge3Ideal ℓ) x
      refine ⟨p, ?_⟩
      change MvPolynomial.aeval (fun i : Fin 3 =>
        Ideal.Quotient.mk (y1Gauge3Ideal ℓ) (MvPolynomial.X i)) p =
          Ideal.Quotient.mk (y1Gauge3Ideal ℓ) p
      rw [y1Gauge3Generators_aeval_eq_mk]
      rfl)

theorem y1Gauge3Generators_ker (ℓ : ℕ) [NeZero ℓ] :
    (y1Gauge3Generators ℓ).ker = y1Gauge3Ideal ℓ := by
  rw [Algebra.Generators.ker_eq_ker_aeval_val]
  have hval : (MvPolynomial.aeval (y1Gauge3Generators ℓ).val :
      MvPolynomial (Fin 3) (Polynomial ℂ) →ₐ[Polynomial ℂ] Y1GaugeModel ℓ) =
      MvPolynomial.aeval (fun i : Fin 3 =>
        Ideal.Quotient.mk (y1Gauge3Ideal ℓ) (MvPolynomial.X i)) := rfl
  rw [hval, y1Gauge3Generators_aeval_eq_mk ℓ]
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

noncomputable def y1Gauge3Presentation (ℓ : ℕ) [NeZero ℓ] :
    Algebra.Presentation (Polynomial ℂ) (Y1GaugeModel ℓ) (Fin 3) (Fin 3) :=
  Algebra.Presentation.mk (y1Gauge3Generators ℓ) (y1Gauge3Rel ℓ) (by
    show y1Gauge3Ideal ℓ = (y1Gauge3Generators ℓ).ker
    exact (y1Gauge3Generators_ker ℓ).symm)

noncomputable def y1Gauge3PreSubmersivePresentation (ℓ : ℕ) [NeZero ℓ] :
    Algebra.PreSubmersivePresentation (Polynomial ℂ) (Y1GaugeModel ℓ) (Fin 3) (Fin 3) :=
  Algebra.PreSubmersivePresentation.mk (y1Gauge3Presentation ℓ) y1Gauge3Map
    y1Gauge3Map_injective

/-! ### Derivatives and standard smoothness of the 3-variable model -/

theorem pderiv_y1GaugeSubst_X (i : Fin 5) (j : Fin 3) :
    MvPolynomial.pderiv j (y1GaugeSubst (MvPolynomial.X i)) =
      y1GaugeSubst (MvPolynomial.pderiv (gaugeVarBack j) (MvPolynomial.X i)) := by
  fin_cases i <;> fin_cases j <;>
    simp [y1GaugeSubst, gaugeVarBack]

theorem pderiv_y1GaugeSubst (p : MvPolynomial (Fin 5) ℂ) (j : Fin 3) :
    MvPolynomial.pderiv j (y1GaugeSubst p) =
      y1GaugeSubst (MvPolynomial.pderiv (gaugeVarBack j) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [y1GaugeSubst]
  | add p q hp hq =>
      rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add,
        map_mul, map_mul, hp, pderiv_y1GaugeSubst_X i j]

noncomputable def gaugePsiX (ℓ : ℕ) [NeZero ℓ] : MvPolynomial (Fin 3) (Polynomial ℂ) :=
  y1GaugeSubst (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
    (embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ))))

noncomputable def gaugeSmooth (ℓ : ℕ) [NeZero ℓ] : MvPolynomial (Fin 3) (Polynomial ℂ) :=
  y1GaugeSubst (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
    (embed4to5 ℓ (smoothLocPoly ℓ)))

noncomputable def gaugeDisc (ℓ : ℕ) [NeZero ℓ] : MvPolynomial (Fin 3) (Polynomial ℂ) :=
  y1GaugeSubst (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
    (embed4to5 ℓ (discPoly ℓ)))

theorem y1Gauge3_jacobiMatrix_00 (ℓ : ℕ) [NeZero ℓ] :
    (y1Gauge3PreSubmersivePresentation ℓ).jacobiMatrix 0 0 = 2 * MvPolynomial.X 1 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 1 (y1GaugeSubst (y1GaugeRel5 ℓ 0)) = 2 * MvPolynomial.X 1
  rw [pderiv_y1GaugeSubst]
  have hvar : gaugeVarBack 1 = (3 : Fin 5) := rfl
  rw [hvar, y1GaugeRel5, MvPolynomial.pderiv_map]
  change y1GaugeSubst (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
    (MvPolynomial.pderiv (3 : Fin 5) (y1Rel0 ℓ))) = 2 * MvPolynomial.X 1
  have hp : MvPolynomial.pderiv (3 : Fin 5) (y1Rel0 ℓ) =
      embed4to5 ℓ (2 * MvPolynomial.X 3) := by
    change MvPolynomial.pderiv (Fin.castLE (by decide : 4 ≤ 5) (3 : Fin 4))
      (embed4to5 ℓ (curveRel ℓ)) = embed4to5 ℓ (2 * MvPolynomial.X 3)
    rw [pderiv_embed4to5_eq]
    have hcurve : MvPolynomial.pderiv (3 : Fin 4) (curveRel ℓ) =
        2 * MvPolynomial.X 3 := by simp [curveRel]
    rw [hcurve]
  rw [hp]
  have hmap : MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
      (embed4to5 ℓ (2 * MvPolynomial.X 3)) = 2 * MvPolynomial.X 3 := by
    simp only [embed4to5]
    rw [map_mul, map_ofNat, MvPolynomial.rename_X]
    rw [map_mul, map_ofNat, MvPolynomial.map_X]
    rfl
  rw [hmap]
  simp only [map_mul, map_ofNat, y1GaugeSubst_X3]

theorem y1Gauge3_jacobiMatrix_01 (ℓ : ℕ) [NeZero ℓ] :
    (y1Gauge3PreSubmersivePresentation ℓ).jacobiMatrix 0 1 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 1 (y1GaugeSubst (y1GaugeRel5 ℓ 1)) = 0
  rw [pderiv_y1GaugeSubst]
  have hvar : gaugeVarBack 1 = (3 : Fin 5) := rfl
  rw [hvar, y1GaugeRel5, MvPolynomial.pderiv_map]
  change y1GaugeSubst (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
    (MvPolynomial.pderiv (3 : Fin 5) (y1Rel1 ℓ))) = 0
  have hp : MvPolynomial.pderiv (3 : Fin 5) (y1Rel1 ℓ) = 0 := by
    change MvPolynomial.pderiv (Fin.castLE (by decide : 4 ≤ 5) (3 : Fin 4))
      (embed4to5 ℓ (psiEllPoly ℓ)) = 0
    rw [pderiv_embed4to5_eq, pderiv_psiEllPoly_three]
    simp
  rw [hp, map_zero, map_zero]

theorem y1Gauge3_jacobiMatrix_11 (ℓ : ℕ) [NeZero ℓ] :
    (y1Gauge3PreSubmersivePresentation ℓ).jacobiMatrix 1 1 = gaugePsiX ℓ := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 0 (y1GaugeSubst (y1GaugeRel5 ℓ 1)) = gaugePsiX ℓ
  rw [pderiv_y1GaugeSubst]
  have hvar : gaugeVarBack 0 = (2 : Fin 5) := rfl
  rw [hvar, y1GaugeRel5, MvPolynomial.pderiv_map]
  change y1GaugeSubst (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
    (MvPolynomial.pderiv (2 : Fin 5) (y1Rel1 ℓ))) = gaugePsiX ℓ
  have hp : MvPolynomial.pderiv (2 : Fin 5) (y1Rel1 ℓ) =
      embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ)) := by
    change MvPolynomial.pderiv (Fin.castLE (by decide : 4 ≤ 5) (2 : Fin 4))
      (embed4to5 ℓ (psiEllPoly ℓ)) = _
    rw [pderiv_embed4to5_eq]
  rw [hp]
  rfl

theorem y1Gauge3_jacobiMatrix_20 (ℓ : ℕ) [NeZero ℓ] :
    (y1Gauge3PreSubmersivePresentation ℓ).jacobiMatrix 2 0 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 2 (y1GaugeSubst (y1GaugeRel5 ℓ 0)) = 0
  rw [pderiv_y1GaugeSubst]
  have hvar : gaugeVarBack 2 = (4 : Fin 5) := rfl
  rw [hvar, y1GaugeRel5, MvPolynomial.pderiv_map]
  change y1GaugeSubst (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
    (MvPolynomial.pderiv (4 : Fin 5) (y1Rel0 ℓ))) = 0
  have hp : MvPolynomial.pderiv (4 : Fin 5) (y1Rel0 ℓ) = 0 :=
    pderiv_embed4to5_eq_zero_of_four ℓ (curveRel ℓ)
  rw [hp, map_zero, map_zero]

theorem y1Gauge3_jacobiMatrix_21 (ℓ : ℕ) [NeZero ℓ] :
    (y1Gauge3PreSubmersivePresentation ℓ).jacobiMatrix 2 1 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 2 (y1GaugeSubst (y1GaugeRel5 ℓ 1)) = 0
  rw [pderiv_y1GaugeSubst]
  have hvar : gaugeVarBack 2 = (4 : Fin 5) := rfl
  rw [hvar, y1GaugeRel5, MvPolynomial.pderiv_map]
  change y1GaugeSubst (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
    (MvPolynomial.pderiv (4 : Fin 5) (y1Rel1 ℓ))) = 0
  have hp : MvPolynomial.pderiv (4 : Fin 5) (y1Rel1 ℓ) = 0 :=
    pderiv_embed4to5_eq_zero_of_four ℓ (psiEllPoly ℓ)
  rw [hp, map_zero, map_zero]

theorem y1Gauge3_jacobiMatrix_22 (ℓ : ℕ) [NeZero ℓ] :
    (y1Gauge3PreSubmersivePresentation ℓ).jacobiMatrix 2 2 = gaugeSmooth ℓ := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 2 (y1GaugeSubst (y1GaugeRel5 ℓ 2)) = gaugeSmooth ℓ
  rw [pderiv_y1GaugeSubst]
  have hvar : gaugeVarBack 2 = (4 : Fin 5) := rfl
  rw [hvar, y1GaugeRel5, MvPolynomial.pderiv_map]
  change y1GaugeSubst (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
    (MvPolynomial.pderiv (4 : Fin 5) (y1Rel2 ℓ))) = gaugeSmooth ℓ
  have hp : MvPolynomial.pderiv (4 : Fin 5) (y1Rel2 ℓ) =
      embed4to5 ℓ (smoothLocPoly ℓ) := by
    have hzero : MvPolynomial.pderiv (4 : Fin 5)
        (embed4to5 ℓ (smoothLocPoly ℓ)) = 0 :=
      pderiv_embed4to5_eq_zero_of_four ℓ (smoothLocPoly ℓ)
    simp [y1Rel2, hzero]
  rw [hp]
  rfl

theorem y1Gauge3Rel_two_eq (ℓ : ℕ) [NeZero ℓ] :
    y1Gauge3Rel ℓ 2 = MvPolynomial.X 2 * gaugeSmooth ℓ - 1 := by
  change y1GaugeSubst (y1GaugeRel5 ℓ 2) = MvPolynomial.X 2 * gaugeSmooth ℓ - 1
  rw [y1GaugeRel5]
  change y1GaugeSubst (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ) (y1Rel2 ℓ)) = _
  have hrel2 : y1Rel2 ℓ = MvPolynomial.X 4 * embed4to5 ℓ (smoothLocPoly ℓ) - 1 := rfl
  rw [hrel2]
  simp only [map_sub, map_mul, map_one, MvPolynomial.map_X, y1GaugeSubst_X4, gaugeSmooth]

theorem gaugeSmooth_eq (ℓ : ℕ) [NeZero ℓ] :
    gaugeSmooth ℓ = gaugeDisc ℓ * (2 * MvPolynomial.X 1) * gaugePsiX ℓ := by
  unfold gaugeSmooth gaugeDisc gaugePsiX
  have hfac : embed4to5 ℓ (smoothLocPoly ℓ) =
      embed4to5 ℓ (discPoly ℓ) *
        (embed4to5 ℓ (2 * MvPolynomial.X 3) *
          embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ))) := by
    simp [smoothLocPoly, jacDetPoly, map_mul]
  rw [hfac]
  have hmul : MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
      (embed4to5 ℓ (discPoly ℓ) *
        (embed4to5 ℓ (2 * MvPolynomial.X 3) *
          embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ)))) =
      MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ) (embed4to5 ℓ (discPoly ℓ)) *
        (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
          (embed4to5 ℓ (2 * MvPolynomial.X 3)) *
        MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
          (embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ)))) := by
    simp only [map_mul]
  rw [hmul]
  have h2y : MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
      (embed4to5 ℓ (2 * MvPolynomial.X 3)) = 2 * MvPolynomial.X 3 := by
    simp only [embed4to5]
    rw [map_mul, map_ofNat, MvPolynomial.rename_X]
    rw [map_mul, map_ofNat, MvPolynomial.map_X]
    rfl
  rw [h2y]
  simp only [map_mul, map_ofNat, y1GaugeSubst_X3]
  ring

private theorem isUnit_factor_left' {R : Type*} [CommRing R] {a b : R}
    (h : IsUnit (a * b)) : IsUnit a := by
  rcases h with ⟨u, hu⟩
  refine ⟨⟨a, b * ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · calc a * (b * ↑u⁻¹) = (a * b) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv
  · calc b * ↑u⁻¹ * a = (a * b) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv

private theorem isUnit_factor_right' {R : Type*} [CommRing R] {a b : R}
    (h : IsUnit (a * b)) : IsUnit b := by
  rcases h with ⟨u, hu⟩
  refine ⟨⟨b, a * ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · calc b * (a * ↑u⁻¹) = (a * b) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv
  · calc a * ↑u⁻¹ * b = (a * b) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv

theorem y1Gauge3_jacobiMatrix_det (ℓ : ℕ) [NeZero ℓ] :
    (y1Gauge3PreSubmersivePresentation ℓ).jacobiMatrix.det =
      (2 * MvPolynomial.X 1) * gaugePsiX ℓ * gaugeSmooth ℓ := by
  rw [Matrix.det_fin_three]
  rw [y1Gauge3_jacobiMatrix_01 ℓ, y1Gauge3_jacobiMatrix_20 ℓ,
    y1Gauge3_jacobiMatrix_21 ℓ, y1Gauge3_jacobiMatrix_00 ℓ,
    y1Gauge3_jacobiMatrix_11 ℓ, y1Gauge3_jacobiMatrix_22 ℓ]
  ring

theorem y1Gauge3PreSubmersivePresentation_jacobian_isUnit (ℓ : ℕ) [NeZero ℓ] :
    IsUnit (y1Gauge3PreSubmersivePresentation ℓ).jacobian := by
  let q : MvPolynomial (Fin 3) (Polynomial ℂ) →+* Y1GaugeModel ℓ :=
    Ideal.Quotient.mk (y1Gauge3Ideal ℓ)
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  let : Algebra (MvPolynomial (Fin 3) (Polynomial ℂ)) (Y1GaugeModel ℓ) :=
    (y1Gauge3Generators ℓ).instRing
  change IsUnit (algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) (Y1GaugeModel ℓ)
    (y1Gauge3PreSubmersivePresentation ℓ).jacobiMatrix.det)
  rw [(y1Gauge3Generators ℓ).algebraMap_eq]
  rw [show (MvPolynomial.aeval (y1Gauge3Generators ℓ).val) =
      Ideal.Quotient.mkₐ (Polynomial ℂ) (y1Gauge3Ideal ℓ) from
    y1Gauge3Generators_aeval_eq_mk ℓ]
  change IsUnit (q ((y1Gauge3PreSubmersivePresentation ℓ).jacobiMatrix.det))
  have hrel : q (y1Gauge3Rel ℓ 2) = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨2, rfl⟩)
  have hrel2 : y1Gauge3Rel ℓ 2 = MvPolynomial.X 2 * gaugeSmooth ℓ - 1 :=
    y1Gauge3Rel_two_eq ℓ
  rw [hrel2] at hrel
  simp only [map_sub, map_mul, map_one] at hrel
  have hu : q (MvPolynomial.X 2) * q (gaugeSmooth ℓ) = 1 := sub_eq_zero.mp hrel
  have hSunit : IsUnit (q (gaugeSmooth ℓ)) :=
    ⟨⟨q (gaugeSmooth ℓ), q (MvPolynomial.X 2), by rw [mul_comm, hu], hu⟩, rfl⟩
  have hSfac : q (gaugeSmooth ℓ) =
      q (gaugeDisc ℓ) * q (2 * MvPolynomial.X 1) * q (gaugePsiX ℓ) := by
    rw [gaugeSmooth_eq ℓ]
    simp only [map_mul]
  have hprod : IsUnit (q (gaugeDisc ℓ) * q (2 * MvPolynomial.X 1) * q (gaugePsiX ℓ)) := by
    rw [← hSfac]
    exact hSunit
  have hpsi : IsUnit (q (gaugePsiX ℓ)) := isUnit_factor_right' hprod
  have hdisc2y : IsUnit (q (gaugeDisc ℓ) * q (2 * MvPolynomial.X 1)) :=
    isUnit_factor_left' hprod
  have h2y : IsUnit (q (2 * MvPolynomial.X 1)) := isUnit_factor_right' hdisc2y
  rw [y1Gauge3_jacobiMatrix_det ℓ]
  simp only [map_mul]
  exact (h2y.mul hpsi).mul hSunit

noncomputable def y1Gauge3SubmersivePresentation (ℓ : ℕ) [NeZero ℓ] :
    Algebra.SubmersivePresentation (Polynomial ℂ) (Y1GaugeModel ℓ) (Fin 3) (Fin 3) :=
  Algebra.SubmersivePresentation.mk (y1Gauge3PreSubmersivePresentation ℓ)
    (y1Gauge3PreSubmersivePresentation_jacobian_isUnit ℓ)

theorem y1Gauge3_smooth (ℓ : ℕ) [NeZero ℓ] :
    Algebra.Smooth (Polynomial ℂ) (Y1GaugeModel ℓ) := by
  have hstd : Algebra.IsStandardSmooth (Polynomial ℂ) (Y1GaugeModel ℓ) :=
    (y1Gauge3SubmersivePresentation ℓ).isStandardSmooth
  have hring : (algebraMap (Polynomial ℂ) (Y1GaugeModel ℓ)).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  exact RingHom.smooth_algebraMap.mp (RingHom.IsStandardSmooth.smooth hring)

theorem y1Gauge3_flat (ℓ : ℕ) [NeZero ℓ] :
    Module.Flat (Polynomial ℂ) (Y1GaugeModel ℓ) :=
  @Algebra.Smooth.flat (Polynomial ℂ) (Y1GaugeModel ℓ) _ _ _ (y1Gauge3_smooth ℓ)

theorem y1Gauge3_isStandardSmoothDim0 (ℓ : ℕ) [NeZero ℓ] :
    Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial ℂ) (Y1GaugeModel ℓ) :=
  (y1Gauge3SubmersivePresentation ℓ).isStandardSmoothOfRelativeDimension (by
    unfold Algebra.Presentation.dimension
    simp)

theorem y1Gauge3_isReduced (ℓ : ℕ) [NeZero ℓ] : IsReduced (Y1GaugeModel ℓ) := by
  let K := FractionRing (Polynomial ℂ)
  let YK := K ⊗[Polynomial ℂ] Y1GaugeModel ℓ
  have hstd : RingHom.IsStandardSmoothOfRelativeDimension 0
      (algebraMap (Polynomial ℂ) (Y1GaugeModel ℓ)) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 0).mpr
      (y1Gauge3_isStandardSmoothDim0 ℓ)
  have hbase : RingHom.IsStandardSmoothOfRelativeDimension 0 (algebraMap K YK) :=
    (RingHom.isStandardSmoothOfRelativeDimension_isStableUnderBaseChange 0).tensorProduct K hstd
  have hstdK : Algebra.IsStandardSmoothOfRelativeDimension 0 K YK :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 0).mp hbase
  have hetaleK : Algebra.Etale K YK :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr hstdK
  have hformK : Algebra.FormallyUnramified K YK :=
    (Algebra.Etale.iff_formallyUnramified_and_smooth.mp hetaleK).1
  have hfpK : Algebra.FinitePresentation K YK :=
    @Algebra.IsStandardSmooth.finitePresentation K YK _ _ _
      (Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 0)
  have hftK : Algebra.FiniteType K YK := by
    rw [← RingHom.finiteType_algebraMap]
    exact RingHom.FiniteType.of_finitePresentation
      (RingHom.finitePresentation_algebraMap.mpr hfpK)
  have hessK : Algebra.EssFiniteType K YK := Algebra.EssFiniteType.of_finiteType K YK
  have hredK : IsReduced YK :=
    @Algebra.FormallyUnramified.isReduced_of_field K YK _ _ _ hformK hessK
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := Polynomial ℂ) (A := K)
        (B := Y1GaugeModel ℓ)) :=
    @Algebra.TensorProduct.includeRight_injective (Polynomial ℂ) K (Y1GaugeModel ℓ) _ _ _ _ _
      (y1Gauge3_flat ℓ) (IsFractionRing.injective (Polynomial ℂ) K)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight (R := Polynomial ℂ) (A := K)
      (B := Y1GaugeModel ℓ)) hinj

instance y1GaugeRing_complex_isReduced (ℓ : ℕ) [NeZero ℓ] :
    IsReduced (Y1GaugeComplex ℓ) := by
  have hred : IsReduced (Y1GaugeModel ℓ) := y1Gauge3_isReduced ℓ
  exact isReduced_of_injective (y1GaugeComplexEquivModel ℓ).toRingHom
    (y1GaugeComplexEquivModel ℓ).injective

/-! ### Moduli orbit-slicing completeness over `ℂ` -/

/-- Every nonzero discriminant pair `(A, B)` yields a `𝔾ₘ`-scaling onto the gauge slice
`A + B = 1`. -/
theorem exists_gm_scale_on_gauge_slice (A B : ℂ)
    (hΔ : -16 * (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) :
    ∃ u : ℂ, u ≠ 0 ∧ u ^ 4 * A + u ^ 6 * B = 1 := by
  let P : Polynomial ℂ :=
    Polynomial.C B * Polynomial.X ^ 6 + Polynomial.C A * Polynomial.X ^ 4 - 1
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_cases hA : A = 0
    · right
      intro hB
      apply hΔ
      rw [hA, hB]
      norm_num
    · exact Or.inl hA
  have hP0 : P ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [P] at h0
  have hcoeff4 : P.coeff 4 = A := by
    simp [P, Polynomial.coeff_one]
  have hcoeff6 : P.coeff 6 = B := by
    simp [P, Polynomial.coeff_one]
  have hdeg : 0 < P.degree := by
    have hpos : 0 < P.natDegree := by
      rcases hAB with hA | hB
      · have hle : 4 ≤ P.natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff4]; exact hA)
        omega
      · have hle : 6 ≤ P.natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff6]; exact hB)
        omega
    rw [Polynomial.degree_eq_natDegree hP0]
    exact_mod_cast hpos
  obtain ⟨u, hu⟩ := Complex.exists_root hdeg
  have hval : u ^ 4 * A + u ^ 6 * B = 1 := by
    have h := hu
    simp [P, Polynomial.IsRoot] at h
    linear_combination h
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hval
    norm_num at hval
  exact ⟨u, hu0, hval⟩

/-- On the gauge slice `A + B = 1`, the scaling stabilizer `{u : ℂ | u^4 A + u^6 B = 1}`
is finite and contained in an explicit finset of cardinal at most `6`. -/
theorem gm_stabilizer_finite (A B : ℂ) (hAB : A + B = 1) :
    ({u : ℂ | u ^ 4 * A + u ^ 6 * B = 1}).Finite ∧
      ∃ S : Finset ℂ, (∀ u, u ∈ S ↔ u ^ 4 * A + u ^ 6 * B = 1) ∧ S.card ≤ 6 := by
  let P : Polynomial ℂ :=
    Polynomial.C B * Polynomial.X ^ 6 + Polynomial.C A * Polynomial.X ^ 4 - 1
  have hABne : A ≠ 0 ∨ B ≠ 0 := by
    by_cases hA : A = 0
    · right
      intro hB
      rw [hA, hB] at hAB
      norm_num at hAB
    · exact Or.inl hA
  have hcoeff4 : P.coeff 4 = A := by
    simp [P, Polynomial.coeff_one]
  have hcoeff6 : P.coeff 6 = B := by
    simp [P, Polynomial.coeff_one]
  have hP0 : P ≠ 0 := by
    intro h
    have h4 : P.coeff 4 = 0 := by rw [h]; simp
    have h6 : P.coeff 6 = 0 := by rw [h]; simp
    rw [hcoeff4] at h4
    rw [hcoeff6] at h6
    rcases hABne with hA | hB
    · exact hA h4
    · exact hB h6
  have hnat : P.natDegree ≤ 6 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hN0 : N ≠ 0 := by omega
    have hN4 : N ≠ 4 := by omega
    have hN6 : N ≠ 6 := by omega
    simp [P, Polynomial.coeff_one, hN0, hN4, hN6]
  let S : Finset ℂ := P.roots.toFinset
  have hroot : ∀ u : ℂ, P.IsRoot u ↔ u ^ 4 * A + u ^ 6 * B = 1 := by
    intro u
    simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    constructor <;> intro h <;> linear_combination h
  have hmem : ∀ u : ℂ, u ∈ S ↔ u ^ 4 * A + u ^ 6 * B = 1 := by
    intro u
    rw [show u ∈ S ↔ u ∈ P.roots from Multiset.mem_toFinset]
    rw [Polynomial.mem_roots hP0]
    exact hroot u
  have hcard : S.card ≤ 6 := by
    calc
      S.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 6 := hnat
  have hfin : ({u : ℂ | u ^ 4 * A + u ^ 6 * B = 1} : Set ℂ).Finite := by
    have hset : ({u : ℂ | u ^ 4 * A + u ^ 6 * B = 1} : Set ℂ) = (S : Set ℂ) := by
      ext u
      exact (hmem u).symm
    rw [hset]
    exact S.finite_toSet
  exact ⟨hfin, S, hmem, hcard⟩

end ClassicalEllipticModular.Y1GaugeFixedCurve

#print axioms ClassicalEllipticModular.Y1GaugeFixedCurve.y1GaugeRing_isStandardSmoothOfRelativeDimension_one
#print axioms ClassicalEllipticModular.Y1GaugeFixedCurve.y1GaugeRing_complex_isReduced
#print axioms ClassicalEllipticModular.Y1GaugeFixedCurve.y1GaugeRingEquivQuot
#print axioms ClassicalEllipticModular.Y1GaugeFixedCurve.exists_gm_scale_on_gauge_slice
#print axioms ClassicalEllipticModular.Y1GaugeFixedCurve.gm_stabilizer_finite
#print axioms ClassicalEllipticModular.Rank3EllipticNet.sigmaNormProd_eq_zero_iff
