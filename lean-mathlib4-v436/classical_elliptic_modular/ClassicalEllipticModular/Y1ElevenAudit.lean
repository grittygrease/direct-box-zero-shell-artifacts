import ClassicalEllipticModular.ModularCurveY1Cleanup

open scoped TensorProduct
open ClassicalEllipticModular.ModularCurveY1General

namespace Y1ElevenAudit

private theorem isUnit_of_mul_eq_one_left_local {R : Type*} [CommRing R] {a b : R}
    (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm, h]⟩, rfl⟩

abbrev R11 : Type := baseRingZ16L 11

noncomputable def f11 : MvPolynomial (Fin 3) R11 :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2

noncomputable def g11 : MvPolynomial (Fin 3) R11 :=
  (2 * MvPolynomial.X 1 + 1) * MvPolynomial.X 2 - 1

noncomputable def rel11 : Fin 2 → MvPolynomial (Fin 3) R11 := ![f11, g11]

noncomputable def ideal11 : Ideal (MvPolynomial (Fin 3) R11) :=
  Ideal.span (Set.range rel11)

noncomputable abbrev CoordRing11 : Type :=
  let : CommRing (MvPolynomial (Fin 3) R11) := inferInstance
  MvPolynomial (Fin 3) R11 ⧸ ideal11

noncomputable instance coord11CommRing : CommRing CoordRing11 := by
  unfold CoordRing11
  let : CommRing (MvPolynomial (Fin 3) R11) := inferInstance
  exact Ideal.Quotient.commRing ideal11

noncomputable instance coord11Algebra : Algebra R11 CoordRing11 := by
  unfold CoordRing11
  let : CommRing (MvPolynomial (Fin 3) R11) := inferInstance
  exact Ideal.Quotient.algebra R11

private theorem coord11_aeval_eq_mk :
    MvPolynomial.aeval (fun i : Fin 3 =>
      Ideal.Quotient.mk ideal11 (MvPolynomial.X i)) =
      Ideal.Quotient.mkₐ R11 ideal11 := by
  ext i
  simp

private noncomputable def coord11Generators :
    Algebra.Generators R11 CoordRing11 (Fin 3) :=
  Algebra.Generators.ofSurjective
    (fun i : Fin 3 => Ideal.Quotient.mk ideal11 (MvPolynomial.X i))
    (by
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ideal11) x
      refine ⟨p, ?_⟩
      change MvPolynomial.aeval (fun i : Fin 3 =>
        Ideal.Quotient.mk ideal11 (MvPolynomial.X i)) p =
          Ideal.Quotient.mk ideal11 p
      rw [coord11_aeval_eq_mk]
      rfl)

private theorem coord11Generators_ker :
    coord11Generators.ker = ideal11 := by
  rw [Algebra.Generators.ker_eq_ker_aeval_val]
  have hval : (MvPolynomial.aeval coord11Generators.val :
      MvPolynomial (Fin 3) R11 →ₐ[R11] CoordRing11) =
      MvPolynomial.aeval (fun i : Fin 3 =>
        Ideal.Quotient.mk ideal11 (MvPolynomial.X i)) := rfl
  rw [hval, coord11_aeval_eq_mk]
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

private noncomputable def coord11Presentation :
    Algebra.Presentation R11 CoordRing11 (Fin 3) (Fin 2) :=
  Algebra.Presentation.mk coord11Generators rel11 (by
    show ideal11 = coord11Generators.ker
    exact coord11Generators_ker.symm)

private def coord11Map : Fin 2 → Fin 3 := ![1, 2]

private theorem coord11Map_injective : Function.Injective coord11Map := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [coord11Map] at h ⊢

private noncomputable def coord11PrePresentation :
    Algebra.PreSubmersivePresentation R11 CoordRing11 (Fin 3) (Fin 2) :=
  Algebra.PreSubmersivePresentation.mk coord11Presentation coord11Map coord11Map_injective

private lemma pderiv_natCast {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ) (n : ℕ) :
    MvPolynomial.pderiv i (n : MvPolynomial σ R) = 0 := by
  have hC : (n : MvPolynomial σ R) = MvPolynomial.C (n : R) :=
    (map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R) n).symm
  rw [hC, MvPolynomial.pderiv_C]

private theorem coord11Jac_00 :
    coord11PrePresentation.jacobiMatrix 0 0 = 2 * MvPolynomial.X 1 + 1 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 1 f11 = 2 * MvPolynomial.X 1 + 1
  have hX0 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 : MvPolynomial (Fin 3) R11) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)
  have hX1 : MvPolynomial.pderiv 1 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R11) = 1 :=
    MvPolynomial.pderiv_X_self 1
  have hpow1 : MvPolynomial.pderiv 1 (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) R11) =
      2 * MvPolynomial.X 1 := by
    rw [MvPolynomial.pderiv_pow, hX1, mul_one]
    simp
  have hpow03 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) R11) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  have hpow02 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) R11) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  rw [f11]
  simp only [map_add, map_sub, hpow1, hX1, hpow03, hpow02]
  ring

private theorem coord11Jac_01 :
    coord11PrePresentation.jacobiMatrix 0 1 = 2 * MvPolynomial.X 2 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 1 g11 = 2 * MvPolynomial.X 2
  have hlin : MvPolynomial.pderiv 1
      (2 * MvPolynomial.X 1 + 1 : MvPolynomial (Fin 3) R11) = 2 := by
    have h2 : MvPolynomial.pderiv 1 (2 : MvPolynomial (Fin 3) R11) = 0 := pderiv_natCast 1 2
    have h1 : MvPolynomial.pderiv 1 (1 : MvPolynomial (Fin 3) R11) = 0 :=
      MvPolynomial.pderiv_one
    have hX : MvPolynomial.pderiv 1 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R11) = 1 :=
      MvPolynomial.pderiv_X_self 1
    have hmul : MvPolynomial.pderiv 1
        (2 * MvPolynomial.X 1 : MvPolynomial (Fin 3) R11) =
        2 * MvPolynomial.pderiv 1 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R11) := by
      rw [MvPolynomial.pderiv_mul, h2, zero_mul, zero_add]
    rw [Derivation.map_add, hmul, hX, h1, mul_one, add_zero]
  have hX2 : MvPolynomial.pderiv 1 (MvPolynomial.X 2 : MvPolynomial (Fin 3) R11) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hg : MvPolynomial.pderiv 1 g11 =
      MvPolynomial.pderiv 1 (2 * MvPolynomial.X 1 + 1) * MvPolynomial.X 2 +
        (2 * MvPolynomial.X 1 + 1) * MvPolynomial.pderiv 1 (MvPolynomial.X 2) := by
    rw [g11, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_one, sub_zero]
  rw [hg, hlin, hX2]
  ring

private theorem coord11Jac_10 :
    coord11PrePresentation.jacobiMatrix 1 0 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 2 f11 = 0
  have hX0 : MvPolynomial.pderiv 2 (MvPolynomial.X 0 : MvPolynomial (Fin 3) R11) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)
  have hX1 : MvPolynomial.pderiv 2 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R11) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)
  have hpow1 : MvPolynomial.pderiv 2 (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) R11) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX1, mul_zero]
  have hpow03 : MvPolynomial.pderiv 2 (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) R11) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  have hpow02 : MvPolynomial.pderiv 2 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) R11) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  rw [f11]
  simp only [map_add, map_sub, hpow1, hX1, hpow03, hpow02]
  ring

private theorem coord11Jac_11 :
    coord11PrePresentation.jacobiMatrix 1 1 = 2 * MvPolynomial.X 1 + 1 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 2 g11 = 2 * MvPolynomial.X 1 + 1
  have hlin : MvPolynomial.pderiv 2
      (2 * MvPolynomial.X 1 + 1 : MvPolynomial (Fin 3) R11) = 0 := by
    have h2 : MvPolynomial.pderiv 2 (2 : MvPolynomial (Fin 3) R11) = 0 := pderiv_natCast 2 2
    have h1 : MvPolynomial.pderiv 2 (1 : MvPolynomial (Fin 3) R11) = 0 :=
      MvPolynomial.pderiv_one
    have hX : MvPolynomial.pderiv 2 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R11) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)
    have hmul : MvPolynomial.pderiv 2
        (2 * MvPolynomial.X 1 : MvPolynomial (Fin 3) R11) = 0 := by
      rw [MvPolynomial.pderiv_mul, h2, hX, zero_mul, mul_zero, add_zero]
    rw [Derivation.map_add, hmul, h1, add_zero]
  have hX2 : MvPolynomial.pderiv 2 (MvPolynomial.X 2 : MvPolynomial (Fin 3) R11) = 1 :=
    MvPolynomial.pderiv_X_self 2
  have hg : MvPolynomial.pderiv 2 g11 =
      MvPolynomial.pderiv 2 (2 * MvPolynomial.X 1 + 1) * MvPolynomial.X 2 +
        (2 * MvPolynomial.X 1 + 1) * MvPolynomial.pderiv 2 (MvPolynomial.X 2) := by
    rw [g11, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_one, sub_zero]
  rw [hg, hlin, hX2]
  ring

private theorem coord11Jac_det :
    coord11PrePresentation.jacobiMatrix.det = (2 * MvPolynomial.X 1 + 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [coord11Jac_00, coord11Jac_01, coord11Jac_10, coord11Jac_11]
  ring

private theorem coord11PrePresentation_jacobian_isUnit :
    IsUnit coord11PrePresentation.jacobian := by
  let q : MvPolynomial (Fin 3) R11 →+* CoordRing11 := Ideal.Quotient.mk ideal11
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  let : Algebra (MvPolynomial (Fin 3) R11) CoordRing11 := coord11Generators.instRing
  change IsUnit (algebraMap (MvPolynomial (Fin 3) R11) CoordRing11
    coord11PrePresentation.jacobiMatrix.det)
  rw [coord11Generators.algebraMap_eq]
  rw [show (MvPolynomial.aeval coord11Generators.val) =
      Ideal.Quotient.mkₐ R11 ideal11 from coord11_aeval_eq_mk]
  change IsUnit (q coord11PrePresentation.jacobiMatrix.det)
  have hrel : q (rel11 1) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨1, rfl⟩
  have hu : q (2 * MvPolynomial.X 1 + 1) * q (MvPolynomial.X 2) = 1 := by
    have h : q ((2 * MvPolynomial.X 1 + 1) * MvPolynomial.X 2 - 1) = 0 := by
      simpa [rel11, g11] using hrel
    simp only [map_sub, map_mul, map_one] at h
    exact sub_eq_zero.mp h
  have hunit : IsUnit (q (2 * MvPolynomial.X 1 + 1)) :=
    isUnit_of_mul_eq_one_left_local (R := CoordRing11) hu
  rw [coord11Jac_det]
  rw [map_pow]
  exact hunit.pow 2

private noncomputable def coord11SubmersivePresentation :
    Algebra.SubmersivePresentation R11 CoordRing11 (Fin 3) (Fin 2) :=
  Algebra.SubmersivePresentation.mk coord11PrePresentation
    coord11PrePresentation_jacobian_isUnit

theorem coord11_isStandardSmoothOfRelativeDimension_one :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R11 CoordRing11 :=
  coord11SubmersivePresentation.isStandardSmoothOfRelativeDimension (by
    unfold Algebra.Presentation.dimension
    simp)

noncomputable def cuspR : MvPolynomial (Fin 3) R11 :=
  (MvPolynomial.X 0 ^ 8 + 13 * MvPolynomial.X 0 ^ 7 - 10 * MvPolynomial.X 0 ^ 6
    - 13 * MvPolynomial.X 0 ^ 5 + 8 * MvPolynomial.X 0 ^ 4 + 3 * MvPolynomial.X 0 ^ 3
    - MvPolynomial.X 0 ^ 2)
  + (-MvPolynomial.X 0 ^ 7 + 8 * MvPolynomial.X 0 ^ 6 + 9 * MvPolynomial.X 0 ^ 5
    - 20 * MvPolynomial.X 0 ^ 4 - 6 * MvPolynomial.X 0 ^ 3 + 11 * MvPolynomial.X 0 ^ 2
    + 2 * MvPolynomial.X 0 - 1) * MvPolynomial.X 1

noncomputable def cuspPoly11 : MvPolynomial (Fin 3) R11 :=
  MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) * cuspR

noncomputable abbrev Y1LiteralRing11 : Type :=
  Localization.Away (Ideal.Quotient.mk ideal11 cuspPoly11)

theorem y1Literal_isStandardSmoothOfRelativeDimension_one :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R11 Y1LiteralRing11 := by
  have hloc : Algebra.IsStandardSmoothOfRelativeDimension 0 CoordRing11 Y1LiteralRing11 :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away
      (Ideal.Quotient.mk ideal11 cuspPoly11)
  letI : Algebra.IsStandardSmoothOfRelativeDimension 1 R11 CoordRing11 :=
    coord11_isStandardSmoothOfRelativeDimension_one
  letI : Algebra.IsStandardSmoothOfRelativeDimension 0 CoordRing11 Y1LiteralRing11 := hloc
  have h := Algebra.IsStandardSmoothOfRelativeDimension.trans
    (n := 1) (m := 0) (R := R11) (S := CoordRing11) (T := Y1LiteralRing11)
  simpa using h

end Y1ElevenAudit

#print axioms Y1ElevenAudit.coord11_isStandardSmoothOfRelativeDimension_one
#print axioms Y1ElevenAudit.y1Literal_isStandardSmoothOfRelativeDimension_one
