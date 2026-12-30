import Mathlib

/-!
# `Y₁(ℓ)` over `ℤ[1/6, 1/ℓ]`: smoothness, flatness, monodromy and specialization

This file formalizes the algebraic core of the classical modular curve `Y₁(ℓ)` over
`R_ℓ = ℤ[1/6, 1/ℓ]`: the universal affine Weierstrass modulus ring with a marked
`ℓ`-torsion point is presented by three equations in five variables with an explicit
unit Jacobian, hence is standard smooth, smooth, flat and of finite type.  We also
prove the complex Nullstellensatz used to specialize regular function relations
from `Y₁(ℓ)(ℂ)` to `Y₁(ℓ)(𝔽_p)`.
-/

open scoped TensorProduct
open Polynomial Matrix

namespace ClassicalEllipticModular.ModularCurveY1General

/-! ## 1. The base ring `ℤ[1/6, 1/ℓ]` and reduction homomorphisms -/

/-- The base ring `ℤ[1/6, 1/ℓ]`. -/
abbrev baseRingZ16L (ℓ : ℕ) : Type := Localization.Away ((6 * ℓ : ℕ) : ℤ)

noncomputable instance baseRingZ16LRing (ℓ : ℕ) : Ring (baseRingZ16L ℓ) :=
  (inferInstance : CommRing (baseRingZ16L ℓ)).toRing

theorem isUnit_two_baseRingZ16L (ℓ : ℕ) : IsUnit (2 : baseRingZ16L ℓ) := by
  have hdiv : (2 : ℤ) ∣ ((6 * ℓ : ℕ) : ℤ) := by
    refine ⟨((3 * ℓ : ℕ) : ℤ), ?_⟩
    push_cast
    ring
  have h : IsUnit (algebraMap ℤ (baseRingZ16L ℓ) (2 : ℤ)) :=
    IsLocalization.Away.isUnit_of_dvd (x := ((6 * ℓ : ℕ) : ℤ)) (r := (2 : ℤ)) hdiv
  simpa using h

theorem isUnit_three_baseRingZ16L (ℓ : ℕ) : IsUnit (3 : baseRingZ16L ℓ) := by
  have hdiv : (3 : ℤ) ∣ ((6 * ℓ : ℕ) : ℤ) := by
    refine ⟨((2 * ℓ : ℕ) : ℤ), ?_⟩
    push_cast
    ring
  have h : IsUnit (algebraMap ℤ (baseRingZ16L ℓ) (3 : ℤ)) :=
    IsLocalization.Away.isUnit_of_dvd (x := ((6 * ℓ : ℕ) : ℤ)) (r := (3 : ℤ)) hdiv
  simpa using h

theorem isUnit_six_baseRingZ16L (ℓ : ℕ) : IsUnit (6 : baseRingZ16L ℓ) := by
  have hdiv : (6 : ℤ) ∣ ((6 * ℓ : ℕ) : ℤ) := by
    refine ⟨(ℓ : ℤ), ?_⟩
    push_cast
    ring
  have h : IsUnit (algebraMap ℤ (baseRingZ16L ℓ) (6 : ℤ)) :=
    IsLocalization.Away.isUnit_of_dvd (x := ((6 * ℓ : ℕ) : ℤ)) (r := (6 : ℤ)) hdiv
  simpa using h

theorem isUnit_ell_baseRingZ16L (ℓ : ℕ) (_hℓ : ℓ ≠ 0) : IsUnit (ℓ : baseRingZ16L ℓ) := by
  have hdiv : (ℓ : ℤ) ∣ ((6 * ℓ : ℕ) : ℤ) := by
    refine ⟨6, ?_⟩
    push_cast
    ring
  have h : IsUnit (algebraMap ℤ (baseRingZ16L ℓ) (ℓ : ℤ)) :=
    IsLocalization.Away.isUnit_of_dvd (x := ((6 * ℓ : ℕ) : ℤ)) (r := (ℓ : ℤ)) hdiv
  simpa using h

theorem isUnit_six_mul_intCast_complex (ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    IsUnit ((Int.castRingHom ℂ) ((6 * ℓ : ℕ) : ℤ)) := by
  rw [isUnit_iff_ne_zero]
  change ((6 * ℓ : ℕ) : ℂ) ≠ 0
  exact_mod_cast (Nat.mul_ne_zero (by norm_num) hℓ)

/-- The ring homomorphism `ℤ[1/6, 1/ℓ] → ℂ`. -/
noncomputable def baseRingZ16LToComplex (ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    baseRingZ16L ℓ →+* ℂ :=
  IsLocalization.Away.lift ((6 * ℓ : ℕ) : ℤ) (g := Int.castRingHom ℂ)
    (isUnit_six_mul_intCast_complex ℓ hℓ)

noncomputable instance baseRingZ16LAlgebraComplex (ℓ : ℕ) [NeZero ℓ] :
    Algebra (baseRingZ16L ℓ) ℂ :=
  (baseRingZ16LToComplex ℓ NeZero.out).toAlgebra

theorem baseRingZ16L_to_complex_injective (ℓ : ℕ) [NeZero ℓ] :
    Function.Injective (algebraMap (baseRingZ16L ℓ) ℂ) := by
  have hmap : (algebraMap (baseRingZ16L ℓ) ℂ) =
      baseRingZ16LToComplex ℓ NeZero.out := by
    rw [RingHom.algebraMap_toAlgebra]
  rw [hmap]
  intro a b hab
  have key : ∀ (n : ℤ),
      baseRingZ16LToComplex ℓ NeZero.out (algebraMap ℤ (baseRingZ16L ℓ) n) = (n : ℂ) := by
    intro n
    exact IsLocalization.Away.lift_eq (x := ((6 * ℓ : ℕ) : ℤ))
      (g := Int.castRingHom ℂ) (isUnit_six_mul_intCast_complex ℓ NeZero.out) n
  have hsec := IsLocalization.Away.sec_spec (S := baseRingZ16L ℓ) ((6 * ℓ : ℕ) : ℤ) (a - b)
  have hsec' := congrArg (baseRingZ16LToComplex ℓ NeZero.out) hsec
  simp only [map_mul, map_sub, hab, sub_self, zero_mul, key] at hsec'
  have hint : (IsLocalization.Away.sec ((6 * ℓ : ℕ) : ℤ) (a - b)).1 = 0 := by
    apply Int.cast_injective (α := ℂ)
    simpa using hsec'.symm
  have hunit : IsUnit (algebraMap ℤ (baseRingZ16L ℓ)
      (((6 * ℓ : ℕ) : ℤ) ^
        (IsLocalization.Away.sec ((6 * ℓ : ℕ) : ℤ) (a - b)).2)) := by
    have hpow : IsUnit ((algebraMap ℤ (baseRingZ16L ℓ)) ((6 * ℓ : ℕ) : ℤ) ^
        (IsLocalization.Away.sec ((6 * ℓ : ℕ) : ℤ) (a - b)).2) :=
      IsLocalization.Away.algebraMap_pow_isUnit (x := ((6 * ℓ : ℕ) : ℤ))
        (IsLocalization.Away.sec ((6 * ℓ : ℕ) : ℤ) (a - b)).2
    simpa using hpow
  have hz : (a - b) * algebraMap ℤ (baseRingZ16L ℓ)
      (((6 * ℓ : ℕ) : ℤ) ^
        (IsLocalization.Away.sec ((6 * ℓ : ℕ) : ℤ) (a - b)).2) = 0 := by
    rw [hsec, hint, map_zero]
  exact sub_eq_zero.mp ((IsUnit.mul_left_eq_zero hunit).mp hz)

theorem isUnit_six_mul_intCast_zmod (ℓ p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (hℓ : ℓ.Prime) : IsUnit ((Int.castRingHom (ZMod p)) ((6 * ℓ : ℕ) : ℤ)) := by
  rw [isUnit_iff_ne_zero]
  have hcast : (Int.castRingHom (ZMod p)) ((6 * ℓ : ℕ) : ℤ) = ((6 * ℓ : ℕ) : ZMod p) := by
    simp
  rw [hcast]
  intro hzero
  rw [ZMod.natCast_eq_zero_iff] at hzero
  have hpprime : p.Prime := Fact.out
  rcases hpprime.dvd_mul.mp hzero with h6 | hℓp
  · have h2 : p ∣ 2 * 3 := by simpa using h6
    rcases hpprime.dvd_mul.mp h2 with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
    · have := Nat.le_of_dvd (by norm_num) h3
      omega
  · have hp1 : p ≠ 1 := by omega
    have : ℓ = p := (hℓ.dvd_iff_eq hp1).mp hℓp
    exact hpℓ this.symm

/-- The reduction homomorphism `ℤ[1/6, 1/ℓ] → 𝔽_p` for primes `p ≥ 5` with `p ≠ ℓ`. -/
noncomputable def reductionModP (ℓ p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (hℓ : ℓ.Prime) : baseRingZ16L ℓ →+* ZMod p :=
  IsLocalization.Away.lift ((6 * ℓ : ℕ) : ℤ) (g := Int.castRingHom (ZMod p))
    (isUnit_six_mul_intCast_zmod ℓ p hp5 hpℓ hℓ)

theorem reductionModP_algebraMap (ℓ p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (hℓ : ℓ.Prime) (n : ℤ) :
    reductionModP ℓ p hp5 hpℓ hℓ (algebraMap ℤ (baseRingZ16L ℓ) n) = (n : ZMod p) :=
  IsLocalization.Away.lift_eq (x := ((6 * ℓ : ℕ) : ℤ)) (g := Int.castRingHom (ZMod p))
    (isUnit_six_mul_intCast_zmod ℓ p hp5 hpℓ hℓ) n

/-- Flat base change along an injective map remains injective on the right factor. -/
theorem flat_baseChange_complex_injective (ℓ : ℕ) [NeZero ℓ] (S : Type*)
    [CommRing S] [Algebra (baseRingZ16L ℓ) S] [Module.Flat (baseRingZ16L ℓ) S] :
    Function.Injective (Algebra.TensorProduct.includeRight :
      S →ₐ[baseRingZ16L ℓ] ℂ ⊗[baseRingZ16L ℓ] S) :=
  Algebra.TensorProduct.includeRight_injective (A := ℂ) (B := S)
    (baseRingZ16L_to_complex_injective ℓ)

/-! ## 2. The universal rigid Weierstrass modulus ring `Y₁RigidRing ℓ` -/

/-- The universal short Weierstrass curve `y² = x³ + A x + B` over `R_ℓ[A,B]`. -/
noncomputable def univShortCurve (ℓ : ℕ) :
    WeierstrassCurve (MvPolynomial (Fin 2) (baseRingZ16L ℓ)) :=
  ⟨0, 0, 0, MvPolynomial.X 0, MvPolynomial.X 1⟩

/-- The `ℓ`-division polynomial in the three variables `(A, B, x)`. -/
noncomputable def psi3 (ℓ : ℕ) : MvPolynomial (Fin 3) (baseRingZ16L ℓ) :=
  Polynomial.eval₂
    (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3))).toRingHom
    (MvPolynomial.X 2)
    ((univShortCurve ℓ).preΨ (ℓ : ℤ))

/-- The `ℓ`-division polynomial in the four variables `(A, B, x, y)` (independent of `y`). -/
noncomputable def psiEllPoly (ℓ : ℕ) : MvPolynomial (Fin 4) (baseRingZ16L ℓ) :=
  MvPolynomial.rename (Fin.castLE (by decide : 3 ≤ 4)) (psi3 ℓ)

/-- The Weierstrass equation `y² - x³ - A x - B`. -/
noncomputable def curveRel (ℓ : ℕ) : MvPolynomial (Fin 4) (baseRingZ16L ℓ) :=
  MvPolynomial.X 3 ^ 2 - MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 2
    - MvPolynomial.X 1

/-- The discriminant `Δ = -16 (4 A³ + 27 B²)`. -/
noncomputable def discPoly (ℓ : ℕ) : MvPolynomial (Fin 4) (baseRingZ16L ℓ) :=
  -16 * (4 * MvPolynomial.X 0 ^ 3 + 27 * MvPolynomial.X 1 ^ 2)

/-- The `x`-Jacobian minor `2 y · ∂ψ/∂x`. -/
noncomputable def jacDetPoly (ℓ : ℕ) : MvPolynomial (Fin 4) (baseRingZ16L ℓ) :=
  (2 * MvPolynomial.X 3) * MvPolynomial.pderiv 2 (psiEllPoly ℓ)

/-- The product `Δ · 2 y · ∂ψ/∂x` inverted in the rigid moduli ring. -/
noncomputable def smoothLocPoly (ℓ : ℕ) : MvPolynomial (Fin 4) (baseRingZ16L ℓ) :=
  discPoly ℓ * jacDetPoly ℓ

/-- Embedding the four variables `(A, B, x, y)` into the five variables `(A, B, x, y, t)`. -/
noncomputable def embed4to5 (ℓ : ℕ) :
    MvPolynomial (Fin 4) (baseRingZ16L ℓ) →ₐ[baseRingZ16L ℓ]
      MvPolynomial (Fin 5) (baseRingZ16L ℓ) :=
  MvPolynomial.rename (Fin.castLE (by decide : 4 ≤ 5))

noncomputable def y1Rel0 (ℓ : ℕ) : MvPolynomial (Fin 5) (baseRingZ16L ℓ) :=
  embed4to5 ℓ (curveRel ℓ)

noncomputable def y1Rel1 (ℓ : ℕ) : MvPolynomial (Fin 5) (baseRingZ16L ℓ) :=
  embed4to5 ℓ (psiEllPoly ℓ)

noncomputable def y1Rel2 (ℓ : ℕ) : MvPolynomial (Fin 5) (baseRingZ16L ℓ) :=
  MvPolynomial.X 4 * embed4to5 ℓ (smoothLocPoly ℓ) - 1

noncomputable def y1Rel (ℓ : ℕ) : Fin 3 → MvPolynomial (Fin 5) (baseRingZ16L ℓ) :=
  ![y1Rel0 ℓ, y1Rel1 ℓ, y1Rel2 ℓ]

noncomputable def y1Ideal (ℓ : ℕ) : Ideal (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) :=
  Ideal.span (Set.range (y1Rel ℓ))

/-- The universal rigid moduli ring over `R_ℓ`: five variables, three relations. -/
noncomputable abbrev Y1RigidRing (ℓ : ℕ) : Type :=
  let : CommRing (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) := inferInstance
  MvPolynomial (Fin 5) (baseRingZ16L ℓ) ⧸ y1Ideal ℓ

noncomputable instance y1RigidRingCommRing (ℓ : ℕ) : CommRing (Y1RigidRing ℓ) := by
  unfold Y1RigidRing
  let : CommRing (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) := inferInstance
  exact Ideal.Quotient.commRing (y1Ideal ℓ)

noncomputable instance y1RigidRingAlgebra (ℓ : ℕ) :
    Algebra (baseRingZ16L ℓ) (Y1RigidRing ℓ) := by
  unfold Y1RigidRing
  let : CommRing (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) := inferInstance
  exact Ideal.Quotient.algebra (baseRingZ16L ℓ)

theorem y1Generators_aeval_eq_mk (ℓ : ℕ) :
    MvPolynomial.aeval (fun i : Fin 5 =>
      Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) =
      Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1Ideal ℓ) := by
  ext i
  simp

noncomputable def y1Generators (ℓ : ℕ) :
    Algebra.Generators (baseRingZ16L ℓ) (Y1RigidRing ℓ) (Fin 5) :=
  Algebra.Generators.ofSurjective
    (fun i : Fin 5 => Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i))
    (by
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1Ideal ℓ) x
      refine ⟨p, ?_⟩
      change MvPolynomial.aeval (fun i : Fin 5 =>
        Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) p = Ideal.Quotient.mk (y1Ideal ℓ) p
      rw [y1Generators_aeval_eq_mk]
      rfl)

theorem y1Generators_ker (ℓ : ℕ) :
    (y1Generators ℓ).ker = y1Ideal ℓ := by
  rw [Algebra.Generators.ker_eq_ker_aeval_val]
  have hval : (MvPolynomial.aeval (y1Generators ℓ).val :
      MvPolynomial (Fin 5) (baseRingZ16L ℓ) →ₐ[baseRingZ16L ℓ] Y1RigidRing ℓ) =
      MvPolynomial.aeval (fun i : Fin 5 =>
        Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) := rfl
  rw [hval, y1Generators_aeval_eq_mk ℓ]
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

def y1Map : Fin 3 → Fin 5 := ![3, 2, 4]

theorem y1Map_injective : Function.Injective y1Map := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [y1Map] at h ⊢

noncomputable def y1Presentation (ℓ : ℕ) :
    Algebra.Presentation (baseRingZ16L ℓ) (Y1RigidRing ℓ) (Fin 5) (Fin 3) :=
  Algebra.Presentation.mk (y1Generators ℓ) (y1Rel ℓ) (by
    show y1Ideal ℓ = (y1Generators ℓ).ker
    exact (y1Generators_ker ℓ).symm)

noncomputable def y1PreSubmersivePresentation (ℓ : ℕ) :
    Algebra.PreSubmersivePresentation (baseRingZ16L ℓ) (Y1RigidRing ℓ) (Fin 5) (Fin 3) :=
  Algebra.PreSubmersivePresentation.mk (y1Presentation ℓ) y1Map y1Map_injective

theorem pderiv_rename_eq_zero_of_notMem_range {σ τ : Type*} {R : Type*} [CommSemiring R]
    [DecidableEq τ] (f : σ → τ) (j : τ) (hj : ∀ i, f i ≠ j) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv j (MvPolynomial.rename f p) = 0 := by
  refine MvPolynomial.induction_on (motive := fun q =>
    MvPolynomial.pderiv j (MvPolynomial.rename f q) = 0) p ?_ ?_ ?_
  · intro a
    simp
  · intro p q hp hq
    simp [hp, hq]
  · intro p n hp
    have hX : MvPolynomial.pderiv j
        (MvPolynomial.X (f n) : MvPolynomial τ R) = 0 :=
      MvPolynomial.pderiv_X_of_ne (hj n)
    rw [map_mul, MvPolynomial.rename_X]
    simp [hp, hX]

theorem pderiv_psiEllPoly_three (ℓ : ℕ) :
    MvPolynomial.pderiv (3 : Fin 4) (psiEllPoly ℓ) = 0 := by
  exact pderiv_rename_eq_zero_of_notMem_range (R := baseRingZ16L ℓ)
    (f := Fin.castLE (by decide : 3 ≤ 4)) (j := (3 : Fin 4))
    (by
      intro i
      fin_cases i <;> decide) (psi3 ℓ)

theorem pderiv_embed4to5_eq (ℓ : ℕ) (i : Fin 4)
    (p : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) :
    MvPolynomial.pderiv (Fin.castLE (by decide : 4 ≤ 5) i) (embed4to5 ℓ p) =
      embed4to5 ℓ (MvPolynomial.pderiv i p) :=
  MvPolynomial.pderiv_rename (Fin.castLE_injective (by decide : 4 ≤ 5)) i p

theorem pderiv_embed4to5_eq_zero_of_four (ℓ : ℕ)
    (p : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) :
    MvPolynomial.pderiv (4 : Fin 5) (embed4to5 ℓ p) = 0 := by
  exact pderiv_rename_eq_zero_of_notMem_range (R := baseRingZ16L ℓ)
    (f := Fin.castLE (by decide : 4 ≤ 5)) (j := (4 : Fin 5))
    (by
      intro i
      fin_cases i <;> decide) p

theorem jacobiMatrix_00 (ℓ : ℕ) :
    (y1PreSubmersivePresentation ℓ).jacobiMatrix 0 0 =
      embed4to5 ℓ (2 * MvPolynomial.X 3) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (Fin.castLE (by decide : 4 ≤ 5) (3 : Fin 4))
    (embed4to5 ℓ (curveRel ℓ)) = embed4to5 ℓ (2 * MvPolynomial.X 3)
  rw [pderiv_embed4to5_eq]
  have hp : MvPolynomial.pderiv (3 : Fin 4) (curveRel ℓ) = 2 * MvPolynomial.X 3 := by
    simp [curveRel]
  rw [hp]

theorem jacobiMatrix_01 (ℓ : ℕ) :
    (y1PreSubmersivePresentation ℓ).jacobiMatrix 0 1 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (Fin.castLE (by decide : 4 ≤ 5) (3 : Fin 4))
    (embed4to5 ℓ (psiEllPoly ℓ)) = 0
  rw [pderiv_embed4to5_eq, pderiv_psiEllPoly_three]
  simp

theorem jacobiMatrix_11 (ℓ : ℕ) :
    (y1PreSubmersivePresentation ℓ).jacobiMatrix 1 1 =
      embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (Fin.castLE (by decide : 4 ≤ 5) (2 : Fin 4))
    (embed4to5 ℓ (psiEllPoly ℓ)) = _
  rw [pderiv_embed4to5_eq]

theorem jacobiMatrix_20 (ℓ : ℕ) :
    (y1PreSubmersivePresentation ℓ).jacobiMatrix 2 0 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (4 : Fin 5) (y1Rel0 ℓ) = 0
  exact pderiv_embed4to5_eq_zero_of_four ℓ (curveRel ℓ)

theorem jacobiMatrix_21 (ℓ : ℕ) :
    (y1PreSubmersivePresentation ℓ).jacobiMatrix 2 1 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (4 : Fin 5) (y1Rel1 ℓ) = 0
  exact pderiv_embed4to5_eq_zero_of_four ℓ (psiEllPoly ℓ)

theorem jacobiMatrix_22 (ℓ : ℕ) :
    (y1PreSubmersivePresentation ℓ).jacobiMatrix 2 2 =
      embed4to5 ℓ (smoothLocPoly ℓ) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv (4 : Fin 5) (y1Rel2 ℓ) = _
  have hzero : MvPolynomial.pderiv (4 : Fin 5) (embed4to5 ℓ (smoothLocPoly ℓ)) = 0 :=
    pderiv_embed4to5_eq_zero_of_four ℓ (smoothLocPoly ℓ)
  simp [y1Rel2, hzero]

theorem jacobiMatrix_det (ℓ : ℕ) :
    (y1PreSubmersivePresentation ℓ).jacobiMatrix.det =
      embed4to5 ℓ (2 * MvPolynomial.X 3) *
        (embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ))) *
        (embed4to5 ℓ (smoothLocPoly ℓ)) := by
  rw [Matrix.det_fin_three]
  simp [jacobiMatrix_00, jacobiMatrix_01, jacobiMatrix_11, jacobiMatrix_20,
    jacobiMatrix_21, jacobiMatrix_22]

theorem y1PreSubmersivePresentation_jacobian_isUnit (ℓ : ℕ) :
    IsUnit (y1PreSubmersivePresentation ℓ).jacobian := by
  let q : MvPolynomial (Fin 5) (baseRingZ16L ℓ) →+* Y1RigidRing ℓ :=
    Ideal.Quotient.mk (y1Ideal ℓ)
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  let : Algebra (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) (Y1RigidRing ℓ) :=
    (y1Generators ℓ).instRing
  change IsUnit (algebraMap (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) (Y1RigidRing ℓ)
    (y1PreSubmersivePresentation ℓ).jacobiMatrix.det)
  rw [(y1Generators ℓ).algebraMap_eq]
  rw [show (MvPolynomial.aeval (y1Generators ℓ).val) =
      Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1Ideal ℓ) from
    y1Generators_aeval_eq_mk ℓ]
  change IsUnit (q ((y1PreSubmersivePresentation ℓ).jacobiMatrix.det))
  have hrel : q (y1Rel2 ℓ) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨2, rfl⟩
  have hu : q (MvPolynomial.X 4) * q (embed4to5 ℓ (smoothLocPoly ℓ)) = 1 := by
    have h := hrel
    simp only [y1Rel2, map_sub, map_mul, map_one] at h
    exact sub_eq_zero.mp h
  let J : Y1RigidRing ℓ := q (embed4to5 ℓ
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
  have hqdet : q ((y1PreSubmersivePresentation ℓ).jacobiMatrix.det) =
      J * q (embed4to5 ℓ (smoothLocPoly ℓ)) := by
    rw [jacobiMatrix_det]
    simp only [map_mul, J]
  rw [hqdet]
  exact hunitJ.mul hunitE

noncomputable def y1SubmersivePresentation (ℓ : ℕ) :
    Algebra.SubmersivePresentation (baseRingZ16L ℓ) (Y1RigidRing ℓ) (Fin 5) (Fin 3) :=
  Algebra.SubmersivePresentation.mk (y1PreSubmersivePresentation ℓ)
    (y1PreSubmersivePresentation_jacobian_isUnit ℓ)

theorem y1RigidRing_isStandardSmooth (ℓ : ℕ) :
    Algebra.IsStandardSmooth (baseRingZ16L ℓ) (Y1RigidRing ℓ) :=
  (y1SubmersivePresentation ℓ).isStandardSmooth

theorem y1RigidRing_smooth (ℓ : ℕ) :
    Algebra.Smooth (baseRingZ16L ℓ) (Y1RigidRing ℓ) := by
  have hstd := y1RigidRing_isStandardSmooth ℓ
  have hring : (algebraMap (baseRingZ16L ℓ) (Y1RigidRing ℓ)).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  exact RingHom.smooth_algebraMap.mp (RingHom.IsStandardSmooth.smooth hring)

theorem y1RigidRing_flat (ℓ : ℕ) :
    Module.Flat (baseRingZ16L ℓ) (Y1RigidRing ℓ) := by
  exact @Algebra.Smooth.flat (baseRingZ16L ℓ) (Y1RigidRing ℓ) _ _ _
    (y1RigidRing_smooth ℓ)

theorem y1RigidRing_finiteType (ℓ : ℕ) :
    Algebra.FiniteType (baseRingZ16L ℓ) (Y1RigidRing ℓ) := by
  have hsurj : Function.Surjective
      (Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1Ideal ℓ)) := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1Ideal ℓ) x
    exact ⟨p, rfl⟩
  exact Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1Ideal ℓ)) hsurj

theorem y1RigidRing_baseChange_complex_injective (ℓ : ℕ) [NeZero ℓ] :
    Function.Injective (Algebra.TensorProduct.includeRight :
      Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ) :=
  @flat_baseChange_complex_injective ℓ _ (Y1RigidRing ℓ) _ _ (y1RigidRing_flat ℓ)

/-! ## 3. Unconditional smoothness, flatness and geometric connectedness of `Y₁(5)` and `Y₁(7)` -/

noncomputable def delta5Poly : Polynomial (baseRingZ16L 5) :=
  Polynomial.X ^ 5 * (Polynomial.X ^ 2 - 11 * Polynomial.X - 1)

noncomputable abbrev Y1_5_Ring : Type := Localization.Away delta5Poly

noncomputable def delta7Poly : Polynomial (baseRingZ16L 7) :=
  Polynomial.X ^ 7 * (Polynomial.X - 1) ^ 7 *
    (Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 + 5 * Polynomial.X + 1)

noncomputable abbrev Y1_7_Ring : Type := Localization.Away delta7Poly

private theorem polynomial_isStandardSmooth (R : Type*) [CommRing R] :
    Algebra.IsStandardSmooth R (Polynomial R) :=
  @Algebra.IsStandardSmooth.of_algEquiv R (MvPolynomial (Fin 1) R) _ _ _
    (Polynomial R) _ _ (MvPolynomial.uniqueAlgEquiv R (Fin 1))
    (Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial (R := R) (ι := Fin 1)).isStandardSmooth

private theorem polynomial_finiteType (R : Type*) [CommRing R] :
    Algebra.FiniteType R (Polynomial R) :=
  Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr
    ⟨1, (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom,
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).surjective⟩

private theorem localizationAway_finiteType {R : Type*} [CommRing R]
    (S : Type*) [CommRing S] [Algebra R S] (r : R) [IsLocalization.Away r S] :
    Algebra.FiniteType R S := by
  have hfg : Monoid.FG ↥(Submonoid.powers r) :=
    (Monoid.fg_iff_submonoid_fg (Submonoid.powers r)).mpr (Submonoid.powers_fg r)
  exact @IsLocalization.finiteType_of_monoid_fg R _ (Submonoid.powers r) S _ _ _ hfg

theorem y1_5_smooth : Algebra.Smooth (baseRingZ16L 5) Y1_5_Ring := by
  have h1 : Algebra.IsStandardSmooth (baseRingZ16L 5) (Polynomial (baseRingZ16L 5)) :=
    polynomial_isStandardSmooth (baseRingZ16L 5)
  have h2 : Algebra.IsStandardSmooth (Polynomial (baseRingZ16L 5)) Y1_5_Ring :=
    Algebra.IsStandardSmooth.localization_away (R := Polynomial (baseRingZ16L 5)) delta5Poly
  have hstd : Algebra.IsStandardSmooth (baseRingZ16L 5) Y1_5_Ring :=
    @Algebra.IsStandardSmooth.trans (baseRingZ16L 5) (Polynomial (baseRingZ16L 5))
      _ _ _ Y1_5_Ring _ _ _ _ h1 h2
  have hring : (algebraMap (baseRingZ16L 5) Y1_5_Ring).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  exact RingHom.smooth_algebraMap.mp (RingHom.IsStandardSmooth.smooth hring)

theorem y1_5_flat : Module.Flat (baseRingZ16L 5) Y1_5_Ring :=
  @Algebra.Smooth.flat (baseRingZ16L 5) Y1_5_Ring _ _ _ y1_5_smooth

theorem y1_5_finiteType : Algebra.FiniteType (baseRingZ16L 5) Y1_5_Ring := by
  have h1 : Algebra.FiniteType (baseRingZ16L 5) (Polynomial (baseRingZ16L 5)) :=
    polynomial_finiteType (baseRingZ16L 5)
  have h2 : Algebra.FiniteType (Polynomial (baseRingZ16L 5)) Y1_5_Ring :=
    localizationAway_finiteType Y1_5_Ring delta5Poly
  exact @Algebra.FiniteType.trans (baseRingZ16L 5) (Polynomial (baseRingZ16L 5))
    Y1_5_Ring _ _ _ _ _ _ _ h1 h2

theorem y1_7_smooth : Algebra.Smooth (baseRingZ16L 7) Y1_7_Ring := by
  have h1 : Algebra.IsStandardSmooth (baseRingZ16L 7) (Polynomial (baseRingZ16L 7)) :=
    polynomial_isStandardSmooth (baseRingZ16L 7)
  have h2 : Algebra.IsStandardSmooth (Polynomial (baseRingZ16L 7)) Y1_7_Ring :=
    Algebra.IsStandardSmooth.localization_away (R := Polynomial (baseRingZ16L 7)) delta7Poly
  have hstd : Algebra.IsStandardSmooth (baseRingZ16L 7) Y1_7_Ring :=
    @Algebra.IsStandardSmooth.trans (baseRingZ16L 7) (Polynomial (baseRingZ16L 7))
      _ _ _ Y1_7_Ring _ _ _ _ h1 h2
  have hring : (algebraMap (baseRingZ16L 7) Y1_7_Ring).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  exact RingHom.smooth_algebraMap.mp (RingHom.IsStandardSmooth.smooth hring)

theorem y1_7_flat : Module.Flat (baseRingZ16L 7) Y1_7_Ring :=
  @Algebra.Smooth.flat (baseRingZ16L 7) Y1_7_Ring _ _ _ y1_7_smooth

theorem y1_7_finiteType : Algebra.FiniteType (baseRingZ16L 7) Y1_7_Ring := by
  have h1 : Algebra.FiniteType (baseRingZ16L 7) (Polynomial (baseRingZ16L 7)) :=
    polynomial_finiteType (baseRingZ16L 7)
  have h2 : Algebra.FiniteType (Polynomial (baseRingZ16L 7)) Y1_7_Ring :=
    localizationAway_finiteType Y1_7_Ring delta7Poly
  exact @Algebra.FiniteType.trans (baseRingZ16L 7) (Polynomial (baseRingZ16L 7))
    Y1_7_Ring _ _ _ _ _ _ _ h1 h2

private lemma uniqueAlgEquiv_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (q : MvPolynomial (Fin 1) R) :
    MvPolynomial.uniqueAlgEquiv S (Fin 1) (MvPolynomial.map f q) =
      (MvPolynomial.uniqueAlgEquiv R (Fin 1) q).map f := by
  ext n
  rw [MvPolynomial.coeff_uniqueAlgEquiv, Polynomial.coeff_map,
    MvPolynomial.coeff_map, MvPolynomial.coeff_uniqueAlgEquiv]

private noncomputable def tensorPolynomialEquiv (R k : Type*) [CommRing R] [CommRing k]
    [Algebra R k] : k ⊗[R] Polynomial R ≃ₐ[k] Polynomial k :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k)
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm).trans
    ((MvPolynomial.algebraTensorAlgEquiv (R := R) (σ := Fin 1) k).trans
      (MvPolynomial.uniqueAlgEquiv k (Fin 1)))

private lemma tensorPolynomialEquiv_tmul_one (R k : Type*) [CommRing R] [CommRing k]
    [Algebra R k] (p : Polynomial R) :
    tensorPolynomialEquiv R k ((1 : k) ⊗ₜ[R] p) = p.map (algebraMap R k) := by
  have hcongr : (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k)
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm) ((1 : k) ⊗ₜ[R] p) =
      (1 : k) ⊗ₜ[R] (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm p := by
    simp [Algebra.TensorProduct.congr]
  dsimp only [tensorPolynomialEquiv]
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hcongr]
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul]
  rw [one_smul, uniqueAlgEquiv_map, AlgEquiv.apply_symm_apply]

private theorem isDomain_of_injective_ringHom {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) (hB : IsDomain B) : IsDomain A :=
  @Function.Injective.isDomain B A _ hB _ (A →+* B) _ _ f hf

private theorem isDomain_of_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (hB : IsDomain B) : IsDomain A :=
  isDomain_of_injective_ringHom (e : A →+* B) e.injective hB

private theorem tensorPolynomial_isDomain (R k : Type*) [CommRing R] [Field k] [Algebra R k] :
    IsDomain (k ⊗[R] Polynomial R) :=
  isDomain_of_injective_ringHom
    (tensorPolynomialEquiv R k : k ⊗[R] Polynomial R →+* Polynomial k)
    (tensorPolynomialEquiv R k).injective (inferInstance : IsDomain (Polynomial k))

private theorem tensorPolynomial_localizationAway_isDomain
    (R k : Type*) [CommRing R] [Field k] [Algebra R k]
    (p : Polynomial R) (hp : p.map (algebraMap R k) ≠ 0) :
    IsDomain (k ⊗[R] Localization.Away p) := by
  have hTensor : IsDomain (k ⊗[R] Polynomial R) := tensorPolynomial_isDomain R k
  have hx : (1 : k) ⊗ₜ[R] p ≠ 0 := by
    intro h0
    have hmap := congrArg (tensorPolynomialEquiv R k) h0
    rw [tensorPolynomialEquiv_tmul_one, map_zero] at hmap
    exact hp hmap
  have hLocDom : IsDomain (Localization.Away ((1 : k) ⊗ₜ[R] p)) :=
    @IsLocalization.Away.isDomain (k ⊗[R] Polynomial R) _ _ _ _ hTensor
      ((1 : k) ⊗ₜ[R] p) hx _
  let e : k ⊗[R] Localization.Away p ≃ₐ[k] Localization.Away ((1 : k) ⊗ₜ[R] p) :=
    IsLocalization.Away.tensorProductEquivTMulRight R k p (Localization.Away p)
  exact isDomain_of_algEquiv e hLocDom

private lemma delta5Poly_map_ne_zero (k : Type*) [Field k]
    [Algebra (baseRingZ16L 5) k] :
    delta5Poly.map (algebraMap (baseRingZ16L 5) k) ≠ 0 := by
  have hX : (Polynomial.X : Polynomial k) ^ 5 ≠ 0 := pow_ne_zero 5 Polynomial.X_ne_zero
  have hq : (Polynomial.X ^ 2 - (11 : Polynomial k) * Polynomial.X - 1 :
      Polynomial k) ≠ 0 := by
    intro h
    have h0 : (-1 : k) = 0 := by
      simpa using congrArg (Polynomial.eval (0 : k)) h
    exact neg_ne_zero.mpr one_ne_zero h0
  have h := mul_ne_zero hX hq
  simpa [delta5Poly] using h

private lemma delta7Poly_map_ne_zero (k : Type*) [Field k]
    [Algebra (baseRingZ16L 7) k] :
    delta7Poly.map (algebraMap (baseRingZ16L 7) k) ≠ 0 := by
  have hX : (Polynomial.X : Polynomial k) ^ 7 ≠ 0 := pow_ne_zero 7 Polynomial.X_ne_zero
  have h1 : ((Polynomial.X - 1 : Polynomial k) ^ 7) ≠ 0 := by
    apply pow_ne_zero
    intro h
    have h0 : (-1 : k) = 0 := by
      simpa using congrArg (Polynomial.eval (0 : k)) h
    exact neg_ne_zero.mpr one_ne_zero h0
  have h2 : (Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 + 5 * Polynomial.X + 1 :
      Polynomial k) ≠ 0 := by
    intro h
    have h0 : (1 : k) = 0 := by
      simpa using congrArg (Polynomial.eval (0 : k)) h
    exact one_ne_zero h0
  have h := mul_ne_zero (mul_ne_zero hX h1) h2
  simpa [delta7Poly] using h

theorem y1_5_geom_domain (k : Type*) [Field k] [Algebra (baseRingZ16L 5) k] :
    IsDomain (k ⊗[baseRingZ16L 5] Y1_5_Ring) :=
  tensorPolynomial_localizationAway_isDomain (baseRingZ16L 5) k delta5Poly
    (delta5Poly_map_ne_zero k)

theorem y1_7_geom_domain (k : Type*) [Field k] [Algebra (baseRingZ16L 7) k] :
    IsDomain (k ⊗[baseRingZ16L 7] Y1_7_Ring) :=
  tensorPolynomial_localizationAway_isDomain (baseRingZ16L 7) k delta7Poly
    (delta7Poly_map_ne_zero k)

private theorem isReduced_of_isDomain (A : Type*) [CommRing A] [IsDomain A] : IsReduced A := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro x hx
  rw [pow_two] at hx
  exact (mul_eq_zero.mp hx).elim id id

private theorem primeSpectrum_connectedSpace_of_isDomain
    (A : Type*) [CommRing A] [IsDomain A] :
    ConnectedSpace (PrimeSpectrum A) := by
  have hred : IsReduced A := isReduced_of_isDomain A
  have hdomQ : IsDomain (A ⧸ (⊥ : Ideal A)) :=
    isDomain_of_injective_ringHom (RingEquiv.quotientBot A).toRingHom
      (RingEquiv.quotientBot A).injective (inferInstance : IsDomain A)
  have hbot : (⊥ : Ideal A).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime (R := A) (I := (⊥ : Ideal A))).mp hdomQ
  have hnil : nilradical A = ⊥ := nilradical_eq_bot_iff.mpr hred
  have hirr : IrreducibleSpace (PrimeSpectrum A) := by
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical, hnil]
    exact hbot
  exact connectedSpace_iff_univ.mpr
    (IsIrreducible.isConnected (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum A)))

theorem y1_5_geom_connected (k : Type*) [Field k] [Algebra (baseRingZ16L 5) k] :
    ConnectedSpace (PrimeSpectrum (k ⊗[baseRingZ16L 5] Y1_5_Ring)) :=
  @primeSpectrum_connectedSpace_of_isDomain (k ⊗[baseRingZ16L 5] Y1_5_Ring) _
    (y1_5_geom_domain k)

theorem y1_7_geom_connected (k : Type*) [Field k] [Algebra (baseRingZ16L 7) k] :
    ConnectedSpace (PrimeSpectrum (k ⊗[baseRingZ16L 7] Y1_7_Ring)) :=
  @primeSpectrum_connectedSpace_of_isDomain (k ⊗[baseRingZ16L 7] Y1_7_Ring) _
    (y1_7_geom_domain k)

/-! ## 4. Complex monodromy connectedness core -/

theorem sl2_zmod_transitive_nonzero (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ v : Fin 2 → ZMod ℓ, v ≠ 0 →
      ∃ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ),
        (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ ![1, 0] = v := by
  intro v hv
  let a : ZMod ℓ := v 0
  let b : ZMod ℓ := v 1
  have hnotboth : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      intro hb
      apply hv
      funext i
      fin_cases i <;> simp [a, b, ha, hb]
    · exact Or.inl ha
  have hcop : IsCoprime a b := by
    rcases hnotboth with ha | hb
    · refine ⟨a⁻¹, 0, ?_⟩
      simp [ha]
    · refine ⟨0, b⁻¹, ?_⟩
      simp [hb]
  obtain ⟨g, h0, h1⟩ := IsCoprime.exists_SL2_col (R := ZMod ℓ) hcop 0
  refine ⟨g, ?_⟩
  funext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, h0, a]
  · simp [Matrix.mulVec, dotProduct, h1, b]

private lemma map_intCast_transvection (ℓ : ℕ) (i j : Fin 2) (hij : i ≠ j) (k : ℤ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ))
      (Matrix.SpecialLinearGroup.transvection hij k) =
    Matrix.SpecialLinearGroup.transvection hij (k : ZMod ℓ) := by
  apply Matrix.SpecialLinearGroup.ext
  intro r c
  rw [Matrix.SpecialLinearGroup.coe_matrix_coe]
  simp only [Matrix.SpecialLinearGroup.transvection_coe]
  simp [Matrix.map_apply, Matrix.add_apply, Matrix.single, Matrix.one_apply]

theorem sl2_int_surjective_zmod (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Surjective (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ)) :
      Matrix.SpecialLinearGroup (Fin 2) ℤ →*
        Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ)) := by
  intro A
  let P : Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ) → Prop :=
    fun X => ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ))) B = X
  have hP : P A := by
    refine Matrix.SL2.transvection_induction (F := ZMod ℓ) P ?_ ?_ A
    · intro i j hij c
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective c
      refine ⟨Matrix.SpecialLinearGroup.transvection hij k, ?_⟩
      rw [map_intCast_transvection ℓ i j hij k, hk]
    · intro X Y hX hY
      obtain ⟨Bx, rfl⟩ := hX
      obtain ⟨By, rfl⟩ := hY
      refine ⟨Bx * By, ?_⟩
      simp only [map_mul]
  exact hP

/-! ## 5. Complex Nullstellensatz and specialization of `F² = G` to `𝔽_p` -/

theorem complex_nullstellensatz_eq_zero
    (A : Type*) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsReduced A]
    (f : A) (hf : ∀ φ : A →ₐ[ℂ] ℂ, φ f = 0) : f = 0 := by
  by_contra hf0
  have hnotmem : f ∉ (⊥ : Ideal A) := by simpa using hf0
  have hJac : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ) (B := A)
  have hrad : (⊥ : Ideal A).jacobson = (⊥ : Ideal A) := by
    rw [← @Ideal.radical_eq_jacobson A _ hJac (⊥ : Ideal A)]
    exact Ideal.radical_bot_of_isReduced (R := A)
  obtain ⟨m, ⟨-, hmmax⟩, hfm⟩ :=
    (Ideal.eq_jacobson_iff_notMem.mp hrad) f hnotmem
  let K := A ⧸ m
  let : Field K := Ideal.Quotient.field m
  have hsurj : Function.Surjective (Ideal.Quotient.mkₐ ℂ m) := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := m) x
    exact ⟨a, rfl⟩
  have hFTK : Algebra.FiniteType ℂ K :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ m) hsurj
  have hFin : Module.Finite ℂ K :=
    finite_of_algHom_finiteType_of_isJacobsonRing (K := ℂ) (L := K) (A := K) (AlgHom.id ℂ K)
  have hInt : Algebra.IsIntegral ℂ K :=
    ((Algebra.finite_iff_isIntegral_and_finiteType (R := ℂ) (A := K)).mp hFin).1
  have hbij : Function.Bijective (algebraMap ℂ K) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := K)
  have hbij' : Function.Bijective (Algebra.ofId ℂ K) := by
    simpa [Algebra.ofId] using hbij
  let e : ℂ ≃ₐ[ℂ] K := AlgEquiv.ofBijective (Algebra.ofId ℂ K) hbij'
  let φ : A →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)
  have hφf : φ f = 0 := hf φ
  have hmk0 : Ideal.Quotient.mk m f = 0 := by
    apply e.symm.injective
    rw [map_zero]
    exact hφf
  exact hfm ((Ideal.Quotient.eq_zero_iff_mem).mp hmk0)

private theorem finiteType_tensorProduct_left
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (hB : Algebra.FiniteType R B) :
    Algebra.FiniteType A (A ⊗[R] B) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hB
  have hsurj : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id A A) f) :=
    Algebra.FiniteType.baseChangeAux_surj A hf
  let e : MvPolynomial (Fin n) A ≃ₐ[A] A ⊗[R] MvPolynomial (Fin n) R :=
    (MvPolynomial.algebraTensorAlgEquiv (R := R) (σ := Fin n) A).symm
  have hsurj' : Function.Surjective
      ((Algebra.TensorProduct.map (AlgHom.id A A) f).comp e.toAlgHom) :=
    hsurj.comp e.surjective
  exact Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr
    ⟨n, (Algebra.TensorProduct.map (AlgHom.id A A) f).comp e.toAlgHom, hsurj'⟩

private theorem specialize_sq_relation_core
    (ℓ : ℕ) [NeZero ℓ]
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    (hflat : Module.Flat (baseRingZ16L ℓ) S)
    (hft : Algebra.FiniteType (baseRingZ16L ℓ) S)
    (hred : IsReduced (ℂ ⊗[baseRingZ16L ℓ] S))
    (F G : S)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F)) ^ 2 =
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G)) :
    F ^ 2 = G := by
  have hFT : Algebra.FiniteType ℂ (ℂ ⊗[baseRingZ16L ℓ] S) :=
    finiteType_tensorProduct_left (R := baseRingZ16L ℓ) (A := ℂ) (B := S) hft
  have hfzero : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      φ (((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F) ^ 2 -
        ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G)) = 0 := by
    intro φ
    rw [map_sub, map_pow, hC φ, sub_self]
  have hzero : ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F) ^ 2 -
      ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G) = 0 :=
    @complex_nullstellensatz_eq_zero (ℂ ⊗[baseRingZ16L ℓ] S) _ _ hFT hred _ hfzero
  have hA : ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F) ^ 2 =
      ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G) := sub_eq_zero.mp hzero
  have hinj := @flat_baseChange_complex_injective ℓ inferInstance S _ _ hflat
  have hA' : Algebra.TensorProduct.includeRight (R := baseRingZ16L ℓ) (A := ℂ) (B := S) (F ^ 2) =
      Algebra.TensorProduct.includeRight (R := baseRingZ16L ℓ) (A := ℂ) (B := S) G := by
    rw [map_pow]
    simpa [Algebra.TensorProduct.includeRight_apply] using hA
  exact hinj hA'

theorem specialize_sq_relation_complex_to_Fp
    (ℓ : ℕ) [NeZero ℓ] (_hℓ : ℓ.Prime)
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    [Module.Flat (baseRingZ16L ℓ) S] [Algebra.FiniteType (baseRingZ16L ℓ) S]
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] S)]
    (F G : S)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F)) ^ 2 =
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G)) :
    F ^ 2 = G :=
  specialize_sq_relation_core ℓ S inferInstance inferInstance inferInstance F G hC

theorem specialize_sq_relation_complex_to_Fp_fp
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    [Module.Flat (baseRingZ16L ℓ) S] [Algebra.FiniteType (baseRingZ16L ℓ) S]
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] S)]
    (F G : S)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F)) ^ 2 =
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G))
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (ψ : S →+* ZMod p)
    (_hψ : ψ.comp (algebraMap (baseRingZ16L ℓ) S) =
      reductionModP ℓ p hp5 hpℓ hℓ) :
    (ψ F) ^ 2 = ψ G := by
  have hFG : F ^ 2 = G := specialize_sq_relation_complex_to_Fp ℓ hℓ S F G hC
  have h := congrArg ψ hFG
  simpa [map_pow] using h

theorem specialize_sq_relation_nonzero_unit
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    [Module.Flat (baseRingZ16L ℓ) S] [Algebra.FiniteType (baseRingZ16L ℓ) S]
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] S)]
    (F G : S)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F)) ^ 2 =
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G))
    (hF : IsUnit F)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (ψ : S →+* ZMod p)
    (hψ : ψ.comp (algebraMap (baseRingZ16L ℓ) S) =
      reductionModP ℓ p hp5 hpℓ hℓ) :
    (ψ F) ^ 2 = ψ G ∧ ψ F ≠ 0 := by
  refine ⟨specialize_sq_relation_complex_to_Fp_fp ℓ hℓ S F G hC p hp5 hpℓ ψ hψ, ?_⟩
  intro hzero
  have hunit : IsUnit (ψ F) := hF.map ψ
  rw [hzero] at hunit
  exact not_isUnit_zero hunit

theorem specialize_sq_relation_fiber_nonzero
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    [Module.Flat (baseRingZ16L ℓ) S] [Algebra.FiniteType (baseRingZ16L ℓ) S]
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] S)]
    (F G : S)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F)) ^ 2 =
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G))
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    [Algebra (baseRingZ16L ℓ) (ZMod p)]
    (_hred : (algebraMap (baseRingZ16L ℓ) (ZMod p)) =
      reductionModP ℓ p hp5 hpℓ hℓ)
    (hF : ((1 : ZMod p) ⊗ₜ[(baseRingZ16L ℓ)] F) ≠ 0) :
    ((1 : ZMod p) ⊗ₜ[(baseRingZ16L ℓ)] F) ^ 2 =
        (1 : ZMod p) ⊗ₜ[(baseRingZ16L ℓ)] G ∧
      ((1 : ZMod p) ⊗ₜ[(baseRingZ16L ℓ)] F) ≠ 0 := by
  have hFG : F ^ 2 = G := specialize_sq_relation_complex_to_Fp ℓ hℓ S F G hC
  have h := congrArg (Algebra.TensorProduct.includeRight (R := baseRingZ16L ℓ)
    (A := ZMod p) (B := S)) hFG
  rw [map_pow] at h
  have hEq : ((1 : ZMod p) ⊗ₜ[(baseRingZ16L ℓ)] F) ^ 2 =
      (1 : ZMod p) ⊗ₜ[(baseRingZ16L ℓ)] G := by
    simpa [Algebra.TensorProduct.includeRight_apply] using h
  exact ⟨hEq, hF⟩

structure KatzMazurY1Curve (ℓ : ℕ) [NeZero ℓ] where
  CoordRing : Type
  [commRing : CommRing CoordRing]
  [algebra : Algebra (baseRingZ16L ℓ) CoordRing]
  smooth : Algebra.Smooth (baseRingZ16L ℓ) CoordRing
  flat : Module.Flat (baseRingZ16L ℓ) CoordRing
  finiteType : Algebra.FiniteType (baseRingZ16L ℓ) CoordRing
  reduced_complex : IsReduced (ℂ ⊗[baseRingZ16L ℓ] CoordRing)
  geom_connected : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra (baseRingZ16L ℓ) k],
    ConnectedSpace (PrimeSpectrum (k ⊗[baseRingZ16L ℓ] CoordRing))

attribute [instance] KatzMazurY1Curve.commRing KatzMazurY1Curve.algebra

noncomputable def katzMazurY1Curve_5 : KatzMazurY1Curve 5 where
  CoordRing := Y1_5_Ring
  commRing := inferInstance
  algebra := inferInstance
  smooth := y1_5_smooth
  flat := y1_5_flat
  finiteType := y1_5_finiteType
  reduced_complex :=
    @isReduced_of_isDomain (ℂ ⊗[baseRingZ16L 5] Y1_5_Ring) _
      (y1_5_geom_domain ℂ)
  geom_connected := fun k _ _ _ => y1_5_geom_connected k

noncomputable def katzMazurY1Curve_7 : KatzMazurY1Curve 7 where
  CoordRing := Y1_7_Ring
  commRing := inferInstance
  algebra := inferInstance
  smooth := y1_7_smooth
  flat := y1_7_flat
  finiteType := y1_7_finiteType
  reduced_complex :=
    @isReduced_of_isDomain (ℂ ⊗[baseRingZ16L 7] Y1_7_Ring) _
      (y1_7_geom_domain ℂ)
  geom_connected := fun k _ _ _ => y1_7_geom_connected k

theorem specialize_sq_relation_katzMazur
    (ℓ : ℕ) [NeZero ℓ] (_hℓ : ℓ.Prime) (_hℓ5 : 5 ≤ ℓ)
    (C : KatzMazurY1Curve ℓ) (F G : C.CoordRing)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] C.CoordRing) →ₐ[ℂ] ℂ,
      (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F)) ^ 2 =
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G)) :
    F ^ 2 = G :=
  @specialize_sq_relation_core ℓ inferInstance C.CoordRing C.commRing C.algebra
    C.flat C.finiteType C.reduced_complex F G hC

theorem specialize_sq_relation_y1RigidRing
    (ℓ : ℕ) [NeZero ℓ] (_hℓ : ℓ.Prime) (_hℓ5 : 5 ≤ ℓ)
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ)]
    (F G : Y1RigidRing ℓ)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ) →ₐ[ℂ] ℂ,
      (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F)) ^ 2 =
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G)) :
    F ^ 2 = G :=
  @specialize_sq_relation_core ℓ inferInstance (Y1RigidRing ℓ) _ _
    (y1RigidRing_flat ℓ) (y1RigidRing_finiteType ℓ) inferInstance F G hC

end ClassicalEllipticModular.ModularCurveY1General
