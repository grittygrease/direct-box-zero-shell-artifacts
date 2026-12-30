import ClassicalEllipticModular.Y1GmQuotient
import ClassicalEllipticModular.Y1GaugeFixedCurve

open scoped TensorProduct
open ClassicalEllipticModular.ModularCurveY1General
open ClassicalEllipticModular.Y1GmQuotient

namespace ClassicalEllipticModular.Y1GmQuotientProps

noncomputable instance y1InvSubalgebraModuleKaehler (ℓ : ℕ) :
    Module (Y1InvSubalgebra ℓ) Ω[Y1InvSubalgebra ℓ ⁄ baseRingZ16L ℓ] :=
  instModuleKaehlerDifferentialOfSMulCommClass (R := baseRingZ16L ℓ)
    (S := Y1InvSubalgebra ℓ) (R' := Y1InvSubalgebra ℓ)

/-!
# Priority 13 Module 1 — consequences for the genuine `𝔾_m`-quotient `Y₁(ℓ)`

This file collects the remaining Module 1 results for
`R_ℓ = ℤ[1/6, 1/ℓ]`, odd `ℓ ≥ 2` with `3 ∣ ℓ² - 4` (in particular every prime `ℓ ≥ 5`):

1. `𝔾_m`-scaling on rigid moduli points, uniqueness of the slice `u_ℓ = 1`, trivial
   stabilizer `{1}` and zero ramification, contrasted with the branched gauge slice `A + B = 1`.
2. Formal smoothness, finite presentation, smoothness, flatness and finite type of
   `Y1InvSubalgebra ℓ` over `R_ℓ`.
3. Relative dimension `1` via Kähler differentials: the direct-sum isomorphism
   `Ω[Y1InvSubalgebra ℓ / R_ℓ] × Y1InvSubalgebra ℓ ≃ₗ (Fin 2 → Y1InvSubalgebra ℓ)`
   and the field-fibre rank-one consequence.
4. Reducedness over `ℂ` of `Y1RigidRing ℓ` and of `Y1InvSubalgebra ℓ`.
5. Explicit gauge-invariant regular functions `AInv, BInv, xInv, yInv, discInv` together with
   the invariant Weierstrass equation and discriminant.
-/

/-! ## 0. Prime `ℓ ≥ 5` helpers -/

theorem odd_of_prime_ge_five {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) : Odd ℓ :=
  hℓ.odd_of_ne_two (by omega)

theorem three_dvd_sq_sub_four_of_prime_ge_five {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    3 ∣ ℓ ^ 2 - 4 := by
  have hne3 : ℓ ≠ 3 := by omega
  have hℓmod : (ℓ : ZMod 3) ≠ 0 := by
    intro h
    have hdvd : 3 ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ 3).mp h
    rcases hℓ.eq_one_or_self_of_dvd 3 hdvd with h1 | h3
    · omega
    · exact hne3 h3.symm
  have hsq : (ℓ : ZMod 3) ^ 2 = 1 := by
    have hall : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
    exact hall _ hℓmod
  have h4le : 4 ≤ ℓ ^ 2 := by nlinarith
  have hzero : ((ℓ ^ 2 - 4 : ℕ) : ZMod 3) = 0 := by
    rw [Nat.cast_sub h4le]
    push_cast
    rw [hsq]
    decide
  exact (ZMod.natCast_eq_zero_iff (ℓ ^ 2 - 4) 3).mp hzero

/-! ## 1. Trivial `𝔾_m`-stabilizer `{1}` and zero ramification -/

/-- The `u`-scaled point of `φ : Y1RigidRing ℓ →ₐ[R_ℓ] K`, obtained by evaluating the
categorical `𝔾_m`-coaction at `T = u`. -/
noncomputable def y1ScalePoint {ℓ : ℕ} {K : Type*} [CommRing K]
    [Algebra (baseRingZ16L ℓ) K]
    (φ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K) (u : Kˣ) :
    Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K where
  toRingHom := (LaurentPolynomial.eval₂ φ.toRingHom u).comp (gmCoaction ℓ).toRingHom
  commutes' r := by
    change LaurentPolynomial.eval₂ φ.toRingHom u
      (gmCoaction ℓ (algebraMap (baseRingZ16L ℓ) (Y1RigidRing ℓ) r)) =
      algebraMap (baseRingZ16L ℓ) K r
    rw [AlgHom.commutes, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    exact φ.commutes r

@[simp] theorem y1ScalePoint_apply {ℓ : ℕ} {K : Type*} [CommRing K]
    [Algebra (baseRingZ16L ℓ) K]
    (φ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K) (u : Kˣ) (f : Y1RigidRing ℓ) :
    y1ScalePoint φ u f =
      LaurentPolynomial.eval₂ φ.toRingHom u (gmCoaction ℓ f) := rfl

/-- Scaling a rigid point by `u` multiplies the weight-one unit `u_ℓ` by `u`. -/
theorem y1ScalePoint_uElem (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) {K : Type*} [CommRing K]
    [Algebra (baseRingZ16L ℓ) K]
    (φ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K) (u : Kˣ) :
    y1ScalePoint φ u (uElem ℓ) = (u : K) * φ (uElem ℓ) := by
  change LaurentPolynomial.eval₂ φ.toRingHom u (gmCoaction ℓ (uElem ℓ)) =
    (u : K) * φ (uElem ℓ)
  rw [gmCoaction_uElem ℓ hℓ hℓ2 h3, LaurentPolynomial.eval₂_C_mul_T]
  simp [mul_comm]

/-- Over a field, the image of the unit `u_ℓ` under any `R_ℓ`-point is nonzero. -/
theorem y1Rigid_uElem_ne_zero {ℓ : ℕ} {K : Type*} [Field K]
    [Algebra (baseRingZ16L ℓ) K]
    (φ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K) : φ (uElem ℓ) ≠ 0 := by
  intro h0
  have hprod : uElem ℓ * (((uUnit ℓ)⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) = 1 := by
    change (uUnit ℓ : Y1RigidRing ℓ) * (((uUnit ℓ)⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) = 1
    exact Units.mul_inv (uUnit ℓ)
  have h := congrArg φ hprod
  rw [map_mul, h0, zero_mul, map_one] at h
  exact zero_ne_one h

/-- Every field-valued rigid point has a unique scaling with `u_ℓ = 1`, explicitly
`u = (φ (u_ℓ))⁻¹`.  This is the algebraization of a trivial `𝔾_m`-stabilizer and zero
ramification of the slice `u_ℓ = 1`. -/
theorem existsUnique_scale_uElem_eq_one (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) {K : Type*} [Field K]
    [Algebra (baseRingZ16L ℓ) K]
    (φ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K) :
    ∃! u : Kˣ, y1ScalePoint φ u (uElem ℓ) = 1 := by
  have hu0 : φ (uElem ℓ) ≠ 0 := y1Rigid_uElem_ne_zero φ
  let u0 : Kˣ := Units.mk0 (φ (uElem ℓ)) hu0
  refine ⟨u0⁻¹, ?_, ?_⟩
  · change y1ScalePoint φ u0⁻¹ (uElem ℓ) = 1
    rw [y1ScalePoint_uElem ℓ hℓ hℓ2 h3]
    change (u0⁻¹ : K) * φ (uElem ℓ) = 1
    rw [show (u0 : K) = φ (uElem ℓ) from Units.val_mk0 hu0]
    exact inv_mul_cancel₀ hu0
  · intro u hu
    rw [y1ScalePoint_uElem ℓ hℓ hℓ2 h3] at hu
    apply Units.ext
    change (u : K) = (u0⁻¹ : K)
    have hval : (u : K) = (φ (uElem ℓ))⁻¹ := by
      calc (u : K) = (u : K) * 1 := (mul_one _).symm
        _ = (u : K) * (φ (uElem ℓ) * (φ (uElem ℓ))⁻¹) := by rw [mul_inv_cancel₀ hu0]
        _ = ((u : K) * φ (uElem ℓ)) * (φ (uElem ℓ))⁻¹ := (mul_assoc _ _ _).symm
        _ = (φ (uElem ℓ))⁻¹ := by rw [hu, one_mul]
    have hu0val : (u0⁻¹ : K) = (φ (uElem ℓ))⁻¹ := by
      rw [show (u0 : K) = φ (uElem ℓ) from Units.val_mk0 hu0]
    rw [hval, hu0val]

/-- The genuine `𝔾_m`-stabilizer of every field-valued rigid point is trivial. -/
theorem y1ScalePoint_stabilizer_trivial (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) {K : Type*} [Field K]
    [Algebra (baseRingZ16L ℓ) K]
    (φ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K) (u : Kˣ)
    (hfix : y1ScalePoint φ u = φ) : u = 1 := by
  have hu0 : φ (uElem ℓ) ≠ 0 := y1Rigid_uElem_ne_zero φ
  have h := congrArg (fun ψ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K => ψ (uElem ℓ)) hfix
  change y1ScalePoint φ u (uElem ℓ) = φ (uElem ℓ) at h
  rw [y1ScalePoint_uElem ℓ hℓ hℓ2 h3] at h
  apply Units.ext
  change (u : K) = (1 : K)
  have hmul : (u : K) * φ (uElem ℓ) = 1 * φ (uElem ℓ) := by rw [h, one_mul]
  exact mul_right_cancel₀ hu0 hmul

/-- The scaling action on field-valued rigid points is injective: the weight-one unit
`u_ℓ` determines the scaling parameter uniquely. -/
theorem y1ScalePoint_eq_iff (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) {K : Type*} [Field K]
    [Algebra (baseRingZ16L ℓ) K]
    (φ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K) (u v : Kˣ) :
    y1ScalePoint φ u = y1ScalePoint φ v ↔ u = v := by
  constructor
  · intro h
    have hu0 : φ (uElem ℓ) ≠ 0 := y1Rigid_uElem_ne_zero φ
    have h' := congrArg (fun ψ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K => ψ (uElem ℓ)) h
    change y1ScalePoint φ u (uElem ℓ) = y1ScalePoint φ v (uElem ℓ) at h'
    rw [y1ScalePoint_uElem ℓ hℓ hℓ2 h3, y1ScalePoint_uElem ℓ hℓ hℓ2 h3] at h'
    apply Units.ext
    exact mul_right_cancel₀ hu0 h'
  · intro h
    rw [h]

/-- The `𝔾_m`-action on field-valued rigid points is free. -/
theorem y1ScalePoint_injective (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) {K : Type*} [Field K]
    [Algebra (baseRingZ16L ℓ) K]
    (φ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K) :
    Function.Injective (fun u : Kˣ => y1ScalePoint φ u) :=
  fun _ _ h => (y1ScalePoint_eq_iff ℓ hℓ hℓ2 h3 φ _ _).mp h

/-- The slice `u_ℓ = 1` is canonically `Y1InvSubalgebra ℓ`. -/
noncomputable def y1Rigid_slice_quotient_equiv (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Y1InvSubalgebra ℓ ≃ₐ[baseRingZ16L ℓ] Y1RigidRing ℓ ⧸ Ideal.span {uElem ℓ - 1} :=
  y1InvEquivQuotUnit ℓ hℓ hℓ2 h3

/-- Explicit contrast with the gauge slice `A + B = 1`: there the scalings
`{u : ℂ | u^4 A + u^6 B = 1}` form a finite set of cardinal at most `6`
(`Y1GaugeFixedCurve.gm_stabilizer_finite`), whereas the slice `u_ℓ = 1` meets every
`𝔾_m`-orbit in a unique point (`existsUnique_scale_uElem_eq_one`) and the stabilizer is
trivial (`y1ScalePoint_stabilizer_trivial`). -/
theorem y1Gauge_stabilizer_finite_contrast (A B : ℂ) (hAB : A + B = 1) :
    ({u : ℂ | u ^ 4 * A + u ^ 6 * B = 1}).Finite ∧
      ∃ S : Finset ℂ, (∀ u, u ∈ S ↔ u ^ 4 * A + u ^ 6 * B = 1) ∧ S.card ≤ 6 :=
  ClassicalEllipticModular.Y1GaugeFixedCurve.gm_stabilizer_finite A B hAB

theorem existsUnique_scale_uElem_eq_one_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ)
    {K : Type*} [Field K] [Algebra (baseRingZ16L ℓ) K]
    (φ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K) :
    ∃! u : Kˣ, y1ScalePoint φ u (uElem ℓ) = 1 :=
  existsUnique_scale_uElem_eq_one ℓ (odd_of_prime_ge_five hℓ h5) hℓ.two_le
    (three_dvd_sq_sub_four_of_prime_ge_five hℓ h5) φ

theorem y1ScalePoint_stabilizer_trivial_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ)
    {K : Type*} [Field K] [Algebra (baseRingZ16L ℓ) K]
    (φ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] K) (u : Kˣ)
    (hfix : y1ScalePoint φ u = φ) : u = 1 :=
  y1ScalePoint_stabilizer_trivial ℓ (odd_of_prime_ge_five hℓ h5) hℓ.two_le
    (three_dvd_sq_sub_four_of_prime_ge_five hℓ h5) φ u hfix

/-! ## 2. Smoothness, flatness, finite presentation and finite type -/

/-- The retraction `Y1RigidRing ℓ →ₐ Y1InvSubalgebra ℓ` is surjective. -/
theorem y1RigidToInv_surjective (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Function.Surjective (y1RigidToInv ℓ hℓ hℓ2 h3) := by
  intro a
  exact ⟨(a : Y1RigidRing ℓ), y1RigidToInv_invariant ℓ hℓ hℓ2 h3 a⟩

/-- The kernel of the retraction `Y1RigidRing ℓ →ₐ Y1InvSubalgebra ℓ` is `(u_ℓ - 1)`. -/
theorem y1RigidToInv_ker (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    RingHom.ker (y1RigidToInv ℓ hℓ hℓ2 h3).toRingHom =
      Ideal.span {uElem ℓ - 1} := by
  apply le_antisymm
  · intro y hy
    rw [RingHom.mem_ker] at hy
    have hq : y1QuotUnitToInv ℓ hℓ hℓ2 h3
        (Ideal.Quotient.mk (Ideal.span {uElem ℓ - 1}) y) = 0 := by
      change y1RigidToInv ℓ hℓ hℓ2 h3 y = 0
      exact hy
    have hinj : Function.Injective (y1QuotUnitToInv ℓ hℓ hℓ2 h3) :=
      (y1InvEquivQuotUnit ℓ hℓ hℓ2 h3).symm.injective
    have hzero : Ideal.Quotient.mk (Ideal.span {uElem ℓ - 1}) y = 0 := by
      apply hinj
      rw [hq, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  · rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    change y1RigidToInv ℓ hℓ hℓ2 h3 (uElem ℓ - 1) = 0
    rw [map_sub, y1RigidToInv_uElem, map_one, sub_self]

/-- `Y1InvSubalgebra ℓ` is formally smooth over `R_ℓ`, being a retract of the formally
smooth rigid ring `Y1RigidRing ℓ`. -/
theorem y1Inv_formallySmooth (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Algebra.FormallySmooth (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro B _ _ I hI f
  obtain ⟨g, hg⟩ := @Algebra.FormallySmooth.comp_surjective (baseRingZ16L ℓ)
    (Y1RigidRing ℓ) _ _ _ B _ _ (y1RigidRing_smooth ℓ).formallySmooth I hI
    (f.comp (y1RigidToInv ℓ hℓ hℓ2 h3))
  refine ⟨g.comp (Y1InvSubalgebra ℓ).val, ?_⟩
  apply AlgHom.ext
  intro a
  have h := congrArg (fun ψ : Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] B ⧸ I =>
    ψ (a : Y1RigidRing ℓ)) hg
  simpa [AlgHom.comp_apply, y1RigidToInv_invariant ℓ hℓ hℓ2 h3 a] using h

/-- `Y1InvSubalgebra ℓ` is finitely presented over `R_ℓ`, as a principal quotient of the
finitely presented ring `Y1RigidRing ℓ`. -/
theorem y1Inv_finitePresentation (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Algebra.FinitePresentation (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) := by
  let R := baseRingZ16L ℓ
  let f : MvPolynomial (Fin 5) R →ₐ[R] Y1InvSubalgebra ℓ :=
    (y1RigidToInv ℓ hℓ hℓ2 h3).comp (Ideal.Quotient.mkₐ R (y1Ideal ℓ))
  have hf_surj : Function.Surjective f :=
    (y1RigidToInv_surjective ℓ hℓ hℓ2 h3).comp
      (Ideal.Quotient.mk_surjective (I := y1Ideal ℓ))
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (I := y1Ideal ℓ) (uElem ℓ - 1)
  have hker : RingHom.ker f.toRingHom = Ideal.span (Set.range (y1Rel ℓ) ∪ {q}) := by
    ext p
    constructor
    · intro hp
      rw [RingHom.mem_ker] at hp
      have hmem : Ideal.Quotient.mk (y1Ideal ℓ) p ∈ Ideal.span {uElem ℓ - 1} := by
        rw [← y1RigidToInv_ker ℓ hℓ hℓ2 h3]
        exact hp
      rw [Ideal.mem_span_singleton'] at hmem
      rcases hmem with ⟨b, hb⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := y1Ideal ℓ) b
      have hpq : p - a * q ∈ y1Ideal ℓ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        rw [map_sub, map_mul, hq, ← hb, ← ha]
        ring
      have hI_le : y1Ideal ℓ ≤ Ideal.span (Set.range (y1Rel ℓ) ∪ {q}) :=
        Ideal.span_mono Set.subset_union_left
      have h1 := hI_le hpq
      have h2 : a * q ∈ Ideal.span (Set.range (y1Rel ℓ) ∪ {q}) :=
        Ideal.mul_mem_left _ a
          (Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton q)))
      have hsum : p = (p - a * q) + a * q := by ring
      rw [hsum]
      exact Ideal.add_mem _ h1 h2
    · intro hp
      rw [RingHom.mem_ker]
      change f p = 0
      refine Submodule.span_induction (p := fun x _ => f x = 0) ?_ ?_ ?_ ?_ hp
      · intro x hx
        rcases hx with hx | hx
        · rcases hx with ⟨j, rfl⟩
          have hzero : Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel ℓ j) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
          change y1RigidToInv ℓ hℓ hℓ2 h3
            (Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel ℓ j)) = 0
          rw [hzero, map_zero]
        · rw [Set.mem_singleton_iff] at hx
          rw [hx]
          change y1RigidToInv ℓ hℓ hℓ2 h3
            (Ideal.Quotient.mk (y1Ideal ℓ) q) = 0
          rw [hq, map_sub, y1RigidToInv_uElem, map_one, sub_self]
      · change f 0 = 0
        rw [map_zero]
      · intro x y _ _ hx hy
        change f (x + y) = 0
        rw [map_add, hx, hy, add_zero]
      · intro a x _ hx
        change f (a • x) = 0
        rw [smul_eq_mul, map_mul, hx, mul_zero]
  have hfg : (RingHom.ker f.toRingHom).FG := by
    rw [hker]
    exact Submodule.fg_span
      ((Set.finite_range (y1Rel ℓ)).union (Set.finite_singleton q))
  have hfp_poly : Algebra.FinitePresentation R (MvPolynomial (Fin 5) R) :=
    ⟨⟨5, AlgHom.id R (MvPolynomial (Fin 5) R), fun x => ⟨x, rfl⟩, Submodule.fg_bot⟩⟩
  exact @Algebra.FinitePresentation.of_surjective R (MvPolynomial (Fin 5) R)
    (Y1InvSubalgebra ℓ) _ _ _ _ _ f hf_surj hfg hfp_poly

theorem y1Inv_smooth (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Algebra.Smooth (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) :=
  Algebra.Smooth.mk (y1Inv_formallySmooth ℓ hℓ hℓ2 h3)
    (y1Inv_finitePresentation ℓ hℓ hℓ2 h3)

theorem y1Inv_flat (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Module.Flat (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) :=
  @Algebra.Smooth.flat (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) _ _ _
    (y1Inv_smooth ℓ hℓ hℓ2 h3)

theorem y1Inv_finiteType (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Algebra.FiniteType (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) := by
  obtain ⟨n, f, hf⟩ := (y1Inv_finitePresentation ℓ hℓ hℓ2 h3).out
  exact Algebra.FiniteType.of_surjective f hf.1

theorem y1Inv_formallySmooth_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    Algebra.FormallySmooth (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) :=
  y1Inv_formallySmooth ℓ (odd_of_prime_ge_five hℓ h5) hℓ.two_le
    (three_dvd_sq_sub_four_of_prime_ge_five hℓ h5)

theorem y1Inv_finitePresentation_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    Algebra.FinitePresentation (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) :=
  y1Inv_finitePresentation ℓ (odd_of_prime_ge_five hℓ h5) hℓ.two_le
    (three_dvd_sq_sub_four_of_prime_ge_five hℓ h5)

theorem y1Inv_smooth_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    Algebra.Smooth (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) :=
  y1Inv_smooth ℓ (odd_of_prime_ge_five hℓ h5) hℓ.two_le
    (three_dvd_sq_sub_four_of_prime_ge_five hℓ h5)

theorem y1Inv_flat_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    Module.Flat (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) :=
  y1Inv_flat ℓ (odd_of_prime_ge_five hℓ h5) hℓ.two_le
    (three_dvd_sq_sub_four_of_prime_ge_five hℓ h5)

theorem y1Inv_finiteType_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    Algebra.FiniteType (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) :=
  y1Inv_finiteType ℓ (odd_of_prime_ge_five hℓ h5) hℓ.two_le
    (three_dvd_sq_sub_four_of_prime_ge_five hℓ h5)

/-! ## 3. Relative dimension one via Kähler differentials -/

/-- The Euler derivation on `MvPolynomial (Fin 5) R_ℓ` sending `X_i ↦ wt_i · X_i`. -/
noncomputable def eulerDeriv5 (ℓ : ℕ) :
    Derivation (baseRingZ16L ℓ) (MvPolynomial (Fin 5) (baseRingZ16L ℓ))
      (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) :=
  MvPolynomial.mkDerivation (baseRingZ16L ℓ)
    (fun i : Fin 5 =>
      MvPolynomial.C (wt5 ℓ i : baseRingZ16L ℓ) * MvPolynomial.X i)

theorem eulerDeriv5_monomial (ℓ : ℕ) (d : Fin 5 →₀ ℕ) (r : baseRingZ16L ℓ) :
    eulerDeriv5 ℓ (MvPolynomial.monomial d r) =
      MvPolynomial.C (Finsupp.weight (wt5 ℓ) d : baseRingZ16L ℓ) *
        MvPolynomial.monomial d r := by
  rw [eulerDeriv5, MvPolynomial.mkDerivation_monomial, Finsupp.smul_sum, Finsupp.sum]
  have hterm : ∀ i ∈ d.support,
      r • (MvPolynomial.monomial (d - Finsupp.single i 1) (d i : baseRingZ16L ℓ) •
        (MvPolynomial.C (wt5 ℓ i : baseRingZ16L ℓ) * MvPolynomial.X i)) =
      MvPolynomial.monomial d
        (r * ((d i : baseRingZ16L ℓ) * (wt5 ℓ i : baseRingZ16L ℓ))) := by
    intro i hi
    have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [smul_eq_mul, ← mul_assoc, MvPolynomial.C_apply, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, add_zero, MvPolynomial.monomial_mul_monomial,
      Finsupp.sub_add_single_one_cancel hdi, mul_one, MvPolynomial.smul_monomial, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm]
  have hsum2 : (∑ i ∈ d.support,
      MvPolynomial.monomial d
        (r * ((d i : baseRingZ16L ℓ) * (wt5 ℓ i : baseRingZ16L ℓ)))) =
      MvPolynomial.monomial d (∑ i ∈ d.support,
        r * ((d i : baseRingZ16L ℓ) * (wt5 ℓ i : baseRingZ16L ℓ))) := by
    rw [map_sum]
  rw [hsum2]
  have hfactor : (∑ i ∈ d.support,
      r * ((d i : baseRingZ16L ℓ) * (wt5 ℓ i : baseRingZ16L ℓ))) =
      r * (Finsupp.weight (wt5 ℓ) d : baseRingZ16L ℓ) := by
    rw [Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [hfactor, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add]
  exact congrArg (MvPolynomial.monomial d)
    (mul_comm r (Finsupp.weight (wt5 ℓ) d : baseRingZ16L ℓ))

theorem eulerDeriv5_of_isWeightedHomogeneous (ℓ : ℕ)
    {p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)} {m : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) p m) :
    eulerDeriv5 ℓ p = MvPolynomial.C (m : baseRingZ16L ℓ) * p := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => rw [map_add, ihp, ihq, mul_add]
  | monomial d r hd =>
      subst m
      exact eulerDeriv5_monomial ℓ d r

theorem eulerDeriv5_y1Rel (ℓ : ℕ) (j : Fin 3) :
    eulerDeriv5 ℓ (y1Rel ℓ j) ∈ y1Ideal ℓ := by
  fin_cases j
  · change eulerDeriv5 ℓ (y1Rel ℓ 0) ∈ y1Ideal ℓ
    have hw : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) (y1Rel ℓ 0) 6 := by
      simpa [y1Rel] using y1Rel0_isWeightedHomogeneous ℓ
    rw [eulerDeriv5_of_isWeightedHomogeneous ℓ hw]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, by simp [y1Rel]⟩)
  · change eulerDeriv5 ℓ (y1Rel ℓ 1) ∈ y1Ideal ℓ
    have hw : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) (y1Rel ℓ 1)
        (prePsiWeight ℓ) := by
      simpa [y1Rel] using y1Rel1_isWeightedHomogeneous ℓ
    rw [eulerDeriv5_of_isWeightedHomogeneous ℓ hw]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, by simp [y1Rel]⟩)
  · change eulerDeriv5 ℓ (y1Rel ℓ 2) ∈ y1Ideal ℓ
    have hw : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) (y1Rel ℓ 2) 0 := by
      simpa [y1Rel] using y1Rel2_isWeightedHomogeneous ℓ
    rw [eulerDeriv5_of_isWeightedHomogeneous ℓ hw]
    rw [Int.cast_zero, map_zero, zero_mul]
    exact Ideal.zero_mem _

theorem eulerDeriv5_mem_y1Ideal (ℓ : ℕ) {p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)}
    (hp : p ∈ y1Ideal ℓ) : eulerDeriv5 ℓ p ∈ y1Ideal ℓ := by
  rw [y1Ideal] at hp ⊢
  refine Submodule.span_induction
    (p := fun x _ => eulerDeriv5 ℓ x ∈ Ideal.span (Set.range (y1Rel ℓ)))
    ?_ ?_ ?_ ?_ hp
  · intro x hx
    rcases hx with ⟨j, rfl⟩
    exact eulerDeriv5_y1Rel ℓ j
  · exact Ideal.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy
  · intro a x hxmem hx
    rw [smul_eq_mul, (eulerDeriv5 ℓ).leibniz, smul_eq_mul, smul_eq_mul]
    apply Ideal.add_mem
    · exact Ideal.mul_mem_left _ a hx
    · have h := Ideal.mul_mem_left _ (eulerDeriv5 ℓ a) hxmem
      simpa [mul_comm] using h

/-- The descended Euler derivation on `Y1RigidRing ℓ`. -/
noncomputable def eulerDerivY1 (ℓ : ℕ) :
    Derivation (baseRingZ16L ℓ) (Y1RigidRing ℓ) (Y1RigidRing ℓ) :=
  Derivation.liftOfSurjective
    (f := Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1Ideal ℓ))
    (Ideal.Quotient.mk_surjective (I := y1Ideal ℓ))
    (d := eulerDeriv5 ℓ)
    (by
      intro p hp
      have hpmem : p ∈ y1Ideal ℓ := by
        have hp' : Ideal.Quotient.mk (y1Ideal ℓ) p = 0 := by simpa using hp
        exact Ideal.Quotient.eq_zero_iff_mem.mp hp'
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (eulerDeriv5_mem_y1Ideal ℓ hpmem))

theorem eulerDerivY1_mk (ℓ : ℕ) (p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) :
    eulerDerivY1 ℓ (Ideal.Quotient.mk (y1Ideal ℓ) p) =
      Ideal.Quotient.mk (y1Ideal ℓ) (eulerDeriv5 ℓ p) := by
  exact Derivation.liftOfSurjective_apply
    (f := Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (y1Ideal ℓ))
    (Ideal.Quotient.mk_surjective (I := y1Ideal ℓ))
    (d := eulerDeriv5 ℓ)
    (by
      intro q hq
      have hqmem : q ∈ y1Ideal ℓ := Ideal.Quotient.eq_zero_iff_mem.mp hq
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (eulerDeriv5_mem_y1Ideal ℓ hqmem))
    p

theorem eulerDerivY1_uElem (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    eulerDerivY1 ℓ (uElem ℓ) = uElem ℓ := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := y1Ideal ℓ) (uElem ℓ)
  have hcoeff : (gmCoaction ℓ (uElem ℓ)).coeff 1 = uElem ℓ := by
    rw [gmCoaction_uElem ℓ hℓ hℓ2 h3, coeff_C_mul_T]
    simp
  have hwhc' : (gmCoaction ℓ (Ideal.Quotient.mk (y1Ideal ℓ) p)).coeff 1 =
      Ideal.Quotient.mk (y1Ideal ℓ)
        (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) 1 p) :=
    gmCoaction_coeff_eq_weightedHomogeneousComponent ℓ p 1
  rw [hp, hcoeff] at hwhc'
  have hwhc : Ideal.Quotient.mk (y1Ideal ℓ)
      (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) 1 p) = uElem ℓ := hwhc'.symm
  have hp1 : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ)
      (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) 1 p) 1 :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := wt5 ℓ) 1 p
  calc
    eulerDerivY1 ℓ (uElem ℓ)
        = eulerDerivY1 ℓ (Ideal.Quotient.mk (y1Ideal ℓ)
            (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) 1 p)) := by rw [hwhc]
    _ = Ideal.Quotient.mk (y1Ideal ℓ)
          (eulerDeriv5 ℓ (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) 1 p)) :=
        eulerDerivY1_mk ℓ _
    _ = Ideal.Quotient.mk (y1Ideal ℓ)
          (MvPolynomial.C ((1 : ℤ) : baseRingZ16L ℓ) *
            MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) 1 p) := by
        rw [eulerDeriv5_of_isWeightedHomogeneous ℓ hp1]
    _ = Ideal.Quotient.mk (y1Ideal ℓ)
          (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) 1 p) := by
        rw [Int.cast_one, map_one, one_mul]
    _ = uElem ℓ := hwhc

theorem y1SubmersivePresentation_map_eq (ℓ : ℕ) :
    (y1SubmersivePresentation ℓ).map = y1Map := rfl

/-- The complement of `y1Map = ![3, 2, 4]` in `Fin 5` is `{0, 1}`, reindexed by `Fin 2`. -/
noncomputable def y1ComplementEquiv (ℓ : ℕ) :
    Fin 2 ≃ ((Set.range (y1SubmersivePresentation ℓ).map)ᶜ : Set (Fin 5)) where
  toFun i := if i = 0 then
      ⟨0, by
        rw [Set.mem_compl_iff, Set.mem_range]
        rintro ⟨j, hj⟩
        rw [y1SubmersivePresentation_map_eq] at hj
        fin_cases j <;> simp [y1Map] at hj⟩
    else
      ⟨1, by
        rw [Set.mem_compl_iff, Set.mem_range]
        rintro ⟨j, hj⟩
        rw [y1SubmersivePresentation_map_eq] at hj
        fin_cases j <;> simp [y1Map] at hj⟩
  invFun j := if j.1 = 0 then 0 else 1
  left_inv i := by fin_cases i <;> simp
  right_inv j := by
    rcases j with ⟨j, hj⟩
    rw [y1SubmersivePresentation_map_eq] at hj
    fin_cases j <;> simp_all [y1Map]

/-- A `Fin 2`-indexed `Y1RigidRing ℓ`-basis of `Ω[Y1RigidRing ℓ / R_ℓ]` (namely `dA, dB`). -/
noncomputable def y1Rigid_kaehler_basis (ℓ : ℕ) :
    Module.Basis (Fin 2) (Y1RigidRing ℓ) Ω[Y1RigidRing ℓ ⁄ baseRingZ16L ℓ] :=
  (y1SubmersivePresentation ℓ).basisKaehler.reindex (y1ComplementEquiv ℓ).symm

/-! ### Abstract Laurent-splitting Kähler decomposition

The following development is completely abstract in commutative rings `R`, `A`, `B`
with an `R`-algebra equivalence `e : B ≃ₐ[R] A[T;T⁻¹]` and a `B`-basis `bB` of
`Ω[B⁄R]` of cardinality two.  It never unfolds the concrete `Subalgebra`
`Y1InvSubalgebra ℓ`, so typeclass inference stays cheap. -/

section LaurentSplitting

/-- Evaluation at `T = 1` of the Euler derivation `T d/dT` on Laurent polynomials:
`∑ n aₙ Tⁿ ↦ ∑ n • aₙ`. -/
private noncomputable def laurentEulerSum {A : Type*} [CommRing A]
    (f : LaurentPolynomial A) : A :=
  f.coeff.sum fun n a => n • a

private lemma laurentEulerSum_add {A : Type*} [CommRing A]
    (f g : LaurentPolynomial A) :
    laurentEulerSum (f + g) = laurentEulerSum f + laurentEulerSum g := by
  simp only [laurentEulerSum]
  rw [show (f + g).coeff = f.coeff + g.coeff from rfl]
  rw [Finsupp.sum_add_index']
  · intro a; exact smul_zero a
  · intro a b c; exact smul_add a b c

private lemma laurentEulerSum_C_mul_T {A : Type*} [CommRing A] (a : A) (n : ℤ) :
    laurentEulerSum (LaurentPolynomial.C a * LaurentPolynomial.T n) = n • a := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change (Finsupp.single n a).sum (fun m x => m • x) = n • a
  exact Finsupp.sum_single_index (by simp)

private lemma laurentEulerSum_C_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (a : A) (f : LaurentPolynomial A) :
    laurentEulerSum (LaurentPolynomial.C a * f) = a * laurentEulerSum f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      rw [mul_add, laurentEulerSum_add, hp, hq, laurentEulerSum_add, mul_add]
  | C_mul_T n b =>
      rw [← mul_assoc, ← map_mul, laurentEulerSum_C_mul_T, laurentEulerSum_C_mul_T]
      simp only [zsmul_eq_mul]
      ring

private lemma C_mul_T_mul_C_mul_T {A : Type*} [CommRing A] (a b : A) (n m : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T n) *
      (LaurentPolynomial.C b * LaurentPolynomial.T m) =
    LaurentPolynomial.C (a * b) * LaurentPolynomial.T (n + m) := by
  rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]

private lemma laurentEulerSum_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f g : LaurentPolynomial A) :
    laurentEulerSum (f * g) =
      laurentEvalOne A f * laurentEulerSum g +
        laurentEvalOne A g * laurentEulerSum f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      rw [add_mul, laurentEulerSum_add, hp, hq, map_add (laurentEvalOne A),
        laurentEulerSum_add]
      ring
  | C_mul_T n a =>
      induction g using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
          rw [mul_add, laurentEulerSum_add, hp, hq, map_add (laurentEvalOne A),
            laurentEulerSum_add]
          ring
      | C_mul_T m b =>
          rw [C_mul_T_mul_C_mul_T, laurentEulerSum_C_mul_T, laurentEulerSum_C_mul_T,
            laurentEulerSum_C_mul_T, laurentEvalOne_C_mul_T, laurentEvalOne_C_mul_T]
          simp only [zsmul_eq_mul, Int.cast_add]
          ring

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

/-- Abstract Kähler differential decomposition for a Laurent splitting
`B ≃ₐ[R] A[T;T⁻¹]` and a `B`-basis of `Ω[B⁄R]` of cardinality two. -/
noncomputable def kaehlerSumEquivOfLaurentSplit
    (e : B ≃ₐ[R] LaurentPolynomial A)
    (bB : Module.Basis (Fin 2) B Ω[B ⁄ R]) :
    (Ω[A ⁄ R] × A) ≃ₗ[A] (Fin 2 → A) := by
  classical
  let rA : B →ₐ[R] A := (laurentEvalOneAlg R A).comp e.toAlgHom
  letI : Algebra B A := rA.toRingHom.toAlgebra
  have hsmul_alg : ∀ (b : B) (a : A), b • a = rA b * a := by
    intro b a
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    rfl
  haveI : IsScalarTower R B A := by
    refine IsScalarTower.of_algebraMap_smul (R := R) (A := B) (M := A) ?_
    intro r x
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    change rA (algebraMap R B r) * x = r • x
    rw [rA.commutes r, ← Algebra.smul_def]
  let u : B := e.symm (LaurentPolynomial.T 1)
  have hu : e u = LaurentPolynomial.T 1 := by simp [u]
  have hsurj : Function.Surjective (algebraMap B A) := by
    intro a
    refine ⟨e.symm (LaurentPolynomial.C a), ?_⟩
    change rA (e.symm (LaurentPolynomial.C a)) = a
    change laurentEvalOne A (e (e.symm (LaurentPolynomial.C a))) = a
    rw [AlgEquiv.apply_symm_apply]
    exact laurentEvalOne_C a
  let I : Ideal B := RingHom.ker (algebraMap B A)
  have hI_eq : I = Ideal.span {u - 1} := by
    apply le_antisymm
    · intro y hy
      have hy0 : rA y = 0 := by
        change algebraMap B A y = 0 at hy
        rw [RingHom.algebraMap_toAlgebra] at hy
        exact hy
      have hsub := laurent_retract_sub_mem_span (R := R) (A := A) (B := B) e u hu y
      have hzero : laurentEvalOne A (e y) = 0 := hy0
      rw [hzero, map_zero] at hsub
      simpa using hsub
    · rw [Ideal.span_le]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      have hu0 : rA (u - 1) = 0 := by
        change laurentEvalOne A (e (u - 1)) = 0
        rw [map_sub e, hu, map_one e]
        simp
      change algebraMap B A (u - 1) = 0
      rw [RingHom.algebraMap_toAlgebra]
      exact hu0
  have hu_mem : u - 1 ∈ I := by
    rw [hI_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  let e1 := (bB.baseChange A).equivFun
  let γ := KaehlerDifferential.mapBaseChange R B A
  have hγ_surj : Function.Surjective γ :=
    KaehlerDifferential.mapBaseChange_surjective R B A hsurj
  let v : A ⊗[B] Ω[B⁄R] := KaehlerDifferential.kerCotangentToTensor R B A
    (Ideal.toCotangent I ⟨u - 1, hu_mem⟩)
  have hv_eq : v = 1 ⊗ₜ[B] KaehlerDifferential.D R B (u - 1) :=
    KaehlerDifferential.kerCotangentToTensor_toCotangent R B A ⟨u - 1, hu_mem⟩
  have hcyclic : ∀ y : I.Cotangent,
      ∃ b : B, y = b • Ideal.toCotangent I ⟨u - 1, hu_mem⟩ := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.toCotangent_surjective I y
    have hz : (z : B) ∈ Ideal.span {u - 1} := by
      rw [← hI_eq]
      exact z.2
    rw [Ideal.mem_span_singleton'] at hz
    rcases hz with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [← map_smul]
    congr 1
    exact Subtype.ext hb.symm
  have hsmul : ∀ (b : B) (m : A ⊗[B] Ω[B⁄R]), (algebraMap B A b) • m = b • m := by
    intro b m
    induction m using TensorProduct.inductionOn with
    | tmul x ω =>
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        simp [Algebra.smul_def]
    | add x y hx hy => simp
  have hrange_eq_span :
      LinearMap.range (KaehlerDifferential.kerCotangentToTensor R B A) =
        (Submodule.span A {v}).restrictScalars B := by
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := hcyclic y
      rw [map_smul]
      change b • v ∈ Submodule.span A {v}
      rw [← hsmul b v]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    · intro x hx
      change x ∈ Submodule.span A {v} at hx
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hsurj a
      rw [← hb]
      rw [hsmul b v]
      exact Submodule.smul_mem _ b
        (show v ∈ LinearMap.range (KaehlerDifferential.kerCotangentToTensor R B A) from
          ⟨Ideal.toCotangent I ⟨u - 1, hu_mem⟩, rfl⟩)
  have hker : LinearMap.ker γ = Submodule.span A {v} := by
    have h := (KaehlerDifferential.range_kerCotangentToTensor R B A hsurj).symm.trans
      hrange_eq_span
    exact Submodule.ext fun x => by
      have hx := congrArg (fun (p : Submodule B (A ⊗[B] Ω[B⁄R])) => x ∈ p) h
      simpa using hx
  -- The Euler derivation on `B`, transported from `LaurentPolynomial A` along `e`.
  let Dfun : B → A := fun b => laurentEulerSum (e b)
  have hD_add : ∀ x y : B, Dfun (x + y) = Dfun x + Dfun y := by
    intro x y
    simp only [Dfun, map_add]
    exact laurentEulerSum_add _ _
  have hD_smul : ∀ (r : R) (x : B), Dfun (r • x) = r • Dfun x := by
    intro r x
    calc Dfun (r • x) = laurentEulerSum (e (r • x)) := rfl
      _ = laurentEulerSum (r • e x) := by rw [map_smul]
      _ = laurentEulerSum (LaurentPolynomial.C (algebraMap R A r) * e x) := by
            rw [Algebra.smul_def, LaurentPolynomial.algebraMap_apply]
      _ = algebraMap R A r * laurentEulerSum (e x) := laurentEulerSum_C_mul (R := R) _ _
      _ = r • Dfun x := by rw [Algebra.smul_def]
  let D_A : Derivation R B A :=
    { toLinearMap :=
      { toFun := Dfun
        map_add' := hD_add
        map_smul' := hD_smul }
      map_one_eq_zero' := by
        change laurentEulerSum (e 1) = 0
        rw [map_one]
        have hone : (1 : LaurentPolynomial A) =
            LaurentPolynomial.C 1 * LaurentPolynomial.T 0 := by
          simp [LaurentPolynomial.T_zero]
        rw [hone, laurentEulerSum_C_mul_T]
        simp
      leibniz' := by
        intro x y
        change laurentEulerSum (e (x * y)) = x • Dfun y + y • Dfun x
        have hmul := laurentEulerSum_mul (R := R) (e x) (e y)
        rw [map_mul, hmul]
        change laurentEvalOne A (e x) * Dfun y + laurentEvalOne A (e y) * Dfun x =
          x • Dfun y + y • Dfun x
        rw [hsmul_alg x (Dfun y), hsmul_alg y (Dfun x)]
        rfl }
  let lam := D_A.liftKaehlerDifferential
  have hLamD : lam (KaehlerDifferential.D R B (u - 1)) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D]
    change laurentEulerSum (e (u - 1)) = 1
    rw [map_sub e, hu, map_one e]
    have hdecomp : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial A) =
        LaurentPolynomial.C (1 : A) * LaurentPolynomial.T 1 +
          LaurentPolynomial.C (-1 : A) * LaurentPolynomial.T 0 := by
      simp [LaurentPolynomial.T_zero]
      ring
    rw [hdecomp, laurentEulerSum_add, laurentEulerSum_C_mul_T,
      laurentEulerSum_C_mul_T]
    simp
  let lamA := LinearMap.liftBaseChange A lam
  have hLamAv : lamA v = 1 := by
    rw [hv_eq]
    change (LinearMap.liftBaseChange A lam)
      ((1 : A) ⊗ₜ[B] KaehlerDifferential.D R B (u - 1)) = 1
    rw [LinearMap.liftBaseChange_tmul, hLamD]
    simp
  have hγv : γ v = 0 := by
    have : v ∈ LinearMap.ker γ := by
      rw [hker]
      exact Submodule.subset_span (Set.mem_singleton v)
    exact this
  let e2Lin := γ.prod lamA
  have he2_inj : Function.Injective e2Lin := by
    intro x y hxy
    have hγ : γ (x - y) = 0 := by
      have h := congrArg Prod.fst hxy
      change γ x = γ y at h
      rw [map_sub, h, sub_self]
    have hLam : lamA (x - y) = 0 := by
      have h := congrArg Prod.snd hxy
      change lamA x = lamA y at h
      rw [map_sub, h, sub_self]
    have hmem : x - y ∈ Submodule.span A {v} := by
      rw [← hker]
      exact hγ
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨a, ha⟩
    have haz : a = 0 := by
      have h : lamA (a • v) = 0 := by rw [ha, hLam]
      rw [map_smul, hLamAv, smul_eq_mul, mul_one] at h
      exact h
    rw [haz, zero_smul] at ha
    exact sub_eq_zero.mp ha.symm
  have he2_surj : Function.Surjective e2Lin := by
    rintro ⟨ω, a⟩
    obtain ⟨m0, hm0⟩ := hγ_surj ω
    refine ⟨m0 + (a - lamA m0) • v, ?_⟩
    apply Prod.ext
    · simp [e2Lin, hm0, hγv]
    · simp [e2Lin, hLamAv, sub_eq_add_neg]
  let e2 := LinearEquiv.ofBijective e2Lin ⟨he2_inj, he2_surj⟩
  exact e2.symm.trans e1

/-- Abstract Kähler differential decomposition, stated as a `Nonempty` existence. -/
theorem kaehler_sum_equiv_of_laurent_split
    (e : B ≃ₐ[R] LaurentPolynomial A)
    (bB : Module.Basis (Fin 2) B Ω[B ⁄ R]) :
    Nonempty ((Ω[A ⁄ R] × A) ≃ₗ[A] (Fin 2 → A)) :=
  ⟨kaehlerSumEquivOfLaurentSplit e bB⟩

end LaurentSplitting

/-- Explicit direct-sum decomposition of the Kähler differentials of the invariant ring:
`Ω[Y1InvSubalgebra ℓ / R_ℓ] × Y1InvSubalgebra ℓ ≃ₗ (Fin 2 → Y1InvSubalgebra ℓ)`. -/
noncomputable def y1Inv_kaehler_sum_equiv (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (Ω[Y1InvSubalgebra ℓ ⁄ baseRingZ16L ℓ] × Y1InvSubalgebra ℓ) ≃ₗ[Y1InvSubalgebra ℓ]
      (Fin 2 → Y1InvSubalgebra ℓ) :=
  kaehlerSumEquivOfLaurentSplit (R := baseRingZ16L ℓ) (A := Y1InvSubalgebra ℓ)
    (B := Y1RigidRing ℓ) (e := y1RigidEquivLaurentInv ℓ hℓ hℓ2 h3)
    (bB := y1Rigid_kaehler_basis ℓ)


private theorem finrank_baseChange_of_prod_equiv {A K M : Type*} [CommRing A] [Field K]
    [Algebra A K] [AddCommGroup M] [Module A M]
    (e : (M × A) ≃ₗ[A] (Fin 2 → A)) :
    Module.finrank K (K ⊗[A] M) = 1 := by
  let e1 : K ⊗[A] (M × A) ≃ₗ[K] K ⊗[A] (Fin 2 → A) :=
    LinearEquiv.baseChange A K (M × A) (Fin 2 → A) e
  let e2 : K ⊗[A] (Fin 2 → A) ≃ₗ[K] (Fin 2 → K ⊗[A] A) :=
    TensorProduct.piRight A K K (fun _ : Fin 2 => A)
  let e3 : (Fin 2 → K ⊗[A] A) ≃ₗ[K] (Fin 2 → K) :=
    LinearEquiv.piCongrRight (fun _ : Fin 2 => TensorProduct.AlgebraTensorModule.rid A K K)
  let e4 : K ⊗[A] (M × A) ≃ₗ[K] (K ⊗[A] M) × (K ⊗[A] A) :=
    TensorProduct.prodRight A K K M A
  let e5 : ((K ⊗[A] M) × (K ⊗[A] A)) ≃ₗ[K] ((K ⊗[A] M) × K) :=
    LinearEquiv.prodCongr (LinearEquiv.refl K (K ⊗[A] M))
      (TensorProduct.AlgebraTensorModule.rid A K K)
  let e_all : ((K ⊗[A] M) × K) ≃ₗ[K] (Fin 2 → K) :=
    e5.symm.trans (e4.symm.trans (e1.trans (e2.trans e3)))
  have hfin_prod : Module.Finite K ((K ⊗[A] M) × K) :=
    Module.Finite.equiv e_all.symm
  have hfin_M : Module.Finite K (K ⊗[A] M) := by
    exact Module.Finite.of_surjective (LinearMap.fst K (K ⊗[A] M) K)
      (fun x => ⟨(x, 0), rfl⟩)
  have : Module.Finite K (K ⊗[A] M) := hfin_M
  have hprod : Module.finrank K ((K ⊗[A] M) × K) =
      Module.finrank K (K ⊗[A] M) + Module.finrank K K := by
    rw [Module.finrank_prod]
  have h2 : Module.finrank K ((K ⊗[A] M) × K) = 2 := by
    rw [LinearEquiv.finrank_eq e_all, Module.finrank_fin_fun]
  rw [Module.finrank_self] at hprod
  omega

/-- Every field fibre of `Ω[Y1InvSubalgebra ℓ / R_ℓ]` has dimension one. -/
theorem y1Inv_kaehler_finrank_one (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) {k : Type*} [Field k]
    [Algebra (Y1InvSubalgebra ℓ) k] :
    Module.finrank k (k ⊗[Y1InvSubalgebra ℓ]
      Ω[Y1InvSubalgebra ℓ ⁄ baseRingZ16L ℓ]) = 1 :=
  finrank_baseChange_of_prod_equiv (y1Inv_kaehler_sum_equiv ℓ hℓ hℓ2 h3)

/-- Version of `y1Inv_kaehler_finrank_one` for an arbitrary `R_ℓ`-algebra map to a field. -/
theorem y1Inv_kaehler_finrank_one_of_algHom (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) {k : Type*} [Field k]
    [Algebra (baseRingZ16L ℓ) k]
    (φ : Y1InvSubalgebra ℓ →ₐ[baseRingZ16L ℓ] k) :
    letI : Algebra (Y1InvSubalgebra ℓ) k := φ.toRingHom.toAlgebra
    Module.finrank k (k ⊗[Y1InvSubalgebra ℓ]
      Ω[Y1InvSubalgebra ℓ ⁄ baseRingZ16L ℓ]) = 1 := by
  let : Algebra (Y1InvSubalgebra ℓ) k := φ.toRingHom.toAlgebra
  exact y1Inv_kaehler_finrank_one ℓ hℓ hℓ2 h3

theorem y1Inv_kaehler_finrank_one_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ)
    {k : Type*} [Field k] [Algebra (Y1InvSubalgebra ℓ) k] :
    Module.finrank k (k ⊗[Y1InvSubalgebra ℓ]
      Ω[Y1InvSubalgebra ℓ ⁄ baseRingZ16L ℓ]) = 1 :=
  y1Inv_kaehler_finrank_one ℓ (odd_of_prime_ge_five hℓ h5) hℓ.two_le
    (three_dvd_sq_sub_four_of_prime_ge_five hℓ h5)

/-! ## 4. Reducedness over `ℂ` -/

/-- Reducedness of `ℂ ⊗[R_ℓ] Y1InvSubalgebra ℓ`, deduced from the unconditional
reducedness of `ℂ ⊗[R_ℓ] Y1RigidRing ℓ` via the retraction `y1RigidToInv`. -/
theorem y1Inv_complex_isReduced (ℓ : ℕ) [NeZero ℓ] (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    IsReduced (ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ) := by
  let f := Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (Y1InvSubalgebra ℓ).val
  let g := Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (y1RigidToInv ℓ hℓ hℓ2 h3)
  have hgf : ∀ x, g (f x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c a => simp [f, g, y1RigidToInv_invariant]
    | add x y hx hy => simp [map_add, hx, hy]
  exact isReduced_of_injective f.toRingHom (Function.LeftInverse.injective hgf)

/-- Prime-`ℓ`, `ℓ ≥ 5` alias of `y1Inv_complex_isReduced`. -/
theorem y1Inv_complex_isReduced_prime (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ) :
    IsReduced (ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ) :=
  y1Inv_complex_isReduced ℓ (odd_of_prime_ge_five (Fact.out : ℓ.Prime) hℓ5)
    (Fact.out : ℓ.Prime).two_le
    (three_dvd_sq_sub_four_of_prime_ge_five (Fact.out : ℓ.Prime) hℓ5)

/-! ## 5. Explicit gauge-invariant regular functions -/

/-- The `𝔾_m`-invariant regular function `A u^{-4}`. -/
noncomputable def AInv (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) : Y1InvSubalgebra ℓ :=
  invGenElem ℓ hℓ hℓ2 h3 0

/-- The `𝔾_m`-invariant regular function `B u^{-6}`. -/
noncomputable def BInv (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) : Y1InvSubalgebra ℓ :=
  invGenElem ℓ hℓ hℓ2 h3 1

/-- The `𝔾_m`-invariant regular function `x u^{-2}`. -/
noncomputable def xInv (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) : Y1InvSubalgebra ℓ :=
  invGenElem ℓ hℓ hℓ2 h3 2

/-- The `𝔾_m`-invariant regular function `y u^{-3}`. -/
noncomputable def yInv (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) : Y1InvSubalgebra ℓ :=
  invGenElem ℓ hℓ hℓ2 h3 3

/-- The `𝔾_m`-invariant discriminant `Δ u^{-12}`. -/
noncomputable def discInv (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) : Y1InvSubalgebra ℓ :=
  invUZpowElem ℓ hℓ hℓ2 h3 (discElem ℓ) (m := 12) (gmCoaction_discElem ℓ)

@[simp] theorem AInv_val (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (AInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ) =
      Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 0) * uZpow ℓ (-4) := by
  simp [AInv, wt5]

@[simp] theorem BInv_val (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (BInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ) =
      Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 1) * uZpow ℓ (-6) := by
  simp [BInv, wt5]

@[simp] theorem xInv_val (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (xInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ) =
      Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) * uZpow ℓ (-2) := by
  simp [xInv, wt5]

@[simp] theorem yInv_val (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (yInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ) =
      Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 3) * uZpow ℓ (-3) := by
  simp [yInv, wt5]

@[simp] theorem discInv_val (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (discInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ) = discElem ℓ * uZpow ℓ (-12) :=
  invUZpowElem_val ℓ hℓ hℓ2 h3 (discElem ℓ) (m := 12) (gmCoaction_discElem ℓ)

theorem uZpow_pow (ℓ : ℕ) (k : ℤ) (n : ℕ) :
    uZpow ℓ k ^ n = uZpow ℓ (k * n) := by
  simp only [uZpow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

theorem discElem_eq (ℓ : ℕ) :
    discElem ℓ = -16 * (4 * (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 0) :
        Y1RigidRing ℓ) ^ 3 +
      27 * (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 1) : Y1RigidRing ℓ) ^ 2) := by
  simp only [discElem, discPoly, map_add, map_mul, map_pow, map_neg, map_ofNat, embed4to5]
  norm_num

theorem discInv_eq (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    discInv ℓ hℓ hℓ2 h3 =
      -16 * (4 * AInv ℓ hℓ hℓ2 h3 ^ 3 + 27 * BInv ℓ hℓ hℓ2 h3 ^ 2) := by
  apply Subtype.ext
  have h16 : ((16 : Y1InvSubalgebra ℓ) : Y1RigidRing ℓ) = (16 : Y1RigidRing ℓ) := rfl
  have h4 : ((4 : Y1InvSubalgebra ℓ) : Y1RigidRing ℓ) = (4 : Y1RigidRing ℓ) := rfl
  have h27 : ((27 : Y1InvSubalgebra ℓ) : Y1RigidRing ℓ) = (27 : Y1RigidRing ℓ) := rfl
  simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_pow,
    Subalgebra.coe_neg, h16, h4, h27, discInv_val, discElem_eq, AInv_val, BInv_val]
  have hA3 : ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 0) : Y1RigidRing ℓ) *
      uZpow ℓ (-4)) ^ 3 =
      (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 0) : Y1RigidRing ℓ) ^ 3 *
        uZpow ℓ (-12) := by
    rw [mul_pow, uZpow_pow]
    norm_num
  have hB2 : ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 1) : Y1RigidRing ℓ) *
      uZpow ℓ (-6)) ^ 2 =
      (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 1) : Y1RigidRing ℓ) ^ 2 *
        uZpow ℓ (-12) := by
    rw [mul_pow, uZpow_pow]
    norm_num
  rw [hA3, hB2]
  ring

theorem y1CurveElem_eq (ℓ : ℕ) :
    (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 3) : Y1RigidRing ℓ) ^ 2 =
      (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) : Y1RigidRing ℓ) ^ 3 +
        (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 0) : Y1RigidRing ℓ) *
          (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) : Y1RigidRing ℓ) +
        (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 1) : Y1RigidRing ℓ) := by
  have hzero : Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel0 ℓ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, by simp [y1Rel]⟩)
  have hrel : Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel0 ℓ) =
      (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 3) : Y1RigidRing ℓ) ^ 2 -
        (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) : Y1RigidRing ℓ) ^ 3 -
        (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 0) : Y1RigidRing ℓ) *
          (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) : Y1RigidRing ℓ) -
        (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 1) : Y1RigidRing ℓ) := by
    simp [y1Rel0, curveRel, embed4to5]
  rw [hrel] at hzero
  linear_combination hzero

theorem yInv_sq_eq (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    yInv ℓ hℓ hℓ2 h3 ^ 2 =
      xInv ℓ hℓ hℓ2 h3 ^ 3 + AInv ℓ hℓ hℓ2 h3 * xInv ℓ hℓ hℓ2 h3 +
        BInv ℓ hℓ hℓ2 h3 := by
  apply Subtype.ext
  change (yInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ) ^ 2 =
    (xInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ) ^ 3 +
      (AInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ) * (xInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ) +
      (BInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ)
  rw [yInv_val, xInv_val, AInv_val, BInv_val]
  have hy : ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 3) : Y1RigidRing ℓ) *
      uZpow ℓ (-3)) ^ 2 =
      (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 3) : Y1RigidRing ℓ) ^ 2 *
        uZpow ℓ (-6) := by
    rw [mul_pow, uZpow_pow]
    norm_num
  have hx : ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) : Y1RigidRing ℓ) *
      uZpow ℓ (-2)) ^ 3 =
      (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) : Y1RigidRing ℓ) ^ 3 *
        uZpow ℓ (-6) := by
    rw [mul_pow, uZpow_pow]
    norm_num
  have hax : ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 0) : Y1RigidRing ℓ) *
      uZpow ℓ (-4)) *
      ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) : Y1RigidRing ℓ) *
        uZpow ℓ (-2)) =
      ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 0) : Y1RigidRing ℓ) *
        (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) : Y1RigidRing ℓ)) *
        uZpow ℓ (-6) := by
    have hadd : uZpow ℓ (-4) * uZpow ℓ (-2) = uZpow ℓ (-6) := by
      rw [uZpow_add]
      norm_num
    calc ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 0) : Y1RigidRing ℓ) *
          uZpow ℓ (-4)) *
          ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) : Y1RigidRing ℓ) *
            uZpow ℓ (-2))
        = ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 0) : Y1RigidRing ℓ) *
            (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 2) : Y1RigidRing ℓ)) *
            (uZpow ℓ (-4) * uZpow ℓ (-2)) := by ring
      _ = _ := by rw [hadd]
  rw [hy, hx, hax, y1CurveElem_eq]
  ring

theorem discInv_isUnit (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) : IsUnit (discInv ℓ hℓ hℓ2 h3) := by
  let deUnit : (Y1RigidRing ℓ)ˣ := (isUnit_discElem ℓ).unit⁻¹
  have hde : gmCoaction ℓ (deUnit : Y1RigidRing ℓ) =
      LaurentPolynomial.C (deUnit : Y1RigidRing ℓ) * LaurentPolynomial.T (-12) :=
    gmCoaction_unit_inv ℓ (isUnit_discElem ℓ).unit (w := 12)
      (by simpa using gmCoaction_discElem ℓ)
  let dInv : Y1InvSubalgebra ℓ :=
    invUZpowElem ℓ hℓ hℓ2 h3 (deUnit : Y1RigidRing ℓ) (m := -12) hde
  have hmul : discInv ℓ hℓ hℓ2 h3 * dInv = 1 := by
    apply Subtype.ext
    change (discInv ℓ hℓ hℓ2 h3 : Y1RigidRing ℓ) * (dInv : Y1RigidRing ℓ) = 1
    rw [discInv_val]
    change discElem ℓ * uZpow ℓ (-12) *
      ((deUnit : Y1RigidRing ℓ) * uZpow ℓ (-(-12))) = 1
    have hde_mul : discElem ℓ * (deUnit : Y1RigidRing ℓ) = 1 := by
      have hspec : ((isUnit_discElem ℓ).unit : Y1RigidRing ℓ) = discElem ℓ :=
        (isUnit_discElem ℓ).unit_spec
      rw [← hspec]
      change ((isUnit_discElem ℓ).unit : Y1RigidRing ℓ) *
        (((isUnit_discElem ℓ).unit⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) = 1
      exact Units.mul_inv (isUnit_discElem ℓ).unit
    rw [neg_neg]
    calc discElem ℓ * uZpow ℓ (-12) * ((deUnit : Y1RigidRing ℓ) * uZpow ℓ 12)
        = (discElem ℓ * (deUnit : Y1RigidRing ℓ)) * (uZpow ℓ (-12) * uZpow ℓ 12) := by ring
      _ = 1 := by
          rw [hde_mul]
          rw [show uZpow ℓ (-12) * uZpow ℓ 12 = 1 from uZpow_neg_add ℓ 12]
          ring
  exact ⟨⟨discInv ℓ hℓ hℓ2 h3, dInv, hmul,
    Eq.trans (mul_comm dInv (discInv ℓ hℓ hℓ2 h3)) hmul⟩, rfl⟩

end ClassicalEllipticModular.Y1GmQuotientProps
