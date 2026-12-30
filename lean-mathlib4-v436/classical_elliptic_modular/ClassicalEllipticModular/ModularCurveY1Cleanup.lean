import ClassicalEllipticModular.ModularCurveY1General

open scoped TensorProduct
open Polynomial Matrix
open ClassicalEllipticModular.ModularCurveY1General

namespace ClassicalEllipticModular.ModularCurveY1Cleanup

/-! ## Part 0: General algebraic helpers

This module contains Priority D cleanup additions:
1. Unconditional reducedness of `ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ` for every
   `ℓ ≥ 1`, via an explicit standard-smooth presentation of relative dimension `0`
   over `ℂ[A, B]`, generic fiber formal unramifiedness over `ℂ(A, B)`, and flatness.
2. An unconditional `KatzMazurY1Curve 11` witness using the genus-one curve
   `y² + y = x³ - x²` localized where `2y + 1` is invertible, plus the odd-degree
   discriminant irreducibility theorem over every field of characteristic `≠ 2`.
-/

/-! ### Variable splitting `MvPolynomial (Fin (n+1)) R ≃ Polynomial (MvPolynomial (Fin n) R)` -/

/-- `Fin (n + 1) ≃ Option (Fin n)` sending the last variable to `none`. -/
noncomputable def finLastEquivOption (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.lastCases none (fun i => some i)
  invFun := fun o => match o with
    | none => Fin.last n
    | some i => i.castSucc
  left_inv := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv := by
    intro o
    cases o with
    | none => simp
    | some j => simp

/-- Split the last variable of `MvPolynomial (Fin (n+1)) R` as a `Polynomial` variable. -/
noncomputable def mvLastEquivPoly (n : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (MvPolynomial.renameEquiv R (finLastEquivOption n)).trans
    (MvPolynomial.optionEquivLeft R (Fin n))

theorem mvLastEquivPoly_X_last (n : ℕ) (R : Type*) [CommSemiring R] :
    mvLastEquivPoly n R (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  simp [mvLastEquivPoly, finLastEquivOption, MvPolynomial.renameEquiv_apply]

theorem mvLastEquivPoly_X_castSucc (n : ℕ) (R : Type*) [CommSemiring R] (i : Fin n) :
    mvLastEquivPoly n R (MvPolynomial.X i.castSucc) =
      Polynomial.C (MvPolynomial.X i) := by
  simp [mvLastEquivPoly, finLastEquivOption, MvPolynomial.renameEquiv_apply]

theorem mvLastEquivPoly_C (n : ℕ) (R : Type*) [CommSemiring R] (r : R) :
    mvLastEquivPoly n R (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  simp [mvLastEquivPoly]

theorem mvLastEquivPoly_rename_castLE (n : ℕ) (R : Type*) [CommSemiring R]
    (p : MvPolynomial (Fin n) R) :
    mvLastEquivPoly n R (MvPolynomial.rename (Fin.castLE (Nat.le_succ n)) p) =
      Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [mvLastEquivPoly_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have hcast : Fin.castLE (Nat.le_succ n) i = i.castSucc := rfl
    have h1 : MvPolynomial.rename (Fin.castLE (Nat.le_succ n)) (p * MvPolynomial.X i) =
        MvPolynomial.rename (Fin.castLE (Nat.le_succ n)) p * MvPolynomial.X i.castSucc := by
      rw [map_mul, MvPolynomial.rename_X, hcast]
    rw [h1, map_mul, hp, mvLastEquivPoly_X_castSucc]
    simp [map_mul]

/-! ### Base change of `MvPolynomial` quotients -/

/-- Base change of a multivariate polynomial quotient along an algebra map. -/
noncomputable def baseChangeMvQuotEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) :
    S ⊗[R] (MvPolynomial (Fin n) R ⧸ I) ≃ₐ[S]
      MvPolynomial (Fin n) S ⧸ Ideal.map (MvPolynomial.map (algebraMap R S)) I := by
  let e1 : S ⊗[R] (MvPolynomial (Fin n) R ⧸ I) ≃ₐ[S]
      (S ⊗[R] MvPolynomial (Fin n) R) ⧸
        Ideal.map (Algebra.TensorProduct.includeRight (R := R) (A := S)
          (B := MvPolynomial (Fin n) R)) I :=
    Algebra.TensorProduct.tensorQuotientEquiv (S := S) (T := MvPolynomial (Fin n) R) (A := S) I
  let e2 : S ⊗[R] MvPolynomial (Fin n) R ≃ₐ[S] MvPolynomial (Fin n) S :=
    MvPolynomial.algebraTensorAlgEquiv R S
  let incR : MvPolynomial (Fin n) R →+* S ⊗[R] MvPolynomial (Fin n) R :=
    Algebra.TensorProduct.includeRight.toRingHom
  have hinc : ∀ p : MvPolynomial (Fin n) R, e2 (incR p) = MvPolynomial.map (algebraMap R S) p := by
    intro p
    change e2 ((1 : S) ⊗ₜ[R] p) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  have hcomp : (e2 : S ⊗[R] MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) S).comp incR =
      MvPolynomial.map (algebraMap R S) :=
    RingHom.ext hinc
  have hJ : Ideal.map (e2 : S ⊗[R] MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) S)
      (Ideal.map (Algebra.TensorProduct.includeRight (R := R) (A := S)
        (B := MvPolynomial (Fin n) R)) I) =
      Ideal.map (MvPolynomial.map (algebraMap R S)) I := by
    change Ideal.map (e2 : S ⊗[R] MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) S)
      (Ideal.map incR I) = _
    rw [Ideal.map_map, hcomp]
  exact e1.trans (Ideal.quotientEquivAlg _ _ e2 hJ.symm)

/-! ### Eliminating a variable with relation `t * s - 1 = 0` -/

/-- For a commutative ring `A` and `f s : A`,
`A[X] / (C f, C s * X - 1) ≃ₐ[A] (A / (f))[1/s]`. -/
noncomputable def polyQuotAwayEquiv (A : Type*) [CommRing A] (f s : A) :
    (Polynomial A ⧸ Ideal.span {Polynomial.C f, Polynomial.C s * Polynomial.X - 1})
      ≃ₐ[A] Localization.Away (Ideal.Quotient.mk (Ideal.span {f}) s) := by
  let I : Ideal A := Ideal.span {f}
  let J : Ideal (Polynomial A) := Ideal.span {Polynomial.C f, Polynomial.C s * Polynomial.X - 1}
  let B := Localization.Away (Ideal.Quotient.mk I s)
  let u : B := IsLocalization.Away.invSelf (Ideal.Quotient.mk I s)
  let φ : Polynomial A →ₐ[A] B := Polynomial.aeval u
  have hcf : φ (Polynomial.C f) = 0 := by
    simp only [φ, Polynomial.aeval_C]
    change algebraMap (A ⧸ I) B (Ideal.Quotient.mk I f) = 0
    have hf : Ideal.Quotient.mk I f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [hf, map_zero]
  have hcs : φ (Polynomial.C s * Polynomial.X - 1) = 0 := by
    simp only [φ, map_sub, map_mul, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
    change algebraMap (A ⧸ I) B (Ideal.Quotient.mk I s) * u - 1 = 0
    rw [IsLocalization.Away.mul_invSelf (Ideal.Quotient.mk I s), sub_self]
  have hker : ∀ a ∈ J, φ a = 0 := by
    have hspan : J ≤ RingHom.ker (φ : Polynomial A →+* B) := by
      refine Ideal.span_le.mpr ?_
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hcf
      · exact hcs
    intro a ha
    have := hspan ha
    simpa [RingHom.mem_ker] using this
  let φbar : (Polynomial A ⧸ J) →ₐ[A] B := Ideal.Quotient.liftₐ J φ hker
  let cAlg : A →ₐ[A] (Polynomial A ⧸ J) :=
    (Ideal.Quotient.mkₐ A J).comp (Polynomial.CAlgHom (R := A) (A := A))
  have hkerI : ∀ a ∈ I, cAlg a = 0 := by
    have hspan : I ≤ RingHom.ker (cAlg : A →+* (Polynomial A ⧸ J)) := by
      refine Ideal.span_le.mpr ?_
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      change Ideal.Quotient.mk J (Polynomial.C f) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    intro a ha
    have := hspan ha
    simpa [RingHom.mem_ker] using this
  let ψ0 : (A ⧸ I) →ₐ[A] (Polynomial A ⧸ J) := Ideal.Quotient.liftₐ I cAlg hkerI
  have hψ0_mk : ∀ a : A, ψ0 (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (Polynomial.C a) := by
    intro a
    change (Ideal.Quotient.lift I cAlg.toRingHom (fun x hx => hkerI x hx))
      (Ideal.Quotient.mk I a) = _
    rw [Ideal.Quotient.lift_mk]
    rfl
  have hψ0_s : ψ0 (Ideal.Quotient.mk I s) = Ideal.Quotient.mk J (Polynomial.C s) := hψ0_mk s
  let xj : Polynomial A ⧸ J := Ideal.Quotient.mk J Polynomial.X
  have hrel : Ideal.Quotient.mk J (Polynomial.C s * Polynomial.X - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hmul1 : Ideal.Quotient.mk J (Polynomial.C s) * xj = 1 := by
    have h : Ideal.Quotient.mk J (Polynomial.C s) * xj - 1 = 0 := by
      simpa [map_mul, map_sub, map_one, xj] using hrel
    exact sub_eq_zero.mp h
  have hmul2 : xj * Ideal.Quotient.mk J (Polynomial.C s) = 1 := by
    rw [mul_comm]; exact hmul1
  have hunit : IsUnit (ψ0 (Ideal.Quotient.mk I s)) := by
    rw [hψ0_s]
    exact ⟨⟨Ideal.Quotient.mk J (Polynomial.C s), xj, hmul1, hmul2⟩, rfl⟩
  let ψ : B →ₐ[A] (Polynomial A ⧸ J) :=
    IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I s) (f := ψ0) hunit
  have hψ_compR : (ψ : B →+* (Polynomial A ⧸ J)).comp (algebraMap (A ⧸ I) B) =
      ψ0.toRingHom := by
    have hlift : (ψ : B →+* (Polynomial A ⧸ J)) =
        IsLocalization.Away.lift (Ideal.Quotient.mk I s) (g := ψ0.toRingHom) hunit := by
      rw [← IsLocalization.Away.liftAlgHom_toRingHom (x := Ideal.Quotient.mk I s)
        (f := ψ0) hunit]
      rfl
    rw [hlift]
    exact IsLocalization.Away.lift_comp _ hunit
  have hψ_algMap : ∀ x : A ⧸ I, ψ (algebraMap (A ⧸ I) B x) = ψ0 x := fun x =>
    congrFun (congrArg DFunLike.coe hψ_compR) x
  have hφbar_C : ∀ a : A, φbar (Ideal.Quotient.mk J (Polynomial.C a)) = φ (Polynomial.C a) := by
    intro a
    change (Ideal.Quotient.lift J φ.toRingHom hker)
      (Ideal.Quotient.mk J (Polynomial.C a)) = _
    rw [Ideal.Quotient.lift_mk]
    rfl
  have hφbar_X : φbar (Ideal.Quotient.mk J Polynomial.X) = u := by
    change (Ideal.Quotient.lift J φ.toRingHom hker)
      (Ideal.Quotient.mk J Polynomial.X) = _
    rw [Ideal.Quotient.lift_mk]
    simp [φ]
  have hcomp1 : φbar.comp ψ = AlgHom.id A B := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk I s))
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    change φbar (ψ (algebraMap (A ⧸ I) B (Ideal.Quotient.mk I a))) =
      algebraMap (A ⧸ I) B (Ideal.Quotient.mk I a)
    rw [hψ_algMap]
    rw [hψ0_mk a]
    rw [hφbar_C]
    simp only [φ, Polynomial.aeval_C]
    change algebraMap (A ⧸ I) B (Ideal.Quotient.mk I a) = _
    rfl
  have hcomp2 : ψ.comp φbar = AlgHom.id A (Polynomial A ⧸ J) := by
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change ψ (φbar (Ideal.Quotient.mk J (Polynomial.C a))) =
        Ideal.Quotient.mk J (Polynomial.C a)
      rw [hφbar_C]
      simp only [φ, Polynomial.aeval_C]
      change ψ (algebraMap (A ⧸ I) B (Ideal.Quotient.mk I a)) = _
      rw [hψ_algMap]
      exact hψ0_mk a
    · change ψ (φbar (Ideal.Quotient.mk J Polynomial.X)) = Ideal.Quotient.mk J Polynomial.X
      rw [hφbar_X]
      have hψu : ψ u = xj := by
        have hψ_alg : ψ (algebraMap (A ⧸ I) B (Ideal.Quotient.mk I s)) =
            Ideal.Quotient.mk J (Polynomial.C s) := by
          rw [hψ_algMap]
          exact hψ0_s
        have hcongr := congrArg (ψ : B → Polynomial A ⧸ J)
          (IsLocalization.Away.mul_invSelf (Ideal.Quotient.mk I s) (S := B))
        simp only [map_mul, map_one] at hcongr
        have hprod : Ideal.Quotient.mk J (Polynomial.C s) * ψ u = 1 := by
          rw [← hψ_alg]
          exact hcongr
        have hcsunit : IsUnit (Ideal.Quotient.mk J (Polynomial.C s)) :=
          ⟨⟨_, xj, hmul1, hmul2⟩, rfl⟩
        exact hcsunit.mul_left_cancel (hprod.trans hmul1.symm)
      exact hψu
  exact AlgEquiv.ofAlgHom φbar ψ hcomp1 hcomp2

/-! ### Basic ring helpers -/

private theorem isUnit_of_mul_eq_one_left {R : Type*} [CommRing R] {a b : R}
    (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm, h]⟩, rfl⟩

private theorem isUnit_of_mul_eq_one_right {R : Type*} [CommRing R] {a b : R}
    (h : a * b = 1) : IsUnit b :=
  ⟨⟨b, a, by rw [mul_comm, h], h⟩, rfl⟩

private theorem isUnit_factor_left {R : Type*} [CommRing R] {a b : R}
    (h : IsUnit (a * b)) : IsUnit a := by
  rcases h with ⟨u, hu⟩
  refine ⟨⟨a, b * ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · calc a * (b * ↑u⁻¹) = (a * b) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv
  · calc b * ↑u⁻¹ * a = (a * b) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv

private theorem isUnit_factor_right {R : Type*} [CommRing R] {a b : R}
    (h : IsUnit (a * b)) : IsUnit b := by
  rcases h with ⟨u, hu⟩
  refine ⟨⟨b, a * ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · calc b * (a * ↑u⁻¹) = (a * b) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv
  · calc a * ↑u⁻¹ * b = (a * b) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv

private theorem isDomain_of_injective_ringHom {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) (hB : IsDomain B) : IsDomain A :=
  @Function.Injective.isDomain B A _ hB _ (A →+* B) _ _ f hf

private theorem isReduced_of_injective_ringHom {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) (hB : IsReduced B) : IsReduced A :=
  @isReduced_of_injective A B _ _ (A →+* B) _ _ f hf hB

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

/-! ### Domain criterion for `y² + y - x³ + x²` -/

/-- The genus-one affine equation `y² + y - x³ + x²` in two variables. -/
noncomputable def quadF (k : Type*) [Field k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2

private lemma uniqueAlgEquiv_fin1_X (k : Type*) [Field k] :
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)) (MvPolynomial.X 0) = Polynomial.X := by
  ext n
  rw [MvPolynomial.coeff_uniqueAlgEquiv, Polynomial.coeff_X]
  by_cases h : n = 1 <;> simp [h, eq_comm]

private lemma quadF_aux_natDegree (k B : Type*) [Field k] [CommRing B] [IsDomain B] [Algebra k B]
    (c : B) (F : Polynomial B) (hF : F = Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c) :
    F.natDegree = 2 := by
  have hF' : F = Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C c) := by
    rw [hF]; ring
  rw [hF']
  have h1 : (Polynomial.X - Polynomial.C c : Polynomial B).natDegree ≤ 1 := by
    simp
  have hlt : (Polynomial.X - Polynomial.C c : Polynomial B).natDegree <
      (Polynomial.X ^ 2 : Polynomial B).natDegree := by
    rw [Polynomial.natDegree_X_pow]; omega
  exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans (Polynomial.natDegree_X_pow 2)

private lemma quadF_aux_monic (k B : Type*) [Field k] [CommRing B] [IsDomain B] [Algebra k B]
    (c : B) (F : Polynomial B) (hF : F = Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c) :
    F.Monic := by
  have hdeg := quadF_aux_natDegree k B c F hF
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hF]
  simp [Polynomial.coeff_X]

private theorem quad_irreducible_core (k B : Type*) [Field k] [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] [Algebra k B] (h2 : (2 : k) ≠ 0)
    (eB : B ≃ₐ[k] Polynomial k) (c : B)
    (F : Polynomial B) (hF : F = Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c)
    (hc : eB c = Polynomial.X ^ 3 - Polynomial.X ^ 2) :
    Prime F := by
  have h4 : (4 : k) ≠ 0 := by
    have h : (4 : k) = 2 * 2 := by norm_num
    rw [h]; exact mul_ne_zero h2 h2
  have hFdeg : F.natDegree = 2 := quadF_aux_natDegree k B c F hF
  have hFmonic : F.Monic := quadF_aux_monic k B c F hF
  have hFne : F ≠ 0 := by
    intro h; rw [h] at hFdeg; simp at hFdeg
  have hroots : F.roots = 0 := by
    rw [Polynomial.roots_eq_zero_iff_not_isRoot hFne]
    intro r hr
    rw [hF] at hr
    have hmain : r ^ 2 + r = c := by
      have h := hr
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
      exact sub_eq_zero.mp h
    have hsq : (2 * r + 1) ^ 2 = 1 + 4 * c := by
      calc (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
        _ = 4 * c + 1 := by rw [hmain]
        _ = 1 + 4 * c := by ring
    have h2p : eB (2 : B) = (2 : Polynomial k) := map_ofNat eB 2
    have h4p : eB (4 : B) = (4 : Polynomial k) := map_ofNat eB 4
    have hsqP : (eB (2 * r + 1)) ^ 2 = 1 + 4 * (Polynomial.X ^ 3 - Polynomial.X ^ 2) := by
      have h := congrArg eB hsq
      simpa [map_add, map_mul, map_pow, map_one, hc, h2p, h4p] using h
    have h4poly : (4 : Polynomial k) = Polynomial.C (4 : k) := by
      have h := map_ofNat (Polynomial.C : k →+* Polynomial k) 4
      simpa using h.symm
    have hrew : (1 + 4 * (Polynomial.X ^ 3 - Polynomial.X ^ 2) : Polynomial k) =
        Polynomial.C (4 : k) * Polynomial.X ^ 3 + (1 - Polynomial.C (4 : k) * Polynomial.X ^ 2) := by
      rw [h4poly]; ring
    have hRdeg : (1 + 4 * (Polynomial.X ^ 3 - Polynomial.X ^ 2) : Polynomial k).natDegree = 3 := by
      rw [hrew]
      have hd1 : (Polynomial.C (4 : k) * Polynomial.X ^ 3 : Polynomial k).natDegree = 3 :=
        Polynomial.natDegree_C_mul_X_pow 3 (4 : k) h4
      have hd2 : (1 - Polynomial.C (4 : k) * Polynomial.X ^ 2 : Polynomial k).natDegree ≤ 2 := by
        have h := Polynomial.natDegree_sub_le (1 : Polynomial k) (Polynomial.C (4 : k) * Polynomial.X ^ 2)
        rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow 2 (4 : k) h4] at h
        simpa using h
      have hlt : (1 - Polynomial.C (4 : k) * Polynomial.X ^ 2 : Polynomial k).natDegree < 3 := by
        omega
      exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hd1]; exact hlt)).trans hd1
    have hLdeg : ((eB (2 * r + 1)) ^ 2 : Polynomial k).natDegree = 3 := by
      rw [hsqP]; exact hRdeg
    rw [Polynomial.natDegree_pow] at hLdeg
    omega
  have hirr : Irreducible F :=
    (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hFmonic (by omega)
      (by omega)).mpr hroots
  exact irreducible_iff_prime.mp hirr

theorem quad_domain (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    IsDomain (MvPolynomial (Fin 2) k ⧸ Ideal.span {quadF k}) := by
  let B := MvPolynomial (Fin 1) k
  let c : B := MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2
  let F : Polynomial B := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c
  have hX : (MvPolynomial.uniqueAlgEquiv k (Fin 1)) (MvPolynomial.X 0) = Polynomial.X :=
    uniqueAlgEquiv_fin1_X k
  have hc : (MvPolynomial.uniqueAlgEquiv k (Fin 1)) c = Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
    simp only [c, map_sub, map_pow, hX]
  have hPrime : Prime F :=
    quad_irreducible_core k B h2 (MvPolynomial.uniqueAlgEquiv k (Fin 1)) c F rfl hc
  have hdomAdv : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hPrime
  have hFmap : mvLastEquivPoly 1 k (quadF k) = F := by
    change mvLastEquivPoly 1 k (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 -
      MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2) = F
    have hlast : (1 : Fin 2) = Fin.last 1 := rfl
    have hzero : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    simp only [map_add, map_sub, map_pow, hlast, hzero,
      mvLastEquivPoly_X_last, mvLastEquivPoly_X_castSucc, F, c]
    ring
  have hI : Ideal.map (mvLastEquivPoly 1 k : MvPolynomial (Fin 2) k →+* Polynomial B)
      (Ideal.span {quadF k}) = Ideal.span {F} := by
    rw [Ideal.map_span, Set.image_singleton]
    have hFmap' : (mvLastEquivPoly 1 k : MvPolynomial (Fin 2) k →+* Polynomial B) (quadF k) = F :=
      hFmap
    rw [hFmap']
  let hEq : (MvPolynomial (Fin 2) k ⧸ Ideal.span {quadF k}) ≃ₐ[k] (AdjoinRoot F) :=
    Ideal.quotientEquivAlg (Ideal.span {quadF k}) (Ideal.span {F}) (mvLastEquivPoly 1 k) hI.symm
  exact isDomain_of_injective_ringHom (hEq : _ →+* _) hEq.injective hdomAdv

private lemma quadF_not_dvd_linear (k : Type*) [Field k] :
    ¬ (quadF k ∣ (2 * MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) k)) := by
  rintro ⟨q, hq⟩
  have h := congrArg (MvPolynomial.aeval (fun _ : Fin 2 => (0 : k))) hq
  have hF0 : MvPolynomial.aeval (fun _ : Fin 2 => (0 : k)) (quadF k) = 0 := by
    simp [quadF]
  have h1 : MvPolynomial.aeval (fun _ : Fin 2 => (0 : k))
      (2 * MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) k) = 1 := by
    simp
  rw [h1, map_mul, hF0, zero_mul] at h
  exact zero_ne_one h.symm

private lemma quad_localization_elem_ne_zero (k : Type*) [Field k] :
    Ideal.Quotient.mk (Ideal.span {quadF k}) (2 * MvPolynomial.X 1 + 1) ≠ 0 := by
  intro hzero
  have hmem : (2 * MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) k) ∈
      Ideal.span {quadF k} :=
    (Ideal.Quotient.eq_zero_iff_mem).mp hzero
  have hdvd : quadF k ∣ (2 * MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) k) :=
    Ideal.mem_span_singleton.mp hmem
  exact quadF_not_dvd_linear k hdvd

theorem quad_localization_domain (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    IsDomain (Localization.Away
      (Ideal.Quotient.mk (Ideal.span {quadF k}) (2 * MvPolynomial.X 1 + 1))) := by
  have : IsDomain (MvPolynomial (Fin 2) k ⧸ Ideal.span {quadF k}) := quad_domain k h2
  exact Localization.Away.isDomain (quad_localization_elem_ne_zero k)

/-! ## Part 1: Unconditional reducedness of `ℂ ⊗ Y1RigidRing ℓ` -/

/-- The base ring `ℂ[A, B]` for the three-variable presentation. -/
private abbrev B0 : Type := MvPolynomial (Fin 2) ℂ

/-- `A = X 0` in `ℂ[A, B]`. -/
private noncomputable def varA : B0 := MvPolynomial.X 0
/-- `B = X 1` in `ℂ[A, B]`. -/
private noncomputable def varB : B0 := MvPolynomial.X 1

/-- The discriminant `Δ = -16(4 A³ + 27 B²)` over `ℂ[A, B]`. -/
private noncomputable def discB0 : B0 :=
  -16 * (4 * MvPolynomial.X 0 ^ 3 + 27 * MvPolynomial.X 1 ^ 2)

/-- Variable splitting `MvPolynomial (Fin 3) ℂ[A,B] ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ`
sending `X i` (`i : Fin 3`) to `X (i+2)` and `C (X j)` to `X j`. -/
noncomputable def splitEquiv :
    MvPolynomial (Fin 3) B0 ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
  let e1 : MvPolynomial (Fin 3) B0 ≃ₐ[ℂ] MvPolynomial (Fin 3 ⊕ Fin 2) ℂ :=
    (MvPolynomial.sumAlgEquiv ℂ (Fin 3) (Fin 2)).symm
  let e2 : MvPolynomial (Fin 3 ⊕ Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2 ⊕ Fin 3) ℂ :=
    MvPolynomial.renameEquiv ℂ (Equiv.sumComm (Fin 3) (Fin 2))
  let e3 : MvPolynomial (Fin 2 ⊕ Fin 3) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.renameEquiv ℂ (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5)
  e1.trans (e2.trans e3)

theorem splitEquiv_X (i : Fin 3) :
    splitEquiv (MvPolynomial.X i) = MvPolynomial.X (Fin.natAdd 2 i) := by
  simp [splitEquiv, MvPolynomial.sumAlgEquiv_symm_X, MvPolynomial.renameEquiv_apply]
  exact finSumFinEquiv_apply_right i

theorem splitEquiv_C_X (j : Fin 2) :
    splitEquiv (MvPolynomial.C (MvPolynomial.X j)) =
      MvPolynomial.X (Fin.castAdd 3 j) := by
  simp [splitEquiv, MvPolynomial.sumAlgEquiv_symm_C_X, MvPolynomial.renameEquiv_apply]
  exact finSumFinEquiv_apply_left j

theorem splitEquiv_C (b : MvPolynomial (Fin 2) ℂ) :
    splitEquiv (MvPolynomial.C b) =
      MvPolynomial.rename (Fin.castAdd 3) b := by
  induction b using MvPolynomial.induction_on with
  | C r => simp [splitEquiv, MvPolynomial.sumAlgEquiv_symm_C_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp [hp, MvPolynomial.rename_X, splitEquiv_C_X]

theorem pderiv_splitEquiv (i : Fin 3) (p : MvPolynomial (Fin 3) B0) :
    MvPolynomial.pderiv (Fin.natAdd 2 i) (splitEquiv p) =
      splitEquiv (MvPolynomial.pderiv i p) := by
  let e1 : MvPolynomial (Fin 3) B0 ≃ₐ[ℂ] MvPolynomial (Fin 3 ⊕ Fin 2) ℂ :=
    (MvPolynomial.sumAlgEquiv ℂ (Fin 3) (Fin 2)).symm
  let e2 : MvPolynomial (Fin 3 ⊕ Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2 ⊕ Fin 3) ℂ :=
    MvPolynomial.renameEquiv ℂ (Equiv.sumComm (Fin 3) (Fin 2))
  let e3 : MvPolynomial (Fin 2 ⊕ Fin 3) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.renameEquiv ℂ (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5)
  have h1 : MvPolynomial.pderiv (Sum.inl i) (e1 p) = e1 (MvPolynomial.pderiv i p) := by
    have h := congrArg (MvPolynomial.sumAlgEquiv ℂ (Fin 3) (Fin 2)).symm
      (MvPolynomial.pderiv_sumAlgEquiv (R := ℂ) (S₁ := Fin 3) (S₂ := Fin 2) i
        ((MvPolynomial.sumAlgEquiv ℂ (Fin 3) (Fin 2)).symm p))
    simpa [e1] using h.symm
  have h2 : MvPolynomial.pderiv (Sum.inr i) (e2 (e1 p)) =
      e2 (MvPolynomial.pderiv (Sum.inl i) (e1 p)) := by
    have h := MvPolynomial.pderiv_rename (R := ℂ)
      (f := (Equiv.sumComm (Fin 3) (Fin 2) : Fin 3 ⊕ Fin 2 → Fin 2 ⊕ Fin 3))
      (Equiv.sumComm (Fin 3) (Fin 2)).injective (Sum.inl i) (e1 p)
    simpa [e2, MvPolynomial.renameEquiv_apply] using h
  have h3 : MvPolynomial.pderiv (Fin.natAdd 2 i) (e3 (e2 (e1 p))) =
      e3 (MvPolynomial.pderiv (Sum.inr i) (e2 (e1 p))) := by
    have h := MvPolynomial.pderiv_rename (R := ℂ)
      (f := (finSumFinEquiv : Fin 2 ⊕ Fin 3 → Fin 5))
      finSumFinEquiv.injective (Sum.inr i) (e2 (e1 p))
    have hfi : (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (Sum.inr i) = Fin.natAdd 2 i :=
      finSumFinEquiv_apply_right i
    simpa [e3, MvPolynomial.renameEquiv_apply, hfi] using h
  change MvPolynomial.pderiv (Fin.natAdd 2 i) (e3 (e2 (e1 p))) =
    e3 (e2 (e1 (MvPolynomial.pderiv i p)))
  rw [h3, h2, h1]

/-- The complex base-change of `Y1RigidRing ℓ`. -/
noncomputable abbrev Y1Complex (ℓ : ℕ) [NeZero ℓ] : Type :=
  MvPolynomial (Fin 5) ℂ ⧸
    Ideal.map (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)) (y1Ideal ℓ)

noncomputable def y1Complex_baseChange (ℓ : ℕ) [NeZero ℓ] :
    ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ ≃ₐ[ℂ] Y1Complex ℓ := by
  unfold Y1RigidRing
  exact baseChangeMvQuotEquiv (R := baseRingZ16L ℓ) (S := ℂ) 5 (y1Ideal ℓ)

/-- The first relation `y² - x³ - A x - B` in `ℂ[A,B][x,y,t]`. -/
private noncomputable def curveRelB : MvPolynomial (Fin 3) B0 :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C varA * MvPolynomial.X 0
    - MvPolynomial.C varB

/-- The mapped `ψ_ℓ` polynomial in `ℂ[x,y,t]` (`A,B` specialized to `ℂ`). -/
private noncomputable def psi5C (ℓ : ℕ) [NeZero ℓ] : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ) (y1Rel ℓ 1)

/-- The preimage of `ψ_ℓ` under `splitEquiv` in `ℂ[A,B][x,y,t]`. -/
private noncomputable def psi3B (ℓ : ℕ) [NeZero ℓ] : MvPolynomial (Fin 3) B0 :=
  splitEquiv.symm (psi5C ℓ)

/-- `∂ψ_ℓ/∂x` in `ℂ[A,B][x,y,t]`. -/
private noncomputable def D3B (ℓ : ℕ) [NeZero ℓ] : MvPolynomial (Fin 3) B0 :=
  MvPolynomial.pderiv 0 (psi3B ℓ)

/-- The smooth locus factor `Δ · 2y · ∂ψ_ℓ/∂x` in `ℂ[A,B][x,y,t]`. -/
private noncomputable def smooth3B (ℓ : ℕ) [NeZero ℓ] : MvPolynomial (Fin 3) B0 :=
  MvPolynomial.C discB0 * (2 * MvPolynomial.X 1) * D3B ℓ

/-- The third relation `t · smooth3B - 1`. -/
private noncomputable def rel2B (ℓ : ℕ) [NeZero ℓ] : MvPolynomial (Fin 3) B0 :=
  MvPolynomial.X 2 * smooth3B ℓ - 1

/-- The three relations over `ℂ[A,B]` in the order `(curve, ψ, t·S - 1)`. -/
private noncomputable def relB (ℓ : ℕ) [NeZero ℓ] : Fin 3 → MvPolynomial (Fin 3) B0 :=
  ![curveRelB, psi3B ℓ, rel2B ℓ]

/-- The ideal of the three relations over `ℂ[A,B]`. -/
private noncomputable def y0Ideal (ℓ : ℕ) [NeZero ℓ] : Ideal (MvPolynomial (Fin 3) B0) :=
  Ideal.span (Set.range (relB ℓ))

/-- The reducedness-test ring `Y0 ℓ`, an `ℂ[A,B]`-algebra with relative dimension `0`. -/
private noncomputable abbrev Y0 (ℓ : ℕ) [NeZero ℓ] : Type :=
  let : CommRing (MvPolynomial (Fin 3) B0) := inferInstance
  MvPolynomial (Fin 3) B0 ⧸ y0Ideal ℓ

private noncomputable instance y0CommRing (ℓ : ℕ) [NeZero ℓ] : CommRing (Y0 ℓ) := by
  unfold Y0
  let : CommRing (MvPolynomial (Fin 3) B0) := inferInstance
  exact Ideal.Quotient.commRing (y0Ideal ℓ)

private noncomputable instance y0Algebra (ℓ : ℕ) [NeZero ℓ] : Algebra B0 (Y0 ℓ) := by
  unfold Y0
  let : CommRing (MvPolynomial (Fin 3) B0) := inferInstance
  exact Ideal.Quotient.algebra B0

private theorem splitEquiv_curveRelB (ℓ : ℕ) [NeZero ℓ] :
    splitEquiv curveRelB = MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ) (y1Rel ℓ 0) := by
  simp [curveRelB, varA, varB, splitEquiv_X, splitEquiv_C_X, y1Rel, y1Rel0,
    curveRel, embed4to5, MvPolynomial.rename_X, MvPolynomial.map_X, map_sub, map_pow,
    map_mul]

private theorem pderiv_one_curveRelB :
    MvPolynomial.pderiv 1 curveRelB = 2 * MvPolynomial.X 1 := by
  simp [curveRelB, varA, varB]

private theorem pderiv_two_curveRelB :
    MvPolynomial.pderiv 2 curveRelB = 0 := by
  simp [curveRelB, varA, varB]

private theorem pderiv_three_psi5C (ℓ : ℕ) [NeZero ℓ] :
    MvPolynomial.pderiv 3 (psi5C ℓ) = 0 := by
  rw [psi5C, MvPolynomial.pderiv_map]
  have h1 : MvPolynomial.pderiv 3 (y1Rel ℓ 1) = 0 := by
    have h := ModularCurveY1General.pderiv_embed4to5_eq ℓ 3 (psiEllPoly ℓ)
    have hp : MvPolynomial.pderiv (3 : Fin 4) (psiEllPoly ℓ) = 0 :=
      ModularCurveY1General.pderiv_psiEllPoly_three ℓ
    have h3 : (Fin.castLE (by decide : 4 ≤ 5) (3 : Fin 4)) = (3 : Fin 5) := rfl
    have h' : MvPolynomial.pderiv (3 : Fin 5) (embed4to5 ℓ (psiEllPoly ℓ)) = 0 := by
      rw [← h3, h, hp, map_zero]
    simpa [y1Rel, y1Rel1] using h'
  rw [h1, map_zero]

private theorem pderiv_four_psi5C (ℓ : ℕ) [NeZero ℓ] :
    MvPolynomial.pderiv 4 (psi5C ℓ) = 0 := by
  rw [psi5C, MvPolynomial.pderiv_map]
  have h1 : MvPolynomial.pderiv 4 (y1Rel ℓ 1) = 0 := by
    have h' : MvPolynomial.pderiv 4 (embed4to5 ℓ (psiEllPoly ℓ)) = 0 :=
      ModularCurveY1General.pderiv_embed4to5_eq_zero_of_four ℓ (psiEllPoly ℓ)
    simpa [y1Rel, y1Rel1] using h'
  rw [h1, map_zero]

private theorem pderiv_one_psi3B (ℓ : ℕ) [NeZero ℓ] :
    MvPolynomial.pderiv 1 (psi3B ℓ) = 0 := by
  apply splitEquiv.injective
  rw [← pderiv_splitEquiv 1 (psi3B ℓ)]
  have hsplit : splitEquiv (psi3B ℓ) = psi5C ℓ := by
    simp [psi3B]
  rw [hsplit]
  have hidx : (Fin.natAdd 2 (1 : Fin 3) : Fin 5) = (3 : Fin 5) := by decide
  rw [hidx]
  exact pderiv_three_psi5C ℓ

private theorem pderiv_two_psi3B (ℓ : ℕ) [NeZero ℓ] :
    MvPolynomial.pderiv 2 (psi3B ℓ) = 0 := by
  apply splitEquiv.injective
  rw [← pderiv_splitEquiv 2 (psi3B ℓ)]
  have hsplit : splitEquiv (psi3B ℓ) = psi5C ℓ := by
    simp [psi3B]
  rw [hsplit]
  have hidx : (Fin.natAdd 2 (2 : Fin 3) : Fin 5) = (4 : Fin 5) := by decide
  rw [hidx]
  exact pderiv_four_psi5C ℓ

private theorem pderiv_two_smooth3B (ℓ : ℕ) [NeZero ℓ] :
    MvPolynomial.pderiv 2 (smooth3B ℓ) = 0 := by
  have hD : MvPolynomial.pderiv 2 (D3B ℓ) = 0 := by
    rw [D3B, MvPolynomial.pderiv_comm]
    simp [pderiv_two_psi3B ℓ]
  have h2X : MvPolynomial.pderiv 2 (2 * MvPolynomial.X 1 : MvPolynomial (Fin 3) B0) = 0 := by
    have h2C : (2 : MvPolynomial (Fin 3) B0) = MvPolynomial.C (2 : B0) :=
      (map_ofNat (MvPolynomial.C : B0 →+* MvPolynomial (Fin 3) B0) 2).symm
    rw [h2C, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    simp
  rw [smooth3B, MvPolynomial.pderiv_mul, hD, mul_zero, add_zero,
    MvPolynomial.pderiv_C_mul, h2X, mul_zero, zero_mul]

private theorem pderiv_two_rel2B (ℓ : ℕ) [NeZero ℓ] :
    MvPolynomial.pderiv 2 (rel2B ℓ) = smooth3B ℓ := by
  simp [rel2B, pderiv_two_smooth3B ℓ]

private theorem pderiv_one_psi3B_zero (ℓ : ℕ) [NeZero ℓ] :
    MvPolynomial.pderiv (1 : Fin 3) (psi3B ℓ) = 0 := pderiv_one_psi3B ℓ

private theorem pderiv_two_psi3B_zero (ℓ : ℕ) [NeZero ℓ] :
    MvPolynomial.pderiv (2 : Fin 3) (psi3B ℓ) = 0 := pderiv_two_psi3B ℓ

private theorem splitEquiv_C_discB0 (ℓ : ℕ) [NeZero ℓ] :
    splitEquiv (MvPolynomial.C discB0) =
      MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
        (ModularCurveY1General.embed4to5 ℓ (discPoly ℓ)) := by
  rw [splitEquiv_C]
  simp only [discB0, discPoly, ModularCurveY1General.embed4to5,
    map_neg, map_mul, map_add, map_pow, map_ofNat,
    MvPolynomial.rename_X, MvPolynomial.map_X]
  rfl

private theorem splitEquiv_D3B (ℓ : ℕ) [NeZero ℓ] :
    splitEquiv (D3B ℓ) =
      MvPolynomial.pderiv 2
        (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
          (ModularCurveY1General.embed4to5 ℓ (psiEllPoly ℓ))) := by
  rw [D3B, ← pderiv_splitEquiv 0 (psi3B ℓ)]
  have hsplit : splitEquiv (psi3B ℓ) = psi5C ℓ := by
    simp [psi3B]
  have hy : y1Rel ℓ 1 = ModularCurveY1General.embed4to5 ℓ (psiEllPoly ℓ) := by
    simp [y1Rel, y1Rel1]
  rw [hsplit]
  have hidx : (Fin.natAdd 2 (0 : Fin 3) : Fin 5) = (2 : Fin 5) := by decide
  rw [hidx, psi5C, hy]

private theorem splitEquiv_two_X_one :
    splitEquiv (2 * MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) B0) =
      2 * MvPolynomial.X (3 : Fin 5) := by
  rw [map_mul, map_ofNat, splitEquiv_X]
  rfl

private theorem splitEquiv_smooth3B (ℓ : ℕ) [NeZero ℓ] :
    splitEquiv (smooth3B ℓ) =
      MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
        (ModularCurveY1General.embed4to5 ℓ (smoothLocPoly ℓ)) := by
  have hp : MvPolynomial.pderiv 2
      (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
        (ModularCurveY1General.embed4to5 ℓ (psiEllPoly ℓ))) =
      MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
        (ModularCurveY1General.embed4to5 ℓ
          (MvPolynomial.pderiv 2 (psiEllPoly ℓ))) := by
    rw [MvPolynomial.pderiv_map]
    congr 1
    have h := ModularCurveY1General.pderiv_embed4to5_eq ℓ 2 (psiEllPoly ℓ)
    have h2 : (Fin.castLE (by decide : 4 ≤ 5) (2 : Fin 4)) = (2 : Fin 5) := rfl
    simpa [h2] using h
  rw [smooth3B, map_mul, map_mul, splitEquiv_C_discB0 ℓ, splitEquiv_two_X_one,
    splitEquiv_D3B ℓ, hp]
  simp [smoothLocPoly, jacDetPoly, ModularCurveY1General.embed4to5,
    MvPolynomial.rename_X, map_mul, map_ofNat]
  ring

private theorem splitEquiv_relB (ℓ : ℕ) [NeZero ℓ] (i : Fin 3) :
    splitEquiv (relB ℓ i) =
      MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ) (y1Rel ℓ i) := by
  fin_cases i
  · simp [relB, splitEquiv_curveRelB ℓ]
  · simp [relB, psi3B, psi5C]
  · change splitEquiv (relB ℓ 2) =
      MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ) (y1Rel ℓ 2)
    have hL : splitEquiv (relB ℓ 2) =
        MvPolynomial.X (Fin.natAdd 2 (2 : Fin 3)) *
          MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
            (ModularCurveY1General.embed4to5 ℓ (smoothLocPoly ℓ)) - 1 := by
      simp [relB, rel2B, splitEquiv_X, splitEquiv_smooth3B ℓ, map_sub, map_mul, map_one]
    have hR : MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ) (y1Rel ℓ 2) =
        MvPolynomial.X 4 *
          MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)
            (ModularCurveY1General.embed4to5 ℓ (smoothLocPoly ℓ)) - 1 := by
      simp [y1Rel, y1Rel2, map_sub, map_mul, map_one, MvPolynomial.map_X]
    rw [hL, hR]
    have hidx : (Fin.natAdd 2 (2 : Fin 3) : Fin 5) = (4 : Fin 5) := by decide
    rw [hidx]

private theorem splitEquiv_map_y0Ideal (ℓ : ℕ) [NeZero ℓ] :
    Ideal.map (splitEquiv : MvPolynomial (Fin 3) B0 →+* MvPolynomial (Fin 5) ℂ)
      (y0Ideal ℓ) =
      Ideal.map (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)) (y1Ideal ℓ) := by
  rw [y0Ideal, y1Ideal, Ideal.map_span, Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
    exact ⟨y1Rel ℓ i, ⟨i, rfl⟩, (splitEquiv_relB ℓ i).symm⟩
  · rintro ⟨x, ⟨i, rfl⟩, hp⟩
    exact ⟨relB ℓ i, ⟨i, rfl⟩, (splitEquiv_relB ℓ i).trans hp⟩

/-- The isomorphism `Y0 ℓ ≃ₐ[ℂ] Y1Complex ℓ`. -/
noncomputable def y0EquivY1Complex (ℓ : ℕ) [NeZero ℓ] :
    Y0 ℓ ≃ₐ[ℂ] Y1Complex ℓ :=
  Ideal.quotientEquivAlg (y0Ideal ℓ)
    (Ideal.map (MvPolynomial.map (algebraMap (baseRingZ16L ℓ) ℂ)) (y1Ideal ℓ))
    splitEquiv (splitEquiv_map_y0Ideal ℓ).symm

/-! ### Standard smooth presentation of `Y0 ℓ` over `ℂ[A,B]` -/

private theorem y0Generators_aeval_eq_mk (ℓ : ℕ) [NeZero ℓ] :
    MvPolynomial.aeval (fun i : Fin 3 =>
      Ideal.Quotient.mk (y0Ideal ℓ) (MvPolynomial.X i)) =
      Ideal.Quotient.mkₐ B0 (y0Ideal ℓ) := by
  ext i
  simp

private noncomputable def y0Generators (ℓ : ℕ) [NeZero ℓ] :
    Algebra.Generators B0 (Y0 ℓ) (Fin 3) :=
  Algebra.Generators.ofSurjective
    (fun i : Fin 3 => Ideal.Quotient.mk (y0Ideal ℓ) (MvPolynomial.X i))
    (by
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y0Ideal ℓ) x
      refine ⟨p, ?_⟩
      change MvPolynomial.aeval (fun i : Fin 3 =>
        Ideal.Quotient.mk (y0Ideal ℓ) (MvPolynomial.X i)) p =
          Ideal.Quotient.mk (y0Ideal ℓ) p
      rw [y0Generators_aeval_eq_mk ℓ]
      rfl)

private theorem y0Generators_ker (ℓ : ℕ) [NeZero ℓ] :
    (y0Generators ℓ).ker = y0Ideal ℓ := by
  rw [Algebra.Generators.ker_eq_ker_aeval_val]
  have hval : (MvPolynomial.aeval (y0Generators ℓ).val :
      MvPolynomial (Fin 3) B0 →ₐ[B0] Y0 ℓ) =
      MvPolynomial.aeval (fun i : Fin 3 =>
        Ideal.Quotient.mk (y0Ideal ℓ) (MvPolynomial.X i)) := rfl
  rw [hval, y0Generators_aeval_eq_mk ℓ]
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

private noncomputable def y0Presentation (ℓ : ℕ) [NeZero ℓ] :
    Algebra.Presentation B0 (Y0 ℓ) (Fin 3) (Fin 3) :=
  Algebra.Presentation.mk (y0Generators ℓ) (relB ℓ) (by
    show y0Ideal ℓ = (y0Generators ℓ).ker
    exact (y0Generators_ker ℓ).symm)

private noncomputable def y0PreSubmersivePresentation (ℓ : ℕ) [NeZero ℓ] :
    Algebra.PreSubmersivePresentation B0 (Y0 ℓ) (Fin 3) (Fin 3) :=
  Algebra.PreSubmersivePresentation.mk (y0Presentation ℓ) id Function.injective_id

private theorem y0Jac_entry_10 (ℓ : ℕ) [NeZero ℓ] :
    (y0PreSubmersivePresentation ℓ).jacobiMatrix 1 0 = 2 * MvPolynomial.X 1 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 1 curveRelB = 2 * MvPolynomial.X 1
  exact pderiv_one_curveRelB

private theorem y0Jac_entry_11 (ℓ : ℕ) [NeZero ℓ] :
    (y0PreSubmersivePresentation ℓ).jacobiMatrix 1 1 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 1 (psi3B ℓ) = 0
  exact pderiv_one_psi3B_zero ℓ

private theorem y0Jac_entry_20 (ℓ : ℕ) [NeZero ℓ] :
    (y0PreSubmersivePresentation ℓ).jacobiMatrix 2 0 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 2 curveRelB = 0
  exact pderiv_two_curveRelB

private theorem y0Jac_entry_21 (ℓ : ℕ) [NeZero ℓ] :
    (y0PreSubmersivePresentation ℓ).jacobiMatrix 2 1 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 2 (psi3B ℓ) = 0
  exact pderiv_two_psi3B_zero ℓ

private theorem y0Jac_entry_01 (ℓ : ℕ) [NeZero ℓ] :
    (y0PreSubmersivePresentation ℓ).jacobiMatrix 0 1 = D3B ℓ := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 0 (psi3B ℓ) = D3B ℓ
  rfl

private theorem y0Jac_entry_22 (ℓ : ℕ) [NeZero ℓ] :
    (y0PreSubmersivePresentation ℓ).jacobiMatrix 2 2 = smooth3B ℓ := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 2 (rel2B ℓ) = smooth3B ℓ
  exact pderiv_two_rel2B ℓ

private theorem y0Jac_det (ℓ : ℕ) [NeZero ℓ] :
    (y0PreSubmersivePresentation ℓ).jacobiMatrix.det =
      - (D3B ℓ * (2 * MvPolynomial.X 1) * smooth3B ℓ) := by
  rw [Matrix.det_fin_three]
  simp only [y0Jac_entry_10 ℓ, y0Jac_entry_11 ℓ, y0Jac_entry_20 ℓ, y0Jac_entry_21 ℓ,
    y0Jac_entry_01 ℓ, y0Jac_entry_22 ℓ]
  ring

private theorem y0PreSubmersivePresentation_jacobian_isUnit (ℓ : ℕ) [NeZero ℓ] :
    IsUnit (y0PreSubmersivePresentation ℓ).jacobian := by
  let q : MvPolynomial (Fin 3) B0 →+* Y0 ℓ := Ideal.Quotient.mk (y0Ideal ℓ)
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  let : Algebra (MvPolynomial (Fin 3) B0) (Y0 ℓ) := (y0Generators ℓ).instRing
  change IsUnit (algebraMap (MvPolynomial (Fin 3) B0) (Y0 ℓ)
    (y0PreSubmersivePresentation ℓ).jacobiMatrix.det)
  rw [(y0Generators ℓ).algebraMap_eq]
  rw [show (MvPolynomial.aeval (y0Generators ℓ).val) =
      Ideal.Quotient.mkₐ B0 (y0Ideal ℓ) from y0Generators_aeval_eq_mk ℓ]
  change IsUnit (q ((y0PreSubmersivePresentation ℓ).jacobiMatrix.det))
  have hrel : q (relB ℓ 2) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨2, rfl⟩
  have hu : q (MvPolynomial.X 2) * q (smooth3B ℓ) = 1 := by
    have h : q (MvPolynomial.X 2 * smooth3B ℓ - 1) = 0 := by
      simpa [relB, rel2B] using hrel
    simp only [map_sub, map_mul, map_one] at h
    exact sub_eq_zero.mp h
  have hSunit : IsUnit (q (smooth3B ℓ)) := isUnit_of_mul_eq_one_right (R := Y0 ℓ) hu
  have hsmooth_eq : q (smooth3B ℓ) =
      q (MvPolynomial.C discB0) * q (2 * MvPolynomial.X 1) * q (D3B ℓ) := by
    simp [smooth3B, map_mul]
  have hD2y : IsUnit (q (MvPolynomial.C discB0) * q (2 * MvPolynomial.X 1) * q (D3B ℓ)) := by
    rwa [← hsmooth_eq]
  have hDunit : IsUnit (q (D3B ℓ)) := isUnit_factor_right (R := Y0 ℓ) hD2y
  have hdisc2y : IsUnit (q (MvPolynomial.C discB0) * q (2 * MvPolynomial.X 1)) :=
    isUnit_factor_left (R := Y0 ℓ) hD2y
  have h2y : IsUnit (q (2 * MvPolynomial.X 1)) := isUnit_factor_right (R := Y0 ℓ) hdisc2y
  have hmul : IsUnit (q (D3B ℓ) * q (2 * MvPolynomial.X 1) * q (smooth3B ℓ)) :=
    (hDunit.mul h2y).mul hSunit
  have hneg : IsUnit (- (q (D3B ℓ) * q (2 * MvPolynomial.X 1) * q (smooth3B ℓ))) :=
    IsUnit.neg hmul
  rw [y0Jac_det ℓ]
  simpa only [map_neg, map_mul] using hneg

private noncomputable def y0SubmersivePresentation (ℓ : ℕ) [NeZero ℓ] :
    Algebra.SubmersivePresentation B0 (Y0 ℓ) (Fin 3) (Fin 3) :=
  Algebra.SubmersivePresentation.mk (y0PreSubmersivePresentation ℓ)
    (y0PreSubmersivePresentation_jacobian_isUnit ℓ)

private theorem y0_isStandardSmooth (ℓ : ℕ) [NeZero ℓ] :
    Algebra.IsStandardSmooth B0 (Y0 ℓ) :=
  (y0SubmersivePresentation ℓ).isStandardSmooth

private theorem y0_isStandardSmoothDim0 (ℓ : ℕ) [NeZero ℓ] :
    Algebra.IsStandardSmoothOfRelativeDimension 0 B0 (Y0 ℓ) :=
  (y0SubmersivePresentation ℓ).isStandardSmoothOfRelativeDimension (by
    unfold Algebra.Presentation.dimension
    simp)

private theorem y0_smooth (ℓ : ℕ) [NeZero ℓ] : Algebra.Smooth B0 (Y0 ℓ) := by
  have hstd := y0_isStandardSmooth ℓ
  have hring : (algebraMap B0 (Y0 ℓ)).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  exact RingHom.smooth_algebraMap.mp (RingHom.IsStandardSmooth.smooth hring)

private theorem y0_flat (ℓ : ℕ) [NeZero ℓ] : Module.Flat B0 (Y0 ℓ) :=
  @Algebra.Smooth.flat B0 (Y0 ℓ) _ _ _ (y0_smooth ℓ)

private theorem y0_isReduced (ℓ : ℕ) [NeZero ℓ] : IsReduced (Y0 ℓ) := by
  let K := FractionRing B0
  let YK := K ⊗[B0] Y0 ℓ
  have hstd : RingHom.IsStandardSmoothOfRelativeDimension 0 (algebraMap B0 (Y0 ℓ)) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 0).mpr (y0_isStandardSmoothDim0 ℓ)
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
      (Algebra.TensorProduct.includeRight (R := B0) (A := K) (B := Y0 ℓ)) :=
    @Algebra.TensorProduct.includeRight_injective B0 K (Y0 ℓ) _ _ _ _ _ (y0_flat ℓ)
      (IsFractionRing.injective B0 K)
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := B0) (A := K) (B := Y0 ℓ)) hinj

private theorem y1Complex_isReduced (ℓ : ℕ) [NeZero ℓ] : IsReduced (Y1Complex ℓ) := by
  have h0 : IsReduced (Y0 ℓ) := y0_isReduced ℓ
  exact isReduced_of_injective_ringHom (y0EquivY1Complex ℓ).symm.toRingHom
    (fun x y hxy => (y0EquivY1Complex ℓ).symm.injective hxy) h0

/-- **Unconditional reducedness** of `ℂ ⊗[ℤ[1/6ℓ]] Y1RigidRing ℓ` for all `ℓ ≥ 1`. -/
instance y1RigidRing_complex_isReduced (ℓ : ℕ) [NeZero ℓ] :
    IsReduced (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ) := by
  have h := y1Complex_isReduced ℓ
  exact isReduced_of_injective_ringHom (y1Complex_baseChange ℓ).toRingHom
    (fun x y hxy => (y1Complex_baseChange ℓ).injective hxy) h

/-- The requested prime-`ℓ ≥ 5` instance alias. -/
theorem y1RigidRing_complex_isReduced_prime (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ : 5 ≤ ℓ) :
    IsReduced (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  exact y1RigidRing_complex_isReduced ℓ

/-- `specialize_sq_relation_y1RigidRing` with the reducedness hypothesis discharged. -/
theorem specialize_sq_relation_y1RigidRing_unconditional
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ)
    (F G : Y1RigidRing ℓ)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ) →ₐ[ℂ] ℂ,
      (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F)) ^ 2 =
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] G)) :
    F ^ 2 = G :=
  ModularCurveY1General.specialize_sq_relation_y1RigidRing ℓ hℓ hℓ5 F G hC

/-! ## Part 2: Unconditional `KatzMazurY1Curve 11` -/

private abbrev R11 : Type := baseRingZ16L 11

/-- `y² + y - x³ + x²` in variables `(x, y, t) = (X0, X1, X2)` over `ℤ[1/66]`. -/
private noncomputable def f11 : MvPolynomial (Fin 3) R11 :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2

/-- The localization relation `(2y + 1) t - 1`. -/
private noncomputable def g11 : MvPolynomial (Fin 3) R11 :=
  (2 * MvPolynomial.X 1 + 1) * MvPolynomial.X 2 - 1

private noncomputable def rel11 : Fin 2 → MvPolynomial (Fin 3) R11 := ![f11, g11]

private noncomputable def ideal11 : Ideal (MvPolynomial (Fin 3) R11) :=
  Ideal.span (Set.range rel11)

/-- The coordinate ring of the principal open `D(2y + 1)` of `y² + y = x³ - x²`. -/
private noncomputable abbrev CoordRing11 : Type :=
  let : CommRing (MvPolynomial (Fin 3) R11) := inferInstance
  MvPolynomial (Fin 3) R11 ⧸ ideal11

private noncomputable instance coord11CommRing : CommRing CoordRing11 := by
  unfold CoordRing11
  let : CommRing (MvPolynomial (Fin 3) R11) := inferInstance
  exact Ideal.Quotient.commRing ideal11

private noncomputable instance coord11Algebra : Algebra R11 CoordRing11 := by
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
    isUnit_of_mul_eq_one_left (R := CoordRing11) hu
  rw [coord11Jac_det]
  rw [map_pow]
  exact hunit.pow 2

private noncomputable def coord11SubmersivePresentation :
    Algebra.SubmersivePresentation R11 CoordRing11 (Fin 3) (Fin 2) :=
  Algebra.SubmersivePresentation.mk coord11PrePresentation
    coord11PrePresentation_jacobian_isUnit

private theorem coord11_isStandardSmooth :
    Algebra.IsStandardSmooth R11 CoordRing11 :=
  coord11SubmersivePresentation.isStandardSmooth

private theorem coord11_smooth : Algebra.Smooth R11 CoordRing11 := by
  have hstd := coord11_isStandardSmooth
  have hring : (algebraMap R11 CoordRing11).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  exact RingHom.smooth_algebraMap.mp (RingHom.IsStandardSmooth.smooth hring)

private theorem coord11_flat : Module.Flat R11 CoordRing11 :=
  @Algebra.Smooth.flat R11 CoordRing11 _ _ _ coord11_smooth

private theorem coord11_finiteType : Algebra.FiniteType R11 CoordRing11 :=
  coord11Generators.finiteType

/-- For every field `k` with an `R11`-algebra structure, `k ⊗[R11] CoordRing11` is a domain. -/
private theorem coord11_tensor_isDomain (k : Type*) [Field k] [Algebra R11 k] :
    IsDomain (k ⊗[R11] CoordRing11) := by
  have h2 : (2 : k) ≠ 0 := by
    intro hzero
    have hunit : IsUnit (2 : k) := by
      have h := (isUnit_two_baseRingZ16L 11).map (algebraMap R11 k)
      simpa only [map_ofNat] using h
    rw [hzero] at hunit
    exact not_isUnit_zero hunit
  -- Step 1: base change of the quotient
  let I_k : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.map (MvPolynomial.map (algebraMap R11 k)) ideal11
  let e1 : k ⊗[R11] CoordRing11 ≃ₐ[k] MvPolynomial (Fin 3) k ⧸ I_k :=
    baseChangeMvQuotEquiv (R := R11) (S := k) 3 ideal11
  -- Step 2: split the last variable `t`
  let f11k : MvPolynomial (Fin 3) k := MvPolynomial.map (algebraMap R11 k) f11
  let g11k : MvPolynomial (Fin 3) k := MvPolynomial.map (algebraMap R11 k) g11
  let s2 : MvPolynomial (Fin 2) k := 2 * MvPolynomial.X 1 + 1
  let Jpoly : Ideal (Polynomial (MvPolynomial (Fin 2) k)) :=
    Ideal.span {Polynomial.C (quadF k), Polynomial.C s2 * Polynomial.X - 1}
  have hI_k_span : I_k = Ideal.span {f11k, g11k} := by
    have hr : Set.range rel11 = {f11, g11} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [rel11]
      · intro hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨0, by simp [rel11]⟩
        · exact ⟨1, by simp [rel11]⟩
    dsimp only [I_k]
    rw [ideal11, hr, Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨f11, Or.inl rfl, rfl⟩
      · exact ⟨g11, Or.inr rfl, rfl⟩
  have hmap_f11 : mvLastEquivPoly 2 k f11k = Polynomial.C (quadF k) := by
    have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
    have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
    dsimp only [f11k]
    simp only [f11, map_add, map_sub, map_pow, MvPolynomial.map_X]
    rw [h0, h1, mvLastEquivPoly_X_castSucc, mvLastEquivPoly_X_castSucc]
    simp only [quadF, map_add, map_sub, map_pow]
  have hmap_g11 : mvLastEquivPoly 2 k g11k = Polynomial.C s2 * Polynomial.X - 1 := by
    have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
    have h2idx : (2 : Fin 3) = Fin.last 2 := rfl
    dsimp only [g11k]
    simp only [g11, map_sub, map_mul, map_add, map_one, map_ofNat, MvPolynomial.map_X]
    rw [h1, h2idx, mvLastEquivPoly_X_last, mvLastEquivPoly_X_castSucc]
    simp only [s2, map_add, map_mul, map_one, map_ofNat]
  have hmap_I_k : Ideal.map (mvLastEquivPoly 2 k : MvPolynomial (Fin 3) k →+*
      Polynomial (MvPolynomial (Fin 2) k)) I_k = Jpoly := by
    dsimp only [Jpoly]
    rw [hI_k_span, Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, (rfl | rfl), rfl⟩
      · exact Or.inl hmap_f11
      · exact Or.inr hmap_g11
    · intro hx
      rcases hx with rfl | rfl
      · exact ⟨f11k, Or.inl rfl, hmap_f11⟩
      · exact ⟨g11k, Or.inr rfl, hmap_g11⟩
  let e2 : (MvPolynomial (Fin 3) k ⧸ I_k) ≃ₐ[k]
      (Polynomial (MvPolynomial (Fin 2) k) ⧸ Jpoly) :=
    Ideal.quotientEquivAlg I_k Jpoly (mvLastEquivPoly 2 k) hmap_I_k.symm
  let e3 : (Polynomial (MvPolynomial (Fin 2) k) ⧸ Jpoly) ≃ₐ[MvPolynomial (Fin 2) k]
      Localization.Away (Ideal.Quotient.mk (Ideal.span {quadF k}) s2) :=
    polyQuotAwayEquiv (MvPolynomial (Fin 2) k) (quadF k) s2
  let eRing : k ⊗[R11] CoordRing11 ≃+*
      Localization.Away (Ideal.Quotient.mk (Ideal.span {quadF k}) s2) :=
    e1.toRingEquiv.trans (e2.toRingEquiv.trans e3.toRingEquiv)
  have hdomLoc : IsDomain (Localization.Away
      (Ideal.Quotient.mk (Ideal.span {quadF k}) s2)) := by
    simpa [s2] using quad_localization_domain k h2
  exact isDomain_of_injective_ringHom (eRing : _ →+* _) eRing.injective hdomLoc

/-- **Unconditional witness** for `KatzMazurY1Curve 11`. -/
noncomputable def katzMazurY1Curve_11 : KatzMazurY1Curve 11 where
  CoordRing := CoordRing11
  commRing := inferInstance
  algebra := inferInstance
  smooth := coord11_smooth
  flat := coord11_flat
  finiteType := coord11_finiteType
  reduced_complex := by
    have hdom : IsDomain (ℂ ⊗[baseRingZ16L 11] CoordRing11) :=
      coord11_tensor_isDomain ℂ
    exact isReduced_of_isDomain (ℂ ⊗[baseRingZ16L 11] CoordRing11)
  geom_connected := fun k _ _ _ => by
    have hdom : IsDomain (k ⊗[baseRingZ16L 11] CoordRing11) :=
      coord11_tensor_isDomain k
    exact primeSpectrum_connectedSpace_of_isDomain (k ⊗[baseRingZ16L 11] CoordRing11)

end ClassicalEllipticModular.ModularCurveY1Cleanup
