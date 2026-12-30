import ClassicalEllipticModular.Y1GmQuotientProps
import ClassicalEllipticModular.Y1ConnectednessAnd11
import ClassicalEllipticModular.TateNodalFormalSeries

open scoped TensorProduct
open ClassicalEllipticModular.ModularCurveY1General
open ClassicalEllipticModular.Y1GmQuotient
open ClassicalEllipticModular.Y1GmQuotientProps
open ClassicalEllipticModular.TateNodalFormalSeries

namespace ClassicalEllipticModular.Y1QuotientBridges

/-!
# Priority 13 Module 5 — quotient bridges

Glue between the `𝔾_m`-invariant quotient `Y1InvSubalgebra ℓ`, the connectedness
module (`Y1ConnectednessAnd11`) and the discriminant-ratio specialization machinery
(`TateNodalFormalSeries`).

1. `y1Inv_specialize_disc_ratio_main`, `y1Inv_specialize_disc_ratio_to_Fp` and
   `y1Inv_specialize_disc_ratio_c4_ne_zero`: direct instantiations on
   `Y1InvSubalgebra ℓ` (every prime `ℓ ≥ 5`) with the explicit invariant
   discriminant unit `discInv ℓ` and regular discriminant-ratio function
   `discRatioInv ℓ`.
2. `connectedSpace_y1Inv_complex_of_surjective`: connectedness of the complex
   fibre of `Y1InvSubalgebra ℓ` from `ComplexWeierstrassSurjective ℓ`.
3. `ell11_specialize_disc_ratio_to_Fp` and `ell13_specialize_disc_ratio_to_Fp`:
   instantiations on `Y₁(11)` (`Y1LiteralRing11`) and `Y₁(13)` (`Y1_13_Ring`).
-/

/-- `[Fact ℓ.Prime]` supplies `NeZero ℓ` (no `haveI` needed in proofs). -/
instance instNeZeroOfFactPrime (ℓ : ℕ) [Fact ℓ.Prime] : NeZero ℓ :=
  ⟨(Fact.out : ℓ.Prime).ne_zero⟩

/-! ## 1. Discriminant-ratio specialization on `Y1InvSubalgebra ℓ` -/

/-- The invariant discriminant `Δ u^{-12}` of `Y1InvSubalgebra ℓ` for prime `ℓ ≥ 5`. -/
noncomputable def y1InvDisc (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ) :
    Y1InvSubalgebra ℓ :=
  discInv ℓ (odd_of_prime_ge_five (Fact.out : ℓ.Prime) hℓ5)
    (Fact.out : ℓ.Prime).two_le
    (three_dvd_sq_sub_four_of_prime_ge_five (Fact.out : ℓ.Prime) hℓ5)

theorem y1InvDisc_isUnit (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ) :
    IsUnit (y1InvDisc ℓ hℓ5) :=
  discInv_isUnit ℓ _ _ _

/-- The regular discriminant-ratio function `ℓ^{-8} Δ(E') / Δ(E)` on `Y1InvSubalgebra ℓ`. -/
noncomputable def discRatioInv (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ)
    (discE'_reg : Y1InvSubalgebra ℓ) : Y1InvSubalgebra ℓ :=
  discRatioReg ℓ (Y1InvSubalgebra ℓ) (y1InvDisc ℓ hℓ5) discE'_reg
    (y1InvDisc_isUnit ℓ hℓ5)

/-- Instantiation of `specialize_disc_ratio_main` on `Y1InvSubalgebra ℓ` with the
explicit invariant discriminant unit `discInv ℓ`. -/
theorem y1Inv_specialize_disc_ratio_main
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ)
    (c4_reg discE'_reg : Y1InvSubalgebra ℓ)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ) →ₐ[ℂ] ℂ,
      (ℓ : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[baseRingZ16L ℓ] c4_reg)) ^ 2 *
        φ ((1 : ℂ) ⊗ₜ[baseRingZ16L ℓ] (y1InvDisc ℓ hℓ5)) =
      φ ((1 : ℂ) ⊗ₜ[baseRingZ16L ℓ] discE'_reg)) :
    (ℓ : Y1InvSubalgebra ℓ) ^ 8 * c4_reg ^ 2 * y1InvDisc ℓ hℓ5 = discE'_reg :=
  @specialize_disc_ratio_main ℓ (instNeZeroOfFactPrime ℓ) (Y1InvSubalgebra ℓ) _ _
    (y1Inv_flat_prime ℓ (Fact.out : ℓ.Prime) hℓ5)
    (y1Inv_finiteType_prime ℓ (Fact.out : ℓ.Prime) hℓ5)
    (y1Inv_complex_isReduced_prime ℓ hℓ5)
    c4_reg (y1InvDisc ℓ hℓ5) discE'_reg hC

/-- Instantiation of `specialize_disc_ratio_to_Fp` on `Y1InvSubalgebra ℓ` for every
prime `p ≥ 5`, `p ≠ ℓ`, and compatible `ψ : Y1InvSubalgebra ℓ →+* ZMod p`. -/
theorem y1Inv_specialize_disc_ratio_to_Fp
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ)
    (c4_reg discE'_reg : Y1InvSubalgebra ℓ)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ) →ₐ[ℂ] ℂ,
      (ℓ : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[baseRingZ16L ℓ] c4_reg)) ^ 2 *
        φ ((1 : ℂ) ⊗ₜ[baseRingZ16L ℓ] (y1InvDisc ℓ hℓ5)) =
      φ ((1 : ℂ) ⊗ₜ[baseRingZ16L ℓ] discE'_reg))
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (ψ : Y1InvSubalgebra ℓ →+* ZMod p)
    (hψ : ψ.comp (algebraMap (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ)) =
      reductionModP ℓ p hp5 hpℓ (Fact.out : ℓ.Prime)) :
    (ℓ : ZMod p) ^ 8 * (ψ c4_reg) ^ 2 * ψ (y1InvDisc ℓ hℓ5) = ψ discE'_reg ∧
    (ψ c4_reg) ^ 2 = ψ (discRatioInv ℓ hℓ5 discE'_reg) :=
  @specialize_disc_ratio_to_Fp ℓ (instNeZeroOfFactPrime ℓ) (Fact.out : ℓ.Prime)
    (Y1InvSubalgebra ℓ) _ _
    (y1Inv_flat_prime ℓ (Fact.out : ℓ.Prime) hℓ5)
    (y1Inv_finiteType_prime ℓ (Fact.out : ℓ.Prime) hℓ5)
    (y1Inv_complex_isReduced_prime ℓ hℓ5)
    c4_reg (y1InvDisc ℓ hℓ5) discE'_reg (y1InvDisc_isUnit ℓ hℓ5) hC
    p (inferInstance : Fact p.Prime) hp5 hpℓ ψ hψ

/-- Non-vanishing of `ψ c4_reg` over `ZMod p`, instantiated on `Y1InvSubalgebra ℓ`. -/
theorem y1Inv_specialize_disc_ratio_c4_ne_zero
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ)
    (c4_reg discE'_reg : Y1InvSubalgebra ℓ)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ) →ₐ[ℂ] ℂ,
      (ℓ : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[baseRingZ16L ℓ] c4_reg)) ^ 2 *
        φ ((1 : ℂ) ⊗ₜ[baseRingZ16L ℓ] (y1InvDisc ℓ hℓ5)) =
      φ ((1 : ℂ) ⊗ₜ[baseRingZ16L ℓ] discE'_reg))
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (ψ : Y1InvSubalgebra ℓ →+* ZMod p)
    (hψ : ψ.comp (algebraMap (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ)) =
      reductionModP ℓ p hp5 hpℓ (Fact.out : ℓ.Prime))
    (hdiscE' : IsUnit discE'_reg) :
    ψ c4_reg ≠ 0 :=
  @specialize_disc_ratio_c4_ne_zero ℓ (instNeZeroOfFactPrime ℓ) (Fact.out : ℓ.Prime)
    (Y1InvSubalgebra ℓ) _ _
    (y1Inv_flat_prime ℓ (Fact.out : ℓ.Prime) hℓ5)
    (y1Inv_finiteType_prime ℓ (Fact.out : ℓ.Prime) hℓ5)
    (y1Inv_complex_isReduced_prime ℓ hℓ5)
    c4_reg (y1InvDisc ℓ hℓ5) discE'_reg hC
    p (inferInstance : Fact p.Prime) hp5 hpℓ ψ hψ hdiscE'

/-! ## 2. Complex connectedness of `Y1InvSubalgebra ℓ` -/

/-- For every prime `ℓ ≥ 5`, the complex uniformization hypothesis
`ComplexWeierstrassSurjective ℓ` implies connectedness of the complex fibre of the
invariant quotient `Y1InvSubalgebra ℓ`. -/
theorem connectedSpace_y1Inv_complex_of_surjective
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ)
    (h : Y1ConnectednessAnd11.ComplexWeierstrassSurjective ℓ) :
    ConnectedSpace (PrimeSpectrum (ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ)) := by
  have hℓ : ℓ.Prime := Fact.out
  have hodd : Odd ℓ := odd_of_prime_ge_five hℓ hℓ5
  have h3 : 3 ∣ ℓ ^ 2 - 4 := three_dvd_sq_sub_four_of_prime_ge_five hℓ hℓ5
  obtain ⟨X, tX, cX, nX, Φ, hcont, hsurj⟩ := h
  let s : ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ →ₐ[ℂ]
      ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ :=
    Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (Y1InvSubalgebra ℓ).val
  let g : ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ →ₐ[ℂ]
      ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ :=
    Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (y1RigidToInv ℓ hodd hℓ.two_le h3)
  have hgs : ∀ a, g (s a) = a := by
    intro a
    induction a using TensorProduct.inductionOn with
    | tmul c x =>
        simp [s, g, y1RigidToInv_invariant]
    | add x y hx hy => simp [map_add, hx, hy]
  let Φ' : X → (ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ →ₐ[ℂ] ℂ) :=
    fun x => (Φ x).comp s
  have hcont' : ∀ a, Continuous fun x => Φ' x a := by
    intro a
    change Continuous fun x => Φ x (s a)
    exact hcont (s a)
  have hsurj' : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ) →ₐ[ℂ] ℂ,
      ∃ x, Φ' x = φ := by
    intro φ
    obtain ⟨x, hx⟩ := hsurj (φ.comp g)
    refine ⟨x, ?_⟩
    change (Φ x).comp s = φ
    rw [hx]
    apply AlgHom.ext
    intro a
    change φ (g (s a)) = φ a
    rw [hgs a]
  exact @Y1ConnectednessAnd11.connectedSpace_primeSpectrum_of_continuous_cover
    (ℂ ⊗[baseRingZ16L ℓ] Y1InvSubalgebra ℓ) _ _
    (Y1ConnectednessAnd11.finiteType_tensorProduct_left'
      (R := baseRingZ16L ℓ) (A := ℂ) (B := Y1InvSubalgebra ℓ)
      (y1Inv_finiteType_prime ℓ hℓ hℓ5))
    (y1Inv_complex_isReduced_prime ℓ hℓ5)
    X tX cX nX Φ' hcont' hsurj'

/-! ## 3. Concrete instantiations at `ℓ = 11` and `ℓ = 13` -/

/-- Instantiation of `specialize_disc_ratio_main_to_Fp` on `Y1LiteralRing11`
(the coordinate ring of `Y₁(11)`). -/
theorem ell11_specialize_disc_ratio_to_Fp
    (c4_reg discE_reg discE'_reg : Y1ElevenAudit.Y1LiteralRing11)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L 11] Y1ElevenAudit.Y1LiteralRing11) →ₐ[ℂ] ℂ,
      (11 : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[baseRingZ16L 11] c4_reg)) ^ 2 *
        φ ((1 : ℂ) ⊗ₜ[baseRingZ16L 11] discE_reg) =
      φ ((1 : ℂ) ⊗ₜ[baseRingZ16L 11] discE'_reg))
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hp11 : p ≠ 11)
    (ψ : Y1ElevenAudit.Y1LiteralRing11 →+* ZMod p)
    (hψ : ψ.comp (algebraMap (baseRingZ16L 11) Y1ElevenAudit.Y1LiteralRing11) =
      reductionModP 11 p hp5 hp11 (by norm_num : Nat.Prime 11)) :
    (11 : ZMod p) ^ 8 * (ψ c4_reg) ^ 2 * ψ discE_reg = ψ discE'_reg :=
  @specialize_disc_ratio_main_to_Fp 11 (⟨by norm_num⟩ : NeZero 11)
    (by norm_num : Nat.Prime 11) Y1ElevenAudit.Y1LiteralRing11 _ _
    Y1ConnectednessAnd11.katzMazurY1Curve_11_literal.flat
    Y1ConnectednessAnd11.katzMazurY1Curve_11_literal.finiteType
    Y1ConnectednessAnd11.katzMazurY1Curve_11_literal.reduced_complex
    c4_reg discE_reg discE'_reg hC p (inferInstance : Fact p.Prime) hp5 hp11 ψ hψ

/-- Instantiation of `specialize_disc_ratio_main_to_Fp` on `Y1_13_Ring`
(the affine coordinate ring of `Y₁(13)`). -/
theorem ell13_specialize_disc_ratio_to_Fp
    (c4_reg discE_reg discE'_reg : Y1ConnectednessAnd11.Thirteen.Y1_13_Ring)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L 13] Y1ConnectednessAnd11.Thirteen.Y1_13_Ring) →ₐ[ℂ] ℂ,
      (13 : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[baseRingZ16L 13] c4_reg)) ^ 2 *
        φ ((1 : ℂ) ⊗ₜ[baseRingZ16L 13] discE_reg) =
      φ ((1 : ℂ) ⊗ₜ[baseRingZ16L 13] discE'_reg))
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hp13 : p ≠ 13)
    (ψ : Y1ConnectednessAnd11.Thirteen.Y1_13_Ring →+* ZMod p)
    (hψ : ψ.comp (algebraMap (baseRingZ16L 13)
        Y1ConnectednessAnd11.Thirteen.Y1_13_Ring) =
      reductionModP 13 p hp5 hp13 (by norm_num : Nat.Prime 13)) :
    (13 : ZMod p) ^ 8 * (ψ c4_reg) ^ 2 * ψ discE_reg = ψ discE'_reg :=
  @specialize_disc_ratio_main_to_Fp 13 (⟨by norm_num⟩ : NeZero 13)
    (by norm_num : Nat.Prime 13) Y1ConnectednessAnd11.Thirteen.Y1_13_Ring _ _
    Y1ConnectednessAnd11.Thirteen.katzMazurY1Curve_13.flat
    Y1ConnectednessAnd11.Thirteen.katzMazurY1Curve_13.finiteType
    Y1ConnectednessAnd11.Thirteen.katzMazurY1Curve_13.reduced_complex
    c4_reg discE_reg discE'_reg hC p (inferInstance : Fact p.Prime) hp5 hp13 ψ hψ

end ClassicalEllipticModular.Y1QuotientBridges
