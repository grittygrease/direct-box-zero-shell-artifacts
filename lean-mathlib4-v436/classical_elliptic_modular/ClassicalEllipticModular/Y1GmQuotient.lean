import ClassicalEllipticModular.ModularCurveY1Cleanup
import ClassicalEllipticModular.Y1GaugeFixedCurve
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Kaehler.Basic

open scoped TensorProduct
open LaurentPolynomial
open ClassicalEllipticModular.ModularCurveY1General

namespace ClassicalEllipticModular.Y1GmQuotient

/-!
# Priority 13 — `Y₁(ℓ)` as the genuine degree-0 `𝔾_m`-invariant quotient

This module constructs the genuine categorical `𝔾_m`-invariant subring
`Y1InvSubalgebra ℓ` of the universal rigid moduli ring `Y1RigidRing ℓ` over
`R_ℓ = ℤ[1/6, 1/ℓ]` for every odd `ℓ ≥ 5` with `3 ∤ ℓ` (in particular every
prime `ℓ ≥ 5`), proves the global weight-1 unit `u_ℓ`, the Laurent splitting
`Y1RigidRing ℓ ≃ₐ[R_ℓ] A₀[T;T⁻¹]`, the quotient identification
`A₀ ≃ₐ[R_ℓ] Y1RigidRing ℓ ⧸ (u_ℓ - 1)`, trivial `𝔾_m`-stabilizers, unconditional
smoothness/flatness/finite presentation of `A₀` over `R_ℓ`, relative dimension 1
via Kähler differentials, and reducedness of the complex base change.
-/

/-! ## 1. Weights and weighted homogeneity of the division polynomial `ψ_ℓ` -/

/-- Weights of `(A, B, x)` in `MvPolynomial (Fin 3) R`. -/
def wt3 : Fin 3 → ℤ := ![4, 6, 2]

/-- Weights of `(A, B, x, y)` in `MvPolynomial (Fin 4) R`. -/
def wt4 : Fin 4 → ℤ := ![4, 6, 2, 3]

/-- Weight of `preΨ' n` under the `𝔾_m`-scaling `(A,B,x) ↦ (u⁴A, u⁶B, u²x)`. -/
def prePsiWeight (n : ℕ) : ℤ :=
  if n % 2 = 1 then (n : ℤ) ^ 2 - 1 else (n : ℤ) ^ 2 - 4

/-- Weights of `(A, B, x, y, t)` in `MvPolynomial (Fin 5) R`, depending on `ℓ`. -/
def wt5 (ℓ : ℕ) : Fin 5 → ℤ := ![4, 6, 2, 3, -(13 + prePsiWeight ℓ)]

/-- Natural-number constants are weighted homogeneous of weight `0`. -/
theorem isWeightedHomogeneous_nat {σ R : Type*} [CommSemiring R]
    {w : σ → ℤ} (c : ℕ) :
    MvPolynomial.IsWeightedHomogeneous w (c : MvPolynomial σ R) 0 := by
  have h : (c : MvPolynomial σ R) = MvPolynomial.C (c : R) :=
    (map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R) c).symm
  rw [h]
  exact MvPolynomial.isWeightedHomogeneous_C w (c : R)

/-- Weighted homogeneity is preserved by `MvPolynomial.aeval` when the images of the
variables are weighted homogeneous of the corresponding weights. -/
theorem isWeightedHomogeneous_aeval {σ τ R : Type*} [CommSemiring R]
    {w₁ : σ → ℤ} {w₂ : τ → ℤ} {φ : MvPolynomial σ R} {m : ℤ}
    (hφ : MvPolynomial.IsWeightedHomogeneous w₁ φ m)
    (g : σ → MvPolynomial τ R)
    (hg : ∀ i, MvPolynomial.IsWeightedHomogeneous w₂ (g i) (w₁ i)) :
    MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.aeval g φ) m := by
  induction hφ using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
      rw [map_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero R w₂ m
  | add p q _ _ ihp ihq =>
      rw [map_add]
      exact ihp.add ihq
  | monomial d r hd =>
      rw [MvPolynomial.aeval_monomial]
      have hprod : MvPolynomial.IsWeightedHomogeneous w₂
          (d.prod fun i k => g i ^ k) ((Finsupp.weight w₁) d) := by
        rw [Finsupp.prod]
        have h := MvPolynomial.IsWeightedHomogeneous.prod (R := R) (w := w₂) (s := d.support)
          (φ := fun i => g i ^ d i) (n := fun i => d i • w₁ i)
          (fun i _ => (hg i).pow (d i))
        simpa [Finsupp.weight_apply, Finsupp.sum] using h
      have hC : MvPolynomial.IsWeightedHomogeneous w₂
          (algebraMap R (MvPolynomial τ R) r) 0 := by
        rw [MvPolynomial.algebraMap_eq R τ]
        exact MvPolynomial.isWeightedHomogeneous_C w₂ r
      have hmain := hC.mul hprod
      simpa [hd] using hmain

/-- Weighted homogeneity is preserved by `MvPolynomial.rename` compatible with weights. -/
theorem isWeightedHomogeneous_rename {σ τ R : Type*} [CommSemiring R]
    (f : σ → τ) {w₁ : σ → ℤ} {w₂ : τ → ℤ} (hf : ∀ i, w₂ (f i) = w₁ i)
    {φ : MvPolynomial σ R} {m : ℤ} (hφ : MvPolynomial.IsWeightedHomogeneous w₁ φ m) :
    MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.rename f φ) m := by
  rw [MvPolynomial.rename_eq_aeval]
  refine isWeightedHomogeneous_aeval hφ (MvPolynomial.X ∘ f) fun i => ?_
  change MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.X (f i)) (w₁ i)
  rw [← hf i]
  exact MvPolynomial.isWeightedHomogeneous_X R w₂ (f i)

/-- The short Weierstrass curve `y² = x³ + A x + B` over `R[A,B]`. -/
noncomputable def shortW (ℓ : ℕ) : WeierstrassCurve (MvPolynomial (Fin 2) (baseRingZ16L ℓ)) :=
  univShortCurve ℓ

/-- The ring hom `R[A,B][x] → R[A,B,x]` sending `x ↦ X 2`. -/
noncomputable def evalShortHom (ℓ : ℕ) :
    Polynomial (MvPolynomial (Fin 2) (baseRingZ16L ℓ)) →+*
      MvPolynomial (Fin 3) (baseRingZ16L ℓ) :=
  Polynomial.eval₂RingHom
    (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3))).toRingHom (MvPolynomial.X 2)

theorem fin_castLE_zero_23 (h : 2 ≤ 3) : Fin.castLE h (0 : Fin 2) = (0 : Fin 3) := by simp
theorem fin_castLE_one_23 (h : 2 ≤ 3) : Fin.castLE h (1 : Fin 2) = (1 : Fin 3) := by simp

@[simp] theorem evalShortHom_C (ℓ : ℕ) (a : MvPolynomial (Fin 2) (baseRingZ16L ℓ)) :
    evalShortHom ℓ (Polynomial.C a) =
      (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3))).toRingHom a := by
  simp [evalShortHom, Polynomial.eval₂RingHom]

@[simp] theorem evalShortHom_X (ℓ : ℕ) :
    evalShortHom ℓ Polynomial.X = (MvPolynomial.X 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) := by
  simp [evalShortHom, Polynomial.eval₂RingHom]

/-- The `2`-division polynomial `Ψ₂Sq` evaluated at `(A,B,x)`. -/
noncomputable def psi2Sq3 (ℓ : ℕ) : MvPolynomial (Fin 3) (baseRingZ16L ℓ) :=
  evalShortHom ℓ (shortW ℓ).Ψ₂Sq

/-- The `3`-division polynomial `Ψ₃` evaluated at `(A,B,x)`. -/
noncomputable def psi3Poly3 (ℓ : ℕ) : MvPolynomial (Fin 3) (baseRingZ16L ℓ) :=
  evalShortHom ℓ (shortW ℓ).Ψ₃

/-- The auxiliary polynomial `preΨ₄` evaluated at `(A,B,x)`. -/
noncomputable def prePsi4Poly3 (ℓ : ℕ) : MvPolynomial (Fin 3) (baseRingZ16L ℓ) :=
  evalShortHom ℓ (shortW ℓ).preΨ₄

/-- The `n`-th normalized division polynomial `preΨ' n` evaluated at `(A,B,x)`. -/
noncomputable def prePsi3 (ℓ n : ℕ) : MvPolynomial (Fin 3) (baseRingZ16L ℓ) :=
  evalShortHom ℓ ((shortW ℓ).preΨ' n)

theorem psi2Sq3_eq (ℓ : ℕ) :
    psi2Sq3 ℓ = 4 * MvPolynomial.X 2 ^ 3 + 4 * MvPolynomial.X 0 * MvPolynomial.X 2
      + 4 * MvPolynomial.X 1 := by
  simp only [psi2Sq3, shortW, univShortCurve, WeierstrassCurve.Ψ₂Sq,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    evalShortHom_C, evalShortHom_X,
    map_add, map_mul, map_pow, map_ofNat, map_zero,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
  rw [fin_castLE_zero_23, fin_castLE_one_23]
  ring

theorem psi2Sq3_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt3 (psi2Sq3 ℓ) 6 := by
  rw [psi2Sq3_eq]
  have hX0 : MvPolynomial.IsWeightedHomogeneous wt3
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 4 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt3 0
  have hX1 : MvPolynomial.IsWeightedHomogeneous wt3
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 6 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt3 1
  have hX2 : MvPolynomial.IsWeightedHomogeneous wt3
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 2 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt3 2
  have h4 : MvPolynomial.IsWeightedHomogeneous wt3
      (4 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 0 := isWeightedHomogeneous_nat 4
  have t1 : MvPolynomial.IsWeightedHomogeneous wt3
      (4 * MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 6 := by
    simpa using h4.mul (hX2.pow 3)
  have t2 : MvPolynomial.IsWeightedHomogeneous wt3
      (4 * MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 6 := by
    simpa using (h4.mul hX0).mul hX2
  have t3 : MvPolynomial.IsWeightedHomogeneous wt3
      (4 * MvPolynomial.X 1 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 6 := by
    simpa using h4.mul hX1
  have h12 := t1.add t2
  simpa using h12.add t3

theorem psi3Poly3_eq (ℓ : ℕ) :
    psi3Poly3 ℓ = 3 * MvPolynomial.X 2 ^ 4 + 6 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2
      + 12 * MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 2 := by
  simp only [psi3Poly3, shortW, univShortCurve, WeierstrassCurve.Ψ₃,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    evalShortHom_C, evalShortHom_X,
    map_add, map_mul, map_pow, map_ofNat, map_sub, map_zero,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
  rw [fin_castLE_zero_23, fin_castLE_one_23]
  ring

theorem psi3Poly3_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt3 (psi3Poly3 ℓ) 8 := by
  rw [psi3Poly3_eq]
  have hX0 : MvPolynomial.IsWeightedHomogeneous wt3
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 4 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt3 0
  have hX1 : MvPolynomial.IsWeightedHomogeneous wt3
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 6 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt3 1
  have hX2 : MvPolynomial.IsWeightedHomogeneous wt3
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 2 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt3 2
  have h3 : MvPolynomial.IsWeightedHomogeneous wt3
      (3 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 0 := isWeightedHomogeneous_nat 3
  have h6 : MvPolynomial.IsWeightedHomogeneous wt3
      (6 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 0 := isWeightedHomogeneous_nat 6
  have h12 : MvPolynomial.IsWeightedHomogeneous wt3
      (12 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 0 := isWeightedHomogeneous_nat 12
  have t1 : MvPolynomial.IsWeightedHomogeneous wt3
      (3 * MvPolynomial.X 2 ^ 4 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 8 := by
    simpa using h3.mul (hX2.pow 4)
  have t2 : MvPolynomial.IsWeightedHomogeneous wt3
      (6 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 8 := by
    simpa using (h6.mul hX0).mul (hX2.pow 2)
  have t3 : MvPolynomial.IsWeightedHomogeneous wt3
      (12 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 8 := by
    simpa using (h12.mul hX1).mul hX2
  have t4 : MvPolynomial.IsWeightedHomogeneous wt3
      (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 8 := by
    simpa using hX0.pow 2
  have h := ((t1.add t2).add t3).sub t4
  simpa [sub_eq_add_neg, add_assoc] using h

theorem prePsi4Poly3_eq (ℓ : ℕ) :
    prePsi4Poly3 ℓ =
      2 * MvPolynomial.X 2 ^ 6 + 10 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 4
        + 40 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3
        - 10 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2
        - 8 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
        - 2 * MvPolynomial.X 0 ^ 3
        - 16 * MvPolynomial.X 1 ^ 2 := by
  simp only [prePsi4Poly3, shortW, univShortCurve, WeierstrassCurve.preΨ₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    evalShortHom_C, evalShortHom_X,
    map_add, map_mul, map_pow, map_ofNat, map_sub, map_zero,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
  rw [fin_castLE_zero_23, fin_castLE_one_23]
  ring

theorem prePsi4Poly3_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt3 (prePsi4Poly3 ℓ) 12 := by
  rw [prePsi4Poly3_eq]
  have hX0 : MvPolynomial.IsWeightedHomogeneous wt3
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 4 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt3 0
  have hX1 : MvPolynomial.IsWeightedHomogeneous wt3
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 6 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt3 1
  have hX2 : MvPolynomial.IsWeightedHomogeneous wt3
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 2 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt3 2
  have hC : ∀ c : ℕ, MvPolynomial.IsWeightedHomogeneous wt3
      (c : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 0 := fun c => isWeightedHomogeneous_nat c
  have ht1 : MvPolynomial.IsWeightedHomogeneous wt3
      (2 * MvPolynomial.X 2 ^ 6 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 12 := by
    simpa using (hC 2).mul (hX2.pow 6)
  have ht2 : MvPolynomial.IsWeightedHomogeneous wt3
      (10 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 4 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 12 := by
    simpa using ((hC 10).mul hX0).mul (hX2.pow 4)
  have ht3 : MvPolynomial.IsWeightedHomogeneous wt3
      (40 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 12 := by
    simpa using ((hC 40).mul hX1).mul (hX2.pow 3)
  have ht4 : MvPolynomial.IsWeightedHomogeneous wt3
      (10 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 12 := by
    simpa using ((hC 10).mul (hX0.pow 2)).mul (hX2.pow 2)
  have ht5 : MvPolynomial.IsWeightedHomogeneous wt3
      (8 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 12 := by
    simpa using (((hC 8).mul hX0).mul hX1).mul hX2
  have ht6 : MvPolynomial.IsWeightedHomogeneous wt3
      (2 * MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 12 := by
    simpa using (hC 2).mul (hX0.pow 3)
  have ht7 : MvPolynomial.IsWeightedHomogeneous wt3
      (16 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 12 := by
    simpa using (hC 16).mul (hX1.pow 2)
  have h := ((((ht1.add ht2).add ht3).sub ht4).sub ht5).sub ht6 |>.sub ht7
  simpa [sub_eq_add_neg, add_assoc] using h

theorem prePsi3_even (ℓ k : ℕ) :
    prePsi3 ℓ (2 * (k + 3)) =
      prePsi3 ℓ (k + 2) ^ 2 * prePsi3 ℓ (k + 3) * prePsi3 ℓ (k + 5)
        - prePsi3 ℓ (k + 1) * prePsi3 ℓ (k + 3) * prePsi3 ℓ (k + 4) ^ 2 := by
  simp only [prePsi3, WeierstrassCurve.preΨ'_even, map_sub, map_mul, map_pow]

theorem prePsi3_odd (ℓ k : ℕ) :
    prePsi3 ℓ (2 * (k + 2) + 1) =
      prePsi3 ℓ (k + 4) * prePsi3 ℓ (k + 2) ^ 3 *
          (if Even k then psi2Sq3 ℓ ^ 2 else 1)
        - prePsi3 ℓ (k + 1) * prePsi3 ℓ (k + 3) ^ 3 *
          (if Even k then 1 else psi2Sq3 ℓ ^ 2) := by
  have hodd := (shortW ℓ).preΨ'_odd k
  simp only [prePsi3, hodd, psi2Sq3, map_sub, map_mul, map_pow]
  rw [apply_ite (evalShortHom ℓ), apply_ite (evalShortHom ℓ)]
  simp only [map_one, map_pow]

theorem prePsiWeight_even_shift_1 (k : ℕ) :
    2 * prePsiWeight (k + 2) + prePsiWeight (k + 3) + prePsiWeight (k + 5)
      = prePsiWeight (2 * (k + 3)) := by
  simp only [prePsiWeight]
  split_ifs <;> first | omega | (push_cast; ring)

theorem prePsiWeight_even_shift_2 (k : ℕ) :
    prePsiWeight (k + 1) + prePsiWeight (k + 3) + 2 * prePsiWeight (k + 4)
      = prePsiWeight (2 * (k + 3)) := by
  simp only [prePsiWeight]
  split_ifs <;> first | omega | (push_cast; ring)

theorem prePsiWeight_odd_shift_1 (k : ℕ) :
    prePsiWeight (k + 4) + 3 * prePsiWeight (k + 2) + (if Even k then 12 else 0)
      = prePsiWeight (2 * (k + 2) + 1) := by
  simp only [prePsiWeight, Nat.even_iff]
  split_ifs <;> first | omega | (push_cast; ring)

theorem prePsiWeight_odd_shift_2 (k : ℕ) :
    prePsiWeight (k + 1) + 3 * prePsiWeight (k + 3) + (if Even k then 0 else 12)
      = prePsiWeight (2 * (k + 2) + 1) := by
  simp only [prePsiWeight, Nat.even_iff]
  split_ifs <;> first | omega | (push_cast; ring)

/-- Strong induction: `prePsi3 ℓ n` is weighted homogeneous of weight `prePsiWeight n`. -/
theorem prePsi3_isWeightedHomogeneous (ℓ : ℕ) :
    ∀ n : ℕ, MvPolynomial.IsWeightedHomogeneous wt3 (prePsi3 ℓ n) (prePsiWeight n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
        simp only [prePsi3, WeierstrassCurve.preΨ'_zero, map_zero, prePsiWeight]
        norm_num
        exact MvPolynomial.isWeightedHomogeneous_zero (baseRingZ16L ℓ) wt3 _
    | 1 =>
        simp only [prePsi3, WeierstrassCurve.preΨ'_one, map_one, prePsiWeight]
        norm_num
        exact MvPolynomial.isWeightedHomogeneous_one (baseRingZ16L ℓ) wt3
    | 2 =>
        simp only [prePsi3, WeierstrassCurve.preΨ'_two, map_one, prePsiWeight]
        norm_num
        exact MvPolynomial.isWeightedHomogeneous_one (baseRingZ16L ℓ) wt3
    | 3 =>
        have h3 : prePsi3 ℓ 3 = psi3Poly3 ℓ := by
          simp [prePsi3, psi3Poly3, shortW, WeierstrassCurve.preΨ'_three]
        rw [h3]
        have hw : prePsiWeight 3 = 8 := by norm_num [prePsiWeight]
        rw [hw]
        exact psi3Poly3_isWeightedHomogeneous ℓ
    | 4 =>
        have h4 : prePsi3 ℓ 4 = prePsi4Poly3 ℓ := by
          simp [prePsi3, prePsi4Poly3, shortW, WeierstrassCurve.preΨ'_four]
        rw [h4]
        have hw : prePsiWeight 4 = 12 := by norm_num [prePsiWeight]
        rw [hw]
        exact prePsi4Poly3_isWeightedHomogeneous ℓ
    | n + 5 =>
        have h4 := ih 4 (by omega)
        have h3 := ih 3 (by omega)
        have h2 := ih 2 (by omega)
        have h1 := ih 1 (by omega)
        have hψ : MvPolynomial.IsWeightedHomogeneous wt3 (psi2Sq3 ℓ) 6 :=
          psi2Sq3_isWeightedHomogeneous ℓ
        have hψ2 : MvPolynomial.IsWeightedHomogeneous wt3 (psi2Sq3 ℓ ^ 2) 12 := by
          simpa using hψ.pow 2
        have hOne : MvPolynomial.IsWeightedHomogeneous wt3
            (1 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) 0 :=
          MvPolynomial.isWeightedHomogeneous_one (baseRingZ16L ℓ) wt3
        rcases Nat.even_or_odd n with hn | hn
        · -- `n = 2*r`: `n + 5 = 2 * (r + 2) + 1` is odd
          obtain ⟨r, hr⟩ := hn
          have hk : n = 2 * r := by omega
          subst hk
          have hN : 2 * r + 5 = 2 * (r + 2) + 1 := by omega
          rw [hN, prePsi3_odd]
          have ha : MvPolynomial.IsWeightedHomogeneous wt3 (prePsi3 ℓ (r + 4))
              (prePsiWeight (r + 4)) := ih (r + 4) (by omega)
          have hb : MvPolynomial.IsWeightedHomogeneous wt3 (prePsi3 ℓ (r + 2))
              (prePsiWeight (r + 2)) := ih (r + 2) (by omega)
          have hc : MvPolynomial.IsWeightedHomogeneous wt3 (prePsi3 ℓ (r + 1))
              (prePsiWeight (r + 1)) := ih (r + 1) (by omega)
          have hd : MvPolynomial.IsWeightedHomogeneous wt3 (prePsi3 ℓ (r + 3))
              (prePsiWeight (r + 3)) := ih (r + 3) (by omega)
          have hfac1 : MvPolynomial.IsWeightedHomogeneous wt3
              (if Even r then psi2Sq3 ℓ ^ 2 else 1)
              (if Even r then (12 : ℤ) else 0) := by
            by_cases hr : Even r
            · simp only [hr, ite_true]
              exact hψ2
            · simp only [hr, ite_false]
              exact hOne
          have hfac2 : MvPolynomial.IsWeightedHomogeneous wt3
              (if Even r then (1 : MvPolynomial (Fin 3) (baseRingZ16L ℓ)) else psi2Sq3 ℓ ^ 2)
              (if Even r then (0 : ℤ) else 12) := by
            by_cases hr : Even r
            · simp only [hr, ite_true]
              exact hOne
            · simp only [hr, ite_false]
              exact hψ2
          have hA : MvPolynomial.IsWeightedHomogeneous wt3
              (prePsi3 ℓ (r + 4) * prePsi3 ℓ (r + 2) ^ 3 *
                (if Even r then psi2Sq3 ℓ ^ 2 else 1))
              (prePsiWeight (r + 4) + 3 * prePsiWeight (r + 2) +
                (if Even r then (12 : ℤ) else 0)) := by
            have h := (ha.mul (hb.pow 3)).mul hfac1
            simpa [nsmul_eq_mul, add_assoc] using h
          have hB : MvPolynomial.IsWeightedHomogeneous wt3
              (prePsi3 ℓ (r + 1) * prePsi3 ℓ (r + 3) ^ 3 *
                (if Even r then 1 else psi2Sq3 ℓ ^ 2))
              (prePsiWeight (r + 1) + 3 * prePsiWeight (r + 3) +
                (if Even r then (0 : ℤ) else 12)) := by
            have h := (hc.mul (hd.pow 3)).mul hfac2
            simpa [nsmul_eq_mul, add_assoc] using h
          have hw1 := prePsiWeight_odd_shift_1 r
          have hw2 := prePsiWeight_odd_shift_2 r
          have hA' : MvPolynomial.IsWeightedHomogeneous wt3
              (prePsi3 ℓ (r + 4) * prePsi3 ℓ (r + 2) ^ 3 *
                (if Even r then psi2Sq3 ℓ ^ 2 else 1))
              (prePsiWeight (2 * (r + 2) + 1)) := by
            rwa [hw1] at hA
          have hB' : MvPolynomial.IsWeightedHomogeneous wt3
              (prePsi3 ℓ (r + 1) * prePsi3 ℓ (r + 3) ^ 3 *
                (if Even r then 1 else psi2Sq3 ℓ ^ 2))
              (prePsiWeight (2 * (r + 2) + 1)) := by
            rwa [hw2] at hB
          exact hA'.sub hB'
        · -- `n = 2*r + 1`: `n + 5 = 2 * (r + 3)` is even
          obtain ⟨r, hr⟩ := hn
          have hk : n = 2 * r + 1 := by omega
          subst hk
          have hN : 2 * r + 1 + 5 = 2 * (r + 3) := by omega
          rw [hN, prePsi3_even]
          have ha : MvPolynomial.IsWeightedHomogeneous wt3 (prePsi3 ℓ (r + 2))
              (prePsiWeight (r + 2)) := ih (r + 2) (by omega)
          have hb : MvPolynomial.IsWeightedHomogeneous wt3 (prePsi3 ℓ (r + 3))
              (prePsiWeight (r + 3)) := ih (r + 3) (by omega)
          have hc : MvPolynomial.IsWeightedHomogeneous wt3 (prePsi3 ℓ (r + 5))
              (prePsiWeight (r + 5)) := ih (r + 5) (by omega)
          have hd : MvPolynomial.IsWeightedHomogeneous wt3 (prePsi3 ℓ (r + 1))
              (prePsiWeight (r + 1)) := ih (r + 1) (by omega)
          have he : MvPolynomial.IsWeightedHomogeneous wt3 (prePsi3 ℓ (r + 4))
              (prePsiWeight (r + 4)) := ih (r + 4) (by omega)
          have hA : MvPolynomial.IsWeightedHomogeneous wt3
              (prePsi3 ℓ (r + 2) ^ 2 * prePsi3 ℓ (r + 3) * prePsi3 ℓ (r + 5))
              (2 * prePsiWeight (r + 2) + prePsiWeight (r + 3) + prePsiWeight (r + 5)) := by
            have h := (ha.pow 2).mul hb |>.mul hc
            simpa [nsmul_eq_mul, two_mul, add_assoc] using h
          have hB : MvPolynomial.IsWeightedHomogeneous wt3
              (prePsi3 ℓ (r + 1) * prePsi3 ℓ (r + 3) * prePsi3 ℓ (r + 4) ^ 2)
              (prePsiWeight (r + 1) + prePsiWeight (r + 3) + 2 * prePsiWeight (r + 4)) := by
            have h := (hd.mul hb).mul (he.pow 2)
            simpa [nsmul_eq_mul, two_mul, add_assoc] using h
          have hw1 := prePsiWeight_even_shift_1 r
          have hw2 := prePsiWeight_even_shift_2 r
          have hA' : MvPolynomial.IsWeightedHomogeneous wt3
              (prePsi3 ℓ (r + 2) ^ 2 * prePsi3 ℓ (r + 3) * prePsi3 ℓ (r + 5))
              (prePsiWeight (2 * (r + 3))) := by
            rwa [hw1] at hA
          have hB' : MvPolynomial.IsWeightedHomogeneous wt3
              (prePsi3 ℓ (r + 1) * prePsi3 ℓ (r + 3) * prePsi3 ℓ (r + 4) ^ 2)
              (prePsiWeight (2 * (r + 3))) := by
            rwa [hw2] at hB
          exact hA'.sub hB'

/-- `psi3 ℓ` is weighted homogeneous of weight `prePsiWeight ℓ`. -/
theorem psi3_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt3 (psi3 ℓ) (prePsiWeight ℓ) := by
  have h : psi3 ℓ = prePsi3 ℓ ℓ := by
    simp only [psi3, prePsi3, shortW, evalShortHom, univShortCurve]
    rw [WeierstrassCurve.preΨ_ofNat]
    rfl
  rw [h]
  exact prePsi3_isWeightedHomogeneous ℓ ℓ

/-- `psi3 ℓ` is weighted homogeneous of weight `ℓ² - 1` for odd `ℓ`. -/
theorem psi3_isWeightedHomogeneous_odd (ℓ : ℕ) (hℓ : Odd ℓ) :
    MvPolynomial.IsWeightedHomogeneous wt3 (psi3 ℓ) ((ℓ : ℤ) ^ 2 - 1) := by
  have h := psi3_isWeightedHomogeneous ℓ
  have hw : prePsiWeight ℓ = (ℓ : ℤ) ^ 2 - 1 := by
    obtain ⟨m, hm⟩ := hℓ
    have hmod : ℓ % 2 = 1 := by omega
    simp [prePsiWeight, hmod]
  rwa [hw] at h

theorem wt5_four (ℓ : ℕ) : wt5 ℓ 4 = -(13 + prePsiWeight ℓ) := rfl

theorem wt5_four_odd (ℓ : ℕ) (hℓ : Odd ℓ) : wt5 ℓ 4 = -((ℓ : ℤ) ^ 2 + 12) := by
  obtain ⟨m, hm⟩ := hℓ
  have hmod : ℓ % 2 = 1 := by omega
  simp [wt5, prePsiWeight, hmod]
  ring

/-! ## 2. The `𝔾_m`-coaction and the homogeneous relations of `Y1RigidRing` -/

/-- Product of powers of `C (h i) * T (w i)` equals `C (product of h i ^ d i) * T (weighted degree)`. -/
theorem prod_C_mul_T {A σ : Type*} [CommRing A] (h : σ → A) (w : σ → ℤ) (d : σ →₀ ℕ) :
    d.prod (fun i k => (LaurentPolynomial.C (h i) * LaurentPolynomial.T (w i)) ^ k) =
      LaurentPolynomial.C (d.prod fun i k => h i ^ k) *
        LaurentPolynomial.T ((Finsupp.weight w) d) := by
  classical
  rw [Finsupp.prod, Finsupp.prod]
  have hprod_T : ∀ s : Finset σ,
      (∏ i ∈ s, (LaurentPolynomial.T ((d i : ℤ) * w i) : LaurentPolynomial A)) =
        (LaurentPolynomial.T (∑ i ∈ s, (d i : ℤ) * w i) : LaurentPolynomial A) := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, LaurentPolynomial.T_add]
  calc
    (∏ i ∈ d.support, (LaurentPolynomial.C (h i) * LaurentPolynomial.T (w i)) ^ d i)
        = ∏ i ∈ d.support,
            (LaurentPolynomial.C (h i ^ d i) * LaurentPolynomial.T ((d i : ℤ) * w i)) := by
          refine Finset.prod_congr rfl ?_
          intro i _
          rw [mul_pow, LaurentPolynomial.T_pow, ← map_pow]
    _ = (∏ i ∈ d.support, LaurentPolynomial.C (h i ^ d i)) *
          (∏ i ∈ d.support, LaurentPolynomial.T ((d i : ℤ) * w i)) :=
          Finset.prod_mul_distrib
    _ = LaurentPolynomial.C (∏ i ∈ d.support, h i ^ d i) *
          LaurentPolynomial.T (∑ i ∈ d.support, (d i : ℤ) * w i) := by
          rw [← map_prod (LaurentPolynomial.C : A →+* LaurentPolynomial A)
            (fun i => h i ^ d i) d.support, hprod_T]
    _ = LaurentPolynomial.C (d.prod fun i k => h i ^ k) *
          LaurentPolynomial.T ((Finsupp.weight w) d) := by
          congr 2

theorem wt4_castLE3 (i : Fin 3) :
    wt4 (Fin.castLE (by decide : 3 ≤ 4) i) = wt3 i := by
  fin_cases i <;> rfl

theorem wt5_castLE4 (ℓ : ℕ) (i : Fin 4) :
    wt5 ℓ (Fin.castLE (by decide : 4 ≤ 5) i) = wt4 i := by
  fin_cases i <;> rfl

theorem curveRel_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt4 (curveRel ℓ) 6 := by
  have hX0 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 0 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 4 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt4 0
  have hX1 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 1 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 6 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt4 1
  have hX2 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 2 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 2 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt4 2
  have hX3 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 3 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 3 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt4 3
  have t1 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 3 ^ 2 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 6 := by
    simpa using hX3.pow 2
  have t2 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 6 := by
    simpa using hX2.pow 3
  have t3 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 6 := by
    simpa using hX0.mul hX2
  have h := ((t1.sub t2).sub t3).sub hX1
  simpa [curveRel, sub_eq_add_neg, add_assoc] using h

theorem y1Rel0_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) (y1Rel0 ℓ) 6 := by
  have h := isWeightedHomogeneous_rename (R := baseRingZ16L ℓ)
    (f := Fin.castLE (by decide : 4 ≤ 5)) (w₁ := wt4) (w₂ := wt5 ℓ)
    (wt5_castLE4 ℓ) (curveRel_isWeightedHomogeneous ℓ)
  simpa [y1Rel0, embed4to5] using h

theorem discPoly_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt4 (discPoly ℓ) 12 := by
  have hX0 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 0 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 4 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt4 0
  have hX1 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 1 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 6 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt4 1
  have h4 : MvPolynomial.IsWeightedHomogeneous wt4
      (4 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 0 := isWeightedHomogeneous_nat 4
  have h27 : MvPolynomial.IsWeightedHomogeneous wt4
      (27 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 0 := isWeightedHomogeneous_nat 27
  have hm16 : MvPolynomial.IsWeightedHomogeneous wt4
      (-16 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 0 :=
    (isWeightedHomogeneous_nat 16).neg
  have t1 : MvPolynomial.IsWeightedHomogeneous wt4
      (4 * MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 12 := by
    simpa using h4.mul (hX0.pow 3)
  have t2 : MvPolynomial.IsWeightedHomogeneous wt4
      (27 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 12 := by
    simpa using h27.mul (hX1.pow 2)
  have hsum := hm16.mul (t1.add t2)
  simpa [discPoly] using hsum

theorem psiEllPoly_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt4 (psiEllPoly ℓ) (prePsiWeight ℓ) := by
  have h := isWeightedHomogeneous_rename (R := baseRingZ16L ℓ)
    (f := Fin.castLE (by decide : 3 ≤ 4)) (w₁ := wt3) (w₂ := wt4)
    wt4_castLE3 (psi3_isWeightedHomogeneous ℓ)
  simpa [psiEllPoly] using h

theorem y1Rel1_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) (y1Rel1 ℓ) (prePsiWeight ℓ) := by
  have h := isWeightedHomogeneous_rename (R := baseRingZ16L ℓ)
    (f := Fin.castLE (by decide : 4 ≤ 5)) (w₁ := wt4) (w₂ := wt5 ℓ)
    (wt5_castLE4 ℓ) (psiEllPoly_isWeightedHomogeneous ℓ)
  simpa [y1Rel1, embed4to5] using h

theorem jacDetPoly_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt4 (jacDetPoly ℓ) (prePsiWeight ℓ + 1) := by
  have hX3 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 3 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 3 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt4 3
  have h2 : MvPolynomial.IsWeightedHomogeneous wt4
      (2 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 0 := isWeightedHomogeneous_nat 2
  have h2y : MvPolynomial.IsWeightedHomogeneous wt4
      (2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 3 := by
    simpa using h2.mul hX3
  have hpderiv : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.pderiv 2 (psiEllPoly ℓ)) (prePsiWeight ℓ - 2) :=
    (psiEllPoly_isWeightedHomogeneous ℓ).pderiv (by
      change (prePsiWeight ℓ - 2) + (2 : ℤ) = prePsiWeight ℓ
      ring)
  have hmul := h2y.mul hpderiv
  have hw : (3 : ℤ) + (prePsiWeight ℓ - 2) = prePsiWeight ℓ + 1 := by ring
  rw [jacDetPoly]
  rwa [hw] at hmul

theorem smoothLocPoly_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt4 (smoothLocPoly ℓ) (13 + prePsiWeight ℓ) := by
  have h := (discPoly_isWeightedHomogeneous ℓ).mul (jacDetPoly_isWeightedHomogeneous ℓ)
  have hw : (12 : ℤ) + (prePsiWeight ℓ + 1) = 13 + prePsiWeight ℓ := by ring
  rw [smoothLocPoly]
  rwa [hw] at h

theorem y1Rel2_isWeightedHomogeneous (ℓ : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) (y1Rel2 ℓ) 0 := by
  have hS := isWeightedHomogeneous_rename (R := baseRingZ16L ℓ)
    (f := Fin.castLE (by decide : 4 ≤ 5)) (w₁ := wt4) (w₂ := wt5 ℓ)
    (wt5_castLE4 ℓ) (smoothLocPoly_isWeightedHomogeneous ℓ)
  have hX4 : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ)
      (MvPolynomial.X 4 : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) (-(13 + prePsiWeight ℓ)) :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) (wt5 ℓ) 4
  have h1 : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ)
      (1 : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) 0 :=
    MvPolynomial.isWeightedHomogeneous_one (baseRingZ16L ℓ) (wt5 ℓ)
  have hmul := hX4.mul hS
  have hw : (-(13 + prePsiWeight ℓ) : ℤ) + (13 + prePsiWeight ℓ) = 0 := by ring
  rw [hw] at hmul
  have hsub := hmul.sub h1
  simpa [y1Rel2, embed4to5] using hsub

/-- The raw polynomial-level coaction on `MvPolynomial (Fin 5) R_ℓ`. -/
noncomputable def coactRawPoly (ℓ : ℕ) :
    MvPolynomial (Fin 5) (baseRingZ16L ℓ) →ₐ[baseRingZ16L ℓ]
      LaurentPolynomial (Y1RigidRing ℓ) :=
  MvPolynomial.aeval fun i : Fin 5 =>
    LaurentPolynomial.C (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) *
      LaurentPolynomial.T (wt5 ℓ i)

theorem coactRawPoly_monomial (ℓ : ℕ) (d : Fin 5 →₀ ℕ) (r : baseRingZ16L ℓ) :
    coactRawPoly ℓ (MvPolynomial.monomial d r) =
      LaurentPolynomial.C (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d r)) *
        LaurentPolynomial.T ((Finsupp.weight (wt5 ℓ)) d) := by
  rw [coactRawPoly, MvPolynomial.aeval_monomial]
  have hq : Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d r) =
      algebraMap (baseRingZ16L ℓ) (Y1RigidRing ℓ) r *
        d.prod (fun i k => (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) ^ k) := by
    have h := congrArg (fun f => f (MvPolynomial.monomial d r)) (y1Generators_aeval_eq_mk ℓ)
    rw [MvPolynomial.aeval_monomial] at h
    simpa using h.symm
  rw [LaurentPolynomial.algebraMap_apply, hq]
  simp only [map_mul]
  rw [prod_C_mul_T (fun i => Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) (wt5 ℓ) d]
  ring

theorem coactRawPoly_eq_C_mul_T_of_homogeneous (ℓ : ℕ) {p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)}
    {m : ℤ} (hp : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) p m) :
    coactRawPoly ℓ p = LaurentPolynomial.C (Ideal.Quotient.mk (y1Ideal ℓ) p) *
      LaurentPolynomial.T m := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
      simp [coactRawPoly]
  | add p q _ _ ihp ihq =>
      rw [map_add, ihp, ihq]
      have hqadd : Ideal.Quotient.mk (y1Ideal ℓ) (p + q) =
          Ideal.Quotient.mk (y1Ideal ℓ) p + Ideal.Quotient.mk (y1Ideal ℓ) q :=
        map_add (Ideal.Quotient.mk (y1Ideal ℓ) :
          MvPolynomial (Fin 5) (baseRingZ16L ℓ) →+* Y1RigidRing ℓ) p q
      have hCadd : LaurentPolynomial.C (Ideal.Quotient.mk (y1Ideal ℓ) (p + q)) =
          LaurentPolynomial.C (Ideal.Quotient.mk (y1Ideal ℓ) p) +
            LaurentPolynomial.C (Ideal.Quotient.mk (y1Ideal ℓ) q) := by
        rw [hqadd]
        exact map_add (LaurentPolynomial.C :
          Y1RigidRing ℓ →+* LaurentPolynomial (Y1RigidRing ℓ)) _ _
      rw [hCadd]
      ring
  | monomial d r hd =>
      rw [coactRawPoly_monomial ℓ d r, hd]

theorem coactRawPoly_y1Rel0 (ℓ : ℕ) : coactRawPoly ℓ (y1Rel0 ℓ) = 0 := by
  have h := coactRawPoly_eq_C_mul_T_of_homogeneous ℓ (y1Rel0_isWeightedHomogeneous ℓ)
  have hq : Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel0 ℓ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, by simp [y1Rel]⟩)
  rw [h, hq, map_zero, zero_mul]

theorem coactRawPoly_y1Rel1 (ℓ : ℕ) : coactRawPoly ℓ (y1Rel1 ℓ) = 0 := by
  have h := coactRawPoly_eq_C_mul_T_of_homogeneous ℓ (y1Rel1_isWeightedHomogeneous ℓ)
  have hq : Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel1 ℓ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, by simp [y1Rel]⟩)
  rw [h, hq, map_zero, zero_mul]

theorem coactRawPoly_y1Rel2 (ℓ : ℕ) : coactRawPoly ℓ (y1Rel2 ℓ) = 0 := by
  have h := coactRawPoly_eq_C_mul_T_of_homogeneous ℓ (y1Rel2_isWeightedHomogeneous ℓ)
  have hq : Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel2 ℓ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨2, by simp [y1Rel]⟩)
  rw [h, hq, map_zero, zero_mul]

theorem coactRawPoly_y1Rel (ℓ : ℕ) (j : Fin 3) : coactRawPoly ℓ (y1Rel ℓ j) = 0 := by
  fin_cases j
  · exact coactRawPoly_y1Rel0 ℓ
  · exact coactRawPoly_y1Rel1 ℓ
  · exact coactRawPoly_y1Rel2 ℓ

/-- The categorical `𝔾_m`-coaction on `Y1RigidRing ℓ`, descending `coactRawPoly` to the
quotient by the homogeneous relations. -/
noncomputable def gmCoaction (ℓ : ℕ) :
    Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] LaurentPolynomial (Y1RigidRing ℓ) where
  toRingHom := Ideal.Quotient.lift (y1Ideal ℓ) (coactRawPoly ℓ).toRingHom (by
    have hle : y1Ideal ℓ ≤ RingHom.ker (coactRawPoly ℓ).toRingHom := by
      rw [y1Ideal, Ideal.span_le]
      rintro x ⟨j, rfl⟩
      exact coactRawPoly_y1Rel ℓ j
    intro p hp
    simpa [RingHom.mem_ker] using hle hp)
  commutes' := fun r => by
    have h1 : algebraMap (baseRingZ16L ℓ) (Y1RigidRing ℓ) r =
        Ideal.Quotient.mk (y1Ideal ℓ)
          (algebraMap (baseRingZ16L ℓ) (MvPolynomial (Fin 5) (baseRingZ16L ℓ)) r) :=
      (Ideal.Quotient.mk_algebraMap (baseRingZ16L ℓ) (y1Ideal ℓ) r).symm
    rw [h1]
    change Ideal.Quotient.lift (y1Ideal ℓ) (coactRawPoly ℓ).toRingHom _ _ =
      algebraMap (baseRingZ16L ℓ) (LaurentPolynomial (Y1RigidRing ℓ)) r
    rw [Ideal.Quotient.lift_mk]
    change coactRawPoly ℓ (MvPolynomial.C r) =
      algebraMap (baseRingZ16L ℓ) (LaurentPolynomial (Y1RigidRing ℓ)) r
    rw [coactRawPoly, MvPolynomial.aeval_C]

@[simp] theorem gmCoaction_mk (ℓ : ℕ) (p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) :
    gmCoaction ℓ (Ideal.Quotient.mk (y1Ideal ℓ) p) = coactRawPoly ℓ p := by
  change Ideal.Quotient.lift (y1Ideal ℓ) (coactRawPoly ℓ).toRingHom _
    (Ideal.Quotient.mk (y1Ideal ℓ) p) = coactRawPoly ℓ p
  rw [Ideal.Quotient.lift_mk]
  rfl

theorem gmCoaction_eq_C_mul_T_of_homogeneous (ℓ : ℕ) {p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)}
    {m : ℤ} (hp : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) p m) :
    gmCoaction ℓ (Ideal.Quotient.mk (y1Ideal ℓ) p) =
      LaurentPolynomial.C (Ideal.Quotient.mk (y1Ideal ℓ) p) * LaurentPolynomial.T m := by
  rw [gmCoaction_mk]
  exact coactRawPoly_eq_C_mul_T_of_homogeneous ℓ hp

theorem gmCoaction_gen (ℓ : ℕ) (i : Fin 5) :
    gmCoaction ℓ (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) =
      LaurentPolynomial.C (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) *
        LaurentPolynomial.T (wt5 ℓ i) :=
  gmCoaction_eq_C_mul_T_of_homogeneous ℓ
    (MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) (wt5 ℓ) i)

/-- Coefficient of `C a * T m`. -/
theorem coeff_C_mul_T {A : Type*} [CommRing A] (a : A) (m k : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T m).coeff k = if m = k then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T a m, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

theorem finset_sum_finsupp_apply {α β A : Type*} [AddCommMonoid A]
    (s : Finset α) (g : α → β →₀ A) (b : β) :
    (∑ a ∈ s, g a) b = ∑ a ∈ s, g a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [Finsupp.add_apply, ih]

theorem coactRawPoly_coeff_eq (ℓ : ℕ) (p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) (k : ℤ) :
    (coactRawPoly ℓ p).coeff k =
      Ideal.Quotient.mk (y1Ideal ℓ)
        ((MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) k) p) := by
  have hsum : coactRawPoly ℓ p =
      ∑ d ∈ p.support, LaurentPolynomial.C
          (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d (p.coeff d))) *
        LaurentPolynomial.T ((Finsupp.weight (wt5 ℓ)) d) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => coactRawPoly_monomial ℓ d (p.coeff d)
  rw [hsum, AddMonoidAlgebra.coeff_sum]
  rw [finset_sum_finsupp_apply]
  have hterm : ∀ d ∈ p.support,
      (LaurentPolynomial.C
          (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d (p.coeff d))) *
        LaurentPolynomial.T ((Finsupp.weight (wt5 ℓ)) d)).coeff k =
      if (Finsupp.weight (wt5 ℓ)) d = k then
        Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d (p.coeff d)) else 0 := by
    intro d _
    exact coeff_C_mul_T _ _ _
  calc
    (∑ d ∈ p.support,
        (LaurentPolynomial.C
            (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d (p.coeff d))) *
          LaurentPolynomial.T ((Finsupp.weight (wt5 ℓ)) d)).coeff k)
        = ∑ d ∈ p.support,
            if (Finsupp.weight (wt5 ℓ)) d = k then
              Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d (p.coeff d)) else 0 :=
          Finset.sum_congr rfl hterm
    _ = ∑ d ∈ p.support with (Finsupp.weight (wt5 ℓ)) d = k,
          Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d (p.coeff d)) :=
          (Finset.sum_filter _ _).symm
    _ = Ideal.Quotient.mk (y1Ideal ℓ)
          (∑ d ∈ p.support with (Finsupp.weight (wt5 ℓ)) d = k,
            MvPolynomial.monomial d (p.coeff d)) :=
          (map_sum _ _ _).symm
    _ = Ideal.Quotient.mk (y1Ideal ℓ)
          ((MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) k) p) := by
          rw [MvPolynomial.weightedHomogeneousComponent_apply]

theorem gmCoaction_coeff_eq_weightedHomogeneousComponent (ℓ : ℕ)
    (p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) (k : ℤ) :
    (gmCoaction ℓ (Ideal.Quotient.mk (y1Ideal ℓ) p)).coeff k =
      Ideal.Quotient.mk (y1Ideal ℓ)
        ((MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) k) p) := by
  rw [gmCoaction_mk]
  exact coactRawPoly_coeff_eq ℓ p k

theorem gmCoaction_coeff_weight (ℓ : ℕ) (f : Y1RigidRing ℓ) (k : ℤ) :
    gmCoaction ℓ ((gmCoaction ℓ f).coeff k) =
      LaurentPolynomial.C ((gmCoaction ℓ f).coeff k) * LaurentPolynomial.T k := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1Ideal ℓ) f
  rw [gmCoaction_coeff_eq_weightedHomogeneousComponent]
  exact gmCoaction_eq_C_mul_T_of_homogeneous ℓ
    (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := wt5 ℓ) k p)

/-- Evaluation of a Laurent polynomial at `T = 1`. -/
noncomputable def laurentEvalOne (A : Type*) [CommRing A] : LaurentPolynomial A →+* A :=
  LaurentPolynomial.eval₂ (RingHom.id A) (1 : Aˣ)

@[simp] theorem laurentEvalOne_C_mul_T {A : Type*} [CommRing A] (a : A) (n : ℤ) :
    laurentEvalOne A (LaurentPolynomial.C a * LaurentPolynomial.T n) = a := by
  rw [laurentEvalOne, LaurentPolynomial.eval₂_C_mul_T]
  simp

@[simp] theorem laurentEvalOne_T {A : Type*} [CommRing A] (n : ℤ) :
    laurentEvalOne A (LaurentPolynomial.T n) = 1 := by
  rw [laurentEvalOne, LaurentPolynomial.eval₂_T]
  simp

@[simp] theorem laurentEvalOne_C {A : Type*} [CommRing A] (a : A) :
    laurentEvalOne A (LaurentPolynomial.C a) = a := by
  rw [laurentEvalOne, LaurentPolynomial.eval₂_C]
  rfl

theorem laurentEvalOne_coactRawPoly (ℓ : ℕ)
    (p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) :
    laurentEvalOne (Y1RigidRing ℓ) (coactRawPoly ℓ p) =
      Ideal.Quotient.mk (y1Ideal ℓ) p := by
  let F : MvPolynomial (Fin 5) (baseRingZ16L ℓ) →+* Y1RigidRing ℓ :=
    (laurentEvalOne (Y1RigidRing ℓ)).comp (coactRawPoly ℓ).toRingHom
  have hF : F = Ideal.Quotient.mk (y1Ideal ℓ) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      change laurentEvalOne (Y1RigidRing ℓ) (coactRawPoly ℓ (MvPolynomial.C r)) =
        Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.C r)
      rw [coactRawPoly, MvPolynomial.aeval_C, LaurentPolynomial.algebraMap_apply,
        laurentEvalOne_C, MvPolynomial.C_eq_algebraMap (baseRingZ16L ℓ) (Fin 5),
        Ideal.Quotient.mk_algebraMap (baseRingZ16L ℓ) (y1Ideal ℓ)]
    · intro i
      change laurentEvalOne (Y1RigidRing ℓ) (coactRawPoly ℓ (MvPolynomial.X i)) =
        Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)
      rw [coactRawPoly, MvPolynomial.aeval_X, laurentEvalOne_C_mul_T]
  simpa [F] using congrArg (fun f => f p) hF

theorem laurentEvalOne_gmCoaction (ℓ : ℕ) (f : Y1RigidRing ℓ) :
    laurentEvalOne (Y1RigidRing ℓ) (gmCoaction ℓ f) = f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1Ideal ℓ) f
  rw [gmCoaction_mk, laurentEvalOne_coactRawPoly]

/-! ## 3. The smooth-locus units and the global weight-1 unit `u_ℓ` -/

/-- The discriminant `Δ` in `Y1RigidRing ℓ`. -/
noncomputable def discElem (ℓ : ℕ) : Y1RigidRing ℓ :=
  Ideal.Quotient.mk (y1Ideal ℓ) (embed4to5 ℓ (discPoly ℓ))

/-- The `2y` factor in `Y1RigidRing ℓ`. -/
noncomputable def twoYElem (ℓ : ℕ) : Y1RigidRing ℓ :=
  Ideal.Quotient.mk (y1Ideal ℓ) (embed4to5 ℓ (2 * MvPolynomial.X 3))

/-- The derivative `∂ψ_ℓ/∂x` in `Y1RigidRing ℓ`. -/
noncomputable def psiXElem (ℓ : ℕ) : Y1RigidRing ℓ :=
  Ideal.Quotient.mk (y1Ideal ℓ) (embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ)))

/-- The smooth-locus polynomial `Δ · 2y · ∂ψ_ℓ/∂x` in `Y1RigidRing ℓ`. -/
noncomputable def smoothElem (ℓ : ℕ) : Y1RigidRing ℓ :=
  Ideal.Quotient.mk (y1Ideal ℓ) (embed4to5 ℓ (smoothLocPoly ℓ))

/-- The inverse auxiliary variable `t` in `Y1RigidRing ℓ`. -/
noncomputable def tElem (ℓ : ℕ) : Y1RigidRing ℓ :=
  Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X 4)

theorem smoothElem_eq (ℓ : ℕ) :
    smoothElem ℓ = discElem ℓ * (twoYElem ℓ * psiXElem ℓ) := by
  simp only [smoothElem, discElem, twoYElem, psiXElem, smoothLocPoly, jacDetPoly,
    map_mul]

theorem tElem_mul_smoothElem (ℓ : ℕ) : tElem ℓ * smoothElem ℓ = 1 := by
  have hmem : y1Rel2 ℓ ∈ y1Ideal ℓ := Ideal.subset_span ⟨2, by simp [y1Rel]⟩
  have hzero : Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel2 ℓ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have h : Ideal.Quotient.mk (y1Ideal ℓ)
      (MvPolynomial.X 4 * embed4to5 ℓ (smoothLocPoly ℓ) - 1) = 0 := by
    simpa [y1Rel2] using hzero
  simp only [map_sub, map_mul, map_one] at h
  exact sub_eq_zero.mp h

theorem isUnit_of_mul_eq_one_left {A : Type*} [CommRing A] {a b : A} (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm, h]⟩, rfl⟩

theorem isUnit_of_mul_eq_one_right {A : Type*} [CommRing A] {a b : A} (h : a * b = 1) :
    IsUnit b :=
  ⟨⟨b, a, by rw [mul_comm, h], h⟩, rfl⟩

theorem isUnit_left_of_mul {A : Type*} [CommRing A] {a b : A} (h : IsUnit (a * b)) :
    IsUnit a := by
  rcases h with ⟨u, hu⟩
  refine ⟨⟨a, b * (↑u⁻¹ : A), ?_, ?_⟩, rfl⟩
  · calc a * (b * ↑u⁻¹) = (a * b) * ↑u⁻¹ := by ring
      _ = (u : A) * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv
  · calc b * ↑u⁻¹ * a = (a * b) * ↑u⁻¹ := by ring
      _ = (u : A) * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv

theorem isUnit_right_of_mul {A : Type*} [CommRing A] {a b : A} (h : IsUnit (a * b)) :
    IsUnit b := by
  rcases h with ⟨u, hu⟩
  refine ⟨⟨b, a * (↑u⁻¹ : A), ?_, ?_⟩, rfl⟩
  · calc b * (a * ↑u⁻¹) = (a * b) * ↑u⁻¹ := by ring
      _ = (u : A) * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv
  · calc a * ↑u⁻¹ * b = (a * b) * ↑u⁻¹ := by ring
      _ = (u : A) * ↑u⁻¹ := by rw [← hu]
      _ = 1 := u.mul_inv

theorem isUnit_smoothElem (ℓ : ℕ) : IsUnit (smoothElem ℓ) :=
  isUnit_of_mul_eq_one_right (tElem_mul_smoothElem ℓ)

theorem isUnit_discElem (ℓ : ℕ) : IsUnit (discElem ℓ) := by
  have hprod : IsUnit (discElem ℓ * (twoYElem ℓ * psiXElem ℓ)) := by
    rw [← smoothElem_eq]
    exact isUnit_smoothElem ℓ
  exact isUnit_left_of_mul hprod

theorem isUnit_twoYElem (ℓ : ℕ) : IsUnit (twoYElem ℓ) := by
  have hprod : IsUnit (discElem ℓ * (twoYElem ℓ * psiXElem ℓ)) := by
    rw [← smoothElem_eq]
    exact isUnit_smoothElem ℓ
  exact isUnit_left_of_mul (isUnit_right_of_mul hprod)

theorem isUnit_psiXElem (ℓ : ℕ) : IsUnit (psiXElem ℓ) := by
  have hprod : IsUnit (discElem ℓ * (twoYElem ℓ * psiXElem ℓ)) := by
    rw [← smoothElem_eq]
    exact isUnit_smoothElem ℓ
  exact isUnit_right_of_mul (isUnit_right_of_mul hprod)

theorem gmCoaction_discElem (ℓ : ℕ) :
    gmCoaction ℓ (discElem ℓ) =
      LaurentPolynomial.C (discElem ℓ) * LaurentPolynomial.T 12 := by
  have h := isWeightedHomogeneous_rename (R := baseRingZ16L ℓ)
    (f := Fin.castLE (by decide : 4 ≤ 5)) (w₁ := wt4) (w₂ := wt5 ℓ)
    (wt5_castLE4 ℓ) (discPoly_isWeightedHomogeneous ℓ)
  have h' : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ)
      (embed4to5 ℓ (discPoly ℓ)) 12 := by simpa [embed4to5] using h
  exact gmCoaction_eq_C_mul_T_of_homogeneous ℓ h'

theorem gmCoaction_twoYElem (ℓ : ℕ) :
    gmCoaction ℓ (twoYElem ℓ) =
      LaurentPolynomial.C (twoYElem ℓ) * LaurentPolynomial.T 3 := by
  have hX3 : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.X 3 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 3 :=
    MvPolynomial.isWeightedHomogeneous_X (baseRingZ16L ℓ) wt4 3
  have h2 : MvPolynomial.IsWeightedHomogeneous wt4
      (2 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 0 := isWeightedHomogeneous_nat 2
  have h2y : MvPolynomial.IsWeightedHomogeneous wt4
      (2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) (baseRingZ16L ℓ)) 3 := by
    simpa using h2.mul hX3
  have h := isWeightedHomogeneous_rename (R := baseRingZ16L ℓ)
    (f := Fin.castLE (by decide : 4 ≤ 5)) (w₁ := wt4) (w₂ := wt5 ℓ)
    (wt5_castLE4 ℓ) h2y
  have h' : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ)
      (embed4to5 ℓ (2 * MvPolynomial.X 3)) 3 := by simpa [embed4to5] using h
  exact gmCoaction_eq_C_mul_T_of_homogeneous ℓ h'

theorem gmCoaction_psiXElem (ℓ : ℕ) :
    gmCoaction ℓ (psiXElem ℓ) =
      LaurentPolynomial.C (psiXElem ℓ) * LaurentPolynomial.T (prePsiWeight ℓ - 2) := by
  have hder : MvPolynomial.IsWeightedHomogeneous wt4
      (MvPolynomial.pderiv 2 (psiEllPoly ℓ)) (prePsiWeight ℓ - 2) :=
    (psiEllPoly_isWeightedHomogeneous ℓ).pderiv (by
      change (prePsiWeight ℓ - 2) + (2 : ℤ) = prePsiWeight ℓ
      ring)
  have h := isWeightedHomogeneous_rename (R := baseRingZ16L ℓ)
    (f := Fin.castLE (by decide : 4 ≤ 5)) (w₁ := wt4) (w₂ := wt5 ℓ)
    (wt5_castLE4 ℓ) hder
  have h' : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ)
      (embed4to5 ℓ (MvPolynomial.pderiv 2 (psiEllPoly ℓ))) (prePsiWeight ℓ - 2) := by
    simpa [embed4to5] using h
  exact gmCoaction_eq_C_mul_T_of_homogeneous ℓ h'

/-- The integer exponent `m = (ℓ² - 4) / 3`. -/
def mNat (ℓ : ℕ) : ℕ := (ℓ ^ 2 - 4) / 3

/-- The global weight-1 unit `u_ℓ = (∂ψ_ℓ/∂x) · (2y)^{-m}` in `Y1RigidRing ℓ`. -/
noncomputable def uUnit (ℓ : ℕ) : (Y1RigidRing ℓ)ˣ :=
  (isUnit_psiXElem ℓ).unit * ((isUnit_twoYElem ℓ).unit⁻¹) ^ (mNat ℓ)

/-- `u_ℓ` as an element of `Y1RigidRing ℓ`. -/
noncomputable def uElem (ℓ : ℕ) : Y1RigidRing ℓ := (uUnit ℓ : Y1RigidRing ℓ)

theorem gmCoaction_unit_inv (ℓ : ℕ) (v : (Y1RigidRing ℓ)ˣ) {w : ℤ}
    (hv : gmCoaction ℓ (v : Y1RigidRing ℓ) =
      LaurentPolynomial.C (v : Y1RigidRing ℓ) * LaurentPolynomial.T w) :
    gmCoaction ℓ ((v⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) =
      LaurentPolynomial.C ((v⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) *
        LaurentPolynomial.T (-w) := by
  let Uval : LaurentPolynomial (Y1RigidRing ℓ) :=
    LaurentPolynomial.C (v : Y1RigidRing ℓ) * LaurentPolynomial.T w
  let Uinv : LaurentPolynomial (Y1RigidRing ℓ) :=
    LaurentPolynomial.C ((v⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) *
      LaurentPolynomial.T (-w)
  have hv_inv_val : (v : Y1RigidRing ℓ) *
      ((v⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) = 1 := by
    simp
  have hmul1 : Uval * Uinv = 1 := by
    dsimp only [Uval, Uinv]
    have hTmul : LaurentPolynomial.T w * LaurentPolynomial.T (-w) =
        (LaurentPolynomial.T (w + -w) : LaurentPolynomial (Y1RigidRing ℓ)) :=
      (LaurentPolynomial.T_add w (-w)).symm
    calc
      LaurentPolynomial.C (v : Y1RigidRing ℓ) * LaurentPolynomial.T w *
          (LaurentPolynomial.C ((v⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) *
            LaurentPolynomial.T (-w))
          = LaurentPolynomial.C ((v : Y1RigidRing ℓ) *
              ((v⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ)) *
              (LaurentPolynomial.T w * LaurentPolynomial.T (-w)) := by
            rw [map_mul]; ring
      _ = LaurentPolynomial.C (1 : Y1RigidRing ℓ) *
            (LaurentPolynomial.T (w + -w) : LaurentPolynomial (Y1RigidRing ℓ)) := by
            rw [hv_inv_val, hTmul]
      _ = 1 := by simp
  have hstep : gmCoaction ℓ ((v⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) = Uinv := by
    calc
      gmCoaction ℓ ((v⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ)
          = (Uinv * Uval) * gmCoaction ℓ ((v⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) := by
            rw [show Uinv * Uval = 1 by rw [mul_comm, hmul1], one_mul]
      _ = Uinv * (gmCoaction ℓ (v : Y1RigidRing ℓ) *
            gmCoaction ℓ ((v⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ)) := by
            rw [show Uval = gmCoaction ℓ (v : Y1RigidRing ℓ) from hv.symm]
            ring
      _ = Uinv * 1 := by
            rw [← map_mul, hv_inv_val, map_one]
      _ = Uinv := by rw [mul_one]
  exact hstep

theorem gmCoaction_unit_pow (ℓ : ℕ) (v : (Y1RigidRing ℓ)ˣ) {w : ℤ}
    (hv : gmCoaction ℓ (v : Y1RigidRing ℓ) =
      LaurentPolynomial.C (v : Y1RigidRing ℓ) * LaurentPolynomial.T w) (n : ℕ) :
    gmCoaction ℓ (((v ^ n : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ)) =
      LaurentPolynomial.C (((v ^ n : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ)) *
        LaurentPolynomial.T ((n : ℤ) * w) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hpow : ((v ^ (n + 1) : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) =
          ((v ^ n : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) * (v : Y1RigidRing ℓ) := by
        rw [pow_succ, Units.val_mul]
      rw [hpow, map_mul, ih, hv]
      have hC : LaurentPolynomial.C (((v ^ n : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) *
          (v : Y1RigidRing ℓ)) =
          LaurentPolynomial.C (((v ^ n : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ)) *
            LaurentPolynomial.C (v : Y1RigidRing ℓ) :=
        map_mul _ _ _
      have hT : (LaurentPolynomial.T (((n + 1 : ℕ) : ℤ) * w) :
            LaurentPolynomial (Y1RigidRing ℓ)) =
          (LaurentPolynomial.T ((n : ℤ) * w) : LaurentPolynomial (Y1RigidRing ℓ)) *
            (LaurentPolynomial.T w : LaurentPolynomial (Y1RigidRing ℓ)) := by
        rw [← LaurentPolynomial.T_add]
        congr 1
        push_cast
        ring
      rw [hC, hT]
      ring

theorem mNat_mul_three (ℓ : ℕ) (hℓ2 : 2 ≤ ℓ) (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (3 : ℤ) * (mNat ℓ : ℤ) = (ℓ : ℤ) ^ 2 - 4 := by
  have hdiv : mNat ℓ * 3 = ℓ ^ 2 - 4 := by
    unfold mNat
    exact Nat.div_mul_cancel h3
  have hcast : ((ℓ ^ 2 - 4 : ℕ) : ℤ) = (ℓ : ℤ) ^ 2 - 4 := by
    have h4 : 4 ≤ ℓ ^ 2 := by nlinarith
    rw [Nat.cast_sub h4]
    push_cast
    ring
  calc
    (3 : ℤ) * (mNat ℓ : ℤ) = ((mNat ℓ * 3 : ℕ) : ℤ) := by push_cast; ring
    _ = ((ℓ ^ 2 - 4 : ℕ) : ℤ) := by rw [hdiv]
    _ = (ℓ : ℤ) ^ 2 - 4 := hcast

theorem gmCoaction_uElem (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ) (h3 : 3 ∣ ℓ ^ 2 - 4) :
    gmCoaction ℓ (uElem ℓ) =
      LaurentPolynomial.C (uElem ℓ) * LaurentPolynomial.T 1 := by
  have hwx : prePsiWeight ℓ - 2 = (ℓ : ℤ) ^ 2 - 3 := by
    have hpre : prePsiWeight ℓ = (ℓ : ℤ) ^ 2 - 1 := by
      obtain ⟨m, hm⟩ := hℓ
      have hmod : ℓ % 2 = 1 := by omega
      simp [prePsiWeight, hmod]
    rw [hpre]; ring
  have hpsi := gmCoaction_psiXElem ℓ
  have htwo := gmCoaction_twoYElem ℓ
  have hinv := gmCoaction_unit_inv ℓ (isUnit_twoYElem ℓ).unit (w := 3) (by simpa using htwo)
  have hpow := gmCoaction_unit_pow ℓ ((isUnit_twoYElem ℓ).unit⁻¹) (w := -3)
    (by simpa using hinv) (mNat ℓ)
  have hu_val : (uUnit ℓ : Y1RigidRing ℓ) =
      psiXElem ℓ * (((isUnit_twoYElem ℓ).unit⁻¹ ^ mNat ℓ :
        (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) := by
    simp [uUnit, Units.val_mul]
  have hC : LaurentPolynomial.C (uElem ℓ) =
      LaurentPolynomial.C (psiXElem ℓ) *
        LaurentPolynomial.C (((isUnit_twoYElem ℓ).unit⁻¹ ^ mNat ℓ :
          (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) := by
    rw [uElem, hu_val, map_mul]
  have h3m := mNat_mul_three ℓ hℓ2 h3
  have hexp : (ℓ : ℤ) ^ 2 - 3 + (mNat ℓ : ℤ) * (-3) = 1 := by
    linear_combination -h3m
  have hT : (LaurentPolynomial.T ((ℓ : ℤ) ^ 2 - 3) : LaurentPolynomial (Y1RigidRing ℓ)) *
      (LaurentPolynomial.T ((mNat ℓ : ℤ) * (-3)) : LaurentPolynomial (Y1RigidRing ℓ)) =
      (LaurentPolynomial.T 1 : LaurentPolynomial (Y1RigidRing ℓ)) := by
    rw [← LaurentPolynomial.T_add, hexp]
  rw [uElem, hu_val]
  simp only [map_mul]
  rw [hpsi, hpow, hwx, ← hT]
  ring

/-! ## 4. The genuine degree-0 `𝔾_m`-invariant subalgebra `Y1InvSubalgebra ℓ` -/

/-- The genuine degree-0 `𝔾_m`-invariant subalgebra of `Y1RigidRing ℓ`:
the elements `f` with `gmCoaction ℓ f = C f`. -/
noncomputable def Y1InvSubalgebra (ℓ : ℕ) : Subalgebra (baseRingZ16L ℓ) (Y1RigidRing ℓ) where
  carrier := {f | gmCoaction ℓ f = LaurentPolynomial.C f}
  add_mem' := by
    intro f g hf hg
    change gmCoaction ℓ (f + g) = LaurentPolynomial.C (f + g)
    calc gmCoaction ℓ (f + g) = gmCoaction ℓ f + gmCoaction ℓ g :=
          map_add (gmCoaction ℓ) f g
      _ = LaurentPolynomial.C f + LaurentPolynomial.C g := by rw [hf, hg]
      _ = LaurentPolynomial.C (f + g) :=
          (map_add (LaurentPolynomial.C : Y1RigidRing ℓ →+* LaurentPolynomial (Y1RigidRing ℓ))
            f g).symm
  zero_mem' := by
    change gmCoaction ℓ 0 = LaurentPolynomial.C 0
    rw [map_zero, map_zero]
  mul_mem' := by
    intro f g hf hg
    change gmCoaction ℓ (f * g) = LaurentPolynomial.C (f * g)
    calc gmCoaction ℓ (f * g) = gmCoaction ℓ f * gmCoaction ℓ g :=
          map_mul (gmCoaction ℓ) f g
      _ = LaurentPolynomial.C f * LaurentPolynomial.C g := by rw [hf, hg]
      _ = LaurentPolynomial.C (f * g) :=
          (map_mul (LaurentPolynomial.C : Y1RigidRing ℓ →+* LaurentPolynomial (Y1RigidRing ℓ))
            f g).symm
  one_mem' := by
    change gmCoaction ℓ 1 = LaurentPolynomial.C 1
    rw [map_one, map_one]
  algebraMap_mem' := by
    intro r
    change gmCoaction ℓ (algebraMap (baseRingZ16L ℓ) (Y1RigidRing ℓ) r) =
      LaurentPolynomial.C (algebraMap (baseRingZ16L ℓ) (Y1RigidRing ℓ) r)
    rw [AlgHom.commutes, LaurentPolynomial.algebraMap_apply]

theorem mem_y1InvSubalgebra_iff (ℓ : ℕ) (f : Y1RigidRing ℓ) :
    f ∈ Y1InvSubalgebra ℓ ↔ gmCoaction ℓ f = LaurentPolynomial.C f := Iff.rfl

theorem laurent_C_add {A : Type*} [CommRing A] (a b : A) :
    LaurentPolynomial.C (a + b) = LaurentPolynomial.C a + LaurentPolynomial.C b :=
  map_add (LaurentPolynomial.C : A →+* LaurentPolynomial A) a b

theorem laurent_C_mul {A : Type*} [CommRing A] (a b : A) :
    LaurentPolynomial.C (a * b) = LaurentPolynomial.C a * LaurentPolynomial.C b :=
  map_mul (LaurentPolynomial.C : A →+* LaurentPolynomial A) a b

@[simp] theorem y1InvSubalgebra_val_mk (ℓ : ℕ) (f : Y1InvSubalgebra ℓ) :
    (f : Y1RigidRing ℓ) = f.1 := rfl

/-- The integer power of the weight-1 unit `u_ℓ` in `Y1RigidRing ℓ`. -/
noncomputable def uZpow (ℓ : ℕ) (k : ℤ) : Y1RigidRing ℓ :=
  (((uUnit ℓ) ^ k : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ)

@[simp] theorem uZpow_zero (ℓ : ℕ) : uZpow ℓ 0 = 1 := by
  simp [uZpow]

@[simp] theorem uZpow_one (ℓ : ℕ) : uZpow ℓ 1 = uElem ℓ := by
  simp [uZpow, uElem]

theorem uZpow_add (ℓ : ℕ) (a b : ℤ) :
    uZpow ℓ a * uZpow ℓ b = uZpow ℓ (a + b) := by
  simp only [uZpow, ← Units.val_mul, ← zpow_add]

theorem uZpow_add_neg (ℓ : ℕ) (k : ℤ) :
    uZpow ℓ k * uZpow ℓ (-k) = 1 := by
  rw [uZpow_add, add_neg_cancel, uZpow_zero]

theorem uZpow_neg_add (ℓ : ℕ) (k : ℤ) :
    uZpow ℓ (-k) * uZpow ℓ k = 1 := by
  rw [uZpow_add, neg_add_cancel, uZpow_zero]

theorem gmCoaction_uZpow (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (k : ℤ) :
    gmCoaction ℓ (uZpow ℓ k) =
      LaurentPolynomial.C (uZpow ℓ k) * LaurentPolynomial.T k := by
  have hu : gmCoaction ℓ (uElem ℓ) =
      LaurentPolynomial.C (uElem ℓ) * LaurentPolynomial.T 1 :=
    gmCoaction_uElem ℓ hℓ hℓ2 h3
  rcases le_or_gt 0 k with hk | hk
  · let n := k.toNat
    have hkn : k = (n : ℤ) := (Int.toNat_of_nonneg hk).symm
    have hpow : ((uUnit ℓ) ^ k : (Y1RigidRing ℓ)ˣ) = (uUnit ℓ) ^ n := by
      rw [hkn, zpow_natCast]
    rw [uZpow, hpow,
      gmCoaction_unit_pow ℓ (uUnit ℓ) (by simpa [uElem] using hu) n]
    have hT : (LaurentPolynomial.T ((n : ℤ) * 1) : LaurentPolynomial (Y1RigidRing ℓ)) =
        LaurentPolynomial.T k := by
      congr 1
      rw [hkn]
      ring
    rw [← hT]
  · let n := (-k).toNat
    have hkn : k = -(n : ℤ) := by
      have h := Int.toNat_of_nonneg (by omega : 0 ≤ -k)
      omega
    have hpow : ((uUnit ℓ) ^ k : (Y1RigidRing ℓ)ˣ) = (uUnit ℓ)⁻¹ ^ n := by
      rw [hkn, ← zpow_natCast, zpow_neg, inv_zpow]
    have huinv : gmCoaction ℓ (((uUnit ℓ)⁻¹ : (Y1RigidRing ℓ)ˣ) :
        Y1RigidRing ℓ) =
        LaurentPolynomial.C (((uUnit ℓ)⁻¹ : (Y1RigidRing ℓ)ˣ) : Y1RigidRing ℓ) *
          LaurentPolynomial.T (-1) :=
      gmCoaction_unit_inv ℓ (uUnit ℓ) (w := 1) (by simpa [uElem] using hu)
    rw [uZpow, hpow,
      gmCoaction_unit_pow ℓ ((uUnit ℓ)⁻¹) huinv n]
    have hT : (LaurentPolynomial.T ((n : ℤ) * -1) : LaurentPolynomial (Y1RigidRing ℓ)) =
        LaurentPolynomial.T k := by
      congr 1
      omega
    rw [← hT]

/-! ### The Laurent splitting of `Y1RigidRing ℓ` over `Y1InvSubalgebra ℓ` -/

/-- Products of unit powers with weighted exponents. -/
theorem prod_zpow_units {A ι : Type*} [CommRing A] (u : Aˣ) (a : ι → ℤ)
    (d : ι →₀ ℕ) :
    d.prod (fun i k => (((u ^ a i : Aˣ) ^ k : Aˣ) : A)) =
      ((u ^ (Finsupp.weight a d) : Aˣ) : A) := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add i k d hi hk ih =>
      rw [Finsupp.prod_add_index]
      · rw [Finsupp.prod_single_index (by simp)]
        have hw : Finsupp.weight a ((fun₀ | i => k) + d) =
            (k : ℤ) * a i + Finsupp.weight a d := by
          rw [(Finsupp.weight a).map_add, Finsupp.weight_single, nsmul_eq_mul]
        rw [hw]
        have h1 : (((u ^ a i : Aˣ) ^ k : Aˣ) : A) =
            ((u ^ ((k : ℤ) * a i) : Aˣ) : A) := by
          congr 1
          rw [← zpow_natCast ((u ^ a i : Aˣ)) k, ← zpow_mul]
          congr 1
          ring
        rw [h1, ih, ← Units.val_mul, ← zpow_add]
      · intro j _
        simp
      · intro j _ c₁ c₂
        simp [pow_add, Units.val_mul]

/-- The monomial expression for `Ideal.Quotient.mk` in `Y1RigidRing ℓ`. -/
theorem mk_monomial_eq_prod (ℓ : ℕ) (d : Fin 5 →₀ ℕ) (r : baseRingZ16L ℓ) :
    Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d r) =
      algebraMap (baseRingZ16L ℓ) (Y1RigidRing ℓ) r *
        d.prod (fun i k =>
          (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) ^ k) := by
  have h := congrArg (fun f => f (MvPolynomial.monomial d r))
    (y1Generators_aeval_eq_mk ℓ)
  rw [MvPolynomial.aeval_monomial] at h
  simpa using h.symm

/-- If `gmCoaction ℓ f = C f * T m`, then `f * u^{-m}` is `𝔾_m`-invariant. -/
theorem invariant_mul_uZpow_mem (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (f : Y1RigidRing ℓ) {m : ℤ}
    (hf : gmCoaction ℓ f = LaurentPolynomial.C f * LaurentPolynomial.T m) :
    f * uZpow ℓ (-m) ∈ Y1InvSubalgebra ℓ := by
  change gmCoaction ℓ (f * uZpow ℓ (-m)) =
    LaurentPolynomial.C (f * uZpow ℓ (-m))
  calc
    gmCoaction ℓ (f * uZpow ℓ (-m)) =
        gmCoaction ℓ f * gmCoaction ℓ (uZpow ℓ (-m)) := map_mul (gmCoaction ℓ) f _
    _ = (LaurentPolynomial.C f * LaurentPolynomial.T m) *
          (LaurentPolynomial.C (uZpow ℓ (-m)) * LaurentPolynomial.T (-m)) := by
          rw [hf, gmCoaction_uZpow ℓ hℓ hℓ2 h3 (-m)]
    _ = (LaurentPolynomial.C f * LaurentPolynomial.C (uZpow ℓ (-m))) *
          (LaurentPolynomial.T m * LaurentPolynomial.T (-m)) := by ring
    _ = LaurentPolynomial.C (f * uZpow ℓ (-m)) *
          LaurentPolynomial.T (m + -m) := by
          rw [← map_mul (LaurentPolynomial.C :
                Y1RigidRing ℓ →+* LaurentPolynomial (Y1RigidRing ℓ)),
              ← LaurentPolynomial.T_add]
    _ = LaurentPolynomial.C (f * uZpow ℓ (-m)) := by simp

/-- The invariant element `f · u^{-m}` associated to a weight-`m` homogeneous element `f`. -/
noncomputable def invUZpowElem (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (f : Y1RigidRing ℓ) {m : ℤ}
    (hf : gmCoaction ℓ f = LaurentPolynomial.C f * LaurentPolynomial.T m) :
    Y1InvSubalgebra ℓ :=
  ⟨f * uZpow ℓ (-m), invariant_mul_uZpow_mem ℓ hℓ hℓ2 h3 f hf⟩

@[simp] theorem invUZpowElem_val (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (f : Y1RigidRing ℓ) {m : ℤ}
    (hf : gmCoaction ℓ f = LaurentPolynomial.C f * LaurentPolynomial.T m) :
    (invUZpowElem ℓ hℓ hℓ2 h3 f hf : Y1RigidRing ℓ) = f * uZpow ℓ (-m) :=
  rfl

theorem gmCoaction_add_eq_C_mul_T (ℓ : ℕ) (f g : Y1RigidRing ℓ) {m : ℤ}
    (hf : gmCoaction ℓ f = LaurentPolynomial.C f * LaurentPolynomial.T m)
    (hg : gmCoaction ℓ g = LaurentPolynomial.C g * LaurentPolynomial.T m) :
    gmCoaction ℓ (f + g) =
      LaurentPolynomial.C (f + g) * LaurentPolynomial.T m := by
  rw [map_add (gmCoaction ℓ) f g, hf, hg]
  calc
    LaurentPolynomial.C f * LaurentPolynomial.T m +
        LaurentPolynomial.C g * LaurentPolynomial.T m
        = (LaurentPolynomial.C f + LaurentPolynomial.C g) *
            LaurentPolynomial.T m := by ring
    _ = LaurentPolynomial.C (f + g) * LaurentPolynomial.T m := by
          rw [← laurent_C_add f g]

theorem invUZpowElem_add (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (f g : Y1RigidRing ℓ) {m : ℤ}
    (hf : gmCoaction ℓ f = LaurentPolynomial.C f * LaurentPolynomial.T m)
    (hg : gmCoaction ℓ g = LaurentPolynomial.C g * LaurentPolynomial.T m) :
    invUZpowElem ℓ hℓ hℓ2 h3 (f + g) (gmCoaction_add_eq_C_mul_T ℓ f g hf hg) =
      invUZpowElem ℓ hℓ hℓ2 h3 f hf + invUZpowElem ℓ hℓ hℓ2 h3 g hg := by
  apply Subtype.ext
  change (f + g) * uZpow ℓ (-m) = f * uZpow ℓ (-m) + g * uZpow ℓ (-m)
  rw [add_mul]

theorem invUZpowElem_mk_add (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (p q : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) {m : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) p m)
    (hq : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) q m) :
    invUZpowElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) (p + q))
        (gmCoaction_eq_C_mul_T_of_homogeneous ℓ (hp.add hq)) =
      invUZpowElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) p)
        (gmCoaction_eq_C_mul_T_of_homogeneous ℓ hp) +
      invUZpowElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) q)
        (gmCoaction_eq_C_mul_T_of_homogeneous ℓ hq) := by
  apply Subtype.ext
  change Ideal.Quotient.mk (y1Ideal ℓ) (p + q) * uZpow ℓ (-m) =
    Ideal.Quotient.mk (y1Ideal ℓ) p * uZpow ℓ (-m) +
      Ideal.Quotient.mk (y1Ideal ℓ) q * uZpow ℓ (-m)
  rw [map_add (Ideal.Quotient.mk (y1Ideal ℓ)) p q]
  ring

theorem invUZpowElem_zero (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (m : ℤ) :
    invUZpowElem ℓ hℓ hℓ2 h3 (0 : Y1RigidRing ℓ)
      (m := m)
      (by rw [map_zero (gmCoaction ℓ), map_zero (LaurentPolynomial.C :
        Y1RigidRing ℓ →+* LaurentPolynomial (Y1RigidRing ℓ)), zero_mul]) = 0 := by
  apply Subtype.ext
  change (0 : Y1RigidRing ℓ) * uZpow ℓ (-m) = 0
  rw [zero_mul]

/-- The `𝔾_m`-invariant generator `X_i · u^{-wt_i}` in `Y1InvSubalgebra ℓ`. -/
noncomputable def invGenElem (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (i : Fin 5) : Y1InvSubalgebra ℓ :=
  invUZpowElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i))
    (gmCoaction_gen ℓ i)

@[simp] theorem invGenElem_val (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (i : Fin 5) :
    (invGenElem ℓ hℓ hℓ2 h3 i : Y1RigidRing ℓ) =
      Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i) * uZpow ℓ (-(wt5 ℓ i)) :=
  rfl

/-- The invariant element attached to a polynomial that vanishes in `Y1RigidRing ℓ`. -/
theorem invUZpowElem_eq_zero_of_mk_eq_zero (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) {m : ℤ}
    (hproof : gmCoaction ℓ (Ideal.Quotient.mk (y1Ideal ℓ) p) =
      LaurentPolynomial.C (Ideal.Quotient.mk (y1Ideal ℓ) p) * LaurentPolynomial.T m)
    (hp : Ideal.Quotient.mk (y1Ideal ℓ) p = 0) :
    invUZpowElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) p) hproof = 0 := by
  apply Subtype.ext
  change Ideal.Quotient.mk (y1Ideal ℓ) p * uZpow ℓ (-m) = 0
  rw [hp, zero_mul]

/-- Auxiliary map `R[X_0,...,X_4] →ₐ R[T;T⁻¹] ⊗_{R} A₀` sending `X_i ↦ C(X_i u^{-w_i}) T^{w_i}`. -/
noncomputable def y1RigidToInvLaurentAux (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    MvPolynomial (Fin 5) (baseRingZ16L ℓ) →ₐ[baseRingZ16L ℓ]
      LaurentPolynomial (Y1InvSubalgebra ℓ) :=
  MvPolynomial.aeval fun i : Fin 5 =>
    LaurentPolynomial.C (invGenElem ℓ hℓ hℓ2 h3 i) * LaurentPolynomial.T (wt5 ℓ i)

/-- The formula of the auxiliary map on a monomial. -/
theorem y1RigidToInvLaurentAux_monomial (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (d : Fin 5 →₀ ℕ) (r : baseRingZ16L ℓ) :
    y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3 (MvPolynomial.monomial d r) =
      LaurentPolynomial.C
        (invUZpowElem ℓ hℓ hℓ2 h3
          (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d r))
          (m := Finsupp.weight (wt5 ℓ) d)
          (by rw [gmCoaction_mk, coactRawPoly_monomial])) *
        LaurentPolynomial.T (Finsupp.weight (wt5 ℓ) d) := by
  classical
  rw [y1RigidToInvLaurentAux, MvPolynomial.aeval_monomial, LaurentPolynomial.algebraMap_apply,
    prod_C_mul_T (invGenElem ℓ hℓ hℓ2 h3) (wt5 ℓ) d]
  have hprod : (algebraMap (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) r) *
      d.prod (fun i k => (invGenElem ℓ hℓ hℓ2 h3 i) ^ k) =
      invUZpowElem ℓ hℓ hℓ2 h3
        (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d r))
        (m := Finsupp.weight (wt5 ℓ) d)
        (by rw [gmCoaction_mk, coactRawPoly_monomial]) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    rw [Finsupp.prod]
    have hcoe : ((∏ a ∈ d.support, (invGenElem ℓ hℓ hℓ2 h3 a) ^ d a :
        Y1InvSubalgebra ℓ) : Y1RigidRing ℓ) =
        ∏ a ∈ d.support, ((invGenElem ℓ hℓ hℓ2 h3 a : Y1RigidRing ℓ) ^ d a) := by
      exact map_prod (Subalgebra.val (Y1InvSubalgebra ℓ))
        (fun a => (invGenElem ℓ hℓ hℓ2 h3 a) ^ d a) d.support
    rw [hcoe]
    simp only [invGenElem_val]
    change algebraMap (baseRingZ16L ℓ) (Y1RigidRing ℓ) r *
      (∏ i ∈ d.support,
        (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i) *
          uZpow ℓ (-(wt5 ℓ i))) ^ d i) =
      Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.monomial d r) *
        uZpow ℓ (-(Finsupp.weight (wt5 ℓ) d))
    have hdist : (∏ i ∈ d.support,
        (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i) *
          uZpow ℓ (-(wt5 ℓ i))) ^ d i) =
        (∏ i ∈ d.support, (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) ^ d i) *
          (∏ i ∈ d.support, (uZpow ℓ (-(wt5 ℓ i))) ^ d i) := by
      calc
        (∏ i ∈ d.support,
            (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i) *
              uZpow ℓ (-(wt5 ℓ i))) ^ d i)
            = ∏ i ∈ d.support,
                ((Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)) ^ d i *
                  (uZpow ℓ (-(wt5 ℓ i))) ^ d i) :=
              Finset.prod_congr rfl fun i _ => mul_pow _ _ _
        _ = _ := Finset.prod_mul_distrib
    rw [hdist]
    have huprod : (∏ i ∈ d.support, (uZpow ℓ (-(wt5 ℓ i))) ^ d i) =
        uZpow ℓ (-(Finsupp.weight (wt5 ℓ) d)) := by
      have h := prod_zpow_units (uUnit ℓ) (fun i : Fin 5 => -(wt5 ℓ i)) d
      have hw : Finsupp.weight (fun i : Fin 5 => -(wt5 ℓ i)) d =
          -(Finsupp.weight (wt5 ℓ) d) := by
        rw [Finsupp.weight_apply, Finsupp.weight_apply]
        simp [Finsupp.sum, Finset.sum_neg_distrib]
      rw [hw] at h
      simpa [Finsupp.prod, uZpow, Units.val_pow_eq_pow_val] using h
    rw [huprod]
    have hmk := mk_monomial_eq_prod ℓ d r
    rw [Finsupp.prod] at hmk
    rw [hmk]
    ring
  rw [show LaurentPolynomial.C (algebraMap (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) r) *
      (LaurentPolynomial.C (d.prod fun i k =>
        (invGenElem ℓ hℓ hℓ2 h3 i) ^ k) *
        LaurentPolynomial.T (Finsupp.weight (wt5 ℓ) d)) =
      (LaurentPolynomial.C (algebraMap (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) r) *
        LaurentPolynomial.C (d.prod fun i k =>
          (invGenElem ℓ hℓ hℓ2 h3 i) ^ k)) *
        LaurentPolynomial.T (Finsupp.weight (wt5 ℓ) d) by ring]
  rw [← map_mul (LaurentPolynomial.C : Y1InvSubalgebra ℓ →+*
    LaurentPolynomial (Y1InvSubalgebra ℓ)), hprod]

/-- The auxiliary map on a weighted homogeneous polynomial. -/
theorem y1RigidToInvLaurentAux_of_homogeneous (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) {p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)} {m : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous (wt5 ℓ) p m) :
    y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3 p =
      LaurentPolynomial.C
        (invUZpowElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) p)
          (gmCoaction_eq_C_mul_T_of_homogeneous ℓ hp)) *
        LaurentPolynomial.T m := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
      have h0 : Ideal.Quotient.mk (y1Ideal ℓ) (0 : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) =
          0 := map_zero _
      rw [map_zero (y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3),
        invUZpowElem_eq_zero_of_mk_eq_zero ℓ hℓ hℓ2 h3 0 (m := m) _ h0,
        map_zero, zero_mul]
  | add p q hp hq ihp ihq =>
      rw [map_add (y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3) p q, ihp, ihq]
      have hadd := invUZpowElem_mk_add ℓ hℓ hℓ2 h3 p q hp hq
      rw [hadd]
      set a : Y1InvSubalgebra ℓ :=
        invUZpowElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) p)
          (gmCoaction_eq_C_mul_T_of_homogeneous ℓ hp)
      set b : Y1InvSubalgebra ℓ :=
        invUZpowElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) q)
          (gmCoaction_eq_C_mul_T_of_homogeneous ℓ hq)
      rw [laurent_C_add a b, add_mul]
  | monomial d r hd =>
      subst m
      rw [y1RigidToInvLaurentAux_monomial ℓ hℓ hℓ2 h3 d r]

/-- The auxiliary map kills the defining ideal `y1Ideal ℓ`. -/
theorem y1RigidToInvLaurentAux_eq_zero_of_mem_y1Ideal (ℓ : ℕ) (hℓ : Odd ℓ)
    (hℓ2 : 2 ≤ ℓ) (h3 : 3 ∣ ℓ ^ 2 - 4) {p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)}
    (hp : p ∈ y1Ideal ℓ) :
    y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3 p = 0 := by
  have hle : y1Ideal ℓ ≤ RingHom.ker (y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3).toRingHom := by
    rw [y1Ideal, Ideal.span_le]
    rintro x ⟨j, rfl⟩
    fin_cases j
    · change y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3 (y1Rel0 ℓ) = 0
      rw [y1RigidToInvLaurentAux_of_homogeneous ℓ hℓ hℓ2 h3
        (y1Rel0_isWeightedHomogeneous ℓ)]
      have hq : Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel0 ℓ) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, by simp [y1Rel]⟩)
      rw [invUZpowElem_eq_zero_of_mk_eq_zero ℓ hℓ hℓ2 h3 (y1Rel0 ℓ) (m := 6) _ hq,
        map_zero, zero_mul]
    · change y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3 (y1Rel1 ℓ) = 0
      rw [y1RigidToInvLaurentAux_of_homogeneous ℓ hℓ hℓ2 h3
        (y1Rel1_isWeightedHomogeneous ℓ)]
      have hq : Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel1 ℓ) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, by simp [y1Rel]⟩)
      rw [invUZpowElem_eq_zero_of_mk_eq_zero ℓ hℓ hℓ2 h3 (y1Rel1 ℓ)
          (m := prePsiWeight ℓ) _ hq,
        map_zero, zero_mul]
    · change y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3 (y1Rel2 ℓ) = 0
      rw [y1RigidToInvLaurentAux_of_homogeneous ℓ hℓ hℓ2 h3
        (y1Rel2_isWeightedHomogeneous ℓ)]
      have hq : Ideal.Quotient.mk (y1Ideal ℓ) (y1Rel2 ℓ) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨2, by simp [y1Rel]⟩)
      rw [invUZpowElem_eq_zero_of_mk_eq_zero ℓ hℓ hℓ2 h3 (y1Rel2 ℓ) (m := 0) _ hq,
        map_zero, zero_mul]
  exact RingHom.mem_ker.mp (hle hp)

/-- The descended `𝔾_m`-invariant Laurent expansion `Y1RigidRing ℓ →ₐ R[T;T⁻¹]`. -/
noncomputable def y1RigidToInvLaurent (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] LaurentPolynomial (Y1InvSubalgebra ℓ) :=
  Ideal.Quotient.liftₐ (y1Ideal ℓ) (y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3)
    (fun _ hp => y1RigidToInvLaurentAux_eq_zero_of_mem_y1Ideal ℓ hℓ hℓ2 h3 hp)

@[simp] theorem y1RigidToInvLaurent_mk (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (p : MvPolynomial (Fin 5) (baseRingZ16L ℓ)) :
    y1RigidToInvLaurent ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) p) =
      y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3 p := by
  rfl

/-- The invariant coefficient `c_k · u^{-k}` attached to the `k`-th Laurent coefficient. -/
noncomputable def coeffInvElem (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (f : Y1RigidRing ℓ) (k : ℤ) : Y1InvSubalgebra ℓ :=
  invUZpowElem ℓ hℓ hℓ2 h3 ((gmCoaction ℓ f).coeff k)
    (gmCoaction_coeff_weight ℓ f k)

@[simp] theorem coeffInvElem_val (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (f : Y1RigidRing ℓ) (k : ℤ) :
    (coeffInvElem ℓ hℓ hℓ2 h3 f k : Y1RigidRing ℓ) =
      (gmCoaction ℓ f).coeff k * uZpow ℓ (-k) :=
  rfl

/-- The exact coefficient formula of the Laurent splitting. -/
theorem y1RigidToInvLaurent_coeff_formula (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (f : Y1RigidRing ℓ) :
    y1RigidToInvLaurent ℓ hℓ hℓ2 h3 f =
      ∑ k ∈ (gmCoaction ℓ f).coeff.support,
        LaurentPolynomial.C (coeffInvElem ℓ hℓ hℓ2 h3 f k) * LaurentPolynomial.T k := by
  classical
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := y1Ideal ℓ) f
  rw [y1RigidToInvLaurent_mk]
  let F : ℤ → LaurentPolynomial (Y1InvSubalgebra ℓ) := fun m =>
    y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3
      (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) m p)
  have hmap : y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3 p = ∑ᶠ m, F m := by
    rw [← MvPolynomial.sum_weightedHomogeneousComponent (wt5 ℓ) p]
    exact map_finsum (y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3)
      (MvPolynomial.weightedHomogeneousComponent_finsupp p)
  rw [hmap]
  have hF : ∀ m : ℤ, F m =
      LaurentPolynomial.C
        (invUZpowElem ℓ hℓ hℓ2 h3
          (Ideal.Quotient.mk (y1Ideal ℓ)
            (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) m p))
          (gmCoaction_eq_C_mul_T_of_homogeneous ℓ
            (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous
              (w := wt5 ℓ) m p))) *
        LaurentPolynomial.T m := by
    intro m
    exact y1RigidToInvLaurentAux_of_homogeneous ℓ hℓ hℓ2 h3
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := wt5 ℓ) m p)
  rw [finsum_congr hF]
  have hFG : ∀ m : ℤ,
      LaurentPolynomial.C
        (invUZpowElem ℓ hℓ hℓ2 h3
          (Ideal.Quotient.mk (y1Ideal ℓ)
            (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) m p))
          (gmCoaction_eq_C_mul_T_of_homogeneous ℓ
            (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous
              (w := wt5 ℓ) m p))) *
        LaurentPolynomial.T m =
      LaurentPolynomial.C
        (coeffInvElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) p) m) *
        LaurentPolynomial.T m := by
    intro m
    have hcoeff := gmCoaction_coeff_eq_weightedHomogeneousComponent ℓ p m
    have hval : (invUZpowElem ℓ hℓ hℓ2 h3
        (Ideal.Quotient.mk (y1Ideal ℓ)
          (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) m p))
        (gmCoaction_eq_C_mul_T_of_homogeneous ℓ
          (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous
            (w := wt5 ℓ) m p)) : Y1InvSubalgebra ℓ) =
        coeffInvElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) p) m := by
      apply Subtype.ext
      change Ideal.Quotient.mk (y1Ideal ℓ)
          (MvPolynomial.weightedHomogeneousComponent (wt5 ℓ) m p) * uZpow ℓ (-m) =
        (gmCoaction ℓ (Ideal.Quotient.mk (y1Ideal ℓ) p)).coeff m * uZpow ℓ (-m)
      rw [hcoeff]
    exact congrArg (fun a : Y1InvSubalgebra ℓ =>
      LaurentPolynomial.C a * LaurentPolynomial.T m) hval
  rw [finsum_congr hFG]
  have hsupp : Function.support (fun m : ℤ =>
      LaurentPolynomial.C (coeffInvElem ℓ hℓ hℓ2 h3
        (Ideal.Quotient.mk (y1Ideal ℓ) p) m) * LaurentPolynomial.T m) ⊆
      ↑(gmCoaction ℓ (Ideal.Quotient.mk (y1Ideal ℓ) p)).coeff.support := by
    intro m hm
    by_contra hmnot
    have hm0 : (gmCoaction ℓ (Ideal.Quotient.mk (y1Ideal ℓ) p)).coeff m = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa using hmnot)
    have hc0 : coeffInvElem ℓ hℓ hℓ2 h3 (Ideal.Quotient.mk (y1Ideal ℓ) p) m = 0 := by
      apply Subtype.ext
      change (gmCoaction ℓ (Ideal.Quotient.mk (y1Ideal ℓ) p)).coeff m * uZpow ℓ (-m) = 0
      rw [hm0, zero_mul]
    exact hm (by
      change LaurentPolynomial.C (coeffInvElem ℓ hℓ hℓ2 h3
        (Ideal.Quotient.mk (y1Ideal ℓ) p) m) * LaurentPolynomial.T m = 0
      rw [hc0, map_zero, zero_mul])
  exact finsum_eq_sum_of_support_subset _ hsupp

/-- The forward map on a weight-`n` element `f` with `gmCoaction f = C f · T^n`. -/
theorem y1RigidToInvLaurent_of_weight (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (f : Y1RigidRing ℓ) (n : ℤ)
    (hf : gmCoaction ℓ f = LaurentPolynomial.C f * LaurentPolynomial.T n) :
    y1RigidToInvLaurent ℓ hℓ hℓ2 h3 f =
      LaurentPolynomial.C (invUZpowElem ℓ hℓ hℓ2 h3 f (m := n) hf) *
        LaurentPolynomial.T n := by
  classical
  rw [y1RigidToInvLaurent_coeff_formula ℓ hℓ hℓ2 h3 f]
  have hcoeff : ∀ k : ℤ, (gmCoaction ℓ f).coeff k = if n = k then f else 0 := by
    intro k
    rw [hf]
    exact coeff_C_mul_T f n k
  have hterm : ∀ k ∈ (gmCoaction ℓ f).coeff.support,
      LaurentPolynomial.C (coeffInvElem ℓ hℓ hℓ2 h3 f k) * LaurentPolynomial.T k =
      if k = n then
        LaurentPolynomial.C (invUZpowElem ℓ hℓ hℓ2 h3 f (m := n) hf) *
          LaurentPolynomial.T n
      else 0 := by
    intro k hk
    by_cases hkn : k = n
    · subst k
      have hval : coeffInvElem ℓ hℓ hℓ2 h3 f n =
          invUZpowElem ℓ hℓ hℓ2 h3 f (m := n) hf := by
        apply Subtype.ext
        change (gmCoaction ℓ f).coeff n * uZpow ℓ (-n) =
          f * uZpow ℓ (-n)
        rw [hcoeff n]
        simp
      rw [hval]
      simp
    · have hzero : (gmCoaction ℓ f).coeff k = 0 := by
        rw [hcoeff k]
        exact ite_eq_right (Ne.symm hkn)
      have hc0 : coeffInvElem ℓ hℓ hℓ2 h3 f k = 0 := by
        apply Subtype.ext
        change (gmCoaction ℓ f).coeff k * uZpow ℓ (-k) = 0
        rw [hzero, zero_mul]
      rw [hc0, map_zero, zero_mul]
      exact (ite_eq_right hkn).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hn : n ∈ (gmCoaction ℓ f).coeff.support
  · simp [hn]
  · have hs0 : (gmCoaction ℓ f).coeff n = 0 := Finsupp.notMem_support_iff.mp hn
    have hf0 : f = 0 := by
      have h : (gmCoaction ℓ f).coeff n = f := by simpa using hcoeff n
      exact h.symm.trans hs0
    subst hf0
    have hsub : invUZpowElem ℓ hℓ hℓ2 h3 (0 : Y1RigidRing ℓ) (m := n)
        (by rw [map_zero (gmCoaction ℓ), map_zero (LaurentPolynomial.C :
          Y1RigidRing ℓ →+* LaurentPolynomial (Y1RigidRing ℓ)), zero_mul]) = 0 :=
      invUZpowElem_zero ℓ hℓ hℓ2 h3 n
    simp [hsub]

/-! ### The inverse Laurent evaluation `A₀[T;T⁻¹] → Y1RigidRing ℓ` -/

/-- Evaluation of `A₀[T;T⁻¹]` at `T = u_ℓ` into `Y1RigidRing ℓ`. -/
noncomputable def y1InvLaurentToRigid (ℓ : ℕ) :
    LaurentPolynomial (Y1InvSubalgebra ℓ) →ₐ[baseRingZ16L ℓ] Y1RigidRing ℓ where
  toRingHom := LaurentPolynomial.eval₂
    ((Subalgebra.val (Y1InvSubalgebra ℓ)) : Y1InvSubalgebra ℓ →+* Y1RigidRing ℓ) (uUnit ℓ)
  commutes' := by
    intro r
    change LaurentPolynomial.eval₂
      ((Subalgebra.val (Y1InvSubalgebra ℓ)) : Y1InvSubalgebra ℓ →+* Y1RigidRing ℓ)
      (uUnit ℓ) (algebraMap (baseRingZ16L ℓ)
        (LaurentPolynomial (Y1InvSubalgebra ℓ)) r) =
      algebraMap (baseRingZ16L ℓ) (Y1RigidRing ℓ) r
    rw [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    exact (Subalgebra.val (Y1InvSubalgebra ℓ)).commutes r

@[simp] theorem y1InvLaurentToRigid_C (ℓ : ℕ) (a : Y1InvSubalgebra ℓ) :
    y1InvLaurentToRigid ℓ (LaurentPolynomial.C a) = (a : Y1RigidRing ℓ) := by
  change LaurentPolynomial.eval₂
    ((Subalgebra.val (Y1InvSubalgebra ℓ)) : Y1InvSubalgebra ℓ →+* Y1RigidRing ℓ)
    (uUnit ℓ) (LaurentPolynomial.C a) = (a : Y1RigidRing ℓ)
  rw [LaurentPolynomial.eval₂_C]
  rfl

@[simp] theorem y1InvLaurentToRigid_T (ℓ : ℕ) (n : ℤ) :
    y1InvLaurentToRigid ℓ (LaurentPolynomial.T n) = uZpow ℓ n := by
  change LaurentPolynomial.eval₂
    ((Subalgebra.val (Y1InvSubalgebra ℓ)) : Y1InvSubalgebra ℓ →+* Y1RigidRing ℓ)
    (uUnit ℓ) (LaurentPolynomial.T n) = uZpow ℓ n
  rw [LaurentPolynomial.eval₂_T]
  rfl

@[simp] theorem y1InvLaurentToRigid_C_mul_T (ℓ : ℕ) (a : Y1InvSubalgebra ℓ) (n : ℤ) :
    y1InvLaurentToRigid ℓ (LaurentPolynomial.C a * LaurentPolynomial.T n) =
      (a : Y1RigidRing ℓ) * uZpow ℓ n := by
  change LaurentPolynomial.eval₂
    ((Subalgebra.val (Y1InvSubalgebra ℓ)) : Y1InvSubalgebra ℓ →+* Y1RigidRing ℓ)
    (uUnit ℓ) (LaurentPolynomial.C a * LaurentPolynomial.T n) = _
  rw [LaurentPolynomial.eval₂_C_mul_T]
  rfl

theorem y1InvLaurentToRigid_comp_y1RigidToInvLaurent (ℓ : ℕ) (hℓ : Odd ℓ)
    (hℓ2 : 2 ≤ ℓ) (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (y1InvLaurentToRigid ℓ).comp (y1RigidToInvLaurent ℓ hℓ hℓ2 h3) =
      AlgHom.id (baseRingZ16L ℓ) (Y1RigidRing ℓ) := by
  apply Ideal.Quotient.algHom_ext (baseRingZ16L ℓ)
  apply MvPolynomial.algHom_ext
  intro i
  change y1InvLaurentToRigid ℓ (y1RigidToInvLaurent ℓ hℓ hℓ2 h3
    (Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i))) =
    Ideal.Quotient.mk (y1Ideal ℓ) (MvPolynomial.X i)
  rw [y1RigidToInvLaurent_mk]
  have hX : y1RigidToInvLaurentAux ℓ hℓ hℓ2 h3 (MvPolynomial.X i) =
      LaurentPolynomial.C (invGenElem ℓ hℓ hℓ2 h3 i) *
        LaurentPolynomial.T (wt5 ℓ i) := by
    simp [y1RigidToInvLaurentAux]
  rw [hX, y1InvLaurentToRigid_C_mul_T, invGenElem_val, mul_assoc,
    uZpow_neg_add, mul_one]

/-- On a `𝔾_m`-invariant element, the forward Laurent map is simply `C`. -/
theorem y1RigidToInvLaurent_invariant (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (a : Y1InvSubalgebra ℓ) :
    y1RigidToInvLaurent ℓ hℓ hℓ2 h3 (a : Y1RigidRing ℓ) = LaurentPolynomial.C a := by
  have hf : gmCoaction ℓ (a : Y1RigidRing ℓ) =
      LaurentPolynomial.C (a : Y1RigidRing ℓ) * LaurentPolynomial.T 0 := by
    rw [LaurentPolynomial.T_zero, mul_one]
    exact a.2
  rw [y1RigidToInvLaurent_of_weight ℓ hℓ hℓ2 h3 (a : Y1RigidRing ℓ) 0 hf]
  have hval : invUZpowElem ℓ hℓ hℓ2 h3 (a : Y1RigidRing ℓ) (m := 0) hf = a := by
    apply Subtype.ext
    change (a : Y1RigidRing ℓ) * uZpow ℓ (-(0 : ℤ)) = (a : Y1RigidRing ℓ)
    simp
  rw [hval, LaurentPolynomial.T_zero, mul_one]

/-- On weight-`n` elements `a · u^n`, the forward Laurent map returns `C a · T^n`. -/
theorem y1RigidToInvLaurent_invElem_mul_uZpow (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (a : Y1InvSubalgebra ℓ) (n : ℤ) :
    y1RigidToInvLaurent ℓ hℓ hℓ2 h3
      ((a : Y1RigidRing ℓ) * uZpow ℓ n) =
      LaurentPolynomial.C a * LaurentPolynomial.T n := by
  have hf : gmCoaction ℓ ((a : Y1RigidRing ℓ) * uZpow ℓ n) =
      LaurentPolynomial.C ((a : Y1RigidRing ℓ) * uZpow ℓ n) *
        LaurentPolynomial.T n := by
    calc
      gmCoaction ℓ ((a : Y1RigidRing ℓ) * uZpow ℓ n) =
          gmCoaction ℓ (a : Y1RigidRing ℓ) * gmCoaction ℓ (uZpow ℓ n) :=
            map_mul (gmCoaction ℓ) _ _
      _ = LaurentPolynomial.C (a : Y1RigidRing ℓ) *
            (LaurentPolynomial.C (uZpow ℓ n) * LaurentPolynomial.T n) := by
            rw [a.2, gmCoaction_uZpow ℓ hℓ hℓ2 h3 n]
      _ = (LaurentPolynomial.C (a : Y1RigidRing ℓ) *
            LaurentPolynomial.C (uZpow ℓ n)) * LaurentPolynomial.T n :=
            (mul_assoc _ _ _).symm
      _ = LaurentPolynomial.C ((a : Y1RigidRing ℓ) * uZpow ℓ n) *
            LaurentPolynomial.T n := by rw [laurent_C_mul]
  rw [y1RigidToInvLaurent_of_weight ℓ hℓ hℓ2 h3 _ n hf]
  have hval : invUZpowElem ℓ hℓ hℓ2 h3 ((a : Y1RigidRing ℓ) * uZpow ℓ n)
      (m := n) hf = a := by
    apply Subtype.ext
    change (a : Y1RigidRing ℓ) * uZpow ℓ n * uZpow ℓ (-n) = (a : Y1RigidRing ℓ)
    rw [mul_assoc, uZpow_add_neg, mul_one]
  rw [hval]

theorem y1RigidToInvLaurent_comp_y1InvLaurentToRigid (ℓ : ℕ) (hℓ : Odd ℓ)
    (hℓ2 : 2 ≤ ℓ) (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (y1RigidToInvLaurent ℓ hℓ hℓ2 h3).comp (y1InvLaurentToRigid ℓ) =
      AlgHom.id (baseRingZ16L ℓ) (LaurentPolynomial (Y1InvSubalgebra ℓ)) := by
  apply AlgHom.ext
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, hp, hq]
      rfl
  | C_mul_T n a =>
      change y1RigidToInvLaurent ℓ hℓ hℓ2 h3
        (y1InvLaurentToRigid ℓ (LaurentPolynomial.C a * LaurentPolynomial.T n)) =
        LaurentPolynomial.C a * LaurentPolynomial.T n
      rw [y1InvLaurentToRigid_C_mul_T]
      exact y1RigidToInvLaurent_invElem_mul_uZpow ℓ hℓ hℓ2 h3 a n

/-- The exact Laurent splitting `Y1RigidRing ℓ ≃ₐ R[T;T⁻¹] ⊗_{R} A₀`. -/
noncomputable def y1RigidEquivLaurentInv (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Y1RigidRing ℓ ≃ₐ[baseRingZ16L ℓ] LaurentPolynomial (Y1InvSubalgebra ℓ) :=
  AlgEquiv.ofAlgHom (y1RigidToInvLaurent ℓ hℓ hℓ2 h3) (y1InvLaurentToRigid ℓ)
    (y1RigidToInvLaurent_comp_y1InvLaurentToRigid ℓ hℓ hℓ2 h3)
    (y1InvLaurentToRigid_comp_y1RigidToInvLaurent ℓ hℓ hℓ2 h3)

@[simp] theorem y1RigidEquivLaurentInv_apply (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (f : Y1RigidRing ℓ) :
    y1RigidEquivLaurentInv ℓ hℓ hℓ2 h3 f = y1RigidToInvLaurent ℓ hℓ hℓ2 h3 f :=
  rfl

@[simp] theorem y1RigidEquivLaurentInv_uElem (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    y1RigidEquivLaurentInv ℓ hℓ hℓ2 h3 (uElem ℓ) = LaurentPolynomial.T 1 := by
  rw [y1RigidEquivLaurentInv_apply]
  have hf := gmCoaction_uElem ℓ hℓ hℓ2 h3
  rw [y1RigidToInvLaurent_of_weight ℓ hℓ hℓ2 h3 (uElem ℓ) 1 hf]
  have hval : invUZpowElem ℓ hℓ hℓ2 h3 (uElem ℓ) (m := 1) hf = 1 := by
    apply Subtype.ext
    change uElem ℓ * uZpow ℓ (-1) = 1
    rw [← uZpow_one ℓ, uZpow_add_neg]
  rw [hval, map_one, one_mul]

/-! ### The retraction `Y1RigidRing ℓ →ₐ Y1InvSubalgebra ℓ` and the quotient by `u_ℓ - 1` -/

/-- Evaluation of a Laurent polynomial at `1`, as an algebra homomorphism over the base ring. -/
noncomputable def laurentEvalOneAlg (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    LaurentPolynomial A →ₐ[R] A where
  toRingHom := laurentEvalOne A
  commutes' := by
    intro r
    change laurentEvalOne A (algebraMap R (LaurentPolynomial A) r) = algebraMap R A r
    rw [LaurentPolynomial.algebraMap_apply, laurentEvalOne_C]

/-- The retraction `Y1RigidRing ℓ →ₐ Y1InvSubalgebra ℓ` obtained by setting `T = 1`. -/
noncomputable def y1RigidToInv (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Y1RigidRing ℓ →ₐ[baseRingZ16L ℓ] Y1InvSubalgebra ℓ :=
  (laurentEvalOneAlg (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ)).comp
    (y1RigidEquivLaurentInv ℓ hℓ hℓ2 h3).toAlgHom

theorem y1RigidToInv_apply (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (f : Y1RigidRing ℓ) :
    y1RigidToInv ℓ hℓ hℓ2 h3 f =
      laurentEvalOne (Y1InvSubalgebra ℓ)
        (y1RigidEquivLaurentInv ℓ hℓ hℓ2 h3 f) := rfl

theorem y1RigidToInv_invariant (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (a : Y1InvSubalgebra ℓ) :
    y1RigidToInv ℓ hℓ hℓ2 h3 (a : Y1RigidRing ℓ) = a := by
  rw [y1RigidToInv_apply, y1RigidEquivLaurentInv_apply, y1RigidToInvLaurent_invariant]
  exact laurentEvalOne_C a

/-- `y1RigidToInv` is a retraction of the inclusion `Y1InvSubalgebra ℓ ↪ Y1RigidRing ℓ`. -/
theorem y1RigidToInv_comp_val (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (y1RigidToInv ℓ hℓ hℓ2 h3).comp (Y1InvSubalgebra ℓ).val =
      AlgHom.id (baseRingZ16L ℓ) (Y1InvSubalgebra ℓ) := by
  apply AlgHom.ext
  intro a
  exact y1RigidToInv_invariant ℓ hℓ hℓ2 h3 a

@[simp] theorem y1RigidToInv_uElem (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    y1RigidToInv ℓ hℓ hℓ2 h3 (uElem ℓ) = 1 := by
  rw [y1RigidToInv_apply, y1RigidEquivLaurentInv_uElem]
  exact laurentEvalOne_T 1

theorem y1RigidEquivLaurentInv_symm_C (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (a : Y1InvSubalgebra ℓ) :
    (y1RigidEquivLaurentInv ℓ hℓ hℓ2 h3).symm (LaurentPolynomial.C a) =
      (a : Y1RigidRing ℓ) := by
  apply (y1RigidEquivLaurentInv ℓ hℓ hℓ2 h3).injective
  rw [AlgEquiv.apply_symm_apply, y1RigidEquivLaurentInv_apply]
  exact (y1RigidToInvLaurent_invariant ℓ hℓ hℓ2 h3 a).symm

theorem y1RigidEquivLaurentInv_symm_T_one (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    (y1RigidEquivLaurentInv ℓ hℓ hℓ2 h3).symm (LaurentPolynomial.T 1) = uElem ℓ := by
  apply (y1RigidEquivLaurentInv ℓ hℓ hℓ2 h3).injective
  rw [AlgEquiv.apply_symm_apply, y1RigidEquivLaurentInv_uElem]

/-! ### The Laurent principal ideal `(T - 1)` -/

theorem laurent_T_sub_one_mem_span (A : Type*) [CommRing A] (n : ℤ) :
    (LaurentPolynomial.T n - 1 : LaurentPolynomial A) ∈
      Ideal.span {LaurentPolynomial.T 1 - 1} := by
  have hgen : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial A) ∈
      Ideal.span {LaurentPolynomial.T 1 - 1} :=
    Ideal.mem_span_singleton_self _
  rcases le_or_gt 0 n with hn | hn
  · let k := n.toNat
    have hnk : n = (k : ℤ) := (Int.toNat_of_nonneg hn).symm
    have hnat : ∀ m : ℕ, (LaurentPolynomial.T (m : ℤ) - 1 : LaurentPolynomial A) ∈
        Ideal.span {LaurentPolynomial.T 1 - 1} := by
      intro m
      induction m with
      | zero =>
          simp only [Int.natCast_zero, LaurentPolynomial.T_zero, sub_self]
          exact Ideal.zero_mem _
      | succ m ih =>
          have hstep : (LaurentPolynomial.T ((m + 1 : ℕ) : ℤ) - 1 :
                LaurentPolynomial A) =
              LaurentPolynomial.T (m : ℤ) * (LaurentPolynomial.T 1 - 1) +
                (LaurentPolynomial.T (m : ℤ) - 1) := by
            rw [mul_sub, mul_one, ← LaurentPolynomial.T_add]
            simp
          rw [hstep]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hgen) ih
    rw [hnk]
    exact hnat k
  · let k := (-n).toNat
    have hkn : n = -(k : ℤ) := by
      have h := Int.toNat_of_nonneg (by omega : 0 ≤ -n)
      omega
    have hnat : (LaurentPolynomial.T (k : ℤ) - 1 : LaurentPolynomial A) ∈
        Ideal.span {LaurentPolynomial.T 1 - 1} := by
      have hnat_all : ∀ m : ℕ, (LaurentPolynomial.T (m : ℤ) - 1 : LaurentPolynomial A) ∈
          Ideal.span {LaurentPolynomial.T 1 - 1} := by
        intro m
        induction m with
        | zero =>
            simp only [Int.natCast_zero, LaurentPolynomial.T_zero, sub_self]
            exact Ideal.zero_mem _
        | succ m ih =>
            have hstep : (LaurentPolynomial.T ((m + 1 : ℕ) : ℤ) - 1 :
                  LaurentPolynomial A) =
                LaurentPolynomial.T (m : ℤ) * (LaurentPolynomial.T 1 - 1) +
                  (LaurentPolynomial.T (m : ℤ) - 1) := by
              rw [mul_sub, mul_one, ← LaurentPolynomial.T_add]
              simp
            rw [hstep]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hgen) ih
      exact hnat_all k
    have hneg : (LaurentPolynomial.T (-(k : ℤ)) - 1 : LaurentPolynomial A) =
        (- LaurentPolynomial.T (-(k : ℤ))) *
          (LaurentPolynomial.T (k : ℤ) - 1) := by
      rw [mul_sub, mul_one, neg_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero]
      ring
    rw [hkn, hneg]
    exact Ideal.mul_mem_left _ _ hnat

/-- Expansion of a Laurent polynomial as the sum of its `C (coeff n) * T n` terms. -/
theorem laurent_sum_C_mul_T_coeff (A : Type*) [CommRing A] (g : LaurentPolynomial A) :
    g = ∑ n ∈ g.coeff.support,
      LaurentPolynomial.C (g.coeff n) * LaurentPolynomial.T n := by
  have hsingle : ∀ i : ℤ,
      (LaurentPolynomial.C (g.coeff i) * LaurentPolynomial.T i).coeff =
        Finsupp.single i (g.coeff i) := by
    intro i
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  have hcoeff_sum : (∑ i ∈ g.coeff.support,
      LaurentPolynomial.C (g.coeff i) * LaurentPolynomial.T i).coeff = g.coeff := by
    rw [AddMonoidAlgebra.coeff_sum]
    simp_rw [hsingle]
    exact Finsupp.sum_single g.coeff
  apply LaurentPolynomial.ext
  intro k
  rw [hcoeff_sum]

/-- Every Laurent polynomial differs from its value at `T = 1` by a multiple of `T - 1`. -/
theorem laurent_sub_C_evalOne_mem_span (A : Type*) [CommRing A] (g : LaurentPolynomial A) :
    g - LaurentPolynomial.C (laurentEvalOne A g) ∈
      Ideal.span {LaurentPolynomial.T 1 - 1} := by
  classical
  have hg := laurent_sum_C_mul_T_coeff A g
  have hEval : laurentEvalOne A g = ∑ n ∈ g.coeff.support, g.coeff n := by
    conv_lhs => rw [hg]
    rw [map_sum (laurentEvalOne A)]
    exact Finset.sum_congr rfl fun n _ => laurentEvalOne_C_mul_T (g.coeff n) n
  have hCsum : LaurentPolynomial.C (laurentEvalOne A g) =
      ∑ n ∈ g.coeff.support, LaurentPolynomial.C (g.coeff n) := by
    rw [hEval, map_sum (LaurentPolynomial.C : A →+* LaurentPolynomial A)]
  have hEq : g - LaurentPolynomial.C (laurentEvalOne A g) =
      ∑ n ∈ g.coeff.support, LaurentPolynomial.C (g.coeff n) *
        (LaurentPolynomial.T n - 1) := by
    calc
      g - LaurentPolynomial.C (laurentEvalOne A g)
          = g - ∑ n ∈ g.coeff.support, LaurentPolynomial.C (g.coeff n) := by rw [hCsum]
      _ = (∑ n ∈ g.coeff.support, LaurentPolynomial.C (g.coeff n) * LaurentPolynomial.T n) -
            ∑ n ∈ g.coeff.support, LaurentPolynomial.C (g.coeff n) :=
            congrArg (fun x : LaurentPolynomial A => x -
              ∑ n ∈ g.coeff.support, LaurentPolynomial.C (g.coeff n)) hg
      _ = ∑ n ∈ g.coeff.support,
            (LaurentPolynomial.C (g.coeff n) * LaurentPolynomial.T n -
              LaurentPolynomial.C (g.coeff n)) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ n ∈ g.coeff.support, LaurentPolynomial.C (g.coeff n) *
            (LaurentPolynomial.T n - 1) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [mul_sub, mul_one]
  rw [hEq]
  apply Ideal.sum_mem
  intro n _
  exact Ideal.mul_mem_left _ _ (laurent_T_sub_one_mem_span A n)

/-- Generic Laurent retraction lemma: if `e : B ≃ₐ[R] A[T;T⁻¹]` sends `u` to `T`, then every
`y : B` differs from `e.symm (C (evalOne (e y)))` by a multiple of `u - 1`.  Stated with generic
commutative rings `A` and `B` so typeclass inference never unfolds `Y1InvSubalgebra ℓ`. -/
theorem laurent_retract_sub_mem_span {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : B ≃ₐ[R] LaurentPolynomial A) (u : B)
    (hu : e u = LaurentPolynomial.T 1) (y : B) :
    y - e.symm (LaurentPolynomial.C (laurentEvalOne A (e y))) ∈
      Ideal.span {u - 1} := by
  have hmem := laurent_sub_C_evalOne_mem_span A (e y)
  rw [Ideal.mem_span_singleton'] at hmem ⊢
  rcases hmem with ⟨r, hr⟩
  refine ⟨e.symm r, ?_⟩
  have hT : e.symm (LaurentPolynomial.T 1 - 1) = u - 1 := by
    calc
      e.symm (LaurentPolynomial.T 1 - 1)
          = e.symm (LaurentPolynomial.T 1) - e.symm 1 :=
              map_sub e.symm.toAlgHom _ _
      _ = u - 1 := by rw [← hu, AlgEquiv.symm_apply_apply, map_one]
  have hmul : e.symm (r * (LaurentPolynomial.T 1 - 1)) =
      e.symm r * e.symm (LaurentPolynomial.T 1 - 1) :=
    map_mul e.symm.toAlgHom r _
  have hsub : e.symm (e y - LaurentPolynomial.C (laurentEvalOne A (e y))) =
      e.symm (e y) - e.symm (LaurentPolynomial.C (laurentEvalOne A (e y))) :=
    map_sub e.symm.toAlgHom _ _
  have happ := congrArg (fun x => e.symm x) hr
  rw [hmul, hT, hsub, AlgEquiv.symm_apply_apply] at happ
  exact happ

/-- Every element of `Y1RigidRing ℓ` equals its retraction modulo `u_ℓ - 1`. -/
theorem y1Rigid_sub_retract_mem_span (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) (y : Y1RigidRing ℓ) :
    y - (y1RigidToInv ℓ hℓ hℓ2 h3 y : Y1RigidRing ℓ) ∈
      Ideal.span {uElem ℓ - 1} := by
  have h := laurent_retract_sub_mem_span (R := baseRingZ16L ℓ)
    (A := Y1InvSubalgebra ℓ) (B := Y1RigidRing ℓ)
    (e := y1RigidEquivLaurentInv ℓ hℓ hℓ2 h3) (u := uElem ℓ)
    (hu := y1RigidEquivLaurentInv_uElem ℓ hℓ hℓ2 h3) (y := y)
  rw [y1RigidEquivLaurentInv_symm_C] at h
  exact h

/-- The canonical map `A₀ → Y1RigidRing ℓ ⧸ (u_ℓ - 1)`. -/
noncomputable def y1InvToQuotUnit (ℓ : ℕ) (_hℓ : Odd ℓ) (_hℓ2 : 2 ≤ ℓ)
    (_h3 : 3 ∣ ℓ ^ 2 - 4) :
    Y1InvSubalgebra ℓ →ₐ[baseRingZ16L ℓ]
      Y1RigidRing ℓ ⧸ Ideal.span {uElem ℓ - 1} :=
  (Ideal.Quotient.mkₐ (baseRingZ16L ℓ) (Ideal.span {uElem ℓ - 1})).comp
    (Y1InvSubalgebra ℓ).val

/-- The inverse map `Y1RigidRing ℓ ⧸ (u_ℓ - 1) →ₐ A₀` induced by `y1RigidToInv`. -/
noncomputable def y1QuotUnitToInv (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Y1RigidRing ℓ ⧸ Ideal.span {uElem ℓ - 1} →ₐ[baseRingZ16L ℓ]
      Y1InvSubalgebra ℓ :=
  Ideal.Quotient.liftₐ (Ideal.span {uElem ℓ - 1}) (y1RigidToInv ℓ hℓ hℓ2 h3) (by
    intro x hx
    rw [Ideal.mem_span_singleton'] at hx
    rcases hx with ⟨a, rfl⟩
    rw [map_mul (y1RigidToInv ℓ hℓ hℓ2 h3) a (uElem ℓ - 1)]
    have hsub : y1RigidToInv ℓ hℓ hℓ2 h3 (uElem ℓ - 1) = 0 := by
      rw [map_sub (y1RigidToInv ℓ hℓ hℓ2 h3) (uElem ℓ) 1,
        y1RigidToInv_uElem, map_one, sub_self]
    rw [hsub, mul_zero])

/-- Exact identification `A₀ ≃ₐ R_ℓ Y1RigidRing ℓ ⧸ (u_ℓ - 1)`. -/
noncomputable def y1InvEquivQuotUnit (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ2 : 2 ≤ ℓ)
    (h3 : 3 ∣ ℓ ^ 2 - 4) :
    Y1InvSubalgebra ℓ ≃ₐ[baseRingZ16L ℓ]
      Y1RigidRing ℓ ⧸ Ideal.span {uElem ℓ - 1} :=
  AlgEquiv.ofAlgHom (y1InvToQuotUnit ℓ hℓ hℓ2 h3) (y1QuotUnitToInv ℓ hℓ hℓ2 h3)
    (by
      apply Ideal.Quotient.algHom_ext (baseRingZ16L ℓ)
      apply AlgHom.ext
      intro y
      change Ideal.Quotient.mk (Ideal.span {uElem ℓ - 1})
        ((y1RigidToInv ℓ hℓ hℓ2 h3 y : Y1InvSubalgebra ℓ) : Y1RigidRing ℓ) =
        Ideal.Quotient.mk (Ideal.span {uElem ℓ - 1}) y
      rw [Ideal.Quotient.eq]
      have hmem := y1Rigid_sub_retract_mem_span ℓ hℓ hℓ2 h3 y
      have hneg : (y1RigidToInv ℓ hℓ hℓ2 h3 y : Y1RigidRing ℓ) - y =
          (-1 : Y1RigidRing ℓ) * (y - (y1RigidToInv ℓ hℓ hℓ2 h3 y : Y1RigidRing ℓ)) := by
        ring
      rw [hneg]
      exact Ideal.mul_mem_left _ _ hmem)
    (by
      apply AlgHom.ext
      intro a
      change y1RigidToInv ℓ hℓ hℓ2 h3 (a : Y1RigidRing ℓ) = a
      exact y1RigidToInv_invariant ℓ hℓ hℓ2 h3 a)

end ClassicalEllipticModular.Y1GmQuotient
