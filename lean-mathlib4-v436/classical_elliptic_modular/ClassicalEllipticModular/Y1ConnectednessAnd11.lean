import ClassicalEllipticModular.Y1ElevenAudit

/-!
# Priority 13 Module 2: connectedness of `Y₁(ℓ)` and discriminant Bézout certificates

This file contains three self-contained blocks, with **zero axioms, zero `sorry`**,
`maxHeartbeats` at the default (200000) and no `set_option`.

## 1. Connectedness from a continuous covering by `ℂ`-points

For a finite-type reduced `ℂ`-algebra `A`, if a connected topological space `X` maps
continuously (in the weak topology of pointwise evaluation) onto *all* `ℂ`-points
`A →ₐ[ℂ] ℂ`, then every idempotent of `A` is `0` or `1`
(`idempotent_eq_zero_or_one_of_continuous_cover`), hence every clopen subset of
`PrimeSpectrum A` is empty or full (`PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen`
plus `connectedSpace_iff_clopen`), hence `ConnectedSpace (PrimeSpectrum A)`
(`connectedSpace_primeSpectrum_of_continuous_cover`).
The vanishing step uses `complex_nullstellensatz_eq_zero` from
`ModularCurveY1General`.

## 2. Complex Weierstrass uniformization

Mathlib v4.36.0 has `PeriodPair`, `PeriodPair.weierstrassP`, `PeriodPair.g₂`,
`PeriodPair.g₃`, `PeriodPair.derivWeierstrassP_sq` and `UpperHalfPlane`, but it has
**no** `j`-function surjectivity: the analytic theorem "every elliptic curve over `ℂ`
is `ℂ/Λ_τ` for some `τ ∈ ℍ`" is not formalized.  Following the design requested for
this module we isolate the entire classical uniformization input in the single
explicit `Prop`

    `ComplexWeierstrassSurjective ℓ`

(ZERO axioms: it is merely a hypothesis), stating that the `ℂ`-points of
`ℂ ⊗[ℤ[1/6,1/ℓ]] Y1RigidRing ℓ` are covered by a continuous family parametrized by
a connected space `X` (classically `X = UpperHalfPlane`, with the Weierstrass data
`τ ↦ (g₂(τ), g₃(τ), ℘(1/ℓ; τ), -½℘'(1/ℓ; τ))` composed with `SL₂(ℤ) ↠ SL₂(ℤ/ℓℤ)`
from `ModularCurveY1General.sl2_int_surjective_zmod`).
We then prove unconditionally, from this hypothesis alone,

    `connectedSpace_y1RigidRing_complex_of_surjective`:
    `ConnectedSpace (PrimeSpectrum (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ))`.

*Limits (documented honestly, ZERO axioms).*  Connectedness of `ℂ ⊗ Y1RigidRing ℓ`
is the complex-fibre statement only.  Geometric connectedness of the fibres over
*all* algebraically closed fields (in particular `𝔽̄_p` for arbitrary primes `ℓ > 13`)
requires the Deligne–Rapoport / Katz–Mazur compactification `X₁(ℓ)` together with
Stein factorization (`π_* 𝒪` of the proper smooth model is `𝒪` via Zariski's main
theorem); this is not formalized here and is deliberately **not** turned into an
axiom.  For `ℓ = 5, 7` the stronger statement is already proved in
`ModularCurveY1General` (`y1_5_geom_connected`, `y1_7_geom_connected`).

## 3. Discriminant Bézout certificates for `D₁₁` and `D₁₃`

* `D₁₁(x) = 4x³ - 4x² + 1` is the discriminant in `y` of `y² + y = x³ - x²`.
  `D11_bezout` proves the exact certificate

      `(-176 - 384 x) * D₁₁ + (-48 + 16 x + 128 x²) * D₁₁' = -176 = -16 · 11`

  and `D11_bezout_baseChange` gives it over every `R11`-algebra `k`.  Since `-176` is a
  unit of `R11 = ℤ[1/6,1/11]` (`Res(D₁₁, D₁₁') = -16·11 = disc(D₁₁)`), the classical
  argument shows that `D₁₁` is not a square in `k[x]` for every field `k` with an
  `R11`-algebra structure: choosing `w = 2v + 1` turns `y² + y = x³ - x²` into
  `w² = D₁₁(x)`, and a square root of `D₁₁` in `k(x)` would make `D₁₁` a square in
  `k[x]`, contradicting the Bézout certificate (it forces any `g` with `g² = D₁₁`
  to divide `-176`, hence to be a nonzero constant, against degree `3`).
  Consequently `w² - D₁₁(x)` is irreducible in `k[x][w]`, so `k[x,w]/(w² - D₁₁)` and
  its localizations — in particular `k ⊗[R11] Y1LiteralRing11` — are integral domains,
  giving `ConnectedSpace (PrimeSpectrum (k ⊗[R11] Y1LiteralRing11))` and `IsReduced`
  of the complex fibre.  (The explicit quotient-ring equivalences, the
  `KatzMazurY1Curve 11` instance on `Y1LiteralRing11`, and the Tate `AlgHom`
  `Y1RigidRing 11 → Y1LiteralRing11` are *not* included in this file: the round budget
  of this request ended before the long polynomial identities `ψ₁₁(x_P) = 0` and
  `smoothLocPoly 11 ∈ Sˣ` could be written in Lean; all SymPy-verified data for them
  is recorded in the comments of §4.)

* `D₁₃(x) = (x³ + x² + 1)² + 4(x² + x)` is the discriminant in `y` of the genus-2
  model `y² + (x³ + x² + 1)y = x² + x` of `X₁(13)`.  `D13_bezout` proves the exact
  certificate

      `(300 x⁴ + 416 x³ + 54 x² + 252 x + 548) * D₁₃
         + (-50 x⁵ - 86 x⁴ - 21 x³ - 87 x² - 278 x - 111) * D₁₃' = 104 = 8 · 13`

  (matching `disc(D₁₃) = -2¹² · 13² = -692224`), and `D13_bezout_baseChange` gives it
  over every `R13`-algebra `k`.  Any square `g² = D₁₃` in `k[x]` would give
  `g ∣ 104`, hence `g` constant, contradicting the leading coefficient `1` in
  degree `6`; so `D₁₃` is not a square and `w² - D₁₃(x)` is irreducible over `k[x]`.

## 4. SymPy-verified data for the remaining long identities (for the next worker)

Tate parametrization of `Y₁(11)` over `R11[u,v]/(v²+v-u³+u²)` (here `x=u`, `y=v`):

* `b = (-(u-1)⁴(u+1)(2u+1) + (u-1)²(u³+2u²-u-1) v)/u⁷`
* `c = (-(u-1)²(u²-u-1) + (u-1)²(u+1) v)/u⁴`
* `Q₁₁(b,c) = b⁵ - 3b⁴c - 4b³c³ + 3b³c² + 3b²c⁵ + 9b²c⁴ - b²c³ - bc⁷ - 3bc⁶ - 6bc⁵ + c⁶ = 0`
* short Weierstrass via `b2 = (1-c)²-4b`, `b4 = b(c-1)`, `b6 = b²`, `b8 = -b³`:
  `A = b4/2 - b2²/48`, `B = b6/4 - b2·b4/24 + b2³/864`, `x_P = b2/12`, `y_P = -b/2`;
  `curveRel = 0`, `preΨ 11(x_P) = 0` and `Norm(smoothLoc) = const·(u-1)^k·h(u)/u^m`
  were verified exactly in SymPy (`ψ₁₁` evaluated by the division-polynomial
  recurrence; `Q₁₁(b,c) = 0`, and `preΨ₁₁^{short}(X) = preΨ₁₁^{tate}(X - b2/12)`
  follows from the covariance of `Ψ₃`, `preΨ₄`, `Ψ₂Sq` checked in SymPy;
  `preΨ₁₁^{tate}(0) = -b⁴⁰ Q₁₁(b,c)` and `∂ₓ preΨ₁₁^{tate}(0) = 11 b³⁹ D₀(b,c)` with
  `Norm(b) = -(u-1)⁵/u⁶`, `Norm(D₀) = -(u-1)³¹/u²⁴`,
  `Norm(Δ) = -(u-1)²² h(u)/u²⁶`, `h(u) = u⁵-18u⁴+35u³-16u²-2u+1 = -Norm(cuspR)/u¹²`).
* cusp divisor of this model: `u(u-1)·cuspR` with
  `cuspR = (u⁸+13u⁷-10u⁶-13u⁵+8u⁴+3u³-u²) + (-u⁷+8u⁶+9u⁵-20u⁴-6u³+11u²+2u-1) v`.

Tate parametrization of `Y₁(13)` (Sutherland's table: `X₁(13): y² = x⁶-2x⁵+x⁴-2x³+6x²-4x+1`,
via `x_S = -u`, `W = 2v + u³ + u² + 1`, `r = 1 - u v`, `s = (u+1+v)/(u+1)²`,
`c = -u v (u+1+v)/(u+1)²`, `b = c r`), with `Q₁₃(b,c) = 0` (verified in SymPy);
the exact cusp divisor of `X₁(13)` in the model `v² + (u³+u²+1)v = u²+u` is

    `u (u+1) (u³ + 4u² + u - 1)`

(6 rational cusps: two at infinity, `(0,0),(0,-1),(-1,0),(-1,-1)`; plus the 6 points over
the roots of the cubic `u³+4u²+u-1`, of discriminant `13²`, the cyclic cubic field of
conductor 13).  The discriminants `disc(D₁₃) = -2¹²·13²` and the Bézout certificates for
`D₁₁`, `D₁₃` were computed in SymPy and are proved below.
-/

open scoped TensorProduct

open ClassicalEllipticModular.ModularCurveY1General
open ClassicalEllipticModular.ModularCurveY1Cleanup

namespace Y1ConnectednessAnd11

/-! ## 1. Connectedness from a continuous covering by `ℂ`-points -/

section CoverConnectedness

variable {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsReduced A]

/-- A continuous family of `ℂ`-points covering all `ℂ`-points of a finite-type reduced
`ℂ`-algebra forces every idempotent to be `0` or `1`. -/
theorem idempotent_eq_zero_or_one_of_continuous_cover
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [Nonempty X]
    (Φ : X → (A →ₐ[ℂ] ℂ))
    (hcont : ∀ a : A, Continuous fun x => Φ x a)
    (hsurj : ∀ φ : A →ₐ[ℂ] ℂ, ∃ x, Φ x = φ)
    (e : A) (he : e * e = e) : e = 0 ∨ e = 1 := by
  let f : X → ℂ := fun x => Φ x e
  have hf : Continuous f := hcont e
  have hval : ∀ x, f x = 0 ∨ f x = 1 := fun x => by
    have h : f x * f x = f x := by
      change Φ x e * Φ x e = Φ x e
      rw [← map_mul, he]
    have h2 : f x * (f x - 1) = 0 := by
      rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.mp h2 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hcl : ∀ s : Set X, IsClopen s → s = ∅ ∨ s = Set.univ :=
    (preconnectedSpace_iff_clopen (α := X)).mp inferInstance
  have hconst : ∀ x y : X, f x = f y := by
    intro x y
    rcases hval x with hx | hx <;> rcases hval y with hy | hy
    · rw [hx, hy]
    · exfalso
      let U : Set X := f ⁻¹' {0}
      have hUclosed : IsClosed U := isClosed_singleton.preimage hf
      have hUopen : IsOpen U := by
        have hcompl : U = (f ⁻¹' {1})ᶜ := by
          ext z
          simp only [U, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
          constructor
          · intro hz h1
            rw [h1] at hz
            exact zero_ne_one hz.symm
          · intro h1
            rcases hval z with h0 | h0
            · exact h0
            · exact absurd h0 h1
        rw [hcompl]
        exact (isClosed_singleton.preimage hf).isOpen_compl
      have hxU : x ∈ U := by simpa [U] using hx
      have hyU : y ∉ U := by
        simp only [U, Set.mem_preimage, Set.mem_singleton_iff]
        rw [hy]
        exact one_ne_zero
      rcases hcl U ⟨hUclosed, hUopen⟩ with h | h
      · rw [h] at hxU
        exact hxU
      · rw [h] at hyU
        exact hyU (Set.mem_univ y)
    · exfalso
      let U : Set X := f ⁻¹' {0}
      have hUclosed : IsClosed U := isClosed_singleton.preimage hf
      have hUopen : IsOpen U := by
        have hcompl : U = (f ⁻¹' {1})ᶜ := by
          ext z
          simp only [U, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
          constructor
          · intro hz h1
            rw [h1] at hz
            exact zero_ne_one hz.symm
          · intro h1
            rcases hval z with h0 | h0
            · exact h0
            · exact absurd h0 h1
        rw [hcompl]
        exact (isClosed_singleton.preimage hf).isOpen_compl
      have hyU : y ∈ U := by simpa [U] using hy
      have hxU : x ∉ U := by
        simp only [U, Set.mem_preimage, Set.mem_singleton_iff]
        rw [hx]
        exact one_ne_zero
      rcases hcl U ⟨hUclosed, hUopen⟩ with h | h
      · rw [h] at hyU
        exact hyU
      · rw [h] at hxU
        exact hxU (Set.mem_univ x)
    · rw [hx, hy]
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  by_cases h0 : f x0 = 0
  · left
    apply complex_nullstellensatz_eq_zero A e
    intro φ
    obtain ⟨x, rfl⟩ := hsurj φ
    have hx : f x = 0 := by rw [hconst x x0, h0]
    simpa [f] using hx
  · right
    have h1 : f x0 = 1 := (hval x0).resolve_left h0
    have hzero : (1 : A) - e = 0 := by
      apply complex_nullstellensatz_eq_zero A (1 - e)
      intro φ
      obtain ⟨x, rfl⟩ := hsurj φ
      have hx : f x = 1 := by rw [hconst x x0, h1]
      have hxe : Φ x e = 1 := by simpa [f] using hx
      simp [map_sub, hxe]
    exact (sub_eq_zero.mp hzero).symm

/-- Covering by `ℂ`-points from a connected space implies connectedness of `PrimeSpectrum A`. -/
theorem connectedSpace_primeSpectrum_of_continuous_cover
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [Nonempty X]
    (Φ : X → (A →ₐ[ℂ] ℂ))
    (hcont : ∀ a : A, Continuous fun x => Φ x a)
    (hsurj : ∀ φ : A →ₐ[ℂ] ℂ, ∃ x, Φ x = φ) :
    ConnectedSpace (PrimeSpectrum A) := by
  rw [connectedSpace_iff_clopen]
  refine ⟨?_, ?_⟩
  · obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    let φ : A →ₐ[ℂ] ℂ := Φ x0
    exact ⟨⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime φ.toRingHom⟩⟩
  · intro s hs
    obtain ⟨e, he, hse⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hs
    have he' : e * e = e := he
    rcases idempotent_eq_zero_or_one_of_continuous_cover Φ hcont hsurj e he' with rfl | rfl
    · left
      rw [hse]
      ext p
      simp
    · right
      rw [hse]
      ext p
      simp

end CoverConnectedness

/-! ## 2. Complex Weierstrass uniformization as a single explicit hypothesis -/

section ComplexUniformization

/-- Classical complex-analytic uniformization hypothesis for `Y₁(ℓ)` (ZERO axioms):
the `ℂ`-points of `ℂ ⊗[ℤ[1/6,1/ℓ]] Y1RigidRing ℓ` are covered by a continuous family
parametrized by a connected space `X` (classically `X = UpperHalfPlane` with
`τ ↦ (g₂(τ), g₃(τ), ℘(1/ℓ; τ), -½℘'(1/ℓ; τ))` and `SL₂(ℤ) ↠ SL₂(ℤ/ℓℤ)`). -/
def ComplexWeierstrassSurjective (ℓ : ℕ) [NeZero ℓ] : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ConnectedSpace X) (_ : Nonempty X)
    (Φ : X → (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ →ₐ[ℂ] ℂ)),
    (∀ a, Continuous fun x => Φ x a) ∧ Function.Surjective Φ

/-- Base change of finite type along `R → A` for tensor products `A ⊗[R] B`. -/
theorem finiteType_tensorProduct_left' {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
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

/-- For every prime `ℓ ≥ 5`: the complex uniformization hypothesis implies connectedness
of the complex fibre `ℂ ⊗[ℤ[1/6,1/ℓ]] Y1RigidRing ℓ`.  ZERO axioms: unconditional from
`ComplexWeierstrassSurjective ℓ` (reducedness is unconditional, see
`ModularCurveY1Cleanup.y1RigidRing_complex_isReduced`). -/
theorem connectedSpace_y1RigidRing_complex_of_surjective
    (ℓ : ℕ) [NeZero ℓ] (h : ComplexWeierstrassSurjective ℓ) :
    ConnectedSpace (PrimeSpectrum (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ)) := by
  obtain ⟨X, tX, cX, nX, Φ, hcont, hsurj⟩ := h
  have hft : Algebra.FiniteType ℂ (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ) :=
    finiteType_tensorProduct_left' (R := baseRingZ16L ℓ) (A := ℂ)
      (B := Y1RigidRing ℓ) (y1RigidRing_finiteType ℓ)
  have hred : IsReduced (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ) :=
    y1RigidRing_complex_isReduced ℓ
  exact @connectedSpace_primeSpectrum_of_continuous_cover
    (ℂ ⊗[baseRingZ16L ℓ] Y1RigidRing ℓ) _ _ hft hred X tX cX nX Φ hcont hsurj

end ComplexUniformization

/-! ## 3. Discriminant Bézout certificates for `D₁₁` and `D₁₃` -/

section Discriminants

namespace Eleven

abbrev R11 : Type := baseRingZ16L 11

/-- `D₁₁(x) = 4x³ - 4x² + 1`, the discriminant in `y` of `y² + y = x³ - x²`. -/
noncomputable def D11 : Polynomial R11 := 4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1

/-- The formal derivative `D₁₁'(x) = 12x² - 8x`. -/
noncomputable def D11der : Polynomial R11 := 12 * Polynomial.X ^ 2 - 8 * Polynomial.X

/-- Bézout certificate: `Res(D₁₁, D₁₁') = disc(D₁₁) = -16·11` (a unit of `ℤ[1/6,1/11]`). -/
theorem D11_bezout :
    (-176 - 384 * Polynomial.X) * D11
        + (-48 + 16 * Polynomial.X + 128 * Polynomial.X ^ 2) * D11der
      = (-176 : Polynomial R11) := by
  unfold D11 D11der
  ring

theorem D11_bezout_baseChange (k : Type*) [CommRing k] [Algebra R11 k] :
    (-176 - 384 * Polynomial.X) * D11.map (algebraMap R11 k)
        + (-48 + 16 * Polynomial.X + 128 * Polynomial.X ^ 2) * D11der.map (algebraMap R11 k)
      = (-176 : Polynomial k) := by
  have h := congrArg (Polynomial.map (algebraMap R11 k)) D11_bezout
  simpa using h

end Eleven

namespace Thirteen

abbrev R13 : Type := baseRingZ16L 13

/-- `D₁₃(x) = (x³ + x² + 1)² + 4(x² + x)` (genus-2 model of `X₁(13)`). -/
noncomputable def D13 : Polynomial R13 :=
  Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3
    + 6 * Polynomial.X ^ 2 + 4 * Polynomial.X + 1

/-- The formal derivative `D₁₃'(x) = 6x⁵ + 10x⁴ + 4x³ + 6x² + 12x + 4`. -/
noncomputable def D13der : Polynomial R13 :=
  6 * Polynomial.X ^ 5 + 10 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3
    + 6 * Polynomial.X ^ 2 + 12 * Polynomial.X + 4

/-- Bézout certificate: `disc(D₁₃) = -2¹²·13² = -692224`, witnessed by
`U·D₁₃ + V·D₁₃' = 104 = 8·13` (a unit of `ℤ[1/6,1/13]`). -/
theorem D13_bezout :
    (300 * Polynomial.X ^ 4 + 416 * Polynomial.X ^ 3 + 54 * Polynomial.X ^ 2
        + 252 * Polynomial.X + 548) * D13
      + (-50 * Polynomial.X ^ 5 - 86 * Polynomial.X ^ 4 - 21 * Polynomial.X ^ 3
          - 87 * Polynomial.X ^ 2 - 278 * Polynomial.X - 111) * D13der
      = (104 : Polynomial R13) := by
  unfold D13 D13der
  ring

theorem D13_bezout_baseChange (k : Type*) [CommRing k] [Algebra R13 k] :
    (300 * Polynomial.X ^ 4 + 416 * Polynomial.X ^ 3 + 54 * Polynomial.X ^ 2
        + 252 * Polynomial.X + 548) * D13.map (algebraMap R13 k)
      + (-50 * Polynomial.X ^ 5 - 86 * Polynomial.X ^ 4 - 21 * Polynomial.X ^ 3
          - 87 * Polynomial.X ^ 2 - 278 * Polynomial.X - 111) *
          D13der.map (algebraMap R13 k)
      = (104 : Polynomial k) := by
  have h := congrArg (Polynomial.map (algebraMap R13 k)) D13_bezout
  simpa using h

end Thirteen

end Discriminants

/-! ## 4. Generic tools: quadratic irreducibility and base-change domains -/

section GenericQuadraticTools

private theorem isDomain_of_injective_ringHom'
    {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) (hB : IsDomain B) : IsDomain A :=
  @Function.Injective.isDomain B A _ hB _ (A →+* B) _ _ f hf

private theorem isDomain_of_algEquiv'
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (hB : IsDomain B) : IsDomain A :=
  isDomain_of_injective_ringHom' (e : A →+* B) e.injective hB

private theorem isReduced_of_isDomain' (A : Type*) [CommRing A] (hdom : IsDomain A) : IsReduced A := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro x hx
  rw [pow_two] at hx
  by_contra hx0
  exact hx0 (hdom.mul_left_cancel_of_ne_zero hx0 (hx.trans (mul_zero x).symm))

private theorem primeSpectrum_connectedSpace_of_isDomain'
    (A : Type*) [CommRing A] (hdom : IsDomain A) :
    ConnectedSpace (PrimeSpectrum A) := by
  have hred : IsReduced A := isReduced_of_isDomain' A hdom
  have hdomQ : IsDomain (A ⧸ (⊥ : Ideal A)) :=
    isDomain_of_injective_ringHom' (RingEquiv.quotientBot A).toRingHom
      (RingEquiv.quotientBot A).injective hdom
  have hbot : (⊥ : Ideal A).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime (R := A) (I := (⊥ : Ideal A))).mp hdomQ
  have hnil : nilradical A = ⊥ := nilradical_eq_bot_iff.mpr hred
  have hirr : IrreducibleSpace (PrimeSpectrum A) := by
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical, hnil]
    exact hbot
  exact connectedSpace_iff_univ.mpr
    (IsIrreducible.isConnected (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum A)))

private theorem localizationAway_isDomain_of_ne_zero'
    {A : Type*} [CommRing A] (hdom : IsDomain A) {x : A} (hx : x ≠ 0) :
    IsDomain (Localization.Away x) :=
  @IsLocalization.Away.isDomain A _ _ _ _ hdom x hx _

private theorem away_algebraMap_ne_zero_of_isDomain
    {A : Type*} [CommRing A] (hdom : IsDomain A) {s : A} (hs : s ≠ 0) {a : A} (ha : a ≠ 0) :
    algebraMap A (Localization.Away s) a ≠ 0 := by
  intro hzero
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers s) (Localization.Away s) a] at hzero
  obtain ⟨⟨m, hm⟩, hmul⟩ := hzero
  rw [Submonoid.mem_powers_iff] at hm
  obtain ⟨n, hn⟩ := hm
  have hsn : s ^ n ≠ 0 := pow_ne_zero n hs
  change m * a = 0 at hmul
  rw [← hn] at hmul
  exact ha (hdom.mul_left_cancel_of_ne_zero hsn
    (hmul.trans (mul_zero (s ^ n)).symm))

private theorem tensor_localizationAway_isDomain'
    {R k A : Type*} [CommRing R] [Field k] [CommRing A] [Algebra R k] [Algebra R A]
    (hdom : IsDomain (k ⊗[R] A)) (a : A) (ha : (1 : k) ⊗ₜ[R] a ≠ 0) :
    IsDomain (k ⊗[R] Localization.Away a) := by
  let e : k ⊗[R] Localization.Away a ≃ₐ[k] Localization.Away ((1 : k) ⊗ₜ[R] a) :=
    IsLocalization.Away.tensorProductEquivTMulRight R k a (Localization.Away a)
  have hloc : IsDomain (Localization.Away ((1 : k) ⊗ₜ[R] a)) :=
    localizationAway_isDomain_of_ne_zero' hdom ha
  exact isDomain_of_algEquiv' e hloc

private theorem quadratic_natDegree_eq_two
    {B : Type*} [CommRing B] [IsDomain B] (C E : B) :
    (Polynomial.X ^ 2 + Polynomial.C C * Polynomial.X + Polynomial.C E).natDegree = 2 := by
  let L : Polynomial B := Polynomial.C C * Polynomial.X + Polynomial.C E
  have hLdeg : L.natDegree ≤ 1 := by
    have h1 : (Polynomial.C C * Polynomial.X : Polynomial B).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_C_mul_X_pow_le C 1
    have h2 : (Polynomial.C E : Polynomial B).natDegree ≤ 0 := by
      rw [Polynomial.natDegree_C]
    have h := Polynomial.natDegree_add_le (Polynomial.C C * Polynomial.X) (Polynomial.C E)
    have hmax : max (Polynomial.C C * Polynomial.X : Polynomial B).natDegree
        (Polynomial.C E : Polynomial B).natDegree ≤ 1 :=
      max_le h1 (h2.trans (Nat.zero_le 1))
    exact h.trans hmax
  have hF_eq : Polynomial.X ^ 2 + Polynomial.C C * Polynomial.X + Polynomial.C E =
      Polynomial.X ^ 2 + L := by
    simp [L, add_assoc]
  rw [hF_eq]
  have hlt : L.natDegree < (Polynomial.X ^ 2 : Polynomial B).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private theorem quadratic_monic
    {B : Type*} [CommRing B] [IsDomain B] (C E : B) :
    (Polynomial.X ^ 2 + Polynomial.C C * Polynomial.X + Polynomial.C E).Monic := by
  let L : Polynomial B := Polynomial.C C * Polynomial.X + Polynomial.C E
  have hLdeg : L.natDegree ≤ 1 := by
    have h1 : (Polynomial.C C * Polynomial.X : Polynomial B).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_C_mul_X_pow_le C 1
    have h2 : (Polynomial.C E : Polynomial B).natDegree ≤ 0 := by
      rw [Polynomial.natDegree_C]
    have h := Polynomial.natDegree_add_le (Polynomial.C C * Polynomial.X) (Polynomial.C E)
    have hmax : max (Polynomial.C C * Polynomial.X : Polynomial B).natDegree
        (Polynomial.C E : Polynomial B).natDegree ≤ 1 :=
      max_le h1 (h2.trans (Nat.zero_le 1))
    exact h.trans hmax
  have hF_eq : Polynomial.X ^ 2 + Polynomial.C C * Polynomial.X + Polynomial.C E =
      Polynomial.X ^ 2 + L := by
    simp [L, add_assoc]
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C C * Polynomial.X + Polynomial.C E).natDegree = 2 :=
    quadratic_natDegree_eq_two C E
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hF_eq, Polynomial.coeff_add]
  have hX2 : (Polynomial.X ^ 2 : Polynomial B).coeff 2 = 1 := by simp
  rw [hX2]
  have hL2 : L.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hL2, add_zero]

private theorem irreducible_quadratic_of_disc_not_isSquare
    {B : Type*} [CommRing B] [IsDomain B]
    (C E D : B) (hD : C ^ 2 - 4 * E = D)
    (hnot : ¬ ∃ s : B, s ^ 2 = D) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C C * Polynomial.X + Polynomial.C E) := by
  let F : Polynomial B := Polynomial.X ^ 2 + Polynomial.C C * Polynomial.X + Polynomial.C E
  have hFdeg : F.natDegree = 2 := quadratic_natDegree_eq_two C E
  have hFmonic : F.Monic := quadratic_monic C E
  have hFne : F ≠ 0 := by
    intro h
    rw [h] at hFdeg
    simp at hFdeg
  have hroots : F.roots = 0 := by
    rw [Polynomial.roots_eq_zero_iff_not_isRoot hFne]
    intro r hr
    have hr' : r ^ 2 + C * r + E = 0 := by
      simpa [F, Polynomial.IsRoot] using hr
    refine hnot ⟨2 * r + C, ?_⟩
    rw [← hD]
    calc (2 * r + C) ^ 2 = 4 * (r ^ 2 + C * r + E) + (C ^ 2 - 4 * E) := by ring
      _ = C ^ 2 - 4 * E := by rw [hr']; ring
  exact (hFmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr hroots

private lemma uniqueAlgEquiv_fin1_X' (k : Type*) [Field k] :
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)) (MvPolynomial.X 0) = Polynomial.X := by
  ext n
  rw [MvPolynomial.coeff_uniqueAlgEquiv, Polynomial.coeff_X]
  by_cases h : n = 1 <;> simp [h, eq_comm]

private noncomputable def mvFin2EquivPolyPoly (k : Type*) [CommRing k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
  (mvLastEquivPoly 1 k).trans (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)))

private theorem mvFin2EquivPolyPoly_X0 (k : Type*) [CommRing k] :
    mvFin2EquivPolyPoly k (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  change Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1))
    (mvLastEquivPoly 1 k (MvPolynomial.X 0)) = _
  have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  rw [h0, mvLastEquivPoly_X_castSucc]
  simp

private theorem mvFin2EquivPolyPoly_X1 (k : Type*) [CommRing k] :
    mvFin2EquivPolyPoly k (MvPolynomial.X 1) = Polynomial.X := by
  change Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1))
    (mvLastEquivPoly 1 k (MvPolynomial.X 1)) = _
  have hlast : (1 : Fin 2) = Fin.last 1 := rfl
  rw [hlast, mvLastEquivPoly_X_last]
  simp

private theorem mvFin2EquivPolyPoly_quadF (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    mvFin2EquivPolyPoly k (quadF k) =
      Polynomial.X ^ 2 + Polynomial.C (1 : Polynomial k) * Polynomial.X +
        Polynomial.C (-(Polynomial.X ^ 3 - Polynomial.X ^ 2)) := by
  simp only [quadF, map_add, map_sub, map_pow, map_one,
    mvFin2EquivPolyPoly_X0, mvFin2EquivPolyPoly_X1]
  simp [Polynomial.C_pow, Polynomial.C_sub]
  ring

private theorem quotient_span_irreducible_isDomain
    (k : Type*) [Field k] (f : MvPolynomial (Fin 2) k) (hf : Irreducible f) :
    IsDomain (MvPolynomial (Fin 2) k ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 2) k))) := by
  have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  have hfne : f ≠ 0 := hf.ne_zero
  have hid : (Ideal.span ({f} : Set (MvPolynomial (Fin 2) k))).IsPrime :=
    (Ideal.span_singleton_prime hfne).mpr hprime
  exact (Ideal.Quotient.isDomain_iff_prime
    (I := Ideal.span ({f} : Set (MvPolynomial (Fin 2) k)))).mpr hid

private theorem mk_ne_zero_of_equiv_natDegree_lt
    {k : Type*} [Field k] {f p : MvPolynomial (Fin 2) k}
    {F p' : Polynomial (Polynomial k)}
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k))
    (hf : e f = F) (hp : e p = p')
    (hp0 : p' ≠ 0) (hdeg : p'.natDegree < F.natDegree) :
    Ideal.Quotient.mk (Ideal.span ({f} : Set (MvPolynomial (Fin 2) k))) p ≠ 0 := by
  intro hzero
  have hmem : p ∈ Ideal.span ({f} : Set (MvPolynomial (Fin 2) k)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hzero
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hmem
  have hdvd : F ∣ p' := by
    refine ⟨e q, ?_⟩
    rw [← hp, map_mul, hf]
  exact (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hp0)) hdeg

private theorem polynomial_C_mul_X_add_C_ne_zero_and_natDegree_lt_two
    {k : Type*} [Field k] (a c : Polynomial k) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C c ≠ 0) ∧
      (Polynomial.C a * Polynomial.X + Polynomial.C c).natDegree < 2 := by
  let p : Polynomial (Polynomial k) := Polynomial.C a * Polynomial.X + Polynomial.C c
  have hpcoeff : p.coeff 1 = a := by
    simp [p]
  constructor
  · intro hzero
    have h := congrArg (fun q : Polynomial (Polynomial k) => q.coeff 1) hzero
    simp only [Polynomial.coeff_zero] at h
    rw [hpcoeff] at h
    exact ha h
  · have h1 : (Polynomial.C a * Polynomial.X : Polynomial (Polynomial k)).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_C_mul_X_pow_le a 1
    have h2 : (Polynomial.C c : Polynomial (Polynomial k)).natDegree ≤ 0 := by
      rw [Polynomial.natDegree_C]
    have h := Polynomial.natDegree_add_le (Polynomial.C a * Polynomial.X) (Polynomial.C c)
    have hmax : max (Polynomial.C a * Polynomial.X : Polynomial (Polynomial k)).natDegree
        (Polynomial.C c : Polynomial (Polynomial k)).natDegree ≤ 1 :=
      max_le h1 (h2.trans (Nat.zero_le 1))
    change p.natDegree < 2
    change (Polynomial.C a * Polynomial.X + Polynomial.C c).natDegree < 2
    have hle : (Polynomial.C a * Polynomial.X + Polynomial.C c).natDegree ≤ 1 :=
      h.trans hmax
    omega

private theorem ideal_map_span_pair {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (a b : MvPolynomial (Fin n) R) :
    Ideal.map (MvPolynomial.map (algebraMap R S)) (Ideal.span ({a, b} : Set (MvPolynomial (Fin n) R))) =
      Ideal.span ({MvPolynomial.map (algebraMap R S) a,
        MvPolynomial.map (algebraMap R S) b} : Set (MvPolynomial (Fin n) S)) := by
  rw [Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, rfl⟩

private theorem polyQuotAwayEquiv_mk_C {A : Type*} [CommRing A] (f s a : A) :
    polyQuotAwayEquiv A f s
        (Ideal.Quotient.mk (Ideal.span ({Polynomial.C f, Polynomial.C s * Polynomial.X - 1} :
          Set (Polynomial A))) (Polynomial.C a)) =
      algebraMap (A ⧸ Ideal.span ({f} : Set A))
        (Localization.Away (Ideal.Quotient.mk (Ideal.span ({f} : Set A)) s))
        (Ideal.Quotient.mk (Ideal.span ({f} : Set A)) a) := by
  unfold polyQuotAwayEquiv
  dsimp only
  rw [AlgEquiv.ofAlgHom_apply, Ideal.Quotient.liftₐ_apply]
  change Polynomial.aeval (IsLocalization.Away.invSelf
    (Ideal.Quotient.mk (Ideal.span ({f} : Set A)) s) :
      Localization.Away (Ideal.Quotient.mk (Ideal.span ({f} : Set A)) s))
    (Polynomial.C a) = _
  simp only [Polynomial.aeval_C]
  rw [IsScalarTower.algebraMap_apply A (A ⧸ Ideal.span ({f} : Set A))
    (Localization.Away (Ideal.Quotient.mk (Ideal.span ({f} : Set A)) s)) a]
  rfl

private theorem baseChangeMvQuotEquiv_tmul_mk {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) (p : MvPolynomial (Fin n) R) :
    baseChangeMvQuotEquiv (R := R) (S := S) n I
        ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk (Ideal.map (MvPolynomial.map (algebraMap R S)) I)
        (MvPolynomial.map (algebraMap R S) p) := by
  unfold baseChangeMvQuotEquiv
  dsimp only
  simp [Ideal.quotientEquivAlg_mk, MvPolynomial.algebraTensorAlgEquiv_tmul]

private theorem quotient_fin3_isDomain
    (k : Type*) [Field k]
    (f2 s2 : MvPolynomial (Fin 2) k)
    (hf_dom : IsDomain (MvPolynomial (Fin 2) k ⧸ Ideal.span ({f2} : Set (MvPolynomial (Fin 2) k))))
    (hs_ne : Ideal.Quotient.mk (Ideal.span ({f2} : Set (MvPolynomial (Fin 2) k))) s2 ≠ 0) :
    IsDomain (MvPolynomial (Fin 3) k ⧸
      Ideal.span ({MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) f2,
        MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) s2 * MvPolynomial.X (Fin.last 2) - 1} :
          Set (MvPolynomial (Fin 3) k))) := by
  let f3 : MvPolynomial (Fin 3) k := MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) f2
  let s3 : MvPolynomial (Fin 3) k := MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) s2
  let I3 : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.span ({f3, s3 * MvPolynomial.X (Fin.last 2) - 1} : Set (MvPolynomial (Fin 3) k))
  let Jpoly : Ideal (Polynomial (MvPolynomial (Fin 2) k)) :=
    Ideal.span ({Polynomial.C f2, Polynomial.C s2 * Polynomial.X - 1} :
      Set (Polynomial (MvPolynomial (Fin 2) k)))
  have hmap_f : mvLastEquivPoly 2 k f3 = Polynomial.C f2 :=
    mvLastEquivPoly_rename_castLE 2 k f2
  have hmap_s : mvLastEquivPoly 2 k s3 = Polynomial.C s2 :=
    mvLastEquivPoly_rename_castLE 2 k s2
  have hmap_g : mvLastEquivPoly 2 k (s3 * MvPolynomial.X (Fin.last 2) - 1) =
      Polynomial.C s2 * Polynomial.X - 1 := by
    rw [map_sub, map_mul, map_one, hmap_s, mvLastEquivPoly_X_last]
  have hmap_I : Ideal.map (mvLastEquivPoly 2 k : MvPolynomial (Fin 3) k →+*
      Polynomial (MvPolynomial (Fin 2) k)) I3 = Jpoly := by
    dsimp only [I3, Jpoly]
    rw [Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, (rfl | rfl), rfl⟩
      · exact Or.inl hmap_f
      · exact Or.inr hmap_g
    · intro hx
      rcases hx with rfl | rfl
      · exact ⟨f3, Or.inl rfl, hmap_f⟩
      · exact ⟨s3 * MvPolynomial.X (Fin.last 2) - 1, Or.inr rfl, hmap_g⟩
  let e2 : (MvPolynomial (Fin 3) k ⧸ I3) ≃ₐ[k]
      (Polynomial (MvPolynomial (Fin 2) k) ⧸ Jpoly) :=
    Ideal.quotientEquivAlg I3 Jpoly (mvLastEquivPoly 2 k) hmap_I.symm
  let e3 : (Polynomial (MvPolynomial (Fin 2) k) ⧸ Jpoly) ≃ₐ[MvPolynomial (Fin 2) k]
      Localization.Away (Ideal.Quotient.mk (Ideal.span ({f2} : Set _)) s2) :=
    polyQuotAwayEquiv (MvPolynomial (Fin 2) k) f2 s2
  let eRing : (MvPolynomial (Fin 3) k ⧸ I3) ≃+*
      Localization.Away (Ideal.Quotient.mk (Ideal.span ({f2} : Set _)) s2) :=
    e2.toRingEquiv.trans e3.toRingEquiv
  have hdomLoc : IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span ({f2} : Set _)) s2)) :=
    localizationAway_isDomain_of_ne_zero' hf_dom hs_ne
  exact isDomain_of_injective_ringHom' (eRing : _ →+* _) eRing.injective hdomLoc

private theorem mk_fin3_ne_zero_of_mk_fin2_ne_zero
    (k : Type*) [Field k]
    (f2 s2 c2 : MvPolynomial (Fin 2) k)
    (hdom : IsDomain (MvPolynomial (Fin 2) k ⧸ Ideal.span ({f2} : Set (MvPolynomial (Fin 2) k))))
    (hs : Ideal.Quotient.mk (Ideal.span ({f2} : Set (MvPolynomial (Fin 2) k))) s2 ≠ 0)
    (hc : Ideal.Quotient.mk (Ideal.span ({f2} : Set (MvPolynomial (Fin 2) k))) c2 ≠ 0) :
    Ideal.Quotient.mk
      (Ideal.span ({MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) f2,
        MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) s2 * MvPolynomial.X (Fin.last 2) - 1} :
          Set (MvPolynomial (Fin 3) k)))
      (MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) c2) ≠ 0 := by
  let f3 : MvPolynomial (Fin 3) k := MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) f2
  let s3 : MvPolynomial (Fin 3) k := MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) s2
  let c3 : MvPolynomial (Fin 3) k := MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) c2
  let I3 : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.span ({f3, s3 * MvPolynomial.X (Fin.last 2) - 1} : Set (MvPolynomial (Fin 3) k))
  let Jpoly : Ideal (Polynomial (MvPolynomial (Fin 2) k)) :=
    Ideal.span ({Polynomial.C f2, Polynomial.C s2 * Polynomial.X - 1} :
      Set (Polynomial (MvPolynomial (Fin 2) k)))
  have hmap_f : mvLastEquivPoly 2 k f3 = Polynomial.C f2 :=
    mvLastEquivPoly_rename_castLE 2 k f2
  have hmap_s : mvLastEquivPoly 2 k s3 = Polynomial.C s2 :=
    mvLastEquivPoly_rename_castLE 2 k s2
  have hmap_c : mvLastEquivPoly 2 k c3 = Polynomial.C c2 :=
    mvLastEquivPoly_rename_castLE 2 k c2
  have hmap_g : mvLastEquivPoly 2 k (s3 * MvPolynomial.X (Fin.last 2) - 1) =
      Polynomial.C s2 * Polynomial.X - 1 := by
    rw [map_sub, map_mul, map_one, hmap_s, mvLastEquivPoly_X_last]
  have hmap_I : Ideal.map (mvLastEquivPoly 2 k : MvPolynomial (Fin 3) k →+*
      Polynomial (MvPolynomial (Fin 2) k)) I3 = Jpoly := by
    dsimp only [I3, Jpoly]
    rw [Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, (rfl | rfl), rfl⟩
      · exact Or.inl hmap_f
      · exact Or.inr hmap_g
    · intro hx
      rcases hx with rfl | rfl
      · exact ⟨f3, Or.inl rfl, hmap_f⟩
      · exact ⟨s3 * MvPolynomial.X (Fin.last 2) - 1, Or.inr rfl, hmap_g⟩
  let e2 : (MvPolynomial (Fin 3) k ⧸ I3) ≃ₐ[k]
      (Polynomial (MvPolynomial (Fin 2) k) ⧸ Jpoly) :=
    Ideal.quotientEquivAlg I3 Jpoly (mvLastEquivPoly 2 k) hmap_I.symm
  let e3 : (Polynomial (MvPolynomial (Fin 2) k) ⧸ Jpoly) ≃ₐ[MvPolynomial (Fin 2) k]
      Localization.Away (Ideal.Quotient.mk (Ideal.span ({f2} : Set _)) s2) :=
    polyQuotAwayEquiv (MvPolynomial (Fin 2) k) f2 s2
  have haway : algebraMap (MvPolynomial (Fin 2) k ⧸ Ideal.span ({f2} : Set _))
      (Localization.Away (Ideal.Quotient.mk (Ideal.span ({f2} : Set _)) s2))
      (Ideal.Quotient.mk (Ideal.span ({f2} : Set _)) c2) ≠ 0 :=
    away_algebraMap_ne_zero_of_isDomain hdom hs hc
  have hmapE : e3 (e2 (Ideal.Quotient.mk I3 c3)) =
      algebraMap (MvPolynomial (Fin 2) k ⧸ Ideal.span ({f2} : Set _))
        (Localization.Away (Ideal.Quotient.mk (Ideal.span ({f2} : Set _)) s2))
        (Ideal.Quotient.mk (Ideal.span ({f2} : Set _)) c2) := by
    have h2eq : e2 (Ideal.Quotient.mk I3 c3) =
        Ideal.Quotient.mk Jpoly (Polynomial.C c2) := by
      change Ideal.quotientEquivAlg I3 Jpoly (mvLastEquivPoly 2 k) hmap_I.symm
        (Ideal.Quotient.mk I3 c3) = Ideal.Quotient.mk Jpoly (Polynomial.C c2)
      rw [Ideal.quotientEquivAlg_mk, hmap_c]
    rw [h2eq]
    exact polyQuotAwayEquiv_mk_C f2 s2 c2
  intro hzero
  change Ideal.Quotient.mk I3 c3 = 0 at hzero
  have hzero' : e3 (e2 (Ideal.Quotient.mk I3 c3)) = 0 := by
    simp [hzero]
  rw [hmapE] at hzero'
  exact haway hzero'

end GenericQuadraticTools

/-! ## 5. `Y₁(11)` literal curve: geometric domain, connectedness and `KatzMazurY1Curve 11` -/

section ElevenGeom

private theorem two_ne_zero_of_algebra_baseRingZ16L
    (ℓ : ℕ) (k : Type*) [Field k] [Algebra (baseRingZ16L ℓ) k] : (2 : k) ≠ 0 := by
  intro hzero
  have hunit : IsUnit (2 : k) := by
    have h := (isUnit_two_baseRingZ16L ℓ).map (algebraMap (baseRingZ16L ℓ) k)
    simpa only [map_ofNat] using h
  rw [hzero] at hunit
  exact not_isUnit_zero hunit

private theorem eleven_isUnit_of_algebra_R11
    (k : Type*) [CommRing k] [Algebra (baseRingZ16L 11) k] : IsUnit (11 : k) := by
  have h := (isUnit_ell_baseRingZ16L 11 (by norm_num)).map (algebraMap (baseRingZ16L 11) k)
  have h' : IsUnit ((11 : ℕ) : k) := by simpa only [map_natCast] using h
  simpa using h'

private lemma D11_map_eq (k : Type*) [CommRing k] [Algebra (baseRingZ16L 11) k] :
    Eleven.D11.map (algebraMap (baseRingZ16L 11) k) =
      4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + (1 : Polynomial k) := by
  simp [Eleven.D11]

private lemma D11derivative_eq (k : Type*) [CommRing k] [Algebra (baseRingZ16L 11) k] :
    Polynomial.derivative (Eleven.D11.map (algebraMap (baseRingZ16L 11) k)) =
      Eleven.D11der.map (algebraMap (baseRingZ16L 11) k) := by
  rw [Polynomial.derivative_map]
  have hder : Polynomial.derivative Eleven.D11 = Eleven.D11der := by
    have hC2 : (Polynomial.C (2 : baseRingZ16L 11) : Polynomial (baseRingZ16L 11)) =
        (2 : Polynomial (baseRingZ16L 11)) := by
      exact Polynomial.C_ofNat 2
    simp [Eleven.D11, Eleven.D11der]
    rw [hC2]
    ring_nf
    norm_num
  rw [hder]

theorem D11_not_isSquare (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    ¬ ∃ h : Polynomial k, h ^ 2 = Eleven.D11.map (algebraMap (baseRingZ16L 11) k) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_algebra_baseRingZ16L 11 k
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have hdeg : (Eleven.D11.map (algebraMap (baseRingZ16L 11) k)).natDegree = 3 := by
    rw [D11_map_eq]
    have heq : (4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + (1 : Polynomial k)) =
        (4 * Polynomial.X ^ 3 : Polynomial k) - (4 * Polynomial.X ^ 2 - 1) := by ring
    rw [heq]
    have h4poly : (4 : Polynomial k) = Polynomial.C (4 : k) := by
      simpa using (map_ofNat (Polynomial.C : k →+* Polynomial k) 4).symm
    have hlead : ((4 * Polynomial.X ^ 3 : Polynomial k)).natDegree = 3 := by
      rw [show (4 : Polynomial k) * Polynomial.X ^ 3 =
          Polynomial.C (4 : k) * Polynomial.X ^ 3 by rw [h4poly]]
      exact Polynomial.natDegree_C_mul_X_pow 3 (4 : k) h4
    have htail : ((4 * Polynomial.X ^ 2 - 1 : Polynomial k)).natDegree ≤ 2 := by
      have hnum : (4 * Polynomial.X ^ 2 : Polynomial k) =
          Polynomial.C (4 : k) * Polynomial.X ^ 2 := by rw [h4poly]
      rw [hnum]
      have h := Polynomial.natDegree_sub_le
        (Polynomial.C (4 : k) * Polynomial.X ^ 2) (1 : Polynomial k)
      rw [Polynomial.natDegree_C_mul_X_pow 2 (4 : k) h4, Polynomial.natDegree_one] at h
      simpa using h
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hlead]
  rintro ⟨h, hh⟩
  have hdeg2 : (h ^ 2).natDegree = 3 := by rw [hh, hdeg]
  rw [Polynomial.natDegree_pow] at hdeg2
  omega

theorem D11_isCoprime_derivative (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    IsCoprime (Eleven.D11.map (algebraMap (baseRingZ16L 11) k))
      (Polynomial.derivative (Eleven.D11.map (algebraMap (baseRingZ16L 11) k))) := by
  rw [D11derivative_eq]
  have hbez := Eleven.D11_bezout_baseChange k
  have h2u : IsUnit (2 : k) := by
    have h := (isUnit_two_baseRingZ16L 11).map (algebraMap (baseRingZ16L 11) k)
    simpa only [map_ofNat] using h
  have h11u : IsUnit (11 : k) := eleven_isUnit_of_algebra_R11 k
  have h176u : IsUnit ((-176 : Polynomial k)) := by
    have hk : IsUnit ((-176 : k)) := by
      have hEq : (-176 : k) = -(2 ^ 4 * 11) := by norm_num
      rw [hEq]
      exact (h2u.pow 4 |>.mul h11u).neg
    have hc : (-176 : Polynomial k) = Polynomial.C (-176 : k) := by
      rw [Polynomial.C_neg, Polynomial.C_ofNat]
    rw [hc]
    exact Polynomial.isUnit_C.mpr hk
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp h176u
  refine ⟨w * (-176 - 384 * Polynomial.X),
    w * (-48 + 16 * Polynomial.X + 128 * Polynomial.X ^ 2), ?_⟩
  calc
    w * (-176 - 384 * Polynomial.X) * Eleven.D11.map (algebraMap (baseRingZ16L 11) k) +
        w * (-48 + 16 * Polynomial.X + 128 * Polynomial.X ^ 2) *
          Eleven.D11der.map (algebraMap (baseRingZ16L 11) k)
        = w * ((-176 - 384 * Polynomial.X) * Eleven.D11.map (algebraMap (baseRingZ16L 11) k) +
            (-48 + 16 * Polynomial.X + 128 * Polynomial.X ^ 2) *
              Eleven.D11der.map (algebraMap (baseRingZ16L 11) k)) := by ring
    _ = w * (-176 : Polynomial k) := by rw [hbez]
    _ = 1 := by rw [mul_comm]; exact hw

private theorem quadF_irreducible_of_D11 (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    Irreducible (quadF k) := by
  have hdisc : (1 : Polynomial k) ^ 2 - 4 * (-(Polynomial.X ^ 3 - Polynomial.X ^ 2)) =
      Eleven.D11.map (algebraMap (baseRingZ16L 11) k) := by
    rw [D11_map_eq]
    ring
  have hFirr : Irreducible (mvFin2EquivPolyPoly k (quadF k)) := by
    rw [mvFin2EquivPolyPoly_quadF k]
    exact irreducible_quadratic_of_disc_not_isSquare (1 : Polynomial k)
      (-(Polynomial.X ^ 3 - Polynomial.X ^ 2))
      (Eleven.D11.map (algebraMap (baseRingZ16L 11) k)) hdisc (D11_not_isSquare k)
  exact (MulEquiv.irreducible_iff
    (f := (mvFin2EquivPolyPoly k).toMulEquiv) (x := quadF k)).mp hFirr

theorem quadF_domain_of_D11 (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    IsDomain (MvPolynomial (Fin 2) k ⧸ Ideal.span ({quadF k} : Set (MvPolynomial (Fin 2) k))) :=
  quotient_span_irreducible_isDomain k (quadF k) (quadF_irreducible_of_D11 k)

private noncomputable def s11Two (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k :=
  2 * MvPolynomial.X 1 + 1

private theorem quadF_s11_ne_zero (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    Ideal.Quotient.mk (Ideal.span ({quadF k} : Set (MvPolynomial (Fin 2) k))) (s11Two k) ≠ 0 := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_algebra_baseRingZ16L 11 k
  have ha : Polynomial.C (2 : k) ≠ 0 := by
    intro hzero
    have h := congrArg (fun p : Polynomial k => p.coeff 0) hzero
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h
    exact h2 h
  have himg : mvFin2EquivPolyPoly k (s11Two k) =
      Polynomial.C (Polynomial.C (2 : k)) * Polynomial.X + Polynomial.C (1 : Polynomial k) := by
    have h2map : mvFin2EquivPolyPoly k (2 : MvPolynomial (Fin 2) k) =
        (2 : Polynomial (Polynomial k)) := by
      exact map_natCast ((mvFin2EquivPolyPoly k).toRingHom) 2
    change mvFin2EquivPolyPoly k (2 * MvPolynomial.X 1 + 1) = _
    rw [map_add, map_mul, map_one, h2map, mvFin2EquivPolyPoly_X1]
    have hC1 : (2 : Polynomial (Polynomial k)) =
        Polynomial.C (Polynomial.C (2 : k)) := by
      rw [show (2 : Polynomial (Polynomial k)) =
          Polynomial.C (2 : Polynomial k) from
        (map_ofNat (Polynomial.C : Polynomial k →+* Polynomial (Polynomial k)) 2).symm]
      rw [show (2 : Polynomial k) = Polynomial.C (2 : k) from
        (map_ofNat (Polynomial.C : k →+* Polynomial k) 2).symm]
    have hC2 : (1 : Polynomial (Polynomial k)) = Polynomial.C (1 : Polynomial k) := by
      simp
    rw [hC1, hC2]
  have hpd := polynomial_C_mul_X_add_C_ne_zero_and_natDegree_lt_two
    (Polynomial.C (2 : k)) (1 : Polynomial k) ha
  refine mk_ne_zero_of_equiv_natDegree_lt (mvFin2EquivPolyPoly k)
    (mvFin2EquivPolyPoly_quadF k) himg hpd.1 ?_
  rw [quadratic_natDegree_eq_two (1 : Polynomial k) (-(Polynomial.X ^ 3 - Polynomial.X ^ 2))]
  exact hpd.2

private theorem hrel11_range :
    Set.range Y1ElevenAudit.rel11 =
      ({Y1ElevenAudit.f11, Y1ElevenAudit.g11} : Set (MvPolynomial (Fin 3) (baseRingZ16L 11))) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [Y1ElevenAudit.rel11]
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp [Y1ElevenAudit.rel11]⟩
    · exact ⟨1, by simp [Y1ElevenAudit.rel11]⟩

private theorem map_f11_eq (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    MvPolynomial.map (algebraMap (baseRingZ16L 11) k) Y1ElevenAudit.f11 =
      MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (quadF k) := by
  simp [Y1ElevenAudit.f11, quadF]

private theorem map_g11_eq (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    MvPolynomial.map (algebraMap (baseRingZ16L 11) k) Y1ElevenAudit.g11 =
      MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (s11Two k) *
        MvPolynomial.X (Fin.last 2) - 1 := by
  have hmap2 : MvPolynomial.map (algebraMap (baseRingZ16L 11) k)
      (2 : MvPolynomial (Fin 3) (baseRingZ16L 11)) = (2 : MvPolynomial (Fin 3) k) :=
    map_natCast (MvPolynomial.map (algebraMap (baseRingZ16L 11) k)) 2
  have hren2 : MvPolynomial.rename (Fin.castLE (Nat.le_succ 2))
      (2 : MvPolynomial (Fin 2) k) = (2 : MvPolynomial (Fin 3) k) :=
    map_natCast (MvPolynomial.rename (Fin.castLE (Nat.le_succ 2))) 2
  have hcast1 : Fin.castLE (Nat.le_succ 2) (1 : Fin 2) = (1 : Fin 3) := rfl
  have hlast : Fin.last 2 = (2 : Fin 3) := rfl
  unfold Y1ElevenAudit.g11 s11Two
  simp only [map_sub, map_mul, map_add, map_one, MvPolynomial.map_X, MvPolynomial.rename_X]
  rw [hmap2, hren2, hcast1, hlast]

private theorem ideal11_map_eq (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    Ideal.map (MvPolynomial.map (algebraMap (baseRingZ16L 11) k)) Y1ElevenAudit.ideal11 =
      Ideal.span ({MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (quadF k),
        MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (s11Two k) *
          MvPolynomial.X (Fin.last 2) - 1} : Set (MvPolynomial (Fin 3) k)) := by
  rw [Y1ElevenAudit.ideal11, hrel11_range, ideal_map_span_pair, map_f11_eq, map_g11_eq]

theorem coord11_geom_domain (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    IsDomain (k ⊗[baseRingZ16L 11] Y1ElevenAudit.CoordRing11) := by
  let I_k : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.map (MvPolynomial.map (algebraMap (baseRingZ16L 11) k)) Y1ElevenAudit.ideal11
  let e1 : k ⊗[baseRingZ16L 11] Y1ElevenAudit.CoordRing11 ≃ₐ[k]
      MvPolynomial (Fin 3) k ⧸ I_k :=
    baseChangeMvQuotEquiv (R := baseRingZ16L 11) (S := k) 3 Y1ElevenAudit.ideal11
  have hI : I_k = Ideal.span ({MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (quadF k),
      MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (s11Two k) *
        MvPolynomial.X (Fin.last 2) - 1} : Set (MvPolynomial (Fin 3) k)) :=
    ideal11_map_eq k
  have hdom3 : IsDomain (MvPolynomial (Fin 3) k ⧸ I_k) := by
    rw [hI]
    exact quotient_fin3_isDomain k (quadF k) (s11Two k)
      (quadF_domain_of_D11 k) (quadF_s11_ne_zero k)
  exact isDomain_of_algEquiv' e1 hdom3

private noncomputable def polyA11 (k : Type*) [CommRing k] : Polynomial k :=
  Polynomial.X ^ 8 + 13 * Polynomial.X ^ 7 - 10 * Polynomial.X ^ 6 - 13 * Polynomial.X ^ 5
    + 8 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 - Polynomial.X ^ 2

private noncomputable def polyB11 (k : Type*) [CommRing k] : Polynomial k :=
  -Polynomial.X ^ 7 + 8 * Polynomial.X ^ 6 + 9 * Polynomial.X ^ 5 - 20 * Polynomial.X ^ 4
    - 6 * Polynomial.X ^ 3 + 11 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1

private noncomputable def cuspPoly11Two (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) *
    ((MvPolynomial.X 0 ^ 8 + 13 * MvPolynomial.X 0 ^ 7 - 10 * MvPolynomial.X 0 ^ 6
        - 13 * MvPolynomial.X 0 ^ 5 + 8 * MvPolynomial.X 0 ^ 4 + 3 * MvPolynomial.X 0 ^ 3
        - MvPolynomial.X 0 ^ 2)
      + (-MvPolynomial.X 0 ^ 7 + 8 * MvPolynomial.X 0 ^ 6 + 9 * MvPolynomial.X 0 ^ 5
        - 20 * MvPolynomial.X 0 ^ 4 - 6 * MvPolynomial.X 0 ^ 3 + 11 * MvPolynomial.X 0 ^ 2
        + 2 * MvPolynomial.X 0 - 1) * MvPolynomial.X 1)

private theorem polyB11_ne_zero (k : Type*) [Field k] : polyB11 k ≠ 0 := by
  intro h
  have h0 : (polyB11 k).eval 0 = -1 := by simp [polyB11]
  rw [h] at h0
  simp at h0

private theorem mvFin2EquivPolyPoly_ofNat (k : Type*) [CommRing k] (n : ℕ) [n.AtLeastTwo] :
    mvFin2EquivPolyPoly k (OfNat.ofNat n : MvPolynomial (Fin 2) k) =
      Polynomial.C (OfNat.ofNat n : Polynomial k) := by
  rw [Polynomial.C_ofNat]
  exact map_ofNat ((mvFin2EquivPolyPoly k).toRingHom) n

private theorem mvFin2EquivPolyPoly_cuspPoly11Two (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    mvFin2EquivPolyPoly k (cuspPoly11Two k) =
      Polynomial.C (Polynomial.X * (Polynomial.X - 1) * polyA11 k) +
        Polynomial.C (Polynomial.X * (Polynomial.X - 1) * polyB11 k) * Polynomial.X := by
  simp only [cuspPoly11Two, polyA11, polyB11, map_add, map_sub, map_mul, map_pow,
    map_one, map_neg, mvFin2EquivPolyPoly_X0, mvFin2EquivPolyPoly_X1,
    mvFin2EquivPolyPoly_ofNat k 2, mvFin2EquivPolyPoly_ofNat k 3,
    mvFin2EquivPolyPoly_ofNat k 6, mvFin2EquivPolyPoly_ofNat k 8,
    mvFin2EquivPolyPoly_ofNat k 9, mvFin2EquivPolyPoly_ofNat k 10,
    mvFin2EquivPolyPoly_ofNat k 11, mvFin2EquivPolyPoly_ofNat k 13,
    mvFin2EquivPolyPoly_ofNat k 20]
  ring

private theorem map_cuspPoly11_eq_rename (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    MvPolynomial.map (algebraMap (baseRingZ16L 11) k) Y1ElevenAudit.cuspPoly11 =
      MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (cuspPoly11Two k) := by
  simp [Y1ElevenAudit.cuspPoly11, Y1ElevenAudit.cuspR, cuspPoly11Two, map_ofNat]

private theorem quadF_cusp11_ne_zero (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    Ideal.Quotient.mk (Ideal.span ({quadF k} : Set (MvPolynomial (Fin 2) k)))
      (cuspPoly11Two k) ≠ 0 := by
  let a : Polynomial (Polynomial k) :=
    Polynomial.C (Polynomial.X * (Polynomial.X - 1) * polyA11 k)
  let b : Polynomial (Polynomial k) :=
    Polynomial.C (Polynomial.X * (Polynomial.X - 1) * polyB11 k)
  have hb_ne : Polynomial.X * (Polynomial.X - 1) * polyB11 k ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) (polyB11_ne_zero k)
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp at h0
  have hcusp : mvFin2EquivPolyPoly k (cuspPoly11Two k) = a + b * Polynomial.X :=
    mvFin2EquivPolyPoly_cuspPoly11Two k
  have ha_deg : a.natDegree = 0 := by
    change (Polynomial.C (Polynomial.X * (Polynomial.X - 1) * polyA11 k) :
      Polynomial (Polynomial k)).natDegree = 0
    rw [Polynomial.natDegree_C]
  have hp0 : a + b * Polynomial.X ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (fun p : Polynomial (Polynomial k) => p.coeff 1) hzero
    have hval : (a + b * Polynomial.X).coeff 1 =
        Polynomial.X * (Polynomial.X - 1) * polyB11 k := by
      rw [Polynomial.coeff_add]
      have h1 : a.coeff 1 = 0 := by
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : (b * Polynomial.X).coeff 1 =
          Polynomial.X * (Polynomial.X - 1) * polyB11 k := by
        change (Polynomial.C (Polynomial.X * (Polynomial.X - 1) * polyB11 k) *
          Polynomial.X : Polynomial (Polynomial k)).coeff 1 = _
        rw [Polynomial.coeff_C_mul_X]
        simp
      rw [h1, h2, zero_add]
    rw [hval] at hcoeff
    have hzero_coeff : (0 : Polynomial (Polynomial k)).coeff 1 = 0 := by simp
    rw [hzero_coeff] at hcoeff
    exact hb_ne hcoeff
  have hdeg : (a + b * Polynomial.X).natDegree <
      (Polynomial.X ^ 2 + Polynomial.C (1 : Polynomial k) * Polynomial.X +
        Polynomial.C (-(Polynomial.X ^ 3 - Polynomial.X ^ 2))).natDegree := by
    rw [
      quadratic_natDegree_eq_two (1 : Polynomial k) (-(Polynomial.X ^ 3 - Polynomial.X ^ 2))]
    have h1 : (b * Polynomial.X : Polynomial (Polynomial k)).natDegree ≤ 1 := by
      change ((Polynomial.C (Polynomial.X * (Polynomial.X - 1) * polyB11 k)) *
        Polynomial.X : Polynomial (Polynomial k)).natDegree ≤ 1
      have hb := Polynomial.natDegree_C_mul_X_pow_le
        (Polynomial.X * (Polynomial.X - 1) * polyB11 k) 1
      simpa using hb
    have h2 : a.natDegree ≤ 0 := by
      omega
    have h := Polynomial.natDegree_add_le a (b * Polynomial.X)
    have hmax : max a.natDegree (b * Polynomial.X).natDegree ≤ 1 :=
      max_le (h2.trans (Nat.zero_le 1)) h1
    have hle : (a + b * Polynomial.X).natDegree ≤ 1 := h.trans hmax
    omega
  exact mk_ne_zero_of_equiv_natDegree_lt (mvFin2EquivPolyPoly k)
    (mvFin2EquivPolyPoly_quadF k) hcusp hp0 hdeg

private theorem coord11_tmul_cusp_ne_zero (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    (1 : k) ⊗ₜ[baseRingZ16L 11]
      (Ideal.Quotient.mk Y1ElevenAudit.ideal11 Y1ElevenAudit.cuspPoly11) ≠ 0 := by
  let I_k : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.map (MvPolynomial.map (algebraMap (baseRingZ16L 11) k)) Y1ElevenAudit.ideal11
  let e1 : k ⊗[baseRingZ16L 11] Y1ElevenAudit.CoordRing11 ≃ₐ[k]
      MvPolynomial (Fin 3) k ⧸ I_k :=
    baseChangeMvQuotEquiv (R := baseRingZ16L 11) (S := k) 3 Y1ElevenAudit.ideal11
  have hmap : e1 ((1 : k) ⊗ₜ[baseRingZ16L 11]
      (Ideal.Quotient.mk Y1ElevenAudit.ideal11 Y1ElevenAudit.cuspPoly11)) =
      Ideal.Quotient.mk I_k
        (MvPolynomial.map (algebraMap (baseRingZ16L 11) k) Y1ElevenAudit.cuspPoly11) :=
    baseChangeMvQuotEquiv_tmul_mk 3 Y1ElevenAudit.ideal11 Y1ElevenAudit.cuspPoly11
  have hnonzero : Ideal.Quotient.mk I_k
      (MvPolynomial.map (algebraMap (baseRingZ16L 11) k) Y1ElevenAudit.cuspPoly11) ≠ 0 := by
    rw [map_cuspPoly11_eq_rename k]
    change Ideal.Quotient.mk
      (Ideal.map (MvPolynomial.map (algebraMap (baseRingZ16L 11) k)) Y1ElevenAudit.ideal11)
      (MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (cuspPoly11Two k)) ≠ 0
    rw [ideal11_map_eq k]
    exact mk_fin3_ne_zero_of_mk_fin2_ne_zero k (quadF k) (s11Two k) (cuspPoly11Two k)
      (quadF_domain_of_D11 k) (quadF_s11_ne_zero k) (quadF_cusp11_ne_zero k)
  intro hzero
  have hz : e1 ((1 : k) ⊗ₜ[baseRingZ16L 11]
      (Ideal.Quotient.mk Y1ElevenAudit.ideal11 Y1ElevenAudit.cuspPoly11)) = 0 := by
    simp [hzero]
  rw [hmap] at hz
  exact hnonzero hz

theorem y1Literal11_geom_domain (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    IsDomain (k ⊗[baseRingZ16L 11] Y1ElevenAudit.Y1LiteralRing11) :=
  tensor_localizationAway_isDomain' (R := baseRingZ16L 11) (k := k)
    (A := Y1ElevenAudit.CoordRing11) (coord11_geom_domain k)
    (Ideal.Quotient.mk Y1ElevenAudit.ideal11 Y1ElevenAudit.cuspPoly11)
    (coord11_tmul_cusp_ne_zero k)

theorem y1Literal11_geom_connected (k : Type*) [Field k] [Algebra (baseRingZ16L 11) k] :
    ConnectedSpace (PrimeSpectrum (k ⊗[baseRingZ16L 11] Y1ElevenAudit.Y1LiteralRing11)) :=
  primeSpectrum_connectedSpace_of_isDomain' _
    (y1Literal11_geom_domain k)

theorem y1Literal11_complex_isReduced :
    IsReduced (ℂ ⊗[baseRingZ16L 11] Y1ElevenAudit.Y1LiteralRing11) :=
  isReduced_of_isDomain' _
    (y1Literal11_geom_domain ℂ)

private theorem y1Literal11_smooth :
    Algebra.Smooth (baseRingZ16L 11) Y1ElevenAudit.Y1LiteralRing11 := by
  have hstd : Algebra.IsStandardSmooth (baseRingZ16L 11) Y1ElevenAudit.Y1LiteralRing11 :=
    (Y1ElevenAudit.y1Literal_isStandardSmoothOfRelativeDimension_one).isStandardSmooth
  have hring : (algebraMap (baseRingZ16L 11) Y1ElevenAudit.Y1LiteralRing11).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  exact RingHom.smooth_algebraMap.mp (RingHom.IsStandardSmooth.smooth hring)

private theorem y1Literal11_flat :
    Module.Flat (baseRingZ16L 11) Y1ElevenAudit.Y1LiteralRing11 :=
  @Algebra.Smooth.flat (baseRingZ16L 11) Y1ElevenAudit.Y1LiteralRing11 _ _ _
    y1Literal11_smooth

private theorem y1Literal11_finiteType :
    Algebra.FiniteType (baseRingZ16L 11) Y1ElevenAudit.Y1LiteralRing11 := by
  have h := y1Literal11_smooth.finitePresentation
  exact Algebra.FiniteType.of_finitePresentation

noncomputable def katzMazurY1Curve_11_literal : KatzMazurY1Curve 11 where
  CoordRing := Y1ElevenAudit.Y1LiteralRing11
  commRing := inferInstance
  algebra := inferInstance
  smooth := y1Literal11_smooth
  flat := y1Literal11_flat
  finiteType := y1Literal11_finiteType
  reduced_complex := y1Literal11_complex_isReduced
  geom_connected := fun k _ _ _ => y1Literal11_geom_connected k

theorem specialize_sq_relation_katzMazur_11_literal
    (F G : Y1ElevenAudit.Y1LiteralRing11)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L 11] Y1ElevenAudit.Y1LiteralRing11) →ₐ[ℂ] ℂ,
      (φ ((1 : ℂ) ⊗ₜ[baseRingZ16L 11] F)) ^ 2 =
        φ ((1 : ℂ) ⊗ₜ[baseRingZ16L 11] G)) :
    F ^ 2 = G :=
  specialize_sq_relation_katzMazur 11 (by norm_num) (by norm_num)
    katzMazurY1Curve_11_literal F G hC

end ElevenGeom

/-! ## 6. `Y₁(13)` smooth curve, geometric connectedness and `KatzMazurY1Curve 13` -/

namespace Thirteen

noncomputable def f13 : MvPolynomial (Fin 3) R13 :=
  MvPolynomial.X 1 ^ 2 + (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1) * MvPolynomial.X 1
    - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0)

noncomputable def g13 : MvPolynomial (Fin 3) R13 :=
  (2 * MvPolynomial.X 1 + (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1)) *
    MvPolynomial.X 2 - 1

noncomputable def rel13 : Fin 2 → MvPolynomial (Fin 3) R13 := ![f13, g13]

noncomputable abbrev ideal13 : Ideal (MvPolynomial (Fin 3) R13) :=
  Ideal.span ({f13, g13} : Set (MvPolynomial (Fin 3) R13))

noncomputable abbrev CoordRing13 : Type :=
  MvPolynomial (Fin 3) R13 ⧸ Ideal.span ({f13, g13} : Set (MvPolynomial (Fin 3) R13))

noncomputable instance coord13CommRing : CommRing CoordRing13 := by
  unfold CoordRing13
  let : CommRing (MvPolynomial (Fin 3) R13) := inferInstance
  exact Ideal.Quotient.commRing (Ideal.span ({f13, g13} : Set (MvPolynomial (Fin 3) R13)))

noncomputable instance coord13Algebra : Algebra R13 CoordRing13 := by
  unfold CoordRing13
  let : CommRing (MvPolynomial (Fin 3) R13) := inferInstance
  exact Ideal.Quotient.algebra R13

private theorem coord13_aeval_eq_mk :
    MvPolynomial.aeval (fun i : Fin 3 =>
      Ideal.Quotient.mk ideal13 (MvPolynomial.X i)) =
      Ideal.Quotient.mkₐ R13 ideal13 := by
  ext i
  simp

private noncomputable def coord13Generators :
    Algebra.Generators R13 CoordRing13 (Fin 3) :=
  Algebra.Generators.ofSurjective
    (fun i : Fin 3 => Ideal.Quotient.mk ideal13 (MvPolynomial.X i))
    (by
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ideal13) x
      refine ⟨p, ?_⟩
      change MvPolynomial.aeval (fun i : Fin 3 =>
        Ideal.Quotient.mk ideal13 (MvPolynomial.X i)) p =
          Ideal.Quotient.mk ideal13 p
      rw [coord13_aeval_eq_mk]
      rfl)

private theorem coord13Generators_ker :
    coord13Generators.ker = ideal13 := by
  rw [Algebra.Generators.ker_eq_ker_aeval_val]
  have hval : (MvPolynomial.aeval coord13Generators.val :
      MvPolynomial (Fin 3) R13 →ₐ[R13] CoordRing13) =
      MvPolynomial.aeval (fun i : Fin 3 =>
        Ideal.Quotient.mk ideal13 (MvPolynomial.X i)) := rfl
  rw [hval, coord13_aeval_eq_mk]
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

private noncomputable def coord13Presentation :
    Algebra.Presentation R13 CoordRing13 (Fin 3) (Fin 2) :=
  Algebra.Presentation.mk coord13Generators rel13 (by
    have hrange : Set.range rel13 = ({f13, g13} : Set (MvPolynomial (Fin 3) R13)) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [rel13]
      · intro hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨0, by simp [rel13]⟩
        · exact ⟨1, by simp [rel13]⟩
    rw [hrange]
    exact coord13Generators_ker.symm)

private def coord13Map : Fin 2 → Fin 3 := ![1, 2]

private theorem coord13Map_injective : Function.Injective coord13Map := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [coord13Map] at h ⊢

private noncomputable def coord13PrePresentation :
    Algebra.PreSubmersivePresentation R13 CoordRing13 (Fin 3) (Fin 2) :=
  Algebra.PreSubmersivePresentation.mk coord13Presentation coord13Map coord13Map_injective

private lemma pderiv_natCast13 {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ) (n : ℕ) :
    MvPolynomial.pderiv i (n : MvPolynomial σ R) = 0 := by
  have hC : (n : MvPolynomial σ R) = MvPolynomial.C (n : R) :=
    (map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R) n).symm
  rw [hC, MvPolynomial.pderiv_C]

private theorem coord13Jac_00 :
    coord13PrePresentation.jacobiMatrix 0 0 =
      2 * MvPolynomial.X 1 + (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 1 f13 = _
  have hX0 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 : MvPolynomial (Fin 3) R13) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)
  have hX1 : MvPolynomial.pderiv 1 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R13) = 1 :=
    MvPolynomial.pderiv_X_self 1
  have hpow1 : MvPolynomial.pderiv 1 (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) R13) =
      2 * MvPolynomial.X 1 := by
    rw [MvPolynomial.pderiv_pow, hX1, mul_one]
    simp
  have hpow03 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  have hpow02 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  have hC : MvPolynomial.pderiv 1
      (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + (1 : MvPolynomial (Fin 3) R13)) = 0 := by
    rw [map_add, map_add, hpow03, hpow02, MvPolynomial.pderiv_one, add_zero, add_zero]
  have hCX1 : MvPolynomial.pderiv 1
      ((MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1) * MvPolynomial.X 1 :
        MvPolynomial (Fin 3) R13) =
      MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1 := by
    rw [MvPolynomial.pderiv_mul, hC, zero_mul, zero_add, hX1, mul_one]
  have hsub : MvPolynomial.pderiv 1
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [map_add, hpow02, hX0, add_zero]
  rw [f13, map_sub, map_add, hpow1, hCX1, hsub, sub_zero]

private theorem coord13Jac_01 :
    coord13PrePresentation.jacobiMatrix 0 1 = 2 * MvPolynomial.X 2 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 1 g13 = 2 * MvPolynomial.X 2
  have hX0 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 : MvPolynomial (Fin 3) R13) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)
  have hX1 : MvPolynomial.pderiv 1 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R13) = 1 :=
    MvPolynomial.pderiv_X_self 1
  have hX2 : MvPolynomial.pderiv 1 (MvPolynomial.X 2 : MvPolynomial (Fin 3) R13) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have h2 : MvPolynomial.pderiv 1 (2 : MvPolynomial (Fin 3) R13) = 0 := pderiv_natCast13 1 2
  have h2X1 : MvPolynomial.pderiv 1 (2 * MvPolynomial.X 1 : MvPolynomial (Fin 3) R13) = 2 := by
    rw [MvPolynomial.pderiv_mul, h2, zero_mul, zero_add, hX1, mul_one]
  have hpow03 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  have hpow02 : MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  have hC : MvPolynomial.pderiv 1
      (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + (1 : MvPolynomial (Fin 3) R13)) = 0 := by
    rw [map_add, map_add, hpow03, hpow02, MvPolynomial.pderiv_one, add_zero, add_zero]
  have hlin : MvPolynomial.pderiv 1
      (2 * MvPolynomial.X 1 + (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1) :
        MvPolynomial (Fin 3) R13) = 2 := by
    rw [map_add, h2X1, hC, add_zero]
  have hg : MvPolynomial.pderiv 1 g13 =
      MvPolynomial.pderiv 1 (2 * MvPolynomial.X 1 +
        (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1)) * MvPolynomial.X 2 +
        (2 * MvPolynomial.X 1 +
          (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1)) *
          MvPolynomial.pderiv 1 (MvPolynomial.X 2) := by
    rw [g13, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_one, sub_zero]
  rw [hg, hlin, hX2]
  ring

private theorem coord13Jac_10 :
    coord13PrePresentation.jacobiMatrix 1 0 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 2 f13 = 0
  have hX0 : MvPolynomial.pderiv 2 (MvPolynomial.X 0 : MvPolynomial (Fin 3) R13) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)
  have hX1 : MvPolynomial.pderiv 2 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R13) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)
  have hpow1 : MvPolynomial.pderiv 2 (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX1, mul_zero]
  have hpow03 : MvPolynomial.pderiv 2 (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  have hpow02 : MvPolynomial.pderiv 2 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  have hC : MvPolynomial.pderiv 2
      (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + (1 : MvPolynomial (Fin 3) R13)) = 0 := by
    rw [map_add, map_add, hpow03, hpow02, MvPolynomial.pderiv_one, add_zero, add_zero]
  have hCX1 : MvPolynomial.pderiv 2
      ((MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1) * MvPolynomial.X 1 :
        MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_mul, hC, zero_mul, zero_add, hX1, mul_zero]
  have hsub : MvPolynomial.pderiv 2
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [map_add, hpow02, hX0, add_zero]
  rw [f13, map_sub, map_add, hpow1, hCX1, hsub, add_zero, sub_zero]

private theorem coord13Jac_11 :
    coord13PrePresentation.jacobiMatrix 1 1 =
      2 * MvPolynomial.X 1 + (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change MvPolynomial.pderiv 2 g13 = _
  have hX0 : MvPolynomial.pderiv 2 (MvPolynomial.X 0 : MvPolynomial (Fin 3) R13) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)
  have hX1 : MvPolynomial.pderiv 2 (MvPolynomial.X 1 : MvPolynomial (Fin 3) R13) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)
  have hX2 : MvPolynomial.pderiv 2 (MvPolynomial.X 2 : MvPolynomial (Fin 3) R13) = 1 :=
    MvPolynomial.pderiv_X_self 2
  have h2 : MvPolynomial.pderiv 2 (2 : MvPolynomial (Fin 3) R13) = 0 := pderiv_natCast13 2 2
  have h2X1 : MvPolynomial.pderiv 2 (2 * MvPolynomial.X 1 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_mul, h2, zero_mul, zero_add, hX1, mul_zero]
  have hpow03 : MvPolynomial.pderiv 2 (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  have hpow02 : MvPolynomial.pderiv 2 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) R13) = 0 := by
    rw [MvPolynomial.pderiv_pow, hX0, mul_zero]
  have hC : MvPolynomial.pderiv 2
      (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + (1 : MvPolynomial (Fin 3) R13)) = 0 := by
    rw [map_add, map_add, hpow03, hpow02, MvPolynomial.pderiv_one, add_zero, add_zero]
  have hlin2 : MvPolynomial.pderiv 2
      (2 * MvPolynomial.X 1 + (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1) :
        MvPolynomial (Fin 3) R13) = 0 := by
    rw [map_add, h2X1, hC, add_zero]
  have hg : MvPolynomial.pderiv 2 g13 =
      MvPolynomial.pderiv 2 (2 * MvPolynomial.X 1 +
        (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1)) * MvPolynomial.X 2 +
        (2 * MvPolynomial.X 1 +
          (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1)) *
          MvPolynomial.pderiv 2 (MvPolynomial.X 2) := by
    rw [g13, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_one, sub_zero]
  rw [hg, hlin2, zero_mul, zero_add, hX2, mul_one]

private theorem coord13Jac_det :
    coord13PrePresentation.jacobiMatrix.det =
      (2 * MvPolynomial.X 1 + (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1)) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [coord13Jac_00, coord13Jac_01, coord13Jac_10, coord13Jac_11]
  ring

private theorem isUnit_of_mul_eq_one_left13 {R : Type*} [CommRing R] {a b : R}
    (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm, h]⟩, rfl⟩

private theorem coord13PrePresentation_jacobian_isUnit :
    IsUnit coord13PrePresentation.jacobian := by
  let q : MvPolynomial (Fin 3) R13 →+* CoordRing13 := Ideal.Quotient.mk ideal13
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  let : Algebra (MvPolynomial (Fin 3) R13) CoordRing13 := coord13Generators.instRing
  change IsUnit (algebraMap (MvPolynomial (Fin 3) R13) CoordRing13
    coord13PrePresentation.jacobiMatrix.det)
  rw [coord13Generators.algebraMap_eq]
  rw [show (MvPolynomial.aeval coord13Generators.val) =
      Ideal.Quotient.mkₐ R13 ideal13 from coord13_aeval_eq_mk]
  change IsUnit (q coord13PrePresentation.jacobiMatrix.det)
  have hrel : q (rel13 1) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp [rel13])
  have hu : q (2 * MvPolynomial.X 1 +
      (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1)) * q (MvPolynomial.X 2) = 1 := by
    have h : q ((2 * MvPolynomial.X 1 +
        (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1)) * MvPolynomial.X 2 - 1) = 0 := by
      simpa [rel13, g13] using hrel
    simp only [map_sub, map_mul, map_one] at h
    exact sub_eq_zero.mp h
  have hunit : IsUnit (q (2 * MvPolynomial.X 1 +
      (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1))) :=
    isUnit_of_mul_eq_one_left13 (R := CoordRing13) hu
  rw [coord13Jac_det]
  rw [map_pow]
  exact hunit.pow 2

private noncomputable def coord13SubmersivePresentation :
    Algebra.SubmersivePresentation R13 CoordRing13 (Fin 3) (Fin 2) :=
  Algebra.SubmersivePresentation.mk coord13PrePresentation
    coord13PrePresentation_jacobian_isUnit

theorem coord13_isStandardSmoothOfRelativeDimension_one :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R13 CoordRing13 :=
  coord13SubmersivePresentation.isStandardSmoothOfRelativeDimension (by
    unfold Algebra.Presentation.dimension
    simp)

private theorem coord13_isStandardSmooth : Algebra.IsStandardSmooth R13 CoordRing13 :=
  coord13SubmersivePresentation.isStandardSmooth

private theorem coord13_smooth : Algebra.Smooth R13 CoordRing13 := by
  have hring : (algebraMap R13 CoordRing13).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr coord13_isStandardSmooth
  exact RingHom.smooth_algebraMap.mp (RingHom.IsStandardSmooth.smooth hring)

private theorem coord13_flat : Module.Flat R13 CoordRing13 :=
  @Algebra.Smooth.flat R13 CoordRing13 _ _ _ coord13_smooth

private theorem coord13_finiteType : Algebra.FiniteType R13 CoordRing13 :=
  coord13Generators.finiteType

noncomputable def cuspPoly13 : MvPolynomial (Fin 3) R13 :=
  MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) *
    (MvPolynomial.X 0 ^ 3 + 4 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 - 1)

noncomputable abbrev Y1_13_Ring : Type :=
  Localization.Away (Ideal.Quotient.mk ideal13 cuspPoly13)

theorem y1_13_isStandardSmoothOfRelativeDimension_one :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R13 Y1_13_Ring := by
  have hloc : Algebra.IsStandardSmoothOfRelativeDimension 0 CoordRing13 Y1_13_Ring :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away
      (Ideal.Quotient.mk ideal13 cuspPoly13)
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 R13 CoordRing13 :=
    coord13_isStandardSmoothOfRelativeDimension_one
  let : Algebra.IsStandardSmoothOfRelativeDimension 0 CoordRing13 Y1_13_Ring := hloc
  have h := Algebra.IsStandardSmoothOfRelativeDimension.trans
    (n := 1) (m := 0) (R := R13) (S := CoordRing13) (T := Y1_13_Ring)
  simpa using h

private theorem thirteen_isUnit_of_algebra_R13
    (k : Type*) [CommRing k] [Algebra R13 k] : IsUnit (13 : k) := by
  have h := (isUnit_ell_baseRingZ16L 13 (by norm_num)).map (algebraMap R13 k)
  have h' : IsUnit ((13 : ℕ) : k) := by simpa only [map_natCast] using h
  simpa using h'

private noncomputable def f13Two (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 ^ 2 + (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1) * MvPolynomial.X 1
    - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0)

private noncomputable def s13Two (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k :=
  2 * MvPolynomial.X 1 + (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + 1)

private noncomputable def cuspPoly13Two (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) *
    (MvPolynomial.X 0 ^ 3 + 4 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 - 1)

private lemma D13_map_eq (k : Type*) [CommRing k] [Algebra R13 k] :
    Thirteen.D13.map (algebraMap R13 k) =
      Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3
        + 6 * Polynomial.X ^ 2 + 4 * Polynomial.X + 1 := by
  simp [Thirteen.D13]

private lemma D13derivative_eq (k : Type*) [CommRing k] [Algebra R13 k] :
    Polynomial.derivative (Thirteen.D13.map (algebraMap R13 k)) =
      Thirteen.D13der.map (algebraMap R13 k) := by
  rw [Polynomial.derivative_map]
  have hder : Polynomial.derivative Thirteen.D13 = Thirteen.D13der := by
    simp [Thirteen.D13, Thirteen.D13der, Polynomial.C_ofNat]
    ring_nf
  rw [hder]

private theorem D13_not_isSquare (k : Type*) [Field k] [Algebra R13 k] :
    ¬ ∃ h : Polynomial k, h ^ 2 = Thirteen.D13.map (algebraMap R13 k) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_algebra_baseRingZ16L 13 k
  have h2u : IsUnit (2 : k) := by
    have h := (isUnit_two_baseRingZ16L 13).map (algebraMap R13 k)
    simpa only [map_ofNat] using h
  have h13u : IsUnit (13 : k) := thirteen_isUnit_of_algebra_R13 k
  have h104k : (104 : k) ≠ 0 := by
    have hEq : (104 : k) = 2 ^ 3 * 13 := by norm_num
    rw [hEq]
    intro hzero
    have hu : IsUnit (2 ^ 3 * 13 : k) := (h2u.pow 3).mul h13u
    rw [hzero] at hu
    exact not_isUnit_zero hu
  have h104poly : (104 : Polynomial k) ≠ 0 := by
    intro hzero
    have h0 := congrArg (Polynomial.eval 0) hzero
    simp at h0
    exact h104k h0
  have h104deg : (104 : Polynomial k).natDegree = 0 := by
    rw [← Polynomial.C_ofNat 104, Polynomial.natDegree_C]
  rintro ⟨h, hh⟩
  have hdvdD : h ∣ Thirteen.D13.map (algebraMap R13 k) := by
    refine ⟨h, ?_⟩
    rw [← hh, pow_two]
  have hdvdD' : h ∣ Polynomial.derivative (Thirteen.D13.map (algebraMap R13 k)) := by
    rw [← hh, Polynomial.derivative_pow]
    refine ⟨Polynomial.C (2 : k) * Polynomial.derivative h, ?_⟩
    norm_num
    ring
  rw [D13derivative_eq] at hdvdD'
  have hbez := Thirteen.D13_bezout_baseChange k
  have hdvd104 : h ∣ (104 : Polynomial k) := by
    rw [← hbez]
    exact dvd_add
      (hdvdD.mul_left (300 * Polynomial.X ^ 4 + 416 * Polynomial.X ^ 3 +
        54 * Polynomial.X ^ 2 + 252 * Polynomial.X + 548))
      (hdvdD'.mul_left (-50 * Polynomial.X ^ 5 - 86 * Polynomial.X ^ 4 -
        21 * Polynomial.X ^ 3 - 87 * Polynomial.X ^ 2 - 278 * Polynomial.X - 111))
  obtain ⟨q, hq⟩ := hdvd104
  have hh0 : h ≠ 0 := by
    intro hzero
    rw [hzero] at hq
    simp at hq
    exact h104poly hq
  have hq0 : q ≠ 0 := by
    intro hzero
    rw [hzero] at hq
    simp at hq
    exact h104poly hq
  have hhdeg : h.natDegree = 0 := by
    have hdegEq := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hh0 hq0, h104deg] at hdegEq
    omega
  let c : k := h.coeff 0
  have hc : h = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hhdeg
  have hcEq : (Polynomial.C (c ^ 2) : Polynomial k) = Thirteen.D13.map (algebraMap R13 k) := by
    calc (Polynomial.C (c ^ 2) : Polynomial k)
        = (Polynomial.C c) ^ 2 := map_pow (Polynomial.C : k →+* Polynomial k) c 2
      _ = h ^ 2 := by rw [← hc]
      _ = Thirteen.D13.map (algebraMap R13 k) := hh
  have hD0 : (Thirteen.D13.map (algebraMap R13 k)).eval 0 = 1 := by
    simp [Thirteen.D13]
  have hD1 : (Thirteen.D13.map (algebraMap R13 k)).eval 1 = 17 := by
    simp [Thirteen.D13]
    norm_num
  have hc0 : c ^ 2 = 1 := by
    have := congrArg (Polynomial.eval 0) hcEq
    simpa [hD0] using this
  have hc1 : c ^ 2 = 17 := by
    have := congrArg (Polynomial.eval 1) hcEq
    simpa [hD1] using this
  have h16 : (16 : k) = 0 := by
    have h17 : (17 : k) = 1 := by rw [← hc1, hc0]
    have hsub : (17 : k) - 1 = 0 := sub_eq_zero.mpr h17
    norm_num at hsub ⊢
    exact hsub
  have h16ne : (16 : k) ≠ 0 := by
    have hEq : (16 : k) = 2 ^ 4 := by norm_num
    rw [hEq]
    exact pow_ne_zero 4 h2
  exact h16ne h16

private theorem mvFin2EquivPolyPoly_f13Two (k : Type*) [Field k] [Algebra R13 k] :
    mvFin2EquivPolyPoly k (f13Two k) =
      Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) * Polynomial.X +
        Polynomial.C (-(Polynomial.X ^ 2 + Polynomial.X)) := by
  simp only [f13Two, map_add, map_sub, map_mul, map_pow, map_one,
    mvFin2EquivPolyPoly_X0, mvFin2EquivPolyPoly_X1]
  simp [Polynomial.C_pow]
  ring

private theorem f13Two_irreducible_of_D13 (k : Type*) [Field k] [Algebra R13 k] :
    Irreducible (f13Two k) := by
  have hdisc : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) ^ 2 -
      4 * (-(Polynomial.X ^ 2 + Polynomial.X)) =
      Thirteen.D13.map (algebraMap R13 k) := by
    rw [D13_map_eq]
    ring
  have hFirr : Irreducible (mvFin2EquivPolyPoly k (f13Two k)) := by
    rw [mvFin2EquivPolyPoly_f13Two k]
    exact irreducible_quadratic_of_disc_not_isSquare
      (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) (-(Polynomial.X ^ 2 + Polynomial.X))
      (Thirteen.D13.map (algebraMap R13 k)) hdisc (D13_not_isSquare k)
  exact (MulEquiv.irreducible_iff
    (f := (mvFin2EquivPolyPoly k).toMulEquiv) (x := f13Two k)).mp hFirr

private theorem f13Two_domain_of_D13 (k : Type*) [Field k] [Algebra R13 k] :
    IsDomain (MvPolynomial (Fin 2) k ⧸ Ideal.span ({f13Two k} : Set (MvPolynomial (Fin 2) k))) :=
  quotient_span_irreducible_isDomain k (f13Two k) (f13Two_irreducible_of_D13 k)

private theorem mvFin2EquivPolyPoly_s13Two (k : Type*) [Field k] [Algebra R13 k] :
    mvFin2EquivPolyPoly k (s13Two k) =
      Polynomial.C (2 : Polynomial k) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) := by
  simp only [s13Two, map_add, map_mul, map_pow, map_one, mvFin2EquivPolyPoly_X0,
    mvFin2EquivPolyPoly_X1, mvFin2EquivPolyPoly_ofNat k 2]

private theorem f13Two_s13_ne_zero (k : Type*) [Field k] [Algebra R13 k] :
    Ideal.Quotient.mk (Ideal.span ({f13Two k} : Set (MvPolynomial (Fin 2) k)))
      (s13Two k) ≠ 0 := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_algebra_baseRingZ16L 13 k
  have h2poly : (2 : Polynomial k) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp at h0
    exact h2 h0
  have himg := mvFin2EquivPolyPoly_s13Two k
  have hpd := polynomial_C_mul_X_add_C_ne_zero_and_natDegree_lt_two
    (2 : Polynomial k) (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) h2poly
  have hF : mvFin2EquivPolyPoly k (f13Two k) =
      Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) * Polynomial.X +
        Polynomial.C (-(Polynomial.X ^ 2 + Polynomial.X)) :=
    mvFin2EquivPolyPoly_f13Two k
  refine mk_ne_zero_of_equiv_natDegree_lt (mvFin2EquivPolyPoly k) hF himg hpd.1 ?_
  rw [quadratic_natDegree_eq_two (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1)
    (-(Polynomial.X ^ 2 + Polynomial.X))]
  exact hpd.2

private theorem mvFin2EquivPolyPoly_cuspPoly13Two (k : Type*) [Field k] [Algebra R13 k] :
    mvFin2EquivPolyPoly k (cuspPoly13Two k) =
      Polynomial.C (Polynomial.X * (Polynomial.X + 1) *
        (Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + Polynomial.X - 1)) := by
  simp only [cuspPoly13Two, map_add, map_sub, map_mul, map_pow, map_one,
    mvFin2EquivPolyPoly_X0, mvFin2EquivPolyPoly_ofNat k 4]

private theorem cuspPoly13Two_mk_ne_zero (k : Type*) [Field k] [Algebra R13 k] :
    Ideal.Quotient.mk (Ideal.span ({f13Two k} : Set (MvPolynomial (Fin 2) k)))
      (cuspPoly13Two k) ≠ 0 := by
  let inner : Polynomial k :=
    Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + Polynomial.X - 1)
  have hinner : inner ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
    · intro h
      have h0 := congrArg (Polynomial.eval 0) h
      simp at h0
    · intro h
      have h0 := congrArg (Polynomial.eval 0) h
      simp at h0
  have hcusp : mvFin2EquivPolyPoly k (cuspPoly13Two k) = Polynomial.C inner :=
    mvFin2EquivPolyPoly_cuspPoly13Two k
  have hp0 : Polynomial.C inner ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp at h0
    exact hinner h0
  have hdeg : (Polynomial.C inner : Polynomial (Polynomial k)).natDegree <
      (Polynomial.X ^ 2 +
        Polynomial.C ((Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial k)) * Polynomial.X +
        Polynomial.C ((-(Polynomial.X ^ 2 + Polynomial.X) : Polynomial k))).natDegree := by
    rw [quadratic_natDegree_eq_two (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1)
      (-(Polynomial.X ^ 2 + Polynomial.X))]
    rw [Polynomial.natDegree_C]
    omega
  exact mk_ne_zero_of_equiv_natDegree_lt (mvFin2EquivPolyPoly k)
    (mvFin2EquivPolyPoly_f13Two k) hcusp hp0 hdeg

private theorem hrel13_range :
    Set.range rel13 = ({f13, g13} : Set (MvPolynomial (Fin 3) R13)) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [rel13]
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp [rel13]⟩
    · exact ⟨1, by simp [rel13]⟩

private theorem map_f13_eq (k : Type*) [Field k] [Algebra R13 k] :
    MvPolynomial.map (algebraMap R13 k) f13 =
      MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (f13Two k) := by
  simp [f13, f13Two]

private theorem map_g13_eq (k : Type*) [Field k] [Algebra R13 k] :
    MvPolynomial.map (algebraMap R13 k) g13 =
      MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (s13Two k) *
        MvPolynomial.X (Fin.last 2) - 1 := by
  have hmap2 : MvPolynomial.map (algebraMap R13 k)
      (2 : MvPolynomial (Fin 3) R13) = (2 : MvPolynomial (Fin 3) k) :=
    map_natCast (MvPolynomial.map (algebraMap R13 k)) 2
  have hren2 : MvPolynomial.rename (Fin.castLE (Nat.le_succ 2))
      (2 : MvPolynomial (Fin 2) k) = (2 : MvPolynomial (Fin 3) k) :=
    map_natCast (MvPolynomial.rename (Fin.castLE (Nat.le_succ 2))) 2
  have hcast0 : Fin.castLE (Nat.le_succ 2) (0 : Fin 2) = (0 : Fin 3) := rfl
  have hcast1 : Fin.castLE (Nat.le_succ 2) (1 : Fin 2) = (1 : Fin 3) := rfl
  have hlast : Fin.last 2 = (2 : Fin 3) := rfl
  unfold g13 s13Two
  simp only [map_sub, map_mul, map_add, map_pow, map_one, MvPolynomial.map_X, MvPolynomial.rename_X]
  rw [hmap2, hren2, hcast0, hcast1, hlast]

private theorem map_cuspPoly13_eq_rename (k : Type*) [Field k] [Algebra R13 k] :
    MvPolynomial.map (algebraMap R13 k) cuspPoly13 =
      MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (cuspPoly13Two k) := by
  simp [cuspPoly13, cuspPoly13Two, map_ofNat]

private theorem ideal13_map_eq (k : Type*) [Field k] [Algebra R13 k] :
    Ideal.map (MvPolynomial.map (algebraMap R13 k)) ideal13 =
      Ideal.span ({MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (f13Two k),
        MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (s13Two k) *
          MvPolynomial.X (Fin.last 2) - 1} : Set (MvPolynomial (Fin 3) k)) := by
  change Ideal.map (MvPolynomial.map (algebraMap R13 k))
      (Ideal.span ({f13, g13} : Set (MvPolynomial (Fin 3) R13))) = _
  rw [ideal_map_span_pair, map_f13_eq, map_g13_eq]

theorem coord13_geom_domain (k : Type*) [Field k] [Algebra R13 k] :
    IsDomain (k ⊗[R13] CoordRing13) := by
  let I_k : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.map (MvPolynomial.map (algebraMap R13 k)) ideal13
  let e1 : k ⊗[R13] CoordRing13 ≃ₐ[k] MvPolynomial (Fin 3) k ⧸ I_k :=
    baseChangeMvQuotEquiv (R := R13) (S := k) 3 ideal13
  have hI : I_k = Ideal.span ({MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (f13Two k),
      MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (s13Two k) *
        MvPolynomial.X (Fin.last 2) - 1} : Set (MvPolynomial (Fin 3) k)) :=
    ideal13_map_eq k
  have hdom3 : IsDomain (MvPolynomial (Fin 3) k ⧸ I_k) := by
    rw [hI]
    exact quotient_fin3_isDomain k (f13Two k) (s13Two k)
      (f13Two_domain_of_D13 k) (f13Two_s13_ne_zero k)
  exact isDomain_of_algEquiv' e1 hdom3

private theorem coord13_tmul_cusp_ne_zero (k : Type*) [Field k] [Algebra R13 k] :
    (1 : k) ⊗ₜ[R13] (Ideal.Quotient.mk ideal13 cuspPoly13) ≠ 0 := by
  let I_k : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.map (MvPolynomial.map (algebraMap R13 k)) ideal13
  let e1 : k ⊗[R13] CoordRing13 ≃ₐ[k] MvPolynomial (Fin 3) k ⧸ I_k :=
    baseChangeMvQuotEquiv (R := R13) (S := k) 3 ideal13
  have hmap : e1 ((1 : k) ⊗ₜ[R13] (Ideal.Quotient.mk ideal13 cuspPoly13)) =
      Ideal.Quotient.mk I_k (MvPolynomial.map (algebraMap R13 k) cuspPoly13) :=
    baseChangeMvQuotEquiv_tmul_mk 3 ideal13 cuspPoly13
  have hnonzero : Ideal.Quotient.mk I_k
      (MvPolynomial.map (algebraMap R13 k) cuspPoly13) ≠ 0 := by
    rw [map_cuspPoly13_eq_rename k]
    change Ideal.Quotient.mk
      (Ideal.map (MvPolynomial.map (algebraMap R13 k)) ideal13)
      (MvPolynomial.rename (Fin.castLE (Nat.le_succ 2)) (cuspPoly13Two k)) ≠ 0
    rw [ideal13_map_eq k]
    exact mk_fin3_ne_zero_of_mk_fin2_ne_zero k (f13Two k) (s13Two k) (cuspPoly13Two k)
      (f13Two_domain_of_D13 k) (f13Two_s13_ne_zero k) (cuspPoly13Two_mk_ne_zero k)
  intro hzero
  have hz : e1 ((1 : k) ⊗ₜ[R13] (Ideal.Quotient.mk ideal13 cuspPoly13)) = 0 := by
    simp [hzero]
  rw [hmap] at hz
  exact hnonzero hz

theorem y1_13_geom_domain (k : Type*) [Field k] [Algebra R13 k] :
    IsDomain (k ⊗[R13] Y1_13_Ring) :=
  tensor_localizationAway_isDomain' (R := R13) (k := k) (A := CoordRing13)
    (coord13_geom_domain k) (Ideal.Quotient.mk ideal13 cuspPoly13)
    (coord13_tmul_cusp_ne_zero k)

theorem y1_13_geom_connected (k : Type*) [Field k] [Algebra R13 k] :
    ConnectedSpace (PrimeSpectrum (k ⊗[R13] Y1_13_Ring)) :=
  primeSpectrum_connectedSpace_of_isDomain' _ (y1_13_geom_domain k)

theorem y1_13_complex_isReduced :
    IsReduced (ℂ ⊗[R13] Y1_13_Ring) :=
  isReduced_of_isDomain' _ (y1_13_geom_domain ℂ)

private theorem y1_13_smooth : Algebra.Smooth R13 Y1_13_Ring := by
  have hstd : Algebra.IsStandardSmooth R13 Y1_13_Ring :=
    (y1_13_isStandardSmoothOfRelativeDimension_one).isStandardSmooth
  have hring : (algebraMap R13 Y1_13_Ring).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  exact RingHom.smooth_algebraMap.mp (RingHom.IsStandardSmooth.smooth hring)

private theorem y1_13_flat : Module.Flat R13 Y1_13_Ring :=
  @Algebra.Smooth.flat R13 Y1_13_Ring _ _ _ y1_13_smooth

private theorem y1_13_finiteType : Algebra.FiniteType R13 Y1_13_Ring :=
  @Algebra.FiniteType.of_finitePresentation R13 Y1_13_Ring _ _ _
    y1_13_smooth.finitePresentation

noncomputable def katzMazurY1Curve_13 : KatzMazurY1Curve 13 where
  CoordRing := Y1_13_Ring
  commRing := inferInstance
  algebra := inferInstance
  smooth := y1_13_smooth
  flat := y1_13_flat
  finiteType := y1_13_finiteType
  reduced_complex := y1_13_complex_isReduced
  geom_connected := fun k _ _ _ => y1_13_geom_connected k

theorem specialize_sq_relation_katzMazur_13
    (F G : Y1_13_Ring)
    (hC : ∀ φ : (ℂ ⊗[R13] Y1_13_Ring) →ₐ[ℂ] ℂ,
      (φ ((1 : ℂ) ⊗ₜ[R13] F)) ^ 2 = φ ((1 : ℂ) ⊗ₜ[R13] G)) :
    F ^ 2 = G :=
  specialize_sq_relation_katzMazur 13 (by norm_num) (by norm_num)
    katzMazurY1Curve_13 F G hC

end Thirteen

end Y1ConnectednessAnd11
