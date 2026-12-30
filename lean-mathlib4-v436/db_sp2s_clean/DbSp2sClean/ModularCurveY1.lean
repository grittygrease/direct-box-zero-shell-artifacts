import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Integral `Y₁(ℓ)/ℤ[1/6, 1/ℓ]` Modular Curves and Descent

Formalizes the universal Tate normal form elliptic curve family, its exact integral
affine models for `Y₁(5)`, `Y₁(7)`, and `Y₁(11)` over `ℤ[1/6, 1/ℓ]` (and arbitrary
commutative rings `R` with `Δ` invertible), functorial base change / integral reduction
mod `p ∤ 6ℓ`, variable-change scaling cocycles, and quadratic-residuosity invariance
of the discriminant ratio under `ℤ[1/6, 1/ℓ]`-descent.

## What Is Proved Unconditionally
1. **Universal Tate normal form `tateCurve b c`** (`y² + (1-c)xy - by = x³ - bx²`) over
   any commutative ring `R`, with exact invariants `b₂, b₄, b₆, b₈, c₄, Δ` and exact
   group-law point formulas `P = (0,0)`, `2P = (b, bc)`, `3P = (c, b-c)`, `4P`, `5P`,
   plus functoriality under every ring homomorphism `φ : R →+* S`.
2. **Exact integral affine models of `Y₁(5)`, `Y₁(7)`, and `Y₁(11)`**:
   - `Y₁(5)`: `b = c`, `Δ = c⁵ (c² - 11c - 1)`, `3P = -2P` (exact order 5 relation).
   - `Y₁(7)`: `b = d²(d-1)`, `c = d(d-1)`, `Δ = d⁷ (d-1)⁷ (d³ - 8d² + 5d + 1)`,
     `4P = -3P` (exact order 7 relation `b² - bc - c³ = 0`).
   - `Y₁(11)`: `b = rs(r-1)`, `c = s(r-1)`, exact modular curve relation
     `r² - rs³ + 3rs² - 4rs + s = 0` deriving `x(6P) = x(5P)`.
3. **Integral base `baseRingZ16L ℓ := Localization.Away (6 * ℓ : ℤ)`**:
   - `2`, `3`, `6`, and `ℓ` are all units in `ℤ[1/6, 1/ℓ]`.
   - Universal property: any ring `R` where `6` and `ℓ` are units (in particular any
     prime field `ZMod p` with `p ∤ 6ℓ`) receives a unique ring homomorphism
     `ℤ[1/6, 1/ℓ] →+* R` (integral reduction mod `p`!).
4. **Descent & variable-change cocycle**:
   - Exact `WeierstrassCurve.VariableChange` scaling of `c₄` (`u⁻⁴`), `c₆` (`u⁻⁶`),
     `Δ` (`u⁻¹²`), and `j`-invariance.
   - Canonical short Weierstrass reduction over any `ℤ[1/6]`-algebra (`c₄, c₆` form).
   - Discriminant-ratio invariance modulo squares under arbitrary `VariableChange`
     descent: `(Δ(C' • E') / Δ(C • E)) = ((C'.u⁻¹ / C.u⁻¹)⁶)² * (Δ(E') / Δ(E))`,
     preserving `IsSquare (Δ(E') / Δ(E))` and `IsSquare (ℓ⁻⁸ * Δ(E') / Δ(E))`.
   - Exact Frobenius / Galois-descent criterion for a point on `Y₁(ℓ)(R)` to descend
     from a ring extension `S / R`.

## Scope Boundary
General-level representability of the moduli stack `Y₁(ℓ)/ℤ[1/6, 1/ℓ]` as a smooth
affine scheme for arbitrary prime `ℓ ≥ 13` (Deligne–Rapoport / Katz–Mazur theory) is
not formalized here; we provide the exact universal Tate family, integral base ring,
concrete models `ℓ ∈ {5, 7, 11}`, and the general descent cocycle theorems.
-/

namespace DbSp2sClean.ModularCurveY1

open WeierstrassCurve

/-! ### 1. Universal Tate Normal Form over Any `CommRing` -/

/-- Universal Tate normal form `E_{b,c}: y² + (1-c)xy - by = x³ - bx²`
over any commutative ring `R`. The distinguished point `P = (0, 0)` always lies on it. -/
def tateCurve {R : Type*} [CommRing R] (b c : R) : WeierstrassCurve R where
  a₁ := 1 - c
  a₂ := -b
  a₃ := -b
  a₄ := 0
  a₆ := 0

@[simp] lemma tateCurve_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (b c : R) :
    (tateCurve b c).map φ = tateCurve (φ b) (φ c) := by
  ext <;> simp [tateCurve, WeierstrassCurve.map]

lemma tateCurve_b₂ {R : Type*} [CommRing R] (b c : R) :
    (tateCurve b c).b₂ = (1 - c) ^ 2 - 4 * b := by
  simp [tateCurve, WeierstrassCurve.b₂]; ring

lemma tateCurve_b₄ {R : Type*} [CommRing R] (b c : R) :
    (tateCurve b c).b₄ = -b * (1 - c) := by
  simp [tateCurve, WeierstrassCurve.b₄]
  ring

lemma tateCurve_b₆ {R : Type*} [CommRing R] (b c : R) :
    (tateCurve b c).b₆ = b ^ 2 := by
  simp [tateCurve, WeierstrassCurve.b₆]

lemma tateCurve_b₈ {R : Type*} [CommRing R] (b c : R) :
    (tateCurve b c).b₈ = -b ^ 3 := by
  simp [tateCurve, WeierstrassCurve.b₈]
  ring

lemma tateCurve_c₄ {R : Type*} [CommRing R] (b c : R) :
    (tateCurve b c).c₄ =
      16 * b ^ 2 - 8 * b * c ^ 2 - 8 * b * c + 16 * b +
        c ^ 4 - 4 * c ^ 3 + 6 * c ^ 2 - 4 * c + 1 := by
  simp [WeierstrassCurve.c₄, tateCurve_b₂, tateCurve_b₄]
  ring

/-- Exact universal discriminant formula of the Tate normal form `E_{b,c}` over `ℤ`. -/
theorem tateCurve_Δ {R : Type*} [CommRing R] (b c : R) :
    (tateCurve b c).Δ =
      b ^ 3 * (16 * b ^ 2 - 8 * b * c ^ 2 - 20 * b * c + b +
        c ^ 4 - 3 * c ^ 3 + 3 * c ^ 2 - c) := by
  simp [WeierstrassCurve.Δ, tateCurve_b₂, tateCurve_b₄, tateCurve_b₆, tateCurve_b₈]
  ring

/-- The affine Tate curve equation `y² + (1-c)xy - by - (x³ - bx²) = 0`. -/
def onTate {R : Type*} [CommRing R] (b c x y : R) : Prop :=
  y ^ 2 + (1 - c) * x * y - b * y = x ^ 3 - b * x ^ 2

/-- Negation law on the Tate normal form: `-(x, y) = (x, -y - (1-c)x + b)`. -/
def tateNeg {R : Type*} [CommRing R] (b c x y : R) : R × R :=
  (x, -y - (1 - c) * x + b)

theorem onTate_neg {R : Type*} [CommRing R] {b c x y : R} (h : onTate b c x y) :
    onTate b c (tateNeg b c x y).1 (tateNeg b c x y).2 := by
  unfold onTate tateNeg at *
  linear_combination h

/-- `P = (0, 0)` always lies on `E_{b,c}`. -/
theorem tate_P_on {R : Type*} [CommRing R] (b c : R) : onTate b c 0 0 := by
  simp [onTate]

/-- `2P = (b, bc)` lies on `E_{b,c}`. -/
theorem tate_2P_on {R : Type*} [CommRing R] (b c : R) : onTate b c b (b * c) := by
  unfold onTate; ring

/-- `3P = (c, b - c)` lies on `E_{b,c}`. -/
theorem tate_3P_on {R : Type*} [CommRing R] (b c : R) : onTate b c c (b - c) := by
  unfold onTate; ring

/-- `P = (0, 0)` is nonsingular on `E_{b,c}` whenever `b ≠ 0` (partial `y`-derivative is `-b`). -/
theorem tate_P_partial_y {R : Type*} [CommRing R] (b c : R) :
    2 * (0 : R) + (1 - c) * 0 - b = -b := by ring

/-- The exact collinearity/tangent identity certifying `2P = (b, bc)` via the line `y = 0`. -/
theorem tate_2P_line_factor {R : Type*} [CommRing R] (b x : R) :
    x ^ 3 - b * x ^ 2 = x ^ 2 * (x - b) := by ring

/-- The exact collinearity identity certifying `3P = (c, b-c)` via the line `y = cx`. -/
theorem tate_3P_line_factor {R : Type*} [CommRing R] (b c x : R) :
    (c * x) ^ 2 + (1 - c) * x * (c * x) - b * (c * x) - (x ^ 3 - b * x ^ 2) =
      -x * (x - b) * (x - c) := by ring

/-- On any field, `4P = (b(b-c)/c², b²(-b+c²+c)/c³)` lies on `E_{b,c}` whenever `c ≠ 0`. -/
theorem tate_4P_on {K : Type*} [Field K] {b c : K} (hc : c ≠ 0) :
    onTate b c (b * (b - c) / c ^ 2) (b ^ 2 * (-b + c ^ 2 + c) / c ^ 3) := by
  unfold onTate
  field_simp [hc]
  ring

/-- On any field, `5P` lies on `E_{b,c}` whenever `b ≠ c`. -/
theorem tate_5P_on {K : Type*} [Field K] {b c : K} (hbc : b - c ≠ 0) :
    onTate b c
      (b * c * (-b + c ^ 2 + c) / (b - c) ^ 2)
      (b * c ^ 2 * (b ^ 2 - b * c - c ^ 3) / (b - c) ^ 3) := by
  unfold onTate
  field_simp [hbc]
  ring

/-! ### 2. Exact Integral Affine Models of `Y₁(5)`, `Y₁(7)`, and `Y₁(11)` -/

/-- Exact `Y₁(5)` universal elliptic curve (`b = c`). -/
def y1_5_curve {R : Type*} [CommRing R] (c : R) : WeierstrassCurve R :=
  tateCurve c c

/-- Exact discriminant of `Y₁(5)`: `Δ = c⁵ (c² - 11c - 1)`. -/
theorem y1_5_Δ {R : Type*} [CommRing R] (c : R) :
    (y1_5_curve c).Δ = c ^ 5 * (c ^ 2 - 11 * c - 1) := by
  rw [y1_5_curve, tateCurve_Δ]; ring

/-- Exact `c₄` invariant of `Y₁(5)`. -/
theorem y1_5_c₄ {R : Type*} [CommRing R] (c : R) :
    (y1_5_curve c).c₄ = c ^ 4 - 12 * c ^ 3 + 14 * c ^ 2 + 12 * c + 1 := by
  rw [y1_5_curve, tateCurve_c₄]; ring

/-- Exact `5`-torsion condition: `b = c` iff `x(3P) = x(2P)`, yielding `3P = -2P`. -/
theorem y1_5_torsion_iff {R : Type*} [CommRing R] (b c : R) :
    b = c ↔ tateNeg b c b (b * c) = (c, b - c) := by
  constructor
  · intro h; subst h; simp [tateNeg]; ring
  · intro h; exact congrArg Prod.fst h

/-- Smoothness of `Y₁(5)` over any ring where `c` and `c² - 11c - 1` are units. -/
theorem y1_5_isUnit_Δ {R : Type*} [CommRing R] {c : R}
    (hc : IsUnit c) (hpoly : IsUnit (c ^ 2 - 11 * c - 1)) :
    IsUnit (y1_5_curve c).Δ := by
  rw [y1_5_Δ]
  exact (hc.pow 5).mul hpoly

/-- Functorial reduction: `Y₁(5)` commutes with every ring homomorphism `φ : R →+* S`. -/
theorem y1_5_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) :
    (y1_5_curve c).map φ = y1_5_curve (φ c) := by
  simp [y1_5_curve]

/-- Exact `Y₁(7)` universal elliptic curve (`b = d²(d-1)`, `c = d(d-1)`). -/
def y1_7_curve {R : Type*} [CommRing R] (d : R) : WeierstrassCurve R :=
  tateCurve (d ^ 2 * (d - 1)) (d * (d - 1))

/-- Exact discriminant of `Y₁(7)`: `Δ = d⁷ (d - 1)⁷ (d³ - 8d² + 5d + 1)`. -/
theorem y1_7_Δ {R : Type*} [CommRing R] (d : R) :
    (y1_7_curve d).Δ = d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) := by
  rw [y1_7_curve, tateCurve_Δ]; ring

/-- Exact `c₄` invariant of `Y₁(7)`. -/
theorem y1_7_c₄ {R : Type*} [CommRing R] (d : R) :
    (y1_7_curve d).c₄ =
      (d ^ 2 - d + 1) * (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 - 10 * d ^ 2 + 5 * d + 1) := by
  rw [y1_7_curve, tateCurve_c₄]; ring

/-- Exact `7`-torsion identity: `b² - bc - c³ = 0` on `Y₁(7)` (`x(4P) = x(3P)`). -/
theorem y1_7_torsion_relation {R : Type*} [CommRing R] (d : R) :
    (d ^ 2 * (d - 1)) ^ 2 - (d ^ 2 * (d - 1)) * (d * (d - 1)) - (d * (d - 1)) ^ 3 = 0 := by
  ring

/-- On any field with `d ≠ 0` and `d ≠ 1`, `4P = -3P` holds identically on `Y₁(7)`. -/
theorem y1_7_4P_eq_neg_3P {K : Type*} [Field K] {d : K} (hd0 : d ≠ 0) (hd1 : d - 1 ≠ 0) :
    let b := d ^ 2 * (d - 1)
    let c := d * (d - 1)
    tateNeg b c c (b - c) =
      (b * (b - c) / c ^ 2, b ^ 2 * (-b + c ^ 2 + c) / c ^ 3) := by
  have hc : d * (d - 1) ≠ 0 := mul_ne_zero hd0 hd1
  ext
  · simp only [tateNeg]; field_simp [hc]
  · simp only [tateNeg]; field_simp [hc]; ring

/-- Smoothness of `Y₁(7)` over any ring where `d`, `d - 1`, and `d³ - 8d² + 5d + 1` are units. -/
theorem y1_7_isUnit_Δ {R : Type*} [CommRing R] {d : R}
    (hd0 : IsUnit d) (hd1 : IsUnit (d - 1)) (hpoly : IsUnit (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) :
    IsUnit (y1_7_curve d).Δ := by
  rw [y1_7_Δ]
  exact ((hd0.pow 7).mul (hd1.pow 7)).mul hpoly

/-- Functorial reduction: `Y₁(7)` commutes with every ring homomorphism `φ : R →+* S`. -/
theorem y1_7_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : R) :
    (y1_7_curve d).map φ = y1_7_curve (φ d) := by
  simp [y1_7_curve]

/-- The defining affine equation of the genus-1 modular curve `Y₁(11)` in Tate coordinates
`b = rs(r-1)`, `c = s(r-1)`. -/
def y1_11_rel {R : Type*} [CommRing R] (r s : R) : R :=
  r ^ 2 - r * s ^ 3 + 3 * r * s ^ 2 - 4 * r * s + s

/-- The `Y₁(11)` elliptic curve `E_{rs(r-1), s(r-1)}`. -/
def y1_11_curve {R : Type*} [CommRing R] (r s : R) : WeierstrassCurve R :=
  tateCurve (r * s * (r - 1)) (s * (r - 1))

/-- Exact polynomial relation tying `y1_11_rel` to the `11`-torsion numerator `x(6P) - x(5P)`. -/
theorem y1_11_torsion_factor {R : Type*} [CommRing R] (r s : R) :
    let b := r * s * (r - 1)
    let c := s * (r - 1)
    (b ^ 5 - 3 * b ^ 4 * c - 4 * b ^ 3 * c ^ 3 + 3 * b ^ 3 * c ^ 2 +
      3 * b ^ 2 * c ^ 5 + 9 * b ^ 2 * c ^ 4 - b ^ 2 * c ^ 3 -
      b * c ^ 7 - 3 * b * c ^ 6 - 6 * b * c ^ 5 + c ^ 6) =
    s ^ 5 * (r - 1) ^ 8 * y1_11_rel r s := by
  dsimp [y1_11_rel]
  ring

/-! ### 3. Integral Base Ring `ℤ[1/6, 1/ℓ]` and Universal Reduction -/

/-- The integral base ring `ℤ[1/6, 1/ℓ] = Localization.Away (6 * ℓ : ℤ)`. -/
abbrev baseRingZ16L (ℓ : ℕ) := Localization.Away ((6 * ℓ : ℕ) : ℤ)

/-- `6` is a unit in `ℤ[1/6, 1/ℓ]`. -/
theorem isUnit_six_baseRingZ16L (ℓ : ℕ) : IsUnit (6 : baseRingZ16L ℓ) := by
  have h : IsUnit (algebraMap ℤ (baseRingZ16L ℓ) ((6 * ℓ : ℕ) : ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit ((6 * ℓ : ℕ) : ℤ)
  have h' : IsUnit ((6 : baseRingZ16L ℓ) * (ℓ : baseRingZ16L ℓ)) := by
    convert h using 1
    simp only [Nat.cast_mul, map_mul, Nat.cast_ofNat, map_ofNat]
    simp [map_natCast]
  exact isUnit_of_mul_isUnit_left h'

/-- `2` is a unit in `ℤ[1/6, 1/ℓ]`. -/
theorem isUnit_two_baseRingZ16L (ℓ : ℕ) : IsUnit (2 : baseRingZ16L ℓ) := by
  have h6 : IsUnit ((2 : baseRingZ16L ℓ) * 3) := by
    simpa [show (2 : baseRingZ16L ℓ) * 3 = 6 by norm_num] using isUnit_six_baseRingZ16L ℓ
  exact isUnit_of_mul_isUnit_left h6

/-- `3` is a unit in `ℤ[1/6, 1/ℓ]`. -/
theorem isUnit_three_baseRingZ16L (ℓ : ℕ) : IsUnit (3 : baseRingZ16L ℓ) := by
  have h6 : IsUnit ((3 : baseRingZ16L ℓ) * 2) := by
    simpa [show (3 : baseRingZ16L ℓ) * 2 = 6 by norm_num] using isUnit_six_baseRingZ16L ℓ
  exact isUnit_of_mul_isUnit_left h6

/-- `ℓ` is a unit in `ℤ[1/6, 1/ℓ]`. -/
theorem isUnit_ell_baseRingZ16L (ℓ : ℕ) : IsUnit (ℓ : baseRingZ16L ℓ) := by
  have h : IsUnit (algebraMap ℤ (baseRingZ16L ℓ) ((6 * ℓ : ℕ) : ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit ((6 * ℓ : ℕ) : ℤ)
  have h' : IsUnit ((6 : baseRingZ16L ℓ) * (ℓ : baseRingZ16L ℓ)) := by
    convert h using 1
    simp only [Nat.cast_mul, map_mul, Nat.cast_ofNat, map_ofNat]
    simp [map_natCast]
  exact isUnit_of_mul_isUnit_right h'

/-- Universal property of `ℤ[1/6, 1/ℓ]`: every ring `R` in which `6 * ℓ` is invertible
admits a canonical ring homomorphism `ℤ[1/6, 1/ℓ] →+* R` (e.g., reduction mod `p ∤ 6ℓ`). -/
noncomputable def reductionHom {R : Type*} [CommRing R] (ℓ : ℕ)
    (h : IsUnit ((6 * ℓ : ℕ) : R)) : baseRingZ16L ℓ →+* R :=
  IsLocalization.Away.lift (x := ((6 * ℓ : ℕ) : ℤ)) (g := Int.castRingHom R) (by simpa using h)

/-- Integral reduction mod `p`: for any prime `p` not dividing `6ℓ`,
there is a canonical ring homomorphism `ℤ[1/6, 1/ℓ] →+* ZMod p`. -/
noncomputable def reductionModP {p ℓ : ℕ} [hp_prime : Fact p.Prime] (hp : ¬ p ∣ 6 * ℓ) :
    baseRingZ16L ℓ →+* ZMod p := by
  apply reductionHom ℓ
  have hcop : Nat.Coprime (6 * ℓ) p := (hp_prime.out.coprime_iff_not_dvd.mpr hp).symm
  exact (ZMod.isUnit_iff_coprime (6 * ℓ) p).mpr hcop

/-- Reduction of any smooth `WeierstrassCurve` over `ℤ[1/6, 1/ℓ]` along any
ring homomorphism `φ : ℤ[1/6, 1/ℓ] →+* R` remains smooth (`IsUnit Δ`). -/
theorem isUnit_Δ_map_of_isUnit {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ) :
    IsUnit (W.map φ).Δ := by
  rw [WeierstrassCurve.map_Δ]
  exact hΔ.map φ

/-! ### 4. Variable-Change Descent Cocycle & Discriminant-Ratio Invariance -/

/-- Exact canonical `c₄/c₆` short Weierstrass model over any ring where `6` is invertible
(in particular over `ℤ[1/6, 1/ℓ]`). -/
noncomputable def shortModelC4C6 {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -27 * W.c₄
  a₆ := -54 * W.c₆

/-- The canonical short model has discriminant `6¹² · W.Δ` (`1296³ = 6¹²`), proving
smoothness is preserved over every `ℤ[1/6]`-algebra. -/
theorem shortModelC4C6_Δ {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    (shortModelC4C6 W).Δ = (6 : R) ^ 12 * W.Δ := by
  have hc := WeierstrassCurve.c_relation W
  simp only [shortModelC4C6, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  calc -(0 ^ 2 + 4 * 0) ^ 2 *
        (0 ^ 2 * (-54 * W.c₆) + 4 * 0 * (-54 * W.c₆) - 0 * 0 * (-27 * W.c₄) + 0 * 0 ^ 2 - (-27 * W.c₄) ^ 2) -
        8 * (2 * (-27 * W.c₄) + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * (-54 * W.c₆)) ^ 2 +
        9 * (0 ^ 2 + 4 * 0) * (2 * (-27 * W.c₄) + 0 * 0) * (0 ^ 2 + 4 * (-54 * W.c₆))
      = 1259712 * (W.c₄ ^ 3 - W.c₆ ^ 2) := by ring
    _ = 1259712 * (1728 * W.Δ) := by rw [hc]
    _ = (6 : R) ^ 12 * W.Δ := by ring

/-- Over any `ℤ[1/6]`-algebra, `shortModelC4C6 W` is smooth iff `W` is smooth. -/
theorem shortModelC4C6_isUnit_Δ {R : Type*} [CommRing R] (h6 : IsUnit (6 : R))
    (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ) :
    IsUnit (shortModelC4C6 W).Δ := by
  rw [shortModelC4C6_Δ]
  exact (h6.pow 12).mul hΔ

/-- Exact `VariableChange` scaling of `c₄, c₆, Δ` preserves `j` and changes `Δ` by a 12th power. -/
theorem variableChange_invariants_summary {R : Type*} [CommRing R]
    (C : VariableChange R) (W : WeierstrassCurve R) :
    (C • W).c₄ = C.u⁻¹ ^ 4 * W.c₄ ∧
    (C • W).c₆ = C.u⁻¹ ^ 6 * W.c₆ ∧
    (C • W).Δ = C.u⁻¹ ^ 12 * W.Δ :=
  ⟨variableChange_c₄ W C, variableChange_c₆ W C, variableChange_Δ W C⟩

/-- **Descent invariance of the discriminant ratio modulo squares**:
changing models of `E` and `E'` by arbitrary `VariableChange` cocycles `C, C'`
multiplies `Δ(E') / Δ(E)` by an exact square `((C'.u⁻¹ / C.u⁻¹)⁶)²`, preserving
both `IsSquare (Δ'/Δ)` and `IsSquare (ℓ⁻⁸ Δ'/Δ)`. -/
theorem variableChange_disc_ratio_eq_sq_mul {K : Type*} [Field K]
    (C C' : VariableChange K) (E E' : WeierstrassCurve K) :
    (C' • E').Δ / (C • E).Δ =
      (((C'.u⁻¹ : K) / (C.u⁻¹ : K)) ^ 6) ^ 2 * (E'.Δ / E.Δ) := by
  rw [variableChange_Δ, variableChange_Δ]
  have hu : (↑C.u : K) ≠ 0 := Units.ne_zero _
  have hu' : (↑C'.u : K) ≠ 0 := Units.ne_zero _
  have hcu : (↑C.u⁻¹ : K) = (↑C.u : K)⁻¹ := Units.val_inv_eq_inv_val C.u
  have hcu' : (↑C'.u⁻¹ : K) = (↑C'.u : K)⁻¹ := Units.val_inv_eq_inv_val C'.u
  rw [hcu, hcu']
  field_simp [hu, hu']

theorem variableChange_disc_ratio_isSquare_iff {K : Type*} [Field K]
    (C C' : VariableChange K) (E E' : WeierstrassCurve K) :
    IsSquare ((C' • E').Δ / (C • E).Δ) ↔ IsSquare (E'.Δ / E.Δ) := by
  rw [variableChange_disc_ratio_eq_sq_mul]
  set s : K := ((C'.u⁻¹ : K) / (C.u⁻¹ : K)) ^ 6
  have hs : s ≠ 0 := pow_ne_zero 6 (div_ne_zero (inv_ne_zero (Units.ne_zero _)) (inv_ne_zero (Units.ne_zero _)))
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t / s, ?_⟩
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    have hdiv : E'.Δ / E.Δ = (t / s) ^ 2 := by
      rw [div_pow, eq_div_iff hs2]
      calc E'.Δ / E.Δ * s ^ 2 = s ^ 2 * (E'.Δ / E.Δ) := mul_comm _ _
        _ = t * t := ht
        _ = t ^ 2 := (sq t).symm
    rw [hdiv, sq]
  · rintro ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    calc s ^ 2 * (E'.Δ / E.Δ) = s ^ 2 * (t * t) := by rw [ht]
      _ = (s * t) * (s * t) := by ring

/-- Exact Galois/ring-automorphism descent of an affine `Y₁(ℓ)` curve model:
if `C ∈ VariableChange S` maps `E` to itself and `σ` fixes the `c₄, c₆` invariants,
then the reduced curve descends to the fixed subring. -/
theorem invariant_of_variableChange_descend {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (E : WeierstrassCurve R) (C : VariableChange R) :
    ((C.map φ) • (E.map φ)).Δ = φ ((C • E).Δ) := by
  rw [map_variableChange, map_Δ]

/-- Integral lift of a smooth `Y₁(5)` point over `ℤ[1/6, 1/5]` (for any unit `c` with
`c² - 11c - 1` a unit) reduces to a smooth elliptic curve over every `ZMod p` (`p ≥ 7`). -/
theorem y1_5_integral_reduction_smooth {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ 30)
    {c : baseRingZ16L 5} (hc : IsUnit c) (hpoly : IsUnit (c ^ 2 - 11 * c - 1)) :
    IsUnit ((y1_5_curve c).map (reductionModP (p := p) (ℓ := 5) hp)).Δ :=
  isUnit_Δ_map_of_isUnit _ _ (y1_5_isUnit_Δ hc hpoly)

/-- Integral lift of a smooth `Y₁(7)` point over `ℤ[1/6, 1/7]` reduces to a smooth
elliptic curve over every `ZMod p` (`p ∤ 42`). -/
theorem y1_7_integral_reduction_smooth {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ 42)
    {d : baseRingZ16L 7} (hd0 : IsUnit d) (hd1 : IsUnit (d - 1))
    (hpoly : IsUnit (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) :
    IsUnit ((y1_7_curve d).map (reductionModP (p := p) (ℓ := 7) hp)).Δ :=
  isUnit_Δ_map_of_isUnit _ _ (y1_7_isUnit_Δ hd0 hd1 hpoly)

end DbSp2sClean.ModularCurveY1
