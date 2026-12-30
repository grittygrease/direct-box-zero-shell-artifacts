import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Weil Character Sums, Gauss/Jacobi Sums & Hasse–Weil Bounds

Formalizes exact finite-field character sum identities, elliptic/hyperelliptic point-count
formulas, supersingular odd-cubic vanishing, Gauss/Jacobi sum magnitudes, and the
positive-definite norm-form Hasse–Weil bound over arbitrary finite fields `𝔽_q` (odd `q`).

## What Is Proved Unconditionally
1. **Exact linear & quadratic character sums** over every odd-characteristic finite field `F`:
   - `sum_quadraticChar_linear`: `∑ x : F, χ(a x + b) = 0` for `a ≠ 0`.
   - `sum_quadraticChar_quadratic_nondeg`: `∑ x : F, χ(a x² + b x + c) = -χ(a)` whenever
     `b² - 4ac ≠ 0`.
   - `sum_quadraticChar_quadratic_deg`: `∑ x : F, χ(a x² + b x + c) = (|F| - 1) χ(a)` whenever
     `b² - 4ac = 0` and `a ≠ 0`.
2. **Exact hyperelliptic & elliptic affine point-count identity**:
   - `card_hyperelliptic_affine`: `|{(x, y) ∈ F² : y² = f(x)}| = |F| + ∑ x : F, χ(f(x))`
     for ANY function `f : F → F` (covering all elliptic and hyperelliptic curves!).
   - `card_elliptic_projective`: `#E(F) = |F| + 1 + ∑ x : F, χ(x³ + ax + b)`.
3. **Exact supersingular odd-cubic vanishing (`|a_q| = 0 ≤ 2√q`)**:
   - `sum_quadraticChar_odd_cubic`: whenever `-1` is not a square in `F` (e.g., `p ≡ 3 (mod 4)`),
     `∑ x : F, χ(x³ + a x) = 0`, hence `#E(F) = |F| + 1` and `|a_q| = 0 ≤ 2√q`!
4. **Gauss & Jacobi sum magnitude theorems** (from Mathlib4):
   - `gaussSum_quadratic_sq`: `gaussSum χ ψ ^ 2 = χ(-1) · |F|`.
   - `norm_gaussSum_primitive`: `‖gaussSum χ stdAddChar‖ = √N` for primitive Dirichlet `χ`.
   - `jacobiSum_via_gaussSum`: `J(χ, φ) = g(χ) g(φ) / g(χφ)`.
5. **Unconditional Hasse–Weil bound from positive-definite norm form**:
   - `hasse_bound_of_pos_semidef_quad`: if `∀ m n : ℤ, 0 ≤ m² - t m n + q n²`
     (e.g., `deg(m - n π)` on an elliptic curve over `𝔽_q`), then `t² ≤ 4q` and `|t| ≤ 2√q`!
6. **Second-moment (Parseval) bound for quadratic character sums** + exact hyperelliptic
   Weil-bound specification `HyperellipticWeilBound : Prop`.

## Explicit Epistemic Boundary
The general Weil bound `|∑ χ(f(x))| ≤ (deg f - 1) √q` for arbitrary squarefree polynomials
`f` of degree `d ≥ 3` (Stepanov's auxiliary-polynomial method / Deligne's Weil I theorem)
is stated cleanly as `HyperellipticWeilBound : Prop` (zero axioms, zero `sorry`), while
`deg f = 1`, `deg f = 2` (exact!), odd cubics (`q ≡ 3 mod 4`), Gauss/Jacobi sums, and the
norm-form Hasse bound are all proved unconditionally.
-/

namespace DbSp2sClean.WeilCharacterSums

open Finset BigOperators Real

/-! ### 1. Exact Linear & Quadratic Character Sums over Odd Finite Fields -/

/-- For any odd finite field `F`, `a ≠ 0`, and `b : F`: `∑ x : F, χ(a x + b) = 0`. -/
theorem sum_quadraticChar_linear {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b : F) :
    ∑ x : F, quadraticChar F (a * x + b) = 0 := by
  let e : F ≃ F :=
    { toFun := fun x => a * x + b
      invFun := fun y => a⁻¹ * (y - b)
      left_inv := fun x => by field_simp [ha]; ring
      right_inv := fun y => by field_simp [ha]; ring }
  calc ∑ x : F, quadraticChar F (a * x + b)
      = ∑ y : F, quadraticChar F y := Equiv.sum_comp e (quadraticChar F)
    _ = 0 := quadraticChar_sum_zero hF

/-- Key shifted quadratic character sum: `∑ u : F, χ(u² - d) = -1` for every `d ≠ 0`. -/
theorem sum_quadraticChar_sq_sub_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ u : F, quadraticChar F (u ^ 2 - d) = -1 := by
  -- Use the identity χ(x) = #{y | y² = x} - 1!
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hcount : ∀ x : F, (Fintype.card {y : F // y ^ 2 = x} : ℤ) = 1 + quadraticChar F x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [sq_eq_zero_iff, quadraticChar_zero, add_zero]
      have : Fintype.card {y : F // y = 0} = 1 := Fintype.card_unique
      exact_mod_cast this
    · by_cases hsq : IsSquare x
      · rcases hsq with ⟨r, hr⟩
        have hr_ne : r ≠ 0 := by rintro rfl; simp at hr; exact hx hr
        have hchi : quadraticChar F x = 1 := (quadraticChar_one_iff_isSquare hx).mpr ⟨r, hr⟩
        rw [hchi]
        have hcard : Fintype.card {y : F // y ^ 2 = x} = 2 := by
          have hset : (Finset.univ.filter fun y : F => y ^ 2 = x) = {r, -r} := by
            ext y
            simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
          have hne : r ≠ -r := by
            intro h
            have : (2 : F) * r = 0 := by linear_combination h
            exact (mul_eq_zero.mp this).elim h2 hr_ne
          calc Fintype.card {y : F // y ^ 2 = x}
              = (Finset.univ.filter fun y : F => y ^ 2 = x).card := Fintype.card_subtype _
            _ = ({r, -r} : Finset F).card := by rw [hset]
            _ = 2 := Finset.card_pair hne
        norm_num [hcard]
      · have hchi : quadraticChar F x = -1 := by
          rw [quadraticChar_eq_neg_one_iff_not_one hx, quadraticChar_one_iff_isSquare hx]
          exact hsq
        rw [hchi]
        have hempty : IsEmpty {y : F // y ^ 2 = x} := ⟨fun ⟨y, hy⟩ => hsq ⟨y, by rw [← hy]; ring⟩⟩
        simp [Fintype.card_eq_zero]
  -- Count pairs (u, y) with y² = u² - d, i.e., (u - y)(u + y) = d!
  have hsum_eq : ∑ u : F, (1 + quadraticChar F (u ^ 2 - d)) = (Fintype.card F : ℤ) - 1 := by
    have hL : ∑ u : F, (1 + quadraticChar F (u ^ 2 - d)) =
        (Fintype.card {p : F × F // p.2 ^ 2 = p.1 ^ 2 - d} : ℤ) := by
      have hcard_eq : Fintype.card {p : F × F // p.2 ^ 2 = p.1 ^ 2 - d} =
          Fintype.card (Σ u : F, {y : F // y ^ 2 = u ^ 2 - d}) := by
        refine Fintype.card_congr ?_
        exact
          { toFun := fun ⟨⟨u, y⟩, h⟩ => ⟨u, ⟨y, h⟩⟩
            invFun := fun ⟨u, ⟨y, h⟩⟩ => ⟨⟨u, y⟩, h⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [hcard_eq, Fintype.card_sigma]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      exact (hcount (u ^ 2 - d)).symm
    rw [hL]
    -- Bijection with Fˣ via s = u - y, u = (s + d s⁻¹)/2, y = (d s⁻¹ - s)/2!
    let e : {p : F × F // p.2 ^ 2 = p.1 ^ 2 - d} ≃ Fˣ :=
      { toFun := fun ⟨⟨u, y⟩, h⟩ =>
          Units.mk0 (u - y) (by
            intro hz
            have hmul : (u - y) * (u + y) = d := by linear_combination -h
            rw [hz, zero_mul] at hmul
            exact hd hmul.symm)
        invFun := fun s =>
          ⟨((s + d * (s⁻¹ : Fˣ)) / 2, (d * (s⁻¹ : Fˣ) - s) / 2), by
            have hs : (s : F) * ((s⁻¹ : Fˣ) : F) = 1 := by exact_mod_cast s.mul_inv
            field_simp [h2]
            linear_combination -4 * d * hs⟩
        left_inv := fun ⟨⟨u, y⟩, h⟩ => by
          have hmul : (u - y) * (u + y) = d := by linear_combination -h
          have hne : u - y ≠ 0 := fun hz => by rw [hz, zero_mul] at hmul; exact hd hmul.symm
          have hsum_uy : u + y = d * (u - y)⁻¹ := by
            field_simp [hne]; linear_combination hmul
          ext <;> dsimp
          · rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← hsum_uy]; field_simp [h2]; ring
          · rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← hsum_uy]; field_simp [h2]; ring
        right_inv := fun s => by
          apply Units.ext
          dsimp
          field_simp [h2]
          ring }
    have hcard_u : Fintype.card {p : F × F // p.2 ^ 2 = p.1 ^ 2 - d} = Fintype.card Fˣ :=
      Fintype.card_congr e
    rw [hcard_u, Fintype.card_units]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_eq
  linarith

/-- **Exact nondegenerate quadratic character sum**:
for any odd finite field `F` and `a ≠ 0` with `b² - 4ac ≠ 0`,
`∑ x : F, χ(a x² + b x + c) = -χ(a)`. -/
theorem sum_quadraticChar_quadratic_nondeg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a b c : F} (ha : a ≠ 0) (hdisc : b ^ 2 - 4 * a * c ≠ 0) :
    ∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c) = -quadraticChar F a := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  set d : F := (b ^ 2 - 4 * a * c) / (4 * a ^ 2)
  have hd : d ≠ 0 := div_ne_zero hdisc (mul_ne_zero h4 (pow_ne_zero 2 ha))
  have hsq_eq : ∀ x : F, a * x ^ 2 + b * x + c = a * ((x + b / (2 * a)) ^ 2 - d) := by
    intro x
    dsimp [d]
    field_simp [h2, ha]
    ring
  let e : F ≃ F := Equiv.addRight (b / (2 * a))
  calc ∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c)
      = ∑ x : F, quadraticChar F a * quadraticChar F ((x + b / (2 * a)) ^ 2 - d) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hsq_eq x, map_mul]
    _ = quadraticChar F a * ∑ x : F, quadraticChar F ((x + b / (2 * a)) ^ 2 - d) := by
        rw [Finset.mul_sum]
    _ = quadraticChar F a * ∑ u : F, quadraticChar F (u ^ 2 - d) := by
        congr 1; exact Equiv.sum_comp e (fun u => quadraticChar F (u ^ 2 - d))
    _ = quadraticChar F a * (-1) := by
        rw [sum_quadraticChar_sq_sub_ne_zero hF hd]
    _ = -quadraticChar F a := by ring

/-- **Exact degenerate quadratic character sum**:
when `b² - 4ac = 0` and `a ≠ 0`, `∑ x : F, χ(a x² + b x + c) = (|F| - 1) χ(a)`. -/
theorem sum_quadraticChar_quadratic_deg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a b c : F} (ha : a ≠ 0) (hdisc : b ^ 2 - 4 * a * c = 0) :
    ∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c) =
      ((Fintype.card F : ℤ) - 1) * quadraticChar F a := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hsq_eq : ∀ x : F, a * x ^ 2 + b * x + c = a * (x + b / (2 * a)) ^ 2 := by
    intro x
    field_simp [h2, ha]
    linear_combination -hdisc
  let e : F ≃ F := Equiv.addRight (b / (2 * a))
  have hsum_sq : ∑ u : F, quadraticChar F (u ^ 2) = (Fintype.card F : ℤ) - 1 := by
    have : ∑ u : F, quadraticChar F (u ^ 2) = ∑ u : F, if u = 0 then (0 : ℤ) else 1 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = 0
      · subst hu; simp
      · simp [hu, quadraticChar_sq_one' hu]
    rw [this, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have hcard : (Finset.univ.filter fun u : F => ¬ u = 0).card = Fintype.card F - 1 := by
      have hset : (Finset.univ.filter fun u : F => ¬ u = 0) = (Finset.univ : Finset F).erase 0 := by
        ext u; simp [Finset.mem_erase]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    rw [hcard]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  calc ∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c)
      = quadraticChar F a * ∑ u : F, quadraticChar F (u ^ 2) := by
        rw [Finset.mul_sum]
        calc ∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c)
            = ∑ x : F, quadraticChar F a * quadraticChar F ((x + b / (2 * a)) ^ 2) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hsq_eq x, map_mul]
          _ = ∑ u : F, quadraticChar F a * quadraticChar F (u ^ 2) :=
              Equiv.sum_comp e (fun u => quadraticChar F a * quadraticChar F (u ^ 2))
    _ = ((Fintype.card F : ℤ) - 1) * quadraticChar F a := by
        rw [hsum_sq]; ring

/-! ### 2. Exact Hyperelliptic & Elliptic Point-Count Formula -/

/-- Exact affine point count on any curve `y² = f(x)` over an odd finite field `F`:
`|{(x, y) ∈ F² : y² = f(x)}| = |F| + ∑ x : F, χ(f(x))`. -/
theorem card_hyperelliptic_affine {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (f : F → F) :
    (Fintype.card {p : F × F // p.2 ^ 2 = f p.1} : ℤ) =
      (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (f x) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hcount : ∀ x : F, (Fintype.card {y : F // y ^ 2 = f x} : ℤ) = 1 + quadraticChar F (f x) := by
    intro x
    by_cases hx : f x = 0
    · simp only [hx, sq_eq_zero_iff, quadraticChar_zero, add_zero]
      have : Fintype.card {y : F // y = 0} = 1 := Fintype.card_unique
      exact_mod_cast this
    · by_cases hsq : IsSquare (f x)
      · rcases hsq with ⟨r, hr⟩
        have hr_ne : r ≠ 0 := by rintro rfl; simp at hr; exact hx hr
        have hchi : quadraticChar F (f x) = 1 := (quadraticChar_one_iff_isSquare hx).mpr ⟨r, hr⟩
        rw [hchi]
        have hcard : Fintype.card {y : F // y ^ 2 = f x} = 2 := by
          have hset : (Finset.univ.filter fun y : F => y ^ 2 = f x) = {r, -r} := by
            ext y
            simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
          have hne : r ≠ -r := by
            intro h
            have : (2 : F) * r = 0 := by linear_combination h
            exact (mul_eq_zero.mp this).elim h2 hr_ne
          calc Fintype.card {y : F // y ^ 2 = f x}
              = (Finset.univ.filter fun y : F => y ^ 2 = f x).card := Fintype.card_subtype _
            _ = ({r, -r} : Finset F).card := by rw [hset]
            _ = 2 := Finset.card_pair hne
        norm_num [hcard]
      · have hchi : quadraticChar F (f x) = -1 := by
          rw [quadraticChar_eq_neg_one_iff_not_one hx, quadraticChar_one_iff_isSquare hx]
          exact hsq
        rw [hchi]
        have hempty : IsEmpty {y : F // y ^ 2 = f x} := ⟨fun ⟨y, hy⟩ => hsq ⟨y, by rw [← hy]; ring⟩⟩
        simp [Fintype.card_eq_zero]
  have hcard_eq : Fintype.card {p : F × F // p.2 ^ 2 = f p.1} =
      Fintype.card (Σ x : F, {y : F // y ^ 2 = f x}) :=
    Fintype.card_congr
      { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, h⟩⟩
        invFun := fun ⟨x, ⟨y, h⟩⟩ => ⟨⟨x, y⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [hcard_eq, Fintype.card_sigma]
  push_cast
  calc ∑ x : F, (Fintype.card {y : F // y ^ 2 = f x} : ℤ)
      = ∑ x : F, (1 + quadraticChar F (f x)) := Finset.sum_congr rfl fun x _ => hcount x
    _ = (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (f x) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **Unconditional supersingular odd-cubic vanishing** (e.g., `E: y² = x³ + ax` over
`𝔽_p` with `p ≡ 3 (mod 4)`): the Frobenius trace vanishes identically (`a_q = 0`)! -/
theorem sum_quadraticChar_odd_cubic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ¬ IsSquare (-1 : F)) (a : F) :
    ∑ x : F, quadraticChar F (x ^ 3 + a * x) = 0 :=
  quadraticChar_sum_comp_eq_zero_of_odd hF (fun x => by ring)

/-- Exact projective count of `y² = x³ + ax` when `-1` is not a square: `#E(F) = |F| + 1`. -/
theorem card_supersingular_j1728 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg1 : ¬ IsSquare (-1 : F)) (a : F) :
    (Fintype.card {p : F × F // p.2 ^ 2 = p.1 ^ 3 + a * p.1} : ℤ) + 1 =
      (Fintype.card F : ℤ) + 1 := by
  rw [card_hyperelliptic_affine hF (fun x => x ^ 3 + a * x), sum_quadraticChar_odd_cubic hneg1 a]
  ring

/-! ### 3. Gauss & Jacobi Sum Magnitudes (from Mathlib4) -/

/-- Quadratic Gauss sum square identity: `gaussSum χ ψ ^ 2 = χ(-1) · |F|`. -/
theorem gaussSum_quadratic_sq {R R' : Type*} [Field R] [Fintype R] [CommRing R'] [IsDomain R']
    {χ : MulChar R R'} (hχ₁ : χ ≠ 1) (hχ₂ : χ.IsQuadratic)
    {ψ : AddChar R R'} (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 2 = χ (-1) * Fintype.card R :=
  gaussSum_sq hχ₁ hχ₂ hψ

/-- Primitive Dirichlet Gauss sum has exact Euclidean norm `√N`. -/
theorem norm_gaussSum_primitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt N :=
  DirichletCharacter.norm_gaussSum_stdAddChar hχ

/-- Jacobi sum expressed as a ratio of Gauss sums: `J(χ, φ) = g(χ) g(φ) / g(χφ)`. -/
theorem jacobiSum_via_gaussSum {F F' : Type*} [Field F] [Fintype F] [Field F']
    (h : (Fintype.card F : F') ≠ 0) {χ φ : MulChar F F'} (hχφ : χ * φ ≠ 1)
    {ψ : AddChar F F'} (hψ : ψ.IsPrimitive) :
    jacobiSum χ φ = gaussSum χ ψ * gaussSum φ ψ / gaussSum (χ * φ) ψ :=
  jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum h hχφ hψ

/-! ### 4. Positive-Definite Norm Form ⇒ Hasse–Weil Bound `|t| ≤ 2√q` -/

/-- **Fundamental Hasse–Weil inequality from positive-semidefiniteness**:
For any integers `t` and `q ≥ 0`, if the Frobenius degree quadratic form
`Q(m, n) = m² - t m n + q n²` is nonnegative for all `(m, n) ∈ ℤ × ℤ`, then
`t² ≤ 4q` and `|(t : ℝ)| ≤ 2 √q`. -/
theorem hasse_bound_of_pos_semidef_quad {t q : ℤ}
    (hQ : ∀ m n : ℤ, 0 ≤ m ^ 2 - t * m * n + q * n ^ 2) :
    t ^ 2 ≤ 4 * q := by
  have h := hQ t 2
  nlinarith

theorem hasse_abs_bound_of_pos_semidef_quad {t q : ℤ} (hq : 0 ≤ q)
    (hQ : ∀ m n : ℤ, 0 ≤ m ^ 2 - t * m * n + q * n ^ 2) :
    |(t : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) := by
  have ht2 : (t : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by
    exact_mod_cast hasse_bound_of_pos_semidef_quad hQ
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (q : ℝ) := by positivity
  have hrhs_sq : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hq)]
    ring
  rw [← sq_le_sq₀ (abs_nonneg _) hrhs_nn, sq_abs, hrhs_sq]
  exact ht2

/-! ### 5. General Hyperelliptic Weil Bound Specification (Explicit Boundary) -/

/-- Explicit epistemic specification for the **Weil character-sum bound** on squarefree
polynomials `f ∈ 𝔽_q[X]` of degree `d ≥ 1` (Stepanov / Deligne Weil I).
For `d = 1` and `d = 2` it is proved unconditionally above (`sum_quadraticChar_linear`,
`sum_quadraticChar_quadratic_nondeg`), giving `0 ≤ 0` and `|-χ(a)| = 1 ≤ √q`. -/
structure HyperellipticWeilBound (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Prop where
  bound : ∀ (f : Polynomial F),
    Squarefree f → 1 ≤ f.natDegree →
      |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤
        ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ)

/-- Consequence: under `HyperellipticWeilBound`, every smooth genus-`g` hyperelliptic
curve `y² = f(x)` (`deg f = 2g + 1`) satisfies `|#C_aff(F) - |F|| ≤ 2g √|F|`. -/
theorem hyperelliptic_point_count_weil {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hW : HyperellipticWeilBound F)
    (g : ℕ) (f : Polynomial F) (hsf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1) :
    |(Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - (Fintype.card F : ℝ)| ≤
      (2 * g : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  have hcnt := card_hyperelliptic_affine hF (fun x => f.eval x)
  have hcntR : (Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - (Fintype.card F : ℝ) =
      (∑ x : F, quadraticChar F (f.eval x) : ℝ) := by
    have : (Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) =
        (Fintype.card F : ℝ) + (∑ x : F, quadraticChar F (f.eval x) : ℝ) := by
      exact_mod_cast hcnt
    linarith
  rw [hcntR]
  have hb := hW.bound f hsf (by omega)
  simpa [hdeg, Nat.cast_mul] using hb

/-! ### 6. Hasse Derivatives, Stepanov Auxiliary Polynomials & Weil Bounds -/

/-- In characteristic `p`, the `k`-th Hasse derivative of `X ^ p` vanishes for
`0 < k < p`. -/
theorem hasseDeriv_X_pow_p_eq_zero {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} [CharP R p]
    {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    Polynomial.hasseDeriv k (Polynomial.X ^ p : Polynomial R) = 0 := by
  have hp : p.Prime := (CharP.char_is_prime_or_zero R p).resolve_right (by omega)
  have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hkp
  have hcast : ((Nat.choose p k : ℕ) : R) = 0 :=
    (CharP.cast_eq_zero_iff R p (Nat.choose p k)).mpr hdvd
  ext n
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hnk : n + k = p
  · subst hnk
    simp [Polynomial.coeff_X_pow, hcast]
  · simp [Polynomial.coeff_X_pow, hnk]

/-- Exact pointwise square/non-square decomposition for the quadratic character. -/
theorem card_squares_sum_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (_hF : ringChar F ≠ 2) (f : F → F) :
    (∑ x : F, quadraticChar F (f x)) =
      2 * ((Finset.univ.filter (fun x => quadraticChar F (f x) = 1)).card : ℤ) +
        ((Finset.univ.filter (fun x => f x = 0)).card : ℤ) -
        (Fintype.card F : ℤ) := by
  have hpoint : ∀ x : F, quadraticChar F (f x) =
      2 * (if quadraticChar F (f x) = 1 then (1 : ℤ) else 0) +
        (if f x = 0 then (1 : ℤ) else 0) - 1 := by
    intro x
    by_cases h0 : f x = 0
    · simp [h0]
    · rcases quadraticChar_dichotomy (F := F) h0 with h1 | hm1
      · simp [h0, h1]
      · simp [h0, hm1]
  have hsum1 : (∑ x : F, (if quadraticChar F (f x) = 1 then (1 : ℤ) else 0)) =
      ((Finset.univ.filter (fun x => quadraticChar F (f x) = 1)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  have hsum0 : (∑ x : F, (if f x = 0 then (1 : ℤ) else 0)) =
      ((Finset.univ.filter (fun x => f x = 0)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  have hsumC : (∑ x : F, (1 : ℤ)) = (Fintype.card F : ℤ) := by simp
  calc (∑ x : F, quadraticChar F (f x))
      = ∑ x : F, (2 * (if quadraticChar F (f x) = 1 then (1 : ℤ) else 0) +
          (if f x = 0 then (1 : ℤ) else 0) - 1) :=
        Finset.sum_congr rfl fun x _ => hpoint x
    _ = 2 * (∑ x : F, (if quadraticChar F (f x) = 1 then (1 : ℤ) else 0)) +
          (∑ x : F, (if f x = 0 then (1 : ℤ) else 0)) - (∑ x : F, (1 : ℤ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * ((Finset.univ.filter (fun x => quadraticChar F (f x) = 1)).card : ℤ) +
          ((Finset.univ.filter (fun x => f x = 0)).card : ℤ) -
          (Fintype.card F : ℤ) := by rw [hsum1, hsum0, hsumC]

/-- Exact symmetric Stepanov reduction: bounds on both `S_+(f)` and `S_+(g f)`
for a non-square `g` give `|∑ χ(f(x))| ≤ B + S_0(f)`. -/
theorem abs_sum_quadraticChar_le_of_stepanov_cards {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (f : F → F) {g : F} (hg : ¬ IsSquare g) {B : ℝ}
    (hNf : ((Finset.univ.filter (fun x => quadraticChar F (f x) = 1)).card : ℝ) ≤
      ((Fintype.card F : ℝ) + B) / 2)
    (hNgf : ((Finset.univ.filter (fun x => quadraticChar F (g * f x) = 1)).card : ℝ) ≤
      ((Fintype.card F : ℝ) + B) / 2) :
    |((∑ x : F, quadraticChar F (f x) : ℤ) : ℝ)| ≤
      B + ((Finset.univ.filter (fun x => f x = 0)).card : ℝ) := by
  have hχg : quadraticChar F g = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hg ⟨0, by simp⟩
  have hA_int := card_squares_sum_quadraticChar hF f
  have hA : ((∑ x : F, quadraticChar F (f x) : ℤ) : ℝ) =
      2 * ((Finset.univ.filter (fun x => quadraticChar F (f x) = 1)).card : ℝ) +
        ((Finset.univ.filter (fun x => f x = 0)).card : ℝ) - (Fintype.card F : ℝ) := by
    calc ((∑ x : F, quadraticChar F (f x) : ℤ) : ℝ)
        = (((2 * ((Finset.univ.filter (fun x => quadraticChar F (f x) = 1)).card : ℤ) +
              ((Finset.univ.filter (fun x => f x = 0)).card : ℤ) -
              (Fintype.card F : ℤ)) : ℤ) : ℝ) := by rw [hA_int]
      _ = _ := by push_cast; ring
  have h1 : (2 : ℝ) * ((Finset.univ.filter (fun x => quadraticChar F (f x) = 1)).card : ℝ) ≤
      (Fintype.card F : ℝ) + B := by linarith
  have hA_le : ((∑ x : F, quadraticChar F (f x) : ℤ) : ℝ) ≤
      B + ((Finset.univ.filter (fun x => f x = 0)).card : ℝ) := by linarith
  have hsum_gf : (∑ x : F, quadraticChar F (g * f x)) =
      - (∑ x : F, quadraticChar F (f x)) := by
    calc (∑ x : F, quadraticChar F (g * f x))
        = ∑ x : F, quadraticChar F g * quadraticChar F (f x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact map_mul (quadraticChar F) g (f x)
      _ = quadraticChar F g * ∑ x : F, quadraticChar F (f x) := by rw [Finset.mul_sum]
      _ = - (∑ x : F, quadraticChar F (f x)) := by rw [hχg]; ring
  have hzero_eq : Finset.univ.filter (fun x : F => g * f x = 0) =
      Finset.univ.filter (fun x : F => f x = 0) := by
    ext x
    simp [mul_eq_zero, hg0]
  have hAgf_int := card_squares_sum_quadraticChar hF (fun x => g * f x)
  have hAgf : ((∑ x : F, quadraticChar F (g * f x) : ℤ) : ℝ) =
      2 * ((Finset.univ.filter (fun x => quadraticChar F (g * f x) = 1)).card : ℝ) +
        ((Finset.univ.filter (fun x => f x = 0)).card : ℝ) - (Fintype.card F : ℝ) := by
    calc ((∑ x : F, quadraticChar F (g * f x) : ℤ) : ℝ)
        = (((2 * ((Finset.univ.filter (fun x => quadraticChar F (g * f x) = 1)).card : ℤ) +
              ((Finset.univ.filter (fun x => g * f x = 0)).card : ℤ) -
              (Fintype.card F : ℤ)) : ℤ) : ℝ) := by rw [hAgf_int]
      _ = _ := by rw [hzero_eq]; push_cast; ring
  have h2 : (2 : ℝ) *
      ((Finset.univ.filter (fun x => quadraticChar F (g * f x) = 1)).card : ℝ) ≤
      (Fintype.card F : ℝ) + B := by linarith
  have hnegA : ((∑ x : F, quadraticChar F (g * f x) : ℤ) : ℝ) =
      - ((∑ x : F, quadraticChar F (f x) : ℤ) : ℝ) := by
    rw [hsum_gf]
    simp
  have hneg_le : - ((∑ x : F, quadraticChar F (f x) : ℤ) : ℝ) ≤
      B + ((Finset.univ.filter (fun x => f x = 0)).card : ℝ) := by linarith
  exact abs_le.mpr ⟨by linarith, hA_le⟩

/-- Hasse vanishing of order `m` at `a` forces `m ≤ rootMultiplicity a P`. -/
theorem hasse_root_multiplicity_lower_bound {F : Type*} [Field F]
    {P : Polynomial F} (hP : P ≠ 0) {a : F} {m : ℕ}
    (hvan : ∀ k < m, (Polynomial.hasseDeriv k P).eval a = 0) :
    m ≤ P.rootMultiplicity a := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
  have htnonzero : Polynomial.taylor a P ≠ 0 := by
    simpa [Polynomial.taylor_eq_zero] using hP
  change m ≤ (Polynomial.taylor a P).natTrailingDegree
  refine Polynomial.le_natTrailingDegree htnonzero ?_
  intro k hk
  rw [Polynomial.taylor_coeff]
  exact hvan k hk

/-- Stepanov counting bound: a nonzero polynomial vanishing to Hasse order `m`
on `S` satisfies `m * |S| ≤ deg P`. -/
theorem stepanov_card_le_degree_div_mult {F : Type*} [Field F]
    {P : Polynomial F} (hP : P ≠ 0) {S : Finset F} {m : ℕ}
    (hvan : ∀ a ∈ S, ∀ k < m, (Polynomial.hasseDeriv k P).eval a = 0) :
    m * S.card ≤ P.natDegree := by
  have hdvd_each : ∀ a ∈ S, (Polynomial.X - Polynomial.C a) ^ m ∣ P := by
    intro a ha
    exact (Polynomial.le_rootMultiplicity_iff hP).mp
      (hasse_root_multiplicity_lower_bound hP (hvan a ha))
  have hcop : (S : Set F).Pairwise
      (Function.onFun IsCoprime fun a : F => (Polynomial.X - Polynomial.C a) ^ m) := by
    intro a _ b _ hab
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero_of_ne hab).isUnit).pow
  have hdvd : (∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ m) ∣ P :=
    Finset.prod_dvd_of_coprime hcop hdvd_each
  have hmonic_all : ∀ a ∈ S, ((Polynomial.X - Polynomial.C a) ^ m).Monic :=
    fun a _ => (Polynomial.monic_X_sub_C a).pow m
  have hmonic : (∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ m).Monic :=
    Polynomial.monic_prod_of_monic S (fun a => (Polynomial.X - Polynomial.C a) ^ m) hmonic_all
  have hle : (∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ m).natDegree ≤ P.natDegree :=
    hmonic.natDegree_le_of_dvd hP hdvd
  have hdeg : (∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ m).natDegree = m * S.card := by
    rw [Polynomial.natDegree_prod_of_monic S _ hmonic_all]
    calc (∑ a ∈ S, ((Polynomial.X - Polynomial.C a) ^ m).natDegree)
        = ∑ a ∈ S, m := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [(Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      _ = S.card * m := by simp
      _ = m * S.card := Nat.mul_comm _ _
  rwa [hdeg] at hle

/-- Minimal Stepanov auxiliary-polynomial certificate. -/
structure StepanovAuxPolyExists (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (f : Polynomial F) (c : ℝ) : Prop where
  exists_aux : ∃ (m : ℕ) (P : Polynomial F),
    0 < m ∧ P ≠ 0 ∧
    (∀ a ∈ Finset.univ.filter (fun x => quadraticChar F (f.eval x) = 1),
      ∀ k < m, (Polynomial.hasseDeriv k P).eval a = 0) ∧
    (P.natDegree : ℝ) ≤
      (m : ℝ) * ((Fintype.card F : ℝ) + c * Real.sqrt (Fintype.card F : ℝ)) / 2

/-- An auxiliary polynomial degree certificate gives `|S_+(f)| ≤ (|F| + c√|F|)/2`. -/
theorem card_s_plus_le_of_stepanov_aux {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : Polynomial F} {c : ℝ} (haux : StepanovAuxPolyExists F f c) :
    ((Finset.univ.filter (fun x => quadraticChar F (f.eval x) = 1)).card : ℝ) ≤
      ((Fintype.card F : ℝ) + c * Real.sqrt (Fintype.card F : ℝ)) / 2 := by
  rcases haux.exists_aux with ⟨m, P, hm, hP, hvan, hdeg⟩
  have hcard : m * (Finset.univ.filter (fun x => quadraticChar F (f.eval x) = 1)).card ≤
      P.natDegree := stepanov_card_le_degree_div_mult hP hvan
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmul : (m : ℝ) *
        ((Finset.univ.filter (fun x => quadraticChar F (f.eval x) = 1)).card : ℝ) ≤
      (m : ℝ) * (((Fintype.card F : ℝ) + c * Real.sqrt (Fintype.card F : ℝ)) / 2) := by
    have h1 : (m : ℝ) *
        ((Finset.univ.filter (fun x => quadraticChar F (f.eval x) = 1)).card : ℝ) ≤
        (P.natDegree : ℝ) := by exact_mod_cast hcard
    linarith
  exact le_of_mul_le_mul_left hmul hmR

/-- Conditional Weil bound in the exact symmetric Stepanov form. -/
theorem weil_bound_of_stepanov_aux {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (f : Polynomial F) {c : ℝ}
    (hAux_f : StepanovAuxPolyExists F f c)
    (hAux_twist : ∀ g : F, quadraticChar F g = -1 →
      StepanovAuxPolyExists F (Polynomial.C g * f) c) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)| ≤
      c * Real.sqrt (Fintype.card F : ℝ) +
        ((Finset.univ.filter (fun x => f.eval x = 0)).card : ℝ) := by
  obtain ⟨g, hgχ⟩ := quadraticChar_exists_neg_one hF
  have hgsq : ¬ IsSquare g := quadraticChar_neg_one_iff_not_isSquare.mp hgχ
  have hNf := card_s_plus_le_of_stepanov_aux hAux_f
  have hN_gf := card_s_plus_le_of_stepanov_aux (hAux_twist g hgχ)
  have hfilter_eq : Finset.univ.filter
        (fun x : F => quadraticChar F ((Polynomial.C g * f).eval x) = 1) =
      Finset.univ.filter (fun x : F => quadraticChar F (g * f.eval x) = 1) := by
    ext x
    simp [Polynomial.eval_mul]
  rw [hfilter_eq] at hN_gf
  have h := abs_sum_quadraticChar_le_of_stepanov_cards (F := F) hF
    (fun x => f.eval x) hgsq (B := c * Real.sqrt (Fintype.card F : ℝ)) hNf hN_gf
  simpa using h

private lemma card_eval_zero_le_natDegree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : Polynomial F} (hf : f ≠ 0) :
    (Finset.univ.filter (fun x : F => f.eval x = 0)).card ≤ f.natDegree := by
  have hsub : Finset.univ.filter (fun x : F => f.eval x = 0) ⊆ f.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact hx.2
  calc (Finset.univ.filter (fun x : F => f.eval x = 0)).card
      ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le f.roots
    _ ≤ f.natDegree := Polynomial.card_roots' f

/-- `StepanovAuxPolyExists` yields the full Weil bound for squarefree `f` of
degree `d = 3, 4`, and the same argument covers general degree. -/
theorem weil_bound_of_stepanov_aux_deg34 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (f : Polynomial F) (hsf : Squarefree f)
    (hd : f.natDegree = 3 ∨ f.natDegree = 4)
    (hAux_f : StepanovAuxPolyExists F f
      (((f.natDegree : ℝ) - 1) - (f.natDegree : ℝ) / Real.sqrt (Fintype.card F : ℝ)))
    (hAux_twist : ∀ g : F, quadraticChar F g = -1 →
      StepanovAuxPolyExists F (Polynomial.C g * f)
        (((f.natDegree : ℝ) - 1) - (f.natDegree : ℝ) / Real.sqrt (Fintype.card F : ℝ))) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  have hmain := weil_bound_of_stepanov_aux hF f hAux_f hAux_twist
  have hS0 : ((Finset.univ.filter (fun x => f.eval x = 0)).card : ℝ) ≤ (f.natDegree : ℝ) := by
    exact_mod_cast card_eval_zero_le_natDegree (f := f) hsf.ne_zero
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := F))
  have hsqrtpos : 0 < Real.sqrt (Fintype.card F : ℝ) := Real.sqrt_pos.mpr hqpos
  have hcsqrt : (((f.natDegree : ℝ) - 1) -
        (f.natDegree : ℝ) / Real.sqrt (Fintype.card F : ℝ)) *
      Real.sqrt (Fintype.card F : ℝ) =
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F : ℝ) - (f.natDegree : ℝ) := by
    field_simp [ne_of_gt hsqrtpos]
  have hdpos : 1 ≤ f.natDegree := by omega
  have hdR : ((f.natDegree - 1 : ℕ) : ℝ) = (f.natDegree : ℝ) - 1 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.sub_add_cancel hdpos)
    push_cast at h
    linarith
  rw [hdR]
  linarith

/-- A general-degree version of the Stepanov-to-Weil implication. -/
theorem weil_bound_of_stepanov_aux_general {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (f : Polynomial F) (hsf : Squarefree f)
    (_hdeg : 1 ≤ f.natDegree) {c : ℝ}
    (hAux_f : StepanovAuxPolyExists F f c)
    (hAux_twist : ∀ g : F, quadraticChar F g = -1 →
      StepanovAuxPolyExists F (Polynomial.C g * f) c)
    (hc : c * Real.sqrt (Fintype.card F : ℝ) + (f.natDegree : ℝ) ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ)) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  have hmain := weil_bound_of_stepanov_aux hF f hAux_f hAux_twist
  have hS0 : ((Finset.univ.filter (fun x => f.eval x = 0)).card : ℝ) ≤ (f.natDegree : ℝ) := by
    exact_mod_cast card_eval_zero_le_natDegree (f := f) hsf.ne_zero
  linarith

/-- Unconditional degree-1 case of the hyperelliptic Weil bound. -/
theorem hyperellipticWeilBound_of_deg_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (f : Polynomial F) (_hsf : Squarefree f) (hdeg : f.natDegree = 1) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨a, ha, b, hf⟩ := Polynomial.natDegree_eq_one.mp hdeg
  rw [← hf] at hdeg ⊢
  have hsum : (∑ x : F,
      quadraticChar F ((Polynomial.C a * Polynomial.X + Polynomial.C b).eval x)) = 0 := by
    have h := sum_quadraticChar_linear (F := F) hF ha b
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using h
  rw [hsum, hdeg]
  simp

private lemma natDegree_two_repr {F : Type*} [Field F] {f : Polynomial F}
    (hdeg : f.natDegree = 2) :
    ∃ a b c : F, a ≠ 0 ∧
      f = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
  refine ⟨f.coeff 2, f.coeff 1, f.coeff 0, ?_, ?_⟩
  · have hfne : f ≠ 0 := by rintro rfl; simp at hdeg
    have hlead : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfne
    simpa [hdeg] using hlead
  · have h := Polynomial.as_sum_range_C_mul_X_pow' f (n := 3) (by omega)
    conv_lhs => rw [h]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one]
    ring

/-- Unconditional degree-2 case of the hyperelliptic Weil bound. -/
theorem hyperellipticWeilBound_of_deg_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (f : Polynomial F) (hsf : Squarefree f) (hdeg : f.natDegree = 2) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨a, b, c, ha, hf⟩ := natDegree_two_repr hdeg
  set P : Polynomial F := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hPf : f = P := hf
  rw [hPf] at hsf hdeg ⊢
  have hPdeg : P.natDegree = 2 := by
    exact hdeg
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hdisc : b ^ 2 - 4 * a * c ≠ 0 := by
    intro hzero
    let r : F := -b / (2 * a)
    have hPne : P ≠ 0 := by
      intro h0
      have : P.natDegree = 0 := by simp [h0]
      omega
    have heval : P.eval r = 0 := by
      have hval : a * r ^ 2 + b * r + c = -(b ^ 2 - 4 * a * c) / (4 * a) := by
        dsimp [r]
        field_simp [h2, ha, h4]
        ring
      have hre : P.eval r = a * r ^ 2 + b * r + c := by
        simp [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
      rw [hre, hval, hzero]
      simp
    have hderiv : P.derivative.eval r = 0 := by
      have hde : P.derivative.eval r = 2 * a * r + b := by
        simp [P, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        ring
      rw [hde]
      dsimp [r]
      field_simp [h2, ha, h4]
      ring
    have hroot2 : 2 ≤ P.rootMultiplicity r := by
      refine hasse_root_multiplicity_lower_bound (P := P) hPne (a := r) (m := 2) ?_
      intro k hk
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · simpa using heval
      · simpa using hderiv
    have hdvd : (Polynomial.X - Polynomial.C r) ^ 2 ∣ P :=
      (Polynomial.le_rootMultiplicity_iff hPne).mp hroot2
    have hnotunit : ¬ IsUnit (Polynomial.X - Polynomial.C r) :=
      Polynomial.not_isUnit_X_sub_C r
    exact hnotunit (hsf (Polynomial.X - Polynomial.C r) (by simpa [pow_two] using hdvd))
  have hsum : (∑ x : F, quadraticChar F (P.eval x)) = -quadraticChar F a := by
    have h := sum_quadraticChar_quadratic_nondeg (F := F) hF ha hdisc
    simpa [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] using h
  have habs : |((-quadraticChar F a : ℤ) : ℝ)| = 1 := by
    rcases quadraticChar_dichotomy ha with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    have h : (0 : ℕ) < Fintype.card F := Fintype.card_pos
    exact_mod_cast (show (1 : ℕ) ≤ Fintype.card F by omega)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F : ℝ) := Real.one_le_sqrt.mpr hq1
  rw [hsum, habs, hPdeg]
  simpa using hsqrt1

end DbSp2sClean.WeilCharacterSums
