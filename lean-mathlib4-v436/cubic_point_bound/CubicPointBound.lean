import DbSp2sAntBridge
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic

/-!
# Unconditional Cubic Point-Count Bound (Hasse `c = 2`) and `ℓ³ < p⁴`

Links `DbSp2sAntBridge.hyperelliptic_point_count_weil_field` to Mathlib4's
`WeierstrassCurve.Affine.Point` for arbitrary elliptic curves over finite fields of odd
characteristic (including short normal form `y² = x³ + A x + B` over `ZMod p`, `p ≥ 3`),
and derives the unconditional prime-divisor inequality `ℓ³ < p⁴` for every prime `p ≥ 5`
(as well as `|E(𝔽_p)|³ < p⁴` for every prime `p ≥ 7`).
-/

namespace Track5CubicSplit

open Polynomial
open scoped Classical

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hF : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdiv : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h2)
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  have hpos : 0 < ringChar F := Nat.pos_of_dvd_of_pos hdiv (by decide)
  have hcases : ringChar F = 1 ∨ ringChar F = 2 := by omega
  rcases hcases with hc | hc
  · have hzero : ((1 : ℕ) : F) = 0 := (ringChar.spec F 1).mpr (by rw [hc])
    exact one_ne_zero (by simpa only [Nat.cast_one] using hzero)
  · exact hF hc

/-- Over any field `F`, a non-degenerate cubic `P : Cubic F` with `P.a ≠ 0` and `P.discr ≠ 0`
yields a squarefree polynomial `P.toPoly`. -/
theorem cubic_squarefree_of_discr_ne_zero {F : Type*} [Field F]
    (P : Cubic F) (ha : P.a ≠ 0) (hd : P.discr ≠ 0) :
    Squarefree P.toPoly := by
  let K := P.toPoly.SplittingField
  let φ : F →+* K := algebraMap F K
  have hsplits : (P.toPoly.map φ).Splits := Polynomial.SplittingField.splits P.toPoly
  have hnodup : (Cubic.map φ P).roots.Nodup :=
    (Cubic.discr_ne_zero_iff_roots_nodup ha hsplits).mp hd
  have hdeg : P.toPoly.natDegree = 3 := by
    have hcoeff3 : P.toPoly.coeff 3 = P.a := Cubic.coeff_eq_a
    have hle : P.toPoly.natDegree ≤ 3 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => Cubic.coeff_eq_zero hn)
    have hge : 3 ≤ P.toPoly.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (hcoeff3 ▸ ha)
    exact le_antisymm hle hge
  have hne0 : P.toPoly ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  intro g hg
  by_contra hnu
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hg
    exact hne0 (zero_dvd_iff.mp hg)
  have hg_pos : 1 ≤ g.natDegree := by
    by_contra hlt
    push Not at hlt
    have hg_deg0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0] at hnu hg0
    have hc0 : g.coeff 0 ≠ 0 := fun hc => hg0 (by rw [hc, map_zero])
    exact hnu (Polynomial.isUnit_C.mpr (Ne.isUnit hc0))
  obtain ⟨q, hq⟩ := hg
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hne0 hq
  have hdeg_mul : 3 = 2 * g.natDegree + q.natDegree := by
    rw [← hdeg, hq, natDegree_mul (mul_ne_zero hg0 hg0) hq0, natDegree_mul hg0 hg0]
    omega
  have hg1 : g.natDegree = 1 := by omega
  obtain ⟨a, ha0, b, hab⟩ := Polynomial.natDegree_eq_one.mp hg1
  let r : F := -b * a⁻¹
  have hr_g : g.IsRoot r := by
    rw [Polynomial.IsRoot, ← hab]
    simp only [r, eval_add, eval_mul, eval_C, eval_X]
    field_simp [ha0]
    ring
  have hdvd_g : X - C r ∣ g := Polynomial.dvd_iff_isRoot.mpr hr_g
  have hdvd_sq : (X - C r) ^ 2 ∣ P.toPoly := by
    rw [pow_two]
    exact dvd_trans (mul_dvd_mul hdvd_g hdvd_g) ⟨q, hq⟩
  have hmap_dvd : (X - C (φ r)) ^ 2 ∣ (Cubic.map φ P).toPoly := by
    rw [Cubic.map_toPoly]
    have h1 := Polynomial.map_dvd φ hdvd_sq
    simpa [Polynomial.map_pow, Polynomial.map_sub] using h1
  obtain ⟨t, ht⟩ := hmap_dvd
  have hmap_ne0 : (Cubic.map φ P).toPoly ≠ 0 := by
    rw [Cubic.map_toPoly]
    exact Polynomial.map_ne_zero hne0
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ht
    exact hmap_ne0 ht
  have hroots :
      (Cubic.map φ P).roots = ((X - C (φ r)) ^ 2).roots + t.roots := by
    change (Cubic.map φ P).toPoly.roots = _
    rw [ht, Polynomial.roots_mul (ht ▸ hmap_ne0)]
  have hcount : 2 ≤ (Cubic.map φ P).roots.count (φ r) := by
    rw [hroots, Multiset.count_add, Polynomial.roots_pow, Multiset.count_nsmul,
      Polynomial.roots_X_sub_C, Multiset.count_singleton_self]
    omega
  have hle1 : (Cubic.map φ P).roots.count (φ r) ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp hnodup (φ r)
  omega

/-- Over a field `F` of characteristic different from `2`, the monic cubic
`C (4 : F)⁻¹ * W.twoTorsionPolynomial.toPoly` of an elliptic curve `W` is squarefree
and has degree `3`. -/
theorem twoTorsion_scaled_squarefree_and_deg {F : Type*} [Field F]
    (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic] :
    Squarefree (C (4 : F)⁻¹ * W.twoTorsionPolynomial.toPoly) ∧
      (C (4 : F)⁻¹ * W.twoTorsionPolynomial.toPoly).natDegree = 3 := by
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  have h4ne : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2ne h2ne
  have h2unit : IsUnit (2 : F) := h2ne.isUnit
  have hdiscr : W.twoTorsionPolynomial.discr ≠ 0 :=
    W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic h2unit
  have ha : W.twoTorsionPolynomial.a ≠ 0 := h4ne
  have hsf0 : Squarefree W.twoTorsionPolynomial.toPoly :=
    cubic_squarefree_of_discr_ne_zero W.twoTorsionPolynomial ha hdiscr
  have hsf : Squarefree (C (4 : F)⁻¹ * W.twoTorsionPolynomial.toPoly) := by
    intro g hg
    exact hsf0 g (dvd_trans hg (by
      refine ⟨C (4 : F), ?_⟩
      rw [mul_comm (C (4 : F)⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ h4ne, map_one, mul_one]))
  have hdeg0 : W.twoTorsionPolynomial.toPoly.natDegree = 3 := by
    have hcoeff3 : W.twoTorsionPolynomial.toPoly.coeff 3 = W.twoTorsionPolynomial.a :=
      Cubic.coeff_eq_a
    have hle : W.twoTorsionPolynomial.toPoly.natDegree ≤ 3 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => Cubic.coeff_eq_zero hn)
    have hge : 3 ≤ W.twoTorsionPolynomial.toPoly.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (hcoeff3 ▸ ha)
    exact le_antisymm hle hge
  have hdeg : (C (4 : F)⁻¹ * W.twoTorsionPolynomial.toPoly).natDegree = 3 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero h4ne), hdeg0]
  exact ⟨hsf, hdeg⟩

/-- Completing the square bijects affine solutions of any `WeierstrassCurve F` (`ringChar F ≠ 2`)
with affine solutions of `y² = (C 4⁻¹ * W.twoTorsionPolynomial.toPoly).eval x`. -/
def weierstrassEquationEquivHyperelliptic {F : Type*} [Field F]
    (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) :
    {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // xy.2 ^ 2 = (C (4 : F)⁻¹ * W.twoTorsionPolynomial.toPoly).eval xy.1} := by
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  have h4ne : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2ne h2ne
  refine
    { toFun := fun ⟨⟨x, y⟩, h⟩ =>
        ⟨⟨x, y + (2 : F)⁻¹ * (W.a₁ * x + W.a₃)⟩, ?_⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ =>
        ⟨⟨x, y - (2 : F)⁻¹ * (W.a₁ * x + W.a₃)⟩, ?_⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp }
  · rw [WeierstrassCurve.Affine.equation_iff] at h
    dsimp only [WeierstrassCurve.toAffine] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      WeierstrassCurve.eval_toPoly_twoTorsionPolynomial, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    field_simp [h2ne, h4ne]
    linear_combination 16 * h
  · rw [WeierstrassCurve.Affine.equation_iff]
    dsimp only [WeierstrassCurve.toAffine] at h ⊢
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      WeierstrassCurve.eval_toPoly_twoTorsionPolynomial, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h
    field_simp [h2ne, h4ne] at h
    have h4 : 4 * ((y - (2 : F)⁻¹ * (W.a₁ * x + W.a₃)) ^ 2 +
        W.a₁ * x * (y - (2 : F)⁻¹ * (W.a₁ * x + W.a₃)) +
        W.a₃ * (y - (2 : F)⁻¹ * (W.a₁ * x + W.a₃)) -
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
      have hmul : (2 * y) ^ 2 =
          4 * x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 2 +
            2 * (W.a₁ * W.a₃ + 2 * W.a₄) * x + (W.a₃ ^ 2 + 4 * W.a₆) := by
        linear_combination h
      have hsub : 4 * ((y - (2 : F)⁻¹ * (W.a₁ * x + W.a₃)) ^ 2 +
          W.a₁ * x * (y - (2 : F)⁻¹ * (W.a₁ * x + W.a₃)) +
          W.a₃ * (y - (2 : F)⁻¹ * (W.a₁ * x + W.a₃))) =
          (2 * y) ^ 2 - (W.a₁ * x + W.a₃) ^ 2 := by
        field_simp [h2ne]
        ring
      linear_combination hsub + hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h4ne)

/-- **Unconditional Hasse bound (`c = 2`) for any elliptic curve `W : WeierstrassCurve F`**
over any finite field `F` with `ringChar F ≠ 2`. -/
theorem hasse_bound_weierstrass {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic] :
    letI : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
    |(Fintype.card W.toAffine.Point : ℝ) - ((Fintype.card F : ℝ) + 1)| ≤
      2 * Real.sqrt (Fintype.card F : ℝ) := by
  let _ : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
  let f : F[X] := C (4 : F)⁻¹ * W.twoTorsionPolynomial.toPoly
  obtain ⟨hsf, hdeg⟩ := twoTorsion_scaled_squarefree_and_deg hF W
  have hcard_eq : Fintype.card W.toAffine.Point =
      Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} + 1 := by
    have h1 : Fintype.card W.toAffine.Point =
        Fintype.card (Option {xy : F × F // W.toAffine.Equation xy.1 xy.2}) :=
      Fintype.card_congr W.toAffine.pointEquiv
    have h2 : Fintype.card (Option {xy : F × F // W.toAffine.Equation xy.1 xy.2}) =
        Fintype.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} + 1 :=
      Fintype.card_option
    have h3 : Fintype.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} =
        Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} :=
      Fintype.card_congr (weierstrassEquationEquivHyperelliptic hF W)
    omega
  have hweil := DbSp2sAntBridge.hyperelliptic_point_count_weil_field hF 1 f hsf (by simpa using hdeg)
  have hsub : (Fintype.card W.toAffine.Point : ℝ) - ((Fintype.card F : ℝ) + 1) =
      (Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - (Fintype.card F : ℝ) := by
    rw [hcard_eq]
    push_cast
    ring
  rw [hsub]
  simpa using hweil

/-- **Unconditional Hasse bound (`c = 2`) over `ZMod p` (odd prime `p ≥ 3`)** in integer-difference
form `|(|W.toAffine.Point| : ℤ) - (p + 1)| ≤ 2 √p`. -/
theorem hasse_bound_weierstrass_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    letI : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
    |(((Fintype.card W.toAffine.Point : ℤ) - ((p : ℤ) + 1) : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
  let _ : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have h := hasse_bound_weierstrass hchar W
  simpa [ZMod.card p] using h

/-- **Unconditional Hasse bound (`c = 2`) for short Weierstrass curves `y² = x³ + A x + B`**
over any finite field `F` with `ringChar F ≠ 2`. -/
theorem hasse_bound_short_weierstrass {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (A B : F)
    [hE : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve F).IsElliptic] :
    let W : WeierstrassCurve F := ⟨0, 0, 0, A, B⟩
    letI : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
    |(Fintype.card W.toAffine.Point : ℝ) - ((Fintype.card F : ℝ) + 1)| ≤
      2 * Real.sqrt (Fintype.card F : ℝ) :=
  hasse_bound_weierstrass hF ⟨0, 0, 0, A, B⟩

/-- **Unconditional Hasse bound (`c = 2`) for short Weierstrass curves `y² = x³ + A x + B`**
over `ZMod p` (odd prime `p ≥ 3`) in integer-difference form. -/
theorem hasse_bound_short_weierstrass_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A B : ZMod p)
    [hE : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve (ZMod p)).IsElliptic] :
    let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, A, B⟩
    letI : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
    |(((Fintype.card W.toAffine.Point : ℤ) - ((p : ℤ) + 1) : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) :=
  hasse_bound_weierstrass_zmod hp ⟨0, 0, 0, A, B⟩

/-- Criterion for `⟨0, 0, 0, A, B⟩ : WeierstrassCurve F` to be elliptic when `ringChar F ≠ 2`. -/
theorem short_weierstrass_isElliptic_iff {F : Type*} [Field F] (hF : ringChar F ≠ 2) (A B : F) :
    (⟨0, 0, 0, A, B⟩ : WeierstrassCurve F).IsElliptic ↔ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  let W : WeierstrassCurve F := ⟨0, 0, 0, A, B⟩
  have hshort : W.IsShortNF := ⟨rfl, rfl, rfl⟩
  have hΔ : W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := W.Δ_of_isShortNF
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  have h16ne : (-16 : F) ≠ 0 := by
    rw [show (-16 : F) = -(2 ^ 4) by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2ne)
  change W.IsElliptic ↔ _
  rw [WeierstrassCurve.isElliptic_iff W, isUnit_iff_ne_zero, hΔ, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨h16ne, h⟩⟩

/-- Analytic core: for every real `x ≥ 7`, `(x + 1 + 2 √x)³ < x⁴`. -/
theorem hasse_upper_cubed_lt_pow_four {x : ℝ} (hx : 7 ≤ x) :
    (x + 1 + 2 * Real.sqrt x) ^ 3 < x ^ 4 := by
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  have hfac : x + 1 + 2 * Real.sqrt x = (Real.sqrt x + 1) ^ 2 := by nlinarith
  have hlhs_pos : 0 ≤ (Real.sqrt x + 1) ^ 3 := by positivity
  have hrhs_pos : 0 ≤ x ^ 2 := by positivity
  have hcube : (Real.sqrt x + 1) ^ 3 < x ^ 2 := by
    have hdiff_pos : 0 < x ^ 2 - 3 * x - 1 := by nlinarith
    have hsq_lt : (Real.sqrt x * (x + 3)) ^ 2 < (x ^ 2 - 3 * x - 1) ^ 2 := by
      have hid : (x ^ 2 - 3 * x - 1) ^ 2 - x * (x + 3) ^ 2 =
          x ^ 3 * (x - 7) + x * (x - 3) + 1 := by ring
      have hpos : 0 < x ^ 3 * (x - 7) + x * (x - 3) + 1 := by
        have h1 : 0 ≤ x ^ 3 * (x - 7) := mul_nonneg (by positivity) (by linarith)
        have h2 : 0 ≤ x * (x - 3) := mul_nonneg (by positivity) (by linarith)
        linarith
      have hrew : (Real.sqrt x * (x + 3)) ^ 2 = x * (x + 3) ^ 2 := by
        rw [mul_pow, hsq]
      linarith
    have hlin : Real.sqrt x * (x + 3) < x ^ 2 - 3 * x - 1 := by nlinarith
    have hexp : (Real.sqrt x + 1) ^ 3 = 3 * x + 1 + Real.sqrt x * (x + 3) := by
      calc (Real.sqrt x + 1) ^ 3
          = Real.sqrt x ^ 2 * Real.sqrt x + 3 * Real.sqrt x ^ 2 + 3 * Real.sqrt x + 1 := by ring
        _ = x * Real.sqrt x + 3 * x + 3 * Real.sqrt x + 1 := by rw [hsq]
        _ = 3 * x + 1 + Real.sqrt x * (x + 3) := by ring
    linarith
  rw [hfac]
  calc ((Real.sqrt x + 1) ^ 2) ^ 3
      = ((Real.sqrt x + 1) ^ 3) ^ 2 := by ring
    _ < (x ^ 2) ^ 2 := by nlinarith
    _ = x ^ 4 := by ring

/-- **Unconditional `|E(𝔽_p)|³ < p⁴` for every prime `p ≥ 7`** and every elliptic curve
`W : WeierstrassCurve (ZMod p)`. -/
theorem card_point_cubed_lt_p_pow_four {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    letI : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
    (Fintype.card W.toAffine.Point) ^ 3 < p ^ 4 := by
  let _ : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
  have hp2 : p ≠ 2 := by omega
  have hhasse := hasse_bound_weierstrass_zmod hp2 W
  have hle_real : (Fintype.card W.toAffine.Point : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by
    have h1 := (abs_le.mp hhasse).2
    push_cast at h1
    linarith
  have hcube_real : ((Fintype.card W.toAffine.Point : ℝ)) ^ 3 < ((p : ℝ)) ^ 4 := by
    have h0 : 0 ≤ (Fintype.card W.toAffine.Point : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card W.toAffine.Point : ℝ) ^ 3
        ≤ ((p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ)) ^ 3 := by gcongr
      _ < (p : ℝ) ^ 4 := hasse_upper_cubed_lt_pow_four (by exact_mod_cast hp7)
  exact_mod_cast hcube_real

/-- **Unconditional `ℓ³ < p⁴` for every prime `p ≥ 5`**, every elliptic curve
`W : WeierstrassCurve (ZMod p)`, and every prime `ℓ ∣ |W.toAffine.Point|`. -/
theorem prime_order_cubed_lt_p_pow_four_weierstrass {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hdiv : ℓ ∣ letI : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
                Fintype.card W.toAffine.Point) :
    ℓ ^ 3 < p ^ 4 := by
  let _ : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
  have hpos : 0 < Fintype.card W.toAffine.Point :=
    Fintype.card_pos_iff.mpr ⟨WeierstrassCurve.Affine.Point.zero⟩
  have hℓ_le : ℓ ≤ Fintype.card W.toAffine.Point := Nat.le_of_dvd hpos hdiv
  by_cases hp7 : 7 ≤ p
  · calc ℓ ^ 3
        ≤ (Fintype.card W.toAffine.Point) ^ 3 := Nat.pow_le_pow_left hℓ_le 3
      _ < p ^ 4 := card_point_cubed_lt_p_pow_four hp7 W
  · have hp_eq5 : p = 5 := by
      have hp_prime : p.Prime := Fact.out
      interval_cases p
      · exact rfl
      · exfalso; norm_num at hp_prime
    subst hp_eq5
    have hhasse := hasse_bound_weierstrass_zmod (p := 5) (by decide) W
    have hsqrt_lt : 2 * Real.sqrt (5 : ℝ) < 5 := by
      have hsq : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hs0 : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg 5
      nlinarith
    have hcard_lt11 : (Fintype.card W.toAffine.Point : ℝ) < 11 := by
      have h1 := (abs_le.mp hhasse).2
      push_cast at h1
      linarith
    have hcard_le10 : Fintype.card W.toAffine.Point ≤ 10 := by
      have : Fintype.card W.toAffine.Point < 11 := by exact_mod_cast hcard_lt11
      omega
    have hℓ_le10 : ℓ ≤ 10 := le_trans hℓ_le hcard_le10
    have hℓ_le7 : ℓ ≤ 7 := by
      have h2 := hℓ.two_le
      interval_cases ℓ
      all_goals
        first
        | omega
        | (exfalso; norm_num at hℓ)
    calc ℓ ^ 3 ≤ 7 ^ 3 := Nat.pow_le_pow_left hℓ_le7 3
      _ < 5 ^ 4 := by norm_num

/-- **Unconditional `ℓ³ < p⁴` for every prime `p ≥ 5`**, every nonsingular short Weierstrass
curve `y² = x³ + A x + B` over `ZMod p`, and every prime `ℓ ∣ |W.toAffine.Point|`. -/
theorem prime_order_cubed_lt_p_pow_four {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (A B : ZMod p) [hE : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve (ZMod p)).IsElliptic]
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hdiv : ℓ ∣ let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, A, B⟩
                letI : Fintype W.toAffine.Point := Fintype.ofEquiv (Option _) W.toAffine.pointEquiv.symm
                Fintype.card W.toAffine.Point) :
    ℓ ^ 3 < p ^ 4 :=
  prime_order_cubed_lt_p_pow_four_weierstrass hp5 ⟨0, 0, 0, A, B⟩ hℓ hdiv

end Track5CubicSplit
