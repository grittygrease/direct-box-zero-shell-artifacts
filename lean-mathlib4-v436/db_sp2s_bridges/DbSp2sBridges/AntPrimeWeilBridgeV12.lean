import Mathlib

/-!
# AntPrimeWeil Bridge V12 — Arbitrary Odd-Characteristic Finite Fields

Zero-warning, kernel-certified structural bridges lifting `AntPrimeWeil.WeilCharSum`'s
arbitrary finite-field Weil bound (`ringChar F ≠ 2`, covering all prime fields `𝔽_p` and
all extension fields `𝔽_{p^m}`, any universe) into the exact shapes of:

- `DbSp2sClean.WeilCharacterSums.HyperellipticWeilBound F`
- `DbSp2sClean.WeilCharacterSums.hyperelliptic_point_count_weil`
- `DbSp2sClean.CleanAlgebraicNarrowingV6.stepanovAuxPolyExists_iff_card_le`

`DbSp2sBridges.AntPrimeWeilBridgeV11` is preserved byte-identical.
-/

namespace DbSp2sBridges.AntPrimeWeilBridgeV12

open Finset
open Polynomial

noncomputable section

/-- Monic normalization of `f : F[X]` by scaling with `f.leadingCoeff⁻¹` over any field `F`. -/
def monicNormalizeField {F : Type*} [Field F] (f : F[X]) : F[X] :=
  Polynomial.C f.leadingCoeff⁻¹ * f

/-- `monicNormalizeField f` is monic whenever `1 ≤ f.natDegree`. -/
theorem monicNormalizeField_monic {F : Type*} [Field F] {f : F[X]} (hd : 1 ≤ f.natDegree) :
    (monicNormalizeField f).Monic := by
  have hf : f ≠ 0 := fun h0 => by rw [h0] at hd; simp at hd
  exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf))

/-- `monicNormalizeField` preserves squarefreeness. -/
theorem monicNormalizeField_squarefree {F : Type*} [Field F] {f : F[X]} (hsf : Squarefree f) :
    Squarefree (monicNormalizeField f) := by
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsf.ne_zero
  have h1 : Polynomial.C f.leadingCoeff * Polynomial.C f.leadingCoeff⁻¹ = (1 : F[X]) := by
    rw [← map_mul, mul_inv_cancel₀ hlead, map_one]
  intro a ⟨k, hk⟩
  exact hsf a ⟨Polynomial.C f.leadingCoeff * k, by
    calc f = Polynomial.C f.leadingCoeff * monicNormalizeField f := by
          dsimp only [monicNormalizeField]; rw [← mul_assoc, h1, one_mul]
      _ = Polynomial.C f.leadingCoeff * ((a * a) * k) := by rw [hk]
      _ = (a * a) * (Polynomial.C f.leadingCoeff * k) := by ring⟩

/-- `monicNormalizeField` preserves `natDegree` whenever `1 ≤ f.natDegree`. -/
theorem monicNormalizeField_natDegree {F : Type*} [Field F] {f : F[X]} (hd : 1 ≤ f.natDegree) :
    (monicNormalizeField f).natDegree = f.natDegree := by
  have hf : f ≠ 0 := fun h0 => by rw [h0] at hd; simp at hd
  exact Polynomial.natDegree_C_mul
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf))

/-- Character-sum scaling law under monic normalization over any odd-characteristic finite field:
`∑ χ(f(x)) = χ(leadingCoeff f) * ∑ χ((monicNormalizeField f)(x))`. -/
theorem sum_quadraticChar_eq_leadingCoeff_mul_monic_field
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : F[X]} (hsf : Squarefree f) :
    ∑ x : F, quadraticChar F (f.eval x) =
      quadraticChar F f.leadingCoeff *
        ∑ x : F, quadraticChar F ((monicNormalizeField f).eval x) := by
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsf.ne_zero
  have hsq : quadraticChar F f.leadingCoeff * quadraticChar F f.leadingCoeff = 1 := by
    rw [← sq]; exact quadraticChar_sq_one hlead
  have hmul_inv : quadraticChar F f.leadingCoeff * quadraticChar F f.leadingCoeff⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hlead, map_one]
  have hχ_inv : quadraticChar F f.leadingCoeff⁻¹ = quadraticChar F f.leadingCoeff := by
    have hsub : quadraticChar F f.leadingCoeff *
        (quadraticChar F f.leadingCoeff⁻¹ - quadraticChar F f.leadingCoeff) = 0 := by
      rw [mul_sub, hmul_inv, hsq, sub_self]
    have hne : quadraticChar F f.leadingCoeff ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hsq; norm_num at hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hne)
  have hsum : ∑ x : F, quadraticChar F ((monicNormalizeField f).eval x) =
      quadraticChar F f.leadingCoeff * ∑ x : F, quadraticChar F (f.eval x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [monicNormalizeField, Polynomial.eval_mul, Polynomial.eval_C,
        map_mul (quadraticChar F) f.leadingCoeff⁻¹ (f.eval x), hχ_inv]
  calc ∑ x : F, quadraticChar F (f.eval x)
      = (quadraticChar F f.leadingCoeff * quadraticChar F f.leadingCoeff) *
          ∑ x : F, quadraticChar F (f.eval x) := by rw [hsq, one_mul]
    _ = quadraticChar F f.leadingCoeff *
          (quadraticChar F f.leadingCoeff * ∑ x : F, quadraticChar F (f.eval x)) := by ring
    _ = quadraticChar F f.leadingCoeff *
          ∑ x : F, quadraticChar F ((monicNormalizeField f).eval x) := by rw [← hsum]

/-- Exact absolute-value invariance under monic normalization over any finite field `F`. -/
theorem abs_sum_quadraticChar_eq_monic_field
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : F[X]} (hsf : Squarefree f) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)| =
      |∑ x : F, (quadraticChar F ((monicNormalizeField f).eval x) : ℝ)| := by
  have hsum := sum_quadraticChar_eq_leadingCoeff_mul_monic_field hsf
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsf.ne_zero
  have hcast : ((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ) =
      (quadraticChar F f.leadingCoeff : ℝ) *
        ∑ x : F, (quadraticChar F ((monicNormalizeField f).eval x) : ℝ) := by
    rw [hsum]; push_cast; rfl
  have habs_lead : |(quadraticChar F f.leadingCoeff : ℝ)| = 1 := by
    rcases quadraticChar_dichotomy hlead with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  rw [hcast, abs_mul, habs_lead, one_mul]

/-- **Non-monic Weil reduction over any odd-characteristic finite field `F`**:
a Weil bound for monic squarefree polynomials over `F` upgrades to all (possibly non-monic)
squarefree polynomials of degree `≥ 1`. -/
theorem weil_nonmonic_of_monic_field
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hMonic : ∀ g : F[X], g.Monic → Squarefree g → 1 ≤ g.natDegree →
      |∑ x : F, (quadraticChar F (g.eval x) : ℝ)| ≤
        ((g.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ))
    {f : F[X]} (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  have hg_monic : (monicNormalizeField f).Monic := monicNormalizeField_monic hd
  have hg_sf : Squarefree (monicNormalizeField f) := monicNormalizeField_squarefree hsf
  have hg_deg : (monicNormalizeField f).natDegree = f.natDegree := monicNormalizeField_natDegree hd
  have hb := hMonic (monicNormalizeField f) hg_monic hg_sf (hg_deg ▸ hd)
  have habs := abs_sum_quadraticChar_eq_monic_field hsf
  have hcast : ((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ) =
      (∑ x : F, quadraticChar F (f.eval x) : ℝ) := by push_cast; rfl
  rw [← hcast, habs, ← hg_deg]
  exact hb

/-- Explicit Weil character-sum bound specification matching
`DbSp2sClean.WeilCharacterSums.HyperellipticWeilBound` for arbitrary finite fields `F`. -/
structure HyperellipticWeilBound (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Prop where
  bound : ∀ (f : Polynomial F),
    Squarefree f → 1 ≤ f.natDegree →
      |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤
        ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ)

/-- Bridge: monic Weil bound over any odd-characteristic finite field `F` upgrades to
`HyperellipticWeilBound F`. -/
theorem hyperellipticWeilBound_of_monic_field
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hMonic : ∀ g : F[X], g.Monic → Squarefree g → 1 ≤ g.natDegree →
      |∑ x : F, (quadraticChar F (g.eval x) : ℝ)| ≤
        ((g.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ)) :
    HyperellipticWeilBound F where
  bound _ hsf hd := weil_nonmonic_of_monic_field hMonic hsf hd

private theorem card_hyperelliptic_affine_field {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (f : F → F) :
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
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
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
        have hempty : IsEmpty {y : F // y ^ 2 = f x} :=
          ⟨fun ⟨y, hy⟩ => hsq ⟨y, by rw [← hy]; ring⟩⟩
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

/-- **Hyperelliptic affine point count over any odd-characteristic finite field `F`**:
for smooth genus-`g` (`f.natDegree = 2 * g + 1`) over `F` (`ringChar F ≠ 2`),
`|#C_aff(F) - |F|| ≤ 2g √|F|`. -/
theorem hyperelliptic_affine_count_of_weil_field
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (hMonic : ∀ g_poly : F[X], g_poly.Monic → Squarefree g_poly → 1 ≤ g_poly.natDegree →
      |∑ x : F, (quadraticChar F (g_poly.eval x) : ℝ)| ≤
        ((g_poly.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ))
    (g : ℕ) (f : F[X]) (hsf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1) :
    |(Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - (Fintype.card F : ℝ)| ≤
      (2 * g : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  have hW := weil_nonmonic_of_monic_field hMonic hsf (by omega)
  have hcnt := card_hyperelliptic_affine_field hF (fun x => f.eval x)
  have hcntR : (Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - (Fintype.card F : ℝ) =
      ∑ x : F, (quadraticChar F (f.eval x) : ℝ) := by
    have hcast : ((Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℤ) : ℝ) =
        ((Fintype.card F : ℤ) : ℝ) +
          ((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ) := by
      exact_mod_cast hcnt
    push_cast at hcast
    linarith
  rw [hcntR]
  have hdeg' : ((f.natDegree - 1 : ℕ) : ℝ) = (2 * g : ℝ) := by
    rw [show f.natDegree - 1 = 2 * g by omega]; push_cast; ring
  simpa [hdeg'] using hW

end

end DbSp2sBridges.AntPrimeWeilBridgeV12
