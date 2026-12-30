import GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Hasse

/-!
# All-Characteristic Hasse Theorem Bridge (Including `char = 2` / `𝔽_{2^m}`)

Certified Lean 4.36.0 bridge wrapping `GaussianFoundations.SlidingFunctions.Elliptic.hasse`
(imported from `github.com/constantterm/gln`, Apache-2.0) into ergonomic, cryptography-ready
forms covering **every finite field `F` of arbitrary characteristic**, specifically closing the
characteristic-2 (`𝔽_{2^m}`) boundary outside `AntPrimeWeil.WeilCharSum`:

1. **All-characteristic projective & affine Hasse bounds** (`hasse_all_char_int_sq`,
   `hasse_all_char_abs_real`, `hasse_all_char_interval`, `hasse_all_char_affine_int_sq`,
   `hasse_all_char_affine_abs_real`, `hasse_all_char_affine_fintype_abs_real`).
2. **Explicit `𝔽_{2^m}` (`GaloisField 2 m`) theorems** (`hasse_galoisField_two_int_sq`,
   `hasse_galoisField_two_abs_real`, `hasse_galoisField_two_affine_abs_real`,
   `hasse_galoisField_two_interval`, `hasse_galoisField_two_card_ge_four`).
3. **Explicit Binary Ordinary (`y² + xy = x³ + a₂x² + a₆`, NIST B and K curves) and Binary
   Supersingular (`y² + a₃y = x³ + a₄x + a₆`) point-count bounds** over every finite field
   with `CharP F 2` (and specialized to `GaloisField 2 m`).
4. **Short Weierstrass (`y² = x³ + ax + b`) point-count bound** over every odd-characteristic
   finite field (`ringChar F ≠ 2`), ready for direct side-by-side comparison with
   `AntPrimeWeil.WeilCharSum` / `DbSp2sAntBridge`.
-/

noncomputable section

namespace GlnHasseBridge

open WeierstrassCurve Affine

/-! ## Part 1: Projective-to-Affine Equivalence & All-Characteristic Hasse Bounds -/

/-- For any elliptic curve `W` over a field `F`, `W.toAffine.Point` is in explicit bijection
with `Option {p : F × F // W.toAffine.Equation p.1 p.2}` (mapping `Point.zero` to `none`
and `Point.some x y h` to `some ⟨(x, y), h.1⟩`). -/
def pointEquivOptionAffine {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] :
    W.toAffine.Point ≃ Option {p : F × F // W.toAffine.Equation p.1 p.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 (equation_iff_nonsingular.mp p.2)
  left_inv
    | .zero => rfl
    | .some _ _ _ => rfl
  right_inv
    | none => rfl
    | some ⟨(_, _), _⟩ => rfl

/-- Exact point-count identity `#E(F) = #E_aff(F) + 1` for every elliptic curve over a
finite field `F` (all characteristics). -/
theorem natCard_point_eq_affine_add_one {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} + 1 := by
  rw [Nat.card_congr (pointEquivOptionAffine W), Finite.card_option]

/-- **All-characteristic Hasse theorem (integer-square form)**: for every finite field `F`
(including `char F = 2` and `char F = 3`) and every elliptic Weierstrass curve `W / F`,
`(|F| + 1 - #E(F))² ≤ 4 |F|`. -/
theorem hasse_all_char_int_sq {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤ 4 * (Nat.card F : ℤ) :=
  GaussianFoundations.SlidingFunctions.Elliptic.hasse W

/-- Helper: `(a : ℝ) ^ 2 ≤ 4 * q` with `0 ≤ q` implies `|a| ≤ 2 * √q`. -/
private theorem abs_le_two_mul_sqrt_of_sq_le {a q : ℝ} (hq : 0 ≤ q) (h : a ^ 2 ≤ 4 * q) :
    |a| ≤ 2 * Real.sqrt q := by
  have h1 : |a| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hq]
    linarith
  have h2 : 0 ≤ 2 * Real.sqrt q := by positivity
  nlinarith [abs_nonneg a, sq_nonneg (2 * Real.sqrt q - |a|)]

/-- **All-characteristic Hasse theorem (real absolute-value form)**:
`|#E(F) - (|F| + 1)| ≤ 2 √|F|` for every finite field `F` of arbitrary characteristic. -/
theorem hasse_all_char_abs_real {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    |(Nat.card W.toAffine.Point : ℝ) - ((Nat.card F : ℝ) + 1)| ≤
      2 * Real.sqrt (Nat.card F : ℝ) := by
  have hZ := hasse_all_char_int_sq W
  have hR : ((Nat.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ)) ^ 2 ≤
      4 * (Nat.card F : ℝ) := by
    exact_mod_cast hZ
  have habs := abs_le_two_mul_sqrt_of_sq_le (Nat.cast_nonneg (Nat.card F)) hR
  rwa [abs_sub_comm] at habs

/-- **All-characteristic Hasse interval**:
`|F| + 1 - 2 √|F| ≤ #E(F) ≤ |F| + 1 + 2 √|F|`. -/
theorem hasse_all_char_interval {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card F : ℝ) + 1 - 2 * Real.sqrt (Nat.card F : ℝ) ≤ (Nat.card W.toAffine.Point : ℝ) ∧
    (Nat.card W.toAffine.Point : ℝ) ≤ (Nat.card F : ℝ) + 1 + 2 * Real.sqrt (Nat.card F : ℝ) := by
  have h := abs_sub_le_iff.mp (hasse_all_char_abs_real W)
  constructor <;> linarith

/-- **All-characteristic affine Hasse theorem (integer-square form)**:
`(|F| - #E_aff(F))² ≤ 4 |F|`. -/
theorem hasse_all_char_affine_int_sq {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ((Nat.card F : ℤ) - (Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ) := by
  have h := hasse_all_char_int_sq W
  rw [natCard_point_eq_affine_add_one W] at h
  push_cast at h
  have heq :
      (Nat.card F : ℤ) + 1 - ((Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} : ℤ) + 1) =
        (Nat.card F : ℤ) - (Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} : ℤ) := by ring
  rwa [heq] at h

/-- **All-characteristic affine Hasse theorem (real `Nat.card` form)**:
`|#E_aff(F) - |F|| ≤ 2 √|F|`. -/
theorem hasse_all_char_affine_abs_real {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    |(Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} : ℝ) - (Nat.card F : ℝ)| ≤
      2 * Real.sqrt (Nat.card F : ℝ) := by
  have hZ := hasse_all_char_affine_int_sq W
  have hR : ((Nat.card F : ℝ) - (Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} : ℝ)) ^ 2 ≤
      4 * (Nat.card F : ℝ) := by
    exact_mod_cast hZ
  have habs := abs_le_two_mul_sqrt_of_sq_le (Nat.cast_nonneg (Nat.card F)) hR
  rwa [abs_sub_comm] at habs

/-- **All-characteristic affine Hasse theorem (`Fintype.card` form)**, matching the signature
of `DbSp2sClean.WeilCharacterSums.hyperelliptic_point_count_weil` at genus `g = 1` without
any `ringChar F ≠ 2` hypothesis. -/
theorem hasse_all_char_affine_fintype_abs_real {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    [Fintype {p : F × F // W.toAffine.Equation p.1 p.2}] :
    |(Fintype.card {p : F × F // W.toAffine.Equation p.1 p.2} : ℝ) - (Fintype.card F : ℝ)| ≤
      2 * Real.sqrt (Fintype.card F : ℝ) := by
  simpa only [Nat.card_eq_fintype_card] using hasse_all_char_affine_abs_real W

/-! ## Part 2: Explicit `𝔽_{2^m}` (`GaloisField 2 m`) Hasse Bounds -/

private theorem natCard_galoisField_two {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (GaloisField 2 m) = 2 ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact GaloisField.card 2 m (by omega)

/-- **Hasse theorem over `𝔽_{2^m}` (integer-square form)** for every `m ≥ 1`. -/
theorem hasse_galoisField_two_int_sq {m : ℕ} (hm : 1 ≤ m)
    (W : WeierstrassCurve (GaloisField 2 m)) [W.IsElliptic] :
    ((2 : ℤ) ^ m + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤ 4 * (2 : ℤ) ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := hasse_all_char_int_sq W
  rw [natCard_galoisField_two hm] at h
  simpa using h

/-- **Hasse theorem over `𝔽_{2^m}` (real absolute-value form)** for every `m ≥ 1`. -/
theorem hasse_galoisField_two_abs_real {m : ℕ} (hm : 1 ≤ m)
    (W : WeierstrassCurve (GaloisField 2 m)) [W.IsElliptic] :
    |(Nat.card W.toAffine.Point : ℝ) - ((2 : ℝ) ^ m + 1)| ≤ 2 * Real.sqrt ((2 : ℝ) ^ m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := hasse_all_char_abs_real W
  rw [natCard_galoisField_two hm] at h
  simpa using h

/-- **Affine Hasse theorem over `𝔽_{2^m}` (real form)** for every `m ≥ 1`. -/
theorem hasse_galoisField_two_affine_abs_real {m : ℕ} (hm : 1 ≤ m)
    (W : WeierstrassCurve (GaloisField 2 m)) [W.IsElliptic] :
    |(Nat.card {p : GaloisField 2 m × GaloisField 2 m // W.toAffine.Equation p.1 p.2} : ℝ) -
        (2 : ℝ) ^ m| ≤
      2 * Real.sqrt ((2 : ℝ) ^ m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := hasse_all_char_affine_abs_real W
  rw [natCard_galoisField_two hm] at h
  simpa using h

/-- **Explicit Hasse interval over `𝔽_{2^m}`** for every `m ≥ 1`. -/
theorem hasse_galoisField_two_interval {m : ℕ} (hm : 1 ≤ m)
    (W : WeierstrassCurve (GaloisField 2 m)) [W.IsElliptic] :
    (2 : ℝ) ^ m + 1 - 2 * Real.sqrt ((2 : ℝ) ^ m) ≤ (Nat.card W.toAffine.Point : ℝ) ∧
    (Nat.card W.toAffine.Point : ℝ) ≤ (2 : ℝ) ^ m + 1 + 2 * Real.sqrt ((2 : ℝ) ^ m) := by
  have h := abs_sub_le_iff.mp (hasse_galoisField_two_abs_real hm W)
  constructor <;> linarith

/-- Every elliptic curve over `𝔽_{2^m}` with `m ≥ 3` has at least `4` rational points
(and therefore at least `3` affine points). Sharp: `#E(𝔽_2) = 1` and `#E(𝔽_4) = 1` occur. -/
theorem hasse_galoisField_two_card_ge_four {m : ℕ} (hm : 3 ≤ m)
    (W : WeierstrassCurve (GaloisField 2 m)) [W.IsElliptic] :
    4 ≤ Nat.card W.toAffine.Point := by
  have hsq := hasse_galoisField_two_int_sq (by omega : 1 ≤ m) W
  have hq : (8 : ℤ) ≤ (2 : ℤ) ^ m := by
    have : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  by_contra hlt
  push Not at hlt
  have hN : (Nat.card W.toAffine.Point : ℤ) ≤ 3 := by exact_mod_cast (Nat.le_pred_of_lt hlt)
  have hdiff : (2 : ℤ) ^ m - 2 ≤ (2 : ℤ) ^ m + 1 - (Nat.card W.toAffine.Point : ℤ) := by omega
  have hnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ m - 2 := by omega
  have hsq_lb : ((2 : ℤ) ^ m - 2) ^ 2 ≤
      ((2 : ℤ) ^ m + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 :=
    pow_le_pow_left₀ hnonneg hdiff 2
  nlinarith

/-! ## Part 3: Explicit Binary Ordinary (NIST B & K Curves) & Binary Supersingular Curves -/

/-- Standard ordinary (non-supersingular) binary elliptic curve in characteristic 2:
`y² + x y = x³ + a₂ x² + a₆` (covers all NIST B-163/233/283/409/571 and K-163/233/283/409/571). -/
def binaryOrdinaryCurve {F : Type*} [Field F] (a₂ a₆ : F) : WeierstrassCurve F :=
  ⟨1, a₂, 0, 0, a₆⟩

/-- Over any field of characteristic 2, the discriminant of `y² + xy = x³ + a₂x² + a₆` is `a₆`. -/
theorem binaryOrdinaryCurve_delta {F : Type*} [Field F] [CharP F 2] (a₂ a₆ : F) :
    (binaryOrdinaryCurve a₂ a₆).Δ = a₆ := by
  have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  simp only [binaryOrdinaryCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination (-a₆ - 6 * a₂ * a₆ - 24 * a₂ ^ 2 * a₆ - 32 * a₂ ^ 3 * a₆ - 216 * a₆ ^ 2) * h2

/-- `y² + xy = x³ + a₂x² + a₆` over a characteristic-2 field is elliptic iff `a₆ ≠ 0`. -/
theorem binaryOrdinaryCurve_isElliptic {F : Type*} [Field F] [CharP F 2]
    {a₂ a₆ : F} (ha₆ : a₆ ≠ 0) : (binaryOrdinaryCurve a₂ a₆).IsElliptic := by
  refine ⟨?_⟩
  rw [binaryOrdinaryCurve_delta]
  exact isUnit_iff_ne_zero.mpr ha₆

/-- **Unconditional Hasse bound for ordinary binary elliptic curves** (`y² + xy = x³ + a₂x² + a₆`,
`a₆ ≠ 0`) over any finite field `F` of characteristic 2. -/
theorem hasse_binary_ordinary_point_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (a₂ a₆ : F) (ha₆ : a₆ ≠ 0) :
    |(Fintype.card {p : F × F // p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 + a₂ * p.1 ^ 2 + a₆} : ℝ) -
        (Fintype.card F : ℝ)| ≤
      2 * Real.sqrt (Fintype.card F : ℝ) := by
  have : (binaryOrdinaryCurve a₂ a₆).IsElliptic := binaryOrdinaryCurve_isElliptic ha₆
  have heq : {p : F × F // p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 + a₂ * p.1 ^ 2 + a₆} ≃
      {p : F × F // (binaryOrdinaryCurve a₂ a₆).toAffine.Equation p.1 p.2} :=
    Equiv.subtypeEquivRight fun p => by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [binaryOrdinaryCurve]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr heq, ← Nat.card_eq_fintype_card]
  exact hasse_all_char_affine_abs_real (binaryOrdinaryCurve a₂ a₆)

/-- **Unconditional Hasse bound for ordinary binary elliptic curves over `𝔽_{2^m}`**
(`y² + xy = x³ + a₂x² + a₆`, `a₆ ≠ 0`, `m ≥ 1`). -/
theorem hasse_binary_ordinary_galoisField_two {m : ℕ} (hm : 1 ≤ m)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)]
    (a₂ a₆ : GaloisField 2 m) (ha₆ : a₆ ≠ 0) :
    |(Fintype.card {p : GaloisField 2 m × GaloisField 2 m //
        p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 + a₂ * p.1 ^ 2 + a₆} : ℝ) - (2 : ℝ) ^ m| ≤
      2 * Real.sqrt ((2 : ℝ) ^ m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := hasse_binary_ordinary_point_count a₂ a₆ ha₆
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, natCard_galoisField_two hm]
  rw [hcard] at h
  simpa using h

/-- Standard supersingular binary elliptic curve in characteristic 2:
`y² + a₃ y = x³ + a₄ x + a₆`. -/
def binarySupersingularCurve {F : Type*} [Field F] (a₃ a₄ a₆ : F) : WeierstrassCurve F :=
  ⟨0, 0, a₃, a₄, a₆⟩

/-- Over any field of characteristic 2, the discriminant of `y² + a₃y = x³ + a₄x + a₆` is `a₃⁴`. -/
theorem binarySupersingularCurve_delta {F : Type*} [Field F] [CharP F 2] (a₃ a₄ a₆ : F) :
    (binarySupersingularCurve a₃ a₄ a₆).Δ = a₃ ^ 4 := by
  have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  simp only [binarySupersingularCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination (-14 * a₃ ^ 4 - 108 * a₃ ^ 2 * a₆ - 216 * a₆ ^ 2 - 32 * a₄ ^ 3) * h2

/-- `y² + a₃y = x³ + a₄x + a₆` over a characteristic-2 field is elliptic iff `a₃ ≠ 0`. -/
theorem binarySupersingularCurve_isElliptic {F : Type*} [Field F] [CharP F 2]
    {a₃ a₄ a₆ : F} (ha₃ : a₃ ≠ 0) : (binarySupersingularCurve a₃ a₄ a₆).IsElliptic := by
  refine ⟨?_⟩
  rw [binarySupersingularCurve_delta]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero 4 ha₃)

/-- **Unconditional Hasse bound for supersingular binary elliptic curves**
(`y² + a₃y = x³ + a₄x + a₆`, `a₃ ≠ 0`) over any finite field `F` of characteristic 2. -/
theorem hasse_binary_supersingular_point_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (a₃ a₄ a₆ : F) (ha₃ : a₃ ≠ 0) :
    |(Fintype.card {p : F × F // p.2 ^ 2 + a₃ * p.2 = p.1 ^ 3 + a₄ * p.1 + a₆} : ℝ) -
        (Fintype.card F : ℝ)| ≤
      2 * Real.sqrt (Fintype.card F : ℝ) := by
  have : (binarySupersingularCurve a₃ a₄ a₆).IsElliptic :=
    binarySupersingularCurve_isElliptic ha₃
  have heq : {p : F × F // p.2 ^ 2 + a₃ * p.2 = p.1 ^ 3 + a₄ * p.1 + a₆} ≃
      {p : F × F // (binarySupersingularCurve a₃ a₄ a₆).toAffine.Equation p.1 p.2} :=
    Equiv.subtypeEquivRight fun p => by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [binarySupersingularCurve]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr heq, ← Nat.card_eq_fintype_card]
  exact hasse_all_char_affine_abs_real (binarySupersingularCurve a₃ a₄ a₆)

/-- **Unconditional Hasse bound for supersingular binary elliptic curves over `𝔽_{2^m}`**
(`y² + a₃y = x³ + a₄x + a₆`, `a₃ ≠ 0`, `m ≥ 1`). -/
theorem hasse_binary_supersingular_galoisField_two {m : ℕ} (hm : 1 ≤ m)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)]
    (a₃ a₄ a₆ : GaloisField 2 m) (ha₃ : a₃ ≠ 0) :
    |(Fintype.card {p : GaloisField 2 m × GaloisField 2 m //
        p.2 ^ 2 + a₃ * p.2 = p.1 ^ 3 + a₄ * p.1 + a₆} : ℝ) - (2 : ℝ) ^ m| ≤
      2 * Real.sqrt ((2 : ℝ) ^ m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := hasse_binary_supersingular_point_count a₃ a₄ a₆ ha₃
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, natCard_galoisField_two hm]
  rw [hcard] at h
  simpa using h

/-! ## Part 4: Short Weierstrass Form (`y² = x³ + a x + b`) in Odd Characteristic -/

/-- Short Weierstrass curve `y² = x³ + a x + b`. -/
def shortWeierstrassCurve {F : Type*} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, a, b⟩

/-- Exact discriminant formula `Δ = -16 (4 a³ + 27 b²)` for `y² = x³ + a x + b`. -/
theorem shortWeierstrassCurve_delta {F : Type*} [Field F] (a b : F) :
    (shortWeierstrassCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `y² = x³ + a x + b` over any field with `ringChar F ≠ 2` is elliptic whenever
`4 a³ + 27 b² ≠ 0`. -/
theorem shortWeierstrassCurve_isElliptic {F : Type*} [Field F] (hF : ringChar F ≠ 2)
    {a b : F} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (shortWeierstrassCurve a b).IsElliptic := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by exact_mod_cast h)
    have hprime_or_zero := CharP.char_is_prime_or_zero F (ringChar F)
    rcases hprime_or_zero with hp | h0
    · exact hF ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    · rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by norm_num)
  have h16 : (-16 : F) ≠ 0 := by
    have : (-16 : F) = -(2 : F) ^ 4 := by norm_num
    rw [this]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2)
  refine ⟨?_⟩
  rw [shortWeierstrassCurve_delta]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero h16 hdisc)

/-- **Hasse bound for short Weierstrass curves `y² = x³ + a x + b`** over every
odd-characteristic finite field (`ringChar F ≠ 2`, `4 a³ + 27 b² ≠ 0`), derived directly
from `GaussianFoundations.SlidingFunctions.Elliptic.hasse`. -/
theorem hasse_short_weierstrass_point_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a b : F) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    |(Fintype.card {p : F × F // p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b} : ℝ) -
        (Fintype.card F : ℝ)| ≤
      2 * Real.sqrt (Fintype.card F : ℝ) := by
  have : (shortWeierstrassCurve a b).IsElliptic := shortWeierstrassCurve_isElliptic hF hdisc
  have heq : {p : F × F // p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b} ≃
      {p : F × F // (shortWeierstrassCurve a b).toAffine.Equation p.1 p.2} :=
    Equiv.subtypeEquivRight fun p => by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [shortWeierstrassCurve]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr heq, ← Nat.card_eq_fintype_card]
  exact hasse_all_char_affine_abs_real (shortWeierstrassCurve a b)

end GlnHasseBridge
