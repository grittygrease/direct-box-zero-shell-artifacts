import AntPrimeWeil.PrimeSumCert2Pow22
import AntPrimeWeil.PrimeSumEnvelope2Pow22
import AntPrimeWeil.StieltjesPrimeSum
import AntPrimeWeil.WeilCharSum
import DbSp2sClean.ExplicitPNT
import DbSp2sClean.WeilCharacterSums
import DbSp2sClean.CleanAlgebraicNarrowingV6
import DbSp2sBridges.AntPrimeWeilBridgeV11
import DbSp2sBridges.AntPrimeWeilBridgeV12

/-!
# Cross-Package Discharge Bridge: `AntPrimeWeil` → `DbSp2sClean` via `DbSp2sBridges` (`v11`)

Zero-surrogate literal Lean 4.36.0 kernel link connecting the certified theorems of
`AntPrimeWeil` (`SieveKernelCert`, `PrimeSumCert2Pow22`, `PrimeSumEnvelope2Pow22`,
`StieltjesPrimeSum`, `WeilCharSum`) with `DbSp2sClean.ExplicitPNT`,
`DbSp2sClean.WeilCharacterSums`, `DbSp2sClean.CleanAlgebraicNarrowingV6`, and
`DbSp2sBridges.AntPrimeWeilBridgeV11`:

1. **`ExplicitPNT` prime-sum envelope discharge** (reduces solely to
   `AntPrimeWeil.Dusart2018Thm42k2` ↔ `DbSp2sClean.ExplicitPNT.ExplicitThetaZeroFreeBound`):
   - `explicitThetaZeroFreeBound_iff_dusart2018Thm42k2`
   - `dusart2018Thm42k2_of_dusart2018Bounds`
   - `sumPrimesLe_two_pow_22_le_cert` (unconditional `≤ 612,219,909,155`)
   - `sumPrimesLe_two_pow_22_lt_env_sub_jump` (unconditional `< sumPrimesEnv (2^22) - boundaryJump (2^22)`)
   - `sumPrimesEnv_two_pow_22_abs_lt_cent` (unconditional `±0.01` brackets around
     `614,648,079,301.42` and `598,931,115,255.14` from 15-digit `atanh(1/3)` `Real.log 2`)
   - `sumPrimesLe_le_sumPrimesEnv_of_dusart2018Thm42k2`
   - `sumPrimesLe_le_sumPrimesEnv_of_explicitThetaZeroFreeBound`
   - `sumPrimesLe_le_sumPrimesEnv_of_dusart2018Bounds`
   - `sumPrimesLe_nat_le_sumPrimesEnv_of_dusart2018Thm42k2`
   - `rosser_schoenfeld_tails_of_dusart2018Thm42k2`

2. **`WeilCharacterSums` & `CleanAlgebraicNarrowingV6` unconditional character-sum discharge**
   (ZERO external hypotheses for every odd prime `q`):
   - `hyperellipticWeilBound_zmod`: unconditional inhabitant of
     `DbSp2sClean.WeilCharacterSums.HyperellipticWeilBound (ZMod q)` (discharging arbitrary
     non-monic squarefree polynomials via `DbSp2sBridges.AntPrimeWeilBridgeV11.weil_nonmonic_of_monic`)
   - `hyperelliptic_point_count_weil_zmod`: unconditional smooth genus-`g` affine point count
     `|(C_aff(ZMod q)).card - q| ≤ 2g √q` directly via `DbSp2sClean.WeilCharacterSums.hyperelliptic_point_count_weil`
   - `stepanovAuxPolyExists_zmod`: unconditional inhabitant of
     `DbSp2sClean.WeilCharacterSums.StepanovAuxPolyExists (ZMod q) f (d - 1)`
   - `stepanovAuxPolyExists_zmod_root_sharpened`: unconditional root-sharpened inhabitant
     with `c = (d - 1) - |S₀(f)| / √q`.
-/

namespace DbSp2sAntBridge

open scoped BigOperators Polynomial

/-! ## Part 1: `ExplicitPNT` Prime-Sum Envelope Discharge -/

/-- Exact logical equivalence between `DbSp2sClean.ExplicitPNT.ExplicitThetaZeroFreeBound`
    and `AntPrimeWeil.Dusart2018Thm42k2` (Dusart 2018, Thm. 4.2, `k = 2`). -/
theorem explicitThetaZeroFreeBound_iff_dusart2018Thm42k2 :
    DbSp2sClean.ExplicitPNT.ExplicitThetaZeroFreeBound ↔ AntPrimeWeil.Dusart2018Thm42k2 :=
  ⟨fun h => h.theta_abs_sub_log2, fun h => ⟨h⟩⟩

/-- `DbSp2sClean.ExplicitPNT.Dusart2018Bounds` implies `AntPrimeWeil.Dusart2018Thm42k2`. -/
theorem dusart2018Thm42k2_of_dusart2018Bounds
    (hD : DbSp2sClean.ExplicitPNT.Dusart2018Bounds) : AntPrimeWeil.Dusart2018Thm42k2 :=
  hD.theta_abs_sub_log2

/-- Exact equality between `DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊` and
    `AntPrimeWeil.primeSum x`. -/
theorem sumPrimesLe_eq_primeSum (x : ℝ) :
    DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊ = AntPrimeWeil.primeSum x :=
  DbSp2sBridges.AntPrimeWeilBridgeV11.sum_primes_Icc_two_eq_Icc_zero ⌊x⌋₊

/-- Exact definitional equality between `DbSp2sClean.ExplicitPNT.sumPrimesEnv x` and
    `AntPrimeWeil.primeSumUpper x`. -/
theorem sumPrimesEnv_eq_primeSumUpper (x : ℝ) :
    DbSp2sClean.ExplicitPNT.sumPrimesEnv x = AntPrimeWeil.primeSumUpper x :=
  rfl

/-- Unconditional kernel-certified prime-sum upper bound at `2^22` for
    `DbSp2sClean.ExplicitPNT.sumPrimesLe`. -/
theorem sumPrimesLe_two_pow_22_le_cert :
    DbSp2sClean.ExplicitPNT.sumPrimesLe (2 ^ 22) ≤ (612219909155 : ℝ) := by
  unfold DbSp2sClean.ExplicitPNT.sumPrimesLe
  rw [DbSp2sBridges.AntPrimeWeilBridgeV11.sum_primes_Icc_two_eq_Icc_zero (2 ^ 22)]
  have hcast :
      ∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, (p : ℝ) =
        ((∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
  rw [hcast]
  exact_mod_cast AntPrimeWeil.sum_primes_le_two_pow_22_le

/-- Unconditional strict boundary inequality at `x = 2^22` for
    `DbSp2sClean.ExplicitPNT.sumPrimesLe` and `sumPrimesEnv`. -/
theorem sumPrimesLe_two_pow_22_lt_env_sub_jump :
    DbSp2sClean.ExplicitPNT.sumPrimesLe (2 ^ 22) <
      DbSp2sClean.ExplicitPNT.sumPrimesEnv ((2 : ℝ) ^ 22) -
        AntPrimeWeil.boundaryJump ((2 : ℝ) ^ 22) := by
  unfold DbSp2sClean.ExplicitPNT.sumPrimesLe
  rw [DbSp2sBridges.AntPrimeWeilBridgeV11.sum_primes_Icc_two_eq_Icc_zero (2 ^ 22),
    sumPrimesEnv_eq_primeSumUpper]
  have hcast :
      ∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, (p : ℝ) =
        ((∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
  rw [hcast]
  exact AntPrimeWeil.sum_primes_le_two_pow_22_lt_upper_sub_jump

/-- Unconditional `±0.01` brackets for `DbSp2sClean.ExplicitPNT.sumPrimesEnv (2^22)` and the
    exact boundary-jump sum from the 15-digit `atanh(1/3)` `Real.log 2` enclosure. -/
theorem sumPrimesEnv_two_pow_22_abs_lt_cent :
    |((596946687124 : ℝ) + AntPrimeWeil.boundaryJump ((2 : ℝ) ^ 22)) -
        (598931115255.14 : ℝ)| < (0.01 : ℝ) ∧
    |DbSp2sClean.ExplicitPNT.sumPrimesEnv ((2 : ℝ) ^ 22) -
        (614648079301.42 : ℝ)| < (0.01 : ℝ) :=
  AntPrimeWeil.exact_boundary_jump_abs_lt_cent

/-- **Discharged `ExplicitPNT` prime-sum envelope from `AntPrimeWeil.Dusart2018Thm42k2`**:
    for all `x ≥ 2^22`, `DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊ ≤ sumPrimesEnv x`. -/
theorem sumPrimesLe_le_sumPrimesEnv_of_dusart2018Thm42k2
    (hD : AntPrimeWeil.Dusart2018Thm42k2) {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊ ≤ DbSp2sClean.ExplicitPNT.sumPrimesEnv x := by
  rw [sumPrimesLe_eq_primeSum, sumPrimesEnv_eq_primeSumUpper]
  exact AntPrimeWeil.primeSum_le_upper_of_dusart hD hx

/-- **Discharged `ExplicitPNT` prime-sum envelope from `ExplicitThetaZeroFreeBound`**:
    for all `x ≥ 2^22`, `DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊ ≤ sumPrimesEnv x`. -/
theorem sumPrimesLe_le_sumPrimesEnv_of_explicitThetaZeroFreeBound
    (hE : DbSp2sClean.ExplicitPNT.ExplicitThetaZeroFreeBound) {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊ ≤ DbSp2sClean.ExplicitPNT.sumPrimesEnv x :=
  sumPrimesLe_le_sumPrimesEnv_of_dusart2018Thm42k2
    (explicitThetaZeroFreeBound_iff_dusart2018Thm42k2.mp hE) hx

/-- **Discharged `ExplicitPNT` prime-sum envelope from `Dusart2018Bounds`**:
    for all `x ≥ 2^22`, `DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊ ≤ sumPrimesEnv x`. -/
theorem sumPrimesLe_le_sumPrimesEnv_of_dusart2018Bounds
    (hD : DbSp2sClean.ExplicitPNT.Dusart2018Bounds) {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊ ≤ DbSp2sClean.ExplicitPNT.sumPrimesEnv x :=
  sumPrimesLe_le_sumPrimesEnv_of_dusart2018Thm42k2 (dusart2018Thm42k2_of_dusart2018Bounds hD) hx

/-- Natural-number form: for all `N ≥ 2^22`,
    `DbSp2sClean.ExplicitPNT.sumPrimesLe N ≤ DbSp2sClean.ExplicitPNT.sumPrimesEnv N`. -/
theorem sumPrimesLe_nat_le_sumPrimesEnv_of_dusart2018Thm42k2
    (hD : AntPrimeWeil.Dusart2018Thm42k2) {N : ℕ} (hN : 2 ^ 22 ≤ N) :
    DbSp2sClean.ExplicitPNT.sumPrimesLe N ≤ DbSp2sClean.ExplicitPNT.sumPrimesEnv (N : ℝ) := by
  have h := sumPrimesLe_le_sumPrimesEnv_of_dusart2018Thm42k2 hD (x := (N : ℝ))
    (by exact_mod_cast hN)
  rwa [Nat.floor_natCast] at h

/-- Rosser–Schoenfeld Theorem 9 & 10 tails directly from `AntPrimeWeil.Dusart2018Thm42k2`. -/
theorem rosser_schoenfeld_tails_of_dusart2018Thm42k2
    (hD : AntPrimeWeil.Dusart2018Thm42k2) :
    (∀ x : ℝ, 3594641 ≤ x → Chebyshev.theta x < 1.01624 * x) ∧
    (∀ x : ℝ, 3594641 ≤ x → 0.84 * x < Chebyshev.theta x) ∧
    (∀ x : ℝ, 3594641 ≤ x → 0.93 * x < Chebyshev.theta x) := by
  have hE : DbSp2sClean.ExplicitPNT.ExplicitThetaZeroFreeBound :=
    explicitThetaZeroFreeBound_iff_dusart2018Thm42k2.mpr hD
  exact ⟨DbSp2sClean.ExplicitPNT.rosser_schoenfeld_thm9_tail hE,
    DbSp2sClean.ExplicitPNT.rosser_schoenfeld_thm10_101_tail hE,
    DbSp2sClean.ExplicitPNT.rosser_schoenfeld_thm10_599_tail hE⟩

/-! ## Part 2: Unconditional `WeilCharacterSums` & `StepanovAuxPolyExists` Discharge -/

/-- **Unconditional discharge of `DbSp2sClean.WeilCharacterSums.HyperellipticWeilBound (ZMod q)`**:
    for every odd prime `q`, combines `AntPrimeWeil.weil_quadratic_char_sum_bound` (monic)
    with `DbSp2sBridges.AntPrimeWeilBridgeV11.weil_nonmonic_of_monic` (non-monic reduction)
    to construct a literal inhabitant with ZERO external hypotheses. -/
theorem hyperellipticWeilBound_zmod {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) :
    DbSp2sClean.WeilCharacterSums.HyperellipticWeilBound (ZMod q) where
  bound _ hsf hd :=
    DbSp2sBridges.AntPrimeWeilBridgeV11.weil_nonmonic_of_monic hq
      (fun _ hg hgsf hgd => AntPrimeWeil.weil_quadratic_char_sum_bound hq hg hgsf hgd)
      hsf hd

/-- **Unconditional smooth genus-`g` hyperelliptic affine point-count bound over `ZMod q`**:
    directly instantiates `DbSp2sClean.WeilCharacterSums.hyperelliptic_point_count_weil`
    with `hyperellipticWeilBound_zmod` (zero `HyperellipticWeilBound` hypothesis). -/
theorem hyperelliptic_point_count_weil_zmod {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    (g : ℕ) (f : Polynomial (ZMod q)) (hsf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1) :
    |(Fintype.card {p : ZMod q × ZMod q // p.2 ^ 2 = f.eval p.1} : ℝ) -
        (Fintype.card (ZMod q) : ℝ)| ≤
      (2 * g : ℝ) * Real.sqrt (Fintype.card (ZMod q) : ℝ) := by
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq
  exact DbSp2sClean.WeilCharacterSums.hyperelliptic_point_count_weil
    hchar (hyperellipticWeilBound_zmod hq) g f hsf hdeg

/-- **Unconditional root-sharpened `StepanovAuxPolyExists` discharge over `ZMod q`**:
    for every odd prime `q` and every squarefree `f : (ZMod q)[X]` with `1 ≤ f.natDegree`,
    constructs `DbSp2sClean.WeilCharacterSums.StepanovAuxPolyExists (ZMod q) f c` with
    `c = (f.natDegree - 1) - |S₀(f)| / √q`. -/
theorem stepanovAuxPolyExists_zmod_root_sharpened {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    (f : Polynomial (ZMod q)) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    DbSp2sClean.WeilCharacterSums.StepanovAuxPolyExists (ZMod q) f
      (((f.natDegree - 1 : ℕ) : ℝ) -
        ((Finset.univ.filter (fun x : ZMod q => f.eval x = 0)).card : ℝ) /
          Real.sqrt (Fintype.card (ZMod q) : ℝ)) := by
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq
  have hW : |∑ x : ZMod q, (quadraticChar (ZMod q) (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (ZMod q) : ℝ) :=
    (hyperellipticWeilBound_zmod hq).bound f hsf hd
  exact (DbSp2sClean.CleanAlgebraicNarrowingV6.stepanovAuxPolyExists_iff_card_le f _).mpr
    (DbSp2sBridges.AntPrimeWeilBridgeV11.card_s_plus_le_of_weil_bound hchar f hW).1

/-- **Unconditional `StepanovAuxPolyExists` discharge with `c = f.natDegree - 1` over `ZMod q`**:
    for every odd prime `q` and every squarefree `f : (ZMod q)[X]` with `1 ≤ f.natDegree`,
    constructs `DbSp2sClean.WeilCharacterSums.StepanovAuxPolyExists (ZMod q) f (d - 1)`. -/
theorem stepanovAuxPolyExists_zmod {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    (f : Polynomial (ZMod q)) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    DbSp2sClean.WeilCharacterSums.StepanovAuxPolyExists (ZMod q) f
      ((f.natDegree - 1 : ℕ) : ℝ) := by
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq
  have hW : |∑ x : ZMod q, (quadraticChar (ZMod q) (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (ZMod q) : ℝ) :=
    (hyperellipticWeilBound_zmod hq).bound f hsf hd
  exact (DbSp2sClean.CleanAlgebraicNarrowingV6.stepanovAuxPolyExists_iff_card_le f _).mpr
    (DbSp2sBridges.AntPrimeWeilBridgeV11.card_s_plus_le_of_weil_bound hchar f hW).2

/-! ## Part 3 (`v12`): Unconditional Discharge Over Arbitrary Odd-Characteristic Finite Fields `F` -/

/-- **Unconditional discharge of `DbSp2sClean.WeilCharacterSums.HyperellipticWeilBound F`**
for **every** finite field `F` with `ringChar F ≠ 2` (prime fields `𝔽_p` and arbitrary
non-prime extensions `𝔽_{p^m}`, any universe), combining
`AntPrimeWeil.weil_quadratic_char_sum_bound_field` (monic) with
`DbSp2sBridges.AntPrimeWeilBridgeV12.weil_nonmonic_of_monic_field` (non-monic reduction). -/
theorem hyperellipticWeilBound_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    DbSp2sClean.WeilCharacterSums.HyperellipticWeilBound F where
  bound _ hsf hd :=
    DbSp2sBridges.AntPrimeWeilBridgeV12.weil_nonmonic_of_monic_field
      (fun _ hg hgsf hgd => AntPrimeWeil.weil_quadratic_char_sum_bound_field hF hg hgsf hgd)
      hsf hd

/-- **Unconditional discharge of `HyperellipticWeilBound (GaloisField p m)`** for every odd
prime `p` and every extension degree `m ≥ 1`. -/
theorem hyperellipticWeilBound_galoisField {p m : ℕ} [Fact p.Prime] (hp : p ≠ 2) (_hm : 1 ≤ m)
    [Fintype (GaloisField p m)] [DecidableEq (GaloisField p m)] :
    DbSp2sClean.WeilCharacterSums.HyperellipticWeilBound (GaloisField p m) := by
  have hchar : ringChar (GaloisField p m) ≠ 2 := by
    have : CharP (GaloisField p m) p := inferInstance
    rw [ringChar.eq (GaloisField p m) p]; exact hp
  exact hyperellipticWeilBound_field hchar

/-- **Unconditional smooth genus-`g` hyperelliptic affine point-count bound** over every
odd-characteristic finite field `F` (`ringChar F ≠ 2`): directly instantiates
`DbSp2sClean.WeilCharacterSums.hyperelliptic_point_count_weil` with zero external hypotheses. -/
theorem hyperelliptic_point_count_weil_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (g : ℕ) (f : Polynomial F) (hsf : Squarefree f)
    (hdeg : f.natDegree = 2 * g + 1) :
    |(Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - (Fintype.card F : ℝ)| ≤
      (2 * g : ℝ) * Real.sqrt (Fintype.card F : ℝ) :=
  DbSp2sClean.WeilCharacterSums.hyperelliptic_point_count_weil
    hF (hyperellipticWeilBound_field hF) g f hsf hdeg

/-- **Unconditional root-sharpened `StepanovAuxPolyExists` discharge** over every
odd-characteristic finite field `F` (`ringChar F ≠ 2`), with
`c = (f.natDegree - 1) - |S₀(f)| / √|F|`. -/
theorem stepanovAuxPolyExists_field_root_sharpened {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (f : Polynomial F) (hsf : Squarefree f)
    (hd : 1 ≤ f.natDegree) :
    DbSp2sClean.WeilCharacterSums.StepanovAuxPolyExists F f
      (((f.natDegree - 1 : ℕ) : ℝ) -
        ((Finset.univ.filter (fun x : F => f.eval x = 0)).card : ℝ) /
          Real.sqrt (Fintype.card F : ℝ)) := by
  have hW : |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) :=
    (hyperellipticWeilBound_field hF).bound f hsf hd
  exact (DbSp2sClean.CleanAlgebraicNarrowingV6.stepanovAuxPolyExists_iff_card_le f _).mpr
    (DbSp2sBridges.AntPrimeWeilBridgeV11.card_s_plus_le_of_weil_bound hF f hW).1

/-- **Unconditional `StepanovAuxPolyExists` discharge** with `c = f.natDegree - 1` over every
odd-characteristic finite field `F` (`ringChar F ≠ 2`). -/
theorem stepanovAuxPolyExists_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (f : Polynomial F) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    DbSp2sClean.WeilCharacterSums.StepanovAuxPolyExists F f ((f.natDegree - 1 : ℕ) : ℝ) := by
  have hW : |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) :=
    (hyperellipticWeilBound_field hF).bound f hsf hd
  exact (DbSp2sClean.CleanAlgebraicNarrowingV6.stepanovAuxPolyExists_iff_card_le f _).mpr
    (DbSp2sBridges.AntPrimeWeilBridgeV11.card_s_plus_le_of_weil_bound hF f hW).2

end DbSp2sAntBridge
