import Mathlib

/-!
# AntPrimeWeil Bridge V11

Zero-warning, kernel-certified mathematical bridges connecting `AntPrimeWeil` to
`DbSp2sClean.ExplicitPNT`, `DbSp2sClean.WeilCharacterSums`, and
`DbSp2sClean.CleanAlgebraicNarrowingV6`, kept self-contained inside `db_sp2s_bridges`
(importing only `Mathlib`).

## Contents
1. **ExplicitPNT Prime-Sum Envelope Bridge**
   - `sum_primes_Icc_two_eq_Icc_zero`
   - `sum_primes_Icc_two_floor_nat`
   - `sumPrimes_envelope_eq`
   - `sumPrimes_envelope_transfer_nat`
   - `dusart_condition_iff`
   - `rosser_schoenfeld_tails_of_dusart2018Thm42k2`
2. **Non-Monic Squarefree Weil Reduction over Odd Prime `ZMod q`**
   - `monicNormalize`, `monicNormalize_monic`, `monicNormalize_squarefree`,
     `monicNormalize_natDegree`
   - `sum_quadraticChar_eq_leadingCoeff_mul_monic`
   - `abs_sum_quadraticChar_eq_monic`
   - `weil_nonmonic_of_monic`
   - `HyperellipticWeilBound`, `hyperellipticWeilBound_zmod_of_monic`
3. **Stepanov Positive-Set Bound & Exact Root-Aware Tightening**
   - `card_s_plus_exact_relation`
   - `card_s_plus_le_of_weil_bound`
   - `card_s_plus_irreducible_counterexample_note`
   - `hyperelliptic_affine_count_of_weil`
-/

namespace DbSp2sBridges.AntPrimeWeilBridgeV11

open Finset
open Polynomial

noncomputable section

/-! ### Part 1: ExplicitPNT Prime-Sum Envelope Bridge -/

/-- Sum of all primes `q ≤ N` as a real number
    (matches `DbSp2sClean.ExplicitPNT.sumPrimesLe`). -/
def sumPrimesLe (N : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, (q : ℝ)

/-- Exact upper-bound envelope `U(x) = (x² / (2 ln x)) * (1 + 1 / ln x)`
    (matches `DbSp2sClean.ExplicitPNT.sumPrimesEnv`). -/
def sumPrimesEnv (x : ℝ) : ℝ :=
  (x ^ 2 / (2 * Real.log x)) * (1 + 1 / Real.log x)

/-- Sum of primes up to `x` as a real number: `S(x) = ∑_{p ≤ ⌊x⌋₊, p prime} p`
    (matches `AntPrimeWeil.primeSum`). -/
def primeSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ)

/-- Prime-sum envelope `U(x) = x² / (2 log x) * (1 + 1 / log x)`
    (matches `AntPrimeWeil.primeSumUpper`). -/
def primeSumUpper (x : ℝ) : ℝ :=
  x ^ 2 / (2 * Real.log x) * (1 + 1 / Real.log x)

/-- Minimal analytic hypothesis matching
    `DbSp2sClean.ExplicitPNT.ExplicitThetaZeroFreeBound`. -/
structure ExplicitThetaZeroFreeBound : Prop where
  theta_abs_sub_log2 : ∀ x : ℝ, 3594641 ≤ x →
    |Chebyshev.theta x - x| ≤ (0.2 : ℝ) * x / (Real.log x) ^ 2

/-- Minimal published analytic-number-theory hypothesis matching
    `AntPrimeWeil.Dusart2018Thm42k2` (Dusart 2018, Theorem 4.2, case `k = 2`). -/
def Dusart2018Thm42k2 : Prop :=
  ∀ x : ℝ, 3594641 ≤ x →
    |Chebyshev.theta x - x| ≤ (0.2 : ℝ) * x / (Real.log x) ^ 2

/-- Exact bridge between `DbSp2sClean.ExplicitPNT.sumPrimesLe` (primes in `[2, N]`)
    and `AntPrimeWeil.primeSum` (primes in `[0, N]`, since `0` and `1` are not prime). -/
theorem sum_primes_Icc_two_eq_Icc_zero (N : ℕ) :
    ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, (q : ℝ) =
      ∑ q ∈ (Finset.Icc 0 N).filter Nat.Prime, (q : ℝ) := by
  have hset : (Finset.Icc 2 N).filter Nat.Prime =
      (Finset.Icc 0 N).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨⟨Nat.zero_le _, hle⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨⟨hp.two_le, hle⟩, hp⟩
  rw [hset]

/-- Floor-cast bridge: the sum over primes up to `⌊(N : ℝ)⌋₊` equals the sum over
    primes up to `N : ℕ`. -/
theorem sum_primes_Icc_two_floor_nat (N : ℕ) :
    ∑ q ∈ (Finset.Icc 2 ⌊(N : ℝ)⌋₊).filter Nat.Prime, (q : ℝ) =
      ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, (q : ℝ) := by
  rw [Nat.floor_natCast]

/-- Associativity identity for the prime-sum envelope. -/
theorem sumPrimes_envelope_eq (x : ℝ) :
    (x ^ 2 / (2 * Real.log x)) * (1 + 1 / Real.log x) =
      x ^ 2 / (2 * Real.log x) * (1 + 1 / Real.log x) :=
  rfl

/-- Transfer of the `AntPrimeWeil.primeSum` envelope (`[0, ⌊x⌋₊]`) to the
    `DbSp2sClean.ExplicitPNT` `[2, ⌊x⌋₊]` and `[2, N]` shapes. -/
theorem sumPrimes_envelope_transfer_nat
    (h : ∀ x : ℝ, (2 : ℝ) ^ 22 ≤ x →
      ∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ≤
        x ^ 2 / (2 * Real.log x) * (1 + 1 / Real.log x)) :
    (∀ x : ℝ, (2 : ℝ) ^ 22 ≤ x →
      ∑ q ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, (q : ℝ) ≤
        (x ^ 2 / (2 * Real.log x)) * (1 + 1 / Real.log x)) ∧
    (∀ N : ℕ, 2 ^ 22 ≤ N →
      ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, (q : ℝ) ≤
        ((N : ℝ) ^ 2 / (2 * Real.log N)) * (1 + 1 / Real.log N)) := by
  have hA : ∀ x : ℝ, (2 : ℝ) ^ 22 ≤ x →
      ∑ q ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, (q : ℝ) ≤
        (x ^ 2 / (2 * Real.log x)) * (1 + 1 / Real.log x) := by
    intro x hx
    rw [sum_primes_Icc_two_eq_Icc_zero]
    exact h x hx
  refine ⟨hA, ?_⟩
  intro N hN
  have hNreal : (2 : ℝ) ^ 22 ≤ (N : ℝ) := by
    have hcast : ((2 ^ 22 : ℕ) : ℝ) = (2 : ℝ) ^ 22 := by norm_num
    rw [← hcast]
    exact_mod_cast hN
  have hA' := hA (N : ℝ) hNreal
  rwa [Nat.floor_natCast] at hA'

/-- Exact equivalence between `ExplicitThetaZeroFreeBound` and
    `AntPrimeWeil.Dusart2018Thm42k2`. -/
theorem dusart_condition_iff :
    ExplicitThetaZeroFreeBound ↔ Dusart2018Thm42k2 :=
  ⟨fun h => h.theta_abs_sub_log2, fun h => ⟨h⟩⟩

private lemma four_lt_log_of_3594641_le {x : ℝ} (hx : 3594641 ≤ x) :
    (4 : ℝ) < Real.log x := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h64 : Real.log 64 ≤ Real.log x :=
    Real.log_le_log (by norm_num) (by linarith)
  have h64eq : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma theta_abs_sub_lt_of_dusart2018Thm42k2 (hD : Dusart2018Thm42k2) {x : ℝ}
    (hx : 3594641 ≤ x) :
    |Chebyshev.theta x - x| < (0.0125 : ℝ) * x := by
  have hlog := four_lt_log_of_3594641_le hx
  have hlogpos : 0 < Real.log x := by linarith
  have hsq : (16 : ℝ) < (Real.log x) ^ 2 := by nlinarith
  have hxpos : 0 < x := by linarith
  have hfrac : (0.2 : ℝ) / (Real.log x) ^ 2 < 0.0125 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (Real.log x) ^ 2)]
    nlinarith
  have hbound : (0.2 : ℝ) * x / (Real.log x) ^ 2 < 0.0125 * x := by
    calc (0.2 : ℝ) * x / (Real.log x) ^ 2
        = (0.2 / (Real.log x) ^ 2) * x := by ring
      _ < 0.0125 * x := mul_lt_mul_of_pos_right hfrac hxpos
  exact lt_of_le_of_lt (hD x hx) hbound

/-- `Dusart2018Thm42k2` alone implies the Rosser–Schoenfeld tails
    `θ x < 1.01624 x` and `0.93 x < θ x` for all `x ≥ 3594641`. -/
theorem rosser_schoenfeld_tails_of_dusart2018Thm42k2 (hD : Dusart2018Thm42k2) :
    (∀ x : ℝ, 3594641 ≤ x → Chebyshev.theta x < 1.01624 * x) ∧
    (∀ x : ℝ, 3594641 ≤ x → 0.93 * x < Chebyshev.theta x) := by
  constructor
  · intro x hx
    have hxpos : 0 < x := by linarith
    have hlt := theta_abs_sub_lt_of_dusart2018Thm42k2 hD hx
    have hdiff : Chebyshev.theta x - x ≤ |Chebyshev.theta x - x| := le_abs_self _
    nlinarith
  · intro x hx
    have hxpos : 0 < x := by linarith
    have hlt := theta_abs_sub_lt_of_dusart2018Thm42k2 hD hx
    have hdiff : x - Chebyshev.theta x ≤ |Chebyshev.theta x - x| := by
      rw [← neg_sub]
      exact neg_le_abs _
    nlinarith

/-! ### Part 2: Non-Monic Squarefree Weil Reduction over Odd Prime `ZMod q` -/

/-- Monic normalization of `f : (ZMod q)[X]` by scaling with `f.leadingCoeff⁻¹`. -/
def monicNormalize {q : ℕ} [Fact q.Prime] (f : (ZMod q)[X]) : (ZMod q)[X] :=
  Polynomial.C f.leadingCoeff⁻¹ * f

/-- `monicNormalize f` is monic whenever `1 ≤ f.natDegree`. -/
theorem monicNormalize_monic {q : ℕ} [Fact q.Prime] (_hq : q ≠ 2)
    {f : (ZMod q)[X]} (hd : 1 ≤ f.natDegree) :
    (monicNormalize f).Monic := by
  have hf : f ≠ 0 := by
    intro h0
    rw [h0] at hd
    simp at hd
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlead)

/-- `monicNormalize` preserves squarefreeness. -/
theorem monicNormalize_squarefree {q : ℕ} [Fact q.Prime] (_hq : q ≠ 2)
    {f : (ZMod q)[X]} (hsf : Squarefree f) :
    Squarefree (monicNormalize f) := by
  have hf : f ≠ 0 := hsf.ne_zero
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have h1 : Polynomial.C f.leadingCoeff * Polynomial.C f.leadingCoeff⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hlead, map_one]
  intro a ha
  dsimp [monicNormalize] at ha
  rcases ha with ⟨k, hk⟩
  have hdvd : a * a ∣ f := by
    refine ⟨Polynomial.C f.leadingCoeff * k, ?_⟩
    calc f = Polynomial.C f.leadingCoeff * (Polynomial.C f.leadingCoeff⁻¹ * f) := by
          rw [← mul_assoc, h1, one_mul]
      _ = Polynomial.C f.leadingCoeff * ((a * a) * k) := by rw [hk]
      _ = (a * a) * (Polynomial.C f.leadingCoeff * k) := by ring
  exact hsf a hdvd

/-- `monicNormalize` preserves `natDegree` whenever `1 ≤ f.natDegree`. -/
theorem monicNormalize_natDegree {q : ℕ} [Fact q.Prime] (_hq : q ≠ 2)
    {f : (ZMod q)[X]} (hd : 1 ≤ f.natDegree) :
    (monicNormalize f).natDegree = f.natDegree := by
  have hf : f ≠ 0 := by
    intro h0
    rw [h0] at hd
    simp at hd
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  exact Polynomial.natDegree_C_mul (a := f.leadingCoeff⁻¹) (inv_ne_zero hlead)

/-- Character-sum scaling law under monic normalization:
    `∑ χ(f(x)) = χ(leadingCoeff f) * ∑ χ((monicNormalize f)(x))`. -/
theorem sum_quadraticChar_eq_leadingCoeff_mul_monic {q : ℕ} [Fact q.Prime] (_hq : q ≠ 2)
    {f : (ZMod q)[X]} (hsf : Squarefree f) :
    ∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x) =
      quadraticChar (ZMod q) f.leadingCoeff *
        ∑ x : ZMod q, quadraticChar (ZMod q) ((monicNormalize f).eval x) := by
  have hf : f ≠ 0 := hsf.ne_zero
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hsq : quadraticChar (ZMod q) f.leadingCoeff *
      quadraticChar (ZMod q) f.leadingCoeff = 1 := by
    rw [← sq]
    exact quadraticChar_sq_one hlead
  have hmul_inv : quadraticChar (ZMod q) f.leadingCoeff *
      quadraticChar (ZMod q) f.leadingCoeff⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hlead, map_one]
  have hχ_inv : quadraticChar (ZMod q) f.leadingCoeff⁻¹ =
      quadraticChar (ZMod q) f.leadingCoeff := by
    have hsub : quadraticChar (ZMod q) f.leadingCoeff *
        (quadraticChar (ZMod q) f.leadingCoeff⁻¹ -
          quadraticChar (ZMod q) f.leadingCoeff) = 0 := by
      rw [mul_sub, hmul_inv, hsq, sub_self]
    have hne : quadraticChar (ZMod q) f.leadingCoeff ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hsq
      norm_num at hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hne)
  have hpoint : ∀ x : ZMod q,
      quadraticChar (ZMod q) ((monicNormalize f).eval x) =
        quadraticChar (ZMod q) f.leadingCoeff *
          quadraticChar (ZMod q) (f.eval x) := by
    intro x
    rw [monicNormalize, Polynomial.eval_mul, Polynomial.eval_C]
    rw [map_mul (quadraticChar (ZMod q)) f.leadingCoeff⁻¹ (f.eval x), hχ_inv]
  have hsum : ∑ x : ZMod q, quadraticChar (ZMod q) ((monicNormalize f).eval x) =
      quadraticChar (ZMod q) f.leadingCoeff *
        ∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x) := by
    calc ∑ x : ZMod q, quadraticChar (ZMod q) ((monicNormalize f).eval x)
        = ∑ x : ZMod q, quadraticChar (ZMod q) f.leadingCoeff *
            quadraticChar (ZMod q) (f.eval x) :=
          Finset.sum_congr rfl fun x _ => hpoint x
      _ = quadraticChar (ZMod q) f.leadingCoeff *
            ∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x) := by
          rw [Finset.mul_sum]
  calc ∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x)
      = (quadraticChar (ZMod q) f.leadingCoeff *
          quadraticChar (ZMod q) f.leadingCoeff) *
          ∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x) := by
        rw [hsq, one_mul]
    _ = quadraticChar (ZMod q) f.leadingCoeff *
          (quadraticChar (ZMod q) f.leadingCoeff *
            ∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x)) := by
        ring
    _ = quadraticChar (ZMod q) f.leadingCoeff *
          ∑ x : ZMod q, quadraticChar (ZMod q) ((monicNormalize f).eval x) := by
        rw [← hsum]

/-- Exact absolute-value invariance under monic normalization. -/
theorem abs_sum_quadraticChar_eq_monic {q : ℕ} [Fact q.Prime] (_hq : q ≠ 2)
    {f : (ZMod q)[X]} (hsf : Squarefree f) :
    |((∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x) : ℤ) : ℝ)| =
      |∑ x : ZMod q, (quadraticChar (ZMod q) ((monicNormalize f).eval x) : ℝ)| := by
  have hsum := sum_quadraticChar_eq_leadingCoeff_mul_monic (q := q) _hq (f := f) hsf
  have hf : f ≠ 0 := hsf.ne_zero
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hcast : ((∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x) : ℤ) : ℝ) =
      (quadraticChar (ZMod q) f.leadingCoeff : ℝ) *
        ((∑ x : ZMod q, quadraticChar (ZMod q) ((monicNormalize f).eval x) : ℤ) : ℝ) := by
    rw [hsum]
    push_cast
    ring
  have hcast' : ((∑ x : ZMod q, quadraticChar (ZMod q) ((monicNormalize f).eval x) : ℤ) : ℝ) =
      ∑ x : ZMod q, (quadraticChar (ZMod q) ((monicNormalize f).eval x) : ℝ) := by
    push_cast
    rfl
  have habs_lead : |(quadraticChar (ZMod q) f.leadingCoeff : ℝ)| = 1 := by
    rcases quadraticChar_dichotomy hlead with h1 | hm1
    · rw [h1]
      norm_num
    · rw [hm1]
      norm_num
  rw [hcast, hcast', abs_mul, habs_lead, one_mul]

/-- **Non-monic Weil reduction**: a Weil bound for monic squarefree polynomials over
    odd prime `ZMod q` implies the same bound for all (possibly non-monic) squarefree
    polynomials of degree `≥ 1`. -/
theorem weil_nonmonic_of_monic {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    (hMonic : ∀ g : (ZMod q)[X], g.Monic → Squarefree g → 1 ≤ g.natDegree →
      |∑ x : ZMod q, (quadraticChar (ZMod q) (g.eval x) : ℝ)| ≤
        ((g.natDegree - 1 : ℕ) : ℝ) * Real.sqrt q)
    {f : (ZMod q)[X]} (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    |(∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (ZMod q) : ℝ) := by
  have hg_monic : (monicNormalize f).Monic := monicNormalize_monic hq hd
  have hg_sf : Squarefree (monicNormalize f) := monicNormalize_squarefree hq hsf
  have hg_deg : (monicNormalize f).natDegree = f.natDegree := monicNormalize_natDegree hq hd
  have hg_d : 1 ≤ (monicNormalize f).natDegree := by omega
  have hb := hMonic (monicNormalize f) hg_monic hg_sf hg_d
  have habs := abs_sum_quadraticChar_eq_monic hq hsf
  have hcast : ((∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x) : ℤ) : ℝ) =
      (∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x) : ℝ) := by
    push_cast
    rfl
  have hcard : (Fintype.card (ZMod q) : ℝ) = (q : ℝ) := by
    exact_mod_cast ZMod.card q
  rw [hcard]
  rw [← hcast, habs, ← hg_deg]
  exact hb

/-- Explicit Weil character-sum bound specification matching
    `DbSp2sClean.WeilCharacterSums.HyperellipticWeilBound`. -/
structure HyperellipticWeilBound (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Prop where
  bound : ∀ (f : Polynomial F),
    Squarefree f → 1 ≤ f.natDegree →
      |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤
        ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ)

/-- Bridge: monic Weil bound over odd prime `ZMod q` upgrades to the full
    `HyperellipticWeilBound (ZMod q)` structure. -/
theorem hyperellipticWeilBound_zmod_of_monic {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    (hMonic : ∀ g : (ZMod q)[X], g.Monic → Squarefree g → 1 ≤ g.natDegree →
      |∑ x : ZMod q, (quadraticChar (ZMod q) (g.eval x) : ℝ)| ≤
        ((g.natDegree - 1 : ℕ) : ℝ) * Real.sqrt q) :
    HyperellipticWeilBound (ZMod q) where
  bound f hsf hd := weil_nonmonic_of_monic hq hMonic (f := f) hsf hd

/-! ### Part 3: Stepanov Positive-Set Bound & Exact Root-Aware Tightening -/

/-- Exact positive-set / root-set character-sum relation over any finite field `F`. -/
theorem card_s_plus_exact_relation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (_hF : ringChar F ≠ 2) (f : Polynomial F) :
    2 * ((Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)).card : ℝ) +
        ((Finset.univ.filter (fun x : F => f.eval x = 0)).card : ℝ) =
      (Fintype.card F : ℝ) + (∑ x : F, (quadraticChar F (f.eval x) : ℝ)) := by
  have hpoint : ∀ x : F, (quadraticChar F (f.eval x) : ℝ) =
      2 * (if quadraticChar F (f.eval x) = 1 then (1 : ℝ) else 0) +
        (if f.eval x = 0 then (1 : ℝ) else 0) - 1 := by
    intro x
    by_cases h0 : f.eval x = 0
    · simp [h0]
    · rcases quadraticChar_dichotomy (F := F) h0 with h1 | hm1
      · norm_num [h0, h1]
      · simp [h0, hm1]
  have hsum1 : (∑ x : F, (if quadraticChar F (f.eval x) = 1 then (1 : ℝ) else 0)) =
      ((Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have hsum0 : (∑ x : F, (if f.eval x = 0 then (1 : ℝ) else 0)) =
      ((Finset.univ.filter (fun x : F => f.eval x = 0)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have hsumC : (∑ x : F, (1 : ℝ)) = (Fintype.card F : ℝ) := by simp
  have hrel : (∑ x : F, (quadraticChar F (f.eval x) : ℝ)) =
      2 * ((Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)).card : ℝ) +
        ((Finset.univ.filter (fun x : F => f.eval x = 0)).card : ℝ) - (Fintype.card F : ℝ) := by
    calc (∑ x : F, (quadraticChar F (f.eval x) : ℝ))
        = ∑ x : F, (2 * (if quadraticChar F (f.eval x) = 1 then (1 : ℝ) else 0) +
            (if f.eval x = 0 then (1 : ℝ) else 0) - 1) :=
          Finset.sum_congr rfl fun x _ => hpoint x
      _ = 2 * (∑ x : F, (if quadraticChar F (f.eval x) = 1 then (1 : ℝ) else 0)) +
            (∑ x : F, (if f.eval x = 0 then (1 : ℝ) else 0)) - (∑ x : F, (1 : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * ((Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)).card : ℝ) +
            ((Finset.univ.filter (fun x : F => f.eval x = 0)).card : ℝ) - (Fintype.card F : ℝ) := by
          rw [hsum1, hsum0, hsumC]
  linarith

/-- From the Weil bound, deduce BOTH the sharp root-aware bound
    (`c = (d - 1) - |S₀(f)| / √q`) and the clean root-free bound (`c = d - 1`). -/
theorem card_s_plus_le_of_weil_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (f : Polynomial F)
    (hW : |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ)) :
    (((Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)).card : ℝ) ≤
        ((Fintype.card F : ℝ) +
          (((f.natDegree - 1 : ℕ) : ℝ) -
            ((Finset.univ.filter (fun x : F => f.eval x = 0)).card : ℝ) /
              Real.sqrt (Fintype.card F : ℝ)) *
          Real.sqrt (Fintype.card F : ℝ)) / 2) ∧
    (((Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)).card : ℝ) ≤
        ((Fintype.card F : ℝ) +
          ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ)) / 2) := by
  set Splus : ℝ := ((Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)).card : ℝ)
  set S0 : ℝ := ((Finset.univ.filter (fun x : F => f.eval x = 0)).card : ℝ)
  set qR : ℝ := (Fintype.card F : ℝ)
  have hrel := card_s_plus_exact_relation hF f
  have hsum_le : (∑ x : F, (quadraticChar F (f.eval x) : ℝ)) ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt qR :=
    le_trans (le_abs_self _) hW
  have hqpos : 0 < qR := by
    dsimp [qR]
    exact_mod_cast (Fintype.card_pos (α := F))
  have hsqrtpos : 0 < Real.sqrt qR := Real.sqrt_pos.mpr hqpos
  have h2S : 2 * Splus ≤ qR + ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt qR - S0 := by
    dsimp [Splus, S0, qR] at hrel ⊢
    linarith
  constructor
  · have hsharp : ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt qR - S0 =
        (((f.natDegree - 1 : ℕ) : ℝ) - S0 / Real.sqrt qR) * Real.sqrt qR := by
      field_simp [ne_of_gt hsqrtpos]
    have hbound : Splus ≤ (qR + (((f.natDegree - 1 : ℕ) : ℝ) - S0 / Real.sqrt qR) *
        Real.sqrt qR) / 2 := by
      linarith
    simpa [Splus, S0, qR] using hbound
  · have hS0_nonneg : 0 ≤ S0 := by positivity
    have hbound : Splus ≤ (qR + ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt qR) / 2 := by
      linarith
    simpa [Splus, qR] using hbound

/-- Exact root-free counterexample note: if `f` has no roots in `F` (`S₀(f) = ∅`)
    and `∑ χ(f(x)) > ((d - 1) - d / √q) √q`, then `|S₊(f)|` strictly exceeds
    `(q + ((d - 1) - d / √q) √q) / 2`. This shows why the sharp root-free Stepanov
    constant is `c = d - 1` (and `c = (d - 1) - |S₀(f)| / √q`), NOT `(d - 1) - d / √q`
    when `|S₀(f)| < d`. -/
theorem card_s_plus_irreducible_counterexample_note {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (f : Polynomial F)
    (hS0 : (Finset.univ.filter (fun x : F => f.eval x = 0)) = ∅)
    (hA : (((f.natDegree - 1 : ℕ) : ℝ) -
        (f.natDegree : ℝ) / Real.sqrt (Fintype.card F : ℝ)) *
        Real.sqrt (Fintype.card F : ℝ) <
      ∑ x : F, (quadraticChar F (f.eval x) : ℝ)) :
    ((Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)).card : ℝ) >
      ((Fintype.card F : ℝ) +
        (((f.natDegree - 1 : ℕ) : ℝ) -
          (f.natDegree : ℝ) / Real.sqrt (Fintype.card F : ℝ)) *
        Real.sqrt (Fintype.card F : ℝ)) / 2 := by
  have hrel := card_s_plus_exact_relation hF f
  have hcard0 : ((Finset.univ.filter (fun x : F => f.eval x = 0)).card : ℝ) = 0 := by
    rw [hS0]
    simp
  have h2 : 2 * ((Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)).card : ℝ) =
      (Fintype.card F : ℝ) + (∑ x : F, (quadraticChar F (f.eval x) : ℝ)) := by
    linarith
  linarith

private theorem card_hyperelliptic_affine_zmod {F : Type*} [Field F] [Fintype F]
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

/-- **Hyperelliptic affine point count from the monic Weil bound**:
    for smooth genus-`g` (`f.natDegree = 2 * g + 1`) over odd prime `ZMod q`,
    `|#C_aff(ZMod q) - |ZMod q|| ≤ 2g √|ZMod q|`. -/
theorem hyperelliptic_affine_count_of_weil {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    (hMonic : ∀ g_poly : (ZMod q)[X], g_poly.Monic → Squarefree g_poly → 1 ≤ g_poly.natDegree →
      |∑ x : ZMod q, (quadraticChar (ZMod q) (g_poly.eval x) : ℝ)| ≤
        ((g_poly.natDegree - 1 : ℕ) : ℝ) * Real.sqrt q)
    (g : ℕ) (f : (ZMod q)[X]) (hsf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1) :
    |(Fintype.card {p : ZMod q × ZMod q // p.2 ^ 2 = f.eval p.1} : ℝ) -
        (Fintype.card (ZMod q) : ℝ)| ≤
      (2 * g : ℝ) * Real.sqrt (Fintype.card (ZMod q) : ℝ) := by
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq
  have hd : 1 ≤ f.natDegree := by omega
  have hW := weil_nonmonic_of_monic hq hMonic hsf hd
  have hcnt := card_hyperelliptic_affine_zmod hchar (fun x => f.eval x)
  have hcntR : (Fintype.card {p : ZMod q × ZMod q // p.2 ^ 2 = f.eval p.1} : ℝ) -
      (Fintype.card (ZMod q) : ℝ) =
      ∑ x : ZMod q, (quadraticChar (ZMod q) (f.eval x) : ℝ) := by
    have hcast : ((Fintype.card {p : ZMod q × ZMod q // p.2 ^ 2 = f.eval p.1} : ℤ) : ℝ) =
        ((Fintype.card (ZMod q) : ℤ) : ℝ) +
          ((∑ x : ZMod q, quadraticChar (ZMod q) (f.eval x) : ℤ) : ℝ) := by
      exact_mod_cast hcnt
    push_cast at hcast
    linarith
  rw [hcntR]
  have hdeg' : ((f.natDegree - 1 : ℕ) : ℝ) = (2 * g : ℝ) := by
    have hnat : f.natDegree - 1 = 2 * g := by omega
    rw [hnat]
    push_cast
    ring
  have hW' : |∑ x : ZMod q, (quadraticChar (ZMod q) (f.eval x) : ℝ)| ≤
      (2 * g : ℝ) * Real.sqrt (Fintype.card (ZMod q) : ℝ) := by
    simpa [hdeg'] using hW
  exact hW'

end

end DbSp2sBridges.AntPrimeWeilBridgeV11
