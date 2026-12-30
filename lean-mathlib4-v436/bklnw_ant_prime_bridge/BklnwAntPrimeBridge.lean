import BklnwPrimeSum
import AntPrimeWeil
import DbSp2sClean
import DbSp2sAntBridge

/-!
# Cross-Package Bridge: `BklnwPrimeSum` (`teorth/IEANTN` statements) → `AntPrimeWeil` & `DbSp2sClean`

Connects the verbatim `teorth/IEANTN` Chebyshev-bound transfer in `BklnwPrimeSum` with:
- the kernel-certified prime-sum bound `AntPrimeWeil.sum_primes_le_two_pow_22_le`
  (`∑_{p ≤ 2^22} p ≤ 612,219,909,155`), and
- the `DbSp2sClean.ExplicitPNT` envelope and Rosser–Schoenfeld tail targets,

replacing the `AntPrimeWeil.Dusart2018Thm42k2` / `DbSp2sClean.ExplicitPNT.ExplicitThetaZeroFreeBound`
hypothesis with the four explicit `teorth/IEANTN` `Prop` hypotheses:
1. `BklnwPrimeSum.ButheTheorem2_1_5` (`ButheTheorem2.v1.theorem_2_psi`),
2. `BklnwPrimeSum.ButheTheorem2_1_7` (`ButheTheorem2.v1.theorem_2_theta_lower`),
3. `BklnwPrimeSum.BKLNWTable8Row40` (row `(40, 1.93378e-8)` of `BKLNW.v2.table8_psi_bound_above`),
4. `BklnwPrimeSum.FKS2Corollary14` (`FKS2.v1.corollary_14`).

Note: `teorth/IEANTN` itself reduces these four statements to unproved numerical/zero-check leaf
nodes (`ButheNumerics.v1.eq_6_2`, `Buthe.v1.table_1_interval_bounds`,
`BKLNWNumerics.v1.table8_psi_bound`, and `FKSNumerics.v1`); none of them is discharged
unconditionally from Mathlib here.
-/

namespace BklnwAntPrimeBridge

open Real Chebyshev

/-! ### Part 1: Definitional alignments and unconditional `2^22` certificate discharge -/

/-- `BklnwPrimeSum.primeSum` is definitionally equal to `AntPrimeWeil.primeSum`. -/
theorem primeSum_eq_antPrimeWeil (x : ℝ) :
    BklnwPrimeSum.primeSum x = AntPrimeWeil.primeSum x :=
  rfl

/-- `BklnwPrimeSum.primeSumUpper` is definitionally equal to `AntPrimeWeil.primeSumUpper`. -/
theorem primeSumUpper_eq_antPrimeWeil (x : ℝ) :
    BklnwPrimeSum.primeSumUpper x = AntPrimeWeil.primeSumUpper x :=
  rfl

/-- `DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊` equals `BklnwPrimeSum.primeSum x`. -/
theorem sumPrimesLe_eq_bklnwPrimeSum (x : ℝ) :
    DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊ = BklnwPrimeSum.primeSum x :=
  DbSp2sAntBridge.sumPrimesLe_eq_primeSum x

/-- `DbSp2sClean.ExplicitPNT.sumPrimesEnv` is definitionally equal to
`BklnwPrimeSum.primeSumUpper`. -/
theorem sumPrimesEnv_eq_bklnwPrimeSumUpper (x : ℝ) :
    DbSp2sClean.ExplicitPNT.sumPrimesEnv x = BklnwPrimeSum.primeSumUpper x :=
  rfl

/-- Unconditional discharge of `BklnwPrimeSum.PrimeSumCert2Pow22` from the kernel-certified
theorem `AntPrimeWeil.sum_primes_le_two_pow_22_le`. -/
theorem primeSumCert2Pow22_proved : BklnwPrimeSum.PrimeSumCert2Pow22 := by
  unfold BklnwPrimeSum.PrimeSumCert2Pow22
  exact_mod_cast AntPrimeWeil.sum_primes_le_two_pow_22_le

/-! ### Part 2: `ExplicitPNT` prime-sum envelopes from the four `IEANTN` hypotheses -/

/-- For all real `x ≥ 2^22`, `BklnwPrimeSum.primeSum x ≤ BklnwPrimeSum.primeSumUpper x`
from the four `teorth/IEANTN` hypotheses and the discharged kernel certificate at `2^22`. -/
theorem primeSum_le_upper_of_ieantn
    (hB15 : BklnwPrimeSum.ButheTheorem2_1_5)
    (hB17 : BklnwPrimeSum.ButheTheorem2_1_7)
    (hT8 : BklnwPrimeSum.BKLNWTable8Row40)
    (hFKS2 : BklnwPrimeSum.FKS2Corollary14)
    {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    BklnwPrimeSum.primeSum x ≤ BklnwPrimeSum.primeSumUpper x :=
  BklnwPrimeSum.primeSum_le_upper_of_ieantn primeSumCert2Pow22_proved hB15 hB17 hT8 hFKS2 hx

/-- **Discharged `DbSp2sClean.ExplicitPNT` prime-sum envelope from the four `IEANTN` hypotheses**:
for all real `x ≥ 2^22`, `sumPrimesLe ⌊x⌋₊ ≤ sumPrimesEnv x` (zero `Dusart2018Thm42k2` hypothesis). -/
theorem sumPrimesLe_le_sumPrimesEnv_of_ieantn
    (hB15 : BklnwPrimeSum.ButheTheorem2_1_5)
    (hB17 : BklnwPrimeSum.ButheTheorem2_1_7)
    (hT8 : BklnwPrimeSum.BKLNWTable8Row40)
    (hFKS2 : BklnwPrimeSum.FKS2Corollary14)
    {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊ ≤ DbSp2sClean.ExplicitPNT.sumPrimesEnv x := by
  rw [sumPrimesLe_eq_bklnwPrimeSum, sumPrimesEnv_eq_bklnwPrimeSumUpper]
  exact primeSum_le_upper_of_ieantn hB15 hB17 hT8 hFKS2 hx

/-- Natural-number form: for all `N ≥ 2^22`,
`DbSp2sClean.ExplicitPNT.sumPrimesLe N ≤ DbSp2sClean.ExplicitPNT.sumPrimesEnv (N : ℝ)`
(zero `Dusart2018Thm42k2` hypothesis). -/
theorem sumPrimesLe_nat_le_sumPrimesEnv_of_ieantn
    (hB15 : BklnwPrimeSum.ButheTheorem2_1_5)
    (hB17 : BklnwPrimeSum.ButheTheorem2_1_7)
    (hT8 : BklnwPrimeSum.BKLNWTable8Row40)
    (hFKS2 : BklnwPrimeSum.FKS2Corollary14)
    {N : ℕ} (hN : 2 ^ 22 ≤ N) :
    DbSp2sClean.ExplicitPNT.sumPrimesLe N ≤ DbSp2sClean.ExplicitPNT.sumPrimesEnv (N : ℝ) := by
  have h := sumPrimesLe_le_sumPrimesEnv_of_ieantn hB15 hB17 hT8 hFKS2 (x := (N : ℝ))
    (by exact_mod_cast hN)
  rwa [Nat.floor_natCast] at h

/-! ### Part 3: Rosser–Schoenfeld tails on `[3,594,641, ∞)` from the four `IEANTN` hypotheses -/

private lemma log_le_rpow_fifth_of_3594641 {x : ℝ} (hx : (3594641 : ℝ) ≤ x) :
    Real.log x ≤ x ^ ((1 : ℝ) / 5) := by
  have hx_pos : 0 < x := by linarith
  have he15 : Real.exp 15 ≤ (3594641 : ℝ) := by
    have h1 : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 15 = Real.exp 1 ^ 15 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 15 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 15
      _ ≤ (3594641 : ℝ) := by norm_num
  have hL_ge : (15 : ℝ) ≤ Real.log x := by
    have hm : Real.log (Real.exp 15) ≤ Real.log x :=
      Real.log_le_log (Real.exp_pos 15) (he15.trans hx)
    rwa [Real.log_exp] at hm
  set u := Real.log x
  have hexp_eq : x ^ ((1 : ℝ) / 5) = Real.exp (u / 5) := by
    rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
  rw [hexp_eq]
  have he3 : (19 : ℝ) ≤ Real.exp 3 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (19 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hmono : MonotoneOn (fun s : ℝ => Real.exp (s / 5) - s) (Set.Ici 15) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f := fun s : ℝ => Real.exp (s / 5) - s)
      (f' := fun s : ℝ => Real.exp (s / 5) / 5 - 1) (convex_Ici 15) ?_ ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_id.div_const 5)).sub continuous_id).continuousOn
    · intro s _
      have hd1 : HasDerivAt (fun r : ℝ => r / 5) (1 / 5) s := by
        simpa using (hasDerivAt_id s).div_const 5
      have hd2 : HasDerivAt (fun r : ℝ => Real.exp (r / 5)) (Real.exp (s / 5) / 5) s := by
        refine ((Real.hasDerivAt_exp (s / 5)).comp s hd1).congr_deriv ?_
        simp only [div_eq_mul_inv, one_mul]
      exact (hd2.sub (hasDerivAt_id s)).hasDerivWithinAt
    · intro s hs
      have hs15 : (15 : ℝ) ≤ s := by rw [interior_Ici] at hs; exact hs.le
      have he : (19 : ℝ) ≤ Real.exp (s / 5) :=
        he3.trans (Real.exp_le_exp.mpr (by linarith))
      linarith
  have hval15 : (0 : ℝ) ≤ Real.exp ((15 : ℝ) / 5) - 15 := by
    rw [show (15 : ℝ) / 5 = 3 by norm_num]; linarith
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hL_ge hL_ge
  linarith

private lemma psi_sub_theta_le_two_sqrt_of_3594641 {x : ℝ} (hx : (3594641 : ℝ) ≤ x) :
    ψ x - θ x ≤ 2 * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4_lt : Real.log 4 < (1.3863 : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hN_ge : 5 ≤ ⌊Real.log x / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)]
    have hpow : (2 : ℝ) ^ 5 ≤ x := by norm_num; linarith
    have hm : Real.log ((2 : ℝ) ^ 5) ≤ Real.log x := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hm
    rw [le_div_iff₀ hlog2_pos]
    norm_num at hm ⊢
    linarith
  set N := ⌊Real.log x / Real.log 2⌋₊
  have hsum_eq : ψ x - θ x = ∑ n ∈ Finset.Icc 2 N, θ (x ^ ((1 : ℝ) / n)) := by
    have h := Chebyshev.psi_eq_theta_add_sum_theta hx2; linarith
  rw [hsum_eq]
  have hIcc_split : Finset.Icc 2 N = {2, 3, 4} ∪ Finset.Icc 5 N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({2, 3, 4} : Finset ℕ) (Finset.Icc 5 N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2
    omega
  rw [hIcc_split, Finset.sum_union hdisj]
  have h1234 : ∑ n ∈ ({2, 3, 4} : Finset ℕ), θ (x ^ ((1 : ℝ) / n)) =
      θ (x ^ ((1 : ℝ) / 2)) + θ (x ^ ((1 : ℝ) / 3)) + θ (x ^ ((1 : ℝ) / 4)) := by
    simp [add_assoc]
  rw [h1234]
  have hb2 : θ (x ^ ((1 : ℝ) / 2)) ≤ Real.log 4 * Real.sqrt x := by
    simpa only [← Real.sqrt_eq_rpow] using
      Chebyshev.theta_le_log4_mul_x (x := Real.sqrt x) (Real.sqrt_nonneg x)
  have hb3 : θ (x ^ ((1 : ℝ) / 3)) ≤ (0.12 : ℝ) * Real.sqrt x := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := x ^ ((1 : ℝ) / 3)) (by positivity)
    have hx16 : (12 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := by
      have hpow : (12 : ℝ) ^ 6 ≤ x := by norm_num; linarith
      have := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this ⊢; exact this
    have hsplit : x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    have hdiv : x ^ ((1 : ℝ) / 3) ≤ Real.sqrt x / 12 := by
      rw [le_div_iff₀ (by norm_num)]
      calc x ^ ((1 : ℝ) / 3) * 12
          ≤ x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_left hx16 (by positivity)
        _ = Real.sqrt x := hsplit
    calc θ (x ^ ((1 : ℝ) / 3))
        ≤ Real.log 4 * x ^ ((1 : ℝ) / 3) := h1
      _ ≤ 1.3863 * (Real.sqrt x / 12) :=
          mul_le_mul hlog4_lt.le hdiv (by positivity) (by norm_num)
      _ ≤ 0.12 * Real.sqrt x := by
          have : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
          rw [show (1.3863 : ℝ) * (Real.sqrt x / 12) = (1.3863 / 12) * Real.sqrt x by ring]
          nlinarith
  have hb4 : θ (x ^ ((1 : ℝ) / 4)) ≤ (0.04 : ℝ) * Real.sqrt x := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := x ^ ((1 : ℝ) / 4)) (by positivity)
    have hx14 : (43 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have hpow : (43 : ℝ) ^ 4 ≤ x := by norm_num; linarith
      have := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this ⊢; exact this
    have hsplit : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    have hdiv : x ^ ((1 : ℝ) / 4) ≤ Real.sqrt x / 43 := by
      rw [le_div_iff₀ (by norm_num)]
      calc x ^ ((1 : ℝ) / 4) * 43
          ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hx14 (by positivity)
        _ = Real.sqrt x := hsplit
    calc θ (x ^ ((1 : ℝ) / 4))
        ≤ Real.log 4 * x ^ ((1 : ℝ) / 4) := h1
      _ ≤ 1.3863 * (Real.sqrt x / 43) :=
          mul_le_mul hlog4_lt.le hdiv (by positivity) (by norm_num)
      _ ≤ 0.04 * Real.sqrt x := by
          have : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
          rw [show (1.3863 : ℝ) * (Real.sqrt x / 43) = (1.3863 / 43) * Real.sqrt x by ring]
          nlinarith
  have hb5 : ∑ n ∈ Finset.Icc 5 N, θ (x ^ ((1 : ℝ) / n)) ≤ (0.45 : ℝ) * Real.sqrt x := by
    have hterm : ∀ n ∈ Finset.Icc 5 N, θ (x ^ ((1 : ℝ) / n)) ≤ Real.log 4 * x ^ ((1 : ℝ) / 5) := by
      intro n hn
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hpow_le : x ^ ((1 : ℝ) / n) ≤ x ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (one_div_le_one_div_of_le (by norm_num) hn5)
      exact (Chebyshev.theta_mono hpow_le).trans
        (Chebyshev.theta_le_log4_mul_x (by positivity))
    have hcard_le : ((Finset.Icc 5 N).card : ℝ) ≤ Real.log x / Real.log 2 := by
      have hc : (Finset.Icc 5 N).card ≤ N := by rw [Nat.card_Icc]; omega
      calc ((Finset.Icc 5 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hc
        _ ≤ Real.log x / Real.log 2 :=
            Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
    have hx10 : (4.5 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
      have hpow : (4.5 : ℝ) ^ 10 ≤ x := by norm_num; linarith
      have := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this ⊢; exact this
    have hlogx_le := log_le_rpow_fifth_of_3594641 hx
    have h25_le : x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) ≤ Real.sqrt x / 4.5 := by
      have hsplit : x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 10) = Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      rw [le_div_iff₀ (by norm_num)]
      calc x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) * 4.5
          ≤ x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hx10 (by positivity)
        _ = Real.sqrt x := hsplit
    calc ∑ n ∈ Finset.Icc 5 N, θ (x ^ ((1 : ℝ) / n))
        ≤ ∑ _n ∈ Finset.Icc 5 N, Real.log 4 * x ^ ((1 : ℝ) / 5) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 5 N).card : ℝ) * (Real.log 4 * x ^ ((1 : ℝ) / 5)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by linarith) (by positivity))
      _ = 2 * (Real.log x * x ^ ((1 : ℝ) / 5)) := by
          rw [hlog4_eq]; field_simp [hlog2_pos.ne']
      _ ≤ 2 * (x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlogx_le (by positivity)) (by norm_num)
      _ ≤ 2 * (Real.sqrt x / 4.5) := mul_le_mul_of_nonneg_left h25_le (by norm_num)
      _ ≤ 0.45 * Real.sqrt x := by
          have : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
          rw [show (2 : ℝ) * (Real.sqrt x / 4.5) = (2 / 4.5) * Real.sqrt x by ring]
          nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  nlinarith

/-- From the four `teorth/IEANTN` hypotheses, `|θ(x) - x| ≤ 0.0125 * x` for all `x ≥ 3,594,641`,
matching the bound consumed by `DbSp2sClean.ExplicitPNT.rosser_schoenfeld_*_tail`. -/
theorem theta_abs_sub_le_small_of_ieantn
    (hB15 : BklnwPrimeSum.ButheTheorem2_1_5)
    (hB17 : BklnwPrimeSum.ButheTheorem2_1_7)
    (hT8 : BklnwPrimeSum.BKLNWTable8Row40)
    (hFKS2 : BklnwPrimeSum.FKS2Corollary14)
    {x : ℝ} (hx : (3594641 : ℝ) ≤ x) :
    |θ x - x| ≤ (0.0125 : ℝ) * x := by
  have hx_pos : 0 < x := by linarith
  by_cases hx19 : x ≤ (10 : ℝ) ^ (19 : ℕ)
  · have hup : θ x < x := by
      have h1 := hB17 x (by linarith) hx19
      have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      linarith
    have hpsi : x - ψ x ≤ (0.94 : ℝ) * Real.sqrt x :=
      (le_abs_self _).trans (hB15 x (by linarith) hx19)
    have hdiff : ψ x - θ x ≤ 2 * Real.sqrt x := psi_sub_theta_le_two_sqrt_of_3594641 hx
    have hsq_le : Real.sqrt x ≤ (0.004 : ℝ) * x := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    rw [abs_le]
    have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    constructor <;> linarith
  · have hx19' : (10 : ℝ) ^ (19 : ℕ) ≤ x := (not_le.mp hx19).le
    by_cases hx25 : x ≤ Real.exp 25000
    · have hexp40 : Real.exp 40 ≤ (10 : ℝ) ^ (19 : ℕ) := by
        have he : Real.exp 1 ≤ (2.8 : ℝ) := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 40 = Real.exp 1 ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (2.8 : ℝ) ^ 40 := pow_le_pow_left₀ (Real.exp_pos 1).le he 40
          _ ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
      have hpsi : |ψ x - x| ≤ (1.93378e-8 : ℝ) * x := hT8 x (hexp40.trans hx19') hx25
      have hL_ge : (40 : ℝ) ≤ Real.log x := by
        have h1 : Real.log (Real.exp 40) ≤ Real.log x :=
          Real.log_le_log (Real.exp_pos 40) (hexp40.trans hx19')
        rwa [Real.log_exp] at h1
      have hlog_le : Real.log x ≤ (1e-7 : ℝ) * Real.sqrt x := by
        set u := Real.log x
        set y := u / 2
        have hy20 : (20 : ℝ) ≤ y := by show (20 : ℝ) ≤ u / 2; linarith
        have hsqrt_eq : Real.sqrt x = Real.exp y := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; show u * (1 / 2) = u / 2; ring
        have he20 : (4e8 : ℝ) ≤ Real.exp 20 := by
          have h1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (4e8 : ℝ) ≤ (2.71 : ℝ) ^ 20 := by norm_num
            _ ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) h1 20
            _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
        have hge : (4e8 : ℝ) * (y - 19) ≤ Real.exp y := by
          have hprod : Real.exp y = Real.exp 20 * Real.exp (y - 20) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hprod]
          calc (4e8 : ℝ) * (y - 19)
              ≤ Real.exp 20 * (1 + (y - 20)) :=
                mul_le_mul he20 (by linarith) (by linarith) (Real.exp_pos 20).le
            _ ≤ Real.exp 20 * Real.exp (y - 20) :=
                mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y - 20)])
                  (Real.exp_pos 20).le
        rw [hsqrt_eq]
        have heq40 : (1e-7 : ℝ) * ((4e8 : ℝ) * (y - 19)) = 40 * (y - 19) := by norm_num; ring
        calc u = 2 * y := by ring
          _ ≤ 40 * (y - 19) := by linarith
          _ = (1e-7 : ℝ) * ((4e8 : ℝ) * (y - 19)) := heq40.symm
          _ ≤ (1e-7 : ℝ) * Real.exp y := mul_le_mul_of_nonneg_left hge (by norm_num)
      have hdiff1 : ψ x - θ x ≤ 2 * Real.sqrt x * Real.log x :=
        Chebyshev.psi_sub_theta_le (by linarith)
      have hdiff2 : ψ x - θ x ≤ (2e-7 : ℝ) * x := by
        calc ψ x - θ x ≤ 2 * Real.sqrt x * Real.log x := hdiff1
          _ ≤ 2 * Real.sqrt x * ((1e-7 : ℝ) * Real.sqrt x) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = (2e-7 : ℝ) * (Real.sqrt x * Real.sqrt x) := by ring
          _ = (2e-7 : ℝ) * x := by rw [Real.mul_self_sqrt hx_pos.le]
      have hth_le_psi : θ x ≤ ψ x := Chebyshev.theta_le_psi x
      have ⟨hlo, hhi⟩ := abs_le.mp hpsi
      rw [abs_le]
      constructor <;> linarith
    · have hx25' : Real.exp 25000 ≤ x := (not_le.mp hx25).le
      have hL_ge : (25000 : ℝ) ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos 25000) hx25'
        rwa [Real.log_exp] at this
      set R : ℝ := 5.5666305
      have hR_pos : 0 < R := by norm_num [R]
      set u : ℝ := Real.sqrt (Real.log x / R)
      have hu_ge : (67 : ℝ) ≤ u := by
        rw [Real.le_sqrt (by norm_num) (div_nonneg (by linarith) hR_pos.le),
          le_div_iff₀ hR_pos]
        norm_num [R] at hL_ge ⊢; linarith
      have hu_pos : 0 < u := by linarith
      have hpow32 : (Real.log x / R) ^ ((3 : ℝ) / 2) = u ^ 3 := by
        have hnn : 0 ≤ Real.log x / R := div_nonneg (by linarith) hR_pos.le
        calc (Real.log x / R) ^ ((3 : ℝ) / 2)
            = (Real.log x / R) ^ (((1 : ℝ) / 2) * (3 : ℕ)) := by norm_num
          _ = ((Real.log x / R) ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) :=
              Real.rpow_mul_natCast hnn ((1 : ℝ) / 2) 3
          _ = u ^ 3 := by rw [← Real.sqrt_eq_rpow]
      have hpow12 : (Real.log x / R) ^ ((1 : ℝ) / 2) = u := (Real.sqrt_eq_rpow _).symm
      have hdiv := hFKS2 x (by linarith)
      rw [hpow32, hpow12] at hdiv
      have htaylor : (2 * u) ^ 9 / (Nat.factorial 9 : ℝ) ≤ Real.exp (2 * u) :=
        Real.pow_div_factorial_le_exp (2 * u) (by linarith) 9
      have hfac : (Nat.factorial 9 : ℝ) = (362880 : ℝ) := by norm_num [Nat.factorial]
      rw [hfac] at htaylor
      have hexp_neg : Real.exp (-2 * u) ≤ (362880 : ℝ) / (2 * u) ^ 9 := by
        have hmul : Real.exp (-2 * u) = (Real.exp (2 * u))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hmul, inv_le_iff_one_le_mul₀ (Real.exp_pos (2 * u))]
        have hne : (2 * u) ^ 9 ≠ 0 := by positivity
        calc (1 : ℝ) = (362880 / (2 * u) ^ 9) * ((2 * u) ^ 9 / 362880) := by field_simp [hne]
          _ ≤ (362880 / (2 * u) ^ 9) * Real.exp (2 * u) :=
              mul_le_mul_of_nonneg_left htaylor (by positivity)
      have hu6 : (67 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu_ge 6
      have hbound : |θ x - x| / x ≤ (0.0125 : ℝ) := by
        calc |θ x - x| / x
            ≤ (121.0961 : ℝ) * u ^ 3 * Real.exp (-2 * u) := hdiv
          _ ≤ (121.0961 : ℝ) * u ^ 3 * ((362880 : ℝ) / (2 * u) ^ 9) :=
              mul_le_mul_of_nonneg_left hexp_neg (by positivity)
          _ = (121.0961 : ℝ) * (362880 : ℝ) / ((512 : ℝ) * u ^ 6) := by
              field_simp [hu_pos.ne']; ring
          _ ≤ (121.0961 : ℝ) * (362880 : ℝ) / ((512 : ℝ) * (67 : ℝ) ^ 6) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hu6 (by norm_num))
          _ ≤ (0.0125 : ℝ) := by norm_num
      exact (div_le_iff₀ hx_pos).mp hbound

/-- Rosser–Schoenfeld Theorem 9 & 10 tails directly from the four `teorth/IEANTN` hypotheses
(matching the statement of `DbSp2sAntBridge.rosser_schoenfeld_tails_of_dusart2018Thm42k2`
with zero `Dusart2018Thm42k2` hypothesis). -/
theorem rosser_schoenfeld_tails_of_ieantn
    (hB15 : BklnwPrimeSum.ButheTheorem2_1_5)
    (hB17 : BklnwPrimeSum.ButheTheorem2_1_7)
    (hT8 : BklnwPrimeSum.BKLNWTable8Row40)
    (hFKS2 : BklnwPrimeSum.FKS2Corollary14) :
    (∀ x : ℝ, 3594641 ≤ x → θ x < 1.01624 * x) ∧
    (∀ x : ℝ, 3594641 ≤ x → 0.84 * x < θ x) ∧
    (∀ x : ℝ, 3594641 ≤ x → 0.93 * x < θ x) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h := (abs_le.mp (theta_abs_sub_le_small_of_ieantn hB15 hB17 hT8 hFKS2 hx)).2
    linarith
  · have h := (abs_le.mp (theta_abs_sub_le_small_of_ieantn hB15 hB17 hT8 hFKS2 hx)).1
    linarith
  · have h := (abs_le.mp (theta_abs_sub_le_small_of_ieantn hB15 hB17 hT8 hFKS2 hx)).1
    linarith

end BklnwAntPrimeBridge
