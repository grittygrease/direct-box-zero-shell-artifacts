import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Stieltjes Prime-Sum Envelope Transfer from BKLNW (2021), Büthe (2018), and FKS2 (2023)

Replaces the unformalized `Dusart2018Thm42k2` hypothesis (`|θ(x) - x| ≤ 0.2 x / (log x)^2` for
`x ≥ 3,594,641`) in `AntPrimeWeil.StieltjesPrimeSum` with stronger published explicit Chebyshev
bounds whose verbatim Lean statements live in `teorth/IEANTN` (Apache-2.0):

1. `ButheTheorem2_1_5`: `|x - ψ(x)| ≤ 0.94 √x` for `11 < x ≤ 10^19`
   (verbatim `ButheTheorem2.v1.theorem_2_psi`, Comparator-verified in `IEANTN` from `eq_6_2` and
   `table_1_interval_bounds`).
2. `ButheTheorem2_1_7`: `0.05 √x < x - θ(x)` for `1 ≤ x ≤ 10^19`
   (verbatim `ButheTheorem2.v1.theorem_2_theta_lower`, Comparator-verified in `IEANTN`).
3. `BKLNWTable8Row40`: `|ψ(x) - x| ≤ 1.93378e-8 * x` for `e^40 ≤ x ≤ e^25000`
   (row `b = 40` of `BKLNW.v2.table8_psi_bound_above`, Comparator-verified in `IEANTN`).
4. `FKS2Corollary14`: `|θ(x) - x| / x ≤ 121.0961 * (log x / 5.5666305)^(3/2) * exp(-2 √(log x / 5.5666305))`
   for `x ≥ 2` (verbatim `FKS2.v1.corollary_14`, Comparator-verified in `IEANTN` from `FKS.v1.psi_classical_bound`).
5. `BKLNWTable15M2_1e6`: `|θ(x) - x| ≤ 0.32309 * x / (log x)^2` for `x > 10^6`
   (row `b = log(10^6)`, column `M₂`, of `BKLNW.v1.table15` / `BKLNW.v4.thm_1b_table`).

All proofs here avoid `sorry`, `admit`, `axiom`, and `native_decide`, use default
`maxHeartbeats = 200000`, and depend only on `[propext, Classical.choice, Quot.sound]`.
-/

namespace BklnwPrimeSum

open Real Chebyshev MeasureTheory

/-! ### Core definitions (matching `AntPrimeWeil.PrimeSumEnvelope2Pow22` / `StieltjesPrimeSum`) -/

/-- Sum of primes up to `x` as a real number: `S(x) = ∑_{p ≤ ⌊x⌋₊, p prime} p`. -/
noncomputable def primeSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ)

/-- Prime-sum upper-bound envelope `U(x) = x^2 / (2 log x) * (1 + 1 / log x)`. -/
noncomputable def primeSumUpper (x : ℝ) : ℝ :=
  x ^ 2 / (2 * Real.log x) * (1 + 1 / Real.log x)

/-! ### Verbatim external analytic-number-theory hypothesis propositions (matching `teorth/IEANTN`) -/

/-- `ButheTheorem2.v1.theorem_2_psi` (Büthe 2018, *Math. Comp.* 87, Thm. 2, eq. `(1.5)`). -/
def ButheTheorem2_1_5 : Prop :=
  ∀ x : ℝ, 11 < x → x ≤ (10 : ℝ) ^ (19 : ℕ) → |x - ψ x| ≤ (0.94 : ℝ) * Real.sqrt x

/-- `ButheTheorem2.v1.theorem_2_theta_lower` (Büthe 2018, *Math. Comp.* 87, Thm. 2, eq. `(1.7)`). -/
def ButheTheorem2_1_7 : Prop :=
  ∀ x : ℝ, 1 ≤ x → x ≤ (10 : ℝ) ^ (19 : ℕ) → (0.05 : ℝ) * Real.sqrt x < x - θ x

/-- Row `(40, 1.93378e-8)` of `BKLNW.v2.table8_psi_bound_above`
(BKLNW 2021, *Math. Comp.* 90, Table 8). -/
def BKLNWTable8Row40 : Prop :=
  ∀ x : ℝ, Real.exp 40 ≤ x → x ≤ Real.exp 25000 → |ψ x - x| ≤ (1.93378e-8 : ℝ) * x

/-- `FKS2.v1.corollary_14` (Fiori–Kadiri–Swidinsky 2023, *Res. Number Theory* 9, Cor. 14). -/
def FKS2Corollary14 : Prop :=
  ∀ x : ℝ, 2 ≤ x →
    |θ x - x| / x ≤
      (121.0961 : ℝ) * (Real.log x / 5.5666305) ^ ((3 : ℝ) / 2) *
        Real.exp (-2 * (Real.log x / 5.5666305) ^ ((1 : ℝ) / 2))

/-- Row `b = log(10^6)`, column `M₂ = 0.32309` of BKLNW (2021) Table 15 (`BKLNW.v4.thm_1b_table`). -/
def BKLNWTable15M2_1e6 : Prop :=
  ∀ x : ℝ, (10 : ℝ) ^ (6 : ℕ) < x → |θ x - x| ≤ (0.32309 : ℝ) * x / (Real.log x) ^ 2

/-- Kernel-certified upper bound at `x = 2^22` (proved in `AntPrimeWeil.PrimeSumCert2Pow22`). -/
def PrimeSumCert2Pow22 : Prop :=
  ((∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p : ℕ) : ℝ) ≤ (612219909155 : ℝ)

/-- Exact prime-sum value upper bound at `x = 2^22` (`∑_{p ≤ 2^22} p = 596,946,687,124`). -/
def PrimeSumExact2Pow22 : Prop :=
  ((∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p : ℕ) : ℝ) ≤ (596946687124 : ℝ)

/-! ### Part 1: Master zero-interior-jump Stieltjes identity -/

private noncomputable def coeffPrimeLog (n : ℕ) : ℝ :=
  if n.Prime then Real.log n else 0

private lemma sum_coeffPrimeLog_eq_theta (t : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, coeffPrimeLog k = θ t := by
  rw [Chebyshev.theta_eq_sum_Icc]
  unfold coeffPrimeLog
  rw [Finset.sum_filter]

private lemma sum_id_div_log_mul_coeffPrimeLog (n m : ℕ) :
    ∑ k ∈ Finset.Ioc n m, (k / Real.log k) * coeffPrimeLog k =
      ∑ k ∈ (Finset.Ioc n m).filter Nat.Prime, (k : ℝ) := by
  unfold coeffPrimeLog
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
    field_simp [hlog_ne]
  · simp

private lemma hasDerivAt_id_div_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => s / Real.log s) ((Real.log t - 1) / (Real.log t) ^ 2) t := by
  have ht_pos : 0 < t := by linarith
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
  convert h1.div h2 hlog_ne using 1
  field_simp [ht_pos.ne', hlog_ne]

private lemma deriv_id_div_log {t : ℝ} (ht : 1 < t) :
    deriv (fun s : ℝ => s / Real.log s) t = (Real.log t - 1) / (Real.log t) ^ 2 :=
  (hasDerivAt_id_div_log ht).deriv

private lemma hasDerivAt_sq_div_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => s ^ 2 / Real.log s)
      (2 * t / Real.log t - t / (Real.log t) ^ 2) t := by
  have ht_pos : 0 < t := by linarith
  have hL_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
  convert hsq.div hlog hL_ne using 1
  field_simp [ht_pos.ne', hL_ne]

private lemma hasDerivAt_primeSumUpper {t : ℝ} (ht : 1 < t) :
    HasDerivAt primeSumUpper
      (t / Real.log t + t / (2 * (Real.log t) ^ 2) - t / (Real.log t) ^ 3) t := by
  have ht_pos : 0 < t := by linarith
  have hL_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
  have h2log : HasDerivAt (fun s : ℝ => 2 * Real.log s) (2 * t⁻¹) t := hlog.const_mul 2
  have hterm1 : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * Real.log s))
      ((2 * t * (2 * Real.log t) - t ^ 2 * (2 * t⁻¹)) / (2 * Real.log t) ^ 2) t :=
    hsq.div h2log (mul_ne_zero (by norm_num) hL_ne)
  have hinv : HasDerivAt (fun s : ℝ => 1 + 1 / Real.log s) (-(t⁻¹ / (Real.log t) ^ 2)) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).div hlog hL_ne
    convert (hasDerivAt_const t (1 : ℝ)).add h1 using 1
    field_simp [hL_ne]
    ring
  have hprod := hterm1.mul hinv
  have heq : primeSumUpper = fun s : ℝ => s ^ 2 / (2 * Real.log s) * (1 + 1 / Real.log s) := rfl
  rw [heq]
  convert hprod using 1
  field_simp [ht_pos.ne', hL_ne]
  ring

private lemma continuousOn_log_Icc {x₀ x : ℝ} (hx₀ : 1 < x₀) :
    ContinuousOn Real.log (Set.Icc x₀ x) :=
  Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne'

private lemma continuousOn_fderiv_Icc {x₀ x : ℝ} (hx₀ : 1 < x₀) :
    ContinuousOn (fun t : ℝ => (Real.log t - 1) / (Real.log t) ^ 2) (Set.Icc x₀ x) := by
  have hL := continuousOn_log_Icc (x := x) hx₀
  exact (hL.sub continuousOn_const).div (hL.pow 2)
    fun t ht => pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'

private lemma integrableOn_fderiv_mul_theta {x₀ x : ℝ} (hx₀ : 3 ≤ x₀) :
    IntegrableOn (fun t => ((Real.log t - 1) / (Real.log t) ^ 2) * θ t) (Set.Ioc x₀ x) := by
  have h1 := integrableOn_mul_sum_Icc (c := coeffPrimeLog) (m := 0) (by linarith : 0 ≤ x₀)
    ((continuousOn_fderiv_Icc (x := x) (by linarith)).integrableOn_compact isCompact_Icc)
  refine (h1.mono_set Set.Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
  intro t _
  dsimp only
  rw [sum_coeffPrimeLog_eq_theta]

/-- Exact Stieltjes integration-by-parts identity relating `primeSum x - primeSum x₀` to `θ(t)`. -/
theorem primeSum_sub_eq_stieltjes {x₀ x : ℝ} (hx₀ : 3 ≤ x₀) (hle : x₀ ≤ x) :
    primeSum x - primeSum x₀ =
      (x / Real.log x) * θ x - (x₀ / Real.log x₀) * θ x₀ -
        ∫ t in Set.Ioc x₀ x, ((Real.log t - 1) / (Real.log t) ^ 2) * θ t := by
  have hdiff : ∀ t ∈ Set.Icc x₀ x, DifferentiableAt ℝ (fun s : ℝ => s / Real.log s) t :=
    fun t ht => (hasDerivAt_id_div_log (by linarith [ht.1])).differentiableAt
  have hint : IntegrableOn (deriv (fun s : ℝ => s / Real.log s)) (Set.Icc x₀ x) := by
    refine ((continuousOn_fderiv_Icc (x := x) (by linarith)).integrableOn_compact
      isCompact_Icc).congr_fun ?_ measurableSet_Icc
    intro t ht
    exact (deriv_id_div_log (by linarith [ht.1])).symm
  have habel := sum_mul_eq_sub_sub_integral_mul (c := coeffPrimeLog)
    (f := fun s : ℝ => s / Real.log s) (by linarith) hle hdiff hint
  have hlhs : ∑ k ∈ Finset.Ioc ⌊x₀⌋₊ ⌊x⌋₊, (k / Real.log k) * coeffPrimeLog k =
      primeSum x - primeSum x₀ := by
    rw [sum_id_div_log_mul_coeffPrimeLog]
    unfold primeSum
    have hfl : ⌊x₀⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hle
    have hsplit : (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime =
        (Finset.Icc 0 ⌊x₀⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊x₀⌋₊ ⌊x⌋₊).filter Nat.Prime := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hk2⟩, hp⟩
        by_cases hk : k ≤ ⌊x₀⌋₊
        · exact Or.inl ⟨⟨Nat.zero_le _, hk⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hk2⟩, hp⟩
      · rintro (⟨⟨_, hk2⟩, hp⟩ | ⟨⟨_, hk2⟩, hp⟩)
        · exact ⟨⟨Nat.zero_le _, le_trans hk2 hfl⟩, hp⟩
        · exact ⟨⟨Nat.zero_le _, hk2⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 0 ⌊x₀⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊x₀⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    ring
  rw [hlhs] at habel
  rw [habel]
  simp_rw [sum_coeffPrimeLog_eq_theta]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [deriv_id_div_log (by linarith [ht.1])]

/-- **Master zero-interior-jump Stieltjes identity**:
for all `3 ≤ x₀ ≤ x`,
`(S(x) - U(x)) - (S(x₀) - U(x₀)) = (x/log x)(θ(x) - x) - (x₀/log x₀)(θ(x₀) - x₀)
  + ∫_{x₀}^{x} [((log t - 1)/(log t)^2)(t - θ(t)) - (t/(log t)^2)(1/2 - 1/log t)] dt`. -/
theorem primeSum_sub_upper_master {x₀ x : ℝ} (hx₀ : 3 ≤ x₀) (hle : x₀ ≤ x) :
    (primeSum x - primeSumUpper x) - (primeSum x₀ - primeSumUpper x₀) =
      (x / Real.log x) * (θ x - x) - (x₀ / Real.log x₀) * (θ x₀ - x₀) +
        ∫ t in Set.Ioc x₀ x,
          (((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) -
            t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t)) := by
  have hst := primeSum_sub_eq_stieltjes hx₀ hle
  set H : ℝ → ℝ := fun s => s ^ 2 / Real.log s - primeSumUpper s
  set H' : ℝ → ℝ := fun t =>
    (2 * t / Real.log t - t / (Real.log t) ^ 2) -
      (t / Real.log t + t / (2 * (Real.log t) ^ 2) - t / (Real.log t) ^ 3)
  have hH_deriv : ∀ t ∈ Set.uIcc x₀ x, HasDerivAt H (H' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    exact (hasDerivAt_sq_div_log (by linarith [ht.1])).sub
      (hasDerivAt_primeSumUpper (by linarith [ht.1]))
  have hH'_cont : ContinuousOn H' (Set.Icc x₀ x) := by
    have hL := continuousOn_log_Icc (x := x) (show 1 < x₀ by linarith)
    have hLne : ∀ t ∈ Set.Icc x₀ x, Real.log t ≠ 0 :=
      fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
    refine ContinuousOn.sub ?_ ?_
    · exact ((continuousOn_const.mul continuousOn_id).div hL hLne).sub
        (continuousOn_id.div (hL.pow 2) fun t ht => pow_ne_zero 2 (hLne t ht))
    · exact ((continuousOn_id.div hL hLne).add
        (continuousOn_id.div (continuousOn_const.mul (hL.pow 2))
          fun t ht => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 (hLne t ht)))).sub
        (continuousOn_id.div (hL.pow 3) fun t ht => pow_ne_zero 3 (hLne t ht))
  have hftc : ∫ t in Set.Ioc x₀ x, H' t = H x - H x₀ := by
    rw [← intervalIntegral.integral_of_le hle]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
      (hH'_cont.intervalIntegrable_of_Icc hle)
  have hH'_eq : ∀ t ∈ Set.Ioc x₀ x, H' t =
      ((Real.log t - 1) / (Real.log t) ^ 2) * t -
        t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) := by
    intro t ht
    have hLne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    dsimp only [H']
    field_simp [hLne]
    ring
  have hint_th : IntegrableOn (fun t => ((Real.log t - 1) / (Real.log t) ^ 2) * θ t)
      (Set.Ioc x₀ x) := integrableOn_fderiv_mul_theta hx₀
  have hint_H' : IntegrableOn H' (Set.Ioc x₀ x) :=
    (hH'_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsub_int :
      ∫ t in Set.Ioc x₀ x, (H' t - ((Real.log t - 1) / (Real.log t) ^ 2) * θ t) =
        ∫ t in Set.Ioc x₀ x,
          (((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) -
            t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hH'_eq t ht]
    ring
  rw [MeasureTheory.integral_sub hint_H' hint_th, hftc] at hsub_int
  have hx_sq : (x / Real.log x) * x = x ^ 2 / Real.log x := by ring
  have hx0_sq : (x₀ / Real.log x₀) * x₀ = x₀ ^ 2 / Real.log x₀ := by ring
  dsimp only [H] at hsub_int
  linarith

/-! ### Part 2: Elementary pure-Mathlib `ψ(x) - θ(x) ≤ 2 √x` for all `x ≥ 2^22` -/

private lemma log_le_rpow_fifth {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    Real.log x ≤ x ^ ((1 : ℝ) / 5) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hL_ge : (15 : ℝ) ≤ Real.log x := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hm : Real.log ((2 : ℝ) ^ 22) ≤ Real.log x := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at hm
    norm_num at hm
    linarith
  set u := Real.log x
  have hexp_eq : x ^ ((1 : ℝ) / 5) = Real.exp (u / 5) := by
    rw [Real.rpow_def_of_pos hx_pos]
    congr 1
    ring
  rw [hexp_eq]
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
      have hs15 : (15 : ℝ) ≤ s := by
        rw [interior_Ici] at hs
        exact hs.le
      have he3 : (19 : ℝ) ≤ Real.exp 3 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (19 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have he : (19 : ℝ) ≤ Real.exp (s / 5) :=
        he3.trans (Real.exp_le_exp.mpr (by linarith))
      linarith
  have hval15 : (0 : ℝ) ≤ Real.exp ((15 : ℝ) / 5) - 15 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (19 : ℝ) ≤ Real.exp 3 := by
      calc (19 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [show (15 : ℝ) / 5 = 3 by norm_num]
    linarith
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hL_ge hL_ge
  linarith

private lemma psi_sub_theta_le_two_sqrt {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    ψ x - θ x ≤ 2 * Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2 : 2 ≤ x := by norm_num at hx ⊢; linarith
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4_lt : Real.log 4 < (1.3863 : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hN_ge : 5 ≤ ⌊Real.log x / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)]
    have hm : Real.log ((2 : ℝ) ^ 22) ≤ Real.log x := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at hm
    rw [le_div_iff₀ hlog2_pos]
    norm_num at hm ⊢
    linarith
  set N := ⌊Real.log x / Real.log 2⌋₊
  have hsum_eq : ψ x - θ x = ∑ n ∈ Finset.Icc 2 N, θ (x ^ ((1 : ℝ) / n)) := by
    have h := Chebyshev.psi_eq_theta_add_sum_theta hx2
    linarith
  rw [hsum_eq]
  have hIcc_split : Finset.Icc 2 N = {2, 3, 4} ∪ Finset.Icc 5 N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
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
    have h1 := Chebyshev.theta_le_log4_mul_x (x := Real.sqrt x) (Real.sqrt_nonneg x)
    exact (by simpa only [← Real.sqrt_eq_rpow] using h1)
  have hb3 : θ (x ^ ((1 : ℝ) / 3)) ≤ (0.1101 : ℝ) * Real.sqrt x := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := x ^ ((1 : ℝ) / 3)) (by positivity)
    have hx16 : (12.6 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := by
      have hpow : (12.6 : ℝ) ^ 6 ≤ x := by
        calc (12.6 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 22 := by norm_num
          _ ≤ x := hx
      have := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this
      linarith
    have hsplit : x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      norm_num
    have hdiv : x ^ ((1 : ℝ) / 3) ≤ Real.sqrt x / 12.6 := by
      rw [le_div_iff₀ (by norm_num)]
      calc x ^ ((1 : ℝ) / 3) * 12.6
          ≤ x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_left hx16 (by positivity)
        _ = Real.sqrt x := hsplit
    calc θ (x ^ ((1 : ℝ) / 3))
        ≤ Real.log 4 * x ^ ((1 : ℝ) / 3) := h1
      _ ≤ 1.3863 * (Real.sqrt x / 12.6) :=
          mul_le_mul hlog4_lt.le hdiv (by positivity) (by norm_num)
      _ ≤ 0.1101 * Real.sqrt x := by
          have : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
          rw [show (1.3863 : ℝ) * (Real.sqrt x / 12.6) = (1.3863 / 12.6) * Real.sqrt x by ring]
          nlinarith
  have hb4 : θ (x ^ ((1 : ℝ) / 4)) ≤ (0.0307 : ℝ) * Real.sqrt x := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := x ^ ((1 : ℝ) / 4)) (by positivity)
    have hx14 : (45.2 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have hpow : (45.2 : ℝ) ^ 4 ≤ x := by
        calc (45.2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 22 := by norm_num
          _ ≤ x := hx
      have := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this ⊢
      exact this
    have hsplit : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      norm_num
    have hdiv : x ^ ((1 : ℝ) / 4) ≤ Real.sqrt x / 45.2 := by
      rw [le_div_iff₀ (by norm_num)]
      calc x ^ ((1 : ℝ) / 4) * 45.2
          ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hx14 (by positivity)
        _ = Real.sqrt x := hsplit
    calc θ (x ^ ((1 : ℝ) / 4))
        ≤ Real.log 4 * x ^ ((1 : ℝ) / 4) := h1
      _ ≤ 1.3863 * (Real.sqrt x / 45.2) :=
          mul_le_mul hlog4_lt.le hdiv (by positivity) (by norm_num)
      _ ≤ 0.0307 * Real.sqrt x := by
          have : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
          rw [show (1.3863 : ℝ) * (Real.sqrt x / 45.2) = (1.3863 / 45.2) * Real.sqrt x by ring]
          nlinarith
  have hb5 : ∑ n ∈ Finset.Icc 5 N, θ (x ^ ((1 : ℝ) / n)) ≤ (0.4445 : ℝ) * Real.sqrt x := by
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
      have hpow : (4.5 : ℝ) ^ 10 ≤ x := by
        calc (4.5 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 22 := by norm_num
          _ ≤ x := hx
      have := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this ⊢
      exact this
    have hlogx_le := log_le_rpow_fifth hx
    have h25_le : x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) ≤ Real.sqrt x / 4.5 := by
      have hsplit : x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 10) = Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        norm_num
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
          rw [hlog4_eq]
          field_simp [hlog2_pos.ne']
      _ ≤ 2 * (x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlogx_le (by positivity)) (by norm_num)
      _ ≤ 2 * (Real.sqrt x / 4.5) := mul_le_mul_of_nonneg_left h25_le (by norm_num)
      _ ≤ 0.4445 * Real.sqrt x := by
          have : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
          rw [show (2 : ℝ) * (Real.sqrt x / 4.5) = (2 / 4.5) * Real.sqrt x by ring]
          nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  nlinarith

/-! ### Part 3: Numerical bounds at `x₀ = 2^22` (using Mathlib's `log_two_{gt,lt}_d9`) -/

lemma log_two_pow_22_bounds_d9 :
    (15.2492379666 : ℝ) < Real.log ((2 : ℝ) ^ 22) ∧
      Real.log ((2 : ℝ) ^ 22) < (15.2492379776 : ℝ) := by
  rw [Real.log_pow]
  constructor
  · have := mul_lt_mul_of_pos_left Real.log_two_gt_d9 (by norm_num : (0 : ℝ) < 22)
    norm_num at this ⊢; linarith
  · have := mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by norm_num : (0 : ℝ) < 22)
    norm_num at this ⊢; linarith

lemma primeSumUpper_two_pow_22_gt :
    (614648079075 : ℝ) < primeSumUpper ((2 : ℝ) ^ 22) := by
  unfold primeSumUpper
  obtain ⟨hlo, hhi⟩ := log_two_pow_22_bounds_d9
  have hLpos : 0 < Real.log ((2 : ℝ) ^ 22) := lt_trans (by norm_num) hlo
  rw [show ((2 : ℝ) ^ 22) ^ 2 = (17592186044416 : ℝ) by norm_num]
  have h1 : (17592186044416 : ℝ) / (2 * (15.2492379776 : ℝ)) ≤
      (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h2 : 1 + 1 / (15.2492379776 : ℝ) ≤ 1 + 1 / Real.log ((2 : ℝ) ^ 22) := by
    have := one_div_le_one_div_of_le hLpos hhi.le
    linarith
  calc (614648079075 : ℝ)
      < (17592186044416 : ℝ) / (2 * (15.2492379776 : ℝ)) *
          (1 + 1 / (15.2492379776 : ℝ)) := by norm_num
    _ ≤ (17592186044416 : ℝ) / (2 * Real.log ((2 : ℝ) ^ 22)) *
          (1 + 1 / Real.log ((2 : ℝ) ^ 22)) :=
        mul_le_mul h1 h2 (by norm_num) (by positivity)

lemma primeSum_two_pow_22_eq :
    primeSum ((2 : ℝ) ^ 22) =
      ((∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p : ℕ) : ℝ) := by
  unfold primeSum
  have hfl : ⌊(2 : ℝ) ^ 22⌋₊ = 2 ^ 22 := by
    rw [show (2 : ℝ) ^ 22 = ((2 ^ 22 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  rw [hfl, Nat.cast_sum]

/-! ### Part 4: Auxiliary bounds on the three IEANTN regimes -/

private lemma exp_40_le_ten_pow_19 : Real.exp 40 ≤ (10 : ℝ) ^ (19 : ℕ) := by
  have he : Real.exp 1 ≤ (2.8 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 40 = Real.exp 1 ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.8 : ℝ) ^ 40 := pow_le_pow_left₀ (Real.exp_pos 1).le he 40
    _ ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num

private lemma two_mul_log_div_sqrt_le_2e7 {x : ℝ} (hx : (10 : ℝ) ^ (19 : ℕ) ≤ x) :
    2 * Real.log x / Real.sqrt x ≤ (2e-7 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hL_ge : (40 : ℝ) ≤ Real.log x := by
    have h1 : Real.log (Real.exp 40) ≤ Real.log x :=
      Real.log_le_log (Real.exp_pos 40) (exp_40_le_ten_pow_19.trans hx)
    rwa [Real.log_exp] at h1
  set u := Real.log x
  have hsqrt_eq : Real.sqrt x = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    congr 1; ring
  have hbound : u ≤ (1e-7 : ℝ) * Real.exp (u / 2) := by
    set y := u / 2
    have hy20 : (20 : ℝ) ≤ y := by
      show (20 : ℝ) ≤ u / 2
      linarith
    have he20 : (4e8 : ℝ) ≤ Real.exp 20 := by
      have h1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (4e8 : ℝ) ≤ (2.71 : ℝ) ^ 20 := by norm_num
        _ ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) h1 20
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_lin : 1 + (y - 20) ≤ Real.exp (y - 20) := by
      linarith [Real.add_one_le_exp (y - 20)]
    have hprod : Real.exp y = Real.exp 20 * Real.exp (y - 20) := by
      rw [← Real.exp_add]; congr 1; ring
    have hge : (4e8 : ℝ) * (y - 19) ≤ Real.exp y := by
      rw [hprod]
      calc (4e8 : ℝ) * (y - 19)
          ≤ Real.exp 20 * (1 + (y - 20)) :=
            mul_le_mul he20 (by linarith) (by linarith) (Real.exp_pos 20).le
        _ ≤ Real.exp 20 * Real.exp (y - 20) :=
            mul_le_mul_of_nonneg_left hexp_lin (Real.exp_pos 20).le
    have hy_le : 2 * y ≤ 40 * (y - 19) := by linarith
    have heq40 : (1e-7 : ℝ) * ((4e8 : ℝ) * (y - 19)) = 40 * (y - 19) := by norm_num; ring
    calc u = 2 * y := by ring
      _ ≤ 40 * (y - 19) := hy_le
      _ = (1e-7 : ℝ) * ((4e8 : ℝ) * (y - 19)) := heq40.symm
      _ ≤ (1e-7 : ℝ) * Real.exp y := mul_le_mul_of_nonneg_left hge (by norm_num)
  rw [div_le_iff₀ hsq_pos, hsqrt_eq]
  linarith

private lemma fks2_mul_log_le_inv16 {x : ℝ} (hx : Real.exp 25000 ≤ x) :
    Real.log x *
      ((121.0961 : ℝ) * (Real.log x / 5.5666305) ^ ((3 : ℝ) / 2) *
        Real.exp (-2 * (Real.log x / 5.5666305) ^ ((1 : ℝ) / 2))) ≤ (1 : ℝ) / 16 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 25000) hx
  have hL_ge : (25000 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 25000) hx
    rwa [Real.log_exp] at this
  set R : ℝ := 5.5666305
  have hR_pos : 0 < R := by norm_num [R]
  set u : ℝ := Real.sqrt (Real.log x / R)
  have hu_ge : (67 : ℝ) ≤ u := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg (by linarith) hR_pos.le)]
    rw [le_div_iff₀ hR_pos]
    norm_num [R] at hL_ge ⊢
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_ge
  have hL_eq : Real.log x = R * u ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) hR_pos.le)]
    field_simp [hR_pos.ne']
  have hpow32 : (Real.log x / R) ^ ((3 : ℝ) / 2) = u ^ 3 := by
    have hnn : 0 ≤ Real.log x / R := div_nonneg (by linarith) hR_pos.le
    calc (Real.log x / R) ^ ((3 : ℝ) / 2)
        = (Real.log x / R) ^ (((1 : ℝ) / 2) * (3 : ℕ)) := by norm_num
      _ = ((Real.log x / R) ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) :=
          Real.rpow_mul_natCast hnn ((1 : ℝ) / 2) 3
      _ = u ^ 3 := by rw [← Real.sqrt_eq_rpow]
  have hpow12 : (Real.log x / R) ^ ((1 : ℝ) / 2) = u := (Real.sqrt_eq_rpow _).symm
  rw [hpow32, hpow12, hL_eq]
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
  have hcoeff : (121.0961 : ℝ) * R ≤ (675 : ℝ) := by norm_num [R]
  have hu4 : (67 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_ge 4
  calc (R * u ^ 2) * ((121.0961 : ℝ) * u ^ 3 * Real.exp (-2 * u))
      = ((121.0961 : ℝ) * R) * u ^ 5 * Real.exp (-2 * u) := by ring
    _ ≤ (675 : ℝ) * u ^ 5 * ((362880 : ℝ) / (2 * u) ^ 9) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (by positivity))
          hexp_neg (Real.exp_pos _).le (by positivity)
    _ = (675 : ℝ) * (362880 : ℝ) / ((512 : ℝ) * u ^ 4) := by
        field_simp [hu_pos.ne']
        ring
    _ ≤ (675 : ℝ) * (362880 : ℝ) / ((512 : ℝ) * (67 : ℝ) ^ 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hu4 (by norm_num))
    _ ≤ (1 : ℝ) / 16 := by norm_num

/-! ### Part 5: Main theorems -/

/-- **Main IEANTN-aligned Prime-Sum Upper Bound (zero `Dusart2018`, zero `sorry`, zero `native_decide`)**:
combines the kernel certificate at `2^22` with verbatim `teorth/IEANTN` statements:
- `ButheTheorem2.v1.theorem_2_psi` (`(1.5)`),
- `ButheTheorem2.v1.theorem_2_theta_lower` (`(1.7)`),
- row `(40, 1.93378e-8)` of `BKLNW.v2.table8_psi_bound_above`, and
- `FKS2.v1.corollary_14`.

Concludes `∑_{p ≤ x} p ≤ x^2 / (2 log x) * (1 + 1 / log x)` for every real `x ≥ 2^22`. -/
theorem primeSum_le_upper_of_ieantn
    (hcert : PrimeSumCert2Pow22)
    (hB15 : ButheTheorem2_1_5)
    (hB17 : ButheTheorem2_1_7)
    (hT8 : BKLNWTable8Row40)
    (hFKS2 : FKS2Corollary14)
    {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    primeSum x ≤ primeSumUpper x := by
  set x₀ : ℝ := (2 : ℝ) ^ 22
  have hx₀_pos : 0 < x₀ := by norm_num [x₀]
  have hx₀_3 : 3 ≤ x₀ := by norm_num [x₀]
  have hx₀_le_1e19 : x₀ ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num [x₀]
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx
  have hL0_lo : (15.2492379666 : ℝ) < Real.log x₀ := log_two_pow_22_bounds_d9.1
  have hL0_gt15 : (15 : ℝ) < Real.log x₀ := lt_trans (by norm_num) hL0_lo
  have hL0_pos : 0 < Real.log x₀ := lt_trans (by norm_num) hL0_gt15
  -- Master identity with zero interior boundary jumps
  have hmaster := primeSum_sub_upper_master hx₀_3 hx
  -- Lower bound on θ(t) for ALL t ≥ x₀:
  --   t - θ(t) ≤ (1/4) * t / (log t - 1)   (in fact much stronger on every sub-interval)
  have hint_lb : ∀ t ∈ Set.Ioc x₀ x,
      t / (4 * (Real.log x) ^ 2) ≤
        t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
          ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) := by
    intro t ht
    have ht_ge : x₀ ≤ t := ht.1.le
    have ht_pos : 0 < t := lt_of_lt_of_le hx₀_pos ht_ge
    have hLt_lo : (15 : ℝ) < Real.log t :=
      lt_of_lt_of_le hL0_gt15 (Real.log_le_log hx₀_pos ht_ge)
    have hLt_le_Lx : Real.log t ≤ Real.log x := Real.log_le_log ht_pos ht.2
    have hLt_pos : 0 < Real.log t := by linarith
    have hsub_le : (Real.log t - 1) * (t - θ t) ≤ (0.15 : ℝ) * t := by
      by_cases ht19 : t ≤ (10 : ℝ) ^ (19 : ℕ)
      · have hpsi : t - ψ t ≤ (0.94 : ℝ) * Real.sqrt t :=
          (le_abs_self _).trans (hB15 t (by norm_num [x₀] at ht_ge; linarith) ht19)
        have hdiff : ψ t - θ t ≤ 2 * Real.sqrt t := psi_sub_theta_le_two_sqrt ht_ge
        have hth : t - θ t ≤ 3 * Real.sqrt t := by
          have := Real.sqrt_nonneg t
          linarith
        have hL_le_sqrt : Real.log t ≤ (0.05 : ℝ) * Real.sqrt t := by
          have h1 : Real.log t ≤ t ^ ((1 : ℝ) / 5) := log_le_rpow_fifth ht_ge
          have hx30 : (20 : ℝ) ≤ t ^ ((3 : ℝ) / 10) := by
            have hpow : (20 : ℝ) ^ 10 ≤ t ^ 3 := by
              calc (20 : ℝ) ^ 10 ≤ ((2 : ℝ) ^ 22) ^ 3 := by norm_num
                _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht_ge 3
            have := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le] at this
            norm_num at this
            exact this
          have hsplit : t ^ ((1 : ℝ) / 5) * t ^ ((3 : ℝ) / 10) = Real.sqrt t := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]; norm_num
          have h2 : t ^ ((1 : ℝ) / 5) ≤ (0.05 : ℝ) * Real.sqrt t := by
            calc t ^ ((1 : ℝ) / 5)
                = (0.05 : ℝ) * (t ^ ((1 : ℝ) / 5) * 20) := by ring
              _ ≤ (0.05 : ℝ) * (t ^ ((1 : ℝ) / 5) * t ^ ((3 : ℝ) / 10)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hx30 (by positivity)) (by norm_num)
              _ = (0.05 : ℝ) * Real.sqrt t := by rw [hsplit]
          linarith
        calc (Real.log t - 1) * (t - θ t)
            ≤ Real.log t * (3 * Real.sqrt t) :=
              mul_le_mul (by linarith) hth
                (by have := hB17 t (by norm_num [x₀] at ht_ge; linarith) ht19
                    have := Real.sqrt_nonneg t; linarith) hLt_pos.le
          _ ≤ (0.05 * Real.sqrt t) * (3 * Real.sqrt t) :=
              mul_le_mul_of_nonneg_right hL_le_sqrt (by positivity)
          _ = (0.15 : ℝ) * t := by rw [show 0.05 * Real.sqrt t * (3 * Real.sqrt t) =
              0.15 * (Real.sqrt t * Real.sqrt t) by ring, Real.mul_self_sqrt ht_pos.le]
      · have ht19' : (10 : ℝ) ^ (19 : ℕ) ≤ t := (not_le.mp ht19).le
        by_cases ht25 : t ≤ Real.exp 25000
        · have hLt_le : Real.log t ≤ 25000 := by
            have := Real.log_le_log ht_pos ht25
            rwa [Real.log_exp] at this
          have hpsi : t - ψ t ≤ (1.93378e-8 : ℝ) * t := by
            have h := (abs_le.mp (hT8 t (exp_40_le_ten_pow_19.trans ht19') ht25)).1
            linarith
          have hdiff1 : ψ t - θ t ≤ 2 * Real.sqrt t * Real.log t :=
            Chebyshev.psi_sub_theta_le (by norm_num [x₀] at ht_ge; linarith)
          have hratio := two_mul_log_div_sqrt_le_2e7 ht19'
          have hdiff2 : ψ t - θ t ≤ (2e-7 : ℝ) * t := by
            have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
            have h1 : 2 * Real.log t ≤ (2e-7 : ℝ) * Real.sqrt t :=
              (div_le_iff₀ hsq_pos).mp hratio
            calc ψ t - θ t ≤ 2 * Real.sqrt t * Real.log t := hdiff1
              _ = Real.sqrt t * (2 * Real.log t) := by ring
              _ ≤ Real.sqrt t * ((2e-7 : ℝ) * Real.sqrt t) :=
                  mul_le_mul_of_nonneg_left h1 hsq_pos.le
              _ = (2e-7 : ℝ) * t := by rw [show Real.sqrt t * (2e-7 * Real.sqrt t) =
                  2e-7 * (Real.sqrt t * Real.sqrt t) by ring, Real.mul_self_sqrt ht_pos.le]
          have hth : t - θ t ≤ (3e-7 : ℝ) * t := by linarith
          calc (Real.log t - 1) * (t - θ t)
              ≤ 25000 * ((3e-7 : ℝ) * t) := by
                by_cases hneg : 0 ≤ t - θ t
                · exact mul_le_mul (by linarith) hth hneg (by norm_num)
                · have h1 : (Real.log t - 1) * (t - θ t) ≤ 0 :=
                    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
                  linarith
            _ ≤ (0.15 : ℝ) * t := by linarith
        · have ht25' : Real.exp 25000 ≤ t := (not_le.mp ht25).le
          have hf := fks2_mul_log_le_inv16 ht25'
          have hth_div : (t - θ t) / t ≤
              (121.0961 : ℝ) * (Real.log t / 5.5666305) ^ ((3 : ℝ) / 2) *
                Real.exp (-2 * (Real.log t / 5.5666305) ^ ((1 : ℝ) / 2)) := by
            have h1 := hFKS2 t (by norm_num [x₀] at ht_ge; linarith)
            have h2 : (t - θ t) / t ≤ |θ t - t| / t :=
              div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) ht_pos.le
            exact h2.trans h1
          have hmul : Real.log t * (t - θ t) ≤ (1 / 16 : ℝ) * t := by
            have h1 : Real.log t * ((t - θ t) / t) ≤ (1 : ℝ) / 16 :=
              (mul_le_mul_of_nonneg_left hth_div hLt_pos.le).trans hf
            have h2 : Real.log t * (t - θ t) / t ≤ (1 : ℝ) / 16 := by
              rwa [mul_div_assoc]
            exact (div_le_iff₀ ht_pos).mp h2
          by_cases hneg : 0 ≤ t - θ t
          · calc (Real.log t - 1) * (t - θ t)
                ≤ Real.log t * (t - θ t) := by nlinarith
              _ ≤ (1 / 16 : ℝ) * t := hmul
              _ ≤ (0.15 : ℝ) * t := by linarith
          · have h1 : (Real.log t - 1) * (t - θ t) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
            linarith
    have hcoeff : (1 : ℝ) / 4 ≤ (1 : ℝ) / 2 - 1 / Real.log t - 0.15 := by
      have : 1 / Real.log t ≤ 1 / 15 := one_div_le_one_div_of_le (by norm_num) hLt_lo.le
      linarith
    have hstep1 : t / (4 * (Real.log t) ^ 2) ≤
        t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
          ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) := by
      have hdiv_le : ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) ≤
          ((0.15 : ℝ) * t) / (Real.log t) ^ 2 := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hsub_le (sq_nonneg _)
      have h1 : t / (4 * (Real.log t) ^ 2) = (1 / 4 : ℝ) * (t / (Real.log t) ^ 2) := by ring
      have h2 : ((0.15 : ℝ) * t) / (Real.log t) ^ 2 = (0.15 : ℝ) * (t / (Real.log t) ^ 2) := by ring
      rw [h1]
      have hfac_nn : 0 ≤ t / (Real.log t) ^ 2 := div_nonneg ht_pos.le (sq_nonneg _)
      nlinarith
    have hstep2 : t / (4 * (Real.log x) ^ 2) ≤ t / (4 * (Real.log t) ^ 2) := by
      refine div_le_div_of_nonneg_left ht_pos.le (by positivity) ?_
      have : (Real.log t) ^ 2 ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ hLt_pos.le hLt_le_Lx 2
      linarith
    exact hstep2.trans hstep1
  -- Integrate the lower bound on Ioc x₀ x
  have hint_lhs : IntegrableOn (fun t : ℝ => t / (4 * (Real.log x) ^ 2)) (Set.Ioc x₀ x) :=
    ((continuous_id.div_const (4 * (Real.log x) ^ 2)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_rhs : IntegrableOn
      (fun t => t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
        ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t)) (Set.Ioc x₀ x) := by
    have h1 : IntegrableOn (fun t => ((Real.log t - 1) / (Real.log t) ^ 2) * θ t)
        (Set.Ioc x₀ x) := integrableOn_fderiv_mul_theta hx₀_3
    have hcont : ContinuousOn
        (fun t => t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
          ((Real.log t - 1) / (Real.log t) ^ 2) * t) (Set.Icc x₀ x) := by
      have hL := continuousOn_log_Icc (x := x) (show 1 < x₀ by linarith)
      have hLne : ∀ t ∈ Set.Icc x₀ x, Real.log t ≠ 0 :=
        fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
      refine ContinuousOn.sub ?_ ?_
      · exact (continuousOn_id.div (hL.pow 2) fun t ht => pow_ne_zero 2 (hLne t ht)).mul
          (continuousOn_const.sub (continuousOn_const.div hL hLne))
      · exact (continuousOn_fderiv_Icc (x := x) (show 1 < x₀ by linarith)).mul continuousOn_id
    have h2 : IntegrableOn
        (fun t => t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
          ((Real.log t - 1) / (Real.log t) ^ 2) * t) (Set.Ioc x₀ x) :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    refine (h2.add h1).congr_fun ?_ measurableSet_Ioc
    intro t _; simp only [Pi.add_apply]; ring
  have hint_bound : (x ^ 2 - x₀ ^ 2) / (8 * (Real.log x) ^ 2) ≤
      ∫ t in Set.Ioc x₀ x,
        (t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
          ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t)) := by
    have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hint_lb
    have hval : ∫ t in Set.Ioc x₀ x, t / (4 * (Real.log x) ^ 2) =
        (x ^ 2 - x₀ ^ 2) / (8 * (Real.log x) ^ 2) := by
      rw [← intervalIntegral.integral_of_le hx]
      have hderiv : ∀ t ∈ Set.uIcc x₀ x,
          HasDerivAt (fun s : ℝ => s ^ 2 / (8 * (Real.log x) ^ 2))
            (t / (4 * (Real.log x) ^ 2)) t := by
        intro t _
        have h := (hasDerivAt_pow 2 t).div_const (8 * (Real.log x) ^ 2)
        convert h using 1
        ring
      have hcont : Continuous (fun t : ℝ => t / (4 * (Real.log x) ^ 2)) :=
        continuous_id.div_const _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable x₀ x)]
      ring
    linarith
  -- Negate the integral in hmaster
  have hint_neg :
      ∫ t in Set.Ioc x₀ x,
        (((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) -
          t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t)) =
      -(∫ t in Set.Ioc x₀ x,
        (t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
          ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t))) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    ring
  rw [hint_neg] at hmaster
  -- Bound the base term at x₀ = 2^22
  have hbase : primeSum x₀ - primeSumUpper x₀ - (x₀ / Real.log x₀) * (θ x₀ - x₀) ≤ 0 := by
    have hpsi0 : x₀ - ψ x₀ ≤ (0.94 : ℝ) * Real.sqrt x₀ :=
      (le_abs_self _).trans (hB15 x₀ (by norm_num [x₀]) hx₀_le_1e19)
    have hdiff0 : ψ x₀ - θ x₀ ≤ 2 * Real.sqrt x₀ := psi_sub_theta_le_two_sqrt le_rfl
    have hsq0 : Real.sqrt x₀ = (2048 : ℝ) := by
      have : x₀ = (2048 : ℝ) ^ 2 := by norm_num [x₀]
      rw [this, Real.sqrt_sq (by norm_num)]
    have hth0 : -(θ x₀ - x₀) ≤ (6021.12 : ℝ) := by
      rw [hsq0] at hpsi0 hdiff0
      calc -(θ x₀ - x₀) = (x₀ - ψ x₀) + (ψ x₀ - θ x₀) := by ring
        _ ≤ (0.94 : ℝ) * 2048 + 2 * 2048 := add_le_add hpsi0 hdiff0
        _ = (6021.12 : ℝ) := by norm_num
    have hjump0 : -(x₀ / Real.log x₀) * (θ x₀ - x₀) ≤ (1656109490 : ℝ) := by
      calc -(x₀ / Real.log x₀) * (θ x₀ - x₀)
          = (x₀ / Real.log x₀) * (-(θ x₀ - x₀)) := by ring
        _ ≤ (x₀ / Real.log x₀) * (6021.12 : ℝ) :=
            mul_le_mul_of_nonneg_left hth0 (div_nonneg hx₀_pos.le hL0_pos.le)
        _ ≤ ((4194304 : ℝ) / (15.2492379666 : ℝ)) * (6021.12 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            have hx0_eq : x₀ = (4194304 : ℝ) := by norm_num [x₀]
            have hL0_le' : (15.2492379666 : ℝ) ≤ Real.log x₀ := hL0_lo.le
            rw [hx0_eq] at hL0_le' ⊢
            exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4194304)
              (by norm_num : (0 : ℝ) < 15.2492379666) hL0_le'
        _ ≤ (1656109490 : ℝ) := by norm_num
    have hS0 : primeSum x₀ ≤ (612219909155 : ℝ) := by
      rw [show x₀ = (2 : ℝ) ^ 22 from rfl, primeSum_two_pow_22_eq]; exact hcert
    have hU0 : (614648079075 : ℝ) < primeSumUpper x₀ := primeSumUpper_two_pow_22_gt
    have hj : -((x₀ / Real.log x₀) * (θ x₀ - x₀)) ≤ (1656109490 : ℝ) := by
      rwa [← neg_mul]
    calc primeSum x₀ - primeSumUpper x₀ - (x₀ / Real.log x₀) * (θ x₀ - x₀)
        = primeSum x₀ + -((x₀ / Real.log x₀) * (θ x₀ - x₀)) - primeSumUpper x₀ := by ring
      _ ≤ ((612219909155 : ℝ) + (1656109490 : ℝ)) - (614648079075 : ℝ) :=
          sub_le_sub (add_le_add hS0 hj) hU0.le
      _ ≤ 0 := by norm_num
  -- Bound the upper endpoint term (x / log x) * (θ x - x) ≤ (x^2 - x₀^2) / (8 * (log x)^2)
  have hupper : (x / Real.log x) * (θ x - x) ≤ (x ^ 2 - x₀ ^ 2) / (8 * (Real.log x) ^ 2) := by
    have hLx_pos : 0 < Real.log x := lt_of_lt_of_le hL0_pos (Real.log_le_log hx₀_pos hx)
    by_cases hx19 : x ≤ (10 : ℝ) ^ (19 : ℕ)
    · have hlt := hB17 x (by norm_num [x₀] at hx; linarith) hx19
      have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have hlhs : (x / Real.log x) * (θ x - x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hx_pos.le hLx_pos.le) (by linarith)
      have hrhs : 0 ≤ (x ^ 2 - x₀ ^ 2) / (8 * (Real.log x) ^ 2) :=
        div_nonneg (by nlinarith) (by positivity)
      exact hlhs.trans hrhs
    · have hx19' : (10 : ℝ) ^ (19 : ℕ) ≤ x := (not_le.mp hx19).le
      have hxsq_half : x ^ 2 / (16 * (Real.log x) ^ 2) ≤
          (x ^ 2 - x₀ ^ 2) / (8 * (Real.log x) ^ 2) := by
        have h2 : 2 * x₀ ≤ x := by norm_num [x₀] at hx19' ⊢; linarith
        have hnum : x ^ 2 / 2 ≤ x ^ 2 - x₀ ^ 2 := by nlinarith
        calc x ^ 2 / (16 * (Real.log x) ^ 2)
            = (x ^ 2 / 2) / (8 * (Real.log x) ^ 2) := by ring
          _ ≤ (x ^ 2 - x₀ ^ 2) / (8 * (Real.log x) ^ 2) :=
              div_le_div_of_nonneg_right hnum (by positivity)
      have hmul_le : Real.log x * (θ x - x) ≤ (1 : ℝ) / 16 * x := by
        by_cases hx25 : x ≤ Real.exp 25000
        · have hLx_le : Real.log x ≤ 25000 := by
            have := Real.log_le_log hx_pos hx25; rwa [Real.log_exp] at this
          have hpsi : ψ x - x ≤ (1.93378e-8 : ℝ) * x :=
            (le_abs_self _).trans (hT8 x (exp_40_le_ten_pow_19.trans hx19') hx25)
          have hth : θ x - x ≤ (1.93378e-8 : ℝ) * x :=
            (sub_le_sub_right (Chebyshev.theta_le_psi x) x).trans hpsi
          calc Real.log x * (θ x - x)
              ≤ 25000 * ((1.93378e-8 : ℝ) * x) := by
                by_cases hnn : 0 ≤ θ x - x
                · exact mul_le_mul hLx_le hth hnn (by norm_num)
                · have : Real.log x * (θ x - x) ≤ 0 :=
                    mul_nonpos_of_nonneg_of_nonpos hLx_pos.le (by linarith)
                  linarith
            _ ≤ (1 : ℝ) / 16 * x := by linarith
        · have hx25' : Real.exp 25000 ≤ x := (not_le.mp hx25).le
          have hf := fks2_mul_log_le_inv16 hx25'
          have h1 := hFKS2 x (by norm_num [x₀] at hx; linarith)
          have h2 : (θ x - x) / x ≤ |θ x - x| / x :=
            div_le_div_of_nonneg_right (le_abs_self _) hx_pos.le
          have h3 : Real.log x * ((θ x - x) / x) ≤ (1 : ℝ) / 16 :=
            (mul_le_mul_of_nonneg_left (h2.trans h1) hLx_pos.le).trans hf
          rw [← mul_div_assoc] at h3
          exact (div_le_iff₀ hx_pos).mp h3
      have hdiv : (x / Real.log x) * (θ x - x) ≤ x ^ 2 / (16 * (Real.log x) ^ 2) := by
        have h1 : Real.log x * (θ x - x) * x ≤ (1 / 16 : ℝ) * x ^ 2 := by
          have := mul_le_mul_of_nonneg_right hmul_le hx_pos.le
          linarith
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hLx_pos (by positivity)]
        nlinarith
      exact hdiv.trans hxsq_half
  linarith

/-- **General asymmetric `k = 2` Stieltjes transfer** (generalizing `StieltjesPrimeSum.primeSum_transfer_of_dusart`):
if `x - c₋ * x / (log x)^2 ≤ θ(x) ≤ x + c₊ * x / (log x)^2` for all `x ≥ x₁`,
with `0 ≤ c₊`, `0 ≤ c₋`, and `0 ≤ 0.5 * L^2 - (1 + 2 c₊ + c₋) * L + (3 c₊ + c₋)` for `L ≥ log x₀`,
then `S(x) ≤ S(x₀) + (c₊ + c₋) * x₀^2 / (log x₀)^3 + U(x) - U(x₀)` for all `x ≥ x₀`. -/
theorem primeSum_transfer_asymmetric_k2 {cPos cNeg x₁ x₀ x : ℝ}
    (_hcPos : 0 ≤ cPos) (_hcNeg : 0 ≤ cNeg)
    (hx₀ : 3 ≤ x₀) (hx₁ : x₁ ≤ x₀) (hle : x₀ ≤ x)
    (hlo : ∀ t : ℝ, x₁ ≤ t → t ≤ x → t - cNeg * t / (Real.log t) ^ 2 ≤ θ t)
    (hhi : ∀ t : ℝ, x₁ ≤ t → t ≤ x → θ t ≤ t + cPos * t / (Real.log t) ^ 2)
    (hquad : ∀ t : ℝ, x₀ ≤ t →
      0 ≤ (0.5 : ℝ) * (Real.log t) ^ 2 - (1 + 2 * cPos + cNeg) * Real.log t +
        (3 * cPos + cNeg)) :
    primeSum x ≤
      primeSum x₀ + (cPos + cNeg) * x₀ ^ 2 / (Real.log x₀) ^ 3 +
        primeSumUpper x - primeSumUpper x₀ := by
  have hmaster := primeSum_sub_upper_master hx₀ hle
  have hx₀_pos : 0 < x₀ := by linarith
  have hx_pos : 0 < x := by linarith
  have hL0_pos : 0 < Real.log x₀ := Real.log_pos (by linarith)
  have hLx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  -- Compare against the exact FTC derivative of cPos * t^2 / (log t)^3
  set φ : ℝ → ℝ := fun s => cPos * s ^ 2 / (Real.log s) ^ 3
  set φ' : ℝ → ℝ := fun t => 2 * cPos * t / (Real.log t) ^ 3 - 3 * cPos * t / (Real.log t) ^ 4
  have hφ_deriv : ∀ t ∈ Set.uIcc x₀ x, HasDerivAt φ (φ' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hL_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hnum : HasDerivAt (fun s : ℝ => cPos * s ^ 2) (cPos * (2 * t)) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact hsq.const_mul cPos
    have hden : HasDerivAt (fun s : ℝ => (Real.log s) ^ 3) (3 * (Real.log t) ^ 2 * t⁻¹) t := by
      convert (Real.hasDerivAt_log ht_pos.ne').pow 3 using 1
    convert hnum.div hden (pow_ne_zero 3 hL_ne) using 1
    dsimp only [φ']
    field_simp [ht_pos.ne', hL_ne]
  have hφ'_cont : ContinuousOn φ' (Set.Icc x₀ x) := by
    have hL := continuousOn_log_Icc (x := x) (show 1 < x₀ by linarith)
    have hLne : ∀ t ∈ Set.Icc x₀ x, Real.log t ≠ 0 :=
      fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
    exact ((continuousOn_const.mul continuousOn_id).div (hL.pow 3)
      fun t ht => pow_ne_zero 3 (hLne t ht)).sub
      ((continuousOn_const.mul continuousOn_id).div (hL.pow 4)
        fun t ht => pow_ne_zero 4 (hLne t ht))
  have hftc : ∫ t in Set.Ioc x₀ x, φ' t = φ x - φ x₀ := by
    rw [← intervalIntegral.integral_of_le hle]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
      (hφ'_cont.intervalIntegrable_of_Icc hle)
  have hint_main : IntegrableOn
      (fun t => ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) -
        t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t)) (Set.Ioc x₀ x) := by
    have h1 := integrableOn_fderiv_mul_theta (x := x) hx₀
    have hcont : ContinuousOn
        (fun t => ((Real.log t - 1) / (Real.log t) ^ 2) * t -
          t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t)) (Set.Icc x₀ x) := by
      have hL := continuousOn_log_Icc (x := x) (show 1 < x₀ by linarith)
      have hLne : ∀ t ∈ Set.Icc x₀ x, Real.log t ≠ 0 :=
        fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
      exact ((continuousOn_fderiv_Icc (x := x) (show 1 < x₀ by linarith)).mul continuousOn_id).sub
        ((continuousOn_id.div (hL.pow 2) fun t ht => pow_ne_zero 2 (hLne t ht)).mul
          (continuousOn_const.sub (continuousOn_const.div hL hLne)))
    have h2 : IntegrableOn
        (fun t => ((Real.log t - 1) / (Real.log t) ^ 2) * t -
          t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t)) (Set.Ioc x₀ x) :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    refine (h2.sub h1).congr_fun ?_ measurableSet_Ioc
    intro t _; simp only [Pi.sub_apply]; ring
  have hint_negφ' : IntegrableOn (fun t => -φ' t) (Set.Ioc x₀ x) :=
    ((hφ'_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).neg
  have hint_le : ∫ t in Set.Ioc x₀ x,
      (((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) -
        t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t)) ≤
      ∫ t in Set.Ioc x₀ x, (-φ' t) := by
    refine MeasureTheory.setIntegral_mono_on hint_main hint_negφ' measurableSet_Ioc ?_
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hLt_gt1 : 1 < Real.log t := by
      have h3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
      exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) (by linarith [ht.1]))
    have hLne : Real.log t ≠ 0 := by linarith
    have hth : t - θ t ≤ cNeg * t / (Real.log t) ^ 2 := by
      have := hlo t (by linarith [ht.1]) ht.2
      linarith
    have hfp : 0 ≤ (Real.log t - 1) / (Real.log t) ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hth hfp
    have hdiff : -φ' t - (((Real.log t - 1) / (Real.log t) ^ 2) * (cNeg * t / (Real.log t) ^ 2) -
        t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t)) =
      (t / (Real.log t) ^ 4) *
        ((0.5 : ℝ) * (Real.log t) ^ 2 - (1 + 2 * cPos + cNeg) * Real.log t +
          (3 * cPos + cNeg)) := by
      dsimp only [φ']
      field_simp [hLne]
      ring
    have hnn : 0 ≤ (t / (Real.log t) ^ 4) *
        ((0.5 : ℝ) * (Real.log t) ^ 2 - (1 + 2 * cPos + cNeg) * Real.log t +
          (3 * cPos + cNeg)) :=
      mul_nonneg (div_nonneg ht_pos.le (by positivity)) (hquad t ht.1.le)
    linarith
  rw [MeasureTheory.integral_neg, hftc] at hint_le
  have hx_end : (x / Real.log x) * (θ x - x) ≤ φ x := by
    have h1 := hhi x (by linarith) le_rfl
    calc (x / Real.log x) * (θ x - x)
        ≤ (x / Real.log x) * (cPos * x / (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hx_pos.le hLx_pos.le)
      _ = φ x := by dsimp only [φ]; field_simp [hLx_pos.ne']
  have hx0_end : -(x₀ / Real.log x₀) * (θ x₀ - x₀) ≤
      -φ x₀ + (cPos + cNeg) * x₀ ^ 2 / (Real.log x₀) ^ 3 := by
    have h1 := hlo x₀ hx₁ hle
    have h2 := mul_le_mul_of_nonneg_left (show x₀ - θ x₀ ≤ cNeg * x₀ / (Real.log x₀) ^ 2 by linarith)
      (div_nonneg hx₀_pos.le hL0_pos.le)
    have heq : (x₀ / Real.log x₀) * (cNeg * x₀ / (Real.log x₀) ^ 2) =
        -φ x₀ + (cPos + cNeg) * x₀ ^ 2 / (Real.log x₀) ^ 3 := by
      dsimp only [φ]; field_simp [hL0_pos.ne']; ring
    linarith
  linarith

/-- **BKLNW Table 15 (`M₂ = 0.32309` for `x > 10^6`) + Büthe `(1.7)` (`θ(x) < x` on `[1, 10^19]`)**:
passes even against the loose certified bound `S(2^22) ≤ 612,219,909,155` (boundary jump
`1,602,872,212.22 < 2,428,170,146.42`, slack `+825.3M`). -/
theorem primeSum_le_upper_of_bklnw_table15_buthe
    (hcert : PrimeSumCert2Pow22)
    (hB17 : ButheTheorem2_1_7)
    (hT15 : BKLNWTable15M2_1e6)
    {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    primeSum x ≤ primeSumUpper x := by
  set x₀ : ℝ := (2 : ℝ) ^ 22
  have htrans := primeSum_transfer_asymmetric_k2
    (cPos := 0.32309) (cNeg := 0.32309) (x₁ := (10 : ℝ) ^ (6 : ℕ) + 1)
    (x₀ := x₀) (x := x)
  -- Actually we apply the sharper split with cPos = 0 on [2^22, 10^19] and cPos = 0.32309 above 10^19!
  clear htrans
  have hx₀_pos : 0 < x₀ := by norm_num [x₀]
  have hL0_lo : (15.2492379666 : ℝ) < Real.log x₀ := log_two_pow_22_bounds_d9.1
  have hL0_gt15 : (15 : ℝ) < Real.log x₀ := lt_trans (by norm_num) hL0_lo
  have hL0_pos : 0 < Real.log x₀ := lt_trans (by norm_num) hL0_gt15
  have hx₀_le_1e19 : x₀ ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num [x₀]
  have hS0 : primeSum x₀ ≤ (612219909155 : ℝ) := by
    rw [show x₀ = (2 : ℝ) ^ 22 from rfl, primeSum_two_pow_22_eq]; exact hcert
  have hU0 : (614648079075 : ℝ) < primeSumUpper x₀ := primeSumUpper_two_pow_22_gt
  have hjump0 : (0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3 < (1602872215 : ℝ) := by
    have hpow : (15.2492379666 : ℝ) ^ 3 ≤ (Real.log x₀) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hL0_lo.le 3
    calc (0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3
        ≤ (0.32309 : ℝ) * (17592186044416 : ℝ) / (15.2492379666 : ℝ) ^ 3 := by
          rw [show x₀ ^ 2 = (17592186044416 : ℝ) by norm_num [x₀]]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ < (1602872215 : ℝ) := by norm_num
  have hbase_le : primeSum x₀ + (0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3 ≤ primeSumUpper x₀ := by
    calc primeSum x₀ + (0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3
        ≤ (612219909155 : ℝ) + (1602872215 : ℝ) := add_le_add hS0 hjump0.le
      _ ≤ (614648079075 : ℝ) := by norm_num
      _ ≤ primeSumUpper x₀ := hU0.le
  by_cases hx19 : x ≤ (10 : ℝ) ^ (19 : ℕ)
  · have ht := primeSum_transfer_asymmetric_k2 (cPos := 0) (cNeg := 0.32309)
      (x₁ := x₀) (x₀ := x₀) (x := x)
      (by norm_num) (by norm_num) (by norm_num [x₀]) le_rfl hx
      (fun t ht _ => by
        have := (abs_le.mp (hT15 t (by norm_num [x₀] at ht ⊢; linarith))).1
        linarith)
      (fun t ht htx => by
        have := hB17 t (by norm_num [x₀] at ht; linarith) (htx.trans hx19)
        have := Real.sqrt_nonneg t; simp; linarith)
      (fun t ht => by
        have hLt : (15 : ℝ) < Real.log t :=
          lt_of_lt_of_le hL0_gt15 (Real.log_le_log hx₀_pos ht)
        nlinarith)
    have hsimp : ((0 : ℝ) + 0.32309) * x₀ ^ 2 / (Real.log x₀) ^ 3 =
        (0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3 := by ring
    linarith
  · -- x > 10^19: apply master directly with θ(x₀) < x₀ and |θ(t) - t| ≤ 0.32309 t / (log t)^2
    have hmaster := primeSum_sub_upper_master (x₀ := x₀) (x := x) (by norm_num [x₀]) hx
    have hth0 : x₀ - θ x₀ ≤ (0.32309 : ℝ) * x₀ / (Real.log x₀) ^ 2 := by
      have := (abs_le.mp (hT15 x₀ (by norm_num [x₀]))).1; linarith
    have hx0_end : -(x₀ / Real.log x₀) * (θ x₀ - x₀) ≤ (0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hth0 (div_nonneg hx₀_pos.le hL0_pos.le)
      have heq : (x₀ / Real.log x₀) * ((0.32309 : ℝ) * x₀ / (Real.log x₀) ^ 2) =
          (0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3 := by field_simp [hL0_pos.ne']
      linarith
    have hLx_pos : 0 < Real.log x := lt_of_lt_of_le hL0_pos (Real.log_le_log hx₀_pos hx)
    have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx
    have hthx : θ x - x ≤ (0.32309 : ℝ) * x / (Real.log x) ^ 2 := by
      have := (abs_le.mp (hT15 x (by norm_num [x₀] at hx; linarith))).2; linarith
    have hx_end : (x / Real.log x) * (θ x - x) ≤ (0.32309 : ℝ) * x ^ 2 / (Real.log x) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hthx (div_nonneg hx_pos.le hLx_pos.le)
      have heq : (x / Real.log x) * ((0.32309 : ℝ) * x / (Real.log x) ^ 2) =
          (0.32309 : ℝ) * x ^ 2 / (Real.log x) ^ 3 := by field_simp [hLx_pos.ne']
      linarith
    have hx_end_le : (0.32309 : ℝ) * x ^ 2 / (Real.log x) ^ 3 ≤
        (x ^ 2 - x₀ ^ 2) / (8 * (Real.log x) ^ 2) := by
      have hLx_ge : (15 : ℝ) < Real.log x :=
        lt_of_lt_of_le hL0_gt15 (Real.log_le_log hx₀_pos hx)
      have hx19' : (10 : ℝ) ^ (19 : ℕ) < x := not_le.mp hx19
      have h2x0 : 2 * x₀ ≤ x := by norm_num [x₀] at hx19' ⊢; linarith
      have hsq_lb : x ^ 2 / 2 ≤ x ^ 2 - x₀ ^ 2 := by nlinarith
      have hc : (0.32309 : ℝ) / Real.log x ≤ (1 : ℝ) / 16 := by
        rw [div_le_iff₀ hLx_pos]; linarith
      calc (0.32309 : ℝ) * x ^ 2 / (Real.log x) ^ 3
          = ((0.32309 : ℝ) / Real.log x) * (x ^ 2 / (Real.log x) ^ 2) := by field_simp [hLx_pos.ne']
        _ ≤ ((1 : ℝ) / 16) * (x ^ 2 / (Real.log x) ^ 2) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (x ^ 2 / 2) / (8 * (Real.log x) ^ 2) := by ring
        _ ≤ (x ^ 2 - x₀ ^ 2) / (8 * (Real.log x) ^ 2) :=
            div_le_div_of_nonneg_right hsq_lb (by positivity)
    have hint_lb : ∀ t ∈ Set.Ioc x₀ x,
        t / (4 * (Real.log x) ^ 2) ≤
          t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
            ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx₀_pos ht.1.le
      have hLt_lo : (15 : ℝ) < Real.log t :=
        lt_of_lt_of_le hL0_gt15 (Real.log_le_log hx₀_pos ht.1.le)
      have hLt_le : Real.log t ≤ Real.log x := Real.log_le_log ht_pos ht.2
      have hLt_pos : 0 < Real.log t := by linarith
      have ht_lo : t - θ t ≤ (0.32309 : ℝ) * t / (Real.log t) ^ 2 := by
        have := (abs_le.mp (hT15 t (by norm_num [x₀] at ht; linarith [ht.1]))).1; linarith
      have hfp : 0 ≤ (Real.log t - 1) / (Real.log t) ^ 2 :=
        div_nonneg (by linarith) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left ht_lo hfp
      have hq : 0 ≤ (0.25 : ℝ) * (Real.log t) ^ 2 - (1 + 0.32309) * Real.log t + 0.32309 := by
        nlinarith
      have hdiff : t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
          ((Real.log t - 1) / (Real.log t) ^ 2) * ((0.32309 : ℝ) * t / (Real.log t) ^ 2) -
          t / (4 * (Real.log t) ^ 2) =
        (t / (Real.log t) ^ 4) *
          ((0.25 : ℝ) * (Real.log t) ^ 2 - (1 + 0.32309) * Real.log t + 0.32309) := by
        field_simp [hLt_pos.ne']; ring
      have h1 : t / (4 * (Real.log t) ^ 2) ≤
          t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
            ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) := by
        have hnn : 0 ≤ (t / (Real.log t) ^ 4) *
            ((0.25 : ℝ) * (Real.log t) ^ 2 - (1 + 0.32309) * Real.log t + 0.32309) :=
          mul_nonneg (div_nonneg ht_pos.le (by positivity)) hq
        linarith
      have h2 : t / (4 * (Real.log x) ^ 2) ≤ t / (4 * (Real.log t) ^ 2) :=
        div_le_div_of_nonneg_left ht_pos.le (by positivity)
          (by have := pow_le_pow_left₀ hLt_pos.le hLt_le 2; linarith)
      exact h2.trans h1
    have hint_lhs : IntegrableOn (fun t : ℝ => t / (4 * (Real.log x) ^ 2)) (Set.Ioc x₀ x) :=
      ((continuous_id.div_const (4 * (Real.log x) ^ 2)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hint_rhs : IntegrableOn
        (fun t => t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
          ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t)) (Set.Ioc x₀ x) := by
      have h1 := integrableOn_fderiv_mul_theta (x₀ := x₀) (x := x) (by norm_num [x₀])
      have hcont : ContinuousOn
          (fun t => t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
            ((Real.log t - 1) / (Real.log t) ^ 2) * t) (Set.Icc x₀ x) := by
        have hL := continuousOn_log_Icc (x := x) (show 1 < x₀ by norm_num [x₀])
        have hLne : ∀ t ∈ Set.Icc x₀ x, Real.log t ≠ 0 :=
          fun t ht => (Real.log_pos (by norm_num [x₀] at ht; linarith [ht.1])).ne'
        exact ((continuousOn_id.div (hL.pow 2) fun t ht => pow_ne_zero 2 (hLne t ht)).mul
          (continuousOn_const.sub (continuousOn_const.div hL hLne))).sub
          ((continuousOn_fderiv_Icc (x := x) (show 1 < x₀ by norm_num [x₀])).mul continuousOn_id)
      have h2 : IntegrableOn
          (fun t => t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
            ((Real.log t - 1) / (Real.log t) ^ 2) * t) (Set.Ioc x₀ x) :=
        (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      refine (h2.add h1).congr_fun ?_ measurableSet_Ioc
      intro t _; simp only [Pi.add_apply]; ring
    have hint_bound : (x ^ 2 - x₀ ^ 2) / (8 * (Real.log x) ^ 2) ≤
        ∫ t in Set.Ioc x₀ x,
          (t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
            ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t)) := by
      have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hint_lb
      have hval : ∫ t in Set.Ioc x₀ x, t / (4 * (Real.log x) ^ 2) =
          (x ^ 2 - x₀ ^ 2) / (8 * (Real.log x) ^ 2) := by
        rw [← intervalIntegral.integral_of_le hx]
        have hderiv : ∀ t ∈ Set.uIcc x₀ x,
            HasDerivAt (fun s : ℝ => s ^ 2 / (8 * (Real.log x) ^ 2))
              (t / (4 * (Real.log x) ^ 2)) t := fun t _ => by
          convert (hasDerivAt_pow 2 t).div_const (8 * (Real.log x) ^ 2) using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_id.div_const _).intervalIntegrable x₀ x)]
        ring
      linarith
    have hint_neg :
        ∫ t in Set.Ioc x₀ x,
          (((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t) -
            t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t)) =
        -(∫ t in Set.Ioc x₀ x,
          (t / (Real.log t) ^ 2 * ((1 : ℝ) / 2 - 1 / Real.log t) -
            ((Real.log t - 1) / (Real.log t) ^ 2) * (t - θ t))) := by
      rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_; ring
    rw [hint_neg] at hmaster
    linarith

/-- **Single-hypothesis BKLNW Table 15 (`M₂ = 0.32309` for `x > 10^6`) using the exact sum
`S(2^22) = 596,946,687,124`** (no Büthe hypothesis needed; jump `3.206B < 17.701B`). -/
theorem primeSum_le_upper_of_bklnw_table15_exact
    (hexact : PrimeSumExact2Pow22)
    (hT15 : BKLNWTable15M2_1e6)
    {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    primeSum x ≤ primeSumUpper x := by
  set x₀ : ℝ := (2 : ℝ) ^ 22
  have hL0_lo : (15.2492379666 : ℝ) < Real.log x₀ := log_two_pow_22_bounds_d9.1
  have hL0_gt15 : (15 : ℝ) < Real.log x₀ := lt_trans (by norm_num) hL0_lo
  have htrans := primeSum_transfer_asymmetric_k2 (cPos := 0.32309) (cNeg := 0.32309)
    (x₁ := (10 : ℝ) ^ (6 : ℕ) + 1) (x₀ := x₀) (x := x)
    (by norm_num) (by norm_num) (by norm_num [x₀]) (by norm_num [x₀]) hx
    (fun t ht _ => by have := (abs_le.mp (hT15 t (by linarith))).1; linarith)
    (fun t ht _ => by have := (abs_le.mp (hT15 t (by linarith))).2; linarith)
    (fun t ht => by
      have hLt : (15 : ℝ) < Real.log t :=
        lt_of_lt_of_le hL0_gt15 (Real.log_le_log (by norm_num [x₀]) ht)
      nlinarith)
  have hS0 : primeSum x₀ ≤ (596946687124 : ℝ) := by
    rw [show x₀ = (2 : ℝ) ^ 22 from rfl, primeSum_two_pow_22_eq]; exact hexact
  have hU0 : (614648079075 : ℝ) < primeSumUpper x₀ := primeSumUpper_two_pow_22_gt
  have hjump0 : (0.32309 + 0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3 < (3205744430 : ℝ) := by
    have hpow : (15.2492379666 : ℝ) ^ 3 ≤ (Real.log x₀) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hL0_lo.le 3
    calc (0.32309 + 0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3
        ≤ (0.32309 + 0.32309 : ℝ) * (17592186044416 : ℝ) / (15.2492379666 : ℝ) ^ 3 := by
          rw [show x₀ ^ 2 = (17592186044416 : ℝ) by norm_num [x₀]]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ < (3205744430 : ℝ) := by norm_num
  have hbase_le : primeSum x₀ + (0.32309 + 0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3 ≤
      primeSumUpper x₀ := by
    calc primeSum x₀ + (0.32309 + 0.32309 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3
        ≤ (596946687124 : ℝ) + (3205744430 : ℝ) := add_le_add hS0 hjump0.le
      _ ≤ (614648079075 : ℝ) := by norm_num
      _ ≤ primeSumUpper x₀ := hU0.le
  linarith [htrans, hbase_le]

end BklnwPrimeSum
