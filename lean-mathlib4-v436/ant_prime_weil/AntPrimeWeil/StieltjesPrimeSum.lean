import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AntPrimeWeil.PrimeSumEnvelope2Pow22

/-!
# Stieltjes Integration-by-Parts Transfer for `∑_{p ≤ x} p`

This module isolates the ONLY external analytic-number-theory hypothesis needed to establish
`∑_{p ≤ x} p ≤ x^2 / (2 log x) * (1 + 1 / log x)` for all `x ≥ 2^22`:

  `Dusart2018Thm42k2 : ∀ x : ℝ, 3594641 ≤ x → |Chebyshev.theta x - x| ≤ 0.2 * x / (log x)^2`

(Dusart 2018, *Explicit estimates of some functions over primes*, Ramanujan J. 45, Thm. 4.2,
case `k = 2`; NOT Cor. 5.2/5.3 and NOT Dusart 1999).

Using Mathlib's `sum_mul_eq_sub_sub_integral_mul` (Abel summation / Stieltjes IBP) and the
Fundamental Theorem of Calculus, we prove:
1. Exact Stieltjes transfer identity between `primeSum x - primeSum x₀` and `Chebyshev.theta`.
2. Explicit boundary-jump transfer inequality for all `3594641 ≤ x₀ ≤ x`:
   `primeSum x ≤ primeSum x₀ + 0.4 * x₀^2 / (log x₀)^3 + U(x) - U(x₀)`.
3. Unconditional combination with `PrimeSumCert2Pow22` at `x₀ = 2^22`:
   `Dusart2018Thm42k2 → ∀ x ≥ 2^22, primeSum x ≤ primeSumUpper x`.
-/

namespace AntPrimeWeil

open Real Chebyshev MeasureTheory

/-- Minimal published analytic-number-theory hypothesis:
Dusart (2018), Theorem 4.2, case `k = 2` (matches `theta_abs_sub_log2`). -/
def Dusart2018Thm42k2 : Prop :=
  ∀ x : ℝ, 3594641 ≤ x → |θ x - x| ≤ (0.2 : ℝ) * x / (Real.log x) ^ 2

/-- Sum of primes up to `x` as a real number: `S(x) = ∑_{p ≤ ⌊x⌋₊, p prime} p`. -/
noncomputable def primeSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ)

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
  · have hlog_ne : Real.log (k : ℝ) ≠ 0 := by
      apply ne_of_gt
      exact Real.log_pos (by exact_mod_cast hk.one_lt)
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

/-- Exact Stieltjes integration-by-parts identity relating `primeSum x - primeSum x₀` to `θ(t)`
for all `3 ≤ x₀ ≤ x`. -/
theorem primeSum_sub_eq_stieltjes {x₀ x : ℝ} (hx₀ : 3 ≤ x₀) (hle : x₀ ≤ x) :
    primeSum x - primeSum x₀ =
      (x / Real.log x) * θ x - (x₀ / Real.log x₀) * θ x₀ -
        ∫ t in Set.Ioc x₀ x, ((Real.log t - 1) / (Real.log t) ^ 2) * θ t := by
  have hdiff : ∀ t ∈ Set.Icc x₀ x, DifferentiableAt ℝ (fun s : ℝ => s / Real.log s) t :=
    fun t ht => (hasDerivAt_id_div_log (by linarith [ht.1])).differentiableAt
  have hcont_deriv : ContinuousOn (fun t : ℝ => (Real.log t - 1) / (Real.log t) ^ 2)
      (Set.Icc x₀ x) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne')).sub continuousOn_const
    · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne')).pow 2
    · intro t ht
      exact pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
  have hint : IntegrableOn (deriv (fun s : ℝ => s / Real.log s)) (Set.Icc x₀ x) := by
    refine (hcont_deriv.integrableOn_compact isCompact_Icc).congr_fun ?_ measurableSet_Icc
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

private lemma hasDerivAt_primeSumUpper {t : ℝ} (ht : 1 < t) :
    HasDerivAt primeSumUpper
      (t / Real.log t + t / (2 * (Real.log t) ^ 2) - t / (Real.log t) ^ 3) t := by
  have ht_pos : 0 < t := by linarith
  have hL_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
  have h2log : HasDerivAt (fun s : ℝ => 2 * Real.log s) (2 * t⁻¹) t := hlog.const_mul 2
  have hterm1 : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * Real.log s))
      ((2 * t * (2 * Real.log t) - t ^ 2 * (2 * t⁻¹)) / (2 * Real.log t) ^ 2) t :=
    hsq.div h2log (mul_ne_zero (by norm_num) hL_ne)
  have hinv : HasDerivAt (fun s : ℝ => 1 + 1 / Real.log s) (-(t⁻¹ / (Real.log t) ^ 2)) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).div hlog hL_ne
    convert (hasDerivAt_const t (1 : ℝ)).add h1 using 1; ring
  have hprod := hterm1.mul hinv
  have heq : primeSumUpper = fun s : ℝ => s ^ 2 / (2 * Real.log s) * (1 + 1 / Real.log s) := rfl
  rw [heq]
  convert hprod using 1
  field_simp [ht_pos.ne', hL_ne]
  ring

private lemma hasDerivAt_phi {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => s ^ 2 / Real.log s + (0.2 : ℝ) * s ^ 2 / (Real.log s) ^ 3)
      (2 * t / Real.log t - t / (Real.log t) ^ 2 +
        (0.4 : ℝ) * t / (Real.log t) ^ 3 - (0.6 : ℝ) * t / (Real.log t) ^ 4) t := by
  have ht_pos : 0 < t := by linarith
  have hL_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
  have hterm1 := hsq.div hlog hL_ne
  have hlog3 : HasDerivAt (fun s : ℝ => (Real.log s) ^ 3) (3 * (Real.log t) ^ 2 * t⁻¹) t := by
    convert hlog.pow 3 using 1
  have hnum2 : HasDerivAt (fun s : ℝ => (0.2 : ℝ) * s ^ 2) ((0.2 : ℝ) * (2 * t)) t :=
    hsq.const_mul (0.2 : ℝ)
  have hterm2 := hnum2.div hlog3 (pow_ne_zero 3 hL_ne)
  convert hterm1.add hterm2 using 1
  field_simp [ht_pos.ne', hL_ne]
  ring

/-- **Key Stieltjes IBP transfer theorem (exact boundary jump `+ 0.4 * x₀^2 / (log x₀)^3`)**:
under the single hypothesis `Dusart2018Thm42k2`, for every `3594641 ≤ x₀ ≤ x`:
`primeSum x ≤ primeSum x₀ + 0.4 * x₀^2 / (log x₀)^3 + primeSumUpper x - primeSumUpper x₀`. -/
theorem primeSum_transfer_of_dusart (hD : Dusart2018Thm42k2) {x₀ x : ℝ}
    (hx₀ : 3594641 ≤ x₀) (hle : x₀ ≤ x) :
    primeSum x ≤
      primeSum x₀ + boundaryJump x₀ + primeSumUpper x - primeSumUpper x₀ := by
  have hL0_gt : (15 : ℝ) < Real.log x₀ := by
    have hlog2 := Real.log_two_gt_d9
    have hpow : (2 : ℝ) ^ 21 < x₀ := by norm_num; linarith
    have hm : Real.log ((2 : ℝ) ^ 21) < Real.log x₀ := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at hm
    -- Wait: 21 * log 2 = 14.556; use 3 * 2^20 = 3145728 < 3594641!
    have h3 : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
    have h20 : (3 : ℝ) * (2 : ℝ) ^ 20 < x₀ := by norm_num; linarith
    have hm2 : Real.log ((3 : ℝ) * (2 : ℝ) ^ 20) < Real.log x₀ :=
      Real.log_lt_log (by positivity) h20
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hm2
    -- 1.0986122885 + 20 * 0.6931471803 = 14.961555...
    -- Use 27 * 2^17 = 3538944 < 3594641 -> 3*log 3 + 17*log 2 = 15.079338 > 15!
    have h27 : (3 : ℝ) ^ 3 * (2 : ℝ) ^ 17 < x₀ := by norm_num; linarith
    have hm3 : Real.log ((3 : ℝ) ^ 3 * (2 : ℝ) ^ 17) < Real.log x₀ :=
      Real.log_lt_log (by positivity) h27
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hm3
    norm_num at hm3
    linarith
  have hst := primeSum_sub_eq_stieltjes (by linarith) hle
  -- Bound endpoints using Dusart (2018) Thm 4.2 (k = 2)
  have hLx_gt : (15 : ℝ) < Real.log x :=
    lt_of_lt_of_le hL0_gt (Real.log_le_log (by linarith) hle)
  have hx_bound : (x / Real.log x) * θ x ≤
      x ^ 2 / Real.log x + (0.2 : ℝ) * x ^ 2 / (Real.log x) ^ 3 := by
    have hth : θ x ≤ x + (0.2 : ℝ) * x / (Real.log x) ^ 2 := by
      have := (abs_le.mp (hD x (by linarith))).2
      linarith
    have hfac : 0 ≤ x / Real.log x := div_nonneg (by linarith) (by linarith)
    calc (x / Real.log x) * θ x
        ≤ (x / Real.log x) * (x + (0.2 : ℝ) * x / (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left hth hfac
      _ = x ^ 2 / Real.log x + (0.2 : ℝ) * x ^ 2 / (Real.log x) ^ 3 := by
          field_simp [(by linarith : Real.log x ≠ 0)]
  have hx0_bound : -(x₀ / Real.log x₀) * θ x₀ ≤
      -(x₀ ^ 2 / Real.log x₀ + (0.2 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3) +
        boundaryJump x₀ := by
    have hth : x₀ - (0.2 : ℝ) * x₀ / (Real.log x₀) ^ 2 ≤ θ x₀ := by
      have := (abs_le.mp (hD x₀ hx₀)).1
      linarith
    have hfac : 0 ≤ x₀ / Real.log x₀ := div_nonneg (by linarith) (by linarith)
    have hmul : (x₀ / Real.log x₀) * (x₀ - (0.2 : ℝ) * x₀ / (Real.log x₀) ^ 2) ≤
        (x₀ / Real.log x₀) * θ x₀ :=
      mul_le_mul_of_nonneg_left hth hfac
    have hsimp : (x₀ / Real.log x₀) * (x₀ - (0.2 : ℝ) * x₀ / (Real.log x₀) ^ 2) =
        x₀ ^ 2 / Real.log x₀ + (0.2 : ℝ) * x₀ ^ 2 / (Real.log x₀) ^ 3 - boundaryJump x₀ := by
      unfold boundaryJump
      field_simp [(by linarith : Real.log x₀ ≠ 0)]
      ring
    linarith
  -- Bound the integral from below using θ(t) ≥ t - 0.2 t / (log t)^2
  set φ : ℝ → ℝ := fun s => s ^ 2 / Real.log s + (0.2 : ℝ) * s ^ 2 / (Real.log s) ^ 3
  set psi : ℝ → ℝ := fun t =>
    ((Real.log t - 1) / (Real.log t) ^ 2) * (t - (0.2 : ℝ) * t / (Real.log t) ^ 2)
  have hcont_f' : ContinuousOn (fun t : ℝ => (Real.log t - 1) / (Real.log t) ^ 2)
      (Set.Icc x₀ x) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne')).sub continuousOn_const
    · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne')).pow 2
    · intro t ht; exact pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
  have hint_lhs : IntegrableOn (fun t => ((Real.log t - 1) / (Real.log t) ^ 2) * θ t)
      (Set.Ioc x₀ x) := by
    have h1 := integrableOn_mul_sum_Icc (c := coeffPrimeLog) (m := 0) (by linarith : 0 ≤ x₀)
      (hcont_f'.integrableOn_compact isCompact_Icc)
    refine (h1.mono_set Set.Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro t _
    dsimp only; rw [sum_coeffPrimeLog_eq_theta]
  have hcont_psi : ContinuousOn psi (Set.Icc x₀ x) := by
    refine hcont_f'.mul ?_
    refine continuousOn_id.sub (ContinuousOn.div ?_ ?_ ?_)
    · exact continuousOn_const.mul continuousOn_id
    · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne')).pow 2
    · intro t ht; exact pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
  have hint_psi : IntegrableOn psi (Set.Ioc x₀ x) :=
    (hcont_psi.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_mono : ∫ t in Set.Ioc x₀ x, psi t ≤
      ∫ t in Set.Ioc x₀ x, ((Real.log t - 1) / (Real.log t) ^ 2) * θ t := by
    refine MeasureTheory.setIntegral_mono_on hint_psi hint_lhs measurableSet_Ioc ?_
    intro t ht
    have hLt : (15 : ℝ) < Real.log t :=
      lt_of_lt_of_le hL0_gt (Real.log_le_log (by linarith) ht.1.le)
    have hfp : 0 ≤ (Real.log t - 1) / (Real.log t) ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg _)
    have hth : t - (0.2 : ℝ) * t / (Real.log t) ^ 2 ≤ θ t := by
      have := (abs_le.mp (hD t (by linarith [ht.1]))).1
      linarith
    exact mul_le_mul_of_nonneg_left hth hfp
  -- Compare φ(x) - φ(x₀) - ∫ ψ ≤ U(x) - U(x₀) via FTC
  set g : ℝ → ℝ := fun t => primeSumUpper t - φ t
  set g' : ℝ → ℝ := fun t =>
    (t / Real.log t + t / (2 * (Real.log t) ^ 2) - t / (Real.log t) ^ 3) -
    (2 * t / Real.log t - t / (Real.log t) ^ 2 +
      (0.4 : ℝ) * t / (Real.log t) ^ 3 - (0.6 : ℝ) * t / (Real.log t) ^ 4)
  have hderiv_g : ∀ t ∈ Set.uIcc x₀ x, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    exact (hasDerivAt_primeSumUpper (by linarith [ht.1])).sub
      (hasDerivAt_phi (by linarith [ht.1]))
  have hcont_g' : ContinuousOn g' (Set.Icc x₀ x) := by
    have hL : ContinuousOn Real.log (Set.Icc x₀ x) :=
      Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne')
    have hLne : ∀ t ∈ Set.Icc x₀ x, Real.log t ≠ 0 :=
      fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
    have hdiv : ∀ (c : ℝ) (k : ℕ), ContinuousOn (fun t => c * t / (Real.log t) ^ k)
        (Set.Icc x₀ x) := fun c k =>
      ContinuousOn.div (continuousOn_const.mul continuousOn_id) (hL.pow k)
        (fun t ht => pow_ne_zero k (hLne t ht))
    refine ContinuousOn.sub ?_ ?_
    · exact ((continuousOn_id.div hL hLne).add
        (continuousOn_id.div (continuousOn_const.mul (hL.pow 2))
          (fun t ht => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 (hLne t ht))))).sub
        (continuousOn_id.div (hL.pow 3) (fun t ht => pow_ne_zero 3 (hLne t ht)))
    · exact ((((continuousOn_const.mul continuousOn_id).div hL hLne).sub
        (continuousOn_id.div (hL.pow 2) (fun t ht => pow_ne_zero 2 (hLne t ht)))).add
        (hdiv 0.4 3)).sub (hdiv 0.6 4)
  have hint_g' : IntervalIntegrable g' volume x₀ x :=
    hcont_g'.intervalIntegrable_of_Icc hle
  have hftc : ∫ t in x₀..x, g' t = g x - g x₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_g'
  have hpsi_int_eq : ∫ t in Set.Ioc x₀ x, psi t = ∫ t in x₀..x, psi t :=
    (intervalIntegral.integral_of_le hle).symm
  have hftc_ioc : ∫ t in Set.Ioc x₀ x, g' t = g x - g x₀ := by
    rw [← intervalIntegral.integral_of_le hle, hftc]
  have hneg_psi_le_g' : ∀ t ∈ Set.Ioc x₀ x, -psi t ≤ g' t := by
    intro t ht
    have hLt : (15 : ℝ) < Real.log t :=
      lt_of_lt_of_le hL0_gt (Real.log_le_log (by linarith) ht.1.le)
    have hLne : Real.log t ≠ 0 := by linarith
    have ht_pos : 0 < t := by linarith [ht.1]
    have hdiff : g' t + psi t =
        (t / (Real.log t) ^ 4) * ((0.5 : ℝ) * (Real.log t) ^ 2 - (1.6 : ℝ) * Real.log t + 0.8) := by
      unfold g' psi
      field_simp [hLne]
      ring
    have hquad : 0 ≤ (0.5 : ℝ) * (Real.log t) ^ 2 - (1.6 : ℝ) * Real.log t + 0.8 := by
      nlinarith
    have hpos : 0 ≤ g' t + psi t := by
      rw [hdiff]
      exact mul_nonneg (div_nonneg ht_pos.le (by positivity)) hquad
    linarith
  have hmono_g' : -(∫ t in Set.Ioc x₀ x, psi t) ≤ g x - g x₀ := by
    rw [← MeasureTheory.integral_neg, ← hftc_ioc]
    exact MeasureTheory.setIntegral_mono_on hint_psi.neg
      ((hcont_g'.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc hneg_psi_le_g'
  have hfinal_g : φ x - φ x₀ - ∫ t in Set.Ioc x₀ x, psi t ≤
      primeSumUpper x - primeSumUpper x₀ := by
    change -(∫ t in Set.Ioc x₀ x, psi t) ≤ (primeSumUpper x - φ x) - (primeSumUpper x₀ - φ x₀)
      at hmono_g'
    linarith
  change primeSum x - primeSum x₀ =
    (x / Real.log x) * θ x - (x₀ / Real.log x₀) * θ x₀ -
      ∫ t in Set.Ioc x₀ x, ((Real.log t - 1) / (Real.log t) ^ 2) * θ t at hst
  change (x / Real.log x) * θ x ≤ φ x at hx_bound
  change -(x₀ / Real.log x₀) * θ x₀ ≤ -φ x₀ + boundaryJump x₀ at hx0_bound
  linarith

/-- **Main Analytic-Number-Theory Transfer Theorem**:
assuming only `Dusart2018Thm42k2` (`|θ(x) - x| ≤ 0.2 * x / (log x)^2` for `x ≥ 3,594,641`),
and combining with the kernel-certified bound at `x = 2^22`, we have:

  `∀ x ≥ 2^22, ∑_{p ≤ x, p prime} p ≤ x^2 / (2 log x) * (1 + 1 / log x)`. -/
theorem primeSum_le_upper_of_dusart (hD : Dusart2018Thm42k2) {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    primeSum x ≤ primeSumUpper x := by
  have hx₀ : (3594641 : ℝ) ≤ (2 : ℝ) ^ 22 := by norm_num
  have htrans := primeSum_transfer_of_dusart hD hx₀ hx
  have hbase : primeSum ((2 : ℝ) ^ 22) ≤
      primeSumUpper ((2 : ℝ) ^ 22) - boundaryJump ((2 : ℝ) ^ 22) := by
    unfold primeSum
    have hfl : ⌊(2 : ℝ) ^ 22⌋₊ = 2 ^ 22 := by
      rw [show (2 : ℝ) ^ 22 = ((2 ^ 22 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    rw [hfl]
    have hcert := sum_primes_le_two_pow_22_lt_upper_sub_jump
    have hcast : ∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, (p : ℝ) =
        ((∑ p ∈ (Finset.Icc 0 (2 ^ 22)).filter Nat.Prime, p : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
    rw [hcast]
    exact hcert.le
  linarith

end AntPrimeWeil
