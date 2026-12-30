import Mathlib
import DbSp2sBridges.DirectBoxEnv18Bridge

/-!
# Direct Box ENV18 Multi-Dimensional & Analytic Bridge

Extends `DirectBoxEnv18Bridge` with:
1. Shifted 1D real Gaussian Poisson summation (general translation `x` and modulation `y`).
2. `s`-dimensional separable Gaussian `L¹` integral `∫ exp(-π ∑ a_i x_i²) = ∏ a_i^{-1/2}`.
3. `s`-dimensional Gaussian Fourier transform `∫ exp(-π ‖x‖² + 2πi ⟨ξ, x⟩) = exp(-π ‖ξ‖²)`.
4. `s`-dimensional diagonal Gaussian Poisson summation (real and shifted complex).
5. Bounded-domain maximum modulus / harmonic minimum principle wrappers for `E_{1.8}` / `E_4`.
-/

namespace DbSp2sBridges.DirectBoxEnv18MultiD

open MeasureTheory Filter Set Topology BigOperators

/-! ## 1. Shifted 1D real & complex Gaussian Poisson summation -/

/-- Shifted 1D complex Gaussian Poisson summation with explicit translation `x ∈ ℝ`
    and modulation `y ∈ ℝ`:
    `∑'_{n : ℤ} exp(-π a (n + x)² + 2π i y n) = a^{-1/2} ∑'_{m : ℤ} exp(-π (m - y)² / a - 2π i (m - y) x)`. -/
theorem gaussian_poisson_summation_translated {a : ℂ} (ha : 0 < a.re) (x y : ℝ) :
    (∑' n : ℤ, Complex.exp (-Real.pi * a * ((n : ℂ) + (x : ℂ)) ^ 2 +
        2 * Real.pi * Complex.I * (y : ℂ) * (n : ℂ))) =
      Complex.exp (-Real.pi * a * (x : ℂ) ^ 2) / a ^ (1 / 2 : ℂ) *
        ∑' m : ℤ, Complex.exp (-Real.pi / a * ((m : ℂ) +
          Complex.I * (Complex.I * (y : ℂ) - a * (x : ℂ))) ^ 2) := by
  set b : ℂ := Complex.I * (y : ℂ) - a * (x : ℂ)
  have hrew : ∀ n : ℤ,
      Complex.exp (-Real.pi * a * ((n : ℂ) + (x : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * (y : ℂ) * (n : ℂ)) =
        Complex.exp (-Real.pi * a * (x : ℂ) ^ 2) *
          Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ)) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    simp only [b]
    ring
  simp_rw [hrew, tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic ha b]
  ring

/-- Shifted 1D real Gaussian Poisson summation (phase-only modulation `y ∈ ℝ`, `a > 0`):
    `∑'_{n : ℤ} exp(-π a n² + 2π i y n) = a^{-1/2} ∑'_{m : ℤ} exp(-π (m - y)² / a)`. -/
theorem gaussian_poisson_summation_modulated_real {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∑' n : ℤ, Complex.exp (-Real.pi * (a : ℂ) * (n : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (y : ℂ) * (n : ℂ))) =
      1 / (a : ℂ) ^ (1 / 2 : ℂ) *
        ∑' m : ℤ, Complex.exp (-Real.pi / (a : ℂ) * ((m : ℂ) - (y : ℂ)) ^ 2) := by
  have ha' : (0 : ℝ) < (a : ℂ).re := by simpa using ha
  have h := Complex.tsum_exp_neg_quadratic ha' (Complex.I * (y : ℂ))
  have hlhs : (fun n : ℤ => Complex.exp (-Real.pi * (a : ℂ) * (n : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * (y : ℂ)) * (n : ℂ))) =
      (fun n : ℤ => Complex.exp (-Real.pi * (a : ℂ) * (n : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (y : ℂ) * (n : ℂ))) := by
    ext n; congr 1; ring
  have hrhs : (fun m : ℤ => Complex.exp (-Real.pi / (a : ℂ) *
        ((m : ℂ) + Complex.I * (Complex.I * (y : ℂ))) ^ 2)) =
      (fun m : ℤ => Complex.exp (-Real.pi / (a : ℂ) * ((m : ℂ) - (y : ℂ)) ^ 2)) := by
    ext m; congr 1
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [show Complex.I * (Complex.I * (y : ℂ)) = (Complex.I * Complex.I) * (y : ℂ) by ring, hI2]
    ring
  rw [hlhs, hrhs] at h
  exact h

/-- Shifted 1D Gaussian Poisson summation (`x ∈ ℝ`, `a > 0`):
    `∑'_{n : ℤ} exp(-π a (n + x)²) = a^{-1/2} ∑'_{m : ℤ} exp(-π m² / a + 2π i m x)`. -/
theorem gaussian_poisson_summation_shifted_real {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∑' n : ℤ, Complex.exp (-Real.pi * (a : ℂ) * ((n : ℂ) + (x : ℂ)) ^ 2)) =
      1 / (a : ℂ) ^ (1 / 2 : ℂ) *
        ∑' m : ℤ, Complex.exp (-Real.pi / (a : ℂ) * (m : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := by
  have ha' : (0 : ℝ) < (a : ℂ).re := by simpa using ha
  have h1 := Complex.tsum_exp_neg_quadratic ha' (-(a : ℂ) * (x : ℂ))
  have hlhs : (fun n : ℤ => Complex.exp (-Real.pi * (a : ℂ) * ((n : ℂ) + (x : ℂ)) ^ 2)) =
      fun n : ℤ => Complex.exp (-Real.pi * (a : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-Real.pi * (a : ℂ) * (n : ℂ) ^ 2 +
          2 * Real.pi * (-(a : ℂ) * (x : ℂ)) * (n : ℂ)) := by
    ext n; rw [← Complex.exp_add]; congr 1; ring
  have hrhs : ∀ m : ℤ,
      Complex.exp (-Real.pi * (a : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-Real.pi / (a : ℂ) * ((m : ℂ) + Complex.I * (-(a : ℂ) * (x : ℂ))) ^ 2) =
      Complex.exp (-Real.pi / (a : ℂ) * (m : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := by
    intro m
    rw [← Complex.exp_add]
    congr 1
    have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hane]
    ring_nf
    rw [hI2]
    ring
  rw [hlhs, tsum_mul_left, h1]
  rw [show Complex.exp (-Real.pi * (a : ℂ) * (x : ℂ) ^ 2) *
        (1 / (a : ℂ) ^ (1 / 2 : ℂ) *
          ∑' m : ℤ, Complex.exp (-Real.pi / (a : ℂ) *
            ((m : ℂ) + Complex.I * (-(a : ℂ) * (x : ℂ))) ^ 2)) =
      1 / (a : ℂ) ^ (1 / 2 : ℂ) *
        (Complex.exp (-Real.pi * (a : ℂ) * (x : ℂ) ^ 2) *
          ∑' m : ℤ, Complex.exp (-Real.pi / (a : ℂ) *
            ((m : ℂ) + Complex.I * (-(a : ℂ) * (x : ℂ))) ^ 2)) by ring]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr hrhs

/-! ## 2. `s`-dimensional separable Gaussian `L¹` integral & Fourier transform -/

/-- `s`-dimensional separable Gaussian `L¹` integral over `ℝ^s`:
    `∫ x : Fin s → ℝ, exp(-π ∑ i, a i * (x i)²) = ∏ i, (1 / √(a i))`. -/
theorem gaussian_integral_multiD {s : ℕ} (a : Fin s → ℝ) (ha : ∀ i, 0 < a i) :
    (∫ x : Fin s → ℝ, Real.exp (-Real.pi * ∑ i : Fin s, a i * (x i) ^ 2)) =
      ∏ i : Fin s, (1 / Real.sqrt (a i)) := by
  have hprod : (fun x : Fin s → ℝ => Real.exp (-Real.pi * ∑ i : Fin s, a i * (x i) ^ 2)) =
      fun x : Fin s → ℝ => ∏ i : Fin s, Real.exp (-Real.pi * a i * (x i) ^ 2) := by
    ext x
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; ring
  rw [hprod]
  have hI := MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin s) (t : ℝ) => Real.exp (-Real.pi * a i * t ^ 2))
  rw [hI]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact DirectBoxEnv18Bridge.gaussian_kernel_integral_scaled (ha i)

/-- `s`-dimensional separable Gaussian Fourier transform over `ℝ^s`:
    `∫ x : Fin s → ℝ, exp(-π ∑ i, (x i)² + 2πi ∑ i, ξ i * x i) = exp(-π ∑ i, (ξ i)²)`. -/
theorem gaussian_fourier_transform_multiD {s : ℕ} (ξ : Fin s → ℝ) :
    (∫ x : Fin s → ℝ, Complex.exp (-Real.pi * ∑ i : Fin s, ((x i : ℝ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * ∑ i : Fin s, ((ξ i : ℝ) : ℂ) * ((x i : ℝ) : ℂ))) =
      Complex.exp (-Real.pi * ∑ i : Fin s, ((ξ i : ℝ) : ℂ) ^ 2) := by
  have hprod : (fun x : Fin s → ℝ =>
        Complex.exp (-Real.pi * ∑ i : Fin s, ((x i : ℝ) : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * ∑ i : Fin s, ((ξ i : ℝ) : ℂ) * ((x i : ℝ) : ℂ))) =
      fun x : Fin s → ℝ => ∏ i : Fin s,
        Complex.exp (-Real.pi * ((x i : ℝ) : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * ((ξ i : ℝ) : ℂ) * ((x i : ℝ) : ℂ)) := by
    ext x
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hprod]
  have hI := MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin s) (t : ℝ) =>
      Complex.exp (-Real.pi * (t : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (ξ i : ℂ) * (t : ℂ)))
  rw [hI]
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact DirectBoxEnv18Bridge.gaussian_fourier_transform_pi (ξ i)

/-! ## 3. `s`-dimensional diagonal Gaussian Poisson summation -/

private lemma summable_exp_neg_pi_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
  have hq : 0 ≤ Real.exp (-(Real.pi * a)) := le_of_lt (Real.exp_pos _)
  have hq1 : Real.exp (-(Real.pi * a)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hnat : Summable (fun n : ℕ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) ?_
      (summable_geometric_of_lt_one hq hq1)
    intro n
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ m =>
          have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
    have hpa : 0 < Real.pi * a := mul_pos Real.pi_pos ha
    nlinarith
  refine Summable.of_nat_of_neg_add_one hnat ?_
  have hshift : Summable (fun n : ℕ => Real.exp (-Real.pi * a * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr hnat
  exact hshift.congr fun n => by congr 1; push_cast; ring

private lemma hasSum_prod_fin_real {s : ℕ} : ∀ (f : Fin s → ℤ → ℝ),
    (∀ i, Summable (f i)) → (∀ i n, 0 ≤ f i n) →
    HasSum (fun n : Fin s → ℤ => ∏ i : Fin s, f i (n i)) (∏ i : Fin s, ∑' k : ℤ, f i k) := by
  induction s with
  | zero =>
      intro f _ _
      simp
  | succ s ih =>
      intro f hf hnn
      have htail := ih (fun i : Fin s => f i.succ)
        (fun i => hf i.succ) (fun i => hnn i.succ)
      have hsum_tail_nn : ∀ m : Fin s → ℤ, 0 ≤ ∏ i : Fin s, f i.succ (m i) :=
        fun m => Finset.prod_nonneg fun i _ => hnn i.succ (m i)
      have hprod_sum : Summable (fun p : ℤ × (Fin s → ℤ) => f 0 p.1 * ∏ i : Fin s, f i.succ (p.2 i)) := by
        refine (summable_prod_of_nonneg (fun p => mul_nonneg (hnn 0 p.1) (hsum_tail_nn p.2))).mpr ?_
        refine ⟨fun k => htail.summable.mul_left (f 0 k), ?_⟩
        have : (fun k : ℤ => ∑' m : Fin s → ℤ, f 0 k * ∏ i : Fin s, f i.succ (m i)) =
            fun k : ℤ => f 0 k * ∏ i : Fin s, ∑' j : ℤ, f i.succ j := by
          ext k; rw [tsum_mul_left, htail.tsum_eq]
        rw [this]
        exact (hf 0).mul_right _
      have hprod_hs : HasSum (fun p : ℤ × (Fin s → ℤ) => f 0 p.1 * ∏ i : Fin s, f i.succ (p.2 i))
          ((∑' k : ℤ, f 0 k) * ∏ i : Fin s, ∑' k : ℤ, f i.succ k) := by
        have heq : (∑' p : ℤ × (Fin s → ℤ), f 0 p.1 * ∏ i : Fin s, f i.succ (p.2 i)) =
            (∑' k : ℤ, f 0 k) * ∏ i : Fin s, ∑' k : ℤ, f i.succ k := by
          rw [hprod_sum.tsum_prod]
          simp_rw [tsum_mul_left, htail.tsum_eq, tsum_mul_right]
        rw [← heq]
        exact hprod_sum.hasSum
      rw [Fin.prod_univ_succ]
      let e : (ℤ × (Fin s → ℤ)) ≃ (Fin (s + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
      have hcongr : HasSum (fun p : ℤ × (Fin s → ℤ) => ∏ i : Fin (s + 1), f i (e p i))
          ((∑' k : ℤ, f 0 k) * ∏ i : Fin s, ∑' k : ℤ, f i.succ k) :=
        hprod_hs.congr_fun fun p => by simp [e, Fin.prod_univ_succ]
      exact (e.hasSum_iff (f := fun n : Fin (s + 1) → ℤ => ∏ i : Fin (s + 1), f i (n i))).mp hcongr

private lemma tsum_prod_fin_succ_real {s : ℕ} (f : Fin (s + 1) → ℤ → ℝ)
    (hf : ∀ i, Summable (f i)) (hf_nn : ∀ i n, 0 ≤ f i n) :
    (∑' n : Fin (s + 1) → ℤ, ∏ i : Fin (s + 1), f i (n i)) =
      ∏ i : Fin (s + 1), (∑' k : ℤ, f i k) :=
  (hasSum_prod_fin_real f hf hf_nn).tsum_eq

/-- `s`-dimensional diagonal real Gaussian Poisson summation:
    `∑'_{n : ℤ^s} exp(-π ∑ a_i n_i²) = (∏ a_i^{-1/2}) ∑'_{n : ℤ^s} exp(-π ∑ n_i² / a_i)`. -/
theorem gaussian_poisson_summation_multiD_real {s : ℕ} (a : Fin s → ℝ) (ha : ∀ i, 0 < a i) :
    (∑' n : Fin s → ℤ, Real.exp (-Real.pi * ∑ i : Fin s, a i * (n i : ℝ) ^ 2)) =
      (∏ i : Fin s, (1 / (a i) ^ (1 / 2 : ℝ))) *
        (∑' n : Fin s → ℤ, Real.exp (-Real.pi * ∑ i : Fin s, (n i : ℝ) ^ 2 / a i)) := by
  cases s with
  | zero =>
      simp
  | succ s =>
      have hlhs_eq : (fun n : Fin (s + 1) → ℤ =>
            Real.exp (-Real.pi * ∑ i : Fin (s + 1), a i * (n i : ℝ) ^ 2)) =
          fun n => ∏ i : Fin (s + 1), Real.exp (-Real.pi * a i * (n i : ℝ) ^ 2) := by
        ext n; rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by congr 1; ring
      have hrhs_eq : (fun n : Fin (s + 1) → ℤ =>
            Real.exp (-Real.pi * ∑ i : Fin (s + 1), (n i : ℝ) ^ 2 / a i)) =
          fun n => ∏ i : Fin (s + 1), Real.exp (-Real.pi / a i * (n i : ℝ) ^ 2) := by
        ext n; rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by congr 1; ring
      rw [hlhs_eq, hrhs_eq]
      rw [tsum_prod_fin_succ_real (fun i n => Real.exp (-Real.pi * a i * (n : ℝ) ^ 2))
            (fun i => summable_exp_neg_pi_mul_sq (ha i))
            (fun _ _ => le_of_lt (Real.exp_pos _))]
      rw [tsum_prod_fin_succ_real (fun i n => Real.exp (-Real.pi / a i * (n : ℝ) ^ 2))
            (fun i => by
              have hai : 0 < (a i)⁻¹ := inv_pos.mpr (ha i)
              have := summable_exp_neg_pi_mul_sq hai
              simpa [div_eq_mul_inv, mul_assoc] using this)
            (fun _ _ => le_of_lt (Real.exp_pos _))]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact DirectBoxEnv18Bridge.gaussian_poisson_summation_real (ha i)

/-! ## 4. Holomorphic maximum modulus & harmonic minimum principle on bounded domains -/

/-- Maximum modulus principle for a holomorphic function on a bounded domain `U ⊆ ℂ`
    (instantiated for the Bernstein ellipses `E_{1.8}` and `E_4`). -/
theorem holomorphic_max_modulus_bounded {f : ℂ → ℂ} {U : Set ℂ}
    (hU : Bornology.IsBounded U) (hd : DiffContOnCl ℂ f U)
    {C : ℝ} (hC : ∀ z ∈ frontier U, ‖f z‖ ≤ C) :
    ∀ z ∈ closure U, ‖f z‖ ≤ C :=
  fun _ hz => Complex.norm_le_of_forall_mem_frontier_norm_le hU hd hC hz

/-- Harmonic minimum principle (non-vanishing reciprocal form): if `f` is holomorphic and
    zero-free on `closure U` (`U` bounded) and `‖f z‖ ≥ c > 0` on `frontier U`, then
    `‖f z‖ ≥ c` throughout `closure U`. -/
theorem holomorphic_min_modulus_of_ne_zero {f : ℂ → ℂ} {U : Set ℂ}
    (hU : Bornology.IsBounded U) (hd : DiffContOnCl ℂ f U)
    (hnz : ∀ z ∈ closure U, f z ≠ 0)
    {c : ℝ} (hc : 0 < c) (hbd : ∀ z ∈ frontier U, c ≤ ‖f z‖) :
    ∀ z ∈ closure U, c ≤ ‖f z‖ := by
  have hd_inv : DiffContOnCl ℂ (fun z => (f z)⁻¹) U :=
    ⟨hd.1.inv (fun z hz => hnz z (subset_closure hz)),
     hd.2.inv₀ (fun z hz => hnz z hz)⟩
  have hfr : ∀ z ∈ frontier U, ‖(f z)⁻¹‖ ≤ c⁻¹ := by
    intro z hz
    rw [norm_inv]
    exact inv_anti₀ hc (hbd z hz)
  intro z hz
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU hd_inv hfr hz
  rw [norm_inv] at hle
  have hfz : 0 < ‖f z‖ := norm_pos_iff.mpr (hnz z hz)
  exact (inv_le_inv₀ hfz hc).mp hle

/-- Corollary: `log ‖f z‖` achieves its minimum on `frontier U` (harmonic minimum principle
    for `log ‖f‖` on `E_{1.8}` / `E_4`). -/
theorem log_norm_ge_of_forall_mem_frontier {f : ℂ → ℂ} {U : Set ℂ}
    (hU : Bornology.IsBounded U) (hd : DiffContOnCl ℂ f U)
    (hnz : ∀ z ∈ closure U, f z ≠ 0)
    {m : ℝ} (hbd : ∀ z ∈ frontier U, m ≤ Real.log ‖f z‖) :
    ∀ z ∈ closure U, m ≤ Real.log ‖f z‖ := by
  have hc : 0 < Real.exp m := Real.exp_pos m
  have hfr : ∀ z ∈ frontier U, Real.exp m ≤ ‖f z‖ := by
    intro z hz
    have hfz : 0 < ‖f z‖ := norm_pos_iff.mpr (hnz z (frontier_subset_closure hz))
    exact (Real.le_log_iff_exp_le hfz).mp (hbd z hz)
  intro z hz
  have hfz : 0 < ‖f z‖ := norm_pos_iff.mpr (hnz z hz)
  exact (Real.le_log_iff_exp_le hfz).mpr (holomorphic_min_modulus_of_ne_zero hU hd hnz hc hfr z hz)

end DbSp2sBridges.DirectBoxEnv18MultiD
