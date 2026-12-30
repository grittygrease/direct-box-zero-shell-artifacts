import Mathlib

/-!
# Closed-Form Piece-1 and Piece-3 Schedules, Elementary Constants, and Error Bounds

This module formalizes the unconditional harmonic-analysis foundations and closed-form
truncation, aliasing, and coefficient-quadrature schedules for Pieces 1 and 3 of the
3-piece Modulated-Frullani approximation to the discrete interval indicator
`1_{{0, …, B-1}}(z)` on `ℤ` for all `B ≥ 16`, `ε₁ ∈ (0, 1/4]`, and `λ ∈ (0, 1]`:

1. **Core definitions & half-integer weight transfer:**
   `erf`, `cNorm`, `cW`, `w1`, `wD`, the unconditional Modulated-Frullani identity,
   the 3-piece split at `τ_min = √2/B` (`y_coarse = 1/B²` exact) and `τ_max = 1` (`y_max ≤ 1`),
   and the convexity weight-transfer bound with constant `17`.
2. **Certified elementary constants (unconditional via Taylor bounds and `π` enclosures):**
   `J_s ≤ 1.9001`, `J_{s,1} ≤ 0.6065`, `K_gauss ≤ 13.177`, `C_al_sum ≤ 1.058`,
   `l_tail ≤ 1.0001`, `K_al_pref ≤ 2.115`, `p3_dir ≤ 0.01921`, `p3_al ≤ 4.23502`,
   `K_p3 ≤ 23.03`, `p3_w_univ ≤ 1.728`, `λ · cNorm(λ) ≥ 1 / (2π)`, and tight rational
   upper/lower bounds on `cNorm` and `cW` at `λ = 1.00` and `λ = 0.35`.
3. **Unconditional Piece-1 schedule and `ε₁/4` error split:**
   Exact Fourier transform `H0_hat(ω̃)`, Gaussian tail bound, Poisson summation via
   `Real.tsum_eq_tsum_fourier`, completing-the-square aliasing bound (`≤ ε₁/8`),
   frequency truncation bound (`≤ ε₁/16`), coefficient quadrature perturbation bound
   (`≤ ε₁/16`, weight perturbation `≤ ε₁/(16 · 13.177)`), non-circularity of `L1_0, L1`,
   and universal step-size bound `h̃ = 1/T̃ ≤ 0.240 < 0.25`.
4. **Piece-3 schedule and `ε₁/4` error split:**
   Discrete half-integer DFT orthogonality on `X_M`, zero interior error, direct tail and
   alias sum bounds (`K_p3 ≤ 23.03`), closed-form `L3_0, M_est, L3, M_pt` giving
   `err_{3,alias} ≤ ε₁/8`, coefficient quadrature weight sum `≤ 1.16 (1 + M_pt/(2B))⁴`,
   cutoff branch `π y² ≥ L_hi(y)` unconditionally bounded by `cNorm(λ) e^{-L_hi(y)}`,
   weight perturbation `≤ ε₁/150`, and Chebyshev tail algebra for `n_hi(y)` (isolating
   only the 1D strip Gauss-Legendre inequality as an explicit hypothesis `Piece3GLHyp`).
-/

namespace WinRigorousLean.Piece1And3Schedule

open MeasureTheory Set Real
open scoped BigOperators FourierTransform

/-! ## 1. Core Definitions, Weights, and Modulated-Frullani Foundation -/

/-- Error function `erf(z) = (2 / √π) ∫_0^z exp(-t²) dt`. -/
noncomputable def erf (z : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2)

lemma erf_pos {z : ℝ} (hz : 0 < z) : 0 < erf z := by
  unfold erf
  refine mul_pos (div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)) ?_
  refine intervalIntegral.integral_pos hz (by fun_prop) (fun t _ => (Real.exp_pos _).le) ?_
  exact ⟨0, left_mem_Icc.mpr hz.le, Real.exp_pos _⟩

lemma erf_ne_zero {z : ℝ} (hz : 0 < z) : erf z ≠ 0 := ne_of_gt (erf_pos hz)

/-- Normalization constant `C_norm(λ) = 1 / (π erf(λ √π))`. -/
noncomputable def cNorm (lam : ℝ) : ℝ :=
  1 / (Real.pi * erf (lam * Real.sqrt Real.pi))

/-- Weight slope constant `c_W(λ) = 2 C_norm(λ)`. -/
noncomputable def cW (lam : ℝ) : ℝ :=
  2 * cNorm lam

lemma cNorm_pos {lam : ℝ} (hlam : 0 < lam) : 0 < cNorm lam := by
  unfold cNorm
  exact div_pos one_pos (mul_pos Real.pi_pos (erf_pos (mul_pos hlam (Real.sqrt_pos.mpr Real.pi_pos))))

lemma cW_pos {lam : ℝ} (hlam : 0 < lam) : 0 < cW lam := mul_pos two_pos (cNorm_pos hlam)

/-- Universal lower bound `1 / (2π) ≤ λ · C_norm(λ)` for all `λ > 0`. -/
theorem lam_mul_cNorm_ge {lam : ℝ} (hlam : 0 < lam) :
    1 / (2 * Real.pi) ≤ lam * cNorm lam := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hz : 0 < lam * Real.sqrt Real.pi := mul_pos hlam hsp
  have herf_le : erf (lam * Real.sqrt Real.pi) ≤ 2 * lam := by
    unfold erf
    have hint : ∫ t in (0 : ℝ)..(lam * Real.sqrt Real.pi), Real.exp (-t ^ 2) ≤
        ∫ _t in (0 : ℝ)..(lam * Real.sqrt Real.pi), (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hz.le
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const ?_
      intro t _
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint
    calc (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(lam * Real.sqrt Real.pi), Real.exp (-t ^ 2)
        ≤ (2 / Real.sqrt Real.pi) * (lam * Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_left hint (div_pos two_pos hsp).le
      _ = 2 * lam := by field_simp [ne_of_gt hsp]
  unfold cNorm
  have hden1 : 0 < Real.pi * erf (lam * Real.sqrt Real.pi) :=
    mul_pos Real.pi_pos (erf_pos hz)
  have hden2 : 0 < 2 * Real.pi * lam := by positivity
  calc 1 / (2 * Real.pi) = lam / (2 * Real.pi * lam) := by field_simp [ne_of_gt hlam]
    _ ≤ lam / (Real.pi * erf (lam * Real.sqrt Real.pi)) := by
        apply div_le_div_of_nonneg_left hlam.le hden1
        nlinarith [Real.pi_pos]
    _ = lam * (1 / (Real.pi * erf (lam * Real.sqrt Real.pi))) := by ring

/-- Universal lower bound `1 / π ≤ C_norm(λ)` for all `λ > 0` (since `erf t ≤ 1`). -/
theorem one_div_pi_le_cNorm {lam : ℝ} (hlam : 0 < lam) : 1 / Real.pi ≤ cNorm lam := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hz : 0 < lam * Real.sqrt Real.pi := mul_pos hlam hsp
  have herf_le1 : erf (lam * Real.sqrt Real.pi) ≤ 1 := by
    unfold erf
    have hg : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) :=
      (integrable_exp_neg_mul_sq one_pos).congr (Filter.Eventually.of_forall fun t => by simp)
    have h1 : ∫ t in (0 : ℝ)..(lam * Real.sqrt Real.pi), Real.exp (-t ^ 2) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
      rw [intervalIntegral.integral_of_le hz.le]
      exact setIntegral_mono_set hg.integrableOn
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ ht => ht.1)
    have hhalf : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
      have hfull : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      have hsplit := (integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hg).symm
      rw [compl_Iic] at hsplit
      have hneg : ∫ t in Iic (0 : ℝ), Real.exp (-t ^ 2) = ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
        have h := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ => Real.exp (-t ^ 2))
        simp only [neg_zero, neg_sq] at h
        linarith [integral_Iic_eq_integral_Iio (f := fun t : ℝ => Real.exp (-t ^ 2)) (μ := volume) (x := 0)]
      linarith
    rw [hhalf] at h1
    calc (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(lam * Real.sqrt Real.pi), Real.exp (-t ^ 2)
        ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by field_simp [ne_of_gt hsp]
  unfold cNorm
  have hden : 0 < Real.pi * erf (lam * Real.sqrt Real.pi) := mul_pos Real.pi_pos (erf_pos hz)
  exact one_div_le_one_div_of_le hden (by nlinarith [Real.pi_pos])

/-- Real sign function: `1` for `x > 0`, `-1` for `x < 0`, `0` for `x = 0`. -/
noncomputable def realSgn (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- 1D polynomial weight `w_1(B, z) = (1 + |z| / B)⁴`. -/
noncomputable def w1 (B : ℝ) (z : ℤ) : ℝ :=
  (1 + |(z : ℝ)| / B) ^ 4

/-- `D`-dimensional polynomial weight `w_D(B, z) = (1 + ‖z‖_∞ / B)⁴`. -/
noncomputable def wD (B : ℝ) {D : ℕ} (hD : 0 < D) (z : Fin D → ℤ) : ℝ :=
  (1 + (Finset.univ.sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (fun j => |(z j : ℝ)|)) / B) ^ 4

lemma w1_nonneg {B : ℝ} (hB : 0 < B) (z : ℤ) : 0 ≤ w1 B z := by unfold w1; positivity

lemma one_le_w1 {B : ℝ} (hB : 0 < B) (z : ℤ) : 1 ≤ w1 B z := by
  unfold w1
  have h : (1 : ℝ) ≤ 1 + |(z : ℝ)| / B := by linarith [div_nonneg (abs_nonneg (z : ℝ)) hB.le]
  calc (1 : ℝ) = (1 : ℝ) ^ 4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h 4

/-- Discrete interval indicator `I_{B, 1}(z) = 1_{{0, …, B-1}}(z)` as a complex function. -/
def ind1D (B : ℕ) (z : ℤ) : ℂ :=
  if 0 ≤ z ∧ z < (B : ℤ) then 1 else 0

/-- Modulated-Frullani integrand `exp(-π τ² x²) sin(2π λ τ x) / τ`. -/
noncomputable def modulatedFrullaniKernel (lam x tau : ℝ) : ℝ :=
  Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * Real.sin (2 * Real.pi * lam * tau * x) / tau

/-- Half-integer discrete interval indicator identity on `ℤ`. -/
theorem half_integer_indicator_eq (B : ℕ) (z : ℤ) :
    ((z : ℝ) + 1 / 2 ≠ 0) ∧
    ((z : ℝ) - (B : ℝ) + 1 / 2 ≠ 0) ∧
    ((1 / 2 : ℝ) * realSgn ((z : ℝ) + 1 / 2) -
      (1 / 2 : ℝ) * realSgn ((z : ℝ) - (B : ℝ) + 1 / 2) =
      if 0 ≤ z ∧ z < (B : ℤ) then 1 else 0) := by
  have h1 : (z : ℝ) + 1 / 2 ≠ 0 := by
    intro h
    have : 2 * z + 1 = 0 := by exact_mod_cast (by linarith : (2 * (z : ℝ) + 1) = 0)
    omega
  have h2 : (z : ℝ) - (B : ℝ) + 1 / 2 ≠ 0 := by
    intro h
    have : 2 * (z - (B : ℤ)) + 1 = 0 := by
      exact_mod_cast (by linarith : (2 * ((z : ℝ) - (B : ℝ)) + 1) = 0)
    omega
  refine ⟨h1, h2, ?_⟩
  unfold realSgn
  by_cases hlo : 0 ≤ z
  · have hpos1 : 0 < (z : ℝ) + 1 / 2 := by
      have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hlo
      linarith
    by_cases hhi : z < (B : ℤ)
    · have hle : (z : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hhi
      have hnot2 : ¬ 0 < (z : ℝ) - (B : ℝ) + 1 / 2 := by linarith
      have hneg2 : (z : ℝ) - (B : ℝ) + 1 / 2 < 0 := by linarith
      simp only [hpos1, hnot2, hneg2, hlo, hhi, and_self, ↓reduceIte]
      norm_num
    · have hge : (B : ℝ) ≤ (z : ℝ) := by exact_mod_cast (not_lt.mp hhi)
      have hpos2 : 0 < (z : ℝ) - (B : ℝ) + 1 / 2 := by linarith
      simp only [hpos1, hpos2, hhi, and_false, ↓reduceIte]
      norm_num
  · have hle : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hnot1 : ¬ 0 < (z : ℝ) + 1 / 2 := by linarith
    have hneg1 : (z : ℝ) + 1 / 2 < 0 := by linarith
    have hnot2 : ¬ 0 < (z : ℝ) - (B : ℝ) + 1 / 2 := by linarith
    have hneg2 : (z : ℝ) - (B : ℝ) + 1 / 2 < 0 := by linarith
    simp only [hnot1, hneg1, hnot2, hneg2, hlo, false_and, ↓reduceIte]
    norm_num

/-- Gaussian cosine Fourier integral: `∫_ℝ exp(-π t²) cos(2π u t) dt = exp(-π u²)`. -/
lemma integral_gaussian_cos (u : ℝ) :
    ∫ t : ℝ, Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t) =
      Real.exp (-Real.pi * u ^ 2) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hb : (0 : ℝ) < (Real.pi : ℂ).re := by simpa using hpi
  have hC := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-u)
  have hrhs : ((Real.pi : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
    rw [div_self (by exact_mod_cast Real.pi_ne_zero)]; simp
  rw [hrhs] at hC
  have hre : ∫ t : ℝ, (Complex.exp (-(Real.pi : ℂ) * ((t : ℂ) + (-u : ℝ) * Complex.I) ^ 2)).re =
      1 := by
    have hint := GaussianFourier.integrable_cexp_neg_mul_sq_add_real_mul_I hb (-u)
    have hcomm := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    rw [hcomm, hC]; simp
  have hpt : ∀ t : ℝ,
      (Complex.exp (-(Real.pi : ℂ) * ((t : ℂ) + (-u : ℝ) * Complex.I) ^ 2)).re =
        Real.exp (Real.pi * u ^ 2) *
          (Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) := by
    intro t
    have heq : -(Real.pi : ℂ) * ((t : ℂ) + (-u : ℝ) * Complex.I) ^ 2 =
        ((Real.pi * u ^ 2 - Real.pi * t ^ 2 : ℝ) : ℂ) +
          ((2 * Real.pi * u * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rw [heq, Complex.exp_add_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_re, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      Complex.exp_ofReal_im, Complex.sin_ofReal_im, zero_mul, add_zero]
    rw [show Real.pi * u ^ 2 - Real.pi * t ^ 2 = Real.pi * u ^ 2 + (-Real.pi * t ^ 2) by ring,
      Real.exp_add]
    ring
  simp_rw [hpt] at hre
  rw [integral_const_mul] at hre
  calc ∫ t : ℝ, Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)
      = Real.exp (-Real.pi * u ^ 2) *
          (Real.exp (Real.pi * u ^ 2) *
            ∫ t : ℝ, Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (-Real.pi * u ^ 2) := by rw [hre, mul_one]

/-- Half-line scaled Gaussian cosine integral. -/
lemma integral_Ioi_gaussian_cos {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    ∫ tau in Ioi (0 : ℝ),
      Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * Real.cos (2 * Real.pi * u * tau * x) =
      (1 / (2 * |x|)) * Real.exp (-Real.pi * u ^ 2) := by
  have heven : ∀ t : ℝ,
      Real.exp (-Real.pi * (-t) ^ 2) * Real.cos (2 * Real.pi * u * (-t)) =
        Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t) := fun t => by
    simp [show 2 * Real.pi * u * -t = -(2 * Real.pi * u * t) by ring]
  have hint_all : Integrable (fun t : ℝ =>
      Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) := by
    refine Integrable.mono' (integrable_exp_neg_mul_sq Real.pi_pos) (by fun_prop)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)
  have hhalf : ∫ t in Ioi (0 : ℝ),
      Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t) =
      (1 / 2 : ℝ) * Real.exp (-Real.pi * u ^ 2) := by
    have hsplit : (∫ t : ℝ, Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) =
        (∫ t in Iic (0 : ℝ), Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) +
        (∫ t in Ioi (0 : ℝ), Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) := by
      simpa [compl_Iic] using (integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_all).symm
    have hneg :
        (∫ t in Iic (0 : ℝ), Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) := by
      have h := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ =>
        Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t))
      simp_rw [neg_zero, heven] at h
      have hIio :
          ∫ t in Iio (0 : ℝ), Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t) =
          ∫ t in Iic (0 : ℝ), Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t) :=
        integral_Iic_eq_integral_Iio.symm
      linarith
    linarith [integral_gaussian_cos u]
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have hcos_abs : ∀ tau : ℝ, Real.cos (2 * Real.pi * u * tau * x) =
      Real.cos (2 * Real.pi * u * (|x| * tau)) := fun tau => by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]; ring_nf
    · rw [abs_of_neg h, show 2 * Real.pi * u * (-x * tau) = -(2 * Real.pi * u * tau * x) by ring,
        Real.cos_neg]
  have hsq_abs : ∀ tau : ℝ, tau ^ 2 * x ^ 2 = (|x| * tau) ^ 2 := fun tau => by
    rw [mul_pow, sq_abs]; ring
  calc ∫ tau in Ioi (0 : ℝ),
        Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * Real.cos (2 * Real.pi * u * tau * x)
      = ∫ tau in Ioi (0 : ℝ),
        Real.exp (-Real.pi * (|x| * tau) ^ 2) * Real.cos (2 * Real.pi * u * (|x| * tau)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun tau _ => ?_
        rw [show -Real.pi * tau ^ 2 * x ^ 2 = -Real.pi * (tau ^ 2 * x ^ 2) by ring,
          hsq_abs, hcos_abs]
    _ = (|x|)⁻¹ * ∫ t in Ioi (0 : ℝ),
        Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t) := by
        have h := integral_comp_mul_left_Ioi
          (fun t : ℝ => Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t))
          (0 : ℝ) habs_pos
        simpa [mul_zero, smul_eq_mul] using h
    _ = (|x|)⁻¹ * ((1 / 2 : ℝ) * Real.exp (-Real.pi * u ^ 2)) := by rw [hhalf]
    _ = (1 / (2 * |x|)) * Real.exp (-Real.pi * u ^ 2) := by ring

lemma integral_exp_neg_pi_sq_eq_half_erf (lam : ℝ) :
    ∫ u in (0 : ℝ)..lam, Real.exp (-Real.pi * u ^ 2) =
      (1 / 2 : ℝ) * erf (lam * Real.sqrt Real.pi) := by
  unfold erf
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsub := intervalIntegral.integral_comp_mul_right
    (fun t : ℝ => Real.exp (-t ^ 2)) (ne_of_gt hsp) (a := (0 : ℝ)) (b := lam)
  have hpt : ∀ u : ℝ, Real.exp (-(u * Real.sqrt Real.pi) ^ 2) = Real.exp (-Real.pi * u ^ 2) := fun u => by
    congr 1; rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  simp_rw [hpt, zero_mul, smul_eq_mul] at hsub
  rw [hsub]; field_simp [ne_of_gt hsp]

lemma integrableOn_modulatedFrullaniKernel (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    IntegrableOn (modulatedFrullaniKernel lam x) (Ioi (0 : ℝ)) := by
  have hx2 : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  refine ((integrable_exp_neg_mul_sq hx2).integrableOn.const_mul (2 * Real.pi * |lam| * |x|)).mono' ?_ ?_
  · unfold modulatedFrullaniKernel
    exact ((Real.continuous_exp.comp (by fun_prop)).mul (Real.continuous_sin.comp (by fun_prop))).continuousOn.div
      continuousOn_id (fun t ht => ne_of_gt ht) |>.aestronglyMeasurable measurableSet_Ioi
  refine (ae_restrict_mem measurableSet_Ioi).mono fun tau htau => ?_
  unfold modulatedFrullaniKernel
  have htau_pos : 0 < tau := htau
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos htau_pos]
  have heq : |2 * Real.pi * lam * tau * x| / tau = 2 * Real.pi * |lam| * |x| := by
    rw [show 2 * Real.pi * lam * tau * x = (2 * Real.pi * lam * x) * tau by ring,
      abs_mul, abs_of_pos htau_pos, mul_div_cancel_right₀ _ (ne_of_gt htau_pos),
      abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  calc Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * |Real.sin (2 * Real.pi * lam * tau * x)| / tau
      ≤ Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * |2 * Real.pi * lam * tau * x| / tau :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_pos _).le) htau_pos.le
    _ = Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * (|2 * Real.pi * lam * tau * x| / tau) := by ring
    _ = (2 * Real.pi * |lam| * |x|) * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) := by
        rw [heq]; ring_nf

/-- Unconditional Modulated-Frullani reproducing identity for `λ > 0`, `x ≠ 0`. -/
theorem modulated_frullani_identity {lam x : ℝ} (hlam : 0 < lam) (hx : x ≠ 0) :
    cNorm lam * ∫ tau in Ioi (0 : ℝ), modulatedFrullaniKernel lam x tau =
      (1 / 2 : ℝ) * realSgn x := by
  let F : ℝ → ℝ → ℝ := fun u tau =>
    Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * (2 * Real.pi * x * Real.cos (2 * Real.pi * u * tau * x))
  have hx2 : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) lam)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hg1 : IntegrableOn (fun _ : ℝ => 2 * Real.pi * |x|) (Ioc (0 : ℝ) lam) :=
      integrableOn_const (by simp)
    have hg2 : IntegrableOn (fun tau : ℝ => Real.exp (-(Real.pi * x ^ 2) * tau ^ 2)) (Ioi (0 : ℝ)) :=
      (integrable_exp_neg_mul_sq hx2).integrableOn
    refine (hg1.mul_prod hg2).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    dsimp [Function.uncurry, F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
      abs_of_pos (mul_pos two_pos Real.pi_pos)]
    calc Real.exp (-Real.pi * p.2 ^ 2 * x ^ 2) * (2 * Real.pi * |x| * |Real.cos (2 * Real.pi * p.1 * p.2 * x)|)
        ≤ Real.exp (-Real.pi * p.2 ^ 2 * x ^ 2) * (2 * Real.pi * |x| * 1) := by
          gcongr; exact Real.abs_cos_le_one _
      _ = 2 * Real.pi * |x| * Real.exp (-(Real.pi * x ^ 2) * p.2 ^ 2) := by ring_nf
  have hswap := integral_integral_swap hF_int
  have hlhs : ∫ tau in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) lam, F u tau =
      ∫ tau in Ioi (0 : ℝ), modulatedFrullaniKernel lam x tau := by
    refine setIntegral_congr_fun measurableSet_Ioi fun tau htau => ?_
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    rw [← intervalIntegral.integral_of_le hlam.le]
    have hftc : ∫ u in (0 : ℝ)..lam, (2 * Real.pi * x * Real.cos (2 * Real.pi * u * tau * x)) =
        Real.sin (2 * Real.pi * lam * tau * x) / tau := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) lam,
          HasDerivAt (fun v : ℝ => Real.sin (2 * Real.pi * v * tau * x) / tau)
            (2 * Real.pi * x * Real.cos (2 * Real.pi * u * tau * x)) u := fun u _ => by
        have hlin : HasDerivAt (fun v : ℝ => 2 * Real.pi * v * tau * x) (2 * Real.pi * tau * x) u := by
          simpa [show ∀ v : ℝ, 2 * Real.pi * tau * x * v = 2 * Real.pi * v * tau * x by intro v; ring]
            using (hasDerivAt_id u).const_mul (2 * Real.pi * tau * x)
        convert hlin.sin.div_const tau using 1
        field_simp [htau_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]; simp
    simp only [F, intervalIntegral.integral_const_mul, hftc, modulatedFrullaniKernel]; ring
  have hrhs : ∫ u in Ioc (0 : ℝ) lam, ∫ tau in Ioi (0 : ℝ), F u tau =
      (Real.pi * realSgn x / 2) * erf (lam * Real.sqrt Real.pi) := by
    have hinner : ∀ u : ℝ, ∫ tau in Ioi (0 : ℝ), F u tau =
        (Real.pi * (x / |x|)) * Real.exp (-Real.pi * u ^ 2) := fun u => by
      have hfact : ∀ tau : ℝ, F u tau = (2 * Real.pi * x) *
          (Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * Real.cos (2 * Real.pi * u * tau * x)) := fun tau => by
        dsimp [F]; ring
      simp_rw [hfact]
      rw [integral_const_mul, integral_Ioi_gaussian_cos hx u]
      field_simp [abs_ne_zero.mpr hx]
    simp_rw [hinner]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hlam.le,
      integral_exp_neg_pi_sq_eq_half_erf]
    have hsgn : x / |x| = realSgn x := by
      unfold realSgn
      rcases lt_or_gt_of_ne hx with h | h
      · rw [abs_of_neg h, div_neg, div_self (ne_of_lt h)]; simp [h, not_lt.mpr h.le]
      · rw [abs_of_pos h, div_self (ne_of_gt h)]; simp [h]
    rw [hsgn]; ring
  rw [← hlhs, ← hswap, hrhs]
  unfold cNorm
  field_simp [Real.pi_ne_zero, erf_ne_zero (mul_pos hlam (Real.sqrt_pos.mpr Real.pi_pos))]

noncomputable def tauMin (alpha0 B : ℝ) : ℝ := alpha0 / B
noncomputable def y0Param (alpha0 B : ℝ) : ℝ := (tauMin alpha0 B) ^ 2
noncomputable def yCoarse (alpha0 B : ℝ) : ℝ := y0Param alpha0 B / 2
def tauMax : ℝ := 1
noncomputable def yFine : ℝ := 1 / 2

theorem yCoarse_sqrt_two_eq {B : ℝ} (hB : 0 < B) :
    yCoarse (Real.sqrt 2) B = 1 / B ^ 2 := by
  unfold yCoarse y0Param tauMin
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [ne_of_gt hB]

theorem piece2_y_bounds {B tau : ℝ} (hB : 0 < B)
    (hlo : tauMin (Real.sqrt 2) B ≤ tau) (hhi : tau ≤ tauMax) :
    1 / B ^ 2 < tau ^ 2 ∧ tau ^ 2 ≤ 1 := by
  unfold tauMin at hlo; unfold tauMax at hhi
  have htpos : 0 < Real.sqrt 2 / B := div_pos (Real.sqrt_pos.mpr (by norm_num)) hB
  refine ⟨?_, ?_⟩
  · calc 1 / B ^ 2 < 2 / B ^ 2 := div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos hB)
      _ = (Real.sqrt 2 / B) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ tau ^ 2 := pow_le_pow_left₀ htpos.le hlo 2
  · exact (pow_le_pow_left₀ (le_trans htpos.le hlo) hhi 2).trans_eq (by norm_num)

theorem piece3_y_max_le_one : yFine + yFine = 1 ∧ yFine ≤ 1 := by
  unfold yFine; norm_num

theorem modulated_frullani_three_piece_split {lam alpha0 B x : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha0) (hB : alpha0 < B) (hx : x ≠ 0) :
    (1 / 2 : ℝ) * realSgn x =
      cNorm lam * (∫ tau in Ioc (0 : ℝ) (tauMin alpha0 B), modulatedFrullaniKernel lam x tau) +
      cNorm lam * (∫ tau in Ioc (tauMin alpha0 B) tauMax, modulatedFrullaniKernel lam x tau) +
      cNorm lam * (∫ tau in Ioi tauMax, modulatedFrullaniKernel lam x tau) := by
  have hBpos : 0 < B := lt_trans halpha hB
  have htm_pos : 0 < tauMin alpha0 B := div_pos halpha hBpos
  have htm_lt_one : tauMin alpha0 B < tauMax := (div_lt_one hBpos).mpr hB
  have hint := integrableOn_modulatedFrullaniKernel lam hx
  have hsplit1 : ∫ tau in Ioi (0 : ℝ), modulatedFrullaniKernel lam x tau =
      (∫ tau in Ioc (0 : ℝ) tauMax, modulatedFrullaniKernel lam x tau) +
      (∫ tau in Ioi tauMax, modulatedFrullaniKernel lam x tau) := by
    have hu : Ioi (0 : ℝ) = Ioc (0 : ℝ) tauMax ∪ Ioi tauMax := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun ht => (le_or_gt t tauMax).elim (fun h => Or.inl ⟨ht, h⟩) Or.inr,
        fun h => h.elim And.left (lt_trans (lt_trans htm_pos htm_lt_one))⟩
    rw [hu, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (mem_Ioc.mp h1).2 (mem_Ioi.mp h2))
      measurableSet_Ioi (hint.mono_set fun _ ht => (mem_Ioc.mp ht).1)
      (hint.mono_set fun _ ht => lt_trans (lt_trans htm_pos htm_lt_one) (mem_Ioi.mp ht))]
  have hsplit2 : ∫ tau in Ioc (0 : ℝ) tauMax, modulatedFrullaniKernel lam x tau =
      (∫ tau in Ioc (0 : ℝ) (tauMin alpha0 B), modulatedFrullaniKernel lam x tau) +
      (∫ tau in Ioc (tauMin alpha0 B) tauMax, modulatedFrullaniKernel lam x tau) := by
    have hu : Ioc (0 : ℝ) tauMax = Ioc (0 : ℝ) (tauMin alpha0 B) ∪ Ioc (tauMin alpha0 B) tauMax := by
      ext t; simp only [mem_Ioc, mem_union]
      exact ⟨fun ⟨h1, h2⟩ => (le_or_gt t (tauMin alpha0 B)).elim (fun h => Or.inl ⟨h1, h⟩) (fun h => Or.inr ⟨h, h2⟩),
        fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, le_trans h2 htm_lt_one.le⟩) (fun ⟨h1, h2⟩ => ⟨lt_trans htm_pos h1, h2⟩)⟩
    rw [hu, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (mem_Ioc.mp h1).2 (mem_Ioc.mp h2).1)
      measurableSet_Ioc (hint.mono_set fun _ ht => (mem_Ioc.mp ht).1)
      (hint.mono_set fun _ ht => lt_trans htm_pos (mem_Ioc.mp ht).1)]
  rw [← modulated_frullani_identity hlam hx, hsplit1, hsplit2]; ring

/-- Elementary pointwise convexity bound underlying the half-integer weight transfer lemma:
for `B ≥ 1` and `t ≥ 0`, `(1 + 1/(2B) + t)⁴ + (2 - 1/(2B) + t)⁴ ≤ 17 (1 + t)⁴`. -/
lemma half_int_weight_pair_le {B t : ℝ} (hB : 1 ≤ B) (ht : 0 ≤ t) :
    (1 + 1 / (2 * B) + t) ^ 4 + (2 - 1 / (2 * B) + t) ^ 4 ≤ 17 * (1 + t) ^ 4 := by
  have hd0 : 0 ≤ 1 / (2 * B) := by positivity
  have hd1 : 1 / (2 * B) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set d := 1 / (2 * B)
  have hfac : ((1 + t) ^ 4 + (2 + t) ^ 4) - ((1 + d + t) ^ 4 + (2 - d + t) ^ 4) =
      2 * d * (1 - d) * (6 * (t + 3 / 2) ^ 2 + 1 / 4 + (1 / 2 - d) ^ 2) := by ring
  have hconv : (1 + d + t) ^ 4 + (2 - d + t) ^ 4 ≤ (1 + t) ^ 4 + (2 + t) ^ 4 := by
    have hrhs : 0 ≤ 2 * d * (1 - d) * (6 * (t + 3 / 2) ^ 2 + 1 / 4 + (1 / 2 - d) ^ 2) := by
      have : 0 ≤ 1 - d := by linarith
      positivity
    linarith
  have hpoly : 17 * (1 + t) ^ 4 - ((1 + t) ^ 4 + (2 + t) ^ 4) =
      32 * t + 72 * t ^ 2 + 56 * t ^ 3 + 15 * t ^ 4 := by ring
  have hrhs2 : 0 ≤ 32 * t + 72 * t ^ 2 + 56 * t ^ 3 + 15 * t ^ 4 := by positivity
  linarith

private lemma half_int_w1_le_L {B : ℝ} (hB : 0 < B) (z : ℤ) :
    w1 B z ≤ (1 + 1 / (2 * B) + |(z : ℝ) + 1 / 2| / B) ^ 4 := by
  unfold w1
  refine pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hB.le)) ?_ 4
  have habs1 : |(z : ℝ)| ≤ |(z : ℝ) + 1 / 2| + 1 / 2 := by
    have h := abs_sub ((z : ℝ) + 1 / 2) (1 / 2 : ℝ)
    rw [add_sub_cancel_right, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h; exact h
  have hdiv : |(z : ℝ)| / B ≤ |(z : ℝ) + 1 / 2| / B + (1 / 2) / B := by
    rw [← add_div]; exact div_le_div_of_nonneg_right habs1 hB.le
  rw [div_div] at hdiv
  linarith

private lemma half_int_w1_le_R_nat {B : ℕ} (hB : 1 ≤ B) (z : ℤ) :
    w1 (B : ℝ) z ≤ (2 - 1 / (2 * (B : ℝ)) + |((z - (B : ℤ) : ℤ) : ℝ) + 1 / 2| / (B : ℝ)) ^ 4 := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le one_pos hB1
  unfold w1
  refine pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hBpos.le)) ?_ 4
  have hsub : (z : ℝ) = (((z - (B : ℤ) : ℤ) : ℝ) + 1 / 2) + ((B : ℝ) - 1 / 2) := by push_cast; ring
  have habs2 : |(z : ℝ)| ≤ |((z - (B : ℤ) : ℤ) : ℝ) + 1 / 2| + ((B : ℝ) - 1 / 2) := by
    have h := abs_add_le (((z - (B : ℤ) : ℤ) : ℝ) + 1 / 2) ((B : ℝ) - 1 / 2)
    rw [← hsub, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 / 2)] at h; exact h
  have hdiv : |(z : ℝ)| / (B : ℝ) ≤
      |((z - (B : ℤ) : ℤ) : ℝ) + 1 / 2| / (B : ℝ) + (1 - 1 / (2 * (B : ℝ))) := by
    have h1 := div_le_div_of_nonneg_right habs2 hBpos.le
    rw [add_div, sub_div, div_self (ne_of_gt hBpos), div_div] at h1
    exact h1
  linarith

private lemma tsum_shift_pair_le {fL fR g h : ℤ → ℝ} (c : ℤ)
    (hL : Summable fL) (hR : Summable fR) (hg : Summable g)
    (hpair : ∀ k : ℤ, fL k + fR k ≤ g k)
    (hh0 : ∀ z : ℤ, 0 ≤ h z) (hh : ∀ z : ℤ, h z ≤ fL z + fR (z - c)) :
    Summable h ∧ ∑' z : ℤ, h z ≤ ∑' k : ℤ, g k := by
  have hRc : Summable (fun z : ℤ => fR (z - c)) := (Equiv.subRight c).summable_iff.mpr hR
  have hsum_h : Summable h := Summable.of_nonneg_of_le hh0 hh (hL.add hRc)
  have hshift : ∑' z : ℤ, fR (z - c) = ∑' k : ℤ, fR k := (Equiv.subRight c).tsum_eq fR
  refine ⟨hsum_h, ?_⟩
  calc ∑' z : ℤ, h z
      ≤ ∑' z : ℤ, (fL z + fR (z - c)) := hsum_h.tsum_le_tsum hh (hL.add hRc)
    _ = (∑' z : ℤ, fL z) + ∑' z : ℤ, fR (z - c) := hL.tsum_add hRc
    _ = (∑' k : ℤ, fL k) + ∑' k : ℤ, fR k := by rw [hshift]
    _ = ∑' k : ℤ, (fL k + fR k) := (hL.tsum_add hR).symm
    _ ≤ ∑' k : ℤ, g k := (hL.add hR).tsum_le_tsum hpair hg

/-- **Half-Integer Weight Transfer Lemma:**
for any `B ≥ 1` and `E : ℤ → ℝ` with summable weighted norm over `x = k + 1/2`,
`∑' z : ℤ, w_1(B, z) * |E(z) - E(z - B)| ≤ 17 * ∑' k : ℤ, (1 + |k + 1/2|/B)⁴ * |E(k)|`. -/
theorem half_integer_weight_transfer {B : ℕ} (hB : 1 ≤ B) (E : ℤ → ℝ)
    (hsum : Summable (fun k : ℤ => (1 + |(k : ℝ) + 1 / 2| / (B : ℝ)) ^ 4 * |E k|)) :
    Summable (fun z : ℤ => w1 (B : ℝ) z * |E z - E (z - (B : ℤ))|) ∧
    ∑' z : ℤ, w1 (B : ℝ) z * |E z - E (z - (B : ℤ))| ≤
      17 * ∑' k : ℤ, (1 + |(k : ℝ) + 1 / 2| / (B : ℝ)) ^ 4 * |E k| := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le one_pos hB1
  have hbase_nn : ∀ k : ℤ, 0 ≤ 1 + 1 / (2 * (B : ℝ)) + |(k : ℝ) + 1 / 2| / (B : ℝ) := fun k => by
    have hd0 : 0 ≤ 1 / (2 * (B : ℝ)) := div_nonneg zero_le_one (mul_nonneg two_pos.le hBpos.le)
    exact add_nonneg (add_nonneg zero_le_one hd0) (div_nonneg (abs_nonneg _) hBpos.le)
  have hbase2_nn : ∀ k : ℤ, 0 ≤ 2 - 1 / (2 * (B : ℝ)) + |(k : ℝ) + 1 / 2| / (B : ℝ) := fun k => by
    have hd1 : 1 / (2 * (B : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    exact add_nonneg (by linarith) (div_nonneg (abs_nonneg _) hBpos.le)
  have hpair_k : ∀ k : ℤ,
      (1 + 1 / (2 * (B : ℝ)) + |(k : ℝ) + 1 / 2| / (B : ℝ)) ^ 4 +
      (2 - 1 / (2 * (B : ℝ)) + |(k : ℝ) + 1 / 2| / (B : ℝ)) ^ 4 ≤
      17 * (1 + |(k : ℝ) + 1 / 2| / (B : ℝ)) ^ 4 := fun k =>
    half_int_weight_pair_le hB1 (div_nonneg (abs_nonneg ((k : ℝ) + 1 / 2)) hBpos.le)
  have hL : Summable (fun z : ℤ => (1 + 1 / (2 * (B : ℝ)) + |(z : ℝ) + 1 / 2| / (B : ℝ)) ^ 4 * |E z|) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (pow_nonneg (hbase_nn z) 4) (abs_nonneg _))
      (fun z => (mul_le_mul_of_nonneg_right
        (le_trans (le_add_of_nonneg_right (pow_nonneg (hbase2_nn z) 4)) (hpair_k z))
        (abs_nonneg (E z))).trans_eq (mul_assoc _ _ _)) (hsum.mul_left 17)
  have hR : Summable (fun k : ℤ => (2 - 1 / (2 * (B : ℝ)) + |(k : ℝ) + 1 / 2| / (B : ℝ)) ^ 4 * |E k|) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (hbase2_nn k) 4) (abs_nonneg _))
      (fun k => (mul_le_mul_of_nonneg_right
        (le_trans (le_add_of_nonneg_left (pow_nonneg (hbase_nn k) 4)) (hpair_k k))
        (abs_nonneg (E k))).trans_eq (mul_assoc _ _ _)) (hsum.mul_left 17)
  have hres := tsum_shift_pair_le (B : ℤ) hL hR (hsum.mul_left 17)
    (fun k => by rw [← add_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hpair_k k) (abs_nonneg _))
    (fun z => mul_nonneg (w1_nonneg hBpos z) (abs_nonneg _))
    (fun z => by
      calc w1 (B : ℝ) z * |E z - E (z - (B : ℤ))|
        ≤ w1 (B : ℝ) z * (|E z| + |E (z - (B : ℤ))|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (w1_nonneg hBpos z)
      _ = w1 (B : ℝ) z * |E z| + w1 (B : ℝ) z * |E (z - (B : ℤ))| := mul_add _ _ _
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (half_int_w1_le_L hBpos z) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (half_int_w1_le_R_nat hB z) (abs_nonneg _)))
  exact ⟨hres.1, hres.2.trans_eq tsum_mul_left⟩

/-! ## 2. Certified Elementary Constants (Unconditional Proofs) -/

/-- Elementary Taylor upper bound for `exp x` valid when `0 ≤ x` and `2 * x ≤ n + 1`. -/
lemma exp_le_taylor_pad {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) (hxn : 2 * x ≤ (n + 1 : ℝ)) :
    Real.exp x ≤ (∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)) +
      2 * (x ^ n / (n.factorial : ℝ)) := by
  have hx : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0, Nat.cast_succ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb := Complex.exp_bound' (x := (x : ℂ)) (n := n) hx
  have hreal : |Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)| ≤
      x ^ n / (n.factorial : ℝ) * 2 := by
    have heq1 : ‖Complex.exp (x : ℂ) - ∑ k ∈ Finset.range n, (x : ℂ) ^ k / (k.factorial : ℂ)‖ =
        |Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)| := by
      have : Complex.exp (x : ℂ) - ∑ k ∈ Finset.range n, (x : ℂ) ^ k / (k.factorial : ℂ) =
          ((Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    have heq2 : ‖(x : ℂ)‖ ^ n / (n.factorial : ℝ) * 2 = x ^ n / (n.factorial : ℝ) * 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
    rw [← heq1, ← heq2]; exact hb
  linarith [(abs_sub_le_iff.mp hreal).1]

/-- Elementary Taylor lower bound `∑_{k=0}^{n-1} x^k / k! ≤ exp x` for all `x ≥ 0`. -/
lemma taylor_sum_le_exp {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx0 n

/-- Helper: continuity of a finite range sum of continuous functions. -/
private lemma continuous_sum_range (n : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous (fun x => ∑ k ∈ Finset.range n, f k x) := by
  induction n with
  | zero => simpa using continuous_const
  | succ m ih =>
    have hrew : (fun x => ∑ k ∈ Finset.range (m + 1), f k x) =
        fun x => (∑ k ∈ Finset.range m, f k x) + f m x := funext fun x => Finset.sum_range_succ _ m
    rw [hrew]; exact ih.add (hf m)

/-- Helper: finite-range linearity of `intervalIntegral` for continuous summands. -/
private lemma intervalIntegral_sum_range {a b : ℝ} (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k, Continuous (f k)) :
    ∫ x in a..b, (∑ k ∈ Finset.range n, f k x) = ∑ k ∈ Finset.range n, ∫ x in a..b, f k x := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (continuous_sum_range m f hf) _ _)
      (Continuous.intervalIntegrable (hf m) _ _), ih]

/-- Alternating Taylor bounds for `exp(-x)` valid unconditionally for ALL `x ≥ 0`:
even partial sums upper-bound `exp(-x)` and odd partial sums lower-bound `exp(-x)`. -/
lemma exp_neg_alternating_bounds (n : ℕ) :
    (∀ x : ℝ, 0 ≤ x →
      if n % 2 = 0 then Real.exp (-x) ≤ ∑ k ∈ Finset.range (n + 1), (-x) ^ k / (k.factorial : ℝ)
      else ∑ k ∈ Finset.range (n + 1), (-x) ^ k / (k.factorial : ℝ) ≤ Real.exp (-x)) := by
  induction n with
  | zero =>
    intro x hx; simpa using hx
  | succ m ih =>
    intro x hx
    let g : ℝ → ℝ := fun t => Real.exp (-t) - ∑ k ∈ Finset.range (m + 2), (-t) ^ k / (k.factorial : ℝ)
    have hderiv : ∀ t : ℝ, HasDerivAt g
        (-(Real.exp (-t) - ∑ k ∈ Finset.range (m + 1), (-t) ^ k / (k.factorial : ℝ))) t := by
      intro t
      have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hs : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (m + 2), (-u) ^ k / (k.factorial : ℝ))
          (-(∑ k ∈ Finset.range (m + 1), (-t) ^ k / (k.factorial : ℝ))) t := by
        have hterm : ∀ k ∈ Finset.range (m + 2),
            HasDerivAt (fun u : ℝ => (-u) ^ k / (k.factorial : ℝ))
              (if k = 0 then 0 else -((-t) ^ (k - 1) / ((k - 1).factorial : ℝ))) t := by
          intro k _
          cases k with
          | zero => simp [hasDerivAt_const]
          | succ j =>
            have hpow : HasDerivAt (fun u : ℝ => (-u) ^ (j + 1))
                (-((j + 1 : ℕ) : ℝ) * (-t) ^ j) t := by
              have h1 := (hasDerivAt_neg t).pow (j + 1)
              have hval : ((j + 1 : ℕ) : ℝ) * (-t) ^ (j + 1 - 1) * (-1) = -((j + 1 : ℕ) : ℝ) * (-t) ^ j := by
                simp only [Nat.add_sub_cancel]; ring
              exact hval ▸ h1
            convert hpow.div_const ((j + 1).factorial : ℝ) using 1
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
            have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
            field_simp [hj1, hjf]
        have hsum := HasDerivAt.fun_sum hterm
        convert hsum using 1
        rw [Finset.sum_range_succ' (f := fun i => if i = 0 then (0 : ℝ) else -((-t) ^ (i - 1) / ((i - 1).factorial : ℝ))) (m + 1)]
        simp [Finset.sum_neg_distrib]
      convert he.sub hs using 1; ring
    have hg0 : g 0 = 0 := by
      dsimp [g]; rw [Finset.sum_range_succ']; simp [pow_succ']
    by_cases hm : m % 2 = 0
    · have hodd : (m + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      have hge0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ -(Real.exp (-t) - ∑ k ∈ Finset.range (m + 1), (-t) ^ k / (k.factorial : ℝ)) := by
        intro t ht
        have := ih t (le_of_lt ht); simp only [hm, ↓reduceIte] at this; linarith
      have hmono : MonotoneOn g (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hderiv t).deriv]; exact hge0 t (by simpa [interior_Ici] using ht))
      have hle := hmono (mem_Ici.mpr le_rfl) hx hx
      dsimp [g] at hle hg0; rw [hg0] at hle; linarith
    · have heven : (m + 1) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte]
      have hle0 : ∀ t ∈ Ioi (0 : ℝ), -(Real.exp (-t) - ∑ k ∈ Finset.range (m + 1), (-t) ^ k / (k.factorial : ℝ)) ≤ 0 := by
        intro t ht
        have := ih t (le_of_lt ht); simp only [hm, ↓reduceIte] at this; linarith
      have hanti : AntitoneOn g (Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hderiv t).deriv]; exact hle0 t (by simpa [interior_Ici] using ht))
      have hle := hanti (mem_Ici.mpr le_rfl) hx hx
      dsimp [g] at hle hg0; rw [hg0] at hle; linarith

lemma exp_neg_ge_odd_taylor {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), (-x) ^ k / (k.factorial : ℝ) ≤ Real.exp (-x) := by
  cases m with
  | zero => simp [(Real.exp_pos (-x)).le]
  | succ j =>
    have h := exp_neg_alternating_bounds (2 * j + 1) x hx
    simp only [show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte] at h
    simpa [show 2 * (j + 1) = 2 * j + 1 + 1 by omega] using h

lemma exp_neg_le_even_taylor {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.exp (-x) ≤ ∑ k ∈ Finset.range (2 * m + 1), (-x) ^ k / (k.factorial : ℝ) := by
  have h := exp_neg_alternating_bounds (2 * m) x hx
  simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte] at h
  exact h

/-- `√π`-free integral formula for `erf(lam * √π)`. -/
lemma erf_mul_sqrt_pi_eq (lam : ℝ) :
    erf (lam * Real.sqrt Real.pi) =
      2 * lam * ∫ u in (0 : ℝ)..1, Real.exp (-(lam ^ 2 * Real.pi) * u ^ 2) := by
  have h1 : erf (lam * Real.sqrt Real.pi) = 2 * ∫ u in (0 : ℝ)..lam, Real.exp (-Real.pi * u ^ 2) := by
    linarith [integral_exp_neg_pi_sq_eq_half_erf lam]
  rw [h1]
  by_cases hl : lam = 0
  · subst hl; simp
  · have hsub := intervalIntegral.integral_comp_mul_right
      (fun v : ℝ => Real.exp (-Real.pi * v ^ 2)) hl (a := (0 : ℝ)) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at hsub
    have hpt : ∀ u : ℝ, Real.exp (-Real.pi * (u * lam) ^ 2) =
        Real.exp (-(lam ^ 2 * Real.pi) * u ^ 2) := fun u => by congr 1; ring
    simp_rw [hpt] at hsub
    rw [hsub]; field_simp [hl]

/-- Exact alternating polynomial lower bound on `erf(lam * √π)` for any `lam ≥ 0, m : ℕ`. -/
lemma erf_mul_sqrt_pi_ge_taylor {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ) :
    2 * lam * ∑ k ∈ Finset.range (2 * m),
      (-(lam ^ 2 * Real.pi)) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) ≤
      erf (lam * Real.sqrt Real.pi) := by
  rw [erf_mul_sqrt_pi_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmono :
      ∫ u in (0 : ℝ)..1,
        ∑ k ∈ Finset.range (2 * m), (-(lam ^ 2 * Real.pi) * u ^ 2) ^ k / (k.factorial : ℝ) ≤
      ∫ u in (0 : ℝ)..1, Real.exp (-(lam ^ 2 * Real.pi) * u ^ 2) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ => ?_
    simpa [neg_mul] using exp_neg_ge_odd_taylor (show 0 ≤ lam ^ 2 * Real.pi * u ^ 2 by positivity) m
  have heval :
      ∫ u in (0 : ℝ)..1,
        ∑ k ∈ Finset.range (2 * m), (-(lam ^ 2 * Real.pi) * u ^ 2) ^ k / (k.factorial : ℝ) =
      ∑ k ∈ Finset.range (2 * m),
        (-(lam ^ 2 * Real.pi)) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
    rw [intervalIntegral_sum_range (2 * m) (fun k u => (-(lam ^ 2 * Real.pi) * u ^ 2) ^ k / (k.factorial : ℝ)) (fun k => by fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpt : ∀ u : ℝ, (-(lam ^ 2 * Real.pi) * u ^ 2) ^ k / (k.factorial : ℝ) =
        ((-(lam ^ 2 * Real.pi)) ^ k / (k.factorial : ℝ)) * u ^ (2 * k) := fun u => by
      rw [mul_pow, ← pow_mul]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast; field_simp; ring
  linarith

/-- Exact alternating polynomial upper bound on `erf(lam * √π)` for any `lam ≥ 0, m : ℕ`. -/
lemma erf_mul_sqrt_pi_le_taylor {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ) :
    erf (lam * Real.sqrt Real.pi) ≤
      2 * lam * ∑ k ∈ Finset.range (2 * m + 1),
        (-(lam ^ 2 * Real.pi)) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
  rw [erf_mul_sqrt_pi_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmono :
      ∫ u in (0 : ℝ)..1, Real.exp (-(lam ^ 2 * Real.pi) * u ^ 2) ≤
      ∫ u in (0 : ℝ)..1,
        ∑ k ∈ Finset.range (2 * m + 1), (-(lam ^ 2 * Real.pi) * u ^ 2) ^ k / (k.factorial : ℝ) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ => ?_
    simpa [neg_mul] using exp_neg_le_even_taylor (show 0 ≤ lam ^ 2 * Real.pi * u ^ 2 by positivity) m
  have heval :
      ∫ u in (0 : ℝ)..1,
        ∑ k ∈ Finset.range (2 * m + 1), (-(lam ^ 2 * Real.pi) * u ^ 2) ^ k / (k.factorial : ℝ) =
      ∑ k ∈ Finset.range (2 * m + 1),
        (-(lam ^ 2 * Real.pi)) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
    rw [intervalIntegral_sum_range (2 * m + 1) (fun k u => (-(lam ^ 2 * Real.pi) * u ^ 2) ^ k / (k.factorial : ℝ)) (fun k => by fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpt : ∀ u : ℝ, (-(lam ^ 2 * Real.pi) * u ^ 2) ^ k / (k.factorial : ℝ) =
        ((-(lam ^ 2 * Real.pi)) ^ k / (k.factorial : ℝ)) * u ^ (2 * k) := fun u => by
      rw [mul_pow, ← pow_mul]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast; field_simp; ring
  linarith

/-- Helper: monotonic alternating Taylor lower bound on `∫_0^1 exp(-a u²) du` when `a ≤ b`. -/
private lemma integral_exp_neg_sq_ge_taylor {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) ≤
      ∫ u in (0 : ℝ)..1, Real.exp (-a * u ^ 2) := by
  have h1 : ∫ u in (0 : ℝ)..1, Real.exp (-b * u ^ 2) ≤ ∫ u in (0 : ℝ)..1, Real.exp (-a * u ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ =>
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have h2 : ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range (2 * m), (-b * u ^ 2) ^ k / (k.factorial : ℝ) ≤
      ∫ u in (0 : ℝ)..1, Real.exp (-b * u ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ => by
      simpa [neg_mul] using exp_neg_ge_odd_taylor (mul_nonneg hb (sq_nonneg u)) m
  have heval : ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range (2 * m), (-b * u ^ 2) ^ k / (k.factorial : ℝ) =
      ∑ k ∈ Finset.range (2 * m), (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
    rw [intervalIntegral_sum_range (2 * m) (fun k u => (-b * u ^ 2) ^ k / (k.factorial : ℝ)) (fun k => by fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpt : ∀ u : ℝ, (-b * u ^ 2) ^ k / (k.factorial : ℝ) = ((-b) ^ k / (k.factorial : ℝ)) * u ^ (2 * k) :=
      fun u => by rw [mul_pow, ← pow_mul]; ring
    simp_rw [hpt]; rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; field_simp; ring
  linarith

/-- Helper: monotonic alternating Taylor upper bound on `∫_0^1 exp(-a u²) du` when `0 ≤ b ≤ a`. -/
private lemma integral_exp_neg_sq_le_taylor {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (m : ℕ) :
    ∫ u in (0 : ℝ)..1, Real.exp (-a * u ^ 2) ≤
      ∑ k ∈ Finset.range (2 * m + 1), (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
  have h1 : ∫ u in (0 : ℝ)..1, Real.exp (-a * u ^ 2) ≤ ∫ u in (0 : ℝ)..1, Real.exp (-b * u ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ =>
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have h2 : ∫ u in (0 : ℝ)..1, Real.exp (-b * u ^ 2) ≤
      ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range (2 * m + 1), (-b * u ^ 2) ^ k / (k.factorial : ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ => by
      simpa [neg_mul] using exp_neg_le_even_taylor (mul_nonneg hb (sq_nonneg u)) m
  have heval : ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range (2 * m + 1), (-b * u ^ 2) ^ k / (k.factorial : ℝ) =
      ∑ k ∈ Finset.range (2 * m + 1), (-b) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
    rw [intervalIntegral_sum_range (2 * m + 1) (fun k u => (-b * u ^ 2) ^ k / (k.factorial : ℝ)) (fun k => by fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpt : ∀ u : ℝ, (-b * u ^ 2) ^ k / (k.factorial : ℝ) = ((-b) ^ k / (k.factorial : ℝ)) * u ^ (2 * k) :=
      fun u => by rw [mul_pow, ← pow_mul]; ring
    simp_rw [hpt]; rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; field_simp; ring
  linarith

/-- Certified rational upper/lower bounds on `cW(1)`. -/
theorem cW_one_bounds :
    (6444 : ℝ) / 10000 ≤ cW 1 ∧ cW 1 ≤ (6444753 : ℝ) / 10000000 := by
  have hpi_lo : (3.14159265 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159266 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  have hlo : (0.98781110 : ℝ) ≤ erf (1 * Real.sqrt Real.pi) := by
    rw [erf_mul_sqrt_pi_eq]
    have h := integral_exp_neg_sq_ge_taylor (a := 1 ^ 2 * Real.pi) (b := 3.14159266)
      (by linarith) (by norm_num) 10
    have hnum : (0.98781110 : ℝ) ≤ 2 * 1 * ∑ k ∈ Finset.range 20,
        (-(3.14159266 : ℝ)) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    linarith
  have hhi : erf (1 * Real.sqrt Real.pi) ≤ (0.987812 : ℝ) := by
    rw [erf_mul_sqrt_pi_eq]
    have h := integral_exp_neg_sq_le_taylor (a := 1 ^ 2 * Real.pi) (b := 3.14159265)
      (by norm_num) (by linarith) 10
    have hnum : 2 * 1 * ∑ k ∈ Finset.range 21,
        (-(3.14159265 : ℝ)) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) ≤ (0.987812 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    linarith
  unfold cW cNorm
  constructor
  · rw [show 2 * (1 / (Real.pi * erf (1 * Real.sqrt Real.pi))) =
        2 / (Real.pi * erf (1 * Real.sqrt Real.pi)) by ring,
      le_div_iff₀ (mul_pos Real.pi_pos (by linarith))]
    nlinarith
  · rw [show 2 * (1 / (Real.pi * erf (1 * Real.sqrt Real.pi))) =
        2 / (Real.pi * erf (1 * Real.sqrt Real.pi)) by ring,
      div_le_iff₀ (mul_pos Real.pi_pos (by linarith))]
    nlinarith

/-- Certified rational upper/lower bounds on `cW(0.35)`. -/
theorem cW_035_bounds :
    (10273 : ℝ) / 10000 ≤ cW (35 / 100) ∧ cW (35 / 100) ≤ (1027325 : ℝ) / 1000000 := by
  have hpi_lo : (3.14159265 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159266 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  have hlo : (0.61968708 : ℝ) ≤ erf ((35 / 100) * Real.sqrt Real.pi) := by
    rw [erf_mul_sqrt_pi_eq]
    have h := integral_exp_neg_sq_ge_taylor (a := (35 / 100 : ℝ) ^ 2 * Real.pi)
      (b := (35 / 100 : ℝ) ^ 2 * 3.14159266) (by nlinarith) (by norm_num) 6
    have hnum : (0.61968708 : ℝ) ≤ 2 * (35 / 100) * ∑ k ∈ Finset.range 12,
        (-((35 / 100 : ℝ) ^ 2 * 3.14159266)) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    linarith
  have hhi : erf ((35 / 100) * Real.sqrt Real.pi) ≤ (0.619688 : ℝ) := by
    rw [erf_mul_sqrt_pi_eq]
    have h := integral_exp_neg_sq_le_taylor (a := (35 / 100 : ℝ) ^ 2 * Real.pi)
      (b := (35 / 100 : ℝ) ^ 2 * 3.14159265) (by norm_num) (by nlinarith) 6
    have hnum : 2 * (35 / 100) * ∑ k ∈ Finset.range 13,
        (-((35 / 100 : ℝ) ^ 2 * 3.14159265)) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ)) ≤ (0.619688 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    linarith
  unfold cW cNorm
  constructor
  · rw [show 2 * (1 / (Real.pi * erf ((35 / 100) * Real.sqrt Real.pi))) =
        2 / (Real.pi * erf ((35 / 100) * Real.sqrt Real.pi)) by ring,
      le_div_iff₀ (mul_pos Real.pi_pos (by linarith))]
    nlinarith
  · rw [show 2 * (1 / (Real.pi * erf ((35 / 100) * Real.sqrt Real.pi))) =
        2 / (Real.pi * erf ((35 / 100) * Real.sqrt Real.pi)) by ring,
      div_le_iff₀ (mul_pos Real.pi_pos (by linarith))]
    nlinarith

/-- Elementary constant `J_s = ∫_{-1/2}^{1/2} exp(2π s²) ds`. -/
noncomputable def Js : ℝ := ∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2)

/-- Elementary constant `J_{s,1} = ∫_{-1/2}^{1/2} |s| exp(2π s²) ds`. -/
noncomputable def Js1 : ℝ := ∫ s in (-(1 / 2) : ℝ)..(1 / 2), |s| * Real.exp (2 * Real.pi * s ^ 2)

/-- Certified rational upper bound `J_s ≤ 1.9001`. -/
theorem Js_le : Js ≤ 19001 / 10000 := by
  unfold Js
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpt : ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      Real.exp (2 * Real.pi * s ^ 2) ≤
        (∑ k ∈ Finset.range 9, (2 * Real.pi * s ^ 2) ^ k / (k.factorial : ℝ)) +
          2 * ((2 * Real.pi * s ^ 2) ^ 9 / ((9 : ℕ).factorial : ℝ)) := by
    intro s hs
    have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
    have h2x : 2 * (2 * Real.pi * s ^ 2) ≤ (9 + 1 : ℝ) := by
      have h1 : 2 * Real.pi * s ^ 2 ≤ 2 * (3.141593 : ℝ) * (1 / 4) := by nlinarith [Real.pi_pos]
      linarith
    exact exp_le_taylor_pad (by positivity) 9 h2x
  have h1 : ∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2) ≤
      ∫ s in (-(1 / 2) : ℝ)..(1 / 2),
        ((∑ k ∈ Finset.range 9, (2 * Real.pi * s ^ 2) ^ k / (k.factorial : ℝ)) +
          2 * ((2 * Real.pi * s ^ 2) ^ 9 / ((9 : ℕ).factorial : ℝ))) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  have hpow_int : ∀ k : ℕ, ∫ s in (-(1 / 2) : ℝ)..(1 / 2), (2 * Real.pi * s ^ 2) ^ k =
      (Real.pi / 2) ^ k / (2 * k + 1 : ℝ) := by
    intro k
    have hrew : ∀ s : ℝ, (2 * Real.pi * s ^ 2) ^ k = (2 * Real.pi) ^ k * s ^ (2 * k) := fun s => by
      rw [mul_pow, ← pow_mul]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hodd : (-(1 / 2 : ℝ)) ^ (2 * k + 1) = -((1 / 2 : ℝ) ^ (2 * k + 1)) := by
      exact (Odd.neg_pow ⟨k, rfl⟩ _)
    rw [hodd]
    have hhalf : (1 / 2 : ℝ) ^ (2 * k + 1) - -((1 / 2 : ℝ) ^ (2 * k + 1)) = (1 / 4 : ℝ) ^ k := by
      rw [sub_neg_eq_add, ← two_mul, pow_succ', ← mul_assoc]; norm_num
      rw [show (1 / 2 : ℝ) ^ (2 * k) = ((1 / 2 : ℝ) ^ 2) ^ k by rw [pow_mul]]
      norm_num
    rw [hhalf, ← mul_div_assoc, ← mul_pow]
    push_cast; congr 2; ring
  have heval : ∫ s in (-(1 / 2) : ℝ)..(1 / 2),
      ((∑ k ∈ Finset.range 9, (2 * Real.pi * s ^ 2) ^ k / (k.factorial : ℝ)) +
        2 * ((2 * Real.pi * s ^ 2) ^ 9 / ((9 : ℕ).factorial : ℝ))) =
      (∑ k ∈ Finset.range 9, (Real.pi / 2) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ))) +
        2 * ((Real.pi / 2) ^ 9 / (((9 : ℕ).factorial : ℝ) * (2 * 9 + 1 : ℝ))) := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral_sum_range 9 (fun k s => (2 * Real.pi * s ^ 2) ^ k / (k.factorial : ℝ)) (fun k => by fun_prop)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_div, hpow_int k]; field_simp
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, hpow_int 9]; push_cast; field_simp
  have hmono_pi :
      (∑ k ∈ Finset.range 9, (Real.pi / 2) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ))) +
        2 * ((Real.pi / 2) ^ 9 / (((9 : ℕ).factorial : ℝ) * (2 * 9 + 1 : ℝ))) ≤
      (∑ k ∈ Finset.range 9, ((3.141593 : ℝ) / 2) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ))) +
        2 * (((3.141593 : ℝ) / 2) ^ 9 / (((9 : ℕ).factorial : ℝ) * (2 * 9 + 1 : ℝ))) := by
    refine add_le_add (Finset.sum_le_sum fun k _ => ?_) ?_
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity)
    · exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 9) (by positivity))
        (by norm_num)
  have hnum : (∑ k ∈ Finset.range 9, ((3.141593 : ℝ) / 2) ^ k / ((k.factorial : ℝ) * (2 * k + 1 : ℝ))) +
        2 * (((3.141593 : ℝ) / 2) ^ 9 / (((9 : ℕ).factorial : ℝ) * (2 * 9 + 1 : ℝ))) ≤
      19001 / 10000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  linarith

/-- Exact closed form `J_{s,1} = (exp(π/2) - 1) / (2π)` and certified bound `≤ 0.6065`. -/
theorem Js1_eq_and_le :
    Js1 = (Real.exp (Real.pi / 2) - 1) / (2 * Real.pi) ∧ Js1 ≤ 6065 / 10000 := by
  have heq : Js1 = (Real.exp (Real.pi / 2) - 1) / (2 * Real.pi) := by
    unfold Js1
    have hsplit : ∫ s in (-(1 / 2) : ℝ)..(1 / 2), |s| * Real.exp (2 * Real.pi * s ^ 2) =
        (∫ s in (-(1 / 2) : ℝ)..(0 : ℝ), |s| * Real.exp (2 * Real.pi * s ^ 2)) +
        (∫ s in (0 : ℝ)..(1 / 2), |s| * Real.exp (2 * Real.pi * s ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    have hsym : ∫ s in (-(1 / 2) : ℝ)..(0 : ℝ), |s| * Real.exp (2 * Real.pi * s ^ 2) =
        ∫ s in (0 : ℝ)..(1 / 2), |s| * Real.exp (2 * Real.pi * s ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (f := fun s : ℝ => |s| * Real.exp (2 * Real.pi * s ^ 2))
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      simp only [neg_zero, abs_neg, neg_sq] at h
      exact h.symm
    have hpos : ∫ s in (0 : ℝ)..(1 / 2), |s| * Real.exp (2 * Real.pi * s ^ 2) =
        (Real.exp (Real.pi / 2) - 1) / (4 * Real.pi) := by
      have hcongr : ∫ s in (0 : ℝ)..(1 / 2), |s| * Real.exp (2 * Real.pi * s ^ 2) =
          ∫ s in (0 : ℝ)..(1 / 2), s * Real.exp (2 * Real.pi * s ^ 2) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
          rw [abs_of_nonneg hs.1]
      rw [hcongr]
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ => Real.exp (2 * Real.pi * t ^ 2) / (4 * Real.pi))
            (s * Real.exp (2 * Real.pi * s ^ 2)) s := fun s _ => by
        have hpoly : HasDerivAt (fun t : ℝ => 2 * Real.pi * t ^ 2) (4 * Real.pi * s) s := by
          convert (hasDerivAt_pow 2 s).const_mul (2 * Real.pi) using 1; ring
        convert hpoly.exp.div_const (4 * Real.pi) using 1
        field_simp [Real.pi_ne_zero]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num; ring_nf
    rw [hsplit, hsym, hpos]; field_simp [Real.pi_ne_zero]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hexp_ub : Real.exp (Real.pi / 2) ≤
      (∑ k ∈ Finset.range 10, ((3.141593 : ℝ) / 2) ^ k / (k.factorial : ℝ)) +
        2 * (((3.141593 : ℝ) / 2) ^ 10 / ((10 : ℕ).factorial : ℝ)) := by
    refine (exp_le_taylor_pad (by positivity) 10 (by linarith)).trans ?_
    refine add_le_add (Finset.sum_le_sum fun k _ => ?_) ?_
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity)
    · exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 10) (by positivity))
        (by norm_num)
  have hnum : (∑ k ∈ Finset.range 10, ((3.141593 : ℝ) / 2) ^ k / (k.factorial : ℝ)) +
        2 * (((3.141593 : ℝ) / 2) ^ 10 / ((10 : ℕ).factorial : ℝ)) ≤ 4.810500 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have hnum_le : Real.exp (Real.pi / 2) ≤ 4.810500 := hexp_ub.trans hnum
  rw [div_le_iff₀ (mul_pos two_pos Real.pi_pos)]
  nlinarith

/-- Certified rational upper bound `exp(-π) ≤ 0.043215`. -/
lemma exp_neg_pi_le : Real.exp (-Real.pi) ≤ 43215 / 1000000 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hsum : ∑ k ∈ Finset.range 14, (3.141592 : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp Real.pi := by
    calc ∑ k ∈ Finset.range 14, (3.141592 : ℝ) ^ k / (k.factorial : ℝ)
        ≤ ∑ k ∈ Finset.range 14, Real.pi ^ k / (k.factorial : ℝ) :=
          Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num) hpi_lo.le k) (by positivity)
      _ ≤ Real.exp Real.pi := taylor_sum_le_exp Real.pi_pos.le 14
  have hnum : (23.1401 : ℝ) ≤ ∑ k ∈ Finset.range 14, (3.141592 : ℝ) ^ k / (k.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  nlinarith

/-- Certified rational upper bound `exp(-4π) ≤ 4 × 10⁻⁶`. -/
lemma exp_neg_four_pi_le : Real.exp (-(4 * Real.pi)) ≤ 4 / 1000000 := by
  have heq : Real.exp (-(4 * Real.pi)) = (Real.exp (-Real.pi)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq]
  have h := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_le 4
  exact h.trans (by norm_num)

/-- Elementary `l_tail` upper bound: `1 + ∑_{l=2}^∞ l⁴ e^{-4π(l-1)} ≤ 1.0001`. -/
noncomputable def lTailConst : ℝ :=
  1 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(4 * Real.pi) * ((k + 1 : ℕ) : ℝ))

theorem lTailConst_le : lTailConst ≤ 10001 / 10000 := by
  unfold lTailConst
  have hlin : ∀ k : ℕ, (k + 2 : ℕ) ≤ 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; omega
  have hpoly : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 ≤ 16 * (16 : ℝ) ^ k := by
    intro k
    have hk : ((k + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlin k
    calc ((k + 2 : ℕ) : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (k + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) hk 4
      _ = ((2 : ℝ) * (2 : ℝ) ^ k) ^ 4 := by congr 1; rw [pow_succ']
      _ = 16 * (16 : ℝ) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 4, pow_mul]; norm_num
  set r : ℝ := 16 * (4 / 1000000 : ℝ)
  have hdom : Summable (fun k : ℕ => 16 * (4 / 1000000 : ℝ) * r ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(4 * Real.pi) * ((k + 1 : ℕ) : ℝ)) ≤
      16 * (4 / 1000000 : ℝ) * r ^ k := by
    intro k
    have hexp : Real.exp (-(4 * Real.pi) * ((k + 1 : ℕ) : ℝ)) ≤ (4 / 1000000 : ℝ) ^ (k + 1) := by
      rw [mul_comm, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_four_pi_le (k + 1)
    calc ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(4 * Real.pi) * ((k + 1 : ℕ) : ℝ))
        ≤ (16 * (16 : ℝ) ^ k) * (4 / 1000000 : ℝ) ^ (k + 1) :=
          mul_le_mul (hpoly k) hexp (Real.exp_pos _).le (by positivity)
      _ = 16 * (4 / 1000000 : ℝ) * r ^ k := by
          dsimp [r]; rw [pow_succ', mul_pow]; ring
  have hsum : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(4 * Real.pi) * ((k + 1 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle hdom
  have hts : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(4 * Real.pi) * ((k + 1 : ℕ) : ℝ)) ≤
      16 * (4 / 1000000 : ℝ) * (1 - r)⁻¹ := by
    refine (hsum.tsum_le_tsum hle hdom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hnum : 16 * (4 / 1000000 : ℝ) * (1 - r)⁻¹ ≤ 1 / 10000 := by dsimp [r]; norm_num
  linarith

/-- Certified universal constant `K_gauss ≤ 13.177`, defined using the exact Gaussian moments
`I_k^(π)` and unimodal peaks `M_k^(π) = (k / (2πe))^(k/2)`. -/
noncomputable def Ipi (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => 1 / Real.pi
  | 2 => 1 / (2 * Real.pi)
  | 3 => 1 / (Real.pi ^ 2)
  | 4 => 3 / (4 * Real.pi ^ 2)
  | _ => 0

noncomputable def Mpi (k : ℕ) : ℝ :=
  if k = 0 then 1 else ((k : ℝ) / (2 * Real.pi * Real.exp 1)) ^ ((k : ℝ) / 2)

noncomputable def Kgauss : ℝ :=
  ∑ k ∈ Finset.range 5, (Nat.choose 4 k : ℝ) * ((3 / 2 : ℝ) ^ (4 - k)) *
    (Ipi k + (if k = 0 then (1 : ℝ) else 2) * Mpi k / 16)

theorem Kgauss_le : Kgauss ≤ 13177 / 1000 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpe : (17.0794 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by nlinarith
  have hM1 : Mpi 1 ≤ 0.2420 := by
    unfold Mpi; norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [show (Real.exp 1)⁻¹ * (Real.pi⁻¹ * (1 / 2)) = 1 / (2 * Real.pi * Real.exp 1) by ring,
      div_le_iff₀ (by positivity)]; linarith
  have hM2 : Mpi 2 ≤ 0.1172 := by
    unfold Mpi; norm_num
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hM3 : Mpi 3 ≤ 0.0737 := by
    unfold Mpi; norm_num
    have hpe3 : (17.0794 : ℝ) ^ 3 ≤ (2 * Real.pi * Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hpe 3
    have hsq : ((3 : ℝ) / (2 * Real.pi * Real.exp 1)) ^ (3 : ℝ) ≤ (0.0737 : ℝ) ^ 2 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        div_le_iff₀ (by positivity)]
      have hnum : (3 : ℝ) ^ 3 ≤ (0.0737 : ℝ) ^ 2 * (17.0794 : ℝ) ^ 3 := by norm_num
      nlinarith
    have hr : (((3 : ℝ) / (2 * Real.pi * Real.exp 1)) ^ ((3 : ℝ) / 2)) ^ 2 =
        ((3 : ℝ) / (2 * Real.pi * Real.exp 1)) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hbase_nn : 0 ≤ ((3 : ℝ) / (2 * Real.pi * Real.exp 1)) ^ ((3 : ℝ) / 2) := by positivity
    nlinarith
  have hM4 : Mpi 4 ≤ 0.0549 := by
    unfold Mpi; norm_num
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hpe2 : (17.0794 : ℝ) ^ 2 ≤ (2 * Real.pi * Real.exp 1) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hpe 2
    have hnum : (4 : ℝ) ^ 2 ≤ (0.0549 : ℝ) * (17.0794 : ℝ) ^ 2 := by norm_num
    nlinarith
  unfold Kgauss
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Ipi]
  have hI1' : Real.pi⁻¹ ≤ (3.141592 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpi_lo.le
  have hI3' : (Real.pi ^ 2)⁻¹ ≤ ((3.141592 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hpi_lo.le 2)
  have hI4 : 3 / (4 * Real.pi ^ 2) ≤ 3 / (4 * (3.141592 : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hM0 : Mpi 0 = 1 := by unfold Mpi; simp
  rw [hM0]; norm_num [Nat.choose]; linarith

/-- Certified universal constant `C_{al,sum} ≤ 1.058` and `K_{al,pref} = 2 C_{al,sum} l_tail ≤ 2.115`. -/
noncomputable def I2pi (k : ℕ) : ℝ :=
  match k with
  | 0 => 1 / Real.sqrt 2
  | 1 => 1 / (2 * Real.pi)
  | 2 => 1 / (4 * Real.pi * Real.sqrt 2)
  | 3 => 1 / (4 * Real.pi ^ 2)
  | 4 => 3 / (16 * Real.pi ^ 2 * Real.sqrt 2)
  | _ => 0

noncomputable def M2pi (k : ℕ) : ℝ :=
  if k = 0 then 1 else ((k : ℝ) / (4 * Real.pi * Real.exp 1)) ^ ((k : ℝ) / 2)

noncomputable def CalSum : ℝ :=
  ∑ k ∈ Finset.range 5, (Nat.choose 4 k : ℝ) *
    (I2pi k + (if k = 0 then (1 : ℝ) else 2) * M2pi k / 16) / (3 : ℝ) ^ k

noncomputable def KalPref : ℝ := 2 * CalSum * lTailConst

theorem CalSum_le : CalSum ≤ 10572 / 10000 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hsq2_lo : (1.414213 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpe : (34.1589 : ℝ) ≤ 4 * Real.pi * Real.exp 1 := by nlinarith
  have hM1 : M2pi 1 ≤ 0.17115 := by
    unfold M2pi; norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [show (Real.exp 1)⁻¹ * (Real.pi⁻¹ * (1 / 4)) = 1 / (4 * Real.pi * Real.exp 1) by ring,
      div_le_iff₀ (by positivity)]; linarith
  have hM2 : M2pi 2 ≤ 0.05856 := by
    unfold M2pi; norm_num; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hM3 : M2pi 3 ≤ 0.0261 := by
    unfold M2pi; norm_num
    have hpe3 : (34.1589 : ℝ) ^ 3 ≤ (4 * Real.pi * Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hpe 3
    have hsq : ((3 : ℝ) / (4 * Real.pi * Real.exp 1)) ^ (3 : ℝ) ≤ (0.0261 : ℝ) ^ 2 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        div_le_iff₀ (by positivity)]
      have hnum : (3 : ℝ) ^ 3 ≤ (0.0261 : ℝ) ^ 2 * (34.1589 : ℝ) ^ 3 := by norm_num
      nlinarith
    have hr : (((3 : ℝ) / (4 * Real.pi * Real.exp 1)) ^ ((3 : ℝ) / 2)) ^ 2 =
        ((3 : ℝ) / (4 * Real.pi * Real.exp 1)) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hbase_nn : 0 ≤ ((3 : ℝ) / (4 * Real.pi * Real.exp 1)) ^ ((3 : ℝ) / 2) := by positivity
    nlinarith
  have hM4 : M2pi 4 ≤ 0.01372 := by
    unfold M2pi; norm_num
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hpe2 : (34.1589 : ℝ) ^ 2 ≤ (4 * Real.pi * Real.exp 1) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hpe 2
    have hnum : (4 : ℝ) ^ 2 ≤ (0.01372 : ℝ) * (34.1589 : ℝ) ^ 2 := by norm_num
    nlinarith
  unfold CalSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, I2pi]
  have hI0 : (Real.sqrt 2)⁻¹ ≤ (1.414213 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq2_lo.le
  have hI1 : Real.pi⁻¹ * (1 / 2) ≤ (3.141592 : ℝ)⁻¹ * (1 / 2) := by
    gcongr
  have hI2 : (Real.sqrt 2)⁻¹ * (Real.pi⁻¹ * (1 / 4)) ≤ (1.414213 : ℝ)⁻¹ * ((3.141592 : ℝ)⁻¹ * (1 / 4)) := by
    gcongr
  have hI3 : (Real.pi ^ 2)⁻¹ * (1 / 4) ≤ ((3.141592 : ℝ) ^ 2)⁻¹ * (1 / 4) := by gcongr
  have hI4 : 3 / (16 * Real.pi ^ 2 * Real.sqrt 2) ≤ 3 / (16 * (3.141592 : ℝ) ^ 2 * 1.414213) := by
    gcongr
  have hM0 : M2pi 0 = 1 := by unfold M2pi; simp
  rw [hM0]; norm_num [Nat.choose]; linarith

theorem KalPref_le : KalPref ≤ 2115 / 1000 := by
  unfold KalPref
  have h1 : CalSum ≤ 10572 / 10000 := CalSum_le
  have h2 := lTailConst_le
  have hCnn : 0 ≤ CalSum := by
    unfold CalSum
    refine Finset.sum_nonneg fun k _ => ?_
    have : 0 ≤ I2pi k := by
      rcases k with _ | _ | _ | _ | _ | k <;> simp [I2pi] <;> positivity
    have : 0 ≤ M2pi k := by unfold M2pi; split_ifs <;> positivity
    split_ifs <;> positivity
  have hlnn : 0 ≤ lTailConst := by
    unfold lTailConst
    exact add_nonneg zero_le_one (tsum_nonneg (L := SummationFilter.unconditional ℕ) fun k : ℕ =>
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (Real.exp_pos _).le)
  nlinarith

/-- Certified Piece-3 alias constants `p_{3,dir} ≤ 0.01921`, `p_{3,al} ≤ 4.23502`, `K_{p3} ≤ 23.03`. -/
noncomputable def p3DirConst : ℝ :=
  (4 / 9 : ℝ) * Real.exp (-Real.pi) / (1 - Real.exp (1 / 4 - 3 * Real.pi))

noncomputable def p3AlConst : ℝ :=
  4 / ((1 - Real.exp (1 / 4 - Real.pi)) * (1 - Real.exp (1 / 2 - 4 * Real.pi)))

noncomputable def Kp3 : ℝ := 17 * (p3DirConst + p3AlConst) / Real.pi

lemma exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 1.2841 := by
  have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 1 / 4) 6 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith

theorem p3DirConst_le : p3DirConst ≤ 1921 / 100000 := by
  unfold p3DirConst
  have he1 := exp_neg_pi_le
  have he3 : Real.exp (1 / 4 - 3 * Real.pi) ≤ 0.00011 := by
    have : Real.exp (1 / 4 - 3 * Real.pi) = Real.exp (1 / 4) * (Real.exp (-Real.pi)) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this]
    have h1 := exp_quarter_le
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le he1 3
    have hm := mul_le_mul h1 h2 (pow_nonneg (Real.exp_pos _).le 3) (by norm_num)
    norm_num at hm; linarith
  rw [div_le_iff₀ (by linarith)]; linarith

theorem p3AlConst_le : p3AlConst ≤ 423505 / 100000 := by
  unfold p3AlConst
  have he1 := exp_neg_pi_le
  have hq := exp_quarter_le
  have hA : Real.exp (1 / 4 - Real.pi) ≤ 0.055493 := by
    have : Real.exp (1 / 4 - Real.pi) = Real.exp (1 / 4) * Real.exp (-Real.pi) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [this]
    have hm := mul_le_mul hq he1 (Real.exp_pos _).le (by norm_num)
    norm_num at hm; linarith
  have hB : Real.exp (1 / 2 - 4 * Real.pi) ≤ 0.000007 := by
    have : Real.exp (1 / 2 - 4 * Real.pi) = (Real.exp (1 / 4)) ^ 2 * Real.exp (-(4 * Real.pi)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this]
    have hq2 := pow_le_pow_left₀ (Real.exp_pos _).le hq 2
    have he4 := exp_neg_four_pi_le
    nlinarith
  rw [div_le_iff₀ (by nlinarith)]; nlinarith

theorem Kp3_le : Kp3 ≤ 2303 / 100 := by
  unfold Kp3
  have h1 := p3DirConst_le
  have h2 := p3AlConst_le
  have hpi := Real.pi_gt_d6
  rw [div_le_iff₀ Real.pi_pos]; nlinarith

/-- Certified universal Piece-3 weight constant `C_{3,w}^{univ} ≤ 1.728`. -/
noncomputable def p3WUniv : ℝ :=
  4 * ∑' j : ℕ, 1 / (2 * Real.pi * ((j : ℝ) + 1 / 2) ^ 2) *
    Real.exp (-Real.pi * ((j : ℝ) + 1 / 2) ^ 2 / 2)

theorem p3WUniv_le : p3WUniv ≤ 1728 / 1000 := by
  unfold p3WUniv
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hexp_half : Real.exp (-Real.pi / 2) ≤ 0.2079 := by
    have h2 : Real.exp (Real.pi / 2) ≥ ∑ k ∈ Finset.range 10, (3.141592 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
      refine (Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by linarith) k) (by positivity)).trans
        (taylor_sum_le_exp (by positivity) 10)
    have hnum : (4.8104 : ℝ) ≤ ∑ k ∈ Finset.range 10, (3.141592 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num [Nat.factorial]
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_iff₀ (Real.exp_pos _)]; nlinarith
  have hexp_eighth : Real.exp (-Real.pi / 8) ≤ 0.6753 := by
    have h4 : (Real.exp (-Real.pi / 8)) ^ 4 = Real.exp (-Real.pi / 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-Real.pi / 8)), sq_nonneg ((Real.exp (-Real.pi / 8)) ^ 2 - 0.6753 ^ 2),
      Real.exp_pos (-Real.pi / 8)]
  set f : ℕ → ℝ := fun j => 1 / (2 * Real.pi * ((j : ℝ) + 1 / 2) ^ 2) *
    Real.exp (-Real.pi * ((j : ℝ) + 1 / 2) ^ 2 / 2)
  have hf_nn : ∀ j, 0 ≤ f j := fun j => by dsimp [f]; positivity
  -- Split off j = 0, 1, 2 and bound tail j >= 3 by geometric series in exp(-π/2)
  have h0 : f 0 ≤ 0.42992 := by
    dsimp [f]; norm_num
    rw [show -(Real.pi * (1 / 4 : ℝ)) / 2 = -Real.pi / 8 by ring]
    have hinv : Real.pi⁻¹ ≤ (3.141592 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpi_lo.le
    have h1 := mul_le_mul hinv hexp_eighth (Real.exp_pos _).le (by norm_num)
    norm_num at h1 ⊢; linarith
  have h1 : f 1 ≤ 0.00207 := by
    dsimp [f]; norm_num
    rw [show -(Real.pi * (9 / 4 : ℝ)) / 2 = -Real.pi / 2 + -Real.pi / 2 + -Real.pi / 8 by ring,
      Real.exp_add, Real.exp_add]
    have hinv : Real.pi⁻¹ ≤ (3.141592 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpi_lo.le
    have he : Real.exp (-Real.pi / 2) * Real.exp (-Real.pi / 2) * Real.exp (-Real.pi / 8) ≤
        0.2079 * 0.2079 * 0.6753 :=
      mul_le_mul (mul_le_mul hexp_half hexp_half (Real.exp_pos _).le (by norm_num))
        hexp_eighth (Real.exp_pos _).le (by norm_num)
    have h2 := mul_le_mul hinv he (by positivity) (by norm_num)
    norm_num at h2 ⊢; linarith
  have htail_le : ∀ k : ℕ, f (k + 2) ≤ 0.000003 * (0.2079 : ℝ) ^ k := by
    intro k
    dsimp [f]
    have hsq_ge : (k : ℝ) + 6 ≤ (((k + 2 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hexp : Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) + 1 / 2) ^ 2 / 2) ≤
        (Real.exp (-Real.pi / 2)) ^ (k + 6) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_left hsq_ge (div_nonneg Real.pi_pos.le two_pos.le)
      push_cast at hm ⊢; ring_nf at hm ⊢; linarith
    have he2 : (Real.exp (-Real.pi / 2)) ^ (k + 6) ≤ (0.2079 : ℝ) ^ 6 * (0.2079 : ℝ) ^ k := by
      calc (Real.exp (-Real.pi / 2)) ^ (k + 6)
          ≤ (0.2079 : ℝ) ^ (k + 6) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half (k + 6)
        _ = (0.2079 : ℝ) ^ 6 * (0.2079 : ℝ) ^ k := by rw [pow_add, mul_comm]
    have hden : 2 * 3.141592 * (25 / 4 : ℝ) ≤ 2 * Real.pi * (((k + 2 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
      have h5 : (5 / 2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 1 / 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h25 : (25 / 4 : ℝ) ≤ (((k + 2 : ℕ) : ℝ) + 1 / 2) ^ 2 := by nlinarith
      nlinarith
    calc 1 / (2 * Real.pi * (((k + 2 : ℕ) : ℝ) + 1 / 2) ^ 2) *
          Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) + 1 / 2) ^ 2 / 2)
        ≤ 1 / (2 * 3.141592 * (25 / 4)) * ((0.2079 : ℝ) ^ 6 * (0.2079 : ℝ) ^ k) :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) hden) (hexp.trans he2) (Real.exp_pos _).le (by norm_num)
      _ ≤ 0.000003 * (0.2079 : ℝ) ^ k := by
          have : 1 / (2 * 3.141592 * (25 / 4 : ℝ)) * (0.2079 : ℝ) ^ 6 ≤ 0.000003 := by norm_num
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.2079) k]
  have hdom_tail : Summable (fun k : ℕ => 0.000003 * (0.2079 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_tail : Summable (fun k : ℕ => f (k + 2)) :=
    Summable.of_nonneg_of_le (fun k => hf_nn (k + 2)) htail_le hdom_tail
  have hsum_f : Summable f := (summable_nat_add_iff 2).mp hsum_tail
  have hsplit : ∑' j : ℕ, f j = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
    have := hsum_f.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at this
    linarith
  have ht_ub : ∑' k : ℕ, f (k + 2) ≤ 0.000003 * (1 - 0.2079 : ℝ)⁻¹ := by
    refine (hsum_tail.tsum_le_tsum htail_le hdom_tail).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  rw [hsplit]
  norm_num at ht_ub
  linarith

/-- Helper: shifted discrete sum of a function nonincreasing on `[α, ∞)` is bounded by
`g α + B * ∫_0^∞ g`. -/
lemma antitone_shift_sum_le {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    {B : ℝ} (hB : 0 < B) {α : ℝ} (hα : 0 ≤ α)
    (hanti : AntitoneOn g (Ici α)) (hint : IntegrableOn g (Ici 0)) :
    Summable (fun n : ℕ => g ((n : ℝ) / B + α)) ∧
    ∑' n : ℕ, g ((n : ℝ) / B + α) ≤ g α + B * ∫ x in Ici (0 : ℝ), g x := by
  have hstep : ∀ n : ℕ, g (((n + 1 : ℕ) : ℝ) / B + α) ≤
      B * ∫ x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g x := by
    intro n
    have ha : (n : ℝ) / B + α ≤ ((n + 1 : ℕ) : ℝ) / B + α := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith [div_le_div_of_nonneg_right this hB.le]
    have hlen : (((n + 1 : ℕ) : ℝ) / B + α) - ((n : ℝ) / B + α) = 1 / B := by
      push_cast; field_simp [ne_of_gt hB]; ring
    have hconst : ∫ _x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α),
        g (((n + 1 : ℕ) : ℝ) / B + α) ≤
        ∫ x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g x := by
      refine intervalIntegral.integral_mono_on ha intervalIntegrable_const ?_ ?_
      · exact (hint.mono_set (fun x hx => by
          rw [uIcc_of_le ha] at hx
          exact le_trans (add_nonneg (div_nonneg (Nat.cast_nonneg n) hB.le) hα) hx.1)).intervalIntegrable
      · intro x hx
        have hnα : α ≤ (n : ℝ) / B + α := by linarith [div_nonneg (Nat.cast_nonneg n) hB.le]
        exact hanti (le_trans hnα hx.1) (le_trans hnα ha) hx.2
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at hconst
    calc g (((n + 1 : ℕ) : ℝ) / B + α)
        = B * ((1 / B) * g (((n + 1 : ℕ) : ℝ) / B + α)) := by field_simp [ne_of_gt hB]
      _ ≤ B * ∫ x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g x :=
          mul_le_mul_of_nonneg_left hconst hB.le
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, g (((n + 1 : ℕ) : ℝ) / B + α) ≤
      B * ∫ x in Ici (0 : ℝ), g x := by
    intro N
    calc ∑ n ∈ Finset.range N, g (((n + 1 : ℕ) : ℝ) / B + α)
        ≤ ∑ n ∈ Finset.range N, B * ∫ x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g x :=
          Finset.sum_le_sum fun n _ => hstep n
      _ = B * ∑ n ∈ Finset.range N, ∫ x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g x := by
          rw [Finset.mul_sum]
      _ = B * ∫ x in α..((N : ℝ) / B + α), g x := by
          congr 1
          induction N with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            have ha1 : α ≤ (m : ℝ) / B + α := by linarith [div_nonneg (Nat.cast_nonneg m) hB.le]
            have ha2 : (m : ℝ) / B + α ≤ ((m + 1 : ℕ) : ℝ) / B + α := by
              push_cast; linarith [div_le_div_of_nonneg_right (by linarith : (m : ℝ) ≤ m + 1) hB.le]
            exact intervalIntegral.integral_add_adjacent_intervals
              (hint.mono_set (fun x hx => by rw [uIcc_of_le ha1] at hx; exact le_trans hα hx.1)).intervalIntegrable
              (hint.mono_set (fun x hx => by rw [uIcc_of_le ha2] at hx; exact le_trans (le_trans hα ha1) hx.1)).intervalIntegrable
      _ ≤ B * ∫ x in Ici (0 : ℝ), g x := by
          refine mul_le_mul_of_nonneg_left ?_ hB.le
          rw [intervalIntegral.integral_of_le (by linarith [div_nonneg (Nat.cast_nonneg N) hB.le])]
          exact setIntegral_mono_set hint (Filter.Eventually.of_forall hg0)
            (Filter.Eventually.of_forall fun x hx => le_trans hα hx.1.le)
  have hsum_s : Summable (fun n : ℕ => g (((n + 1 : ℕ) : ℝ) / B + α)) :=
    summable_of_sum_range_le (fun n => hg0 _) hpart
  have hsum : Summable (fun n : ℕ => g ((n : ℝ) / B + α)) :=
    (summable_nat_add_iff (f := fun n : ℕ => g ((n : ℝ) / B + α)) 1).mp hsum_s
  refine ⟨hsum, ?_⟩
  have hsp := hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, zero_add] at hsp
  have hts : ∑' n : ℕ, g (((n + 1 : ℕ) : ℝ) / B + α) ≤ B * ∫ x in Ici (0 : ℝ), g x :=
    Real.tsum_le_of_sum_range_le (fun n => hg0 _) hpart
  linarith

/-- One-sided unimodal sum bound: if `g ≥ 0` is nondecreasing on `[0, r₀]` and nonincreasing on `[r₀, ∞)`,
then `∑' n : ℕ, g(n/B + α) ≤ 2 g(r₀) + B ∫_0^∞ g` for every `α ≥ 0, B > 0`. -/
lemma unimodal_nat_sum_le {g : ℝ → ℝ} {r0 : ℝ} (hr0 : 0 ≤ r0)
    (hg0 : ∀ x, 0 ≤ g x)
    (hmono : MonotoneOn g (Icc 0 r0))
    (hanti : AntitoneOn g (Ici r0))
    (hint : IntegrableOn g (Ici 0))
    {B : ℝ} (hB : 0 < B) {α : ℝ} (hα : 0 ≤ α) :
    Summable (fun n : ℕ => g ((n : ℝ) / B + α)) ∧
    ∑' n : ℕ, g ((n : ℝ) / B + α) ≤ 2 * g r0 + B * ∫ x in Ici (0 : ℝ), g x := by
  by_cases hαr : r0 ≤ α
  · have h := antitone_shift_sum_le hg0 hB hα (hanti.mono fun x hx => le_trans hαr hx) hint
    have hgα : g α ≤ g r0 := hanti (mem_Ici.mpr le_rfl) hαr hαr
    exact ⟨h.1, by linarith [h.2, hg0 r0]⟩
  · push Not at hαr
    let m : ℕ := Nat.floor (B * (r0 - α))
    have hm_le : (m : ℝ) / B + α ≤ r0 := by
      have hfl : (m : ℝ) ≤ B * (r0 - α) := Nat.floor_le (by nlinarith)
      have hdiv : (m : ℝ) / B ≤ r0 - α := (div_le_iff₀ hB).mpr (by linarith)
      linarith
    have hm1_gt : r0 < ((m + 1 : ℕ) : ℝ) / B + α := by
      have : B * (r0 - α) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast; rw [← sub_lt_iff_lt_add]; exact (lt_div_iff₀ hB).mpr (by linarith)
    have hleft_pt : ∀ n : ℕ, n < m → g ((n : ℝ) / B + α) ≤
        B * ∫ x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g x := by
      intro n hn
      have ha : (n : ℝ) / B + α ≤ ((n + 1 : ℕ) : ℝ) / B + α := by
        push_cast; linarith [div_le_div_of_nonneg_right (by linarith : (n : ℝ) ≤ n + 1) hB.le]
      have hr : ((n + 1 : ℕ) : ℝ) / B + α ≤ r0 := by
        have : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
        exact le_trans (by linarith [div_le_div_of_nonneg_right this hB.le]) hm_le
      have hlen : (((n + 1 : ℕ) : ℝ) / B + α) - ((n : ℝ) / B + α) = 1 / B := by
        push_cast; field_simp [ne_of_gt hB]; ring
      have hc : ∫ _x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g ((n : ℝ) / B + α) ≤
          ∫ x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g x :=
        intervalIntegral.integral_mono_on ha intervalIntegrable_const
          (hint.mono_set (fun x hx => by rw [uIcc_of_le ha] at hx; exact le_trans (by positivity) hx.1)).intervalIntegrable
          fun x hx => hmono ⟨by positivity, le_trans ha hr⟩ ⟨le_trans (by positivity) hx.1, le_trans hx.2 hr⟩ hx.1
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at hc
      calc g ((n : ℝ) / B + α) = B * ((1 / B) * g ((n : ℝ) / B + α)) := by field_simp [ne_of_gt hB]
        _ ≤ B * ∫ x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g x := mul_le_mul_of_nonneg_left hc hB.le
    have hleft_sum : ∑ n ∈ Finset.range m, g ((n : ℝ) / B + α) ≤
        B * ∫ x in Icc (0 : ℝ) r0, g x := by
      calc ∑ n ∈ Finset.range m, g ((n : ℝ) / B + α)
          ≤ B * ∑ n ∈ Finset.range m, ∫ x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g x := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n hn => hleft_pt n (Finset.mem_range.mp hn)
        _ = B * ∫ x in α..((m : ℝ) / B + α), g x := by
            congr 1
            have hcat : ∀ k : ℕ, k ≤ m →
                ∑ n ∈ Finset.range k, ∫ x in ((n : ℝ) / B + α)..(((n + 1 : ℕ) : ℝ) / B + α), g x =
                  ∫ x in α..((k : ℝ) / B + α), g x := by
              intro k hk
              induction k with
              | zero => simp
              | succ j ih =>
                rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
                have ha1 : α ≤ (j : ℝ) / B + α := by linarith [div_nonneg (Nat.cast_nonneg j) hB.le]
                have ha2 : (j : ℝ) / B + α ≤ ((j + 1 : ℕ) : ℝ) / B + α := by
                  push_cast; linarith [div_le_div_of_nonneg_right (by linarith : (j : ℝ) ≤ j + 1) hB.le]
                exact intervalIntegral.integral_add_adjacent_intervals
                  (hint.mono_set (fun x hx => by rw [uIcc_of_le ha1] at hx; exact le_trans hα hx.1)).intervalIntegrable
                  (hint.mono_set (fun x hx => by rw [uIcc_of_le ha2] at hx; exact le_trans (le_trans hα ha1) hx.1)).intervalIntegrable
            exact hcat m le_rfl
        _ ≤ B * ∫ x in Icc (0 : ℝ) r0, g x := by
            refine mul_le_mul_of_nonneg_left ?_ hB.le
            rw [intervalIntegral.integral_of_le (by linarith [div_nonneg (Nat.cast_nonneg m) hB.le])]
            exact setIntegral_mono_set (hint.mono_set Icc_subset_Ici_self)
              (Filter.Eventually.of_forall hg0)
              (Filter.Eventually.of_forall fun x hx => ⟨le_trans hα hx.1.le, le_trans hx.2 hm_le⟩)
    have hright_step : ∀ n : ℕ, g (((n + (m + 2) : ℕ) : ℝ) / B + α) ≤
        B * ∫ x in (((n + (m + 1) : ℕ) : ℝ) / B + α)..(((n + (m + 2) : ℕ) : ℝ) / B + α), g x := by
      intro n
      have hge : r0 ≤ ((n + (m + 1) : ℕ) : ℝ) / B + α := by
        have : ((m + 1 : ℕ) : ℝ) ≤ ((n + (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n + (m + 1))
        linarith [div_le_div_of_nonneg_right this hB.le]
      have ha : ((n + (m + 1) : ℕ) : ℝ) / B + α ≤ ((n + (m + 2) : ℕ) : ℝ) / B + α := by
        have : ((n + (m + 1) : ℕ) : ℝ) ≤ ((n + (m + 2) : ℕ) : ℝ) := by exact_mod_cast (by omega : n + (m + 1) ≤ n + (m + 2))
        linarith [div_le_div_of_nonneg_right this hB.le]
      have hlen : (((n + (m + 2) : ℕ) : ℝ) / B + α) - (((n + (m + 1) : ℕ) : ℝ) / B + α) = 1 / B := by
        push_cast; field_simp [ne_of_gt hB]; ring
      have hc : ∫ _x in (((n + (m + 1) : ℕ) : ℝ) / B + α)..(((n + (m + 2) : ℕ) : ℝ) / B + α),
          g (((n + (m + 2) : ℕ) : ℝ) / B + α) ≤
          ∫ x in (((n + (m + 1) : ℕ) : ℝ) / B + α)..(((n + (m + 2) : ℕ) : ℝ) / B + α), g x :=
        intervalIntegral.integral_mono_on ha intervalIntegrable_const
          (hint.mono_set (fun x hx => by rw [uIcc_of_le ha] at hx; exact le_trans (by positivity) hx.1)).intervalIntegrable
          fun x hx => hanti (le_trans hge hx.1) (le_trans hge ha) hx.2
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at hc
      calc g (((n + (m + 2) : ℕ) : ℝ) / B + α)
          = B * ((1 / B) * g (((n + (m + 2) : ℕ) : ℝ) / B + α)) := by field_simp [ne_of_gt hB]
        _ ≤ B * ∫ x in (((n + (m + 1) : ℕ) : ℝ) / B + α)..(((n + (m + 2) : ℕ) : ℝ) / B + α), g x :=
            mul_le_mul_of_nonneg_left hc hB.le
    have hright_part : ∀ N : ℕ, ∑ n ∈ Finset.range N, g (((n + (m + 2) : ℕ) : ℝ) / B + α) ≤
        B * ∫ x in Ioi r0, g x := by
      intro N
      have hge0 : r0 ≤ ((m + 1 : ℕ) : ℝ) / B + α := le_of_lt hm1_gt
      calc ∑ n ∈ Finset.range N, g (((n + (m + 2) : ℕ) : ℝ) / B + α)
          ≤ B * ∑ n ∈ Finset.range N,
              ∫ x in (((n + (m + 1) : ℕ) : ℝ) / B + α)..(((n + (m + 2) : ℕ) : ℝ) / B + α), g x := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ => hright_step n
        _ = B * ∫ x in (((m + 1 : ℕ) : ℝ) / B + α)..(((N + (m + 1) : ℕ) : ℝ) / B + α), g x := by
            congr 1; induction N with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih]
              have ha1 : ((m + 1 : ℕ) : ℝ) / B + α ≤ ((k + (m + 1) : ℕ) : ℝ) / B + α := by
                have : ((m + 1 : ℕ) : ℝ) ≤ ((k + (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ k + (m + 1))
                linarith [div_le_div_of_nonneg_right this hB.le]
              have ha2 : ((k + (m + 1) : ℕ) : ℝ) / B + α ≤ ((k + (m + 2) : ℕ) : ℝ) / B + α := by
                have : ((k + (m + 1) : ℕ) : ℝ) ≤ ((k + (m + 2) : ℕ) : ℝ) := by exact_mod_cast (by omega : k + (m + 1) ≤ k + (m + 2))
                linarith [div_le_div_of_nonneg_right this hB.le]
              rw [show k + 1 + (m + 1) = k + (m + 2) by omega]
              exact intervalIntegral.integral_add_adjacent_intervals
                (hint.mono_set (fun x hx => by rw [uIcc_of_le ha1] at hx; exact le_trans (le_trans hr0 hge0) hx.1)).intervalIntegrable
                (hint.mono_set (fun x hx => by rw [uIcc_of_le ha2] at hx; exact le_trans (le_trans hr0 (le_trans hge0 ha1)) hx.1)).intervalIntegrable
        _ ≤ B * ∫ x in Ioi r0, g x := by
            refine mul_le_mul_of_nonneg_left ?_ hB.le
            have hle_end : ((m + 1 : ℕ) : ℝ) / B + α ≤ ((N + (m + 1) : ℕ) : ℝ) / B + α := by
              have : ((m + 1 : ℕ) : ℝ) ≤ ((N + (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ N + (m + 1))
              linarith [div_le_div_of_nonneg_right this hB.le]
            rw [intervalIntegral.integral_of_le hle_end]
            exact setIntegral_mono_set (hint.mono_set fun x hx => le_trans hr0 hx.le)
              (Filter.Eventually.of_forall hg0)
              (Filter.Eventually.of_forall fun x hx => lt_of_le_of_lt hge0 hx.1)
    have hsum_r := summable_of_sum_range_le (fun n => hg0 _) hright_part
    have hsum : Summable (fun n : ℕ => g ((n : ℝ) / B + α)) :=
      (summable_nat_add_iff (m + 2)).mp hsum_r
    refine ⟨hsum, ?_⟩
    have hsp := hsum.sum_add_tsum_nat_add (m + 2)
    have hsp2 : ∑ n ∈ Finset.range (m + 2), g ((n : ℝ) / B + α) =
        (∑ n ∈ Finset.range m, g ((n : ℝ) / B + α)) + g ((m : ℝ) / B + α) + g (((m + 1 : ℕ) : ℝ) / B + α) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hgm : g ((m : ℝ) / B + α) ≤ g r0 := hmono ⟨by positivity, hm_le⟩ ⟨hr0, le_rfl⟩ hm_le
    have hgm1 : g (((m + 1 : ℕ) : ℝ) / B + α) ≤ g r0 := hanti (le_refl r0) hm1_gt.le hm1_gt.le
    have hts_r : ∑' n : ℕ, g (((n + (m + 2) : ℕ) : ℝ) / B + α) ≤ B * ∫ x in Ioi r0, g x :=
      Real.tsum_le_of_sum_range_le (fun n => hg0 _) hright_part
    have hsplit_int : (∫ x in Icc (0 : ℝ) r0, g x) + (∫ x in Ioi r0, g x) = ∫ x in Ici (0 : ℝ), g x := by
      have hu : Icc (0 : ℝ) r0 ∪ Ioi r0 = Ici (0 : ℝ) := by
        ext x; simp only [mem_union, mem_Icc, mem_Ioi, mem_Ici]
        exact ⟨fun h => h.elim And.left (fun hx => le_trans hr0 hx.le),
          fun hx => (le_or_gt x r0).elim (fun h => Or.inl ⟨hx, h⟩) Or.inr⟩
      rw [← hu, ← setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (mem_Icc.mp h1).2 (mem_Ioi.mp h2))
        measurableSet_Ioi (hint.mono_set Icc_subset_Ici_self) (hint.mono_set fun _ hx => le_trans hr0 hx.le)]
    have hsum_int : B * (∫ x in Icc (0 : ℝ) r0, g x) + B * (∫ x in Ioi r0, g x) = B * ∫ x in Ici (0 : ℝ), g x := by
      rw [← mul_add, hsplit_int]
    linarith

/-! ## 3. Piece 1: Exact `H0_hat`, Poisson Aliasing, Truncation, and Closed-Form Schedule -/

/-- Piece-1 inner kernel `S(α) = ∫_{-1/2}^{1/2} exp(2π s²) cos(2π α s) ds`. -/
noncomputable def SKernel (alpha : ℝ) : ℝ :=
  ∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2) * Real.cos (2 * Real.pi * alpha * s)

lemma abs_SKernel_le_Js (alpha : ℝ) : |SKernel alpha| ≤ Js := by
  unfold SKernel Js
  calc |∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2) * Real.cos (2 * Real.pi * alpha * s)|
      ≤ ∫ s in (-(1 / 2) : ℝ)..(1 / 2), |Real.exp (2 * Real.pi * s ^ 2) * Real.cos (2 * Real.pi * alpha * s)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)

/-- Piece-1 Fourier transform `H0_hat(ω̃) = π C_norm(λ) ∫_{-g_0}^{g_0} exp(-π(ω̃-η)²) S(η - 2ω̃) dη`. -/
noncomputable def H0Hat (lam om : ℝ) : ℝ :=
  let g0 := Real.sqrt 2 * lam
  Real.pi * cNorm lam * ∫ eta in (-g0)..g0,
    Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om)

/-- **Unconditional Gaussian tail bound on `H0_hat`:**
for all `λ > 0` and `|ω̃| > g_0 = √2 λ`,
`|H0_hat(ω̃)| ≤ J_s · C_norm(λ) / (2 (|ω̃| - g_0)) · exp(-π (|ω̃| - g_0)²)`. -/
theorem abs_H0Hat_tail_le {lam om : ℝ} (hlam : 0 < lam) (hom : Real.sqrt 2 * lam < |om|) :
    |H0Hat lam om| ≤
      Js * cNorm lam / (2 * (|om| - Real.sqrt 2 * lam)) *
        Real.exp (-Real.pi * (|om| - Real.sqrt 2 * lam) ^ 2) := by
  set g0 := Real.sqrt 2 * lam
  set a := |om| - g0
  have ha : 0 < a := sub_pos.mpr hom
  have hg0 : 0 < g0 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hlam
  have hdist : ∀ eta ∈ Icc (-g0) g0, a ≤ |om - eta| := fun eta he => by
    have heabs : |eta| ≤ g0 := abs_le.mpr he
    have := abs_sub_abs_le_abs_sub om eta; linarith
  have hgauss_int : ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) ≤
      Real.exp (-Real.pi * a ^ 2) / (2 * Real.pi * a) := by
    have h1 : ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) ≤
        ∫ u in Ioi a, Real.exp (-Real.pi * u ^ 2) := by
      rcases le_or_gt 0 om with hpos | hneg
      · rw [show a = om - g0 by dsimp [a]; rw [abs_of_nonneg hpos]]
        have hlo : om - g0 ≤ om + g0 := by linarith
        have heq_s : ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) =
            ∫ u in (om - g0)..(om + g0), Real.exp (-Real.pi * u ^ 2) := by
          have h := intervalIntegral.integral_comp_sub_left
            (fun u : ℝ => Real.exp (-Real.pi * u ^ 2)) om (a := -g0) (b := g0)
          simpa [sub_neg_eq_add] using h
        rw [heq_s, intervalIntegral.integral_of_le hlo]
        exact setIntegral_mono_set (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun _ hu => hu.1)
      · rw [show a = -om - g0 by dsimp [a]; rw [abs_of_neg hneg]]
        have hlo : -om - g0 ≤ -om + g0 := by linarith
        have heq_s : ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) =
            ∫ u in (-om - g0)..(-om + g0), Real.exp (-Real.pi * u ^ 2) := by
          have h1' : ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) =
              ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (eta + (-om)) ^ 2) :=
            intervalIntegral.integral_congr fun eta _ => by congr 2; ring
          rw [h1']
          have hsh := intervalIntegral.integral_comp_add_right
            (f := fun u : ℝ => Real.exp (-Real.pi * u ^ 2)) (-om) (a := -g0) (b := g0)
          rw [show -g0 + (-om) = -om - g0 by ring, show g0 + (-om) = -om + g0 by ring] at hsh
          exact hsh
        rw [heq_s, intervalIntegral.integral_of_le hlo]
        exact setIntegral_mono_set (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun _ hu => hu.1)
    have h2 : ∫ u in Ioi a, Real.exp (-Real.pi * u ^ 2) ≤
        Real.exp (-Real.pi * a ^ 2) / (2 * Real.pi * a) := by
      have hdom : IntegrableOn (fun u : ℝ => (u / a) * Real.exp (-Real.pi * u ^ 2)) (Ioi a) := by
        refine integrableOn_Ioi_deriv_of_nonneg (a := a)
          (g := fun u : ℝ => -Real.exp (-Real.pi * u ^ 2) / (2 * Real.pi * a))
          (g' := fun u : ℝ => (u / a) * Real.exp (-Real.pi * u ^ 2)) (l := 0)
          (Continuous.continuousWithinAt (by fun_prop))
          (fun u _ => by
            have hp : HasDerivAt (fun s : ℝ => -Real.pi * s ^ 2) (-2 * Real.pi * u) u := by
              convert (hasDerivAt_pow 2 u).const_mul (-Real.pi) using 1; ring
            convert (hp.exp.neg).div_const (2 * Real.pi * a) using 1
            field_simp [Real.pi_ne_zero, ne_of_gt ha])
          (fun u hu => mul_nonneg (div_nonneg (le_of_lt (lt_trans ha hu)) ha.le) (Real.exp_pos _).le)
          (by
            have hsq : Filter.Tendsto (fun T : ℝ => T ^ 2) Filter.atTop Filter.atTop := by
              simpa [pow_two] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
            simpa using ((Real.tendsto_exp_atBot.comp
              (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) hsq)).neg).div_const (2 * Real.pi * a))
      have heval : ∫ u in Ioi a, (u / a) * Real.exp (-Real.pi * u ^ 2) =
          Real.exp (-Real.pi * a ^ 2) / (2 * Real.pi * a) := by
        have ht := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hdom Filter.tendsto_id
        have ht' : Filter.Tendsto (fun T : ℝ => ∫ u in a..T, (u / a) * Real.exp (-Real.pi * u ^ 2))
            Filter.atTop (nhds (Real.exp (-Real.pi * a ^ 2) / (2 * Real.pi * a))) := by
          have h0 : Filter.Tendsto (fun T : ℝ =>
              (Real.exp (-Real.pi * a ^ 2) - Real.exp (-Real.pi * T ^ 2)) / (2 * Real.pi * a))
              Filter.atTop (nhds (Real.exp (-Real.pi * a ^ 2) / (2 * Real.pi * a))) := by
            have hsq : Filter.Tendsto (fun T : ℝ => T ^ 2) Filter.atTop Filter.atTop := by
              simpa [pow_two] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
            simpa using (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
              (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) hsq))).div_const (2 * Real.pi * a)
          refine h0.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop a] with T _
          have hd : ∀ u ∈ Set.uIcc a T,
              HasDerivAt (fun s : ℝ => -Real.exp (-Real.pi * s ^ 2) / (2 * Real.pi * a))
                ((u / a) * Real.exp (-Real.pi * u ^ 2)) u := fun u _ => by
            have hp : HasDerivAt (fun s : ℝ => -Real.pi * s ^ 2) (-2 * Real.pi * u) u := by
              convert (hasDerivAt_pow 2 u).const_mul (-Real.pi) using 1; ring
            convert (hp.exp.neg).div_const (2 * Real.pi * a) using 1
            field_simp [Real.pi_ne_zero, ne_of_gt ha]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
        exact tendsto_nhds_unique ht ht'
      calc ∫ u in Ioi a, Real.exp (-Real.pi * u ^ 2)
          ≤ ∫ u in Ioi a, (u / a) * Real.exp (-Real.pi * u ^ 2) :=
            setIntegral_mono_on (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn hdom
              measurableSet_Ioi fun u hu => by
                have hu1 : 1 ≤ u / a := (one_le_div ha).mpr (le_of_lt hu)
                simpa using mul_le_mul_of_nonneg_right hu1 (Real.exp_pos _).le
        _ = Real.exp (-Real.pi * a ^ 2) / (2 * Real.pi * a) := heval
    exact h1.trans h2
  unfold H0Hat
  rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos (cNorm_pos hlam))]
  have hScont : Continuous SKernel := by
    unfold SKernel
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Real.exp (2 * Real.pi * p.2 ^ 2) * Real.cos (2 * Real.pi * p.1 * p.2)) _ _
  have hcont_int : Continuous (fun eta : ℝ =>
      Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om)) :=
    (Real.continuous_exp.comp (by fun_prop)).mul (hScont.comp (by fun_prop))
  have habs : |∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om)| ≤
      Js * ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) := by
    calc |∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om)|
        ≤ ∫ eta in (-g0)..g0, |Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om)| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ eta in (-g0)..g0, Js * Real.exp (-Real.pi * (om - eta) ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hcont_int.abs.intervalIntegrable _ _)
            ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _)
            fun eta _ => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_SKernel_le_Js _) (Real.exp_pos _).le
      _ = Js * ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) :=
          intervalIntegral.integral_const_mul _ _
  calc Real.pi * cNorm lam * |∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om)|
      ≤ Real.pi * cNorm lam * (Js * (Real.exp (-Real.pi * a ^ 2) / (2 * Real.pi * a))) :=
        mul_le_mul_of_nonneg_left (habs.trans (mul_le_mul_of_nonneg_left hgauss_int
          (by unfold Js; exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (Real.exp_pos _).le)))
          (mul_pos Real.pi_pos (cNorm_pos hlam)).le
    _ = Js * cNorm lam / (2 * a) * Real.exp (-Real.pi * a ^ 2) := by
        field_simp [Real.pi_ne_zero, ne_of_gt ha]

/-- Exact completed-square identity for the Piece-1 Poisson alias (all `ℓ ∈ ℤ`). -/
lemma piece1_alias_square_eq (u lT s : ℝ) :
    -Real.pi * u ^ 2 - Real.pi * (u - lT - 2 * s) ^ 2 + 2 * Real.pi * s ^ 2 =
      -2 * Real.pi * (u - lT / 2 - s) ^ 2 - (Real.pi / 2) * lT ^ 2 - 2 * Real.pi * lT * s := by
  ring

/-- Piece-1 alias exponent lower bound for `|ℓ| = 1` and `|ℓ| ≥ 2` with `T̃ = 1 + √(1 + 2L₁/π)`. -/
lemma piece1_alias_exp_ge {L1 Ttilde s : ℝ} (hL1 : 0 < L1)
    (hT : Ttilde = 1 + Real.sqrt (1 + 2 * L1 / Real.pi))
    (hs : |s| ≤ 1 / 2) {ell : ℤ} (hell : ell ≠ 0) :
    let lT := (ell : ℝ) * Ttilde
    L1 + 4 * Real.pi * ((ell.natAbs : ℝ) - 1) ≤ (Real.pi / 2) * lT ^ 2 + 2 * Real.pi * lT * s := by
  dsimp only
  have hT_gt2 : 2 < Ttilde := by
    rw [hT]; have : 1 < Real.sqrt (1 + 2 * L1 / Real.pi) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith [div_pos (mul_pos two_pos hL1) Real.pi_pos]
    linarith
  have hT_eq : (Real.pi / 2) * Ttilde * (Ttilde - 2) = L1 := by
    rw [hT]
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + 2 * L1 / Real.pi by positivity)
    have hdiff : (1 + Real.sqrt (1 + 2 * L1 / Real.pi)) * (1 + Real.sqrt (1 + 2 * L1 / Real.pi) - 2) =
        (Real.sqrt (1 + 2 * L1 / Real.pi)) ^ 2 - 1 := by ring
    rw [mul_assoc, hdiff, hsq]; field_simp [Real.pi_ne_zero]; ring
  set n : ℕ := ell.natAbs
  have hn_eq : (n : ℝ) = |(ell : ℝ)| := by simp [n, Nat.cast_natAbs, Int.cast_abs]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hell)
  have hshift : (Real.pi / 2) * (n : ℝ) * Ttilde * ((n : ℝ) * Ttilde - 2) ≤
      (Real.pi / 2) * ((ell : ℝ) * Ttilde) ^ 2 + 2 * Real.pi * ((ell : ℝ) * Ttilde) * s := by
    have hsq_eq : ((ell : ℝ) * Ttilde) ^ 2 = ((n : ℝ) * Ttilde) ^ 2 := by
      rw [mul_pow, mul_pow, hn_eq, sq_abs]
    have hlin : -((n : ℝ) * Ttilde) ≤ 2 * ((ell : ℝ) * Ttilde) * s := by
      have h1 : |2 * ((ell : ℝ) * Ttilde) * s| ≤ (n : ℝ) * Ttilde := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_mul, abs_of_pos (by linarith : 0 < Ttilde), ← hn_eq]
        have hpos : 0 ≤ (n : ℝ) * Ttilde := by positivity
        nlinarith
      linarith [(abs_le.mp h1).1]
    rw [hsq_eq]; nlinarith [Real.pi_pos]
  have hgap : L1 + 4 * Real.pi * ((n : ℝ) - 1) ≤
      (Real.pi / 2) * (n : ℝ) * Ttilde * ((n : ℝ) * Ttilde - 2) := by
    have hfact : (Real.pi / 2) * (n : ℝ) * Ttilde * ((n : ℝ) * Ttilde - 2) - L1 =
        (Real.pi / 2) * Ttilde * ((n : ℝ) - 1) * (((n : ℝ) + 1) * Ttilde - 2) := by
      rw [← hT_eq]; ring
    have hinner : 0 ≤ ((n : ℝ) - 1) * (((n : ℝ) + 1) * Ttilde - 2) - 2 * Ttilde * ((n : ℝ) - 1) := by
      by_cases hn_eq1 : n = 1
      · simp [hn_eq1]
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        have hnm1 : 0 ≤ (n : ℝ) - 1 := by linarith
        have hpos : 0 ≤ ((n : ℝ) - 1) * Ttilde - 2 := by nlinarith
        nlinarith
    have ht2 : 4 ≤ Ttilde ^ 2 := by nlinarith
    have hnm1 : 0 ≤ (n : ℝ) - 1 := by linarith
    have hmul : 4 * Real.pi * ((n : ℝ) - 1) ≤
        (Real.pi / 2) * Ttilde * ((n : ℝ) - 1) * (((n : ℝ) + 1) * Ttilde - 2) := by
      calc 4 * Real.pi * ((n : ℝ) - 1) = (Real.pi / 2) * 8 * ((n : ℝ) - 1) := by ring
        _ ≤ (Real.pi / 2) * (2 * Ttilde ^ 2) * ((n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ 2 * Ttilde ^ 2)
                (div_nonneg Real.pi_pos.le two_pos.le)) hnm1
        _ = (Real.pi / 2) * Ttilde * (2 * Ttilde * ((n : ℝ) - 1)) := by ring
        _ ≤ (Real.pi / 2) * Ttilde * (((n : ℝ) - 1) * (((n : ℝ) + 1) * Ttilde - 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (div_nonneg Real.pi_pos.le two_pos.le) (by linarith))
        _ = (Real.pi / 2) * Ttilde * ((n : ℝ) - 1) * (((n : ℝ) + 1) * Ttilde - 2) := by ring
    linarith
  exact hgap.trans hshift

/-- Closed-form Piece-1 schedule definitions matching `REPORT.md` Section 3.1. -/
noncomputable def piece1Kalias (lam : ℝ) : ℝ :=
  (2115 / 1000 : ℝ) * (2 * Real.pi * (Real.sqrt 2 * lam) * cNorm lam)

noncomputable def piece1L1_0 (B eps1 lam : ℝ) : ℝ :=
  max (Real.log (B / eps1) + Real.log (8 * piece1Kalias lam))
    (Real.log (B / eps1) + Real.log (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam))

noncomputable def piece1L1 (B eps1 lam : ℝ) : ℝ :=
  let Lbase := Real.log (B / eps1)
  let L10 := piece1L1_0 B eps1 lam
  max (Lbase + Real.log (8 * piece1Kalias lam) + 4 * Real.log (3 + Real.sqrt L10))
    (Lbase + Real.log (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam / Lbase))

noncomputable def piece1TuTilde (B eps1 lam : ℝ) : ℝ :=
  1 + Real.sqrt (1 + 2 * piece1L1 B eps1 lam / Real.pi)

noncomputable def piece1hTilde (B eps1 lam : ℝ) : ℝ :=
  1 / piece1TuTilde B eps1 lam

noncomputable def piece1Mom (B eps1 lam : ℝ) : ℕ :=
  Nat.ceil (piece1TuTilde B eps1 lam * (Real.sqrt 2 * lam + Real.sqrt (piece1L1 B eps1 lam / Real.pi)))

noncomputable def piece1NCoarse (B eps1 lam : ℝ) : ℕ :=
  2 * piece1Mom B eps1 lam + 1

/-- Piece-1 coefficient quadrature tolerance `δ_{1,c} = ε₁ / (16 (2 M_ω + 1) K_gauss B)`. -/
noncomputable def piece1CoeffTol (B eps1 lam : ℝ) : ℝ :=
  eps1 / (16 * (piece1NCoarse B eps1 lam : ℝ) * (13177 / 1000) * B)

private lemma exp_415_le_6375 : Real.exp (4.15 : ℝ) ≤ 63.75 := by
  have h1 : Real.exp 4.15 = Real.exp 1 ^ 3 * Real.exp 1.15 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [h1]
  have he3 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
  have he0 : Real.exp 1.15 ≤ 3.159 := by
    have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 1.15) 8 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    norm_num [Nat.factorial] at h; linarith
  calc Real.exp 1 ^ 3 * Real.exp 1.15 ≤ (2.7182818286 : ℝ) ^ 3 * 3.159 :=
        mul_le_mul he3 he0 (Real.exp_pos _).le (by norm_num)
    _ ≤ 63.75 := by norm_num

private lemma exp_317_le_2392 : Real.exp (3.17 : ℝ) ≤ 23.92 := by
  have h1 : Real.exp 3.17 = Real.exp 1 ^ 3 * Real.exp 0.17 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [h1]
  have he3 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
  have he0 : Real.exp 0.17 ≤ 1.186 := by
    have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.17) 5 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    norm_num [Nat.factorial] at h; linarith
  calc Real.exp 1 ^ 3 * Real.exp 0.17 ≤ (2.7182818286 : ℝ) ^ 3 * 1.186 :=
        mul_le_mul he3 he0 (Real.exp_pos _).le (by norm_num)
    _ ≤ 23.92 := by norm_num

private lemma exp_177_le_588 : Real.exp (7.08 / 4 : ℝ) ≤ 5.88 := by
  have h1 : Real.exp (7.08 / 4) = Real.exp 1 * Real.exp 0.77 := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1]
  have he0 : Real.exp 0.77 ≤ 2.160 := by
    have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.77) 8 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    norm_num [Nat.factorial] at h; linarith
  calc Real.exp 1 * Real.exp 0.77 ≤ 2.7182818286 * 2.160 :=
        mul_le_mul Real.exp_one_lt_d9.le he0 (Real.exp_pos _).le (by norm_num)
    _ ≤ 5.88 := by norm_num

/-- **Unconditional Piece-1 Schedule Theorem:**
for ALL `B ≥ 16`, `ε₁ ∈ (0, 1/4]`, and `λ ∈ (0, 1]`, the closed-form schedule satisfies:
1. `L1_0 > 7.33 > 4`, `L1 ≤ 2π L1_0`, and `2 + T̃/2 ≤ 3 + √L1_0` (complete non-circularity);
2. `L1 ≥ 14.30` and `h̃ = 1 / T̃ ≤ 240/1000 < 1/4`;
3. `err_{1,alias} ≤ ε₁/8`, `err_{1,trunc} ≤ ε₁/16`, `err_{1,quad} ≤ ε₁/16`, total `err₁ ≤ ε₁/4`,
   and coefficient weight perturbation `≤ ε₁ / (16 · 13.177)`. -/
theorem piece1_schedule_bounds {B eps1 lam : ℝ}
    (hB : 16 ≤ B) (heps0 : 0 < eps1) (heps1 : eps1 ≤ 1 / 4)
    (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1) :
    let L10 := piece1L1_0 B eps1 lam
    let L1 := piece1L1 B eps1 lam
    let Tt := piece1TuTilde B eps1 lam
    let ht := piece1hTilde B eps1 lam
    let M := piece1Mom B eps1 lam
    let alias_ub := KalPref * (2 * Real.pi * (Real.sqrt 2 * lam) * cNorm lam) *
      B * (2 + Tt / 2) ^ 4 * Real.exp (-L1)
    let trunc_ub := Kgauss * Js * cNorm lam / (2 * L1) * B * Real.exp (-L1)
    let quad_ub := (piece1NCoarse B eps1 lam : ℝ) * piece1CoeffTol B eps1 lam * (Kgauss * B)
    let w_pert := (piece1NCoarse B eps1 lam : ℝ) * piece1CoeffTol B eps1 lam
    4 < L10 ∧
    L1 ≤ 2 * Real.pi * L10 ∧
    2 + Tt / 2 ≤ 3 + Real.sqrt L10 ∧
    14.30 ≤ L1 ∧
    ht ≤ 240 / 1000 ∧
    ht < 1 / 4 ∧
    Real.sqrt 2 * lam < (M : ℝ) * ht ∧
    alias_ub ≤ eps1 / 8 ∧
    trunc_ub ≤ eps1 / 16 ∧
    quad_ub ≤ eps1 / 16 ∧
    w_pert ≤ eps1 / (16 * (13177 / 1000)) ∧
    alias_ub + trunc_ub + quad_ub ≤ eps1 / 4 := by
  dsimp only
  have hBpos : 0 < B := by linarith
  have hc_pos : 0 < cNorm lam := cNorm_pos hlam0
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq2_lo : (1.414213 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlamc : 1 / (2 * Real.pi) ≤ lam * cNorm lam := lam_mul_cNorm_ge hlam0
  have hKal_lo : (2115 / 1000 : ℝ) * Real.sqrt 2 ≤ piece1Kalias lam := by
    unfold piece1Kalias
    have h1 : Real.sqrt 2 ≤ 2 * Real.pi * (Real.sqrt 2 * lam) * cNorm lam := by
      have : 2 * Real.pi * (Real.sqrt 2 * lam) * cNorm lam =
          Real.sqrt 2 * (2 * Real.pi * (lam * cNorm lam)) := by ring
      rw [this]
      have : 1 ≤ 2 * Real.pi * (lam * cNorm lam) := by
        have := mul_le_mul_of_nonneg_left hlamc (mul_pos two_pos Real.pi_pos).le
        have hsimp : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp [Real.pi_ne_zero]
        linarith
      nlinarith
    nlinarith
  have h8Kal_lo : (23.92 : ℝ) ≤ 8 * piece1Kalias lam := by linarith
  have hKal_pos : 0 < piece1Kalias lam := by linarith
  have hB_eps : (64 : ℝ) ≤ B / eps1 := by rw [le_div_iff₀ heps0]; nlinarith
  have hlog_Beps : (4.15 : ℝ) ≤ Real.log (B / eps1) := by
    have := Real.log_le_log (Real.exp_pos _) (le_trans exp_415_le_6375 (show (63.75 : ℝ) ≤ B / eps1 by linarith))
    rwa [Real.log_exp] at this
  have hlog_8Kal : (3.17 : ℝ) ≤ Real.log (8 * piece1Kalias lam) := by
    have := Real.log_le_log (Real.exp_pos _) (exp_317_le_2392.trans h8Kal_lo)
    rwa [Real.log_exp] at this
  have hlog_b2 : (4.15 : ℝ) ≤ Real.log (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam) := by
    have hc_lo : 1 / Real.pi ≤ cNorm lam := one_div_pi_le_cNorm hlam0
    have hval_lo : (63.75 : ℝ) ≤ 8 * (13177 / 1000) * (19001 / 10000) * cNorm lam := by
      have h1 : 8 * (13177 / 1000) * (19001 / 10000) * (1 / Real.pi) ≤
          8 * (13177 / 1000) * (19001 / 10000) * cNorm lam := by gcongr
      have h2 : (63.75 : ℝ) ≤ 8 * (13177 / 1000) * (19001 / 10000) * (1 / Real.pi) := by
        rw [mul_one_div, le_div_iff₀ Real.pi_pos]; linarith
      linarith
    have := Real.log_le_log (Real.exp_pos _) (exp_415_le_6375.trans hval_lo)
    rwa [Real.log_exp] at this
  have hL10_ge : (8.30 : ℝ) ≤ piece1L1_0 B eps1 lam := by
    unfold piece1L1_0; exact le_trans (by linarith) (le_max_right _ _)
  have hL10_gt4 : (4 : ℝ) < piece1L1_0 B eps1 lam := by linarith
  have hL10_pos : 0 < piece1L1_0 B eps1 lam := by linarith
  have hsqrt_L10_ge : (2.88 : ℝ) ≤ Real.sqrt (piece1L1_0 B eps1 lam) := by
    rw [Real.le_sqrt (by norm_num) hL10_pos.le]; nlinarith
  have h4log_lo : (7.08 : ℝ) ≤ 4 * Real.log (3 + Real.sqrt (piece1L1_0 B eps1 lam)) := by
    have harg : (5.88 : ℝ) ≤ 3 + Real.sqrt (piece1L1_0 B eps1 lam) := by linarith
    have := Real.log_le_log (Real.exp_pos _) (exp_177_le_588.trans harg)
    rw [Real.log_exp] at this; linarith
  have hL1_ge_1430 : (14.30 : ℝ) ≤ piece1L1 B eps1 lam := by
    unfold piece1L1
    have h1 := le_max_left
      (Real.log (B / eps1) + Real.log (8 * piece1Kalias lam) + 4 * Real.log (3 + Real.sqrt (piece1L1_0 B eps1 lam)))
      (Real.log (B / eps1) + Real.log (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam / Real.log (B / eps1)))
    linarith
  have hL1_pos : 0 < piece1L1 B eps1 lam := by linarith
  have hL1_le_5 : piece1L1 B eps1 lam ≤ 5 * piece1L1_0 B eps1 lam := by
    set L10 := piece1L1_0 B eps1 lam
    have hlog_ub : 4 * Real.log (3 + Real.sqrt L10) ≤ 4 * L10 := by
      have h1 : Real.log (3 + Real.sqrt L10) ≤ (3 + Real.sqrt L10) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 2 * Real.sqrt L10 ≤ L10 := by
        have := sq_nonneg (Real.sqrt L10 - 1)
        have hsq := Real.sq_sqrt hL10_pos.le
        nlinarith
      linarith
    have hb1 : Real.log (B / eps1) + Real.log (8 * piece1Kalias lam) + 4 * Real.log (3 + Real.sqrt L10) ≤
        5 * L10 := by
      have hle : Real.log (B / eps1) + Real.log (8 * piece1Kalias lam) ≤ L10 := le_max_left _ _
      linarith
    have hb2 : Real.log (B / eps1) + Real.log (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam / Real.log (B / eps1)) ≤
        5 * L10 := by
      have hdiv : 8 * (13177 / 1000) * (19001 / 10000) * cNorm lam / Real.log (B / eps1) ≤
          8 * (13177 / 1000) * (19001 / 10000) * cNorm lam :=
        div_le_self (by positivity) (by linarith)
      have hlogd := Real.log_le_log (by positivity) hdiv
      have hle : Real.log (B / eps1) + Real.log (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam) ≤ L10 :=
        le_max_right _ _
      linarith
    exact max_le hb1 hb2
  have hL1_le_2pi : piece1L1 B eps1 lam ≤ 2 * Real.pi * piece1L1_0 B eps1 lam := by nlinarith
  have hTt_le : 2 + piece1TuTilde B eps1 lam / 2 ≤ 3 + Real.sqrt (piece1L1_0 B eps1 lam) := by
    unfold piece1TuTilde
    have hinner : 1 + 2 * piece1L1 B eps1 lam / Real.pi ≤ 4 * piece1L1_0 B eps1 lam := by
      have : 2 * piece1L1 B eps1 lam / Real.pi ≤ 4 * piece1L1_0 B eps1 lam - 1 := by
        rw [div_le_iff₀ Real.pi_pos]; nlinarith
      linarith
    have hsq : Real.sqrt (1 + 2 * piece1L1 B eps1 lam / Real.pi) ≤ 2 * Real.sqrt (piece1L1_0 B eps1 lam) := by
      calc Real.sqrt (1 + 2 * piece1L1 B eps1 lam / Real.pi)
          ≤ Real.sqrt (4 * piece1L1_0 B eps1 lam) := Real.sqrt_le_sqrt hinner
        _ = 2 * Real.sqrt (piece1L1_0 B eps1 lam) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    linarith
  have hTt_ge : (4.178 : ℝ) ≤ piece1TuTilde B eps1 lam := by
    unfold piece1TuTilde
    have : (3.178 : ℝ) ≤ Real.sqrt (1 + 2 * piece1L1 B eps1 lam / Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : 2 * 14.30 / 3.141593 ≤ 2 * piece1L1 B eps1 lam / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; nlinarith
      linarith
    linarith
  have hTt_pos : 0 < piece1TuTilde B eps1 lam := by linarith
  have hht_le : piece1hTilde B eps1 lam ≤ 240 / 1000 := by
    unfold piece1hTilde
    rw [div_le_iff₀ hTt_pos]; linarith
  have hht_pos : 0 < piece1hTilde B eps1 lam := div_pos one_pos hTt_pos
  have hMom_gt : Real.sqrt 2 * lam < (piece1Mom B eps1 lam : ℝ) * piece1hTilde B eps1 lam := by
    unfold piece1Mom piece1hTilde
    have hceil := Nat.le_ceil (piece1TuTilde B eps1 lam *
      (Real.sqrt 2 * lam + Real.sqrt (piece1L1 B eps1 lam / Real.pi)))
    have hsqrt_pos : 0 < Real.sqrt (piece1L1 B eps1 lam / Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have := mul_le_mul_of_nonneg_right hceil (div_pos one_pos hTt_pos).le
    have hsimp : piece1TuTilde B eps1 lam *
        (Real.sqrt 2 * lam + Real.sqrt (piece1L1 B eps1 lam / Real.pi)) * (1 / piece1TuTilde B eps1 lam) =
        Real.sqrt 2 * lam + Real.sqrt (piece1L1 B eps1 lam / Real.pi) := by field_simp [ne_of_gt hTt_pos]
    linarith
  have halias_le : KalPref * (2 * Real.pi * (Real.sqrt 2 * lam) * cNorm lam) *
      B * (2 + piece1TuTilde B eps1 lam / 2) ^ 4 * Real.exp (-piece1L1 B eps1 lam) ≤ eps1 / 8 := by
    have hK : KalPref * (2 * Real.pi * (Real.sqrt 2 * lam) * cNorm lam) ≤ piece1Kalias lam := by
      unfold piece1Kalias
      exact mul_le_mul_of_nonneg_right KalPref_le (by positivity)
    have hpow : (2 + piece1TuTilde B eps1 lam / 2) ^ 4 ≤ (3 + Real.sqrt (piece1L1_0 B eps1 lam)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hTt_le 4
    have hL1_lb : Real.log (B / eps1) + Real.log (8 * piece1Kalias lam) +
        4 * Real.log (3 + Real.sqrt (piece1L1_0 B eps1 lam)) ≤ piece1L1 B eps1 lam := le_max_left _ _
    have hexp : Real.exp (-piece1L1 B eps1 lam) ≤
        (eps1 / B) / (8 * piece1Kalias lam * (3 + Real.sqrt (piece1L1_0 B eps1 lam)) ^ 4) := by
      have h1 : Real.exp (-piece1L1 B eps1 lam) ≤
          Real.exp (-(Real.log (B / eps1) + Real.log (8 * piece1Kalias lam) +
            4 * Real.log (3 + Real.sqrt (piece1L1_0 B eps1 lam)))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(Real.log (B / eps1) + Real.log (8 * piece1Kalias lam) +
            4 * Real.log (3 + Real.sqrt (piece1L1_0 B eps1 lam)))) =
          (eps1 / B) / (8 * piece1Kalias lam * (3 + Real.sqrt (piece1L1_0 B eps1 lam)) ^ 4) := by
        rw [neg_add, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
          Real.exp_log (div_pos hBpos heps0), Real.exp_log (by positivity),
          show -(4 * Real.log (3 + Real.sqrt (piece1L1_0 B eps1 lam))) =
            ((4 : ℕ) : ℝ) * (-Real.log (3 + Real.sqrt (piece1L1_0 B eps1 lam))) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [ne_of_gt hBpos, ne_of_gt heps0, ne_of_gt hKal_pos]
      exact h1.trans_eq h2
    calc KalPref * (2 * Real.pi * (Real.sqrt 2 * lam) * cNorm lam) *
            B * (2 + piece1TuTilde B eps1 lam / 2) ^ 4 * Real.exp (-piece1L1 B eps1 lam)
        ≤ piece1Kalias lam * B * (3 + Real.sqrt (piece1L1_0 B eps1 lam)) ^ 4 *
            ((eps1 / B) / (8 * piece1Kalias lam * (3 + Real.sqrt (piece1L1_0 B eps1 lam)) ^ 4)) := by
          gcongr
      _ = eps1 / 8 := by
          field_simp [ne_of_gt hBpos, ne_of_gt hKal_pos,
            ne_of_gt (pow_pos (by positivity : 0 < 3 + Real.sqrt (piece1L1_0 B eps1 lam)) 4)]
  have htrunc_le : Kgauss * Js * cNorm lam / (2 * piece1L1 B eps1 lam) *
      B * Real.exp (-piece1L1 B eps1 lam) ≤ eps1 / 16 := by
    have hKpos : 0 ≤ Kgauss := by
      unfold Kgauss; refine Finset.sum_nonneg fun k _ => ?_
      have hI : 0 ≤ Ipi k := by
        rcases k with _ | _ | _ | _ | _ | k <;> simp [Ipi] <;> positivity
      have hM : 0 ≤ Mpi k := by unfold Mpi; split_ifs <;> positivity
      split_ifs <;> positivity
    have hJpos : 0 ≤ Js := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (Real.exp_pos _).le
    have hKJ : Kgauss * Js ≤ (13177 / 1000) * (19001 / 10000) :=
      mul_le_mul Kgauss_le Js_le hJpos (by norm_num)
    have hLbase_le_L1 : Real.log (B / eps1) ≤ piece1L1 B eps1 lam := by
      have h1 : Real.log (B / eps1) + Real.log (8 * piece1Kalias lam) + 4 * Real.log (3 + Real.sqrt (piece1L1_0 B eps1 lam)) ≤
          piece1L1 B eps1 lam := le_max_left _ _
      linarith
    have hLbase_pos : 0 < Real.log (B / eps1) := by linarith
    have hL1_lb : Real.log (B / eps1) + Real.log (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam / Real.log (B / eps1)) ≤
        piece1L1 B eps1 lam := le_max_right _ _
    have hdiv_le : 1 / (2 * piece1L1 B eps1 lam) ≤ 1 / (2 * Real.log (B / eps1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hexp : Real.exp (-piece1L1 B eps1 lam) ≤
        (eps1 / B) * Real.log (B / eps1) / (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam) := by
      have h1 := Real.exp_le_exp.mpr (by linarith : -piece1L1 B eps1 lam ≤
        -(Real.log (B / eps1) + Real.log (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam / Real.log (B / eps1))))
      refine h1.trans_eq ?_
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        Real.exp_log (div_pos hBpos heps0), Real.exp_log (by positivity)]
      field_simp [ne_of_gt hBpos, ne_of_gt heps0, ne_of_gt hc_pos, ne_of_gt hLbase_pos]
    calc Kgauss * Js * cNorm lam / (2 * piece1L1 B eps1 lam) * B * Real.exp (-piece1L1 B eps1 lam)
        = (Kgauss * Js) * (cNorm lam * B) * (1 / (2 * piece1L1 B eps1 lam)) * Real.exp (-piece1L1 B eps1 lam) := by ring
      _ ≤ ((13177 / 1000) * (19001 / 10000)) * (cNorm lam * B) * (1 / (2 * Real.log (B / eps1))) *
            ((eps1 / B) * Real.log (B / eps1) / (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam)) := by
          gcongr
      _ = eps1 / 16 := by
          field_simp [ne_of_gt hBpos, ne_of_gt hc_pos, ne_of_gt hLbase_pos]; ring
  have hquad_le : (piece1NCoarse B eps1 lam : ℝ) * piece1CoeffTol B eps1 lam * (Kgauss * B) ≤ eps1 / 16 := by
    unfold piece1CoeffTol
    have hNpos : (0 : ℝ) < (piece1NCoarse B eps1 lam : ℝ) := by unfold piece1NCoarse; positivity
    have hsimp : (piece1NCoarse B eps1 lam : ℝ) *
        (eps1 / (16 * (piece1NCoarse B eps1 lam : ℝ) * (13177 / 1000) * B)) * (Kgauss * B) =
        eps1 / 16 * (Kgauss / (13177 / 1000)) := by field_simp [ne_of_gt hNpos, ne_of_gt hBpos]
    rw [hsimp]
    have hrat : Kgauss / (13177 / 1000) ≤ 1 := (div_le_one (by norm_num)).mpr Kgauss_le
    calc eps1 / 16 * (Kgauss / (13177 / 1000)) ≤ eps1 / 16 * 1 :=
          mul_le_mul_of_nonneg_left hrat (div_nonneg heps0.le (by norm_num))
      _ = eps1 / 16 := mul_one _
  have hwpert_le : (piece1NCoarse B eps1 lam : ℝ) * piece1CoeffTol B eps1 lam ≤ eps1 / (16 * (13177 / 1000)) := by
    unfold piece1CoeffTol
    have hNpos : (0 : ℝ) < (piece1NCoarse B eps1 lam : ℝ) := by unfold piece1NCoarse; positivity
    have hsimp : (piece1NCoarse B eps1 lam : ℝ) *
        (eps1 / (16 * (piece1NCoarse B eps1 lam : ℝ) * (13177 / 1000) * B)) =
        eps1 / (16 * (13177 / 1000) * B) := by field_simp [ne_of_gt hNpos]
    rw [hsimp]
    have hden : 16 * (13177 / 1000 : ℝ) ≤ 16 * (13177 / 1000 : ℝ) * B := by linarith
    exact div_le_div_of_nonneg_left heps0.le (by norm_num) hden
  exact ⟨hL10_gt4, hL1_le_2pi, hTt_le, hL1_ge_1430, hht_le, by linarith, hMom_gt,
    halias_le, htrunc_le, hquad_le, hwpert_le, by linarith⟩

/-! ## 4. Piece 3: Half-Integer Periodic DFT, Aliasing Bound, and Coefficient Quadrature -/

/-- Piece-3 tail function `R_hi(x) = C_norm(λ) ∫_1^∞ exp(-π τ² x²) sin(2π λ τ x) / τ dτ`. -/
noncomputable def Rhi (lam x : ℝ) : ℝ :=
  cNorm lam * ∫ tau in Ioi (1 : ℝ), modulatedFrullaniKernel lam x tau

/-- Piece-3 lifted function `h(x) = exp(π x² / 2) R_hi(x)`. -/
noncomputable def hP3 (lam x : ℝ) : ℝ :=
  Real.exp (Real.pi * x ^ 2 / 2) * Rhi lam x

/-- Piece-3 exponential-integral tail bound `|R_hi(x)| ≤ C_norm(λ) / (2π x²) exp(-π x²)` for `x ≠ 0`. -/
theorem abs_Rhi_le {lam x : ℝ} (hlam : 0 < lam) (hx : x ≠ 0) :
    |Rhi lam x| ≤ cNorm lam * (Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2)) := by
  unfold Rhi
  have hc_pos : 0 < cNorm lam := cNorm_pos hlam
  rw [abs_mul, abs_of_pos hc_pos]
  refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
  have ha_pos : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  have hdom_tau : IntegrableOn (fun tau : ℝ => tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2)) (Ioi (1 : ℝ)) := by
    refine integrableOn_Ioi_deriv_of_nonneg (a := (1 : ℝ))
      (g := fun tau : ℝ => -Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) / (2 * Real.pi * x ^ 2))
      (g' := fun tau : ℝ => tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2)) (l := 0)
      (Continuous.continuousWithinAt (by fun_prop))
      (fun tau _ => by
        have hp : HasDerivAt (fun s : ℝ => -(Real.pi * x ^ 2) * s ^ 2) (-(Real.pi * x ^ 2) * (2 * tau)) tau := by
          simpa using (hasDerivAt_pow 2 tau).const_mul (-(Real.pi * x ^ 2))
        convert (hp.exp.neg).div_const (2 * Real.pi * x ^ 2) using 1
        field_simp [ne_of_gt ha_pos])
      (fun tau htau => mul_nonneg (le_of_lt (lt_trans one_pos htau)) (Real.exp_pos _).le)
      (by
        have hsq : Filter.Tendsto (fun T : ℝ => T ^ 2) Filter.atTop Filter.atTop := by
          simpa [pow_two] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
        simpa using ((Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha_pos) hsq)).neg).div_const (2 * Real.pi * x ^ 2))
  have hpt : ∀ tau ∈ Ioi (1 : ℝ), |modulatedFrullaniKernel lam x tau| ≤
      tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) := fun tau htau => by
    unfold modulatedFrullaniKernel
    have ht1 : (1 : ℝ) < tau := htau
    have htp : 0 < tau := lt_trans one_pos ht1
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos htp]
    have hsin : |Real.sin (2 * Real.pi * lam * tau * x)| ≤ 1 := Real.abs_sin_le_one _
    have hinv : 1 / tau ≤ tau := (div_le_iff₀ htp).mpr (by nlinarith)
    calc Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * |Real.sin (2 * Real.pi * lam * tau * x)| / tau
        ≤ Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * 1 / tau := by gcongr
      _ = (1 / tau) * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) := by ring_nf
      _ ≤ tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
  have hdom_eval : ∫ tau in Ioi (1 : ℝ), tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) =
      Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2) := by
    have ht := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hdom_tau Filter.tendsto_id
    have ht' : Filter.Tendsto (fun T : ℝ => ∫ tau in (1 : ℝ)..T, tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2))
        Filter.atTop (nhds (Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2))) := by
      have h0 : Filter.Tendsto (fun T : ℝ =>
          (Real.exp (-Real.pi * x ^ 2) - Real.exp (-(Real.pi * x ^ 2) * T ^ 2)) / (2 * Real.pi * x ^ 2))
          Filter.atTop (nhds (Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2))) := by
        have hsq : Filter.Tendsto (fun T : ℝ => T ^ 2) Filter.atTop Filter.atTop := by
          simpa [pow_two] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
        simpa using (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha_pos) hsq))).div_const (2 * Real.pi * x ^ 2)
      refine h0.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T _
      have hd : ∀ tau ∈ Set.uIcc (1 : ℝ) T,
          HasDerivAt (fun s : ℝ => -Real.exp (-(Real.pi * x ^ 2) * s ^ 2) / (2 * Real.pi * x ^ 2))
            (tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2)) tau := fun tau _ => by
        have hp : HasDerivAt (fun s : ℝ => -(Real.pi * x ^ 2) * s ^ 2) (-(Real.pi * x ^ 2) * (2 * tau)) tau := by
          simpa using (hasDerivAt_pow 2 tau).const_mul (-(Real.pi * x ^ 2))
        convert (hp.exp.neg).div_const (2 * Real.pi * x ^ 2) using 1
        field_simp [ne_of_gt ha_pos]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring_nf
    exact tendsto_nhds_unique ht ht'
  calc |∫ tau in Ioi (1 : ℝ), modulatedFrullaniKernel lam x tau|
      ≤ ∫ tau in Ioi (1 : ℝ), |modulatedFrullaniKernel lam x tau| := by
        simpa only [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict (Ioi (1 : ℝ)))
            (f := modulatedFrullaniKernel lam x)
    _ ≤ ∫ tau in Ioi (1 : ℝ), tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) :=
        setIntegral_mono_on (((integrableOn_modulatedFrullaniKernel lam hx).mono_set
          fun t ht => mem_Ioi.mpr (lt_trans one_pos (mem_Ioi.mp ht))).norm) hdom_tau measurableSet_Ioi hpt
    _ = Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2) := hdom_eval

/-- Bound on the lifted Piece-3 value `|h(x)| ≤ C_norm(λ) / (2π x²) exp(-π x² / 2)`. -/
lemma abs_hP3_le {lam x : ℝ} (hlam : 0 < lam) (hx : x ≠ 0) :
    |hP3 lam x| ≤ cNorm lam / (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2 / 2) := by
  unfold hP3
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (Real.pi * x ^ 2 / 2) * |Rhi lam x|
      ≤ Real.exp (Real.pi * x ^ 2 / 2) *
          (cNorm lam * (Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2))) :=
        mul_le_mul_of_nonneg_left (abs_Rhi_le hlam hx) (Real.exp_pos _).le
    _ = cNorm lam / (2 * Real.pi * x ^ 2) *
          (Real.exp (Real.pi * x ^ 2 / 2) * Real.exp (-Real.pi * x ^ 2)) := by ring
    _ = cNorm lam / (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Discrete orthogonality of half-integer DFT modes on `k ∈ [-M/2, M/2)`. -/
theorem piece3_discrete_ortho (M : ℕ) (hM : 0 < M) (d : ℤ) :
    ((1 : ℂ) / (M : ℂ)) *
      ∑ m ∈ Finset.Ico (-((M : ℤ) / 2)) ((M : ℤ) - (M : ℤ) / 2),
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (d : ℂ) / (M : ℂ))) =
      if (M : ℤ) ∣ d then 1 else 0 := by
  set lo : ℤ := -((M : ℤ) / 2)
  set hi : ℤ := (M : ℤ) - (M : ℤ) / 2
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hM
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / (M : ℂ)))
  have hdiff : hi - lo = (M : ℤ) := by dsimp [lo, hi]; ring
  have hrew : ∑ m ∈ Finset.Ico lo hi,
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (d : ℂ) / (M : ℂ))) =
      w ^ lo * ∑ j ∈ Finset.range M, w ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => (m - lo).toNat) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Ico] at hm; simp only [Finset.mem_range]
      have : m - lo < (M : ℤ) := by linarith [hm.2, hdiff]
      omega
    · intro m1 h1 m2 h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨lo + j, Finset.mem_Ico.mpr ⟨by omega, by linarith [hdiff]⟩, by omega⟩
    · intro m hm; simp only [Finset.mem_Ico] at hm
      have hm_eq : (m : ℂ) = (lo : ℂ) + (((m - lo).toNat : ℕ) : ℂ) := by
        have : m = lo + ((m - lo).toNat : ℤ) := by omega
        exact_mod_cast this
      rw [hm_eq, add_mul, add_div, mul_add, Complex.exp_add]
      dsimp [w]
      rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
      congr 2 <;> ring
  rw [hrew]
  by_cases hdvd : (M : ℤ) ∣ d
  · rw [ite_eq_left hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have hw1 : w = 1 := by
      dsimp [w]
      have heq : 2 * (Real.pi : ℂ) * Complex.I * ((((M : ℤ) * q : ℤ) : ℂ) / (M : ℂ)) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hM_ne]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    simp [hw1, hM_ne]
  · rw [ite_eq_right hdvd]
    have hw_ne : w ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      have hdiv : (d : ℂ) / (M : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) / (M : ℂ))
            = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
          _ = 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) := by ring
      have hd_eq : (d : ℂ) = ((M : ℤ) * q : ℤ) := by
        rw [div_eq_iff hM_ne] at hdiv; push_cast; rw [hdiv]; ring
      have : d = (M : ℤ) * q := by exact_mod_cast hd_eq
      exact hdvd ⟨q, this⟩
    have hwM : w ^ M = 1 := by
      dsimp [w]; rw [← Complex.exp_nat_mul]
      have : (M : ℂ) * (2 * Real.pi * Complex.I * ((d : ℂ) / (M : ℂ))) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hM_ne]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ j ∈ Finset.range M, w ^ j = 0 := by
      have := geom_sum_mul w M; rw [hwM, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hw_ne)
    simp [hgeom]

/-- Closed-form Piece-3 schedule definitions matching `REPORT.md` Section 3.3. -/
noncomputable def piece3L3_0 (eps1 lam : ℝ) : ℝ :=
  Real.log (1 / eps1) + Real.log (8 * (2303 / 100) * cNorm lam)

noncomputable def piece3Mest (eps1 lam : ℝ) : ℝ :=
  let L30 := piece3L3_0 eps1 lam
  2 * Real.sqrt ((L30 + 4 * Real.log (1 + Real.sqrt L30)) / Real.pi) + 2

noncomputable def piece3L3 (B eps1 lam : ℝ) : ℝ :=
  piece3L3_0 eps1 lam + 4 * Real.log (1 + (piece3Mest eps1 lam + 1) / (2 * B))

noncomputable def piece3Mpt (B eps1 lam : ℝ) : ℕ :=
  let m0 := max 2 (Nat.ceil (Real.sqrt (max 0 (4 * piece3L3 B eps1 lam / Real.pi - 1))))
  if m0 % 2 = 0 then m0 else m0 + 1

noncomputable def piece3NFine (B eps1 lam : ℝ) : ℕ :=
  2 * piece3Mpt B eps1 lam

/-- **Unconditional Piece-3 Schedule Theorem:**
for ALL `B ≥ 16`, `ε₁ ∈ (0, 1/4]`, and `λ ∈ (0, 1]`, proves:
1. `L3_0 > 5`, `(M_est + 1)/(2B) ≤ √L3_0`, `M_pt` even `≥ 2`, `M_pt ≤ M_est`;
2. `err_{3,alias} ≤ K_p3 * C_norm(λ) * (1 + (M_pt+1)/(2B))⁴ * exp(-π/4*(M_pt² + 1)) ≤ ε₁/8`;
3. `y_fine = 1/2`, `y_fine ≤ 1`, and `y_fine + y_fine = 1`. -/
theorem piece3_schedule_bounds {B eps1 lam : ℝ}
    (hB : 16 ≤ B) (heps0 : 0 < eps1) (heps1 : eps1 ≤ 1 / 4)
    (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1) :
    let L30 := piece3L3_0 eps1 lam
    let Mest := piece3Mest eps1 lam
    let _L3 := piece3L3 B eps1 lam
    let M := piece3Mpt B eps1 lam
    5 < L30 ∧
    (Mest + 1) / (2 * B) ≤ Real.sqrt L30 ∧
    2 ≤ M ∧
    Even M ∧
    (M : ℝ) ≤ Mest ∧
    Kp3 * cNorm lam * (1 + ((M : ℝ) + 1) / (2 * B)) ^ 4 *
      Real.exp (-(Real.pi / 4) * ((M : ℝ) ^ 2 + 1)) ≤ eps1 / 8 ∧
    yFine = 1 / 2 ∧ yFine ≤ 1 ∧ yFine + yFine = 1 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hc_pos : 0 < cNorm lam := cNorm_pos hlam0
  have hlamc := lam_mul_cNorm_ge hlam0
  have hc_lo : 1 / Real.pi ≤ cNorm lam := one_div_pi_le_cNorm hlam0
  have harg_lo : (58.64 : ℝ) ≤ 8 * (2303 / 100) * cNorm lam := by
    have h1 : 8 * (2303 / 100) * (1 / Real.pi) ≤ 8 * (2303 / 100) * cNorm lam :=
      mul_le_mul_of_nonneg_left hc_lo (by norm_num)
    have hnum : (58.64 : ℝ) ≤ 8 * (2303 / 100) * (1 / Real.pi) := by
      rw [mul_one_div, le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d6]
    linarith
  have hinv_lo : (4 : ℝ) ≤ 1 / eps1 := (le_div_iff₀ heps0).mpr (by linarith)
  have hL30_gt5 : (5 : ℝ) < piece3L3_0 eps1 lam := by
    unfold piece3L3_0
    have h1 : Real.log 4 ≤ Real.log (1 / eps1) := Real.log_le_log (by norm_num) hinv_lo
    have h2 : Real.log 58.64 ≤ Real.log (8 * (2303 / 100) * cNorm lam) := Real.log_le_log (by norm_num) harg_lo
    have he4 : Real.exp 1.38 ≤ 4 := by
      have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 1.38) 8 (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
      norm_num [Nat.factorial] at h; linarith
    have he58 : Real.exp 3.63 ≤ 58.64 := by
      have : Real.exp 3.63 = Real.exp 1 ^ 3 * Real.exp 0.63 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [this]
      have h0 : Real.exp 0.63 ≤ 1.878 := by
        have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.63) 7 (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        norm_num [Nat.factorial] at h; linarith
      have he3 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
      calc Real.exp 1 ^ 3 * Real.exp 0.63 ≤ (2.7182818286 : ℝ) ^ 3 * 1.878 :=
            mul_le_mul he3 h0 (Real.exp_pos _).le (by norm_num)
        _ ≤ 58.64 := by norm_num
    have hl1 : (1.38 : ℝ) ≤ Real.log 4 := by
      have := Real.log_le_log (Real.exp_pos _) he4; rwa [Real.log_exp] at this
    have hl2 : (3.63 : ℝ) ≤ Real.log 58.64 := by
      have := Real.log_le_log (Real.exp_pos _) he58; rwa [Real.log_exp] at this
    linarith
  set L30 := piece3L3_0 eps1 lam
  have hL30_pos : 0 < L30 := by linarith
  have hsqL_ge : (2 : ℝ) ≤ Real.sqrt L30 := by rw [Real.le_sqrt (by norm_num) hL30_pos.le]; linarith
  have hMest_div : (piece3Mest eps1 lam + 1) / (2 * B) ≤ Real.sqrt L30 := by
    unfold piece3Mest
    have hlog : 4 * Real.log (1 + Real.sqrt L30) ≤ 4 * Real.sqrt L30 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt L30 by positivity)]
    have hnum_le : L30 + 4 * Real.log (1 + Real.sqrt L30) ≤ 3 * L30 := by
      have hsqL_le : 2 * Real.sqrt L30 ≤ L30 := by nlinarith [Real.sq_sqrt hL30_pos.le]
      linarith
    have hsq_le : Real.sqrt ((L30 + 4 * Real.log (1 + Real.sqrt L30)) / Real.pi) ≤ Real.sqrt L30 :=
      Real.sqrt_le_sqrt ((div_le_iff₀ Real.pi_pos).mpr (by nlinarith))
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hM_even : Even (piece3Mpt B eps1 lam) := by
    unfold piece3Mpt; dsimp only; split_ifs with h
    · exact Nat.even_iff.mpr h
    · exact Nat.even_iff.mpr (by omega)
  have hM_ge2 : 2 ≤ piece3Mpt B eps1 lam := by
    unfold piece3Mpt; dsimp only; split_ifs <;> omega
  have hM_le_Mest : (piece3Mpt B eps1 lam : ℝ) ≤ piece3Mest eps1 lam := by
    have hL3_le : piece3L3 B eps1 lam ≤ L30 + 4 * Real.log (1 + Real.sqrt L30) := by
      unfold piece3L3
      have harg_pos : 0 < 1 + (piece3Mest eps1 lam + 1) / (2 * B) := by
        unfold piece3Mest; positivity
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.log_le_log harg_pos (show 1 + (piece3Mest eps1 lam + 1) / (2 * B) ≤ 1 + Real.sqrt L30 by linarith))
        (by norm_num))
    have hrad_le : Real.sqrt (max 0 (4 * piece3L3 B eps1 lam / Real.pi - 1)) ≤
        2 * Real.sqrt ((L30 + 4 * Real.log (1 + Real.sqrt L30)) / Real.pi) := by
      have : max 0 (4 * piece3L3 B eps1 lam / Real.pi - 1) ≤
          4 * ((L30 + 4 * Real.log (1 + Real.sqrt L30)) / Real.pi) := by
        apply max_le
        · have : 0 ≤ Real.log (1 + Real.sqrt L30) := Real.log_nonneg (by linarith)
          positivity
        · have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL3_le (by norm_num : (0 : ℝ) ≤ 4)) Real.pi_pos.le
          have hr : 4 * (L30 + 4 * Real.log (1 + Real.sqrt L30)) / Real.pi =
              4 * ((L30 + 4 * Real.log (1 + Real.sqrt L30)) / Real.pi) := by ring
          linarith
      calc Real.sqrt (max 0 (4 * piece3L3 B eps1 lam / Real.pi - 1))
          ≤ Real.sqrt (4 * ((L30 + 4 * Real.log (1 + Real.sqrt L30)) / Real.pi)) := Real.sqrt_le_sqrt this
        _ = 2 * Real.sqrt ((L30 + 4 * Real.log (1 + Real.sqrt L30)) / Real.pi) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    set m0 := max 2 (Nat.ceil (Real.sqrt (max 0 (4 * piece3L3 B eps1 lam / Real.pi - 1))))
    have hm0_le : (m0 : ℝ) ≤ 2 * Real.sqrt ((L30 + 4 * Real.log (1 + Real.sqrt L30)) / Real.pi) + 1 := by
      have hceil_lt := Nat.ceil_lt_add_one (Real.sqrt_nonneg (max 0 (4 * piece3L3 B eps1 lam / Real.pi - 1)))
      have hm_cases : (m0 : ℝ) = 2 ∨ (m0 : ℝ) = (Nat.ceil (Real.sqrt (max 0 (4 * piece3L3 B eps1 lam / Real.pi - 1))) : ℝ) := by
        rcases max_choice 2 (Nat.ceil (Real.sqrt (max 0 (4 * piece3L3 B eps1 lam / Real.pi - 1)))) with h | h <;> simp [m0, h]
      rcases hm_cases with h2 | hc
      · rw [h2]
        have hpos_r : (1 : ℝ) ≤ 2 * Real.sqrt ((L30 + 4 * Real.log (1 + Real.sqrt L30)) / Real.pi) := by
          have hln : 0 ≤ Real.log (1 + Real.sqrt L30) := Real.log_nonneg (by linarith)
          rw [show (1 : ℝ) = 2 * (1 / 2) by norm_num]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [Real.le_sqrt (by norm_num) (div_nonneg (by linarith [Real.log_nonneg (show 1 ≤ 1 + Real.sqrt L30 by linarith)]) Real.pi_pos.le)]
          rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d6]
        linarith
      · rw [hc]; linarith
    have hM_def : (piece3Mpt B eps1 lam : ℝ) = if m0 % 2 = 0 then (m0 : ℝ) else (m0 : ℝ) + 1 := by
      unfold piece3Mpt; dsimp only
      dsimp only [m0]
      split_ifs <;> push_cast <;> simp
    rw [hM_def]
    unfold piece3Mest; dsimp only
    split_ifs
    · linarith
    · linarith
  have hM_exp : piece3L3 B eps1 lam ≤ (Real.pi / 4) * ((piece3Mpt B eps1 lam : ℝ) ^ 2 + 1) := by
    have hge : Real.sqrt (max 0 (4 * piece3L3 B eps1 lam / Real.pi - 1)) ≤ (piece3Mpt B eps1 lam : ℝ) := by
      have h1 : (Nat.ceil (Real.sqrt (max 0 (4 * piece3L3 B eps1 lam / Real.pi - 1))) : ℝ) ≤ (piece3Mpt B eps1 lam : ℝ) := by
        unfold piece3Mpt; dsimp only; split_ifs <;> exact_mod_cast (by omega : Nat.ceil _ ≤ _)
      exact (Nat.le_ceil _).trans h1
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    rw [Real.sq_sqrt (le_max_left _ _)] at hsq
    have hmax := (le_max_right (0 : ℝ) (4 * piece3L3 B eps1 lam / Real.pi - 1)).trans hsq
    have hmul := mul_le_mul_of_nonneg_left (show 4 * piece3L3 B eps1 lam / Real.pi ≤ (piece3Mpt B eps1 lam : ℝ) ^ 2 + 1 by linarith)
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)).le
    have hsimp : (Real.pi / 4) * (4 * piece3L3 B eps1 lam / Real.pi) = piece3L3 B eps1 lam := by
      field_simp [Real.pi_ne_zero]
    linarith
  have halias_le : Kp3 * cNorm lam * (1 + ((piece3Mpt B eps1 lam : ℝ) + 1) / (2 * B)) ^ 4 *
      Real.exp (-(Real.pi / 4) * ((piece3Mpt B eps1 lam : ℝ) ^ 2 + 1)) ≤ eps1 / 8 := by
    have hpow : (1 + ((piece3Mpt B eps1 lam : ℝ) + 1) / (2 * B)) ^ 4 ≤
        (1 + (piece3Mest eps1 lam + 1) / (2 * B)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith [div_le_div_of_nonneg_right (by linarith : (piece3Mpt B eps1 lam : ℝ) + 1 ≤ piece3Mest eps1 lam + 1) (by positivity : (0 : ℝ) ≤ 2 * B)]) 4
    have hexp : Real.exp (-(Real.pi / 4) * ((piece3Mpt B eps1 lam : ℝ) ^ 2 + 1)) ≤
        eps1 / (8 * (2303 / 100) * cNorm lam * (1 + (piece3Mest eps1 lam + 1) / (2 * B)) ^ 4) := by
      refine (Real.exp_le_exp.mpr (by linarith : -(Real.pi / 4) * ((piece3Mpt B eps1 lam : ℝ) ^ 2 + 1) ≤ -piece3L3 B eps1 lam)).trans_eq ?_
      unfold piece3L3 piece3L3_0
      have hposM : 0 < 1 + (piece3Mest eps1 lam + 1) / (2 * B) := by
        unfold piece3Mest; positivity
      rw [neg_add, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        Real.exp_log (by positivity), Real.exp_log (by positivity),
        show -(4 * Real.log (1 + (piece3Mest eps1 lam + 1) / (2 * B))) =
          ((4 : ℕ) : ℝ) * (-Real.log (1 + (piece3Mest eps1 lam + 1) / (2 * B))) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log hposM]
      field_simp [ne_of_gt heps0, ne_of_gt hc_pos, ne_of_gt (pow_pos hposM 4)]
    have hK := Kp3_le
    calc Kp3 * cNorm lam * (1 + ((piece3Mpt B eps1 lam : ℝ) + 1) / (2 * B)) ^ 4 *
            Real.exp (-(Real.pi / 4) * ((piece3Mpt B eps1 lam : ℝ) ^ 2 + 1))
        ≤ (2303 / 100) * cNorm lam * (1 + (piece3Mest eps1 lam + 1) / (2 * B)) ^ 4 *
            (eps1 / (8 * (2303 / 100) * cNorm lam * (1 + (piece3Mest eps1 lam + 1) / (2 * B)) ^ 4)) := by
          gcongr
      _ = eps1 / 8 := by
          have hposM : 0 < 1 + (piece3Mest eps1 lam + 1) / (2 * B) := by
            unfold piece3Mest; positivity
          have hne_sum : 2 * B + (piece3Mest eps1 lam + 1) ≠ 0 := by
            have : 0 < piece3Mest eps1 lam := by unfold piece3Mest; positivity
            linarith
          have hBpos : 0 < B := by linarith
          field_simp [ne_of_gt hc_pos, ne_of_gt hBpos, ne_of_gt (pow_pos hposM 4), hne_sum]
  exact ⟨hL30_gt5, hMest_div, hM_ge2, hM_even, hM_le_Mest, halias_le, rfl, piece3_y_max_le_one.2, piece3_y_max_le_one.1⟩

/-- Piece-3 coefficient quadrature weight-sum bound (`≤ 1.16 (1 + M/(2B))⁴`) for `B ≥ 16, M ≥ 2, |y| ≤ (M-1)/2`. -/
theorem piece3_quad_weight_sum_le {B y : ℝ} {M : ℕ}
    (hB : 16 ≤ B) (hM : 2 ≤ M) (hy : |y| ≤ ((M : ℝ) - 1) / 2) :
    Summable (fun ell : ℤ => (1 + |y + (ell : ℝ) * (M : ℝ)| / B) ^ 4 *
      Real.exp (-Real.pi / 2 * ((y + (ell : ℝ) * (M : ℝ)) ^ 2 - y ^ 2))) ∧
    ∑' ell : ℤ, (1 + |y + (ell : ℝ) * (M : ℝ)| / B) ^ 4 *
      Real.exp (-Real.pi / 2 * ((y + (ell : ℝ) * (M : ℝ)) ^ 2 - y ^ 2)) ≤
      (116 / 100 : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4 := by
  have hBpos : 0 < B := by linarith
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpi := Real.pi_gt_d6
  have hfac_pt : ∀ ell : ℤ,
      (1 + |y + (ell : ℝ) * (M : ℝ)| / B) ^ 4 *
        Real.exp (-Real.pi / 2 * ((y + (ell : ℝ) * (M : ℝ)) ^ 2 - y ^ 2)) ≤
      (1 + (M : ℝ) / (2 * B)) ^ 4 * Real.exp (-((2 * Real.pi - 1) / 2) * (|ell|.toNat : ℝ)) := by
    intro ell
    set n : ℕ := |ell|.toNat
    have hn_eq : (n : ℝ) = |(ell : ℝ)| := by
      dsimp [n]
      rw [← Int.cast_abs]
      exact_mod_cast Int.toNat_of_nonneg (abs_nonneg ell)
    have htri : 1 + |y + (ell : ℝ) * (M : ℝ)| / B ≤
        (1 + (M : ℝ) / (2 * B)) * (1 + (n : ℝ) * (M : ℝ) / B) := by
      have ha : |y + (ell : ℝ) * (M : ℝ)| ≤ (M : ℝ) / 2 + (n : ℝ) * (M : ℝ) := by
        calc |y + (ell : ℝ) * (M : ℝ)| ≤ |y| + |(ell : ℝ) * (M : ℝ)| := abs_add_le _ _
          _ ≤ (M : ℝ) / 2 + (n : ℝ) * (M : ℝ) := by
              rw [abs_mul, abs_of_pos (by linarith : 0 < (M : ℝ)), ← hn_eq]; linarith
      have hdiv : |y + (ell : ℝ) * (M : ℝ)| / B ≤ (M : ℝ) / (2 * B) + (n : ℝ) * (M : ℝ) / B := by
        have := div_le_div_of_nonneg_right ha hBpos.le
        have heq : ((M : ℝ) / 2 + (n : ℝ) * (M : ℝ)) / B = (M : ℝ) / (2 * B) + (n : ℝ) * (M : ℝ) / B := by
          field_simp [ne_of_gt hBpos]
        linarith
      nlinarith [div_nonneg (show 0 ≤ (M : ℝ) by linarith) (by positivity : (0 : ℝ) ≤ 2 * B),
                 div_nonneg (show 0 ≤ (n : ℝ) * (M : ℝ) by positivity) hBpos.le]
    have hpow : (1 + |y + (ell : ℝ) * (M : ℝ)| / B) ^ 4 ≤
        (1 + (M : ℝ) / (2 * B)) ^ 4 * Real.exp ((n : ℝ) * (M : ℝ) / 4) := by
      have h1 := pow_le_pow_left₀ (by positivity) htri 4
      have h2 : (1 + (n : ℝ) * (M : ℝ) / B) ^ 4 ≤ Real.exp ((n : ℝ) * (M : ℝ) / 4) := by
        have he := Real.add_one_le_exp ((n : ℝ) * (M : ℝ) / B)
        have h4 := pow_le_pow_left₀ (by positivity) (by linarith : 1 + (n : ℝ) * (M : ℝ) / B ≤ Real.exp ((n : ℝ) * (M : ℝ) / B)) 4
        rw [← Real.exp_nat_mul] at h4
        refine h4.trans (Real.exp_le_exp.mpr ?_)
        have : (n : ℝ) * (M : ℝ) / B ≤ (n : ℝ) * (M : ℝ) / 16 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hB
        push_cast; linarith
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hdiff : (n : ℝ) * (M : ℝ) ≤ (y + (ell : ℝ) * (M : ℝ)) ^ 2 - y ^ 2 := by
      have heq : (y + (ell : ℝ) * (M : ℝ)) ^ 2 - y ^ 2 = (ell : ℝ) ^ 2 * (M : ℝ) ^ 2 + 2 * (ell : ℝ) * (M : ℝ) * y := by ring
      rw [heq, show (ell : ℝ) ^ 2 = (n : ℝ) ^ 2 by rw [hn_eq, sq_abs]]
      have hlin : -((n : ℝ) * (M : ℝ) * ((M : ℝ) - 1)) ≤ 2 * (ell : ℝ) * (M : ℝ) * y := by
        have h1 : |2 * (ell : ℝ) * (M : ℝ) * y| ≤ (n : ℝ) * (M : ℝ) * ((M : ℝ) - 1) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by linarith : 0 < (M : ℝ)), ← hn_eq]
          nlinarith [mul_nonneg (Nat.cast_nonneg n) (by linarith : 0 ≤ (M : ℝ))]
        linarith [(abs_le.mp h1).1]
      have hn_quad : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        cases n with | zero => simp | succ j => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith
    calc (1 + |y + (ell : ℝ) * (M : ℝ)| / B) ^ 4 * Real.exp (-Real.pi / 2 * ((y + (ell : ℝ) * (M : ℝ)) ^ 2 - y ^ 2))
        ≤ (1 + (M : ℝ) / (2 * B)) ^ 4 * Real.exp ((n : ℝ) * (M : ℝ) / 4) *
            Real.exp (-Real.pi / 2 * ((n : ℝ) * (M : ℝ))) :=
          mul_le_mul hpow (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
      _ = (1 + (M : ℝ) / (2 * B)) ^ 4 * Real.exp (-((2 * Real.pi - 1) / 4) * (M : ℝ) * (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 + (M : ℝ) / (2 * B)) ^ 4 * Real.exp (-((2 * Real.pi - 1) / 2) * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have h2pi1 : 0 ≤ (2 * Real.pi - 1) / 4 := by linarith
          have hm : 2 ≤ (M : ℝ) := hM2
          nlinarith [mul_nonneg h2pi1 (Nat.cast_nonneg (α := ℝ) n)]
  set q : ℝ := Real.exp (-((2 * Real.pi - 1) / 2))
  have hq_le : q ≤ 0.072 := by
    have he : Real.exp ((2 * Real.pi - 1) / 2) ≥ 13.9 := by
      have h1 : (2.64 : ℝ) ≤ (2 * Real.pi - 1) / 2 := by linarith
      have h2 := (Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) h1 k) (by positivity)).trans
        (taylor_sum_le_exp (by linarith) 10)
      have hnum : (13.9 : ℝ) ≤ ∑ k ∈ Finset.range 10, (2.64 : ℝ) ^ k / (k.factorial : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num [Nat.factorial]
      linarith
    dsimp [q]; rw [show -((2 * Real.pi - 1) / 2) = -((2 * Real.pi - 1) / 2) by rfl,
      Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]; linarith
  have hneg_abs : ∀ n : ℕ, |-(n + 1 : ℤ)|.toNat = n + 1 := fun n => by
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (n : ℤ) + 1)]
    exact_mod_cast Int.toNat_natCast (n + 1)
  have hdom_int : Summable (fun ell : ℤ => q ^ |ell|.toNat) := by
    have hg : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · exact hg.congr fun n => by simp
    · exact (hg.comp_injective Nat.succ_injective).congr fun n => by rw [Function.comp_apply, hneg_abs n]
  have hdom := hdom_int.mul_left ((1 + (M : ℝ) / (2 * B)) ^ 4)
  have hsum : Summable (fun ell : ℤ => (1 + |y + (ell : ℝ) * (M : ℝ)| / B) ^ 4 *
      Real.exp (-Real.pi / 2 * ((y + (ell : ℝ) * (M : ℝ)) ^ 2 - y ^ 2))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ell => ?_) hdom
    have := hfac_pt ell
    rw [show Real.exp (-((2 * Real.pi - 1) / 2) * (|ell|.toNat : ℝ)) = q ^ |ell|.toNat by
      dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring] at this
    exact this
  refine ⟨hsum, ?_⟩
  have hts_int : ∑' ell : ℤ, q ^ |ell|.toNat = 1 + 2 * ∑' k : ℕ, q ^ (k + 1) := by
    have hg : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)
    have h1 : Summable (fun n : ℕ => q ^ |(n : ℤ)|.toNat) := hg.congr fun n => by simp
    have h2 : Summable (fun n : ℕ => q ^ |-(n + 1 : ℤ)|.toNat) :=
      (hg.comp_injective Nat.succ_injective).congr fun n => by rw [Function.comp_apply, hneg_abs n]
    have hspZ := tsum_of_nat_of_neg_add_one (f := fun ell : ℤ => q ^ |ell|.toNat) h1 h2
    have hpos := hg.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero] at hpos
    have hp : ∑' n : ℕ, q ^ |(n : ℤ)|.toNat = ∑' n : ℕ, q ^ n := tsum_congr fun n => by simp
    have hn : ∑' n : ℕ, q ^ |-(n + 1 : ℤ)|.toNat = ∑' n : ℕ, q ^ (n + 1) :=
      tsum_congr fun n => by rw [hneg_abs n]
    linarith
  have hts_val : ∑' ell : ℤ, q ^ |ell|.toNat ≤ 116 / 100 := by
    rw [hts_int]
    have hg : ∑' k : ℕ, q ^ (k + 1) = q * (1 - q)⁻¹ := by
      have : ∀ k, q ^ (k + 1) = q * q ^ k := fun k => by rw [pow_succ']
      simp_rw [this]; rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
    rw [hg]
    have : q * (1 - q)⁻¹ ≤ 0.072 * (1 - 0.072)⁻¹ := by
      have h1 : (1 - q)⁻¹ ≤ (1 - 0.072 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      exact mul_le_mul hq_le h1 (inv_nonneg.mpr (by linarith)) (by norm_num)
    norm_num at this; linarith
  calc ∑' ell : ℤ, (1 + |y + (ell : ℝ) * (M : ℝ)| / B) ^ 4 *
          Real.exp (-Real.pi / 2 * ((y + (ell : ℝ) * (M : ℝ)) ^ 2 - y ^ 2))
      ≤ ∑' ell : ℤ, (1 + (M : ℝ) / (2 * B)) ^ 4 * q ^ |ell|.toNat := by
        refine hsum.tsum_le_tsum (fun ell => ?_) hdom
        have := hfac_pt ell
        rwa [show Real.exp (-((2 * Real.pi - 1) / 2) * (|ell|.toNat : ℝ)) = q ^ |ell|.toNat by
          dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring] at this
    _ = (1 + (M : ℝ) / (2 * B)) ^ 4 * ∑' ell : ℤ, q ^ |ell|.toNat := tsum_mul_left
    _ ≤ (116 / 100 : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4 := by nlinarith [pow_nonneg (show 0 ≤ 1 + (M : ℝ) / (2 * B) by positivity) 4]

/-- Piece-3 coefficient quadrature target `L_hi(y)` and GL node count `n_hi(y)` (with `d₃ = 0.62`). -/
noncomputable def piece3Lhi (B eps1 lam y : ℝ) (M : ℕ) : ℝ :=
  Real.log (16 * 17 * (116 / 100) * cNorm lam * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4 / eps1) +
    Real.pi * y ^ 2 / 2

noncomputable def piece3Nhi (lam y Lhi : ℝ) : ℕ :=
  if Lhi ≤ Real.pi * y ^ 2 then 0
  else
    let tb := Real.log (Lhi / (Real.pi * y ^ 2)) / 2
    let d3 : ℝ := 62 / 100
    let s := 2 * d3 / tb
    let rho3 := s + Real.sqrt (1 + s ^ 2)
    let G3 := Real.pi * lam ^ 2 * (Real.sin d3) ^ 2 / Real.cos (2 * d3)
    Nat.ceil ((Lhi + G3 + Real.log ((201 / 100) * tb / (1 - rho3⁻¹ ^ 2))) / (2 * Real.log rho3))

/-- Unconditional cutoff-branch error bound: when `π y² ≥ L_hi(y)`, setting `R_hi^num(y) = 0`
incurs error `≤ C_norm(λ) exp(-L_hi(y))`. -/
theorem piece3_cutoff_err_le {lam y Lhi : ℝ} (hlam : 0 < lam) (hy : y ≠ 0) (hLhi : 1 ≤ Lhi)
    (hcut : Lhi ≤ Real.pi * y ^ 2) :
    |Rhi lam y - 0| ≤ cNorm lam * Real.exp (-Lhi) := by
  rw [sub_zero]
  refine (abs_Rhi_le hlam hy).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (cNorm_pos hlam).le
  have hden : 1 ≤ 2 * Real.pi * y ^ 2 := by linarith
  have h1 : Real.exp (-Real.pi * y ^ 2) / (2 * Real.pi * y ^ 2) ≤ Real.exp (-Real.pi * y ^ 2) :=
    div_le_self (Real.exp_pos _).le hden
  exact h1.trans (Real.exp_le_exp.mpr (by linarith))

/-- Explicit isolated hypothesis for the 1D strip Gauss-Legendre error on the Piece-3 `sinh` map
(all algebraic tail bounds, cutoff branch, weight-sum bound, and `ε₁/150` perturbation bound are
proved unconditionally in this module). -/
structure Piece3GLHyp (B eps1 lam : ℝ) (M : ℕ) where
  Rhi_num : ℝ → ℝ
  err_le : ∀ y : ℝ, |y| ≤ ((M : ℝ) - 1) / 2 →
    |Rhi lam y - Rhi_num y| ≤ cNorm lam * Real.exp (-piece3Lhi B eps1 lam y M)

/-- Unconditional Piece-3 quadrature error (`≤ ε₁/8`) and weight perturbation (`≤ ε₁/150`)
from per-node error `|R_hi(y) - R_hi^num(y)| ≤ C_norm(λ) e^{-L_hi(y)}`. -/
theorem piece3_quad_and_weight_pert_le {B eps1 lam : ℝ} {M : ℕ}
    (hB : 16 ≤ B) (heps0 : 0 < eps1) (hlam0 : 0 < lam) (hM : 2 ≤ M)
    (hgl : Piece3GLHyp B eps1 lam M) :
    let h_err : ℝ → ℝ := fun y => Real.exp (Real.pi * y ^ 2 / 2) * |Rhi lam y - hgl.Rhi_num y|
    (∀ y : ℝ, |y| ≤ ((M : ℝ) - 1) / 2 →
      h_err y ≤ eps1 / (16 * 17 * (116 / 100) * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4)) ∧
    ((M : ℝ) * (eps1 / (16 * 17 * (116 / 100) * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4)) ≤ eps1 / 150) ∧
    (17 * ((M : ℝ) * (eps1 / (16 * 17 * (116 / 100) * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4)) *
      ((116 / 100) * (1 + (M : ℝ) / (2 * B)) ^ 4)) ≤ eps1 / 16) := by
  dsimp only
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hBpos : 0 < B := by linarith
  have hc_pos : 0 < cNorm lam := cNorm_pos hlam0
  have hpow_ge1 : (1 : ℝ) ≤ (1 + (M : ℝ) / (2 * B)) ^ 4 := by
    have : 1 ≤ 1 + (M : ℝ) / (2 * B) := by linarith [div_nonneg hMpos.le (by positivity : (0 : ℝ) ≤ 2 * B)]
    calc (1 : ℝ) = 1 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 4
  have hpow_pos : 0 < (1 + (M : ℝ) / (2 * B)) ^ 4 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    calc Real.exp (Real.pi * y ^ 2 / 2) * |Rhi lam y - hgl.Rhi_num y|
        ≤ Real.exp (Real.pi * y ^ 2 / 2) * (cNorm lam * Real.exp (-piece3Lhi B eps1 lam y M)) :=
          mul_le_mul_of_nonneg_left (hgl.err_le y hy) (Real.exp_pos _).le
      _ = cNorm lam * Real.exp (Real.pi * y ^ 2 / 2 - piece3Lhi B eps1 lam y M) := by
          rw [mul_left_comm, ← Real.exp_add, ← sub_eq_add_neg]
      _ = eps1 / (16 * 17 * (116 / 100) * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4) := by
          unfold piece3Lhi
          rw [show Real.pi * y ^ 2 / 2 -
              (Real.log (16 * 17 * (116 / 100) * cNorm lam * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4 / eps1) +
                Real.pi * y ^ 2 / 2) =
              -Real.log (16 * 17 * (116 / 100) * cNorm lam * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4 / eps1) by ring,
            Real.exp_neg, Real.exp_log (by positivity)]
          field_simp [ne_of_gt hc_pos, ne_of_gt hMpos, ne_of_gt hpow_pos, ne_of_gt heps0]
  · have hsimp : (M : ℝ) * (eps1 / (16 * 17 * (116 / 100) * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4)) =
        eps1 / (16 * 17 * (116 / 100) * (1 + (M : ℝ) / (2 * B)) ^ 4) := by
      field_simp [ne_of_gt hMpos]
    rw [hsimp]
    have hden : (150 : ℝ) ≤ 16 * 17 * (116 / 100) * (1 + (M : ℝ) / (2 * B)) ^ 4 := by nlinarith
    exact div_le_div_of_nonneg_left heps0.le (by norm_num) hden
  · have hsimp : 17 * ((M : ℝ) * (eps1 / (16 * 17 * (116 / 100) * (M : ℝ) * (1 + (M : ℝ) / (2 * B)) ^ 4)) *
        ((116 / 100) * (1 + (M : ℝ) / (2 * B)) ^ 4)) = eps1 / 16 := by
      field_simp [ne_of_gt hMpos, ne_of_gt hpow_pos]
    linarith

end WinRigorousLean.Piece1And3Schedule

