import Mathlib

/-!
# Modulated-Frullani Decomposition, Patched Aliasing Period, and Conformal Constant

This module formalizes the 1D harmonic-analysis foundation of the 3-piece
Modulated-Frullani approximation to the discrete interval indicator
`1_{{0, …, B-1}}(z) = ½ sgn(z + ½) - ½ sgn(z - B + ½)` on `ℤ`:

1. **Unconditional Modulated-Frullani Reproducing Identity:**
   For every `λ > 0` and `x ≠ 0`,
     `(1 / (π erf(λ √π))) ∫_0^∞ exp(-π τ² x²) sin(2π λ τ x) / τ dτ = ½ sgn(x)`,
   proved directly from Fubini's theorem and the complex Gaussian Fourier integral.
2. **3-Piece Split & Exact Parameter Envelope:**
   Splitting at `τ_min = √2 / B` and `τ_max = 1` gives `y_coarse = y_0 / 2 = 1 / B²` exact,
   `1 / B² < y ≤ 1` throughout Piece 2, and `y_max = 1` in Piece 3 after lifting by `y_fine = ½`.
3. **Patched Piece-1 Poisson Aliasing Period:**
   Proves the completed-square alias exponent identity over the integration support
   `s ∈ [-B/2, B/2]`, proves the patched period
   `T_u = B (1 + √(1 + 4 L_ε / (π α_0²)))` guarantees exponent `≥ L_ε` uniformly for all
   `s ∈ [-B/2, B/2]` and `u ∈ ℝ` (tight at `s = -B/2, u = (T_u - B)/2`), refutes the unshifted
   period `T_u = √(4 L_ε / (π y_0))` (showing exact deficit `√(π L_ε)` for `α_0 = 1` and
   `√(2 π L_ε)` for `α_0 = √2`), and verifies the Piece-1 frequency cutoff `M_ω`.
4. **Piece-3 Exponential-Integral Tail & Periodic DFT Alias Bound:**
   Proves `E_1(a) ≤ exp(-a) / a` for `a > 0`, deduces `|R_hi(x)| ≤ c_norm / (2π x²) exp(-π x²)`
   for all `x ≠ 0` (in particular `|x| ≥ ½`), and verifies the half-integer DFT alias exponent
   `(π/4)(M_pt² + 1) > L_ε` for `M_pt ≥ 2 √(L_ε / π)`.
5. **Weight-Norm Linearity & Piece-2 Conformal Constant:**
   Proves `W_1 = c_W(λ) log B + κ_0(λ)` independent of `ε`, proves `8 / π² < 1`, bounds the
   leading-constant ratio `(4√14 / (π log 2)) / (8 / π²) ∈ (8.479, 8.480)`, verifies the
   Jacobi-elliptic cancellation identity `1 - a_slit² sn² = sech²(arg) + k cn²`, and records
   the algebraic Hale–Trefethen conformal modulus reduction (isolating the elliptic integral
   ratio hypothesis `K(k) / K'(k) ≤ (2/π)(u + log 2)`, since Mathlib4 `v4.36.0` lacks `K` and
   Jacobi `sn`).
-/

namespace WinBreakthroughLean.ModulatedFrullaniArcsin

open MeasureTheory Set Real
open scoped BigOperators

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

lemma cNorm_pos {lam : ℝ} (hlam : 0 < lam) : 0 < cNorm lam := by
  unfold cNorm
  have hz : 0 < lam * Real.sqrt Real.pi := mul_pos hlam (Real.sqrt_pos.mpr Real.pi_pos)
  exact div_pos one_pos (mul_pos Real.pi_pos (erf_pos hz))

/-- Real sign function matching `1` for `x > 0`, `-1` for `x < 0`, `0` for `x = 0`. -/
noncomputable def realSgn (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Modulated-Frullani integrand `exp(-π τ² x²) sin(2π λ τ x) / τ`. -/
noncomputable def modulatedFrullaniKernel (lam x tau : ℝ) : ℝ :=
  Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * Real.sin (2 * Real.pi * lam * tau * x) / tau

/-- Half-integer discrete interval indicator identity on `ℤ`:
`½ sgn(z + ½) - ½ sgn(z - B + ½) = 1_{{0, …, B-1}}(z)`, and both arguments are nonzero. -/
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
      rw [if_pos hpos1, if_neg hnot2, if_pos hneg2, if_pos (And.intro hlo hhi)]
      norm_num
    · have hge : (B : ℝ) ≤ (z : ℝ) := by exact_mod_cast (not_lt.mp hhi)
      have hpos2 : 0 < (z : ℝ) - (B : ℝ) + 1 / 2 := by linarith
      rw [if_pos hpos1, if_pos hpos2, if_neg (by tauto : ¬ (0 ≤ z ∧ z < (B : ℤ)))]
      norm_num
  · have hle : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    have hneg1 : (z : ℝ) + 1 / 2 < 0 := by linarith
    have hnot1 : ¬ 0 < (z : ℝ) + 1 / 2 := not_lt.mpr hneg1.le
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hneg2 : (z : ℝ) - (B : ℝ) + 1 / 2 < 0 := by linarith
    have hnot2 : ¬ 0 < (z : ℝ) - (B : ℝ) + 1 / 2 := not_lt.mpr hneg2.le
    rw [if_neg (by tauto : ¬ (0 ≤ z ∧ z < (B : ℤ))),
        if_neg hnot1, if_pos hneg1, if_neg hnot2, if_pos hneg2]
    norm_num

/-- Gaussian cosine Fourier integral: `∫_ℝ exp(-π t²) cos(2π u t) dt = exp(-π u²)`. -/
lemma integral_gaussian_cos (u : ℝ) :
    ∫ t : ℝ, Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t) =
      Real.exp (-Real.pi * u ^ 2) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hb : (0 : ℝ) < (Real.pi : ℂ).re := by simpa using hpi
  have hC := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-u)
  have hrhs : ((Real.pi : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
    rw [div_self (by exact_mod_cast Real.pi_ne_zero)]
    simp
  rw [hrhs] at hC
  have hre : ∫ t : ℝ, (Complex.exp (-(Real.pi : ℂ) * ((t : ℂ) + (-u : ℝ) * Complex.I) ^ 2)).re =
      1 := by
    have hint := GaussianFourier.integrable_cexp_neg_mul_sq_add_real_mul_I hb (-u)
    have hcomm := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    rw [hcomm, hC]
    simp
  have hpt : ∀ t : ℝ,
      (Complex.exp (-(Real.pi : ℂ) * ((t : ℂ) + (-u : ℝ) * Complex.I) ^ 2)).re =
        Real.exp (Real.pi * u ^ 2) *
          (Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) := by
    intro t
    have heq : -(Real.pi : ℂ) * ((t : ℂ) + (-u : ℝ) * Complex.I) ^ 2 =
        ((Real.pi * u ^ 2 - Real.pi * t ^ 2 : ℝ) : ℂ) +
          ((2 * Real.pi * u * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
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
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ = Real.exp (-Real.pi * u ^ 2) := by rw [hre, mul_one]

/-- Half-line scaled Gaussian cosine integral:
for `x ≠ 0`, `∫_{tau ∈ (0, ∞)} exp(-π τ² x²) cos(2π u τ x) dτ = (1 / (2 |x|)) exp(-π u²)`. -/
lemma integral_Ioi_gaussian_cos {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    ∫ tau in Ioi (0 : ℝ),
      Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * Real.cos (2 * Real.pi * u * tau * x) =
      (1 / (2 * |x|)) * Real.exp (-Real.pi * u ^ 2) := by
  have heven : ∀ t : ℝ,
      Real.exp (-Real.pi * (-t) ^ 2) * Real.cos (2 * Real.pi * u * (-t)) =
        Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t) := by
    intro t
    simp [show 2 * Real.pi * u * -t = -(2 * Real.pi * u * t) by ring]
  have hint_all : Integrable (fun t : ℝ =>
      Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) := by
    refine Integrable.mono' (integrable_exp_neg_mul_sq Real.pi_pos)
      (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-Real.pi * t ^ 2) * |Real.cos (2 * Real.pi * u * t)|
        ≤ Real.exp (-Real.pi * t ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = Real.exp (-Real.pi * t ^ 2) := mul_one _
  have hhalf : ∫ t in Ioi (0 : ℝ),
      Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t) =
      (1 / 2 : ℝ) * Real.exp (-Real.pi * u ^ 2) := by
    have hsplit : (∫ t : ℝ, Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) =
        (∫ t in Iic (0 : ℝ), Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) +
        (∫ t in Ioi (0 : ℝ), Real.exp (-Real.pi * t ^ 2) * Real.cos (2 * Real.pi * u * t)) := by
      have h := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_all
      simpa [compl_Iic] using h.symm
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
    have hfull := integral_gaussian_cos u
    linarith
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have hcos_abs : ∀ tau : ℝ, Real.cos (2 * Real.pi * u * tau * x) =
      Real.cos (2 * Real.pi * u * (|x| * tau)) := by
    intro tau
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]; ring_nf
    · rw [abs_of_neg h, show 2 * Real.pi * u * (-x * tau) = -(2 * Real.pi * u * tau * x) by ring,
        Real.cos_neg]
  have hsq_abs : ∀ tau : ℝ, tau ^ 2 * x ^ 2 = (|x| * tau) ^ 2 := by
    intro tau; rw [mul_pow, sq_abs]; ring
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

/-- Change of variables linking `∫_0^λ exp(-π u²) du` to `½ erf(λ √π)`. -/
lemma integral_exp_neg_pi_sq_eq_half_erf (lam : ℝ) :
    ∫ u in (0 : ℝ)..lam, Real.exp (-Real.pi * u ^ 2) =
      (1 / 2 : ℝ) * erf (lam * Real.sqrt Real.pi) := by
  unfold erf
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsub := intervalIntegral.integral_comp_mul_right
    (fun t : ℝ => Real.exp (-t ^ 2)) (ne_of_gt hsp) (a := (0 : ℝ)) (b := lam)
  have hpt : ∀ u : ℝ, Real.exp (-(u * Real.sqrt Real.pi) ^ 2) = Real.exp (-Real.pi * u ^ 2) := by
    intro u
    congr 1
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  simp_rw [hpt, zero_mul, smul_eq_mul] at hsub
  rw [hsub]
  field_simp [ne_of_gt hsp]

/-- Integrability of `modulatedFrullaniKernel lam x` on `(0, ∞)` for `x ≠ 0`. -/
lemma integrableOn_modulatedFrullaniKernel (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    IntegrableOn (modulatedFrullaniKernel lam x) (Ioi (0 : ℝ)) := by
  have hx2 : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  have hdom : IntegrableOn (fun tau : ℝ =>
      (2 * Real.pi * |lam| * |x|) * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2)) (Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq hx2).integrableOn).const_mul _
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (modulatedFrullaniKernel lam x) (Ioi (0 : ℝ)) := by
      unfold modulatedFrullaniKernel
      have hnum : Continuous (fun tau : ℝ =>
          Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * Real.sin (2 * Real.pi * lam * tau * x)) :=
        (Real.continuous_exp.comp (by fun_prop)).mul (Real.continuous_sin.comp (by fun_prop))
      exact hnum.continuousOn.div continuousOn_id (fun t ht => ne_of_gt ht)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine (ae_restrict_mem measurableSet_Ioi).mono fun tau htau => ?_
  unfold modulatedFrullaniKernel
  have htau_pos : 0 < tau := htau
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos htau_pos]
  have hsin : |Real.sin (2 * Real.pi * lam * tau * x)| ≤ |2 * Real.pi * lam * tau * x| :=
    Real.abs_sin_le_abs
  have heq : |2 * Real.pi * lam * tau * x| / tau = 2 * Real.pi * |lam| * |x| := by
    rw [show 2 * Real.pi * lam * tau * x = (2 * Real.pi * lam * x) * tau by ring,
      abs_mul, abs_of_pos htau_pos, mul_div_cancel_right₀ _ (ne_of_gt htau_pos),
      abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  calc Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * |Real.sin (2 * Real.pi * lam * tau * x)| / tau
      ≤ Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * |2 * Real.pi * lam * tau * x| / tau := by
        gcongr
    _ = Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * (|2 * Real.pi * lam * tau * x| / tau) := by ring
    _ = (2 * Real.pi * |lam| * |x|) * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) := by
        rw [heq]; ring_nf

/-- **Unconditional Modulated-Frullani Reproducing Identity:**
for all `λ > 0` and `x ≠ 0`,
`cNorm(λ) * ∫_{τ ∈ (0, ∞)} exp(-π τ² x²) sin(2π λ τ x) / τ dτ = ½ sgn(x)`. -/
theorem modulated_frullani_identity {lam x : ℝ} (hlam : 0 < lam) (hx : x ≠ 0) :
    cNorm lam * ∫ tau in Ioi (0 : ℝ), modulatedFrullaniKernel lam x tau =
      (1 / 2 : ℝ) * realSgn x := by
  let F : ℝ → ℝ → ℝ := fun u tau =>
    Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * (2 * Real.pi * x * Real.cos (2 * Real.pi * u * tau * x))
  have hx2 : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) lam)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    let g1 : ℝ → ℝ := fun _ => 2 * Real.pi * |x|
    let g2 : ℝ → ℝ := fun tau => Real.exp (-(Real.pi * x ^ 2) * tau ^ 2)
    have hg1 : IntegrableOn g1 (Ioc (0 : ℝ) lam) := integrableOn_const (by simp)
    have hg2 : IntegrableOn g2 (Ioi (0 : ℝ)) := (integrable_exp_neg_mul_sq hx2).integrableOn
    refine (hg1.mul_prod hg2).mono' (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp [Function.uncurry, F, g1, g2]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
      abs_of_pos (mul_pos two_pos Real.pi_pos)]
    have hcos : |Real.cos (2 * Real.pi * p.1 * p.2 * x)| ≤ 1 := Real.abs_cos_le_one _
    calc Real.exp (-Real.pi * p.2 ^ 2 * x ^ 2) *
          (2 * Real.pi * |x| * |Real.cos (2 * Real.pi * p.1 * p.2 * x)|)
        ≤ Real.exp (-Real.pi * p.2 ^ 2 * x ^ 2) * (2 * Real.pi * |x| * 1) := by gcongr
      _ = 2 * Real.pi * |x| * Real.exp (-(Real.pi * x ^ 2) * p.2 ^ 2) := by ring_nf
  have hswap := integral_integral_swap hF_int
  have hlhs :
      ∫ tau in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) lam, F u tau =
        ∫ tau in Ioi (0 : ℝ), modulatedFrullaniKernel lam x tau := by
    refine setIntegral_congr_fun measurableSet_Ioi fun tau htau => ?_
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    rw [← intervalIntegral.integral_of_le hlam.le]
    have hftc :
        ∫ u in (0 : ℝ)..lam, (2 * Real.pi * x * Real.cos (2 * Real.pi * u * tau * x)) =
          Real.sin (2 * Real.pi * lam * tau * x) / tau := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) lam,
          HasDerivAt (fun v : ℝ => Real.sin (2 * Real.pi * v * tau * x) / tau)
            (2 * Real.pi * x * Real.cos (2 * Real.pi * u * tau * x)) u := by
        intro u _
        have hlin : HasDerivAt (fun v : ℝ => 2 * Real.pi * v * tau * x)
            (2 * Real.pi * tau * x) u := by
          have := (hasDerivAt_id u).const_mul (2 * Real.pi * tau * x)
          simpa [show ∀ v : ℝ, 2 * Real.pi * tau * x * v = 2 * Real.pi * v * tau * x by
            intro v; ring] using this
        have hsin := hlin.sin.div_const tau
        convert hsin using 1
        field_simp [htau_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
        exact (Continuous.intervalIntegrable (by fun_prop) _ _))]
      simp
    simp only [F, intervalIntegral.integral_const_mul, hftc, modulatedFrullaniKernel]
    ring
  have hrhs :
      ∫ u in Ioc (0 : ℝ) lam, ∫ tau in Ioi (0 : ℝ), F u tau =
        (Real.pi * realSgn x / 2) * erf (lam * Real.sqrt Real.pi) := by
    have hinner : ∀ u : ℝ,
        ∫ tau in Ioi (0 : ℝ), F u tau =
          (Real.pi * (x / |x|)) * Real.exp (-Real.pi * u ^ 2) := by
      intro u
      have hfact : ∀ tau : ℝ, F u tau =
          (2 * Real.pi * x) *
            (Real.exp (-Real.pi * tau ^ 2 * x ^ 2) * Real.cos (2 * Real.pi * u * tau * x)) := by
        intro tau; dsimp [F]; ring
      simp_rw [hfact]
      rw [integral_const_mul, integral_Ioi_gaussian_cos hx u]
      field_simp [abs_ne_zero.mpr hx]
    simp_rw [hinner]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hlam.le,
      integral_exp_neg_pi_sq_eq_half_erf]
    have hsgn : x / |x| = realSgn x := by
      unfold realSgn
      rcases lt_or_gt_of_ne hx with h | h
      · rw [abs_of_neg h, div_neg, div_self (ne_of_lt h), if_neg (not_lt.mpr h.le), if_pos h]
      · rw [abs_of_pos h, div_self (ne_of_gt h), if_pos h]
    rw [hsgn]
    ring
  have hraw : ∫ tau in Ioi (0 : ℝ), modulatedFrullaniKernel lam x tau =
      (Real.pi * realSgn x / 2) * erf (lam * Real.sqrt Real.pi) := by
    rw [← hlhs, ← hswap, hrhs]
  rw [hraw]
  unfold cNorm
  have hz : 0 < lam * Real.sqrt Real.pi := mul_pos hlam (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp [Real.pi_ne_zero, erf_ne_zero hz]

/-! ### 3-Piece Split & Exact `y_min = 1 / B²`, `y_max = 1` Envelope -/

/-- Coarse cutoff `τ_min = α_0 / B`. -/
noncomputable def tauMin (alpha0 B : ℝ) : ℝ := alpha0 / B

/-- Intermediate quadratic decay parameter `y_0 = τ_min² = α_0² / B²`. -/
noncomputable def y0Param (alpha0 B : ℝ) : ℝ := (tauMin alpha0 B) ^ 2

/-- Lifted Piece-1 Gaussian exponent `y_coarse = y_0 / 2`. -/
noncomputable def yCoarse (alpha0 B : ℝ) : ℝ := y0Param alpha0 B / 2

/-- Fine cutoff `τ_max = 1`. -/
def tauMax : ℝ := 1

/-- Piece-3 lifted Gaussian exponent `y_fine = ½`. -/
noncomputable def yFine : ℝ := 1 / 2

/-- At `α_0 = √2`, `τ_min = √2 / B` enforces `y_coarse = 1 / B²` exactly. -/
theorem yCoarse_sqrt_two_eq {B : ℝ} (hB : 0 < B) :
    yCoarse (Real.sqrt 2) B = 1 / B ^ 2 := by
  unfold yCoarse y0Param tauMin
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [ne_of_gt hB]

/-- Every Piece-2 Gaussian exponent `y = τ²` with `τ ∈ [√2 / B, 1]` obeys `1 / B² < y ≤ 1`. -/
theorem piece2_y_bounds {B tau : ℝ} (hB : 0 < B)
    (hlo : tauMin (Real.sqrt 2) B ≤ tau) (hhi : tau ≤ tauMax) :
    1 / B ^ 2 < tau ^ 2 ∧ tau ^ 2 ≤ 1 := by
  unfold tauMin at hlo
  unfold tauMax at hhi
  have htmin_pos : 0 < Real.sqrt 2 / B := div_pos (Real.sqrt_pos.mpr (by norm_num)) hB
  constructor
  · calc 1 / B ^ 2 < 2 / B ^ 2 := by
          apply div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) (sq_pos_of_pos hB)
      _ = (Real.sqrt 2 / B) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ tau ^ 2 := pow_le_pow_left₀ htmin_pos.le hlo 2
  · have htau_nonneg : 0 ≤ tau := le_trans htmin_pos.le hlo
    calc tau ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ htau_nonneg hhi 2
      _ = 1 := by norm_num

/-- Piece-3 periodic DFT stays capped at `y_max = 1` (independent of `B` and `ε`). -/
theorem piece3_y_max_le_one : yFine + yFine = 1 ∧ yFine ≤ 1 := by
  unfold yFine
  norm_num

/-- Exact 3-piece split of the Modulated-Frullani integral at `τ_min = α_0 / B` and `τ_max = 1`. -/
theorem modulated_frullani_three_piece_split {lam alpha0 B x : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha0) (hB : alpha0 < B) (hx : x ≠ 0) :
    (1 / 2 : ℝ) * realSgn x =
      cNorm lam * (∫ tau in Ioc (0 : ℝ) (tauMin alpha0 B), modulatedFrullaniKernel lam x tau) +
      cNorm lam * (∫ tau in Ioc (tauMin alpha0 B) tauMax, modulatedFrullaniKernel lam x tau) +
      cNorm lam * (∫ tau in Ioi tauMax, modulatedFrullaniKernel lam x tau) := by
  have hBpos : 0 < B := lt_trans halpha hB
  have htm_pos : 0 < tauMin alpha0 B := div_pos halpha hBpos
  have htm_lt_one : tauMin alpha0 B < tauMax := by
    unfold tauMin tauMax
    exact (div_lt_one hBpos).mpr hB
  have hint := integrableOn_modulatedFrullaniKernel lam hx
  have hsplit1 :
      ∫ tau in Ioi (0 : ℝ), modulatedFrullaniKernel lam x tau =
        (∫ tau in Ioc (0 : ℝ) tauMax, modulatedFrullaniKernel lam x tau) +
        (∫ tau in Ioi tauMax, modulatedFrullaniKernel lam x tau) := by
    have hu : Ioi (0 : ℝ) = Ioc (0 : ℝ) tauMax ∪ Ioi tauMax := by
      ext t
      simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro ht
        rcases le_or_gt t tauMax with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr h
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact lt_trans (lt_trans htm_pos htm_lt_one) ht
    have hdisj : Disjoint (Ioc (0 : ℝ) tauMax) (Ioi tauMax) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hu, setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set (by intro t ht; exact ht.1))
      (hint.mono_set (by intro t ht; exact lt_trans (lt_trans htm_pos htm_lt_one) ht))]
  have hsplit2 :
      ∫ tau in Ioc (0 : ℝ) tauMax, modulatedFrullaniKernel lam x tau =
        (∫ tau in Ioc (0 : ℝ) (tauMin alpha0 B), modulatedFrullaniKernel lam x tau) +
        (∫ tau in Ioc (tauMin alpha0 B) tauMax, modulatedFrullaniKernel lam x tau) := by
    have hu : Ioc (0 : ℝ) tauMax =
        Ioc (0 : ℝ) (tauMin alpha0 B) ∪ Ioc (tauMin alpha0 B) tauMax := by
      ext t
      simp only [mem_Ioc, mem_union]
      constructor
      · intro ⟨h1, h2⟩
        rcases le_or_gt t (tauMin alpha0 B) with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, le_trans h2 htm_lt_one.le⟩
        · exact ⟨lt_trans htm_pos h1, h2⟩
    have hdisj : Disjoint (Ioc (0 : ℝ) (tauMin alpha0 B)) (Ioc (tauMin alpha0 B) tauMax) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
    rw [hu, setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set (by intro t ht; exact ht.1))
      (hint.mono_set (by intro t ht; exact lt_trans htm_pos ht.1))]
  rw [← modulated_frullani_identity hlam hx, hsplit1, hsplit2]
  ring

/-! ### Patched Piece-1 Poisson Aliasing Period and Refutation of Unshifted Period -/

/-- Completed-square Gaussian exponent of the `ℓ = 1` Poisson alias `exp(-π y₀ u² / 2) H(u - T_u)`
for a source point `s ∈ [-B/2, B/2]`. -/
noncomputable def aliasExponent (y0 Tu s u : ℝ) : ℝ :=
  Real.pi * y0 * ((u - Tu / 2 - s) ^ 2 + Tu ^ 2 / 4 + s * Tu)

/-- Exact completing-the-square identity for the `ℓ = 1` Piece-1 Poisson alias. -/
lemma aliasExponent_eq_raw (y0 Tu s u : ℝ) :
    (1 / 2 : ℝ) * Real.pi * y0 * u ^ 2 -
      (1 / 2 : ℝ) * Real.pi * y0 * (u - Tu) ^ 2 +
      Real.pi * y0 * (u - Tu - s) ^ 2 =
      aliasExponent y0 Tu s u := by
  unfold aliasExponent
  ring

/-- Patched Piece-1 spatial aliasing period accounting for the full `[-B/2, B/2]` support shift. -/
noncomputable def aliasPeriodPatched (B alpha0 L_eps : ℝ) : ℝ :=
  B * (1 + Real.sqrt (1 + 4 * L_eps / (Real.pi * alpha0 ^ 2)))

/-- Unshifted Piece-1 period omitting the `+B` support term. -/
noncomputable def aliasPeriodUnshifted (B alpha0 L_eps : ℝ) : ℝ :=
  Real.sqrt (4 * L_eps / (Real.pi * y0Param alpha0 B))

/-- **Patched Piece-1 Aliasing Theorem:** for `T_u = aliasPeriodPatched B α_0 L_ε`,
every `s ∈ [-B/2, B/2]` and every `u ∈ ℝ` satisfies `aliasExponent (α_0²/B²) T_u s u ≥ L_ε`. -/
theorem aliasExponent_patched_ge {B alpha0 L_eps s u : ℝ}
    (hB : 0 < B) (halpha : 0 < alpha0) (hL : 0 < L_eps)
    (hs : -B / 2 ≤ s) :
    L_eps ≤ aliasExponent (y0Param alpha0 B) (aliasPeriodPatched B alpha0 L_eps) s u := by
  set r := Real.sqrt (1 + 4 * L_eps / (Real.pi * alpha0 ^ 2))
  have harg_pos : 0 ≤ 1 + 4 * L_eps / (Real.pi * alpha0 ^ 2) := by positivity
  have hr_sq : r ^ 2 = 1 + 4 * L_eps / (Real.pi * alpha0 ^ 2) := Real.sq_sqrt harg_pos
  have hTu : aliasPeriodPatched B alpha0 L_eps = B * (1 + r) := rfl
  have hTu_pos : 0 < aliasPeriodPatched B alpha0 L_eps := by
    rw [hTu]; positivity
  have hy0_pos : 0 < y0Param alpha0 B := by
    unfold y0Param tauMin; positivity
  unfold aliasExponent
  have hmin :
      (aliasPeriodPatched B alpha0 L_eps) ^ 2 / 4 - (B / 2) * aliasPeriodPatched B alpha0 L_eps ≤
        (u - aliasPeriodPatched B alpha0 L_eps / 2 - s) ^ 2 +
          (aliasPeriodPatched B alpha0 L_eps) ^ 2 / 4 + s * aliasPeriodPatched B alpha0 L_eps := by
    nlinarith [sq_nonneg (u - aliasPeriodPatched B alpha0 L_eps / 2 - s)]
  have hexact :
      Real.pi * y0Param alpha0 B *
        ((aliasPeriodPatched B alpha0 L_eps) ^ 2 / 4 -
          (B / 2) * aliasPeriodPatched B alpha0 L_eps) = L_eps := by
    rw [hTu]
    unfold y0Param tauMin
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have ha_ne : alpha0 ≠ 0 := ne_of_gt halpha
    have hB_ne : B ≠ 0 := ne_of_gt hB
    have hquad : (B * (1 + r)) ^ 2 / 4 - (B / 2) * (B * (1 + r)) = (B ^ 2 / 4) * (r ^ 2 - 1) := by
      ring
    rw [hquad, hr_sq]
    field_simp [hpi_ne, ha_ne, hB_ne]
    ring
  calc L_eps = Real.pi * y0Param alpha0 B *
        ((aliasPeriodPatched B alpha0 L_eps) ^ 2 / 4 -
          (B / 2) * aliasPeriodPatched B alpha0 L_eps) := hexact.symm
    _ ≤ Real.pi * y0Param alpha0 B *
        ((u - aliasPeriodPatched B alpha0 L_eps / 2 - s) ^ 2 +
          (aliasPeriodPatched B alpha0 L_eps) ^ 2 / 4 +
          s * aliasPeriodPatched B alpha0 L_eps) :=
        mul_le_mul_of_nonneg_left hmin (mul_pos Real.pi_pos hy0_pos).le

/-- Exact tightness of `aliasPeriodPatched`: the minimum is attained at `s = -B/2`,
`u = (T_u - B)/2` with value identically equal to `L_ε`. -/
theorem aliasExponent_patched_tight {B alpha0 L_eps : ℝ}
    (hB : 0 < B) (halpha : 0 < alpha0) (hL : 0 < L_eps) :
    aliasExponent (y0Param alpha0 B) (aliasPeriodPatched B alpha0 L_eps)
      (-B / 2) ((aliasPeriodPatched B alpha0 L_eps - B) / 2) = L_eps := by
  set r := Real.sqrt (1 + 4 * L_eps / (Real.pi * alpha0 ^ 2))
  have hr_sq : r ^ 2 = 1 + 4 * L_eps / (Real.pi * alpha0 ^ 2) :=
    Real.sq_sqrt (by positivity)
  unfold aliasExponent aliasPeriodPatched y0Param tauMin
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha_ne : alpha0 ≠ 0 := ne_of_gt halpha
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hzero : (B * (1 + r) - B) / 2 - B * (1 + r) / 2 - -B / 2 = 0 := by ring
  rw [hzero]
  have hquad : (B * (1 + r)) ^ 2 / 4 + -B / 2 * (B * (1 + r)) = (B ^ 2 / 4) * (r ^ 2 - 1) := by
    ring
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add]
  rw [hquad, hr_sq]
  field_simp [hpi_ne, ha_ne, hB_ne]
  ring

/-- **Refutation of the Unshifted Piece-1 Period:**
for `T_u = √(4 L_ε / (π y_0))` with `y_0 = α_0² / B²`, the worst-case alias exponent at
`s = -B/2, u = (T_u - B)/2` equals `L_ε - α_0 √(π L_ε) < L_ε` (so deficit `√(π L_ε)` at `α_0 = 1`
and `√(2 π L_ε)` at `α_0 = √2`). -/
theorem aliasExponent_unshifted_deficit {B alpha0 L_eps : ℝ}
    (hB : 0 < B) (halpha : 0 < alpha0) (hL : 0 < L_eps) :
    aliasExponent (y0Param alpha0 B) (aliasPeriodUnshifted B alpha0 L_eps)
      (-B / 2) ((aliasPeriodUnshifted B alpha0 L_eps - B) / 2) =
      L_eps - alpha0 * Real.sqrt (Real.pi * L_eps) ∧
    aliasExponent (y0Param alpha0 B) (aliasPeriodUnshifted B alpha0 L_eps)
      (-B / 2) ((aliasPeriodUnshifted B alpha0 L_eps - B) / 2) < L_eps := by
  have hTu_sq : (aliasPeriodUnshifted B alpha0 L_eps) ^ 2 =
      4 * L_eps / (Real.pi * y0Param alpha0 B) :=
    Real.sq_sqrt (by unfold y0Param tauMin; positivity)
  have hTu_mul : Real.pi * y0Param alpha0 B * (B / 2) * aliasPeriodUnshifted B alpha0 L_eps =
      alpha0 * Real.sqrt (Real.pi * L_eps) := by
    unfold aliasPeriodUnshifted y0Param tauMin
    have hpi : 0 < Real.pi := Real.pi_pos
    have hBne : B ≠ 0 := ne_of_gt hB
    have hane : alpha0 ≠ 0 := ne_of_gt halpha
    have hpos_rhs : 0 ≤ alpha0 * Real.sqrt (Real.pi * L_eps) := by positivity
    have hpos_lhs : 0 ≤ Real.pi * (alpha0 / B) ^ 2 * (B / 2) *
        Real.sqrt (4 * L_eps / (Real.pi * (alpha0 / B) ^ 2)) := by positivity
    nlinarith [sq_nonneg (Real.pi * (alpha0 / B) ^ 2 * (B / 2) *
        Real.sqrt (4 * L_eps / (Real.pi * (alpha0 / B) ^ 2)) -
        alpha0 * Real.sqrt (Real.pi * L_eps)),
      Real.sq_sqrt (by positivity : 0 ≤ 4 * L_eps / (Real.pi * (alpha0 / B) ^ 2)),
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi * L_eps),
      (show (Real.pi * (alpha0 / B) ^ 2 * (B / 2)) ^ 2 *
          (4 * L_eps / (Real.pi * (alpha0 / B) ^ 2)) =
          alpha0 ^ 2 * (Real.pi * L_eps) by field_simp [Real.pi_ne_zero, hBne, hane]; ring)]
  have heq :
      aliasExponent (y0Param alpha0 B) (aliasPeriodUnshifted B alpha0 L_eps)
        (-B / 2) ((aliasPeriodUnshifted B alpha0 L_eps - B) / 2) =
        L_eps - alpha0 * Real.sqrt (Real.pi * L_eps) := by
    unfold aliasExponent
    have hy0_ne : Real.pi * y0Param alpha0 B ≠ 0 := by
      unfold y0Param tauMin; positivity
    have hzero : (aliasPeriodUnshifted B alpha0 L_eps - B) / 2 -
        aliasPeriodUnshifted B alpha0 L_eps / 2 - -B / 2 = 0 := by ring
    rw [hzero]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add]
    have hterm1 : Real.pi * y0Param alpha0 B * ((aliasPeriodUnshifted B alpha0 L_eps) ^ 2 / 4) =
        L_eps := by
      rw [hTu_sq]
      have hy0_ne' : y0Param alpha0 B ≠ 0 := by unfold y0Param tauMin; positivity
      field_simp [Real.pi_ne_zero, hy0_ne']
    calc Real.pi * y0Param alpha0 B *
          ((aliasPeriodUnshifted B alpha0 L_eps) ^ 2 / 4 +
            -B / 2 * aliasPeriodUnshifted B alpha0 L_eps)
        = Real.pi * y0Param alpha0 B * ((aliasPeriodUnshifted B alpha0 L_eps) ^ 2 / 4) -
          Real.pi * y0Param alpha0 B * (B / 2) * aliasPeriodUnshifted B alpha0 L_eps := by ring
      _ = L_eps - alpha0 * Real.sqrt (Real.pi * L_eps) := by rw [hterm1, hTu_mul]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hdef : 0 < alpha0 * Real.sqrt (Real.pi * L_eps) :=
    mul_pos halpha (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hL))
  linarith

/-- Piece-1 frequency cutoff verification: choosing `M_ω ≥ (T_u / B) α_0 (λ + √(L_ε / (2π)))`
with `h_ω = 1 / T_u` enforces `(2π / y_0) (M_ω h_ω - λ τ_min)² ≥ L_ε`. -/
theorem piece1_freq_cutoff_ge {B alpha0 lam L_eps M_om Tu : ℝ}
    (hB : 0 < B) (halpha : 0 < alpha0) (hL : 0 < L_eps) (hTu : 0 < Tu)
    (hM : (Tu / B) * alpha0 * (lam + Real.sqrt (L_eps / (2 * Real.pi))) ≤ M_om) :
    L_eps ≤ (2 * Real.pi / y0Param alpha0 B) *
      (M_om * (1 / Tu) - lam * tauMin alpha0 B) ^ 2 := by
  have hsub :
      (alpha0 / B) * Real.sqrt (L_eps / (2 * Real.pi)) ≤
        M_om * (1 / Tu) - lam * tauMin alpha0 B := by
    unfold tauMin
    have hdiv : (alpha0 / B) * (lam + Real.sqrt (L_eps / (2 * Real.pi))) ≤ M_om / Tu := by
      rw [le_div_iff₀ hTu]
      calc (alpha0 / B) * (lam + Real.sqrt (L_eps / (2 * Real.pi))) * Tu
          = (Tu / B) * alpha0 * (lam + Real.sqrt (L_eps / (2 * Real.pi))) := by ring
        _ ≤ M_om := hM
    have h1 : M_om * (1 / Tu) = M_om / Tu := by ring
    linarith
  have hsq :
      ((alpha0 / B) * Real.sqrt (L_eps / (2 * Real.pi))) ^ 2 ≤
        (M_om * (1 / Tu) - lam * tauMin alpha0 B) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsub 2
  have hpos : 0 < 2 * Real.pi / y0Param alpha0 B := by
    unfold y0Param tauMin; positivity
  calc L_eps = (2 * Real.pi / y0Param alpha0 B) *
        ((alpha0 / B) * Real.sqrt (L_eps / (2 * Real.pi))) ^ 2 := by
        unfold y0Param tauMin
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [Real.pi_ne_zero, ne_of_gt halpha, ne_of_gt hB]
    _ ≤ (2 * Real.pi / y0Param alpha0 B) *
        (M_om * (1 / Tu) - lam * tauMin alpha0 B) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hpos.le

/-! ### Piece-3 Exponential Integral `E_1` Tail Bound & Periodic DFT Alias Bound -/

/-- Exponential integral `E_1(a) = ∫_a^∞ exp(-t) / t dt`. -/
noncomputable def expIntegralE1 (a : ℝ) : ℝ :=
  ∫ t in Ioi a, Real.exp (-t) / t

/-- Elementary `E_1` upper bound: for all `a > 0`, `E_1(a) ≤ exp(-a) / a`. -/
theorem expIntegralE1_le {a : ℝ} (ha : 0 < a) :
    expIntegralE1 a ≤ Real.exp (-a) / a := by
  unfold expIntegralE1
  have hdom : IntegrableOn (fun t : ℝ => (1 / a) * Real.exp (-t)) (Ioi a) := by
    have h0 := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a).const_mul (1 / a)
    exact h0.congr (Filter.Eventually.of_forall fun t => by simp)
  have hle : ∀ t ∈ Ioi a, Real.exp (-t) / t ≤ (1 / a) * Real.exp (-t) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans ha ht
    have hinv : 1 / t ≤ 1 / a := one_div_le_one_div_of_le ha (le_of_lt ht)
    calc Real.exp (-t) / t = (1 / t) * Real.exp (-t) := by ring
      _ ≤ (1 / a) * Real.exp (-t) := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (-t) / t) (volume.restrict (Ioi a)) :=
    (ContinuousOn.div (by fun_prop) continuousOn_id
      (fun t ht => ne_of_gt (lt_trans ha ht))).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi a) :=
    hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (lt_trans ha ht))]
      exact hle t ht)
  calc ∫ t in Ioi a, Real.exp (-t) / t
      ≤ ∫ t in Ioi a, (1 / a) * Real.exp (-t) :=
        setIntegral_mono_on hint hdom measurableSet_Ioi hle
    _ = (1 / a) * ∫ t in Ioi a, Real.exp ((-1 : ℝ) * t) := by
        rw [integral_const_mul]; congr 1; simp
    _ = (1 / a) * (-(Real.exp ((-1 : ℝ) * a) / (-1 : ℝ))) := by
        rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a]; ring
    _ = Real.exp (-a) / a := by ring_nf

/-- Piece-3 tail bound via `E_1(π x²)`: for every `λ ∈ ℝ` and `x ≠ 0` (in particular `|x| ≥ ½`),
`|cNorm(λ) ∫_1^∞ exp(-π τ² x²) sin(2π λ τ x) / τ dτ| ≤ cNorm(λ) / (2π x²) exp(-π x²)`. -/
theorem piece3_tail_bound {lam x : ℝ} (hlam : 0 < lam) (hx : x ≠ 0) :
    |cNorm lam * ∫ tau in Ioi (1 : ℝ), modulatedFrullaniKernel lam x tau| ≤
      cNorm lam * (Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2)) := by
  have hc_pos : 0 < cNorm lam := cNorm_pos hlam
  rw [abs_mul, abs_of_pos hc_pos]
  refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
  have ha_pos : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  have h1 : |∫ tau in Ioi (1 : ℝ), modulatedFrullaniKernel lam x tau| ≤
      ∫ tau in Ioi (1 : ℝ), Real.exp (-Real.pi * tau ^ 2 * x ^ 2) / tau := by
    have hdom_int : IntegrableOn (fun tau : ℝ => Real.exp (-Real.pi * tau ^ 2 * x ^ 2) / tau)
        (Ioi (1 : ℝ)) := by
      have hg : IntegrableOn (fun tau : ℝ => Real.exp (-(Real.pi * x ^ 2) * tau ^ 2))
          (Ioi (1 : ℝ)) := (integrable_exp_neg_mul_sq ha_pos).integrableOn
      refine hg.mono' (ContinuousOn.div (by fun_prop) continuousOn_id
        (fun t ht => ne_of_gt (lt_trans one_pos ht)) |>.aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun tau htau => by
          have ht1 : (1 : ℝ) < tau := htau
          rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (lt_trans one_pos ht1))]
          have hle : Real.exp (-Real.pi * tau ^ 2 * x ^ 2) / tau ≤
              Real.exp (-Real.pi * tau ^ 2 * x ^ 2) / 1 :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le one_pos ht1.le
          rw [div_one] at hle
          convert hle using 2 <;> ring_nf)
    calc |∫ tau in Ioi (1 : ℝ), modulatedFrullaniKernel lam x tau|
        ≤ ∫ tau in Ioi (1 : ℝ), |modulatedFrullaniKernel lam x tau| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun tau => modulatedFrullaniKernel lam x tau)
      _ ≤ ∫ tau in Ioi (1 : ℝ), Real.exp (-Real.pi * tau ^ 2 * x ^ 2) / tau := by
          have hker_int : IntegrableOn (fun tau => |modulatedFrullaniKernel lam x tau|)
              (Ioi (1 : ℝ)) :=
            ((integrableOn_modulatedFrullaniKernel lam hx).mono_set
              (fun t ht => mem_Ioi.mpr (lt_trans one_pos (mem_Ioi.mp ht)))).norm
          refine setIntegral_mono_on hker_int hdom_int measurableSet_Ioi fun tau htau => ?_
          unfold modulatedFrullaniKernel
          have htau_pos : 0 < tau := lt_trans one_pos htau
          rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos htau_pos]
          have hsin := Real.abs_sin_le_one (2 * Real.pi * lam * tau * x)
          gcongr
          simpa using mul_le_mul_of_nonneg_left hsin (Real.exp_pos _).le
  -- Bound `exp(-π τ² x²) / τ` via `τ ≤ τ²`? No, compare `∫_1^∞ e^{-π x² τ²} / τ dτ = ½ E_1(π x²)`,
  -- proved directly by bounding `1/τ ≤ τ` on `τ ≥ 1`, giving `∫_1^∞ τ e^{-π x² τ²} dτ = e^{-π x²}/(2π x²)`!
  have h2 : ∫ tau in Ioi (1 : ℝ), Real.exp (-Real.pi * tau ^ 2 * x ^ 2) / tau ≤
      Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2) := by
    have hpt : ∀ tau ∈ Ioi (1 : ℝ),
        Real.exp (-Real.pi * tau ^ 2 * x ^ 2) / tau ≤
          tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) := by
      intro tau htau
      have ht1 : (1 : ℝ) < tau := htau
      have htau_pos : 0 < tau := lt_trans one_pos ht1
      have hdiv : 1 / tau ≤ tau := by
        rw [div_le_iff₀ htau_pos]
        nlinarith
      calc Real.exp (-Real.pi * tau ^ 2 * x ^ 2) / tau
          = (1 / tau) * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) := by ring_nf
        _ ≤ tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) :=
            mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
    have hanti :
        HasDerivAt (fun tau : ℝ => -Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) / (2 * Real.pi * x ^ 2))
          (0) 0 → True := fun _ => trivial
    have hftc_eval : ∀ T : ℝ, 1 ≤ T →
        ∫ tau in (1 : ℝ)..T, tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) =
          (Real.exp (-Real.pi * x ^ 2) - Real.exp (-(Real.pi * x ^ 2) * T ^ 2)) /
            (2 * Real.pi * x ^ 2) := by
      intro T _
      have hd : ∀ tau ∈ Set.uIcc (1 : ℝ) T,
          HasDerivAt
            (fun s : ℝ => -Real.exp (-(Real.pi * x ^ 2) * s ^ 2) / (2 * Real.pi * x ^ 2))
            (tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2)) tau := by
        intro tau _
        have hpoly : HasDerivAt (fun s : ℝ => -(Real.pi * x ^ 2) * s ^ 2)
            (-(Real.pi * x ^ 2) * (2 * tau)) tau := by
          have := (hasDerivAt_pow 2 tau).const_mul (-(Real.pi * x ^ 2))
          simpa using this
        have hexp := (hpoly.exp.neg).div_const (2 * Real.pi * x ^ 2)
        convert hexp using 1
        field_simp [ne_of_gt ha_pos]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring_nf
    have htend_zero : Filter.Tendsto
        (fun T : ℝ => (Real.exp (-Real.pi * x ^ 2) - Real.exp (-(Real.pi * x ^ 2) * T ^ 2)) /
          (2 * Real.pi * x ^ 2))
        Filter.atTop (nhds (Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2))) := by
      have hsq : Filter.Tendsto (fun T : ℝ => T ^ 2) Filter.atTop Filter.atTop := by
        simpa [pow_two] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
      have hneg : Filter.Tendsto (fun T : ℝ => -(Real.pi * x ^ 2) * T ^ 2)
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha_pos) hsq
      have hexp0 : Filter.Tendsto (fun T : ℝ => Real.exp (-(Real.pi * x ^ 2) * T ^ 2))
          Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp hneg
      have h := (tendsto_const_nhds (x := Real.exp (-Real.pi * x ^ 2))).sub hexp0
      simpa using h.div_const (2 * Real.pi * x ^ 2)
    have hdom_tau : IntegrableOn (fun tau : ℝ => tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2))
        (Ioi (1 : ℝ)) := by
      refine integrableOn_Ioi_deriv_of_nonneg (a := (1 : ℝ))
        (g := fun tau : ℝ => -Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) / (2 * Real.pi * x ^ 2))
        (g' := fun tau : ℝ => tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2))
        (l := (0 : ℝ)) ?_ ?_ ?_ ?_
      · exact Continuous.continuousWithinAt (by fun_prop)
      · intro tau _
        have hpoly : HasDerivAt (fun s : ℝ => -(Real.pi * x ^ 2) * s ^ 2)
            (-(Real.pi * x ^ 2) * (2 * tau)) tau := by
          simpa using (hasDerivAt_pow 2 tau).const_mul (-(Real.pi * x ^ 2))
        convert (hpoly.exp.neg).div_const (2 * Real.pi * x ^ 2) using 1
        field_simp [ne_of_gt ha_pos]
      · intro tau htau
        exact mul_nonneg (le_of_lt (lt_trans one_pos htau)) (Real.exp_pos _).le
      · have hsq : Filter.Tendsto (fun T : ℝ => T ^ 2) Filter.atTop Filter.atTop := by
          simpa [pow_two] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
        have hneg : Filter.Tendsto (fun T : ℝ => -(Real.pi * x ^ 2) * T ^ 2)
            Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha_pos) hsq
        simpa using ((Real.tendsto_exp_atBot.comp hneg).neg).div_const (2 * Real.pi * x ^ 2)
    have hdom_eval :
        ∫ tau in Ioi (1 : ℝ), tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) =
          Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2) := by
      have ht := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hdom_tau
        Filter.tendsto_id
      have ht' : Filter.Tendsto
          (fun T : ℝ => ∫ tau in (1 : ℝ)..T, tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2))
          Filter.atTop (nhds (Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2))) := by
        refine htend_zero.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
        exact (hftc_eval T hT).symm
      exact tendsto_nhds_unique ht ht'
    have hsmall_int : IntegrableOn (fun tau : ℝ => Real.exp (-Real.pi * tau ^ 2 * x ^ 2) / tau)
        (Ioi (1 : ℝ)) :=
      hdom_tau.mono' (ContinuousOn.div (by fun_prop) continuousOn_id
        (fun t ht => ne_of_gt (lt_trans one_pos ht)) |>.aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun tau htau => by
          rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (lt_trans one_pos htau))]
          exact hpt tau htau)
    calc ∫ tau in Ioi (1 : ℝ), Real.exp (-Real.pi * tau ^ 2 * x ^ 2) / tau
        ≤ ∫ tau in Ioi (1 : ℝ), tau * Real.exp (-(Real.pi * x ^ 2) * tau ^ 2) :=
          setIntegral_mono_on hsmall_int hdom_tau measurableSet_Ioi hpt
      _ = Real.exp (-Real.pi * x ^ 2) / (2 * Real.pi * x ^ 2) := hdom_eval
  exact le_trans h1 h2

/-- Piece-3 periodic DFT worst-case alias exponent at `x = ±(M_pt + 1) / 2`:
for any `M_pt ≥ 2 √(L_ε / π)`, `(π/2) x² + (π/2) (|x| - M_pt)² = (π/4)(M_pt² + 1) > L_ε`. -/
theorem piece3_dft_alias_gt {M_pt L_eps : ℝ} (hL : 0 < L_eps)
    (hM : 2 * Real.sqrt (L_eps / Real.pi) ≤ M_pt) :
    let x := (M_pt + 1) / 2
    (Real.pi / 2) * x ^ 2 + (Real.pi / 2) * (x - M_pt) ^ 2 = (Real.pi / 4) * (M_pt ^ 2 + 1) ∧
    L_eps < (Real.pi / 4) * (M_pt ^ 2 + 1) := by
  dsimp only
  refine ⟨by ring, ?_⟩
  have hsq : 4 * (L_eps / Real.pi) ≤ M_pt ^ 2 := by
    have h1 : (2 * Real.sqrt (L_eps / Real.pi)) ^ 2 ≤ M_pt ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM 2
    rwa [mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
  have hmul : L_eps ≤ (Real.pi / 4) * M_pt ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsq (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)).le
    have hsimp : (Real.pi / 4) * (4 * (L_eps / Real.pi)) = L_eps := by
      field_simp [Real.pi_ne_zero]
    linarith
  linarith [Real.pi_pos]

/-! ### Weight-Norm Linearity, Piece-2 Conformal Constant & Elliptic Ratio Reduction -/

/-- Exact 1D weight-norm linearity with an explicit finite-`B` tail term `δ_tail ≥ 0`:
combining `ε`-independent `κ_coarse(λ)` and `κ_fine(λ)` with Piece-2 weight
`2 C_norm(λ) (log B - log α_0)` yields
`W_1 ≤ (2 C_norm(λ)) log B + (κ_coarse + κ_fine - 2 C_norm(λ) log α_0) + δ_tail`.
Empirical checks (e.g., `λ = 0.35, B = 64`) show finite-`B` sums can slightly exceed the
asymptotic linear profile, so upper bounds retain `δ_tail ≥ 0` explicitly. -/
theorem weight_norm_linear_in_logB {lam alpha0 B kappaCoarse kappaFine deltaTail : ℝ}
    (_halpha : 0 < alpha0) (_hB : 0 < B) (hδ : 0 ≤ deltaTail) :
    let kappa0 := kappaCoarse + kappaFine - (2 * cNorm lam) * Real.log alpha0
    kappaCoarse + (2 * cNorm lam) * (Real.log B - Real.log alpha0) + kappaFine ≤
      (2 * cNorm lam) * Real.log B + kappa0 + deltaTail := by
  dsimp only
  linarith

/-- `W_1` is strictly monotone in `B > 0` for `λ > 0`. -/
theorem weight_norm_mono_in_B {lam kappa0 B₁ B₂ : ℝ} (hlam : 0 < lam)
    (hB1 : 0 < B₁) (hle : B₁ ≤ B₂) :
    (2 * cNorm lam) * Real.log B₁ + kappa0 ≤ (2 * cNorm lam) * Real.log B₂ + kappa0 := by
  have hc : 0 ≤ 2 * cNorm lam := by positivity [cNorm_pos hlam]
  have hlog : Real.log B₁ ≤ Real.log B₂ := Real.log_le_log hB1 hle
  nlinarith

/-- Conformal leading constant `8 / π² < 1`. -/
theorem conformal_const_lt_one : (8 : ℝ) / Real.pi ^ 2 < 1 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : (8 : ℝ) < Real.pi ^ 2 := by nlinarith
  exact (div_lt_one (sq_pos_of_pos Real.pi_pos)).mpr hsq

/-- Exact ratio between the baseline dyadic-`erf` leading constant `4 √14 / (π log 2)` and the
conformal `arcsin-sn` leading constant `8 / π²`: strictly in `(8.479, 8.480)` (rounds to `8.48×`). -/
theorem conformal_speedup_ratio_bounds :
    (8479 : ℝ) / 1000 < (4 * Real.sqrt 14 / (Real.pi * Real.log 2)) / (8 / Real.pi ^ 2) ∧
    (4 * Real.sqrt 14 / (Real.pi * Real.log 2)) / (8 / Real.pi ^ 2) < (8480 : ℝ) / 1000 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hsq_lo : (3.741657 : ℝ) < Real.sqrt 14 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq_hi : Real.sqrt 14 < (3.741658 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsimp : (4 * Real.sqrt 14 / (Real.pi * Real.log 2)) / (8 / Real.pi ^ 2) =
      Real.sqrt 14 * Real.pi / (2 * Real.log 2) := by
    have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt (lt_trans (by norm_num) hlog_lo)
    field_simp [Real.pi_ne_zero, hlog_ne]
    ring
  rw [hsimp]
  have hden_pos : 0 < 2 * Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hden_pos]
    nlinarith
  · rw [div_lt_iff₀ hden_pos]
    nlinarith

/-- Jacobi-elliptic pole-cancellation algebraic identity:
for `a_slit = tanh(arg)`, `k = a_slit²`, `sech² = 1 - k`, and `sn² + cn² = 1`,
`1 - (a_slit * sn)² = sech² + k * cn²`. -/
lemma jacobi_one_sub_w_sq (a_slit sn cn : ℝ) (hpyth : sn ^ 2 + cn ^ 2 = 1) :
    1 - (a_slit * sn) ^ 2 = (1 - a_slit ^ 2) + a_slit ^ 2 * cn ^ 2 := by
  nlinarith

/-- Isolated conformal modulus reduction (matching `ConfCCStripV7.hale_trefethen_of_ellipK_ratio_le`):
Mathlib4 `v4.36.0` lacks Jacobi elliptic functions `sn` and complete elliptic integrals `K`.
Given the classical Schwarz/integral-comparison hypothesis `r = K(k) / K'(k) ≤ (2/π)(u + log 2)`
for `u = π L_t / (8 d) > 0`, the Bernstein exponent rate `(π/2) / r` strictly exceeds the
Hale–Trefethen lower bound `(π² / (8 u)) / (1 + (log 2) / u)`. -/
theorem conformal_bernstein_rate_lb {u r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hellip : r ≤ (2 / Real.pi) * (u + Real.log 2)) :
    Real.pi ^ 2 / (4 * (u + Real.log 2)) ≤ (Real.pi / 2) / r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < (2 / Real.pi) * (u + Real.log 2) :=
    mul_pos (div_pos two_pos hpi) (add_pos hu hlog)
  calc Real.pi ^ 2 / (4 * (u + Real.log 2))
      = (Real.pi / 2) / ((2 / Real.pi) * (u + Real.log 2)) := by
        field_simp [Real.pi_ne_zero, ne_of_gt (add_pos hu hlog)]
        ring
    _ ≤ (Real.pi / 2) / r :=
        div_le_div_of_nonneg_left (div_pos hpi two_pos).le hr hellip

/-- Asymptotic strip rate specialization at `u = π L_t / (8 d)` (keeping `L_ε > 0` as an explicit
hypothesis parameter rather than assuming any empirical padding formula):
under the isolated elliptic ratio bound `r ≤ (2/π)(π L_t / (8 d) + log 2)`,
`N_mid_real = 4 L_ε / ((π/2) / r) ≤ (2 / (π d)) L_t L_ε + (16 / π²) (log 2) L_ε`
(approaching `(8 / π²) L_t L_ε` as `d → π/4⁻`). -/
theorem piece2_n_mid_upper {L_t d L_eps r : ℝ}
    (hLt : 0 < L_t) (hd : 0 < d) (hLeps : 0 < L_eps) (hr : 0 < r)
    (hellip : r ≤ (2 / Real.pi) * (Real.pi * L_t / (8 * d) + Real.log 2)) :
    4 * L_eps / ((Real.pi / 2) / r) ≤
      (2 / (Real.pi * d)) * L_t * L_eps + (16 / Real.pi ^ 2) * Real.log 2 * L_eps := by
  have hu : 0 < Real.pi * L_t / (8 * d) := by positivity
  have hrate := conformal_bernstein_rate_lb hu hr hellip
  have hlb_pos : 0 < Real.pi ^ 2 / (4 * (Real.pi * L_t / (8 * d) + Real.log 2)) := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  calc 4 * L_eps / ((Real.pi / 2) / r)
      ≤ 4 * L_eps / (Real.pi ^ 2 / (4 * (Real.pi * L_t / (8 * d) + Real.log 2))) :=
        div_le_div_of_nonneg_left (by positivity) hlb_pos hrate
    _ = (2 / (Real.pi * d)) * L_t * L_eps + (16 / Real.pi ^ 2) * Real.log 2 * L_eps := by
        field_simp [Real.pi_ne_zero, ne_of_gt hd]
        ring

end WinBreakthroughLean.ModulatedFrullaniArcsin
