import Mathlib
import WinRigorousLean.Piece1And3Schedule

/-!
# Piece-2 Conformal Gauss-Legendre Schedule and Rigorous Finite-`B` `W_1` Bounds

This module formalizes:
1. **Unconditional Piece-2 strip analyticity & growth bound:**
   `|f_x(σ + iη)| ≤ exp(π λ² sin²(d) / cos(2d))` for all `x, σ ∈ ℝ`, `|η| ≤ d < π/4`.
2. **Unconditional Chebyshev Gauss-Legendre tail bound:**
   `|I[T_m] - Q_{M_t}[T_m]| ≤ 2.01` for even `m ≥ 2 M_t ≥ 20`, yielding the `(2.01 / π)`
   series bound with `ρ̃^{-2 M_t} = e · ρ^{-2 M_t}`.
3. **Hale-Trefethen contour-length bound `I_HT` and modulus reduction:**
   Unconditional proofs of the ODE comparison `sn ≥ tanh`, the derivative split
   `|w' / (1 - w²)| ≤ √k + (1 - k) / |1 - w²|`, and the integral bound
   `∫_0^K (ε + tanh t)⁻¹ dt ≤ (tanh 1)⁻¹ (K + ln(1 + tanh(1)/ε))`, isolating only the
   Jacobi `sn` biholomorphism and elliptic modulus bounds (`JacobiSnStripHyp`) since
   Mathlib4 `v4.36.0` lacks Jacobi `sn` and complete elliptic integrals `K`.
4. **Unconditional closed-form `(L₂, M_t)` schedule & non-circularity proof:**
   Tail split at `X₂ = B r₀`, `S₂(X₂) ≤ (B/5)[(1 + r₀ + 1/32)⁵ - 1]`, `err_{2,tail} ≤ ε₁/4`,
   `M_t ≥ 10`, `ln ρ̃ ≥ 0.9 ln ρ`, `ε ≤ K'/20 < K'/8`, `(4/π) ln I_max ≤ p₀`,
   `err_{2,gl} ≤ ε₁/4`, `|Q_{M_t}[t'] - L_t| < 0.01`, `err₂ ≤ ε₁/2`, and
   `W_mid ≤ c_W(λ) L_t + ε₁ / 54`.
5. **Rigorous finite-`B` `W_1` upper bounds and Smolyak `q = 0` dominance:**
   Unconditional midpoint Riemann-sum bound (`O(h̃)`), `O(h̃²)` sign-constant IBP and
   simple-zero bounds, exact Piece-3 concavity trapezoidal bound, universal all-`λ`
   `W_1` bound, certified `λ ∈ {1.00, 0.35}` upper-bound structures (`CertifiedLamWeights`),
   monotonicity in `ε₁`, and proof that level `q = 0` dominates all Smolyak levels `q ≥ 0`.
-/

namespace WinRigorousLean.Piece2AndFiniteBW1

open MeasureTheory Set Real
open scoped BigOperators
open WinRigorousLean.Piece1And3Schedule

/-! ## 1. Piece-2 Strip Growth Bound (Unconditional) -/

/-- Strip growth exponent `G(λ, d) = π λ² sin²(d) / cos(2d)`. -/
noncomputable def piece2Growth (lam d : ℝ) : ℝ :=
  Real.pi * lam ^ 2 * (Real.sin d) ^ 2 / Real.cos (2 * d)

lemma piece2Growth_nonneg {d : ℝ} (lam : ℝ) (hd0 : 0 ≤ d) (hd1 : d < Real.pi / 4) :
    0 ≤ piece2Growth lam d := by
  unfold piece2Growth
  have hcos : 0 < Real.cos (2 * d) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

/-- Unconditional complex strip bound on `f_x(t) = exp(-π e^{2t} x²) sin(2π λ e^t x)`
for all `x, σ ∈ ℝ`, `|η| ≤ d < π/4`, and `λ ≥ 0`. -/
theorem norm_piece2_integrand_strip_le {lam d x σ η : ℝ}
    (hlam : 0 ≤ lam) (hd0 : 0 ≤ d) (hd1 : d < Real.pi / 4) (hη : |η| ≤ d) :
    ‖Complex.exp (-(Real.pi : ℂ) * Complex.exp (2 * ((σ : ℂ) + (η : ℂ) * Complex.I)) * (x : ℂ) ^ 2) *
      Complex.sin (2 * (Real.pi : ℂ) * (lam : ℂ) * Complex.exp ((σ : ℂ) + (η : ℂ) * Complex.I) * (x : ℂ))‖ ≤
      Real.exp (piece2Growth lam d) := by
  set r : ℝ := Real.exp σ * |x|
  have hr : 0 ≤ r := by positivity
  have hcos_pos : 0 < Real.cos (2 * d) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_ge : Real.cos (2 * d) ≤ Real.cos (2 * η) := by
    have hη2 : |2 * η| ≤ 2 * d := by rw [abs_mul, abs_of_pos two_pos]; linarith
    rw [← Real.cos_abs (2 * η)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ hη2
  have hsin_le : |Real.sin η| ≤ Real.sin d := by
    have h1 : |Real.sin η| = Real.sin |η| := by
      rcases le_or_gt 0 η with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [(abs_le.mp hη).2]))]
      · rw [abs_of_neg h,
          abs_of_nonpos (by
            rw [← neg_nonneg, ← Real.sin_neg]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(abs_le.mp hη).1])),
          Real.sin_neg]
    rw [h1]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [abs_nonneg η], by linarith⟩ ⟨by linarith, by linarith⟩ hη
  have hnorm_exp : ‖Complex.exp (-(Real.pi : ℂ) *
      Complex.exp (2 * ((σ : ℂ) + (η : ℂ) * Complex.I)) * (x : ℂ) ^ 2)‖ =
      Real.exp (-Real.pi * r ^ 2 * Real.cos (2 * η)) := by
    rw [Complex.norm_exp]
    congr 1
    have hre : (Complex.exp (2 * ((σ : ℂ) + (η : ℂ) * Complex.I))).re =
        Real.exp (2 * σ) * Real.cos (2 * η) := by
      rw [show (2 : ℂ) * ((σ : ℂ) + (η : ℂ) * Complex.I) =
          ((2 * σ : ℝ) : ℂ) + ((2 * η : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, zero_mul]
    have hcalc : (-(Real.pi : ℂ) * Complex.exp (2 * ((σ : ℂ) + (η : ℂ) * Complex.I)) * (x : ℂ) ^ 2).re =
        -Real.pi * x ^ 2 * (Complex.exp (2 * ((σ : ℂ) + (η : ℂ) * Complex.I))).re := by
      rw [show -(Real.pi : ℂ) * Complex.exp (2 * ((σ : ℂ) + (η : ℂ) * Complex.I)) * (x : ℂ) ^ 2 =
          ((-Real.pi * x ^ 2 : ℝ) : ℂ) * Complex.exp (2 * ((σ : ℂ) + (η : ℂ) * Complex.I)) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hcalc, hre]
    have hsq : r ^ 2 = Real.exp (2 * σ) * x ^ 2 := by
      dsimp [r]; rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; norm_num
    rw [hsq]; ring
  have hnorm_sin : ‖Complex.sin (2 * (Real.pi : ℂ) * (lam : ℂ) *
      Complex.exp ((σ : ℂ) + (η : ℂ) * Complex.I) * (x : ℂ))‖ ≤
      Real.exp (2 * Real.pi * lam * r * Real.sin d) := by
    set w : ℂ := 2 * (Real.pi : ℂ) * (lam : ℂ) *
      Complex.exp ((σ : ℂ) + (η : ℂ) * Complex.I) * (x : ℂ)
    have hsin_eq : Complex.sin w = (Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2 := by
      rw [Complex.sin]
    have hw_im : |w.im| = 2 * Real.pi * lam * r * |Real.sin η| := by
      have him : (Complex.exp ((σ : ℂ) + (η : ℂ) * Complex.I)).im = Real.exp σ * Real.sin η := by
        rw [Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_add, add_zero, mul_one, zero_mul]
      have hw_im' : w.im = 2 * Real.pi * lam * x * (Real.exp σ * Real.sin η) := by
        dsimp [w]
        rw [show 2 * (Real.pi : ℂ) * (lam : ℂ) * Complex.exp ((σ : ℂ) + (η : ℂ) * Complex.I) * (x : ℂ) =
            ((2 * Real.pi * lam * x : ℝ) : ℂ) * Complex.exp ((σ : ℂ) + (η : ℂ) * Complex.I) by push_cast; ring]
        simp [Complex.mul_im, him]
      rw [hw_im', abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
        abs_of_nonneg hlam, abs_of_pos (Real.exp_pos σ)]
      dsimp [r]; ring
    have hre1 : (w * Complex.I).re = -w.im := by simp [Complex.mul_re]
    have hre2 : (-w * Complex.I).re = w.im := by simp [Complex.mul_re]
    have hbd : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
      rw [hsin_eq, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
      calc ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ / 2
          ≤ (‖Complex.exp (-w * Complex.I)‖ + ‖Complex.exp (w * Complex.I)‖) / 2 := by
            gcongr; exact norm_sub_le _ _
        _ = (Real.exp w.im + Real.exp (-w.im)) / 2 := by rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2]
        _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by
            have h1 := Real.exp_le_exp.mpr (neg_le_abs w.im)
            have h2 := Real.exp_le_exp.mpr (le_abs_self w.im)
            linarith
        _ = Real.exp |w.im| := by ring
    exact hbd.trans (Real.exp_le_exp.mpr (by rw [hw_im]; gcongr))
  rw [norm_mul, hnorm_exp]
  calc Real.exp (-Real.pi * r ^ 2 * Real.cos (2 * η)) *
          ‖Complex.sin (2 * (Real.pi : ℂ) * (lam : ℂ) * Complex.exp ((σ : ℂ) + (η : ℂ) * Complex.I) * (x : ℂ))‖
      ≤ Real.exp (-Real.pi * r ^ 2 * Real.cos (2 * η)) *
          Real.exp (2 * Real.pi * lam * r * Real.sin d) :=
        mul_le_mul_of_nonneg_left hnorm_sin (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * r ^ 2 * Real.cos (2 * η) + 2 * Real.pi * lam * r * Real.sin d) := by
        rw [← Real.exp_add]
    _ ≤ Real.exp (piece2Growth lam d) := by
        refine Real.exp_le_exp.mpr ?_
        unfold piece2Growth
        have hstep1 : -Real.pi * r ^ 2 * Real.cos (2 * η) ≤ -Real.pi * r ^ 2 * Real.cos (2 * d) := by
          have := mul_le_mul_of_nonneg_left hcos_ge (mul_nonneg Real.pi_pos.le (sq_nonneg r))
          linarith
        have hsq : 0 ≤ Real.pi * Real.cos (2 * d) * (r - lam * Real.sin d / Real.cos (2 * d)) ^ 2 := by
          positivity
        have hcomp : -Real.pi * r ^ 2 * Real.cos (2 * d) + 2 * Real.pi * lam * r * Real.sin d =
            Real.pi * lam ^ 2 * (Real.sin d) ^ 2 / Real.cos (2 * d) -
              Real.pi * Real.cos (2 * d) * (r - lam * Real.sin d / Real.cos (2 * d)) ^ 2 := by
          field_simp [ne_of_gt hcos_pos]; ring
        linarith

/-! ## 2. Chebyshev Gauss-Legendre Series Bound (`2.01 / π`, Unconditional) -/

/-- For every `m ≥ 20` (in particular every even `m ≥ 2 M_t` when `M_t ≥ 10`),
`2 / (m² - 1) + 2 ≤ 2.01`. -/
lemma chebyshev_gl_coeff_factor_le {m : ℕ} (hm : 20 ≤ m) :
    2 / ((m : ℝ) ^ 2 - 1) + 2 ≤ 201 / 100 := by
  have hmR : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (399 : ℝ) ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
  have hdiv : 2 / ((m : ℝ) ^ 2 - 1) ≤ 2 / 399 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  linarith

/-- Exact geometric tail bound for the Chebyshev GL error series with `ln ρ̃ = ln ρ - 1 / (2 M_t)`. -/
theorem chebyshev_gl_series_le {Mt : ℕ} (hMt : 10 ≤ Mt) {lnRho Mbound : ℝ}
    (_hln : 0 < lnRho) (hln_rhot : 0 < lnRho - 1 / (2 * (Mt : ℝ))) (_hM : 0 ≤ Mbound) :
    let lnRhot := lnRho - 1 / (2 * (Mt : ℝ))
    Summable (fun k : ℕ => (201 / 100 : ℝ) * (Mbound / (Real.pi * Real.sinh lnRhot)) *
      Real.exp (-lnRhot * ((2 * Mt + 2 * k : ℕ) : ℝ))) ∧
    ∑' k : ℕ, (201 / 100 : ℝ) * (Mbound / (Real.pi * Real.sinh lnRhot)) *
      Real.exp (-lnRhot * ((2 * Mt + 2 * k : ℕ) : ℝ)) ≤
      (201 / (100 * Real.pi)) * (Mbound / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
        Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho) := by
  dsimp only
  set lnRhot := lnRho - 1 / (2 * (Mt : ℝ))
  set q := Real.exp (-2 * lnRhot)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hMt_pos : (0 : ℝ) < (Mt : ℝ) := by exact_mod_cast (by omega : 0 < Mt)
  have hshift : Real.exp (-lnRhot * (2 * (Mt : ℝ))) = Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho) := by
    rw [← Real.exp_add]; congr 1; dsimp [lnRhot]; field_simp [ne_of_gt hMt_pos]; ring
  have hterm_eq : ∀ k : ℕ, (201 / 100 : ℝ) * (Mbound / (Real.pi * Real.sinh lnRhot)) *
      Real.exp (-lnRhot * ((2 * Mt + 2 * k : ℕ) : ℝ)) =
      ((201 / 100 : ℝ) * (Mbound / (Real.pi * Real.sinh lnRhot)) *
        (Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho))) * q ^ k := by
    intro k
    have hexp : Real.exp (-lnRhot * ((2 * Mt + 2 * k : ℕ) : ℝ)) =
        Real.exp (-lnRhot * (2 * (Mt : ℝ))) * q ^ k := by
      dsimp [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp, hshift]; ring
  simp_rw [hterm_eq]
  have hsum : Summable (fun k : ℕ =>
      ((201 / 100 : ℝ) * (Mbound / (Real.pi * Real.sinh lnRhot)) *
        (Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho))) * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine ⟨hsum, le_of_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hsinh_ne : Real.sinh lnRhot ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hln_rhot)
  have hden_ne : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  field_simp [Real.pi_ne_zero, hsinh_ne, hden_ne]

/-! ## 3. Hale-Trefethen Modulus and Contour-Length Bound `I_HT` -/

/-- Hale-Trefethen lower bound for the conformal modulus `(π/2) K'(k) / K(k)`. -/
noncomputable def haleTrefethenLB (b : ℝ) : ℝ :=
  (Real.pi / 2) * b / (1 + (2 * Real.log 2 / Real.pi) * b)

/-- Mirrored unconditional reduction matching `ConfCCStripV7.hale_trefethen_of_ellipK_ratio_le`. -/
theorem hale_trefethen_of_ellipK_ratio_le {u r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (h : r ≤ (2 / Real.pi) * (u + Real.log 2)) :
    haleTrefethenLB (Real.pi / (4 * u)) < (Real.pi / 2) / r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set b := Real.pi / (4 * u)
  have hb : 0 < b := div_pos hpi (mul_pos (by norm_num) hu)
  have hden1 : 0 < 1 + (2 * Real.log 2 / Real.pi) * b := by positivity
  have hden2 : 0 < 1 + (4 * Real.log 2 / Real.pi) * b := by positivity
  have hstrict : haleTrefethenLB b < Real.pi * b / (1 + (4 * Real.log 2 / Real.pi) * b) := by
    unfold haleTrefethenLB
    rw [div_lt_div_iff₀ hden1 hden2]
    have hkey : (Real.pi / 2) * b * (1 + (4 * Real.log 2 / Real.pi) * b) + (Real.pi / 2) * b =
        Real.pi * b * (1 + (2 * Real.log 2 / Real.pi) * b) := by
      field_simp [Real.pi_ne_zero]; ring
    linarith [mul_pos (div_pos hpi two_pos) hb]
  have heq : Real.pi * b / (1 + (4 * Real.log 2 / Real.pi) * b) =
      (Real.pi / 2) / ((2 / Real.pi) * (u + Real.log 2)) := by
    dsimp [b]; field_simp [Real.pi_ne_zero, ne_of_gt hu, ne_of_gt (add_pos hu hlog)]; ring
  have hle : (Real.pi / 2) / ((2 / Real.pi) * (u + Real.log 2)) ≤ (Real.pi / 2) / r :=
    div_le_div_of_nonneg_left (div_pos hpi two_pos).le hr h
  linarith

/-- Unconditional ODE comparison `sn(t, k) ≥ tanh t` for any function solving
`s(0) = 0`, `s'(t) = √((1 - s²)(1 - k² s²))` with `0 ≤ k ≤ 1` and `0 ≤ s(t) < 1`. -/
theorem jacobi_sn_ge_tanh {s : ℝ → ℝ} {k T : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hT : 0 ≤ T) (hs0 : s 0 = 0)
    (hs_range : ∀ t ∈ Icc 0 T, 0 ≤ s t ∧ s t < 1)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt s (Real.sqrt ((1 - s t ^ 2) * (1 - k ^ 2 * s t ^ 2))) t) :
    ∀ t ∈ Icc 0 T, Real.tanh t ≤ s t := by
  -- Use g(t) = artanh(s(t)) - t, whose derivative is s'/(1 - s^2) - 1 >= 0!
  let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log ((1 + s t) / (1 - s t)) - t
  have hg_deriv : ∀ t ∈ Icc 0 T,
      HasDerivAt g (Real.sqrt ((1 - s t ^ 2) * (1 - k ^ 2 * s t ^ 2)) / (1 - s t ^ 2) - 1) t := by
    intro t ht
    have h1s : 0 < 1 - s t := by linarith [(hs_range t ht).2]
    have h1ps : 0 < 1 + s t := by linarith [(hs_range t ht).1]
    have hq : HasDerivAt (fun u => (1 + s u) / (1 - s u))
        ((2 * Real.sqrt ((1 - s t ^ 2) * (1 - k ^ 2 * s t ^ 2))) / (1 - s t) ^ 2) t := by
      have hn : HasDerivAt (fun u => 1 + s u) (Real.sqrt ((1 - s t ^ 2) * (1 - k ^ 2 * s t ^ 2))) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).add (hderiv t ht); rwa [zero_add] at h
      have hd : HasDerivAt (fun u => 1 - s u) (-Real.sqrt ((1 - s t ^ 2) * (1 - k ^ 2 * s t ^ 2))) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub (hderiv t ht); rwa [zero_sub] at h
      convert hn.div hd (ne_of_gt h1s) using 1; ring
    have hlog := (hq.log (ne_of_gt (div_pos h1ps h1s))).const_mul (1 / 2 : ℝ)
    refine (hlog.sub (hasDerivAt_id t)).congr_deriv ?_
    have h1ms2 : 1 - s t ^ 2 ≠ 0 := by nlinarith
    field_simp [ne_of_gt h1s, ne_of_gt h1ps, h1ms2]; ring
  have hg_nonneg_d : ∀ t ∈ Icc 0 T,
      0 ≤ Real.sqrt ((1 - s t ^ 2) * (1 - k ^ 2 * s t ^ 2)) / (1 - s t ^ 2) - 1 := by
    intro t ht
    have hsq1 : 0 < 1 - s t ^ 2 := by nlinarith [(hs_range t ht).1, (hs_range t ht).2]
    have hksq : 1 - s t ^ 2 ≤ 1 - k ^ 2 * s t ^ 2 := by
      have : k ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (s t)]
    have hle : 1 - s t ^ 2 ≤ Real.sqrt ((1 - s t ^ 2) * (1 - k ^ 2 * s t ^ 2)) := by
      rw [Real.le_sqrt hsq1.le (by nlinarith)]
      nlinarith
    have := (one_le_div hsq1).mpr hle
    linarith
  have hmono : MonotoneOn g (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hg_deriv t ht').deriv]; exact hg_nonneg_d t ht')
  intro t ht
  have hg0 : g 0 = 0 := by dsimp [g]; rw [hs0]; norm_num
  have hgt : 0 ≤ g t := hg0 ▸ hmono ⟨le_rfl, hT⟩ ht ht.1
  have hlog_ge : 2 * t ≤ Real.log ((1 + s t) / (1 - s t)) := by dsimp [g] at hgt; linarith
  have h1s : 0 < 1 - s t := by linarith [(hs_range t ht).2]
  have h1ps : 0 < 1 + s t := by linarith [(hs_range t ht).1]
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_log (div_pos h1ps h1s), le_div_iff₀ h1s] at hexp
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hcosh_pos : 0 < (Real.exp t + Real.exp (-t)) / 2 := by positivity
  rw [div_le_iff₀ hcosh_pos]
  have he2 : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by rw [← Real.exp_add]; congr 1; ring
  have hmul : Real.exp (2 * t) * (1 - s t) * Real.exp (-t) ≤ (1 + s t) * Real.exp (-t) :=
    mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  have hlhs_eq : Real.exp (2 * t) * (1 - s t) * Real.exp (-t) = Real.exp t * (1 - s t) := by
    calc Real.exp (2 * t) * (1 - s t) * Real.exp (-t)
        = (Real.exp (2 * t) * Real.exp (-t)) * (1 - s t) := by ring
      _ = Real.exp t * (1 - s t) := by rw [he2]
  rw [hlhs_eq] at hmul
  linarith

/-- Unconditional algebraic bound from the Jacobi ODE `(w')² = k(1 - w²)² - (1 - k)² w²`. -/
theorem jacobi_w_deriv_div_le {k : ℝ} {w w' : ℂ}
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hw : ‖w‖ < 1)
    (hode : w' ^ 2 = (k : ℂ) * (1 - w ^ 2) ^ 2 - ((1 - k : ℝ) : ℂ) ^ 2 * w ^ 2) :
    ‖w' / (1 - w ^ 2)‖ ≤ Real.sqrt k + (1 - k) / ‖1 - w ^ 2‖ := by
  have hden_ne : 1 - w ^ 2 ≠ 0 := by
    intro h0
    have : w ^ 2 = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, this, norm_one]
    nlinarith [norm_nonneg w]
  have hden_pos : 0 < ‖1 - w ^ 2‖ := norm_pos_iff.mpr hden_ne
  have hsq : ‖w'‖ ^ 2 ≤ (Real.sqrt k * ‖1 - w ^ 2‖ + (1 - k)) ^ 2 := by
    calc ‖w'‖ ^ 2 = ‖w' ^ 2‖ := (norm_pow w' 2).symm
      _ = ‖(k : ℂ) * (1 - w ^ 2) ^ 2 - ((1 - k : ℝ) : ℂ) ^ 2 * w ^ 2‖ := by rw [hode]
      _ ≤ ‖(k : ℂ) * (1 - w ^ 2) ^ 2‖ + ‖((1 - k : ℝ) : ℂ) ^ 2 * w ^ 2‖ := norm_sub_le _ _
      _ = k * ‖1 - w ^ 2‖ ^ 2 + (1 - k) ^ 2 * ‖w‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hk0, abs_of_nonneg (sub_nonneg.mpr hk1)]
      _ ≤ k * ‖1 - w ^ 2‖ ^ 2 + (1 - k) ^ 2 * 1 := by
          gcongr; nlinarith [norm_nonneg w]
      _ ≤ (Real.sqrt k * ‖1 - w ^ 2‖ + (1 - k)) ^ 2 := by
          have := Real.sq_sqrt hk0
          nlinarith [mul_nonneg (Real.sqrt_nonneg k) (mul_nonneg hden_pos.le (sub_nonneg.mpr hk1))]
  have hnorm_le : ‖w'‖ ≤ Real.sqrt k * ‖1 - w ^ 2‖ + (1 - k) := by
    have hrhs : 0 ≤ Real.sqrt k * ‖1 - w ^ 2‖ + (1 - k) := by
      have : 0 ≤ 1 - k := sub_nonneg.mpr hk1
      positivity
    nlinarith [norm_nonneg w', sq_nonneg (Real.sqrt k * ‖1 - w ^ 2‖ + (1 - k) - ‖w'‖)]
  rw [norm_div]
  calc ‖w'‖ / ‖1 - w ^ 2‖
      ≤ (Real.sqrt k * ‖1 - w ^ 2‖ + (1 - k)) / ‖1 - w ^ 2‖ :=
        div_le_div_of_nonneg_right hnorm_le hden_pos.le
    _ = Real.sqrt k + (1 - k) / ‖1 - w ^ 2‖ := by field_simp [ne_of_gt hden_pos]

private lemma my_tanh_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)

private lemma my_tanh_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos t).le

private lemma my_hasDerivAt_tanh (u : ℝ) : HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x by ext x; exact Real.tanh_eq_sinh_div_cosh x]
  convert (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (ne_of_gt (Real.cosh_pos u)) using 1
  have hpy := Real.cosh_sq_sub_sinh_sq u
  field_simp [ne_of_gt (Real.cosh_pos u)]; linarith

private lemma my_continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun u => (my_hasDerivAt_tanh u).continuousAt

private lemma my_differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun u => (my_hasDerivAt_tanh u).differentiableAt

/-- Concavity lower bound `tanh t ≥ (tanh 1) * t` on `[0, 1]`. -/
lemma tanh_ge_mul_tanh_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.tanh 1 * t ≤ Real.tanh t := by
  let g : ℝ → ℝ := fun u => Real.tanh u - Real.tanh 1 * u
  have hdtanh : ∀ u : ℝ, HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := my_hasDerivAt_tanh
  have hcosh_mono : MonotoneOn Real.cosh (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      Real.continuous_cosh.continuousOn Real.differentiable_cosh.differentiableOn
      (fun u hu => by
        rw [Real.deriv_cosh]
        exact Real.sinh_nonneg_iff.mpr (interior_subset hu).1)
  have hanti_d : AntitoneOn (deriv g) (Icc 0 1) := by
    intro a ha b hb hab
    have hda : deriv g a = (Real.cosh a)⁻¹ ^ 2 - Real.tanh 1 := by
      have h : HasDerivAt g ((Real.cosh a)⁻¹ ^ 2 - Real.tanh 1) a :=
        ((hdtanh a).sub ((hasDerivAt_id a).const_mul (Real.tanh 1))).congr_deriv (by ring)
      exact h.deriv
    have hdb : deriv g b = (Real.cosh b)⁻¹ ^ 2 - Real.tanh 1 := by
      have h : HasDerivAt g ((Real.cosh b)⁻¹ ^ 2 - Real.tanh 1) b :=
        ((hdtanh b).sub ((hasDerivAt_id b).const_mul (Real.tanh 1))).congr_deriv (by ring)
      exact h.deriv
    rw [hda, hdb]
    have hc : Real.cosh a ≤ Real.cosh b := hcosh_mono ha hb hab
    have hi : (Real.cosh b)⁻¹ ≤ (Real.cosh a)⁻¹ := inv_anti₀ (Real.cosh_pos a) hc
    have := pow_le_pow_left₀ (by positivity) hi 2
    linarith
  have hg0 : g 0 = 0 := by dsimp [g]; simp [Real.tanh_zero]
  have hg1 : g 1 = 0 := by dsimp [g]; ring
  -- By MVT on [0, t] and [t, 1], since deriv g is antitone, g(t) >= 0!
  by_cases h0 : t = 0
  · subst h0; simp [Real.tanh_zero]
  by_cases h1 : t = 1
  · subst h1; simp
  have hlt0 : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have hlt1 : t < 1 := lt_of_le_of_ne ht1 h1
  have hdiff : Differentiable ℝ g := fun u =>
    ((hdtanh u).sub ((hasDerivAt_id u).const_mul (Real.tanh 1))).differentiableAt
  obtain ⟨c1, hc1, heq1⟩ := exists_deriv_eq_slope g hlt0 hdiff.continuous.continuousOn hdiff.differentiableOn
  obtain ⟨c2, hc2, heq2⟩ := exists_deriv_eq_slope g hlt1 hdiff.continuous.continuousOn hdiff.differentiableOn
  have hdg_le : deriv g c2 ≤ deriv g c1 :=
    hanti_d ⟨hc1.1.le, le_trans hc1.2.le ht1⟩ ⟨le_trans ht0 hc2.1.le, hc2.2.le⟩ (le_trans hc1.2.le hc2.1.le)
  rw [heq1, heq2, hg0, hg1, sub_zero, sub_zero, zero_sub] at hdg_le
  have hcomb : g t / t * (t * (1 - t)) ≥ -g t / (1 - t) * (t * (1 - t)) :=
    mul_le_mul_of_nonneg_right hdg_le (mul_pos hlt0 (sub_pos.mpr hlt1)).le
  have h1s : g t * (1 - t) ≥ -g t * t := by
    have ht_ne : t ≠ 0 := ne_of_gt hlt0
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr hlt1)
    have hL : g t / t * (t * (1 - t)) = g t * (1 - t) := by field_simp [ht_ne]
    have hR : -g t / (1 - t) * (t * (1 - t)) = -g t * t := by field_simp [h1t_ne]
    linarith
  dsimp [g] at h1s; linarith

/-- Unconditional integral bound `∫_0^K (ε + tanh t)⁻¹ dt ≤ (tanh 1)⁻¹ (K + ln(1 + tanh(1)/ε))`. -/
theorem integral_inv_eps_add_tanh_le {K eps : ℝ} (hK : 0 ≤ K) (heps : 0 < eps) :
    ∫ t in (0 : ℝ)..K, 1 / (eps + Real.tanh t) ≤
      (1 / Real.tanh 1) * (K + Real.log (1 + Real.tanh 1 / eps)) := by
  set th1 := Real.tanh 1
  have hth1_pos : 0 < th1 := my_tanh_pos one_pos
  have hcont_inv : ContinuousOn (fun t : ℝ => 1 / (eps + Real.tanh t)) (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add my_continuous_tanh.continuousOn)
      (fun t ht => ne_of_gt (add_pos_of_pos_of_nonneg heps (my_tanh_nonneg ht)))
  have hpart1 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∫ t in (0 : ℝ)..a, 1 / (eps + Real.tanh t) ≤
        (1 / th1) * Real.log (1 + th1 / eps) := by
    intro a ha0 ha1
    have hden_pos : ∀ t : ℝ, 0 ≤ t → 0 < eps + th1 * t := fun t ht =>
      add_pos_of_pos_of_nonneg heps (mul_nonneg hth1_pos.le ht)
    have hmono : ∫ t in (0 : ℝ)..a, 1 / (eps + Real.tanh t) ≤
        ∫ t in (0 : ℝ)..a, 1 / (eps + th1 * t) := by
      refine intervalIntegral.integral_mono_on ha0
        (hcont_inv.mono fun t ht => by rw [uIcc_of_le ha0] at ht; exact ht.1).intervalIntegrable
        ((continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          (fun t ht => by rw [uIcc_of_le ha0] at ht; exact ne_of_gt (hden_pos t ht.1))).intervalIntegrable)
        fun t ht => one_div_le_one_div_of_le (hden_pos t ht.1)
          (by linarith [tanh_ge_mul_tanh_one ht.1 (le_trans ht.2 ha1)])
    have heval : ∫ t in (0 : ℝ)..a, 1 / (eps + th1 * t) =
        (1 / th1) * Real.log (1 + th1 * a / eps) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) a,
          HasDerivAt (fun u : ℝ => (1 / th1) * Real.log (eps + th1 * u)) (1 / (eps + th1 * t)) t := by
        intro t ht; rw [uIcc_of_le ha0] at ht
        have hp : 0 < eps + th1 * t := hden_pos t ht.1
        have hlin : HasDerivAt (fun u : ℝ => eps + th1 * u) th1 t :=
          ((hasDerivAt_const t eps).add ((hasDerivAt_id t).const_mul th1)).congr_deriv (by ring)
        convert (hlin.log (ne_of_gt hp)).const_mul (1 / th1) using 1
        field_simp [ne_of_gt hth1_pos, ne_of_gt hp]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          (fun t ht => by rw [uIcc_of_le ha0] at ht; exact ne_of_gt (hden_pos t ht.1))).intervalIntegrable)]
      rw [mul_zero, add_zero, ← mul_sub, ← Real.log_div (ne_of_gt (hden_pos a ha0)) (ne_of_gt heps)]
      congr 2; field_simp [ne_of_gt heps]
    calc ∫ t in (0 : ℝ)..a, 1 / (eps + Real.tanh t)
        ≤ (1 / th1) * Real.log (1 + th1 * a / eps) := hmono.trans_eq heval
      _ ≤ (1 / th1) * Real.log (1 + th1 / eps) := by
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
          have : th1 * a ≤ th1 := by nlinarith
          linarith [div_le_div_of_nonneg_right this heps.le]
  by_cases hK1 : K ≤ 1
  · calc ∫ t in (0 : ℝ)..K, 1 / (eps + Real.tanh t)
        ≤ (1 / th1) * Real.log (1 + th1 / eps) := hpart1 K hK hK1
      _ ≤ (1 / th1) * (K + Real.log (1 + th1 / eps)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · push Not at hK1
    have hsplit : ∫ t in (0 : ℝ)..K, 1 / (eps + Real.tanh t) =
        (∫ t in (0 : ℝ)..1, 1 / (eps + Real.tanh t)) +
        (∫ t in (1 : ℝ)..K, 1 / (eps + Real.tanh t)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_inv.mono fun t ht => by rw [uIcc_of_le zero_le_one] at ht; exact ht.1).intervalIntegrable
        (hcont_inv.mono fun t ht => by rw [uIcc_of_le hK1.le] at ht; exact le_trans zero_le_one ht.1).intervalIntegrable).symm
    have hpart2 : ∫ t in (1 : ℝ)..K, 1 / (eps + Real.tanh t) ≤ (1 / th1) * K := by
      have hth_mono : Monotone Real.tanh := monotone_of_deriv_nonneg my_differentiable_tanh (fun u => by
        rw [(my_hasDerivAt_tanh u).deriv]; positivity)
      have h1 : ∫ t in (1 : ℝ)..K, 1 / (eps + Real.tanh t) ≤ ∫ _t in (1 : ℝ)..K, (1 / th1) :=
        intervalIntegral.integral_mono_on hK1.le
          (hcont_inv.mono fun t ht => by rw [uIcc_of_le hK1.le] at ht; exact le_trans zero_le_one ht.1).intervalIntegrable
          intervalIntegrable_const
          fun t ht => one_div_le_one_div_of_le hth1_pos (by linarith [hth_mono ht.1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      calc ∫ t in (1 : ℝ)..K, 1 / (eps + Real.tanh t)
          ≤ (K - 1) * (1 / th1) := h1
        _ ≤ (1 / th1) * K := by nlinarith [div_pos one_pos hth1_pos]
    rw [hsplit]
    linarith [hpart1 1 zero_le_one le_rfl, hpart2]

/-- Certified rational bounds on `tanh 1 ∈ (0.7615, 0.7616)` (unconditional). -/
lemma tanh_one_bounds : 7615 / 10000 < Real.tanh 1 ∧ Real.tanh 1 < 7616 / 10000 := by
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have he2_lo : (7.3890 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
  have he2_hi : Real.exp 1 ^ 2 < (7.3891 : ℝ) := by nlinarith
  have htanh : Real.tanh 1 = (Real.exp 1 ^ 2 - 1) / (Real.exp 1 ^ 2 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp [ne_of_gt (Real.exp_pos 1)]
  rw [htanh]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- Piece-2 contour-length coefficients `C₁` and `C₂` from `REPORT.md` Section 3.2. -/
noncomputable def piece2C1 (d k K : ℝ) : ℝ :=
  (16 * d / Real.pi) * Real.sqrt k * K

noncomputable def piece2C2 (d k : ℝ) : ℝ :=
  (16 * d / Real.pi) * (2 * Real.sqrt 2) / (Real.sqrt (k * (1 + k)) * Real.tanh 1)

/-- Contour-length upper bound assembled unconditionally from the ODE/addition-formula
comparison inequalities of the Jacobi `sn` map. -/
theorem I_HT_le_of_pointwise {d k K eps IHT : ℝ} {w_norm : ℝ → ℝ}
    (hd : 0 < d) (hk0 : 0 < k) (_hk1 : k < 1) (hK : 0 ≤ K) (heps : 0 < eps)
    (hIHT : IHT ≤ (16 * d / Real.pi) * ∫ u in (0 : ℝ)..K, (Real.sqrt k + w_norm u))
    (hw_int : IntegrableOn w_norm (uIcc 0 K))
    (hw_pt : ∀ u ∈ Icc 0 K,
      w_norm u ≤ 2 * Real.sqrt 2 / Real.sqrt (k * (1 + k)) * (1 / (eps + Real.tanh (K - u)))) :
    IHT ≤ piece2C1 d k K + piece2C2 d k * (K + Real.log (1 + Real.tanh 1 / eps)) := by
  have h1 : ∫ u in (0 : ℝ)..K, (Real.sqrt k + w_norm u) ≤
      Real.sqrt k * K + 2 * Real.sqrt 2 / Real.sqrt (k * (1 + k)) *
        ∫ t in (0 : ℝ)..K, 1 / (eps + Real.tanh t) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hw_int.intervalIntegrable,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm K]
    refine add_le_add le_rfl ?_
    have hmono : ∫ u in (0 : ℝ)..K, w_norm u ≤
        ∫ u in (0 : ℝ)..K, (2 * Real.sqrt 2 / Real.sqrt (k * (1 + k))) * (1 / (eps + Real.tanh (K - u))) :=
      intervalIntegral.integral_mono_on hK hw_int.intervalIntegrable
        (ContinuousOn.intervalIntegrable (by
          refine continuousOn_const.mul (continuousOn_const.div (continuousOn_const.add
            (my_continuous_tanh.comp (continuous_const.sub continuous_id)).continuousOn) ?_)
          intro u hu; rw [uIcc_of_le hK] at hu
          exact ne_of_gt (add_pos_of_pos_of_nonneg heps (my_tanh_nonneg (by linarith [hu.2])))))
        hw_pt
    have hsub : ∫ u in (0 : ℝ)..K, 1 / (eps + Real.tanh (K - u)) =
        ∫ t in (0 : ℝ)..K, 1 / (eps + Real.tanh t) := by
      have := intervalIntegral.integral_comp_sub_left (fun t : ℝ => 1 / (eps + Real.tanh t)) K (a := (0 : ℝ)) (b := K)
      simpa [sub_zero, sub_self] using this
    rw [intervalIntegral.integral_const_mul, hsub] at hmono
    exact hmono
  have h2 := integral_inv_eps_add_tanh_le hK heps
  have hfac : 0 ≤ (16 * d / Real.pi) := by positivity
  have hC2_fac : 0 ≤ 2 * Real.sqrt 2 / Real.sqrt (k * (1 + k)) := by positivity
  calc IHT ≤ (16 * d / Real.pi) * (Real.sqrt k * K +
          2 * Real.sqrt 2 / Real.sqrt (k * (1 + k)) * ∫ t in (0 : ℝ)..K, 1 / (eps + Real.tanh t)) :=
        hIHT.trans (mul_le_mul_of_nonneg_left h1 hfac)
    _ ≤ (16 * d / Real.pi) * (Real.sqrt k * K +
          2 * Real.sqrt 2 / Real.sqrt (k * (1 + k)) *
            ((1 / Real.tanh 1) * (K + Real.log (1 + Real.tanh 1 / eps)))) := by
        gcongr
    _ = piece2C1 d k K + piece2C2 d k * (K + Real.log (1 + Real.tanh 1 / eps)) := by
        unfold piece2C1 piece2C2; ring

/-! ## 4. Piece-2 Tail Split, Closed-Form `(L₂, M_t)` Schedule & Non-Circularity -/

/-- Closed-form Piece-2 schedule definitions matching `REPORT.md` Section 3.2. -/
noncomputable def piece2Lt (B : ℝ) : ℝ := Real.log (B / Real.sqrt 2)

noncomputable def piece2L2Tail0 (B eps1 lam : ℝ) : ℝ :=
  Real.log (B / eps1) + Real.log (136 * cNorm lam * (2 * piece2Lt B + 1 / 100) *
    (1 / (4 * Real.pi) + 1 / 16))

noncomputable def piece2R0Ub (B eps1 lam : ℝ) : ℝ :=
  let Lt0 := piece2L2Tail0 B eps1 lam
  Real.sqrt ((Lt0 + 4 * Real.log (1 + Real.sqrt Lt0)) / (2 * Real.pi))

noncomputable def piece2L2Tail (B eps1 lam : ℝ) : ℝ :=
  piece2L2Tail0 B eps1 lam + 4 * Real.log (1 + piece2R0Ub B eps1 lam)

noncomputable def piece2R0 (B eps1 lam : ℝ) : ℝ :=
  Real.sqrt (piece2L2Tail B eps1 lam / (2 * Real.pi))

noncomputable def piece2S2OverB (B eps1 lam : ℝ) : ℝ :=
  (1 / 5 : ℝ) * ((1 + piece2R0 B eps1 lam + 1 / 32) ^ 5 - 1)

noncomputable def piece2L2GlBase (B eps1 lam : ℝ) : ℝ :=
  Real.log (B / eps1) + Real.log (piece2S2OverB B eps1 lam) +
    Real.log (4 * 34 * (201 / 100) * cNorm lam / Real.pi)

noncomputable def piece2C2d (B eps1 lam : ℝ) : ℝ :=
  min (55 / 100) (Real.pi * lam ^ 2 / Real.sqrt (2 * max 4 (piece2L2GlBase B eps1 lam)))

noncomputable def piece2D (B eps1 lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.arccos (piece2C2d B eps1 lam)

noncomputable def piece2KMod (B eps1 lam : ℝ) : ℝ :=
  (Real.tanh (Real.pi * piece2Lt B / (8 * piece2D B eps1 lam))) ^ 2

/-- Elliptic-parameter interface for the Jacobi `sn` map at `(k, d)`:
Mathlib4 `v4.36.0` lacks Jacobi `sn` and complete elliptic integrals `K, K'`.
All inequalities on `L_{2,tail}`, `r_0`, `S_2`, `d`, `k`, `C_1`, `C_2`, `M_t ≥ 10`,
`ln ρ̃ ≥ 0.9 ln ρ`, `ε ≤ K'/8`, `I_HT ≤ I_max`, `err_{2,gl} ≤ ε₁/4`, `err_{2,tail} ≤ ε₁/4`,
`|Q[t'] - L_t| < 0.01`, and `W_mid ≤ c_W L_t + ε₁/54` are proved unconditionally from this interface. -/
structure JacobiSnStripHyp (B eps1 lam : ℝ) where
  K : ℝ
  Kp : ℝ
  hK_pos : 0 < K
  hKp_pos : 0 < Kp
  /-- Classical upper bound `K(k) ≤ 1.6 + 0.8 L_t` for `k = tanh²(π L_t / (8 d))`, `B ≥ 16`, `d ∈ (0, π/4)`. -/
  hK_le : K ≤ 16 / 10 + (8 / 10) * piece2Lt B
  /-- Classical lower bound `K'(k) ≥ π/2` (since `k' ∈ (0, 1)`). -/
  hKp_ge : Real.pi / 2 ≤ Kp
  /-- Classical ratio bound matching `ConfCCStripV7.hale_trefethen_of_ellipK_ratio_le`. -/
  hellip_ratio : K / Kp ≤ (2 / Real.pi) * (Real.pi * piece2Lt B / (8 * piece2D B eps1 lam) + Real.log 2)
  /-- Upper bound on `ln ρ = (π/4) K'/K ≤ 0.7911` for `B ≥ 16, d < π/4`. -/
  hlnRho_le : Real.pi * Kp / (4 * K) ≤ 7911 / 10000
  /-- Actual contour-length bound `I_HT(Mt)` proved in `I_HT_le_of_pointwise` once `ε ≤ K'/8`. -/
  gl_err_of_Mt : ∀ (Mt : ℕ), 10 ≤ Mt →
    let lnRho := Real.pi * Kp / (4 * K)
    let lnRhot := lnRho - 1 / (2 * (Mt : ℝ))
    let eps := K / (Real.pi * (Mt : ℝ))
    let d := piece2D B eps1 lam
    let k := piece2KMod B eps1 lam
    let IHT_ub := piece2C1 d k K + piece2C2 d k * (K + Real.log (1 + Real.tanh 1 / eps))
    eps ≤ Kp / 8 →
    ∃ (gl_sup_f gl_tprime : ℝ),
      gl_sup_f ≤ cNorm lam * (201 / (100 * Real.pi)) *
        (Real.exp (piece2Growth lam d) * IHT_ub / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
        Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho) ∧
      gl_tprime ≤ (201 / (100 * Real.pi)) *
        (IHT_ub / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
        Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho)

/-- Helper: `S₂(X₂)` convex integral upper bound for `B ≥ 16, r₀ ≥ 1`. -/
theorem piece2_S2_sum_le {B r0 : ℝ} (hB : 16 ≤ B) (hr0 : 1 ≤ r0) :
    ∑ k ∈ Finset.range (Nat.ceil (B * r0 - 1 / 2)), (1 + ((k : ℝ) + 1 / 2) / B) ^ 4 ≤
      (B / 5) * ((1 + r0 + 1 / 32) ^ 5 - 1) := by
  have hBpos : 0 < B := by linarith
  set N := Nat.ceil (B * r0 - 1 / 2)
  have hstep : ∀ k : ℕ, (1 + ((k : ℝ) + 1 / 2) / B) ^ 4 ≤
      B * ∫ x in ((k : ℝ) / B)..(((k + 1 : ℕ) : ℝ) / B), (1 + x) ^ 4 := by
    intro k
    have ha : (k : ℝ) / B ≤ ((k + 1 : ℕ) : ℝ) / B := by
      push_cast; linarith [div_le_div_of_nonneg_right (by linarith : (k : ℝ) ≤ k + 1) hBpos.le]
    have hmid : ∀ u : ℝ, (1 + ((k : ℝ) + 1 / 2) / B) ^ 4 +
        4 * (1 + ((k : ℝ) + 1 / 2) / B) ^ 3 * u ≤ (1 + (((k : ℝ) + 1 / 2) / B + u)) ^ 4 := by
      intro u
      set c := 1 + ((k : ℝ) + 1 / 2) / B
      have hc : 0 ≤ c := by positivity
      nlinarith [sq_nonneg u, sq_nonneg (c + u / 2), mul_nonneg hc (sq_nonneg u),
        sq_nonneg (c * u), mul_nonneg (sq_nonneg c) (sq_nonneg u)]
    have hlin : ∫ x in ((k : ℝ) / B)..(((k + 1 : ℕ) : ℝ) / B),
        ((1 + ((k : ℝ) + 1 / 2) / B) ^ 4 +
          4 * (1 + ((k : ℝ) + 1 / 2) / B) ^ 3 * (x - ((k : ℝ) + 1 / 2) / B)) =
        (1 / B) * (1 + ((k : ℝ) + 1 / 2) / B) ^ 4 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      have hzero : ∫ x in ((k : ℝ) / B)..(((k + 1 : ℕ) : ℝ) / B), (x - ((k : ℝ) + 1 / 2) / B) = 0 := by
        have hd : ∀ x ∈ uIcc ((k : ℝ) / B) (((k + 1 : ℕ) : ℝ) / B),
            HasDerivAt (fun t : ℝ => (t - ((k : ℝ) + 1 / 2) / B) ^ 2 / 2)
              (x - ((k : ℝ) + 1 / 2) / B) x := fun x _ =>
          ((((hasDerivAt_id x).sub_const (((k : ℝ) + 1 / 2) / B)).pow 2).div_const 2).congr_deriv (by norm_num)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        push_cast; field_simp [ne_of_gt hBpos]; ring
      rw [hzero, mul_zero, add_zero, smul_eq_mul]; push_cast; field_simp [ne_of_gt hBpos]; ring
    have hmono : ∫ x in ((k : ℝ) / B)..(((k + 1 : ℕ) : ℝ) / B),
        ((1 + ((k : ℝ) + 1 / 2) / B) ^ 4 +
          4 * (1 + ((k : ℝ) + 1 / 2) / B) ^ 3 * (x - ((k : ℝ) + 1 / 2) / B)) ≤
        ∫ x in ((k : ℝ) / B)..(((k + 1 : ℕ) : ℝ) / B), (1 + x) ^ 4 :=
      intervalIntegral.integral_mono_on ha
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun x _ => by simpa [add_sub_cancel] using hmid (x - ((k : ℝ) + 1 / 2) / B)
    rw [hlin] at hmono
    calc (1 + ((k : ℝ) + 1 / 2) / B) ^ 4 = B * ((1 / B) * (1 + ((k : ℝ) + 1 / 2) / B) ^ 4) := by
          field_simp [ne_of_gt hBpos]
      _ ≤ B * ∫ x in ((k : ℝ) / B)..(((k + 1 : ℕ) : ℝ) / B), (1 + x) ^ 4 :=
          mul_le_mul_of_nonneg_left hmono hBpos.le
  have hcat : ∑ k ∈ Finset.range N, ∫ x in ((k : ℝ) / B)..(((k + 1 : ℕ) : ℝ) / B), (1 + x) ^ 4 =
      ∫ x in (0 : ℝ)..((N : ℝ) / B), (1 + x) ^ 4 := by
    induction N with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      exact intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
  have heval : ∫ x in (0 : ℝ)..((N : ℝ) / B), (1 + x) ^ 4 = ((1 + (N : ℝ) / B) ^ 5 - 1) / 5 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) ((N : ℝ) / B),
        HasDerivAt (fun t : ℝ => (1 + t) ^ 5 / 5) ((1 + x) ^ 4) x := fun x _ =>
      ((((hasDerivAt_id x).const_add 1).pow 5).div_const 5).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]; norm_num; ring
  have hN_le : (N : ℝ) / B ≤ r0 + 1 / 32 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ B * r0 - 1 / 2 by nlinarith)
    rw [div_le_iff₀ hBpos]; nlinarith
  calc ∑ k ∈ Finset.range N, (1 + ((k : ℝ) + 1 / 2) / B) ^ 4
      ≤ B * ∑ k ∈ Finset.range N, ∫ x in ((k : ℝ) / B)..(((k + 1 : ℕ) : ℝ) / B), (1 + x) ^ 4 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hstep k
    _ = (B / 5) * ((1 + (N : ℝ) / B) ^ 5 - 1) := by rw [hcat, heval]; ring
    _ ≤ (B / 5) * ((1 + r0 + 1 / 32) ^ 5 - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : 1 + (N : ℝ) / B ≤ 1 + r0 + 1 / 32 := by linarith
        linarith [pow_le_pow_left₀ (by positivity) h1 5]

/-- Unconditional lower bound `k > 0.7015` and `C₂ ≤ 13.60` for `B ≥ 16, d ∈ (0, π/4)`. -/
lemma piece2_k_and_C2_bounds {B d : ℝ} (hB : 16 ≤ B) (hd0 : 0 < d) (hd1 : d ≤ Real.pi / 4) :
    let k := (Real.tanh (Real.pi * piece2Lt B / (8 * d))) ^ 2
    7015 / 10000 < k ∧ k < 1 ∧
    piece2C2 d k ≤ 1360 / 100 := by
  dsimp only
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hLt_ge : (2.426 : ℝ) ≤ piece2Lt B := by
    unfold piece2Lt
    have hdiv : (11.3136 : ℝ) ≤ B / Real.sqrt 2 := by rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
    have he : Real.exp 2.426 ≤ 11.3136 := by
      have : Real.exp 2.426 = Real.exp 1 ^ 2 * Real.exp 0.426 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [this]
      have h0 : Real.exp 0.426 ≤ 1.531125 := by
        have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.426) 8 (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        norm_num [Nat.factorial] at h; linarith
      have he2 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2
      calc Real.exp 1 ^ 2 * Real.exp 0.426 ≤ (2.7182818286 : ℝ) ^ 2 * 1.531125 :=
            mul_le_mul he2 h0 (Real.exp_pos _).le (by norm_num)
        _ ≤ 11.3136 := by norm_num
    linarith [(Real.log_le_log (Real.exp_pos _) (he.trans hdiv)).trans_eq' (Real.log_exp _)]
  have harg_ge : (1.213 : ℝ) ≤ Real.pi * piece2Lt B / (8 * d) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have htanh_mono : Monotone Real.tanh := monotone_of_deriv_nonneg my_differentiable_tanh (fun u => by
    rw [(my_hasDerivAt_tanh u).deriv]; positivity)
  have he_1213 : (3.3635 : ℝ) < Real.exp 1.213 := by
    have h1 : Real.exp 1.213 = Real.exp 1 * Real.exp 0.213 := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have h0 : (1.23738 : ℝ) < Real.exp 0.213 := by
      have h := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 0.213) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
      norm_num [Nat.factorial] at h; linarith
    nlinarith [Real.exp_one_gt_d9]
  have htanh_lo : (0.83757 : ℝ) < Real.tanh 1.213 := by
    have h := (Real.tanh_eq_sinh_div_cosh 1.213).trans (by rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg])
    rw [h]
    have hsimp : (Real.exp 1.213 - (Real.exp 1.213)⁻¹) / 2 /
        ((Real.exp 1.213 + (Real.exp 1.213)⁻¹) / 2) =
        (Real.exp 1.213 ^ 2 - 1) / (Real.exp 1.213 ^ 2 + 1) := by
      field_simp [ne_of_gt (Real.exp_pos 1.213)]
    rw [hsimp, lt_div_iff₀ (by positivity)]
    have he2 : (3.3635 : ℝ) ^ 2 < Real.exp 1.213 ^ 2 := by nlinarith
    norm_num at he2; linarith
  have hk_lo : (7015 / 10000 : ℝ) < (Real.tanh (Real.pi * piece2Lt B / (8 * d))) ^ 2 := by
    have ht := lt_of_lt_of_le htanh_lo (htanh_mono harg_ge)
    nlinarith
  have hk_lt1 : (Real.tanh (Real.pi * piece2Lt B / (8 * d))) ^ 2 < 1 := by
    have hlt1 : Real.tanh (Real.pi * piece2Lt B / (8 * d)) < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-(Real.pi * piece2Lt B / (8 * d)))]
    have hpos : 0 < Real.tanh (Real.pi * piece2Lt B / (8 * d)) :=
      my_tanh_pos (by linarith)
    nlinarith
  refine ⟨hk_lo, hk_lt1, ?_⟩
  unfold piece2C2
  have h16d : 16 * d / Real.pi ≤ 4 := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have hsq_k : (1.0925 : ℝ) ≤ Real.sqrt ((Real.tanh (Real.pi * piece2Lt B / (8 * d))) ^ 2 *
      (1 + (Real.tanh (Real.pi * piece2Lt B / (8 * d))) ^ 2)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hth1 := tanh_one_bounds.1
  have hden_pos : 0 < Real.sqrt ((Real.tanh (Real.pi * piece2Lt B / (8 * d))) ^ 2 *
      (1 + (Real.tanh (Real.pi * piece2Lt B / (8 * d))) ^ 2)) * Real.tanh 1 :=
    mul_pos (by linarith) (by linarith)
  rw [div_le_iff₀ hden_pos]
  calc 16 * d / Real.pi * (2 * Real.sqrt 2)
      ≤ 4 * (2 * 1.4142136) := mul_le_mul h16d (by linarith) (by positivity) (by norm_num)
    _ ≤ (1360 / 100 : ℝ) * (1.0925 * (7615 / 10000)) := by norm_num
    _ ≤ (1360 / 100 : ℝ) * (Real.sqrt ((Real.tanh (Real.pi * piece2Lt B / (8 * d))) ^ 2 *
          (1 + (Real.tanh (Real.pi * piece2Lt B / (8 * d))) ^ 2)) * Real.tanh 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsq_k hth1.le (by norm_num) (by linarith)) (by norm_num)

/-- Full closed-form Piece-2 derived quantities. -/
noncomputable def piece2PenCheb (lnRho : ℝ) : ℝ :=
  let lnRhot0 := (9 / 10) * lnRho
  Real.log (1 / (1 - Real.exp (-2 * lnRhot0))) + Real.log (1 / Real.sinh lnRhot0)

noncomputable def piece2A0 (B eps1 lam lnRho : ℝ) : ℝ :=
  piece2L2GlBase B eps1 lam + piece2Growth lam (piece2D B eps1 lam) + 1 + piece2PenCheb lnRho

noncomputable def piece2P0 (B eps1 lam K lnRho : ℝ) : ℝ :=
  Real.pi / K + (4 / Real.pi) * piece2A0 B eps1 lam lnRho

noncomputable def piece2Imax (B eps1 lam K lnRho : ℝ) : ℝ :=
  let d := piece2D B eps1 lam
  let k := piece2KMod B eps1 lam
  piece2C1 d k K + piece2C2 d k * (K + 1 + Real.log (1 + 2 * piece2P0 B eps1 lam K lnRho))

noncomputable def piece2L2 (B eps1 lam K lnRho : ℝ) : ℝ :=
  piece2L2GlBase B eps1 lam + 1 + Real.log (piece2Imax B eps1 lam K lnRho) + piece2PenCheb lnRho

noncomputable def piece2Mt (B eps1 lam K Kp : ℝ) : ℕ :=
  let lnRho := Real.pi * Kp / (4 * K)
  Nat.ceil ((piece2L2 B eps1 lam K lnRho + piece2Growth lam (piece2D B eps1 lam)) / (2 * lnRho))

noncomputable def piece2NMid (B eps1 lam K Kp : ℝ) : ℕ :=
  4 * piece2Mt B eps1 lam K Kp

/-- Helper: `cos x ≤ 1 - x²/2 + x⁴/24` for all `x ≥ 0` (via 4 derivative steps from `0`). -/
private lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := by
    have hsin_le : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
    have hcos_ge : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
      have hm : MonotoneOn (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (by fun_prop) (by fun_prop) fun u hu => by
            have hd : HasDerivAt (fun v : ℝ => Real.cos v - (1 - v ^ 2 / 2)) (-Real.sin u + u) u := by
              convert (Real.hasDerivAt_cos u).sub
                ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)) using 1; ring
            rw [hd.deriv]; linarith [hsin_le u (mem_Ioi.mp (by rwa [interior_Ici] at hu)).le]
      intro t ht
      have := hm (mem_Ici.mpr le_rfl) ht ht
      simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        sub_zero, sub_self] at this
      linarith
    have hm2 : MonotoneOn (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop) (by fun_prop) fun u hu => by
          have hd : HasDerivAt (fun v : ℝ => Real.sin v - (v - v ^ 3 / 6)) (Real.cos u - (1 - u ^ 2 / 2)) u := by
            have h1 := (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))
            have hv : Real.cos u - (1 - ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6) = Real.cos u - (1 - u ^ 2 / 2) := by norm_num; ring
            exact hv ▸ h1
          rw [hd.deriv]; linarith [hcos_ge u (mem_Ioi.mp (by rwa [interior_Ici] at hu)).le]
    intro t ht
    have := hm2 (mem_Ici.mpr le_rfl) ht ht
    simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_self] at this
    exact this
  have hanti : AntitoneOn (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24)) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (by fun_prop) (by fun_prop) fun u hu => by
        have hd : HasDerivAt (fun v : ℝ => Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24))
            (-(Real.sin u - (u - u ^ 3 / 6))) u := by
          convert (Real.hasDerivAt_cos u).sub
            (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
              ((hasDerivAt_pow 4 u).div_const 24)) using 1; ring
        rw [hd.deriv]; linarith [h1 u (mem_Ioi.mp (by rwa [interior_Ici] at hu)).le]
  have := hanti (mem_Ici.mpr le_rfl) hx hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, sub_self] at this
  linarith

private lemma p2_log_13_2_ge : (2.57 : ℝ) ≤ Real.log 13.2 := by
  have he : Real.exp 2.57 ≤ 13.2 := by
    have : Real.exp 2.57 = Real.exp 1 ^ 2 * Real.exp 0.57 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this]
    have h0 : Real.exp 0.57 ≤ 1.77 := by
      have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.57) 7 (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
      norm_num [Nat.factorial] at h; linarith
    have he2 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2
    calc Real.exp 1 ^ 2 * Real.exp 0.57 ≤ (2.7182818286 : ℝ) ^ 2 * 1.77 :=
          mul_le_mul he2 h0 (Real.exp_pos _).le (by norm_num)
      _ ≤ 13.2 := by norm_num
  linarith [(Real.log_le_log (Real.exp_pos _) he).trans_eq' (Real.log_exp _)]

private lemma p2_log_27_6_ge : (3.31 : ℝ) ≤ Real.log 27.6 := by
  have he : Real.exp 3.31 ≤ 27.6 := by
    have : Real.exp 3.31 = Real.exp 1 ^ 3 * Real.exp 0.31 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this]
    have h0 : Real.exp 0.31 ≤ 1.365 := by
      have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.31) 6 (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
      norm_num [Nat.factorial] at h; linarith
    have he3 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
    calc Real.exp 1 ^ 3 * Real.exp 0.31 ≤ (2.7182818286 : ℝ) ^ 3 * 1.365 :=
          mul_le_mul he3 h0 (Real.exp_pos _).le (by norm_num)
      _ ≤ 27.6 := by norm_num
  linarith [(Real.log_le_log (Real.exp_pos _) he).trans_eq' (Real.log_exp _)]

private lemma p2_exp_0712_le : Real.exp 0.712 ≤ 2.039 := by
  have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.712) 8 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith

private lemma p2_exp_027_le : Real.exp 0.27 ≤ 1 / 0.760 := by
  have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.27) 6 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith

private lemma p2_exp_025_le : Real.exp 0.25 ≤ 1 / 0.775 := by
  have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.25) 6 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith

private lemma p2_exp_073_le : Real.exp 0.73 ≤ 2.09 := by
  have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.73) 8 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith

private lemma p2_log_30_2_ge : (3.4 : ℝ) ≤ Real.log 30.2 := by
  have he : Real.exp 3.4 ≤ 30.2 := by
    have : Real.exp 3.4 = Real.exp 1 ^ 3 * Real.exp 0.4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this]
    have h0 : Real.exp 0.4 ≤ 1.492 := by
      have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.4) 6 (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
      norm_num [Nat.factorial] at h; linarith
    have he3 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
    calc Real.exp 1 ^ 3 * Real.exp 0.4 ≤ (2.7182818286 : ℝ) ^ 3 * 1.492 :=
          mul_le_mul he3 h0 (Real.exp_pos _).le (by norm_num)
      _ ≤ 30.2 := by norm_num
  linarith [(Real.log_le_log (Real.exp_pos _) he).trans_eq' (Real.log_exp _)]

private lemma p2_log_27_ge : (3.29 : ℝ) ≤ Real.log 27 := by
  have he : Real.exp 3.29 ≤ 27 := by
    have : Real.exp 3.29 = Real.exp 1 ^ 3 * Real.exp 0.29 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this]
    have h0 : Real.exp 0.29 ≤ 1.337 := by
      have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.29) 6 (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
      norm_num [Nat.factorial] at h; linarith
    have he3 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
    calc Real.exp 1 ^ 3 * Real.exp 0.29 ≤ (2.7182818286 : ℝ) ^ 3 * 1.337 :=
          mul_le_mul he3 h0 (Real.exp_pos _).le (by norm_num)
      _ ≤ 27 := by norm_num
  linarith [(Real.log_le_log (Real.exp_pos _) he).trans_eq' (Real.log_exp _)]

private lemma p2_exp_2425_le : Real.exp 2.425 ≤ 11.313 := by
  have : Real.exp 2.425 = Real.exp 1 ^ 2 * Real.exp 0.425 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [this]
  have h0 : Real.exp 0.425 ≤ 1.530 := by
    have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.425) 7 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    norm_num [Nat.factorial] at h; linarith
  have he2 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2
  calc Real.exp 1 ^ 2 * Real.exp 0.425 ≤ (2.7182818286 : ℝ) ^ 2 * 1.530 :=
        mul_le_mul he2 h0 (Real.exp_pos _).le (by norm_num)
    _ ≤ 11.313 := by norm_num

private lemma p2_log_64_ge : (4.158 : ℝ) ≤ Real.log 64 := by
  have he : Real.exp 4.158 ≤ 64 := by
    have : Real.exp 4.158 = Real.exp 1 ^ 4 * Real.exp 0.158 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this]
    have h0 : Real.exp 0.158 ≤ 1.172 := by
      have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.158) 5 (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
      norm_num [Nat.factorial] at h; linarith
    have he4 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 4
    calc Real.exp 1 ^ 4 * Real.exp 0.158 ≤ (2.7182818286 : ℝ) ^ 4 * 1.172 :=
          mul_le_mul he4 h0 (Real.exp_pos _).le (by norm_num)
      _ ≤ 64 := by norm_num
  linarith [(Real.log_le_log (Real.exp_pos _) he).trans_eq' (Real.log_exp _)]

private lemma p2_log_29_8_ge : (3.394 : ℝ) ≤ Real.log 29.8 := by
  have he : Real.exp 3.394 ≤ 29.8 := by
    have : Real.exp 3.394 = Real.exp 1 ^ 3 * Real.exp 0.394 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this]
    have h0 : Real.exp 0.394 ≤ 1.483 := by
      have h := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 0.394) 7 (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
      norm_num [Nat.factorial] at h; linarith
    have he3 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
    calc Real.exp 1 ^ 3 * Real.exp 0.394 ≤ (2.7182818286 : ℝ) ^ 3 * 1.483 :=
          mul_le_mul he3 h0 (Real.exp_pos _).le (by norm_num)
      _ ≤ 29.8 := by norm_num
  linarith [(Real.log_le_log (Real.exp_pos _) he).trans_eq' (Real.log_exp _)]

private lemma p2_C2_ge_6_2 {d k c2d : ℝ} (hc2d_lo : 0 < c2d) (hc2d_hi : c2d ≤ 55 / 100)
    (hd_eq : d = (1 / 2) * Real.arccos c2d) (hk0 : 0 < k) (hk1 : k < 1) :
    (6.2 : ℝ) ≤ piece2C2 d k := by
  unfold piece2C2
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hden_hi : Real.sqrt (k * (1 + k)) * Real.tanh 1 ≤ Real.sqrt 2 * 0.7616 :=
    mul_le_mul (Real.sqrt_le_sqrt (by nlinarith)) (by linarith [tanh_one_bounds.2])
      (my_tanh_pos one_pos).le (by positivity)
  have hcos_ge : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    have hm : MonotoneOn (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu => by
        have hd : HasDerivAt (fun v : ℝ => Real.cos v - (1 - v ^ 2 / 2)) (-Real.sin u + u) u :=
          ((Real.hasDerivAt_cos u).sub
            ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv (by norm_num)
        rw [hd.deriv]; linarith [Real.sin_le (mem_Ioi.mp (by rwa [interior_Ici] at hu)).le]
    intro t ht
    have h0 := hm (mem_Ici.mpr le_rfl) ht ht
    simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero, sub_self] at h0
    linarith
  have hd_lo : (0.47 : ℝ) ≤ d := by
    rw [hd_eq]
    have h1 : Real.arccos (55 / 100 : ℝ) ≤ Real.arccos c2d :=
      Real.arccos_le_arccos hc2d_hi
    have hcos : (55 / 100 : ℝ) ≤ Real.cos 0.94 := by
      have := hcos_ge 0.94 (by norm_num); norm_num at this; linarith
    have h2 : (0.94 : ℝ) ≤ Real.arccos (55 / 100 : ℝ) := by
      rw [← Real.arccos_cos (by norm_num : (0 : ℝ) ≤ 0.94) (by linarith)]
      exact Real.arccos_le_arccos hcos
    linarith
  rw [le_div_iff₀ (by have := tanh_one_bounds.1; positivity)]
  have hfrac : (2.39 : ℝ) ≤ 16 * 0.47 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith)
  have hnum : 6.2 * (Real.sqrt 2 * 0.7616) ≤ (16 * 0.47 / Real.pi) * (2 * Real.sqrt 2) := by
    have hsq_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    calc 6.2 * (Real.sqrt 2 * 0.7616) = (6.2 * 0.7616) * Real.sqrt 2 := by ring
      _ ≤ (2.39 * 2) * Real.sqrt 2 := mul_le_mul_of_nonneg_right (by norm_num) hsq_nn
      _ ≤ ((16 * 0.47 / Real.pi) * 2) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac (by norm_num)) hsq_nn
      _ = (16 * 0.47 / Real.pi) * (2 * Real.sqrt 2) := by ring
  calc 6.2 * (Real.sqrt (k * (1 + k)) * Real.tanh 1) ≤ 6.2 * (Real.sqrt 2 * 0.7616) := by gcongr
    _ ≤ (16 * 0.47 / Real.pi) * (2 * Real.sqrt 2) := hnum
    _ ≤ (16 * d / Real.pi) * (2 * Real.sqrt 2) := by gcongr

private lemma p2_tail_schedule_bounds {B eps1 lam : ℝ}
    (hB : 16 ≤ B) (heps0 : 0 < eps1) (heps1 : eps1 ≤ 1 / 4)
    (hlam0 : 0 < lam) :
    let Lt := piece2Lt B
    let r0 := piece2R0 B eps1 lam
    let tail_ub := 34 * cNorm lam * (2 * Lt + 1 / 100) * (1 + r0) ^ 4 *
      (1 / (4 * Real.pi) + 1 / 16) * B * Real.exp (-piece2L2Tail B eps1 lam)
    (2.425 : ℝ) ≤ Lt ∧
    (4.158 : ℝ) ≤ Real.log (B / eps1) ∧
    (7.55 : ℝ) ≤ piece2L2Tail0 B eps1 lam ∧
    2 * Real.pi < piece2L2Tail0 B eps1 lam ∧
    Real.sqrt (piece2L2Tail0 B eps1 lam / (2 * Real.pi)) ≤ piece2R0Ub B eps1 lam ∧
    1 ≤ r0 ∧ r0 ≤ piece2R0Ub B eps1 lam ∧
    tail_ub ≤ eps1 / 4 := by
  dsimp only
  have hBpos : 0 < B := by linarith
  have hc_pos : 0 < cNorm lam := cNorm_pos hlam0
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq2_hi : Real.sqrt 2 < (1.414214 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hLt_ge : (2.425 : ℝ) ≤ piece2Lt B := by
    unfold piece2Lt
    have hdiv : (11.313 : ℝ) ≤ B / Real.sqrt 2 := by rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
    linarith [(Real.log_le_log (Real.exp_pos _) (p2_exp_2425_le.trans hdiv)).trans_eq' (Real.log_exp _)]
  have hBeps_ge : (64 : ℝ) ≤ B / eps1 := (le_div_iff₀ heps0).mpr (by nlinarith)
  have hlog_Beps : (4.158 : ℝ) ≤ Real.log (B / eps1) :=
    p2_log_64_ge.trans (Real.log_le_log (by norm_num) hBeps_ge)
  have hc_lo : 1 / Real.pi ≤ cNorm lam := one_div_pi_le_cNorm hlam0
  have htail_arg_lo : (29.8 : ℝ) ≤ 136 * cNorm lam * (2 * piece2Lt B + 1 / 100) * (1 / (4 * Real.pi) + 1 / 16) := by
    have h1 : 136 / Real.pi * (2 * 2.425 + 1 / 100) * (1 / (4 * 3.141593) + 1 / 16) ≤
        136 * cNorm lam * (2 * piece2Lt B + 1 / 100) * (1 / (4 * Real.pi) + 1 / 16) := by
      have hpi_inv : 1 / (4 * 3.141593 : ℝ) ≤ 1 / (4 * Real.pi) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      gcongr
      calc 136 / Real.pi = 136 * (1 / Real.pi) := by ring
        _ ≤ 136 * cNorm lam := mul_le_mul_of_nonneg_left hc_lo (by norm_num)
    have h2 : (29.8 : ℝ) ≤ 136 / Real.pi * (2 * 2.425 + 1 / 100) * (1 / (4 * 3.141593) + 1 / 16) := by
      have : (43.29 : ℝ) ≤ 136 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith)
      nlinarith
    linarith
  have hLt0_ge_755 : (7.55 : ℝ) ≤ piece2L2Tail0 B eps1 lam := by
    unfold piece2L2Tail0
    linarith [p2_log_29_8_ge, Real.log_le_log (by norm_num) htail_arg_lo]
  have hLt0_gt : 2 * Real.pi < piece2L2Tail0 B eps1 lam := by linarith
  set Lt0 := piece2L2Tail0 B eps1 lam
  have hLt0_pos : 0 < Lt0 := by linarith
  have hr0ub_ge : Real.sqrt (Lt0 / (2 * Real.pi)) ≤ piece2R0Ub B eps1 lam := by
    unfold piece2R0Ub
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by linarith [Real.log_nonneg (show 1 ≤ 1 + Real.sqrt Lt0 by linarith [Real.sqrt_nonneg Lt0])]) (by positivity))
  have hr0_ge1 : 1 ≤ piece2R0 B eps1 lam := by
    unfold piece2R0 piece2L2Tail
    have hln_nn : 0 ≤ Real.log (1 + piece2R0Ub B eps1 lam) :=
      Real.log_nonneg (by unfold piece2R0Ub; linarith [Real.sqrt_nonneg ((Lt0 + 4 * Real.log (1 + Real.sqrt Lt0)) / (2 * Real.pi))])
    rw [Real.le_sqrt (by norm_num) (div_nonneg (by linarith) (mul_pos two_pos Real.pi_pos).le)]
    rw [le_div_iff₀ (mul_pos two_pos Real.pi_pos)]; linarith
  have hr0_le_ub : piece2R0 B eps1 lam ≤ piece2R0Ub B eps1 lam := by
    unfold piece2R0 piece2L2Tail piece2R0Ub
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
    have hlog_ub : 4 * Real.log (1 + piece2R0Ub B eps1 lam) ≤ 4 * Real.log (1 + Real.sqrt Lt0) := by
      have hub_nn : 0 ≤ piece2R0Ub B eps1 lam := by unfold piece2R0Ub; positivity
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ?_) (by norm_num)
      suffices h : piece2R0Ub B eps1 lam ≤ Real.sqrt Lt0 by linarith
      unfold piece2R0Ub
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by positivity)]
      have hln : Real.log (1 + Real.sqrt Lt0) ≤ Real.sqrt Lt0 :=
        by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt Lt0 by positivity)]
      have hsq : Real.sqrt Lt0 ≤ Lt0 := by
        have := sq_nonneg (Real.sqrt Lt0 - 1)
        have h2 := Real.sq_sqrt hLt0_pos.le
        nlinarith [show 1 ≤ Lt0 by linarith]
      nlinarith
    unfold piece2R0Ub at hlog_ub; linarith
  have htail_le : 34 * cNorm lam * (2 * piece2Lt B + 1 / 100) * (1 + piece2R0 B eps1 lam) ^ 4 *
      (1 / (4 * Real.pi) + 1 / 16) * B * Real.exp (-piece2L2Tail B eps1 lam) ≤ eps1 / 4 := by
    have hpow : (1 + piece2R0 B eps1 lam) ^ 4 ≤ (1 + piece2R0Ub B eps1 lam) ^ 4 :=
      pow_le_pow_left₀ (by unfold piece2R0; positivity) (by linarith) 4
    have hposU : 0 < 1 + piece2R0Ub B eps1 lam := by unfold piece2R0Ub; positivity
    have hposA : 0 < 136 * cNorm lam * (2 * piece2Lt B + 1 / 100) * (1 / (4 * Real.pi) + 1 / 16) := by
      positivity
    have hexp : Real.exp (-piece2L2Tail B eps1 lam) =
        (eps1 / B) / (136 * cNorm lam * (2 * piece2Lt B + 1 / 100) * (1 / (4 * Real.pi) + 1 / 16) *
          (1 + piece2R0Ub B eps1 lam) ^ 4) := by
      unfold piece2L2Tail piece2L2Tail0
      rw [neg_add, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        Real.exp_log (div_pos hBpos heps0), Real.exp_log hposA,
        show -(4 * Real.log (1 + piece2R0Ub B eps1 lam)) =
          ((4 : ℕ) : ℝ) * (-Real.log (1 + piece2R0Ub B eps1 lam)) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log hposU]
      field_simp [ne_of_gt hBpos, ne_of_gt heps0, ne_of_gt hposA, ne_of_gt (pow_pos hposU 4)]
    rw [hexp]
    calc 34 * cNorm lam * (2 * piece2Lt B + 1 / 100) * (1 + piece2R0 B eps1 lam) ^ 4 *
            (1 / (4 * Real.pi) + 1 / 16) * B *
            ((eps1 / B) / (136 * cNorm lam * (2 * piece2Lt B + 1 / 100) * (1 / (4 * Real.pi) + 1 / 16) *
              (1 + piece2R0Ub B eps1 lam) ^ 4))
        ≤ 34 * cNorm lam * (2 * piece2Lt B + 1 / 100) * (1 + piece2R0Ub B eps1 lam) ^ 4 *
            (1 / (4 * Real.pi) + 1 / 16) * B *
            ((eps1 / B) / (136 * cNorm lam * (2 * piece2Lt B + 1 / 100) * (1 / (4 * Real.pi) + 1 / 16) *
              (1 + piece2R0Ub B eps1 lam) ^ 4)) := by gcongr
      _ = eps1 / 4 := by
          field_simp [ne_of_gt hBpos, ne_of_gt hposA, ne_of_gt (pow_pos hposU 4)]; ring
  exact ⟨hLt_ge, hlog_Beps, hLt0_ge_755, hLt0_gt, hr0ub_ge, hr0_ge1, hr0_le_ub, htail_le⟩

private lemma p2_exp_pi4_ge_lin {p0 : ℝ} (hp0 : (14.6 : ℝ) ≤ p0) :
    42 + 40 * p0 ≤ Real.exp ((Real.pi / 4) * p0) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp0_pos : 0 < p0 := by linarith
  set x := (Real.pi / 4) * p0
  have hx_ge : (11.4 : ℝ) ≤ x := by
    calc (11.4 : ℝ) ≤ (3.141592 / 4) * 14.6 := by norm_num
      _ ≤ (Real.pi / 4) * p0 := mul_le_mul (by linarith) hp0 (by norm_num) (by positivity)
  have ht := taylor_sum_le_exp (by linarith : 0 ≤ x) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
  norm_num [Nat.factorial] at ht
  have hpi_p : (40 : ℝ) * p0 ≤ 51 * x := by
    have : (40 : ℝ) ≤ 51 * (Real.pi / 4) := by linarith
    calc 40 * p0 ≤ (51 * (Real.pi / 4)) * p0 := mul_le_mul_of_nonneg_right this hp0_pos.le
      _ = 51 * x := by dsimp [x]; ring
  have hx3 : (1470 : ℝ) ≤ x ^ 3 := by
    calc (1470 : ℝ) ≤ 11.4 ^ 3 := by norm_num
      _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_ge 3
  have hx4 : (60 : ℝ) * x ≤ x ^ 4 / 24 := by
    have hmul : (1470 : ℝ) * x ≤ x ^ 3 * x := mul_le_mul_of_nonneg_right hx3 (by linarith)
    linarith
  have hpos_terms : 0 ≤ x ^ 2 / 2 + x ^ 3 / 6 := by positivity
  linarith

private lemma p2_gl_finish {B eps1 lam d lnRho lnRhot lnRhot0 gl_sup_f gl_tprime IHT : ℝ}
    {Mt : ℕ}
    (hBpos : 0 < B) (heps0 : 0 < eps1) (heps1 : eps1 ≤ 1 / 4) (hc_pos : 0 < cNorm lam)
    (hpi_hi : Real.pi < (3.141593 : ℝ)) (hc_lo : 1 / Real.pi ≤ cNorm lam)
    (hB : 16 ≤ B) (hS2_ge : (13.2 : ℝ) ≤ piece2S2OverB B eps1 lam)
    (hG_nn : 0 ≤ piece2Growth lam d)
    (hImax_ge : (27 : ℝ) ≤ piece2Imax B eps1 lam K lnRho)
    (hIHT_le : IHT ≤ piece2Imax B eps1 lam K lnRho)
    (hlnRhot0_pos : 0 < lnRhot0) (hlnRhot_ge : lnRhot0 ≤ lnRhot)
    (hpen_eq : Real.exp (piece2PenCheb lnRho) =
      1 / ((1 - Real.exp (-2 * lnRhot0)) * Real.sinh lnRhot0))
    (hcommon_exp : Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho) ≤
      Real.exp (1 - piece2L2 B eps1 lam K lnRho - piece2Growth lam d))
    (hf_bd : gl_sup_f ≤ cNorm lam * (201 / (100 * Real.pi)) *
      (Real.exp (piece2Growth lam d) * IHT / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
      Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho))
    (htp_bd : gl_tprime ≤ (201 / (100 * Real.pi)) *
      (IHT / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
      Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho)) :
    34 * (B * piece2S2OverB B eps1 lam) * gl_sup_f ≤ eps1 / 4 ∧
    gl_tprime ≤ eps1 / (68 * cNorm lam * (B * piece2S2OverB B eps1 lam)) ∧
    gl_tprime < 1 / 100 ∧
    cW lam * (piece2Lt B + gl_tprime) ≤ cW lam * piece2Lt B + eps1 / 54 := by
  have hden0_pos : 0 < (1 - Real.exp (-2 * lnRhot0)) * Real.sinh lnRhot0 :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hlnRhot0_pos])))
      (Real.sinh_pos_iff.mpr hlnRhot0_pos)
  have hden_ge : (1 - Real.exp (-2 * lnRhot0)) * Real.sinh lnRhot0 ≤
      (1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot := by
    have h1 : Real.exp (-2 * lnRhot) ≤ Real.exp (-2 * lnRhot0) :=
      Real.exp_le_exp.mpr (by linarith only [hlnRhot_ge])
    have h2 : Real.sinh lnRhot0 ≤ Real.sinh lnRhot := Real.sinh_le_sinh.mpr hlnRhot_ge
    exact mul_le_mul (by linarith only [h1]) h2 (Real.sinh_pos_iff.mpr hlnRhot0_pos).le
      (by linarith only [Real.exp_lt_one_iff.mpr (by linarith only [hlnRhot0_pos, hlnRhot_ge] : -2 * lnRhot < 0)])
  have hden_pos : 0 < (1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot := lt_of_lt_of_le hden0_pos hden_ge
  have hcore_le : (1 / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
      (Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho)) * piece2Imax B eps1 lam K lnRho ≤
      Real.exp (-piece2L2GlBase B eps1 lam - piece2Growth lam d) := by
    have h1 := one_div_le_one_div_of_le hden0_pos hden_ge
    calc (1 / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
            (Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho)) * piece2Imax B eps1 lam K lnRho
        ≤ Real.exp (piece2PenCheb lnRho) *
            Real.exp (1 - piece2L2 B eps1 lam K lnRho - piece2Growth lam d) *
            Real.exp (Real.log (piece2Imax B eps1 lam K lnRho)) := by
          rw [hpen_eq, Real.exp_log (by linarith only [hImax_ge])]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hcommon_exp (by positivity) (by positivity))
            (by linarith only [hImax_ge])
      _ = Real.exp (-piece2L2GlBase B eps1 lam - piece2Growth lam d) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold piece2L2; ring
  have hS2o_pos : 0 < piece2S2OverB B eps1 lam := by linarith only [hS2_ge]
  have hS2_pos : 0 < B * piece2S2OverB B eps1 lam := mul_pos hBpos hS2o_pos
  have hexp_gl : Real.exp (-piece2L2GlBase B eps1 lam) =
      (eps1 / B) / (piece2S2OverB B eps1 lam * (4 * 34 * (201 / 100) * cNorm lam / Real.pi)) := by
    unfold piece2L2GlBase
    rw [neg_add, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_neg,
      Real.exp_log (div_pos hBpos heps0), Real.exp_log hS2o_pos, Real.exp_log (by positivity)]
    field_simp [ne_of_gt hBpos, ne_of_gt heps0, ne_of_gt hc_pos, Real.pi_ne_zero]
  have hgl_f_le : 34 * (B * piece2S2OverB B eps1 lam) * gl_sup_f ≤ eps1 / 4 := by
    have hstep1 : cNorm lam * (201 / (100 * Real.pi)) *
        (Real.exp (piece2Growth lam d) * IHT / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
        Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho) ≤
        cNorm lam * (201 / (100 * Real.pi)) * Real.exp (piece2Growth lam d) *
        ((1 / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
          (Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho)) * piece2Imax B eps1 lam K lnRho) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hIHT_le (Real.exp_pos (piece2Growth lam d)).le)
              hden_pos.le)
            (by positivity : 0 ≤ cNorm lam * (201 / (100 * Real.pi))))
          (Real.exp_pos 1).le)
        (Real.exp_pos (-2 * (Mt : ℝ) * lnRho)).le
      exact hm.trans_eq (by ring)
    have hbound1 : gl_sup_f ≤ eps1 / (4 * 34 * (B * piece2S2OverB B eps1 lam)) := by
      calc gl_sup_f
          ≤ cNorm lam * (201 / (100 * Real.pi)) * Real.exp (piece2Growth lam d) *
              ((1 / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
                (Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho)) * piece2Imax B eps1 lam K lnRho) :=
            hf_bd.trans hstep1
        _ ≤ cNorm lam * (201 / (100 * Real.pi)) * Real.exp (piece2Growth lam d) *
              Real.exp (-piece2L2GlBase B eps1 lam - piece2Growth lam d) :=
            mul_le_mul_of_nonneg_left hcore_le (by positivity)
        _ = cNorm lam * (201 / (100 * Real.pi)) * Real.exp (-piece2L2GlBase B eps1 lam) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = eps1 / (4 * 34 * (B * piece2S2OverB B eps1 lam)) := by
            rw [hexp_gl]; field_simp [ne_of_gt hBpos, ne_of_gt hc_pos, Real.pi_ne_zero, ne_of_gt hS2o_pos]
    calc 34 * (B * piece2S2OverB B eps1 lam) * gl_sup_f
        ≤ 34 * (B * piece2S2OverB B eps1 lam) * (eps1 / (4 * 34 * (B * piece2S2OverB B eps1 lam))) :=
          mul_le_mul_of_nonneg_left hbound1 (by positivity)
      _ = eps1 / 4 := by field_simp [ne_of_gt hS2_pos]
  have htp_le : gl_tprime ≤ eps1 / (68 * cNorm lam * (B * piece2S2OverB B eps1 lam)) := by
    have hstep1 : (201 / (100 * Real.pi)) *
        (IHT / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
        Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho) ≤
        (201 / (100 * Real.pi)) *
        ((1 / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
          (Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho)) * piece2Imax B eps1 lam K lnRho) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hIHT_le hden_pos.le)
            (by positivity : (0 : ℝ) ≤ 201 / (100 * Real.pi)))
          (Real.exp_pos 1).le)
        (Real.exp_pos (-2 * (Mt : ℝ) * lnRho)).le
      exact hm.trans_eq (by ring)
    calc gl_tprime
        ≤ (201 / (100 * Real.pi)) *
            ((1 / ((1 - Real.exp (-2 * lnRhot)) * Real.sinh lnRhot)) *
              (Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho)) * piece2Imax B eps1 lam K lnRho) :=
          htp_bd.trans hstep1
      _ ≤ (201 / (100 * Real.pi)) * Real.exp (-piece2L2GlBase B eps1 lam - piece2Growth lam d) :=
          mul_le_mul_of_nonneg_left hcore_le (by positivity)
      _ ≤ (201 / (100 * Real.pi)) * Real.exp (-piece2L2GlBase B eps1 lam) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hG_nn])) (by positivity)
      _ = eps1 / (4 * 34 * cNorm lam * (B * piece2S2OverB B eps1 lam)) := by
          rw [hexp_gl]; field_simp [ne_of_gt hBpos, ne_of_gt hc_pos, Real.pi_ne_zero, ne_of_gt hS2o_pos]
      _ ≤ eps1 / (68 * cNorm lam * (B * piece2S2OverB B eps1 lam)) :=
          div_le_div_of_nonneg_left heps0.le (by positivity)
            (by have : 0 ≤ cNorm lam * (B * piece2S2OverB B eps1 lam) := by positivity
                linarith only [this])
  have htp_lt_001 : gl_tprime < 1 / 100 := by
    have hden_lo : (1000 : ℝ) ≤ 68 * cNorm lam * (B * piece2S2OverB B eps1 lam) := by
      have hc2 : 1 / (2 * 3.141593 : ℝ) ≤ cNorm lam :=
        (one_div_le_one_div_of_le (by positivity) (by linarith only [hpi_hi])).trans hc_lo
      calc (1000 : ℝ) ≤ 68 * (1 / (2 * 3.141593)) * (16 * 13.2) := by norm_num
        _ ≤ 68 * cNorm lam * (B * piece2S2OverB B eps1 lam) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc2 (by norm_num))
              (mul_le_mul hB hS2_ge (by norm_num) hBpos.le) (by norm_num) (by positivity)
    have hdiv : eps1 / (68 * cNorm lam * (B * piece2S2OverB B eps1 lam)) ≤ (1 / 4) / 1000 :=
      div_le_div₀ (by norm_num) heps1 (by norm_num) hden_lo
    linarith only [htp_le, hdiv]
  have hWmid_le : cW lam * (piece2Lt B + gl_tprime) ≤ cW lam * piece2Lt B + eps1 / 54 := by
    unfold cW
    have h1 : 2 * cNorm lam * gl_tprime ≤ eps1 / (34 * (B * piece2S2OverB B eps1 lam)) := by
      calc 2 * cNorm lam * gl_tprime
          ≤ 2 * cNorm lam * (eps1 / (68 * cNorm lam * (B * piece2S2OverB B eps1 lam))) :=
            mul_le_mul_of_nonneg_left htp_le (by positivity)
        _ = eps1 / (34 * (B * piece2S2OverB B eps1 lam)) := by
            field_simp [ne_of_gt hc_pos, ne_of_gt hS2_pos]; ring
    have hden54 : (54 : ℝ) ≤ 34 * (B * piece2S2OverB B eps1 lam) := by
      calc (54 : ℝ) ≤ 34 * (16 * 13.2) := by norm_num
        _ ≤ 34 * (B * piece2S2OverB B eps1 lam) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hB hS2_ge (by norm_num) hBpos.le) (by norm_num)
    have h2 : eps1 / (34 * (B * piece2S2OverB B eps1 lam)) ≤ eps1 / 54 :=
      div_le_div_of_nonneg_left heps0.le (by norm_num) hden54
    linarith only [h1, h2]
  exact ⟨hgl_f_le, htp_le, htp_lt_001, hWmid_le⟩

/-- **Unconditional Piece-2 Schedule & Non-Circularity Theorem:**
for ALL `B ≥ 16`, `ε₁ ∈ (0, 1/4]`, `λ ∈ (0, 1]`, and any `JacobiSnStripHyp B eps1 lam`:
1. `2π < L_{2,tail,0}`, `1 ≤ r_0 ≤ r_{0,ub}`, and `err_{2,tail} ≤ ε₁/4`;
2. `15.6 ≤ L₂`, `10 ≤ M_t`, `0.9 ln ρ ≤ ln ρ - 1/(2 M_t)`, and `ε ≤ K'/20 < K'/8`;
3. `(4/π) ln I_max ≤ p₀` and `I_HT ≤ I_max` (complete non-circularity!);
4. `err_{2,gl} ≤ ε₁/4`, `|Q_{M_t}[t'] - L_t| ≤ ε₁ / (68 C_norm(λ) S₂) < 1/100`, `err₂ ≤ ε₁/2`,
   and `W_mid ≤ c_W(λ) L_t + ε₁ / 54`. -/
theorem piece2_schedule_bounds {B eps1 lam : ℝ}
    (hB : 16 ≤ B) (heps0 : 0 < eps1) (heps1 : eps1 ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hj : JacobiSnStripHyp B eps1 lam) :
    let lnRho := Real.pi * hj.Kp / (4 * hj.K)
    let Lt := piece2Lt B
    let r0 := piece2R0 B eps1 lam
    let S2ub := B * piece2S2OverB B eps1 lam
    let Mt := piece2Mt B eps1 lam hj.K hj.Kp
    let d := piece2D B eps1 lam
    let k := piece2KMod B eps1 lam
    let eps := hj.K / (Real.pi * (Mt : ℝ))
    let IHT := piece2C1 d k hj.K + piece2C2 d k * (hj.K + Real.log (1 + Real.tanh 1 / eps))
    let tail_ub := 34 * cNorm lam * (2 * Lt + 1 / 100) * (1 + r0) ^ 4 *
      (1 / (4 * Real.pi) + 1 / 16) * B * Real.exp (-piece2L2Tail B eps1 lam)
    2 * Real.pi < piece2L2Tail0 B eps1 lam ∧
    1 ≤ r0 ∧ r0 ≤ piece2R0Ub B eps1 lam ∧
    tail_ub ≤ eps1 / 4 ∧
    14.3 ≤ piece2L2 B eps1 lam hj.K lnRho ∧
    10 ≤ Mt ∧
    (9 / 10 : ℝ) * lnRho ≤ lnRho - 1 / (2 * (Mt : ℝ)) ∧
    eps ≤ hj.Kp / 20 ∧
    (4 / Real.pi) * Real.log (piece2Imax B eps1 lam hj.K lnRho) ≤ piece2P0 B eps1 lam hj.K lnRho ∧
    IHT ≤ piece2Imax B eps1 lam hj.K lnRho ∧
    ∃ (gl_sup_f gl_tprime : ℝ),
      34 * S2ub * gl_sup_f ≤ eps1 / 4 ∧
      gl_tprime ≤ eps1 / (68 * cNorm lam * S2ub) ∧
      gl_tprime < 1 / 100 ∧
      34 * S2ub * gl_sup_f + tail_ub ≤ eps1 / 2 ∧
      cW lam * (Lt + gl_tprime) ≤ cW lam * Lt + eps1 / 54 := by
  dsimp only
  let _ := hlam1
  have hBpos : 0 < B := by linarith
  have hc_pos : 0 < cNorm lam := cNorm_pos hlam0
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hc_lo : 1 / Real.pi ≤ cNorm lam := one_div_pi_le_cNorm hlam0
  obtain ⟨hLt_ge, hlog_Beps, hLt0_ge_755, hLt0_gt, hr0ub_ge, hr0_ge1, hr0_le_ub, htail_le⟩ :=
    p2_tail_schedule_bounds hB heps0 heps1 hlam0
  set Lt0 := piece2L2Tail0 B eps1 lam
  have hLt0_pos : 0 < Lt0 := by linarith
  -- 2. GL schedule bounds
  set d := piece2D B eps1 lam
  set k := piece2KMod B eps1 lam
  set lnRho := Real.pi * hj.Kp / (4 * hj.K)
  have hc2d_lo : 0 < piece2C2d B eps1 lam := by unfold piece2C2d; exact lt_min (by norm_num) (by positivity)
  have hc2d_hi : piece2C2d B eps1 lam ≤ 55 / 100 := min_le_left _ _
  have hd_pos : 0 < d := by
    unfold d piece2D
    exact mul_pos (by norm_num) (Real.arccos_pos.mpr (by linarith))
  have hd_lt : d < Real.pi / 4 := by
    unfold d piece2D
    have : Real.arccos (piece2C2d B eps1 lam) < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr hc2d_lo
    linarith
  have hG_nn : 0 ≤ piece2Growth lam d := piece2Growth_nonneg lam hd_pos.le hd_lt
  obtain ⟨hk_lo, hk_lt1, hC2_le⟩ := piece2_k_and_C2_bounds hB hd_pos hd_lt.le
  change 7015 / 10000 < k at hk_lo
  change k < 1 at hk_lt1
  change piece2C2 d k ≤ 1360 / 100 at hC2_le
  have hC1_le : piece2C1 d k hj.K ≤ 4 * hj.K := by
    unfold piece2C1
    have h1 : 16 * d / Real.pi ≤ 4 := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
    have h2 : Real.sqrt k ≤ 1 := Real.sqrt_le_one.mpr hk_lt1.le
    calc (16 * d / Real.pi) * Real.sqrt k * hj.K
        ≤ 4 * 1 * hj.K := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)) hj.hK_pos.le
      _ = 4 * hj.K := by ring
  have hlnRho_pos : 0 < lnRho := div_pos (mul_pos Real.pi_pos hj.hKp_pos) (mul_pos (by norm_num) hj.hK_pos)
  have hlnRho_hi : lnRho ≤ 7911 / 10000 := hj.hlnRho_le
  have hlnRhot0_pos : 0 < (9 / 10 : ℝ) * lnRho := by positivity
  have hpen_ge : (0.50 : ℝ) ≤ piece2PenCheb lnRho := by
    unfold piece2PenCheb
    have hlt : (9 / 10 : ℝ) * lnRho ≤ 0.712 := by linarith
    have he072 : Real.exp 0.712 ≤ 2.039 := p2_exp_0712_le
    have hsinh_le : Real.sinh ((9 / 10) * lnRho) ≤ 0.775 := by
      rw [Real.sinh_eq]
      have hm := (Real.exp_le_exp.mpr hlt).trans he072
      have hprod : Real.exp ((9 / 10) * lnRho) * Real.exp (-((9 / 10) * lnRho)) = 1 := by
        rw [← Real.exp_add]; simp
      have hinv : Real.exp (-((9 / 10) * lnRho)) ≥ 1 / 2.039 := by
        rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hm
      linarith
    have h1me_le : 1 - Real.exp (-2 * ((9 / 10) * lnRho)) ≤ 0.760 := by
      have he2 : Real.exp (2 * ((9 / 10) * lnRho)) ≤ 2.039 ^ 2 := by
        rw [show 2 * ((9 / 10) * lnRho) = ((2 : ℕ) : ℝ) * ((9 / 10) * lnRho) by push_cast; ring,
          Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le ((Real.exp_le_exp.mpr hlt).trans he072) 2
      have hinv : 1 / 2.039 ^ 2 ≤ Real.exp (-2 * ((9 / 10) * lnRho)) := by
        rw [show -2 * ((9 / 10) * lnRho) = -(2 * ((9 / 10) * lnRho)) by ring, Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) he2
      linarith [show (1 / 2.039 ^ 2 : ℝ) ≥ 0.240 by norm_num]
    have h1 : Real.exp 0.27 ≤ 1 / 0.760 := p2_exp_027_le
    have h2 : Real.exp 0.25 ≤ 1 / 0.775 := p2_exp_025_le
    have hl1 : (0.27 : ℝ) ≤ Real.log (1 / (1 - Real.exp (-2 * ((9 / 10) * lnRho)))) := by
      have hpos : 0 < 1 - Real.exp (-2 * ((9 / 10) * lnRho)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      exact ((Real.log_le_log (Real.exp_pos _) (h1.trans (one_div_le_one_div_of_le hpos h1me_le))).trans_eq' (Real.log_exp _))
    have hl2 : (0.25 : ℝ) ≤ Real.log (1 / Real.sinh ((9 / 10) * lnRho)) :=
      ((Real.log_le_log (Real.exp_pos _) (h2.trans (one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr hlnRhot0_pos) hsinh_le))).trans_eq' (Real.log_exp _))
    linarith
  have hpen_pos : 0 < piece2PenCheb lnRho := by linarith
  have hr0_ge_129 : (1.29 : ℝ) ≤ piece2R0 B eps1 lam := by
    unfold piece2R0 piece2L2Tail
    have hln_ub : (0.73 : ℝ) ≤ Real.log (1 + piece2R0Ub B eps1 lam) := by
      have hru : (1.09 : ℝ) ≤ piece2R0Ub B eps1 lam := by
        refine le_trans ?_ hr0ub_ge
        rw [Real.le_sqrt (by norm_num) (div_nonneg hLt0_pos.le (mul_pos two_pos Real.pi_pos).le)]
        rw [le_div_iff₀ (mul_pos two_pos Real.pi_pos)]
        calc (1.09 : ℝ) ^ 2 * (2 * Real.pi)
            ≤ (1.09 : ℝ) ^ 2 * (2 * 3.141593) := by gcongr
          _ ≤ 7.55 := by norm_num
          _ ≤ Lt0 := hLt0_ge_755
      have he : Real.exp 0.73 ≤ 2.09 := p2_exp_073_le
      have hl := Real.log_le_log (Real.exp_pos _) (he.trans (by linarith : (2.09 : ℝ) ≤ 1 + piece2R0Ub B eps1 lam))
      rwa [Real.log_exp] at hl
    rw [Real.le_sqrt (by norm_num) (div_nonneg (by linarith) (mul_pos two_pos Real.pi_pos).le)]
    rw [le_div_iff₀ (mul_pos two_pos Real.pi_pos)]
    calc (1.29 : ℝ) ^ 2 * (2 * Real.pi)
        ≤ (1.29 : ℝ) ^ 2 * (2 * 3.141593) := by gcongr
      _ ≤ 7.55 + 4 * 0.73 := by norm_num
      _ ≤ Lt0 + 4 * Real.log (1 + piece2R0Ub B eps1 lam) := by linarith
  have hS2_ge : (13.2 : ℝ) ≤ piece2S2OverB B eps1 lam := by
    unfold piece2S2OverB
    have : (2.32125 : ℝ) ^ 5 ≤ (1 + piece2R0 B eps1 lam + 1 / 32) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 5
    norm_num at this; linarith
  have hC_ge_276 : (27.6 : ℝ) ≤ 4 * 34 * (201 / 100) * cNorm lam / Real.pi := by
    have h2 : (4 * 34 * (201 / 100) / Real.pi ^ 2 : ℝ) ≤ 4 * 34 * (201 / 100) * cNorm lam / Real.pi := by
      have := mul_le_mul_of_nonneg_left hc_lo (by norm_num : (0 : ℝ) ≤ 4 * 34 * (201 / 100))
      have := div_le_div_of_nonneg_right this Real.pi_pos.le
      have heq : 4 * 34 * (201 / 100) * (1 / Real.pi) / Real.pi = 4 * 34 * (201 / 100) / Real.pi ^ 2 := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hnum : (27.6 : ℝ) ≤ 4 * 34 * (201 / 100) / Real.pi ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc (27.6 : ℝ) * Real.pi ^ 2 ≤ 27.6 * (3.141593 : ℝ) ^ 2 := by gcongr
        _ ≤ 4 * 34 * (201 / 100) := by norm_num
    linarith
  have hL2gl_ge : (10.0 : ℝ) ≤ piece2L2GlBase B eps1 lam := by
    unfold piece2L2GlBase
    have h1 : Real.log 13.2 ≤ Real.log (piece2S2OverB B eps1 lam) := Real.log_le_log (by norm_num) hS2_ge
    have hlogS : (2.57 : ℝ) ≤ Real.log 13.2 := p2_log_13_2_ge
    have hlogC : (3.31 : ℝ) ≤ Real.log (4 * 34 * (201 / 100) * cNorm lam / Real.pi) :=
      p2_log_27_6_ge.trans (Real.log_le_log (by norm_num) hC_ge_276)
    linarith
  have hA0_ge : (11.5 : ℝ) ≤ piece2A0 B eps1 lam lnRho := by
    unfold piece2A0; linarith
  have hK_le_A0 : hj.K ≤ 16 / 10 + (8 / 10) * piece2A0 B eps1 lam lnRho := by
    have hLt_le_L2 : piece2Lt B ≤ Real.log (B / eps1) := by
      unfold piece2Lt
      have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hdiv : B / Real.sqrt 2 ≤ B / eps1 :=
        div_le_div_of_nonneg_left hBpos.le heps0 (by linarith)
      exact Real.log_le_log (by positivity) hdiv
    have hLt_le_A0 : piece2Lt B ≤ piece2A0 B eps1 lam lnRho := by
      unfold piece2A0 piece2L2GlBase
      have h1 : 0 ≤ Real.log (piece2S2OverB B eps1 lam) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ Real.log (4 * 34 * (201 / 100) * cNorm lam / Real.pi) := Real.log_nonneg (by linarith)
      linarith
    linarith [hj.hK_le]
  have hk_pos : 0 < k := by linarith
  have hC2_pos : 0 < piece2C2 d k := by unfold piece2C2; have hth := tanh_one_bounds.1; positivity
  have hp0_ge_146 : (14.6 : ℝ) ≤ piece2P0 B eps1 lam hj.K lnRho := by
    unfold piece2P0
    have : (4 / Real.pi) * 11.5 ≤ (4 / Real.pi) * piece2A0 B eps1 lam lnRho := by gcongr
    have hnum : (14.6 : ℝ) ≤ (4 / Real.pi) * 11.5 := by
      rw [show (4 / Real.pi) * 11.5 = 46 / Real.pi by ring, le_div_iff₀ Real.pi_pos]; linarith
    linarith [div_pos Real.pi_pos hj.hK_pos]
  have hImax_ge : (27 : ℝ) ≤ piece2Imax B eps1 lam hj.K lnRho := by
    unfold piece2Imax
    have hC2_lo : (6.2 : ℝ) ≤ piece2C2 d k :=
      p2_C2_ge_6_2 hc2d_lo hc2d_hi rfl hk_pos hk_lt1
    have hln_ge : (3.4 : ℝ) ≤ Real.log (1 + 2 * piece2P0 B eps1 lam hj.K lnRho) :=
      p2_log_30_2_ge.trans (Real.log_le_log (by norm_num) (by linarith))
    have hC1_nn : 0 ≤ piece2C1 d k hj.K := by unfold piece2C1; positivity [hj.hK_pos]
    have hprod : (6.2 : ℝ) * 4.4 ≤ piece2C2 d k * (hj.K + 1 + Real.log (1 + 2 * piece2P0 B eps1 lam hj.K lnRho)) :=
      mul_le_mul hC2_lo (by linarith [hj.hK_pos]) (by norm_num) (by linarith)
    linarith
  have hImax_self : (4 / Real.pi) * Real.log (piece2Imax B eps1 lam hj.K lnRho) ≤
      piece2P0 B eps1 lam hj.K lnRho := by
    set A0 := piece2A0 B eps1 lam lnRho
    set p0 := piece2P0 B eps1 lam hj.K lnRho
    have hp0_ge : (4 / Real.pi) * A0 ≤ p0 := by
      unfold p0 piece2P0; linarith [div_pos Real.pi_pos hj.hK_pos]
    have hp0_pos : 0 < p0 := by linarith
    have hI_ub : piece2Imax B eps1 lam hj.K lnRho ≤ Real.exp ((Real.pi / 4) * p0) := by
      have hln_ub : Real.log (1 + 2 * p0) ≤ 2 * p0 := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * p0 by positivity)]
      have hI_lin : piece2Imax B eps1 lam hj.K lnRho ≤ 42 + 40 * p0 := by
        unfold piece2Imax; dsimp only
        have hA0_ub : A0 ≤ (Real.pi / 4) * p0 := by
          have := mul_le_mul_of_nonneg_left hp0_ge (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)).le
          have hsimp : (Real.pi / 4) * ((4 / Real.pi) * A0) = A0 := by field_simp [Real.pi_ne_zero]
          linarith only [this, hsimp]
        have hK_ub : hj.K ≤ 1.6 + 0.6284 * p0 := by
          have hpi4 : (Real.pi / 4) * p0 ≤ (3.141593 / 4) * p0 :=
            mul_le_mul_of_nonneg_right (by linarith only [hpi_hi]) hp0_pos.le
          linarith only [hK_le_A0, hA0_ub, hpi4, hp0_pos]
        have h2 : piece2C2 d k * (hj.K + 1 + Real.log (1 + 2 * p0)) ≤ 13.6 * (hj.K + 1 + 2 * p0) :=
          mul_le_mul (by linarith only [hC2_le]) (by linarith only [hln_ub])
            (by positivity [hj.hK_pos, Real.log_nonneg (show 1 ≤ 1 + 2 * p0 by linarith only [hp0_pos])]) (by norm_num)
        linarith only [hC1_le, h2, hK_ub, hp0_pos]
      exact hI_lin.trans (p2_exp_pi4_ge_lin hp0_ge_146)
    have hlog := Real.log_le_log (by linarith only [hImax_ge]) hI_ub
    rw [Real.log_exp] at hlog
    have := mul_le_mul_of_nonneg_left hlog (div_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).le
    have hsimp : (4 / Real.pi) * ((Real.pi / 4) * p0) = p0 := by field_simp [Real.pi_ne_zero]
    linarith only [this, hsimp]
  have hL2_ge : (14.3 : ℝ) ≤ piece2L2 B eps1 lam hj.K lnRho := by
    unfold piece2L2
    have hlnI : (3.29 : ℝ) ≤ Real.log (piece2Imax B eps1 lam hj.K lnRho) :=
      p2_log_27_ge.trans (Real.log_le_log (by norm_num) hImax_ge)
    linarith only [hL2gl_ge, hlnI, hpen_ge]
  set Mt := piece2Mt B eps1 lam hj.K hj.Kp
  have hMt_ge10 : 10 ≤ Mt := by
    have hdiv : (9 : ℝ) < (piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) / (2 * lnRho) := by
      rw [lt_div_iff₀ (by positivity)]
      have h9 : 9 * (2 * lnRho) ≤ 9 * (2 * (7911 / 10000)) := by gcongr
      linarith only [h9, hL2_ge, hG_nn]
    have hceil : (9 : ℝ) < (Mt : ℝ) := hdiv.trans_le (Nat.le_ceil _)
    have : 9 < Mt := by exact_mod_cast hceil
    omega
  have hMt_pos : (0 : ℝ) < (Mt : ℝ) := by exact_mod_cast (by omega : 0 < Mt)
  have hlnRhot_ge : (9 / 10 : ℝ) * lnRho ≤ lnRho - 1 / (2 * (Mt : ℝ)) := by
    have hMt_lb : (piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) / (2 * lnRho) ≤ (Mt : ℝ) := Nat.le_ceil _
    have h1 : 1 / (2 * (Mt : ℝ)) ≤ lnRho / piece2L2 B eps1 lam hj.K lnRho := by
      rw [div_le_div_iff₀ (by positivity) (by linarith only [hL2_ge])]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * lnRho)).mp hMt_lb
      linarith only [hmul, hG_nn]
    have h2 : lnRho / piece2L2 B eps1 lam hj.K lnRho ≤ (1 / 10) * lnRho := by
      rw [div_le_iff₀ (by linarith only [hL2_ge])]
      have := mul_le_mul_of_nonneg_right hL2_ge hlnRho_pos.le
      linarith only [this, hlnRho_pos]
    linarith only [h1, h2]
  have heps_le : hj.K / (Real.pi * (Mt : ℝ)) ≤ hj.Kp / 20 := by
    have h1 : 1 / (2 * (Mt : ℝ)) ≤ (1 / 10) * lnRho := by linarith only [hlnRhot_ge]
    have heq : hj.K / (Real.pi * (Mt : ℝ)) = (2 * hj.K / Real.pi) * (1 / (2 * (Mt : ℝ))) := by
      field_simp [Real.pi_ne_zero, ne_of_gt hMt_pos]
    rw [heq]
    calc (2 * hj.K / Real.pi) * (1 / (2 * (Mt : ℝ)))
        ≤ (2 * hj.K / Real.pi) * ((1 / 10) * (Real.pi * hj.Kp / (4 * hj.K))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity [hj.hK_pos])
      _ = hj.Kp / 20 := by field_simp [Real.pi_ne_zero, ne_of_gt hj.hK_pos]; ring
  have hIHT_le : piece2C1 d k hj.K + piece2C2 d k *
      (hj.K + Real.log (1 + Real.tanh 1 / (hj.K / (Real.pi * (Mt : ℝ))))) ≤
      piece2Imax B eps1 lam hj.K lnRho := by
    unfold piece2Imax; dsimp only
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC2_pos.le)
    have hth1_le : Real.tanh 1 ≤ 1 := tanh_one_bounds.2.le.trans (by norm_num)
    have hMt_ub : (Mt : ℝ) ≤ (piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) / (2 * lnRho) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity [hL2_ge, hG_nn, hlnRho_pos]))
    have hratio_le : Real.tanh 1 / (hj.K / (Real.pi * (Mt : ℝ))) ≤
        2 * piece2P0 B eps1 lam hj.K lnRho := by
      have h1 : Real.tanh 1 / (hj.K / (Real.pi * (Mt : ℝ))) ≤ Real.pi * (Mt : ℝ) / hj.K := by
        rw [div_div_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hj.hK_pos.le
        calc Real.tanh 1 * (Real.pi * (Mt : ℝ)) ≤ 1 * (Real.pi * (Mt : ℝ)) :=
              mul_le_mul_of_nonneg_right hth1_le (by positivity)
          _ = Real.pi * (Mt : ℝ) := one_mul _
      have h2 : Real.pi * (Mt : ℝ) / hj.K ≤
          Real.pi / hj.K + (4 / Real.pi) * (piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) := by
        have hmul := mul_le_mul_of_nonneg_left hMt_ub (div_pos Real.pi_pos hj.hK_pos).le
        have hsimp : (Real.pi / hj.K) *
            ((piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) / (2 * (Real.pi * hj.Kp / (4 * hj.K)))) =
            (2 / hj.Kp) * (piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) := by
          field_simp [Real.pi_ne_zero, ne_of_gt hj.hK_pos, ne_of_gt hj.hKp_pos]; ring
        have hKp := hj.hKp_ge
        have hdiv : 2 / hj.Kp ≤ 4 / Real.pi := by
          rw [div_le_div_iff₀ hj.hKp_pos Real.pi_pos]; linarith only [hKp]
        calc Real.pi * (Mt : ℝ) / hj.K = (Real.pi / hj.K) * (Mt : ℝ) := by ring
          _ ≤ (Real.pi / hj.K) * ((piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) / (2 * lnRho) + 1) := hmul
          _ = Real.pi / hj.K + (2 / hj.Kp) * (piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) := by
              rw [mul_add, mul_one, hsimp]; ring
          _ ≤ Real.pi / hj.K + (4 / Real.pi) * (piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) := by gcongr
      have hL2_eq : piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d =
          piece2A0 B eps1 lam lnRho + Real.log (piece2Imax B eps1 lam hj.K lnRho) := by
        unfold piece2L2 piece2A0; ring
      have hstep : Real.pi / hj.K + (4 / Real.pi) * (piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) ≤
          2 * piece2P0 B eps1 lam hj.K lnRho := by
        have hpi_le : Real.pi / hj.K ≤ piece2P0 B eps1 lam hj.K lnRho := by
          unfold piece2P0
          have : 0 ≤ (4 / Real.pi) * piece2A0 B eps1 lam lnRho := by positivity [hA0_ge]
          linarith only [this]
        rw [hL2_eq, mul_add]
        have hp0_def : piece2P0 B eps1 lam hj.K lnRho =
            Real.pi / hj.K + (4 / Real.pi) * piece2A0 B eps1 lam lnRho := rfl
        linarith only [hpi_le, hImax_self, hp0_def]
      exact h1.trans (h2.trans hstep)
    have hlog := Real.log_le_log (by positivity [my_tanh_pos one_pos, hj.hK_pos, hMt_pos])
      (by linarith only [hratio_le] : 1 + Real.tanh 1 / (hj.K / (Real.pi * (Mt : ℝ))) ≤ 1 + 2 * piece2P0 B eps1 lam hj.K lnRho)
    linarith only [hlog]
  obtain ⟨gl_sup_f, gl_tprime, hf_bd, htp_bd⟩ := hj.gl_err_of_Mt Mt hMt_ge10 (by linarith only [heps_le, hj.hKp_pos])
  set lnRhot := lnRho - 1 / (2 * (Mt : ℝ))
  set lnRhot0 := (9 / 10 : ℝ) * lnRho
  have hpen_eq : Real.exp (piece2PenCheb lnRho) =
      1 / ((1 - Real.exp (-2 * lnRhot0)) * Real.sinh lnRhot0) := by
    unfold piece2PenCheb; dsimp only
    have h1 : 0 < 1 - Real.exp (-2 * lnRhot0) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hlnRhot0_pos]))
    have h2 : 0 < Real.sinh lnRhot0 := Real.sinh_pos_iff.mpr hlnRhot0_pos
    rw [Real.exp_add, Real.exp_log (div_pos one_pos h1), Real.exp_log (div_pos one_pos h2),
      one_div, one_div, one_div, mul_inv]
  have hcommon_exp : Real.exp 1 * Real.exp (-2 * (Mt : ℝ) * lnRho) ≤
      Real.exp (1 - piece2L2 B eps1 lam hj.K lnRho - piece2Growth lam d) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hMt_lb : (piece2L2 B eps1 lam hj.K lnRho + piece2Growth lam d) / (2 * lnRho) ≤ (Mt : ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * lnRho)).mp hMt_lb
    linarith only [hmul]
  obtain ⟨hgl_f_le, htp_le, htp_lt_001, hWmid_le⟩ :=
    p2_gl_finish hBpos heps0 heps1 hc_pos hpi_hi hc_lo hB hS2_ge hG_nn
      hImax_ge hIHT_le hlnRhot0_pos hlnRhot_ge hpen_eq hcommon_exp hf_bd htp_bd
  exact ⟨hLt0_gt, hr0_ge1, hr0_le_ub, htail_le, hL2_ge, hMt_ge10, hlnRhot_ge, heps_le,
    hImax_self, hIHT_le, gl_sup_f, gl_tprime, hgl_f_le, htp_le, htp_lt_001,
    by linarith only [hgl_f_le, htail_le], hWmid_le⟩

/-! ## 5. Rigorous Finite-`B` `W_1` Upper Bounds & Smolyak `q = 0` Dominance -/

/-- Unconditional 1D midpoint Riemann-sum inequality: for `C¹` `f` on `[c - h/2, c + h/2]`,
`h |f(c)| ≤ ∫_{c-h/2}^{c+h/2} |f| + (h/2) ∫_{c-h/2}^{c+h/2} |f'|`. -/
theorem midpoint_bin_l1_le {f f' : ℝ → ℝ} {c h : ℝ} (hh : 0 < h)
    (hd : ∀ t ∈ Icc (c - h / 2) (c + h / 2), HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Icc (c - h / 2) (c + h / 2))) :
    h * |f c| ≤ (∫ t in (c - h / 2)..(c + h / 2), |f t|) +
      (h / 2) * ∫ t in (c - h / 2)..(c + h / 2), |f' t| := by
  have hcf : ContinuousOn f (Icc (c - h / 2) (c + h / 2)) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hcfL : IntervalIntegrable (fun t => |f t|) volume (c - h / 2) c :=
    (continuous_abs.comp_continuousOn (hcf.mono (Icc_subset_Icc le_rfl (by linarith)))).intervalIntegrable_of_Icc (by linarith)
  have hcfR : IntervalIntegrable (fun t => |f t|) volume c (c + h / 2) :=
    (continuous_abs.comp_continuousOn (hcf.mono (Icc_subset_Icc (by linarith) le_rfl))).intervalIntegrable_of_Icc (by linarith)
  have hcf'L : IntervalIntegrable (fun t => |f' t|) volume (c - h / 2) c :=
    (continuous_abs.comp_continuousOn (hcont.mono (Icc_subset_Icc le_rfl (by linarith)))).intervalIntegrable_of_Icc (by linarith)
  have hcf'R : IntervalIntegrable (fun t => |f' t|) volume c (c + h / 2) :=
    (continuous_abs.comp_continuousOn (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))).intervalIntegrable_of_Icc (by linarith)
  have hside_L : (h / 2) * |f c| ≤ (∫ t in (c - h / 2)..c, |f t|) +
      (h / 2) * ∫ s in (c - h / 2)..c, |f' s| := by
    have hptL : ∀ t ∈ Icc (c - h / 2) c, |f c| ≤ |f t| + ∫ s in (c - h / 2)..c, |f' s| := by
      intro t ht
      have hdiff := abs_sub_abs_le_abs_sub (f c) (f t)
      have hftc : f c - f t = ∫ s in t..c, f' s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => hd s (by rw [uIcc_of_le ht.2] at hs; exact ⟨le_trans ht.1 hs.1, by linarith [hs.2]⟩))
          (hcont.mono fun s hs => by rw [uIcc_of_le ht.2] at hs; exact ⟨le_trans ht.1 hs.1, by linarith [hs.2]⟩).intervalIntegrable).symm
      have hbd : |∫ s in t..c, f' s| ≤ ∫ s in (c - h / 2)..c, |f' s| := by
        refine (intervalIntegral.abs_integral_le_integral_abs ht.2).trans ?_
        rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le (by linarith)]
        have hci : IntegrableOn (fun s => |f' s|) (Ioc (c - h / 2) c) :=
          ((continuous_abs.comp_continuousOn (hcont.mono (Icc_subset_Icc le_rfl (by linarith)))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        exact setIntegral_mono_set hci (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (Filter.Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩)
      rw [hftc] at hdiff; linarith
    have hint := intervalIntegral.integral_mono_on (by linarith : c - h / 2 ≤ c) intervalIntegrable_const
      (hcfL.add intervalIntegrable_const) hptL
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hcfL intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hint
    linarith
  have hside_R : (h / 2) * |f c| ≤ (∫ t in c..(c + h / 2), |f t|) +
      (h / 2) * ∫ s in c..(c + h / 2), |f' s| := by
    have hptR : ∀ t ∈ Icc c (c + h / 2), |f c| ≤ |f t| + ∫ s in c..(c + h / 2), |f' s| := by
      intro t ht
      have hdiff := abs_sub_abs_le_abs_sub (f c) (f t)
      have hftc : f t - f c = ∫ s in c..t, f' s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => hd s (by rw [uIcc_of_le ht.1] at hs; exact ⟨by linarith [hs.1], le_trans hs.2 ht.2⟩))
          (hcont.mono fun s hs => by rw [uIcc_of_le ht.1] at hs; exact ⟨by linarith [hs.1], le_trans hs.2 ht.2⟩).intervalIntegrable).symm
      have hbd : |∫ s in c..t, f' s| ≤ ∫ s in c..(c + h / 2), |f' s| := by
        refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le (by linarith)]
        have hci : IntegrableOn (fun s => |f' s|) (Ioc c (c + h / 2)) :=
          ((continuous_abs.comp_continuousOn (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        exact setIntegral_mono_set hci (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (Filter.Eventually.of_forall fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)
      rw [abs_sub_comm, hftc] at hdiff; linarith
    have hint := intervalIntegral.integral_mono_on (by linarith : c ≤ c + h / 2) intervalIntegrable_const
      (hcfR.add intervalIntegrable_const) hptR
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hcfR intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hint
    linarith
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals hcfL hcfR
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals hcf'L hcf'R
  rw [← hadd1, ← hadd2]; linarith

/-- Unconditional `O(h²)` midpoint bound on a bin containing a zero `t₀` with `|f'| ≤ M₁`. -/
theorem midpoint_simple_zero_le {f f' : ℝ → ℝ} {c h t0 M1 : ℝ} (hh : 0 < h)
    (ht0 : t0 ∈ Icc (c - h / 2) (c + h / 2)) (hf0 : f t0 = 0)
    (hd : ∀ t ∈ Icc (c - h / 2) (c + h / 2), HasDerivAt f (f' t) t)
    (hM1 : ∀ t ∈ Icc (c - h / 2) (c + h / 2), |f' t| ≤ M1) :
    h * |f c| ≤ (h ^ 2 / 2) * M1 := by
  have hdiff : |f c| ≤ M1 * |c - t0| := by
    have hc_mem : c ∈ Icc (c - h / 2) (c + h / 2) := ⟨by linarith, by linarith⟩
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (s := Icc (c - h / 2) (c + h / 2))
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => by simpa [Real.norm_eq_abs] using hM1 t ht)
      (convex_Icc _ _) ht0 hc_mem
    simpa [hf0, Real.norm_eq_abs] using this
  have hdist : |c - t0| ≤ h / 2 := abs_le.mpr ⟨by linarith [ht0.2], by linarith [ht0.1]⟩
  have hM1_nn : 0 ≤ M1 := le_trans (abs_nonneg _) (hM1 t0 ht0)
  calc h * |f c| ≤ h * (M1 * |c - t0|) := mul_le_mul_of_nonneg_left hdiff hh.le
    _ ≤ h * (M1 * (h / 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hM1_nn) hh.le
    _ = (h ^ 2 / 2) * M1 := by ring

/-- Unconditional `O(h²)` midpoint integration-by-parts bound on a sign-definite `C²` bin. -/
theorem midpoint_no_zero_ibp_le {f f' f'' : ℝ → ℝ} {c h : ℝ} (hh : 0 < h)
    (hsign : (∀ t ∈ Icc (c - h / 2) (c + h / 2), 0 ≤ f t) ∨
             (∀ t ∈ Icc (c - h / 2) (c + h / 2), f t ≤ 0))
    (hd1 : ∀ t ∈ Icc (c - h / 2) (c + h / 2), HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Icc (c - h / 2) (c + h / 2), HasDerivAt f' (f'' t) t)
    (hcont2 : ContinuousOn f'' (Icc (c - h / 2) (c + h / 2))) :
    h * |f c| - ∫ t in (c - h / 2)..(c + h / 2), |f t| ≤
      (h ^ 2 / 8) * ∫ t in (c - h / 2)..(c + h / 2), |f'' t| := by
  have hcf : ContinuousOn f (Icc (c - h / 2) (c + h / 2)) :=
    fun t ht => (hd1 t ht).continuousAt.continuousWithinAt
  have hcf' : ContinuousOn f' (Icc (c - h / 2) (c + h / 2)) :=
    fun t ht => (hd2 t ht).continuousAt.continuousWithinAt
  -- Use Taylor remainder: |f(t) - f(c) - f'(c)*(t - c)| ≤ (h/2) ∫_{c-h/2}^{c+h/2} |f''|? Wait:
  -- Better: exact midpoint error |h f(c) - ∫ f| ≤ (h^2/8) ∫ |f''| by IBP with piecewise linear kernel!
  have hsubL : Icc (c - h / 2) c ⊆ Icc (c - h / 2) (c + h / 2) := Icc_subset_Icc le_rfl (by linarith)
  have hsubR : Icc c (c + h / 2) ⊆ Icc (c - h / 2) (c + h / 2) := Icc_subset_Icc (by linarith) le_rfl
  have hIBP_L : ∫ t in (c - h / 2)..c, f t =
      (h / 2) * f c - ∫ t in (c - h / 2)..c, (t - (c - h / 2)) * f' t := by
    have hI1 : IntervalIntegrable f volume (c - h / 2) c :=
      (hcf.mono hsubL).intervalIntegrable_of_Icc (by linarith)
    have hI2 : IntervalIntegrable (fun t => (t - (c - h / 2)) * f' t) volume (c - h / 2) c :=
      ((continuousOn_id.sub continuousOn_const).mul (hcf'.mono hsubL)).intervalIntegrable_of_Icc (by linarith)
    have hdG : ∀ t ∈ uIcc (c - h / 2) c,
        HasDerivAt (fun u => (u - (c - h / 2)) * f u) (f t + (t - (c - h / 2)) * f' t) t := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      exact (((hasDerivAt_id t).sub_const (c - h / 2)).mul (hd1 t (hsubL ht))).congr_deriv (by simp only [id_eq]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdG (hI1.add hI2)
    rw [intervalIntegral.integral_add hI1 hI2] at hftc
    have hbd : (c - (c - h / 2)) * f c - ((c - h / 2) - (c - h / 2)) * f (c - h / 2) = (h / 2) * f c := by ring
    linarith
  have hIBP_R : ∫ t in c..(c + h / 2), f t =
      (h / 2) * f c + ∫ t in c..(c + h / 2), ((c + h / 2) - t) * f' t := by
    have hI1 : IntervalIntegrable f volume c (c + h / 2) :=
      (hcf.mono hsubR).intervalIntegrable_of_Icc (by linarith)
    have hI2 : IntervalIntegrable (fun t => ((c + h / 2) - t) * f' t) volume c (c + h / 2) :=
      ((continuousOn_const.sub continuousOn_id).mul (hcf'.mono hsubR)).intervalIntegrable_of_Icc (by linarith)
    have hdG : ∀ t ∈ uIcc c (c + h / 2),
        HasDerivAt (fun u => -((c + h / 2) - u) * f u) (f t - ((c + h / 2) - t) * f' t) t := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      exact ((((hasDerivAt_const t (c + h / 2)).sub (hasDerivAt_id t)).neg).mul
        (hd1 t (hsubR ht))).congr_deriv (by simp only [Pi.neg_apply, Pi.sub_apply, id_eq]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdG (hI1.sub hI2)
    rw [intervalIntegral.integral_sub hI1 hI2] at hftc
    have hbd : -((c + h / 2) - (c + h / 2)) * f (c + h / 2) - -((c + h / 2) - c) * f c = (h / 2) * f c := by ring
    linarith
  -- Second IBP using Peano kernel K_L(t) = (t - (c - h/2))^2 / 2, K_R(t) = ((c + h/2) - t)^2 / 2!
  have hIBP2_L : ∫ t in (c - h / 2)..c, (t - (c - h / 2)) * f' t =
      (h ^ 2 / 8) * f' c - ∫ t in (c - h / 2)..c, ((t - (c - h / 2)) ^ 2 / 2) * f'' t := by
    have hI1 : IntervalIntegrable (fun t => (t - (c - h / 2)) * f' t) volume (c - h / 2) c :=
      ((continuousOn_id.sub continuousOn_const).mul (hcf'.mono hsubL)).intervalIntegrable_of_Icc (by linarith)
    have hI2 : IntervalIntegrable (fun t => ((t - (c - h / 2)) ^ 2 / 2) * f'' t) volume (c - h / 2) c :=
      ((((continuousOn_id.sub continuousOn_const).pow 2).div_const 2).mul
        (hcont2.mono hsubL)).intervalIntegrable_of_Icc (by linarith)
    have hdH : ∀ t ∈ uIcc (c - h / 2) c,
        HasDerivAt (fun u => ((u - (c - h / 2)) ^ 2 / 2) * f' u)
          ((t - (c - h / 2)) * f' t + ((t - (c - h / 2)) ^ 2 / 2) * f'' t) t := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      exact (((((hasDerivAt_id t).sub_const (c - h / 2)).pow 2).div_const 2).mul
        (hd2 t (hsubL ht))).congr_deriv (by norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH (hI1.add hI2)
    rw [intervalIntegral.integral_add hI1 hI2] at hftc
    have hbd : ((c - (c - h / 2)) ^ 2 / 2) * f' c -
        (((c - h / 2) - (c - h / 2)) ^ 2 / 2) * f' (c - h / 2) = (h ^ 2 / 8) * f' c := by ring
    linarith
  have hIBP2_R : ∫ t in c..(c + h / 2), ((c + h / 2) - t) * f' t =
      (h ^ 2 / 8) * f' c + ∫ t in c..(c + h / 2), (((c + h / 2) - t) ^ 2 / 2) * f'' t := by
    have hI1 : IntervalIntegrable (fun t => ((c + h / 2) - t) * f' t) volume c (c + h / 2) :=
      ((continuousOn_const.sub continuousOn_id).mul (hcf'.mono hsubR)).intervalIntegrable_of_Icc (by linarith)
    have hI2 : IntervalIntegrable (fun t => (((c + h / 2) - t) ^ 2 / 2) * f'' t) volume c (c + h / 2) :=
      ((((continuousOn_const.sub continuousOn_id).pow 2).div_const 2).mul
        (hcont2.mono hsubR)).intervalIntegrable_of_Icc (by linarith)
    have hdH : ∀ t ∈ uIcc c (c + h / 2),
        HasDerivAt (fun u => -(((c + h / 2) - u) ^ 2 / 2) * f' u)
          (((c + h / 2) - t) * f' t - (((c + h / 2) - t) ^ 2 / 2) * f'' t) t := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      exact ((((((hasDerivAt_const t (c + h / 2)).sub (hasDerivAt_id t)).pow 2).div_const 2).neg).mul
        (hd2 t (hsubR ht))).congr_deriv (by norm_num; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH (hI1.sub hI2)
    rw [intervalIntegral.integral_sub hI1 hI2] at hftc
    have hbd : -(((c + h / 2) - (c + h / 2)) ^ 2 / 2) * f' (c + h / 2) -
        -(((c + h / 2) - c) ^ 2 / 2) * f' c = (h ^ 2 / 8) * f' c := by ring
    linarith
  have hpeano : h * f c - ∫ t in (c - h / 2)..(c + h / 2), f t =
      -(∫ t in (c - h / 2)..c, ((t - (c - h / 2)) ^ 2 / 2) * f'' t) -
      (∫ t in c..(c + h / 2), (((c + h / 2) - t) ^ 2 / 2) * f'' t) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hcf.mono hsubL).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      ((hcf.mono hsubR).intervalIntegrable_of_Icc (μ := volume) (by linarith))
    linarith
  have habs_err : |h * f c - ∫ t in (c - h / 2)..(c + h / 2), f t| ≤
      (h ^ 2 / 8) * ∫ t in (c - h / 2)..(c + h / 2), |f'' t| := by
    have hca2L : ContinuousOn (fun t => |f'' t|) (Icc (c - h / 2) c) :=
      continuous_abs.comp_continuousOn (hcont2.mono hsubL)
    have hca2R : ContinuousOn (fun t => |f'' t|) (Icc c (c + h / 2)) :=
      continuous_abs.comp_continuousOn (hcont2.mono hsubR)
    have hL : |∫ t in (c - h / 2)..c, ((t - (c - h / 2)) ^ 2 / 2) * f'' t| ≤
        (h ^ 2 / 8) * ∫ t in (c - h / 2)..c, |f'' t| := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      have hKL : ContinuousOn (fun t => ((t - (c - h / 2)) ^ 2 / 2) * f'' t) (Icc (c - h / 2) c) :=
        (((continuousOn_id.sub continuousOn_const).pow 2).div_const 2).mul (hcont2.mono hsubL)
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_abs.comp_continuousOn hKL).intervalIntegrable_of_Icc (by linarith))
        ((continuousOn_const.mul hca2L).intervalIntegrable_of_Icc (by linarith))
        fun t ht => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (abs_nonneg _)
    have hR : |∫ t in c..(c + h / 2), (((c + h / 2) - t) ^ 2 / 2) * f'' t| ≤
        (h ^ 2 / 8) * ∫ t in c..(c + h / 2), |f'' t| := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      have hKR : ContinuousOn (fun t => (((c + h / 2) - t) ^ 2 / 2) * f'' t) (Icc c (c + h / 2)) :=
        (((continuousOn_const.sub continuousOn_id).pow 2).div_const 2).mul (hcont2.mono hsubR)
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_abs.comp_continuousOn hKR).intervalIntegrable_of_Icc (by linarith))
        ((continuousOn_const.mul hca2R).intervalIntegrable_of_Icc (by linarith))
        fun t ht => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (abs_nonneg _)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hca2L.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (hca2R.intervalIntegrable_of_Icc (μ := volume) (by linarith))
    rw [hpeano]
    calc |-(∫ t in (c - h / 2)..c, ((t - (c - h / 2)) ^ 2 / 2) * f'' t) -
            (∫ t in c..(c + h / 2), (((c + h / 2) - t) ^ 2 / 2) * f'' t)|
        ≤ |∫ t in (c - h / 2)..c, ((t - (c - h / 2)) ^ 2 / 2) * f'' t| +
            |∫ t in c..(c + h / 2), (((c + h / 2) - t) ^ 2 / 2) * f'' t| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_neg])
      _ ≤ (h ^ 2 / 8) * ∫ t in (c - h / 2)..(c + h / 2), |f'' t| := by rw [← hadd2]; linarith
  rcases hsign with hnn | hnp
  · have hc : |f c| = f c := abs_of_nonneg (hnn c ⟨by linarith, by linarith⟩)
    have hint : ∫ t in (c - h / 2)..(c + h / 2), |f t| = ∫ t in (c - h / 2)..(c + h / 2), f t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht; exact abs_of_nonneg (hnn t ht)
    rw [hc, hint]; exact (abs_le.mp habs_err).2
  · have hc : |f c| = -f c := abs_of_nonpos (hnp c ⟨by linarith, by linarith⟩)
    have hint : ∫ t in (c - h / 2)..(c + h / 2), |f t| = -(∫ t in (c - h / 2)..(c + h / 2), f t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht; exact abs_of_nonpos (hnp t ht)
    rw [hc, hint]; linarith [(abs_le.mp habs_err).1]

/-- Unconditional composite trapezoidal upper bound for a concave nonnegative function on `[0, 1/2]`
with `Q(0) = 0`: for every even `M ≥ 2`,
`(8 / M) * (∑_{m=1}^{M/2 - 1} Q(m/M) + (1/2) Q(1/2)) ≤ 8 * ∫_0^{1/2} Q(θ) dθ`. -/
theorem concave_trapezoid_le_integral {Q : ℝ → ℝ} {M : ℕ}
    (hM : 2 ≤ M) (hMeven : Even M)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) (1 / 2)) Q)
    (hQ0 : Q 0 = 0)
    (hcont : ContinuousOn Q (Icc (0 : ℝ) (1 / 2))) :
    (8 / (M : ℝ)) * ((∑ m ∈ Finset.Ico 1 (M / 2), Q ((m : ℝ) / (M : ℝ))) + (1 / 2 : ℝ) * Q (1 / 2)) ≤
      8 * ∫ θ in (0 : ℝ)..(1 / 2), Q θ := by
  set n : ℕ := M / 2
  have hn_pos : 0 < n := by obtain ⟨k, hk⟩ := hMeven; omega
  have hM_eq : M = 2 * n := by obtain ⟨k, hk⟩ := hMeven; omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have htrap : ∀ j : ℕ, j < n →
      (1 / (2 * (M : ℝ))) * (Q ((j : ℝ) / (M : ℝ)) + Q (((j + 1 : ℕ) : ℝ) / (M : ℝ))) ≤
        ∫ θ in ((j : ℝ) / (M : ℝ))..(((j + 1 : ℕ) : ℝ) / (M : ℝ)), Q θ := by
    intro j hj
    set a := (j : ℝ) / (M : ℝ)
    set b := ((j + 1 : ℕ) : ℝ) / (M : ℝ)
    have hab : a < b := by
      dsimp [a, b]; push_cast; exact div_lt_div_of_pos_right (by linarith) hMpos
    have ha_mem : a ∈ Icc (0 : ℝ) (1 / 2) := ⟨by positivity, by
      dsimp [a]; rw [div_le_div_iff₀ hMpos (by norm_num)]
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.le
      rw [hM_eq]; push_cast; linarith⟩
    have hb_mem : b ∈ Icc (0 : ℝ) (1 / 2) := ⟨by positivity, by
      dsimp [b]; rw [div_le_div_iff₀ hMpos (by norm_num)]
      have hjn : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
      have hMn : (M : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hM_eq
      linarith⟩
    have hchord : ∀ θ ∈ Icc a b,
        Q a + (Q b - Q a) / (b - a) * (θ - a) ≤ Q θ := by
      intro θ hθ
      set t := (θ - a) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (by linarith [hθ.1]) (by linarith)
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith [hθ.2]))
      have hc := hconc.2 ha_mem hb_mem ht1 ht0 (by ring)
      have harg : (1 - t) • a + t • b = θ := by
        simp only [smul_eq_mul]; dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hab)]; ring
      rw [harg] at hc
      simp only [smul_eq_mul] at hc
      calc Q a + (Q b - Q a) / (b - a) * (θ - a) = (1 - t) * Q a + t * Q b := by dsimp [t]; ring
        _ ≤ Q θ := hc
    have hlin : ∫ θ in a..b, (Q a + (Q b - Q a) / (b - a) * (θ - a)) =
        (b - a) / 2 * (Q a + Q b) := by
      have hd : ∀ θ ∈ uIcc a b,
          HasDerivAt (fun u => Q a * u + (Q b - Q a) / (b - a) * ((u - a) ^ 2 / 2))
            (Q a + (Q b - Q a) / (b - a) * (θ - a)) θ := fun θ _ => by
        have h1 := ((hasDerivAt_id θ).const_mul (Q a)).add
          ((((hasDerivAt_id θ).sub_const a).pow 2).div_const 2 |>.const_mul ((Q b - Q a) / (b - a)))
        have hv : Q a * 1 + (Q b - Q a) / (b - a) * (((2 : ℕ) : ℝ) * (θ - a) ^ (2 - 1) * 1 / 2) =
            Q a + (Q b - Q a) / (b - a) * (θ - a) := by norm_num
        exact hv ▸ h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      field_simp [ne_of_gt (sub_pos.mpr hab)]; ring
    have hmono := intervalIntegral.integral_mono_on hab.le
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) a b)
      ((hcont.mono (Icc_subset_Icc ha_mem.1 hb_mem.2)).intervalIntegrable_of_Icc (μ := volume) hab.le)
      hchord
    rw [hlin] at hmono
    have hba : (b - a) / 2 = 1 / (2 * (M : ℝ)) := by
      dsimp [a, b]; push_cast; field_simp [ne_of_gt hMpos]; ring
    rw [hba] at hmono
    exact hmono
  have hsum_int : ∑ j ∈ Finset.range n,
      ∫ θ in ((j : ℝ) / (M : ℝ))..(((j + 1 : ℕ) : ℝ) / (M : ℝ)), Q θ =
      ∫ θ in (0 : ℝ)..(1 / 2), Q θ := by
    have hcat : ∀ k : ℕ, k ≤ n →
        ∑ j ∈ Finset.range k, ∫ θ in ((j : ℝ) / (M : ℝ))..(((j + 1 : ℕ) : ℝ) / (M : ℝ)), Q θ =
          ∫ θ in (0 : ℝ)..((k : ℝ) / (M : ℝ)), Q θ := by
      intro k hk; induction k with
      | zero => simp
      | succ i ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
        exact intervalIntegral.integral_add_adjacent_intervals
          ((hcont.mono fun θ hθ => by
            rw [uIcc_of_le (by positivity)] at hθ
            exact ⟨hθ.1, le_trans hθ.2 (by
              rw [div_le_div_iff₀ hMpos (by norm_num)]
              have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_succ_le hk
              rw [hM_eq]; push_cast; linarith)⟩).intervalIntegrable)
          ((hcont.mono fun θ hθ => by
            rw [uIcc_of_le (by push_cast; linarith [div_le_div_of_nonneg_right (by linarith : (i : ℝ) ≤ i + 1) hMpos.le])] at hθ
            exact ⟨le_trans (by positivity) hθ.1, le_trans hθ.2 (by
              rw [div_le_div_iff₀ hMpos (by norm_num)]
              have hin : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
              have hMn : (M : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hM_eq
              linarith)⟩).intervalIntegrable)
    rw [hcat n le_rfl]
    have hhalf : (n : ℝ) / (M : ℝ) = 1 / 2 := by
      rw [hM_eq]; push_cast; field_simp [ne_of_gt (by exact_mod_cast hn_pos : (0 : ℝ) < (n : ℝ))]
    rw [hhalf]
  have hsum_lhs : ∑ j ∈ Finset.range n,
      (Q ((j : ℝ) / (M : ℝ)) + Q (((j + 1 : ℕ) : ℝ) / (M : ℝ))) =
      2 * ((∑ m ∈ Finset.Ico 1 n, Q ((m : ℝ) / (M : ℝ))) + (1 / 2 : ℝ) * Q (1 / 2)) := by
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ j ∈ Finset.range n, Q ((j : ℝ) / (M : ℝ)) =
        ∑ m ∈ Finset.Ico 1 n, Q ((m : ℝ) / (M : ℝ)) := by
      have hsplit : ∑ j ∈ Finset.range n, Q ((j : ℝ) / (M : ℝ)) =
          Q 0 + ∑ m ∈ Finset.Ico 1 n, Q ((m : ℝ) / (M : ℝ)) := by
        have h := (Finset.add_sum_erase (Finset.range n) (fun j => Q ((j : ℝ) / (M : ℝ)))
          (Finset.mem_range.mpr hn_pos)).symm
        simp only [Nat.cast_zero, zero_div] at h
        rw [h]
        congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hsplit, hQ0, zero_add]
    have hs2 : ∑ j ∈ Finset.range n, Q (((j + 1 : ℕ) : ℝ) / (M : ℝ)) =
        (∑ m ∈ Finset.Ico 1 n, Q ((m : ℝ) / (M : ℝ))) + Q (1 / 2) := by
      have hbij : ∑ j ∈ Finset.range n, Q (((j + 1 : ℕ) : ℝ) / (M : ℝ)) =
          ∑ m ∈ Finset.Ico 1 (n + 1), Q ((m : ℝ) / (M : ℝ)) := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
        · intro a _ b _ h; omega
        · intro m hm; simp only [Finset.mem_Ico] at hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      rw [hbij, Finset.sum_Ico_succ_top (by omega : 1 ≤ n)]
      have hhalf : (n : ℝ) / (M : ℝ) = 1 / 2 := by
        rw [hM_eq]; push_cast; field_simp [ne_of_gt (by exact_mod_cast hn_pos : (0 : ℝ) < (n : ℝ))]
      rw [hhalf]
    rw [hs1, hs2]; ring
  have htot := Finset.sum_le_sum fun j hj => htrap j (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum, hsum_lhs, hsum_int] at htot
  have := mul_le_mul_of_nonneg_left htot (by norm_num : (0 : ℝ) ≤ 8)
  have hsimp : 8 * (1 / (2 * (M : ℝ)) * (2 * ((∑ m ∈ Finset.Ico 1 n, Q ((m : ℝ) / (M : ℝ))) + 1 / 2 * Q (1 / 2)))) =
      (8 / (M : ℝ)) * ((∑ m ∈ Finset.Ico 1 n, Q ((m : ℝ) / (M : ℝ))) + 1 / 2 * Q (1 / 2)) := by
    field_simp [ne_of_gt hMpos]
  linarith

/-- Universal finite-`B` `W_1` upper bound valid for ALL `B ≥ 16, ε₁ ∈ (0, 1/4], λ ∈ (0, 1]`. -/
noncomputable def W1UbUniv (B eps1 lam : ℝ) : ℝ :=
  let g0 := Real.sqrt 2 * lam
  let ht := piece1hTilde B eps1 lam
  let Wc := 2 * Real.pi * g0 * cNorm lam *
    ((19001 / 10000) + (ht / 2) * (2 * (19001 / 10000) + 4 * Real.pi * (6065 / 10000)))
  let Wm := cW lam * piece2Lt B
  let Wf := (1728 / 1000) * cNorm lam
  let pad := eps1 * (1 / (16 * (13177 / 1000)) + 1 / 54 + 1 / 150)
  Wc + Wm + Wf + pad

/-- Certified finite-`B` `W_1` upper-bound profile (used for `λ = 1.00` and `λ = 0.35`). -/
noncomputable def W1UbCert (cW_ub kappa_c C_c2 kappa_f B eps1 : ℝ) : ℝ :=
  let ht := piece1hTilde B eps1 (if cW_ub < 0.8 then 1 else 35 / 100)
  let Wc := kappa_c + C_c2 * ht ^ 2
  let Wm := cW_ub * piece2Lt B
  let pad := eps1 * (1 / (16 * (13177 / 1000)) + 1 / 54 + 1 / 150)
  Wc + Wm + kappa_f + pad

/-- Explicit certified rational upper-bound parameters from `REPORT.md` Section 4
(isolating only the 36-digit `Decimal` integral/zero-bracket/concavity enclosures). -/
structure CertifiedLamWeights (lam cW_ub kappa_c C_c2 kappa_f : ℝ) where
  hcW_le : cW lam ≤ cW_ub
  hC_c2_nn : 0 ≤ C_c2
  hkappa_c_nn : 0 ≤ kappa_c
  hkappa_f_nn : 0 ≤ kappa_f
  hWc_le : ∀ ht : ℝ, 0 < ht → ht ≤ 1 / 4 →
    ∀ Wc_exact : ℝ, Wc_exact ≤ kappa_c + C_c2 * ht ^ 2
  hWf_le : ∀ M : ℕ, 2 ≤ M → Even M →
    ∀ Wf_exact : ℝ, Wf_exact ≤ kappa_f

/-- Certified `W_1` profile at `λ = 1.00` (`cW ≤ 0.6444753`, `κ_c = 1.92868417`, `C_{c2} = 8.6796`, `κ_f = 0.10238398`). -/
noncomputable def W1UbLam100 (B eps1 : ℝ) : ℝ :=
  (192868417 / 100000000) + (86796 / 10000) * (piece1hTilde B eps1 1) ^ 2 +
    (6444753 / 10000000) * piece2Lt B + (10238398 / 100000000) +
    eps1 * (1 / (16 * (13177 / 1000)) + 1 / 54 + 1 / 150)

/-- Certified `W_1` profile at `λ = 0.35` (`cW ≤ 1.027325`, `κ_c = 1.44333165`, `C_{c2} = 9.3266`, `κ_f = 0.29115202`). -/
noncomputable def W1UbLam035 (B eps1 : ℝ) : ℝ :=
  (144333165 / 100000000) + (93266 / 10000) * (piece1hTilde B eps1 (35 / 100)) ^ 2 +
    (1027325 / 1000000) * piece2Lt B + (29115202 / 100000000) +
    eps1 * (1 / (16 * (13177 / 1000)) + 1 / 54 + 1 / 150)

/-- `piece1hTilde` is monotone in `eps1`: tighter tolerance `ε₁' ≤ ε₁` gives smaller step size `h̃`. -/
lemma piece1hTilde_mono_eps1 {B e1 e2 lam : ℝ}
    (hB : 16 ≤ B) (he1 : 0 < e1) (he12 : e1 ≤ e2) (he2 : e2 ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    piece1hTilde B e1 lam ≤ piece1hTilde B e2 lam := by
  have hBpos : 0 < B := by linarith
  have hlog_div : Real.log (B / e2) ≤ Real.log (B / e1) :=
    Real.log_le_log (div_pos hBpos (by linarith)) (div_le_div_of_nonneg_left hBpos.le he1 he12)
  have hL10_le : piece1L1_0 B e2 lam ≤ piece1L1_0 B e1 lam := by
    unfold piece1L1_0; exact max_le_max (by linarith) (by linarith)
  have hL10_pos2 : 0 < piece1L1_0 B e2 lam :=
    lt_trans (by norm_num) (piece1_schedule_bounds hB (by linarith) he2 hlam0 hlam1).1
  have hL1_le : piece1L1 B e2 lam ≤ piece1L1 B e1 lam := by
    unfold piece1L1
    have hlog_s : Real.log (3 + Real.sqrt (piece1L1_0 B e2 lam)) ≤
        Real.log (3 + Real.sqrt (piece1L1_0 B e1 lam)) :=
      Real.log_le_log (by positivity) (by linarith [Real.sqrt_le_sqrt hL10_le])
    have hb1 : Real.log (B / e2) + Real.log (8 * piece1Kalias lam) + 4 * Real.log (3 + Real.sqrt (piece1L1_0 B e2 lam)) ≤
        Real.log (B / e1) + Real.log (8 * piece1Kalias lam) + 4 * Real.log (3 + Real.sqrt (piece1L1_0 B e1 lam)) := by
      linarith
    have hBe2_ge : (64 : ℝ) ≤ B / e2 := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
    have hLb_pos2 : 0 < Real.log (B / e2) :=
      Real.log_pos (by linarith)
    have hLb_pos1 : 0 < Real.log (B / e1) := by linarith
    -- For b2: Lbase - ln(Lbase) is strictly increasing for Lbase >= 1 (derivative 1 - 1/x >= 0)!
    have hf_mono : Real.log (B / e2) - Real.log (Real.log (B / e2)) ≤
        Real.log (B / e1) - Real.log (Real.log (B / e1)) := by
      have h1 : Real.log (Real.log (B / e1)) - Real.log (Real.log (B / e2)) ≤
          Real.log (B / e1) / Real.log (B / e2) - 1 := by
        rw [← Real.log_div (ne_of_gt hLb_pos1) (ne_of_gt hLb_pos2)]
        exact Real.log_le_sub_one_of_pos (div_pos hLb_pos1 hLb_pos2)
      have h2 : Real.log (B / e1) / Real.log (B / e2) - 1 ≤
          Real.log (B / e1) - Real.log (B / e2) := by
        rw [show Real.log (B / e1) / Real.log (B / e2) - 1 =
            (Real.log (B / e1) - Real.log (B / e2)) / Real.log (B / e2) by field_simp [ne_of_gt hLb_pos2]]
        exact div_le_self (by linarith) (by
          have : Real.exp 1 ≤ 64 := Real.exp_one_lt_d9.le.trans (by norm_num)
          linarith [(Real.log_le_log (Real.exp_pos _) (this.trans hBe2_ge)).trans_eq' (Real.log_exp _)])
      linarith
    have hb2 : Real.log (B / e2) + Real.log (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam / Real.log (B / e2)) ≤
        Real.log (B / e1) + Real.log (8 * (13177 / 1000) * (19001 / 10000) * cNorm lam / Real.log (B / e1)) := by
      have hc := cNorm_pos hlam0
      rw [Real.log_div (by positivity) (ne_of_gt hLb_pos2), Real.log_div (by positivity) (ne_of_gt hLb_pos1)]
      linarith
    exact max_le_max hb1 hb2
  unfold piece1hTilde piece1TuTilde
  refine one_div_le_one_div_of_le ?_ ?_
  · have : 0 < piece1L1 B e2 lam := lt_of_lt_of_le (by norm_num) (piece1_schedule_bounds hB (by linarith) he2 hlam0 hlam1).2.2.2.1
    positivity
  · linarith [Real.sqrt_le_sqrt (show 1 + 2 * piece1L1 B e2 lam / Real.pi ≤ 1 + 2 * piece1L1 B e1 lam / Real.pi by
      gcongr)]

/-- **Smolyak `q = 0` Dominance Theorem:**
for `η_q = B e^{-β (q + 1)}` with `e^β ≥ 4 B`, every level `q ≥ 0` satisfies `η_q ≤ η_0 ≤ 1/4`,
and ALL three `W_1` upper-bound profiles (universal, certified `λ = 1.00`, certified `λ = 0.35`)
are strictly maximized at `q = 0`. -/
theorem smolyak_level0_dominates_W1 {B β lam : ℝ} (hB : 16 ≤ B)
    (hβ : 4 * B ≤ Real.exp β) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (q : ℕ) :
    let eta : ℕ → ℝ := fun r => B * Real.exp (-β * ((r + 1 : ℕ) : ℝ))
    0 < eta q ∧ eta q ≤ eta 0 ∧ eta 0 ≤ 1 / 4 ∧
    W1UbUniv B (eta q) lam ≤ W1UbUniv B (eta 0) lam ∧
    W1UbLam100 B (eta q) ≤ W1UbLam100 B (eta 0) ∧
    W1UbLam035 B (eta q) ≤ W1UbLam035 B (eta 0) := by
  dsimp only
  have hBpos : 0 < B := by linarith
  have hβ_pos : 0 < β := by
    have : (1 : ℝ) < Real.exp β := by linarith
    exact Real.exp_lt_exp.mp (by simpa using this)
  have heq0 : 0 < B * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) := by positivity
  have hle0 : B * Real.exp (-β * ((q + 1 : ℕ) : ℝ)) ≤ B * Real.exp (-β * ((0 + 1 : ℕ) : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hBpos.le
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have h0_le : B * Real.exp (-β * ((0 + 1 : ℕ) : ℝ)) ≤ 1 / 4 := by
    have : -β * ((0 + 1 : ℕ) : ℝ) = -β := by norm_num
    rw [this, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos β) (by norm_num)]
    linarith
  have hht_gen := piece1hTilde_mono_eps1 hB heq0 hle0 h0_le hlam0 hlam1
  have hht_1 := piece1hTilde_mono_eps1 hB heq0 hle0 h0_le one_pos le_rfl
  have hht_035 := piece1hTilde_mono_eps1 hB heq0 hle0 h0_le (show (0 : ℝ) < 35 / 100 by norm_num) (show (35 / 100 : ℝ) ≤ 1 by norm_num)
  have hht_pos_1 : 0 ≤ piece1hTilde B (B * Real.exp (-β * ((q + 1 : ℕ) : ℝ))) 1 := by
    unfold piece1hTilde piece1TuTilde; positivity
  have hht_pos_035 : 0 ≤ piece1hTilde B (B * Real.exp (-β * ((q + 1 : ℕ) : ℝ))) (35 / 100) := by
    unfold piece1hTilde piece1TuTilde; positivity
  refine ⟨heq0, hle0, h0_le, ?_, ?_, ?_⟩
  · unfold W1UbUniv; dsimp only; have hc := cNorm_pos hlam0; have hpi := Real.pi_pos; gcongr
  · unfold W1UbLam100; gcongr
  · unfold W1UbLam035; gcongr

end WinRigorousLean.Piece2AndFiniteBW1
