import Mathlib

/-!
# Direct Box ENV18 Bridge

Minimal abstract real-exponential environment, unconditional 7-digit rational
enclosures for `Real.pi` and `Real.log 2`, the continuous Gaussian Mills-ratio
tail bound, the `L¹` Gaussian normalization, and Fourier-tail prefactor
enclosure transfer.
-/

namespace DbSp2sBridges.DirectBoxEnv18Bridge

open MeasureTheory Filter Set Topology

/-- Unconditional seven-digit rational enclosure of `Real.pi`. -/
theorem pi_enclosure_7digit :
    (31415926 : ℝ) / 10000000 < Real.pi ∧
      Real.pi < (31415927 : ℝ) / 10000000 := by
  constructor
  · have h : (31415926 : ℝ) / 10000000 < (3.14159265358979323846 : ℝ) := by norm_num
    exact lt_trans h Real.pi_gt_d20
  · have h : (3.14159265358979323847 : ℝ) < (31415927 : ℝ) / 10000000 := by norm_num
    exact lt_trans Real.pi_lt_d20 h

/-- Unconditional seven-digit rational enclosure of `Real.log 2`. -/
theorem log2_enclosure_7digit :
    (6931471 : ℝ) / 10000000 < Real.log 2 ∧
      Real.log 2 < (6931472 : ℝ) / 10000000 := by
  constructor
  · have h : (6931471 : ℝ) / 10000000 < (0.6931471803 : ℝ) := by norm_num
    exact lt_trans h Real.log_two_gt_d9
  · have h : (0.6931471808 : ℝ) < (6931472 : ℝ) / 10000000 := by norm_num
    exact lt_trans Real.log_two_lt_d9 h

/-- Minimal abstract real-exponential environment with rational enclosures. -/
structure RealExp where
  carrier : Type
  expFn : carrier → carrier
  piVal : carrier
  log2Val : carrier
  ofRat : ℚ → carrier
  ltCarrier : carrier → carrier → Prop
  lt_transitive : ∀ {a b c : carrier}, ltCarrier a b → ltCarrier b c → ltCarrier a c
  piLowerQ : ℚ
  piUpperQ : ℚ
  log2LowerQ : ℚ
  log2UpperQ : ℚ
  piLower_lt : ltCarrier (ofRat piLowerQ) piVal
  pi_lt_upper : ltCarrier piVal (ofRat piUpperQ)
  log2Lower_lt : ltCarrier (ofRat log2LowerQ) log2Val
  log2_lt_upper : ltCarrier log2Val (ofRat log2UpperQ)

/-- Unconditional instantiation on `(ℝ, Real.exp, Real.pi, Real.log 2)`. -/
noncomputable def realExpInstance : RealExp where
  carrier := ℝ
  expFn := Real.exp
  piVal := Real.pi
  log2Val := Real.log 2
  ofRat := fun q : ℚ => (q : ℝ)
  ltCarrier := fun x y : ℝ => x < y
  lt_transitive := fun h1 h2 => lt_trans h1 h2
  piLowerQ := 31415926 / 10000000
  piUpperQ := 31415927 / 10000000
  log2LowerQ := 6931471 / 10000000
  log2UpperQ := 6931472 / 10000000
  piLower_lt := by
    have hcast : ((31415926 / 10000000 : ℚ) : ℝ) = (31415926 : ℝ) / 10000000 := by norm_num
    change ((31415926 / 10000000 : ℚ) : ℝ) < Real.pi
    rw [hcast]
    exact pi_enclosure_7digit.1
  pi_lt_upper := by
    have hcast : ((31415927 / 10000000 : ℚ) : ℝ) = (31415927 : ℝ) / 10000000 := by norm_num
    change Real.pi < ((31415927 / 10000000 : ℚ) : ℝ)
    rw [hcast]
    exact pi_enclosure_7digit.2
  log2Lower_lt := by
    have hcast : ((6931471 / 10000000 : ℚ) : ℝ) = (6931471 : ℝ) / 10000000 := by norm_num
    change ((6931471 / 10000000 : ℚ) : ℝ) < Real.log 2
    rw [hcast]
    exact log2_enclosure_7digit.1
  log2_lt_upper := by
    have hcast : ((6931472 / 10000000 : ℚ) : ℝ) = (6931472 : ℝ) / 10000000 := by norm_num
    change Real.log 2 < ((6931472 / 10000000 : ℚ) : ℝ)
    rw [hcast]
    exact log2_enclosure_7digit.2

/-- Rational-enclosure transfer for `π`. -/
theorem RealExp.pi_enclosure_transfer (e : RealExp) {l u : ℚ}
    (hl : e.ltCarrier (e.ofRat l) (e.ofRat e.piLowerQ) ∨ e.ofRat l = e.ofRat e.piLowerQ)
    (hu : e.ltCarrier (e.ofRat e.piUpperQ) (e.ofRat u) ∨ e.ofRat e.piUpperQ = e.ofRat u) :
    e.ltCarrier (e.ofRat l) e.piVal ∧ e.ltCarrier e.piVal (e.ofRat u) := by
  constructor
  · rcases hl with hl | hEq
    · exact e.lt_transitive hl e.piLower_lt
    · rw [hEq]; exact e.piLower_lt
  · rcases hu with hu | hEq
    · exact e.lt_transitive e.pi_lt_upper hu
    · rw [← hEq]; exact e.pi_lt_upper

/-- Rational-enclosure transfer for `log 2`. -/
theorem RealExp.log2_enclosure_transfer (e : RealExp) {l u : ℚ}
    (hl : e.ltCarrier (e.ofRat l) (e.ofRat e.log2LowerQ) ∨ e.ofRat l = e.ofRat e.log2LowerQ)
    (hu : e.ltCarrier (e.ofRat e.log2UpperQ) (e.ofRat u) ∨ e.ofRat e.log2UpperQ = e.ofRat u) :
    e.ltCarrier (e.ofRat l) e.log2Val ∧ e.ltCarrier e.log2Val (e.ofRat u) := by
  constructor
  · rcases hl with hl | hEq
    · exact e.lt_transitive hl e.log2Lower_lt
    · rw [hEq]; exact e.log2Lower_lt
  · rcases hu with hu | hEq
    · exact e.lt_transitive e.log2_lt_upper hu
    · rw [← hEq]; exact e.log2_lt_upper

/-- The Fourier-tail prefactor `exp(-p t²) / (2 p t)` is strictly antitone in `p > 0`. -/
theorem fourierTailPrefactor_antitone {t p q : ℝ} (ht : 0 < t)
    (hp : 0 < p) (hpq : p < q) :
    Real.exp (-q * t ^ 2) / (2 * q * t) <
      Real.exp (-p * t ^ 2) / (2 * p * t) := by
  have hq : 0 < q := lt_trans hp hpq
  have hnum : Real.exp (-q * t ^ 2) < Real.exp (-p * t ^ 2) := by
    apply Real.exp_lt_exp.mpr
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero (ne_of_gt ht)
    nlinarith
  have hdenq : 0 < 2 * q * t := by positivity
  have hdenp : 0 < 2 * p * t := by positivity
  have hden_lt : 2 * p * t < 2 * q * t := by nlinarith
  have h1 : Real.exp (-q * t ^ 2) / (2 * q * t) <
      Real.exp (-p * t ^ 2) / (2 * q * t) := by
    exact (div_lt_div_iff₀ hdenq hdenq).mpr (mul_lt_mul_of_pos_right hnum hdenq)
  have h2 : Real.exp (-p * t ^ 2) / (2 * q * t) <
      Real.exp (-p * t ^ 2) / (2 * p * t) := by
    exact (div_lt_div_iff₀ hdenq hdenp).mpr
      (mul_lt_mul_of_pos_left hden_lt (Real.exp_pos (-p * t ^ 2)))
  exact lt_trans h1 h2

/-- Fourier-tail prefactor enclosure transfer from the seven-digit rational
enclosure of `π`. -/
theorem realExp_pi_prefactor_enclosure {t : ℝ} (ht : 0 < t) :
    Real.exp (-(31415927 / 10000000 : ℝ) * t ^ 2) /
        (2 * (31415927 / 10000000 : ℝ) * t) <
      Real.exp (-Real.pi * t ^ 2) / (2 * Real.pi * t) ∧
    Real.exp (-Real.pi * t ^ 2) / (2 * Real.pi * t) <
      Real.exp (-(31415926 / 10000000 : ℝ) * t ^ 2) /
        (2 * (31415926 / 10000000 : ℝ) * t) := by
  constructor
  · exact fourierTailPrefactor_antitone (t := t) (p := Real.pi)
      (q := (31415927 : ℝ) / 10000000) ht Real.pi_pos pi_enclosure_7digit.2
  · exact fourierTailPrefactor_antitone (t := t) (p := (31415926 : ℝ) / 10000000)
      (q := Real.pi) ht (by norm_num) pi_enclosure_7digit.1

/-- Continuous Gaussian Mills-ratio tail bound. -/
theorem gaussian_mills_ratio_tail_bound (a : ℝ) (ha : 0 < a) :
    ∫ t in Set.Ioi a, Real.exp (-Real.pi * t ^ 2) ≤
      Real.exp (-Real.pi * a ^ 2) / (2 * Real.pi * a) := by
  let g : ℝ → ℝ := fun t => -(Real.exp (-Real.pi * t ^ 2) / (2 * Real.pi * t))
  let g' : ℝ → ℝ := fun t => Real.exp (-Real.pi * t ^ 2) +
    Real.exp (-Real.pi * t ^ 2) / (2 * Real.pi * t ^ 2)
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt g (g' t) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht
    have htne : t ≠ 0 := ne_of_gt htpos
    have h2 : (2 * Real.pi * t) ≠ 0 := by positivity
    have hnum : HasDerivAt (fun s : ℝ => Real.exp (-Real.pi * s ^ 2))
        (Real.exp (-Real.pi * t ^ 2) * (-(2 * Real.pi * t))) t := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hmul : HasDerivAt (fun s : ℝ => -Real.pi * s ^ 2)
          (-Real.pi * (2 * t)) t := hpow.const_mul (-Real.pi)
      have := hmul.exp
      convert this using 1
      ring
    have hden : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hquot : HasDerivAt (fun s : ℝ => Real.exp (-Real.pi * s ^ 2) / (2 * Real.pi * s))
        ((Real.exp (-Real.pi * t ^ 2) * (-(2 * Real.pi * t)) * (2 * Real.pi * t) -
          Real.exp (-Real.pi * t ^ 2) * (2 * Real.pi)) / (2 * Real.pi * t) ^ 2) t :=
      hnum.div hden h2
    have hg : HasDerivAt g
        (-((Real.exp (-Real.pi * t ^ 2) * (-(2 * Real.pi * t)) * (2 * Real.pi * t) -
          Real.exp (-Real.pi * t ^ 2) * (2 * Real.pi)) / (2 * Real.pi * t) ^ 2)) t :=
      hquot.neg
    convert hg using 1
    simp only [g']
    field_simp [htne, ne_of_gt Real.pi_pos]
    ring
  have hnn : ∀ t ∈ Set.Ioi a, 0 ≤ g' t := by
    intro t ht
    have htpos : 0 < t := lt_trans ha ht
    simp only [g']
    positivity
  have hnum_lim : Tendsto (fun t : ℝ => Real.exp (-Real.pi * t ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => Real.pi * t ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
    simpa [Function.comp_def, neg_mul] using h
  have hden_lim : Tendsto (fun t : ℝ => 2 * Real.pi * t) atTop atTop := by
    simpa using (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 * Real.pi by positivity))
  have hquot_lim : Tendsto
      (fun t : ℝ => Real.exp (-Real.pi * t ^ 2) / (2 * Real.pi * t)) atTop (𝓝 0) :=
    Tendsto.div_atTop hnum_lim hden_lim
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using hquot_lim.neg
  have hg_int : IntegrableOn g' (Set.Ioi a) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hg_lim
  have hFTC : ∫ t in Set.Ioi a, g' t = 0 - g a :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hg_lim
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * t ^ 2)) (Set.Ioi a) :=
    (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn
  have hmono : ∫ t in Set.Ioi a, Real.exp (-Real.pi * t ^ 2) ≤
      ∫ t in Set.Ioi a, g' t := by
    refine setIntegral_mono_on hint hg_int measurableSet_Ioi ?_
    intro t ht
    have htpos : 0 < t := lt_trans ha ht
    have hpos : 0 < Real.exp (-Real.pi * t ^ 2) / (2 * Real.pi * t ^ 2) := by positivity
    simp only [g']
    linarith
  calc ∫ t in Set.Ioi a, Real.exp (-Real.pi * t ^ 2)
      ≤ ∫ t in Set.Ioi a, g' t := hmono
    _ = 0 - g a := hFTC
    _ = Real.exp (-Real.pi * a ^ 2) / (2 * Real.pi * a) := by
        simp [g]

/-- `L¹` normalization of the `π`-normalized Gaussian kernel. -/
theorem gaussian_kernel_integral_eq_one :
    ∫ t : ℝ, Real.exp (-Real.pi * t ^ 2) = 1 := by
  rw [integral_gaussian]
  simp [ne_of_gt Real.pi_pos]

/-- Scaled Gaussian `L¹` integral `∫ exp(-π a t²) dt = 1 / √a` for `a > 0`. -/
theorem gaussian_kernel_integral_scaled {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, Real.exp (-Real.pi * a * t ^ 2) = 1 / Real.sqrt a := by
  have hrew : (fun t : ℝ => Real.exp (-Real.pi * a * t ^ 2)) =
      fun t : ℝ => Real.exp (-(Real.pi * a) * t ^ 2) := by
    ext t; ring_nf
  rw [hrew, integral_gaussian]
  have hpi : Real.pi / (Real.pi * a) = 1 / a := by
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt ha]
  rw [hpi, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]

/-- Exact Fourier transform of the `π`-normalized Gaussian:
    `∫ exp(-π t² + 2π i ξ t) dt = exp(-π ξ²)`. -/
theorem gaussian_fourier_transform_pi (ξ : ℝ) :
    ∫ t : ℝ, Complex.exp (-Real.pi * (t : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) =
    Complex.exp (-Real.pi * (ξ : ℂ) ^ 2) := by
  have hrew : (fun t : ℝ => Complex.exp (-Real.pi * (t : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) =
      fun t : ℝ => Complex.exp (-Real.pi * (ξ : ℂ) ^ 2) *
        Complex.exp (-Real.pi * ((t : ℂ) + (-(ξ : ℂ)) * Complex.I) ^ 2) := by
    ext t
    rw [← Complex.exp_add]
    congr 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hI2]
    ring
  rw [hrew, MeasureTheory.integral_const_mul]
  have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I
    (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) (-ξ)
  have hsimp : (fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * ((x : ℂ) + ((-ξ : ℝ) : ℂ) * Complex.I) ^ 2)) =
      fun t : ℝ => Complex.exp (-Real.pi * ((t : ℂ) + (-(ξ : ℂ)) * Complex.I) ^ 2) := by
    ext t; simp
  rw [hsimp] at hgauss
  rw [hgauss, div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)),
    Complex.one_cpow, mul_one]

/-- Real Gaussian Poisson summation (Jacobi theta transformation). -/
theorem gaussian_poisson_summation_real {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) =
      (1 : ℝ) / a ^ (1 / 2 : ℝ) *
        (∑' n : ℤ, Real.exp (-Real.pi / a * (n : ℝ) ^ 2)) :=
  Real.tsum_exp_neg_mul_int_sq ha

/-- Complex Gaussian Poisson summation (Jacobi theta transformation). -/
theorem gaussian_poisson_summation_complex {a : ℂ} (ha : 0 < a.re) :
    (∑' n : ℤ, Complex.exp (-Real.pi * a * (n : ℂ) ^ 2)) =
      1 / a ^ (1 / 2 : ℂ) *
        ∑' n : ℤ, Complex.exp (-Real.pi / a * (n : ℂ) ^ 2) :=
  Complex.tsum_exp_neg_mul_int_sq ha

/-- Shifted complex Gaussian Poisson summation (full quadratic Jacobi transformation). -/
theorem gaussian_poisson_summation_shifted {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    (∑' n : ℤ, Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))) =
      1 / a ^ (1 / 2 : ℂ) *
        ∑' n : ℤ, Complex.exp (-Real.pi / a * ((n : ℂ) + Complex.I * b) ^ 2) :=
  Complex.tsum_exp_neg_quadratic ha b

/-- Scaled continuous Gaussian Mills-ratio tail bound:
    `∫_{x > c} exp(-π a x²) dx ≤ exp(-π a c²) / (2 π a c)` for `a, c > 0`. -/
theorem gaussian_mills_ratio_tail_bound_scaled {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ x in Set.Ioi c, Real.exp (-Real.pi * a * x ^ 2) ≤
      Real.exp (-Real.pi * a * c ^ 2) / (2 * Real.pi * a * c) := by
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hchange : ∫ x in Set.Ioi c, Real.exp (-Real.pi * a * x ^ 2) =
      (Real.sqrt a)⁻¹ * ∫ t in Set.Ioi (Real.sqrt a * c), Real.exp (-Real.pi * t ^ 2) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ => Real.exp (-Real.pi * t ^ 2)) c hsq
    have hfn : (fun x : ℝ => Real.exp (-Real.pi * (Real.sqrt a * x) ^ 2)) =
        fun x : ℝ => Real.exp (-Real.pi * a * x ^ 2) := by
      ext x
      rw [mul_pow, Real.sq_sqrt (le_of_lt ha)]
      ring_nf
    rw [hfn] at hcomp
    simpa [smul_eq_mul] using hcomp
  rw [hchange]
  have hmills := gaussian_mills_ratio_tail_bound (Real.sqrt a * c) (mul_pos hsq hc)
  have hmul : (Real.sqrt a)⁻¹ * ∫ t in Set.Ioi (Real.sqrt a * c), Real.exp (-Real.pi * t ^ 2) ≤
      (Real.sqrt a)⁻¹ * (Real.exp (-Real.pi * (Real.sqrt a * c) ^ 2) /
        (2 * Real.pi * (Real.sqrt a * c))) :=
    mul_le_mul_of_nonneg_left hmills (inv_nonneg.mpr (le_of_lt hsq))
  refine le_trans hmul ?_
  apply le_of_eq
  rw [mul_pow, Real.sq_sqrt (le_of_lt ha)]
  have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (le_of_lt ha)
  have hne : Real.sqrt a ≠ 0 := ne_of_gt hsq
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hane : a ≠ 0 := ne_of_gt ha
  have hcne : c ≠ 0 := ne_of_gt hc
  have hpow : -Real.pi * (a * c ^ 2) = -Real.pi * a * c ^ 2 := by ring
  rw [hpow]
  field_simp [hne, hpi, hane, hcne]
  nlinarith [hsqa]

end DbSp2sBridges.DirectBoxEnv18Bridge
