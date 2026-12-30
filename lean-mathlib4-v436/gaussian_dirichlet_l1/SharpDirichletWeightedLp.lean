import Mathlib

noncomputable section

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

namespace SharpDirichletWeightedLp

/-- One-dimensional Dirichlet kernel, matching `RestrictedTermLowerBound.dirichletKernelC`. -/
def dirichletKernelC (B : ℕ) (θ : ℝ) : ℂ :=
  ∑ z ∈ Finset.range B, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ))

/-- Concave-chord slope constant for `(1 - (π²/6) u²)^p ≥ 1 - lpMainLobeSlope p * u²` on `[0, 1/2]`. -/
def lpMainLobeSlope (p : ℝ) : ℝ :=
  4 * (1 - (1 - Real.pi ^ 2 / 24) ^ p)

/-- Sharp elementary main-lobe weighted `L^p` lower bound. -/
def lpMainLobeSharp (p : ℝ) : ℝ :=
  let A := lpMainLobeSlope p
  2 * (((1 / 2 : ℝ) ^ p / p - A * ((1 / 2 : ℝ) ^ (p + 2) / (p + 2))) +
    ((1 / 2 : ℝ) ^ (p + 1) / (p + 1) +
     (1 / 2 : ℝ) ^ (p + 2) / (p + 2) +
     (1 - A) * ((1 / 2 : ℝ) ^ (p + 3) / (p + 3)) +
     (1 - A) * ((1 / 2 : ℝ) ^ (p + 4) / (p + 4)) -
     A * ((1 / 2 : ℝ) ^ (p + 5) / (p + 5)) -
     A * ((1 / 2 : ℝ) ^ (p + 6) / (p + 6))))

/-- Exact Wallis arch integral `∫_0^1 sin(π u)^p du = Γ((p+1)/2) / (√π * Γ(p/2 + 1))`. -/
def lpWallisArch (p : ℝ) : ℝ :=
  Real.Gamma ((p + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma (p / 2 + 1))

/-- Sharp Dirichlet weighted `L^p` lower bound with exact Wallis arch and midpoint harmonic sum. -/
def lpDirichletLowerSharp (B : ℕ) (p : ℝ) : ℝ :=
  lpMainLobeSharp p + (2 * lpWallisArch p / Real.pi ^ p) *
    (∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 : ℝ) / ((k : ℝ) + 1 / 2))

/-! ## Measure-theoretic and analytic helpers -/

/-- A property holding on an open interval holds a.e. on the corresponding `uIoc`. -/
private lemma ae_uIoc_of_forall_Ioo {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (h : ∀ x ∈ Set.Ioo a b, P x) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc a b → P x := by
  rw [Set.uIoc_of_le hab.le, MeasureTheory.ae_iff]
  apply measure_mono_null _ (measure_singleton b)
  intro x hx
  simp only [Set.mem_ofPred_eq, not_imp] at hx
  by_contra hxb
  exact hx.2 (h x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hxb⟩)

/-- Integrability on `Ioc` upgrades to integrability on `Icc`. -/
private lemma integrableOn_Icc_of_Ioc {f : ℝ → ℝ} {a b : ℝ}
    (h : IntegrableOn f (Set.Ioc a b) volume) : IntegrableOn f (Set.Icc a b) volume := by
  refine h.mono_set_ae ?_
  change ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc a b → x ∈ Set.Ioc a b
  rw [MeasureTheory.ae_iff]
  apply measure_mono_null _ (measure_singleton a)
  intro x hx
  simp only [Set.mem_ofPred_eq, not_imp] at hx
  by_contra hxa
  exact hx.2 ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hxa), hx.1.2⟩

/-- Elementary sine lower bound `sin t ≥ t (1 - t²/6)` for `t ≥ 0`. -/
private lemma sin_ge_mul_one_sub_sq_div_six {t : ℝ} (ht : 0 ≤ t) :
    t * (1 - t ^ 2 / 6) ≤ Real.sin t := by
  rcases eq_or_lt_of_le ht with h | h
  · subst h
    simp
  · have hgt := Real.sin_gt_sub_cube h
    have hEq : t * (1 - t ^ 2 / 6) = t - t ^ 3 / 6 := by ring
    rw [hEq]
    linarith

/-- Concave-chord lower bound for `x ↦ x^p` on `[0, 1]`. -/
private lemma rpow_chord {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c : ℝ} (hc1 : c ≤ 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - y * (1 - (1 - c) ^ p) ≤ (1 - c * y) ^ p := by
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) :=
    Real.concaveOn_rpow hp0 hp1
  have h := hconc.2 (Set.mem_Ici.mpr (by norm_num) : (1 : ℝ) ∈ Set.Ici (0 : ℝ))
    (Set.mem_Ici.mpr (by linarith) : (1 - c) ∈ Set.Ici (0 : ℝ))
    (show 0 ≤ 1 - y by linarith) (show 0 ≤ y from hy0)
    (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, Real.one_rpow] at h
  have hR : (1 - y) * 1 + y * (1 - c) = 1 - c * y := by ring
  have hL : (1 - y) * 1 + y * (1 - c) ^ p = 1 - y * (1 - (1 - c) ^ p) := by ring
  rw [hR, hL] at h
  exact h

/-- The beta-integrand used for the Wallis arch integral. -/
private def wallisBeta (p x : ℝ) : ℝ :=
  x ^ ((p - 1) / 2) * (1 - x) ^ (-(1 / 2) : ℝ)

/-- Complex power representation of `wallisBeta` as a real coercion. -/
private lemma cpow_wallisBeta_eq {p x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x : ℂ) ^ ((((p + 1) / 2 : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ ((((1 / 2 : ℝ) : ℂ)) - 1) =
      ((wallisBeta p x : ℝ) : ℂ) := by
  have h1 : (x : ℂ) ^ ((((p + 1) / 2 : ℝ) : ℂ) - 1) =
      ((x ^ ((p - 1) / 2) : ℝ) : ℂ) := by
    have hsub : ((((p + 1) / 2 : ℝ) : ℂ) - 1) = (((p - 1) / 2 : ℝ) : ℂ) := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub]
      congr 1
      ring
    rw [hsub]
    exact (Complex.ofReal_cpow hx0 ((p - 1) / 2)).symm
  have h2 : (1 - (x : ℂ)) ^ ((((1 / 2 : ℝ) : ℂ)) - 1) =
      Complex.ofReal ((1 - x) ^ (-(1 / 2) : ℝ)) := by
    have hsub : ((((1 / 2 : ℝ) : ℂ)) - 1) = ((-(1 / 2) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub]
      congr 1
      ring
    rw [hsub]
    have hcast : ((1 - x : ℝ) : ℂ) = 1 - (x : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [← hcast]
    exact (Complex.ofReal_cpow (by linarith) (-(1 / 2) : ℝ)).symm
  rw [h1, h2, ← Complex.ofReal_mul]
  rfl

/-- Integral of the beta integrand via the complex Beta function. -/
private lemma integral_wallisBeta {p : ℝ} (hp0 : 0 < p) :
    ∫ x in (0 : ℝ)..1, wallisBeta p x =
      Real.Gamma ((p + 1) / 2) * Real.sqrt Real.pi / Real.Gamma (p / 2 + 1) := by
  let u : ℂ := (((p + 1) / 2 : ℝ) : ℂ)
  let v : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hu : 0 < u.re := by simp only [u, Complex.ofReal_re]; linarith
  have hv : 0 < v.re := by simp only [v, Complex.ofReal_re]; norm_num
  have hcpow_eq : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1) =
        ((wallisBeta p x : ℝ) : ℂ) := by
    intro x hx0 hx1
    simpa [u, v] using cpow_wallisBeta_eq hx0 hx1
  have hg_cast : (∫ x in (0 : ℝ)..1, (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) =
      ((∫ x in (0 : ℝ)..1, wallisBeta p x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
      have hx2 := hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx2
      exact hx2
    exact hcpow_eq x hx'.1 hx'.2
  have hbeta_eval : Complex.betaIntegral u v =
      ((Real.Gamma ((p + 1) / 2) * Real.sqrt Real.pi / Real.Gamma (p / 2 + 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div u v hu hv]
    have hGu : Complex.Gamma u = ((Real.Gamma ((p + 1) / 2) : ℝ) : ℂ) := by
      have hu' : u = (((p + 1) / 2 : ℝ) : ℂ) := rfl
      rw [hu', Complex.Gamma_ofReal]
    have hGv : Complex.Gamma v = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      have h1 : Complex.Gamma v = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
        have hv' : v = (((1 / 2 : ℝ) : ℂ)) := rfl
        rw [hv', Complex.Gamma_ofReal]
      rw [h1, Real.Gamma_one_half_eq]
    have hGuv : Complex.Gamma (u + v) = ((Real.Gamma (p / 2 + 1) : ℝ) : ℂ) := by
      have huv : u + v = (((p / 2 + 1 : ℝ) : ℂ)) := by
        simp [u, v]; ring
      rw [huv, Complex.Gamma_ofReal]
    rw [hGu, hGv, hGuv, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  have hbeta_re : (Complex.betaIntegral u v).re = ∫ x in (0 : ℝ)..1, wallisBeta p x := by
    change (∫ x in (0 : ℝ)..1, (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)).re = _
    rw [hg_cast, Complex.ofReal_re]
  calc ∫ x in (0 : ℝ)..1, wallisBeta p x
      = (Complex.betaIntegral u v).re := hbeta_re.symm
    _ = (Real.Gamma ((p + 1) / 2) * Real.sqrt Real.pi / Real.Gamma (p / 2 + 1)) := by
          rw [hbeta_eval, Complex.ofReal_re]

/-- Substitution `x = sin(t)^2` on `[0, π/2]`. -/
private lemma integral_wallisBeta_eq_sin {p : ℝ} (hp0 : 0 < p) :
    2 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ p =
      ∫ x in (0 : ℝ)..1, wallisBeta p x := by
  let sqSin : ℝ → ℝ := fun t => Real.sin t ^ 2
  let sqSinDeriv : ℝ → ℝ := fun t => 2 * Real.sin t * Real.cos t
  have hφcont : ContinuousOn sqSin (Set.uIcc (0 : ℝ) (Real.pi / 2)) :=
    (Real.continuous_sin.pow 2).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt sqSin (sqSinDeriv t) (Set.Ioi t) t := by
    intro t _
    have hsin : HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos t) t := Real.hasDerivAt_sin t
    have hpow := hsin.pow 2
    have hfun : (fun y : ℝ => Real.sin y) ^ 2 = sqSin := by funext y; simp [sqSin]
    rw [hfun] at hpow
    have hder : HasDerivAt sqSin (sqSinDeriv t) t := by
      convert hpow using 1
      dsimp [sqSinDeriv]
      norm_num
    exact hder.hasDerivWithinAt
  have hcont_g_open : ContinuousOn (wallisBeta p) (Set.Ioo (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun x : ℝ => x ^ ((p - 1) / 2)) (Set.Ioo (0 : ℝ) 1) := by
      intro x hx
      have hid : ContinuousAt (fun y : ℝ => y) x := continuousAt_id
      exact (hid.rpow continuousAt_const (Or.inl (ne_of_gt hx.1))).continuousWithinAt
    have h2 : ContinuousOn (fun x : ℝ => (1 - x) ^ (-(1 / 2) : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
      intro x hx
      have hx1 : (0 : ℝ) < 1 - x := by linarith [hx.2]
      have hsub : ContinuousAt (fun y : ℝ => 1 - y) x := by fun_prop
      exact (hsub.rpow continuousAt_const (Or.inl (ne_of_gt hx1))).continuousWithinAt
    exact h1.mul h2
  have hcont_g_img : ContinuousOn (wallisBeta p) (sqSin '' Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    apply hcont_g_open.mono
    rintro x ⟨t, ht, rfl⟩
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsq : Real.sin t ^ 2 < 1 := by
      have h := Real.sin_sq_add_cos_sq t
      have hc2 : 0 < Real.cos t ^ 2 := pow_pos hcos_pos 2
      linarith
    exact ⟨pow_pos hsin_pos 2, hsq⟩
  have hint_complex_g : IntervalIntegrable (fun x : ℝ => (wallisBeta p x : ℂ)) volume 0 1 := by
    let u : ℂ := (((p + 1) / 2 : ℝ) : ℂ)
    let v : ℂ := ((1 / 2 : ℝ) : ℂ)
    have hu : 0 < u.re := by simp only [u, Complex.ofReal_re]; linarith
    have hv : 0 < v.re := by simp only [v, Complex.ofReal_re]; norm_num
    refine IntervalIntegrable.congr ?_ (Complex.betaIntegral_convergent hu hv)
    intro x hx
    have hx' := hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx'
    simpa [u, v] using cpow_wallisBeta_eq hx'.1.le hx'.2
  have hint_g_Ioc : IntegrableOn (wallisBeta p) (Set.Ioc (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun x : ℝ => (wallisBeta p x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume := by
      simpa [IntervalIntegrable, Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hint_complex_g
    have h2 := h1.re
    simpa [Complex.ofReal_re] using h2
  have hint_g_Icc : IntegrableOn (wallisBeta p) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_Icc_of_Ioc hint_g_Ioc
  have himg_subset : sqSin '' Set.uIcc (0 : ℝ) (Real.pi / 2) ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨t, ht, rfl⟩
    have ht' := ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)] at ht'
    have hsin0 : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_mem_Icc ⟨ht'.1, by linarith [ht'.2, Real.pi_pos]⟩
    have hsin1 : Real.sin t ≤ 1 := Real.sin_le_one t
    exact ⟨sq_nonneg _, by nlinarith [hsin0, hsin1]⟩
  have hInt_g_img : IntegrableOn (wallisBeta p) (sqSin '' Set.uIcc (0 : ℝ) (Real.pi / 2)) volume :=
    hint_g_Icc.mono_set himg_subset
  have hpointwise : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      (wallisBeta p ∘ sqSin) t * sqSinDeriv t = 2 * Real.sin t ^ p := by
    intro t ht
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsin_sq_rpow : (Real.sin t ^ 2 : ℝ) ^ ((p - 1) / 2) = Real.sin t ^ (p - 1) := by
      have hbase : (Real.sin t ^ 2 : ℝ) = Real.sin t ^ (2 : ℝ) :=
        (Real.rpow_natCast (Real.sin t) 2).symm
      rw [hbase]
      rw [← Real.rpow_mul (le_of_lt hsin) (2 : ℝ) ((p - 1) / 2)]
      congr 1
      ring
    have hcos_sq : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    have hcos_sq_rpow : (Real.cos t ^ 2 : ℝ) ^ (-(1 / 2) : ℝ) = (Real.cos t)⁻¹ := by
      have hbase : (Real.cos t ^ 2 : ℝ) = Real.cos t ^ (2 : ℝ) :=
        (Real.rpow_natCast (Real.cos t) 2).symm
      rw [hbase]
      rw [← Real.rpow_mul (le_of_lt hcos) (2 : ℝ) (-(1 / 2))]
      have hexp : (2 : ℝ) * (-(1 / 2)) = -1 := by norm_num
      rw [hexp]
      rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hcos) (1 : ℝ),
        Real.rpow_one]
    have hsp : Real.sin t ^ (p - 1) * Real.sin t = Real.sin t ^ p := by
      calc Real.sin t ^ (p - 1) * Real.sin t
          = Real.sin t ^ (p - 1) * Real.sin t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Real.sin t ^ ((p - 1) + 1) := (Real.rpow_add hsin (p - 1) 1).symm
        _ = Real.sin t ^ p := by congr 1; ring
    calc
      (wallisBeta p ∘ sqSin) t * sqSinDeriv t
          = ((Real.sin t ^ 2 : ℝ) ^ ((p - 1) / 2) *
              (1 - Real.sin t ^ 2) ^ (-(1 / 2) : ℝ)) *
              (2 * Real.sin t * Real.cos t) := by
            simp only [Function.comp_apply, wallisBeta, sqSin, sqSinDeriv]
      _ = (Real.sin t ^ (p - 1) * (Real.cos t)⁻¹) *
              (2 * Real.sin t * Real.cos t) := by
            rw [hsin_sq_rpow, hcos_sq, hcos_sq_rpow]
      _ = 2 * (Real.sin t ^ (p - 1) * Real.sin t) := by
            field_simp [ne_of_gt hcos]
      _ = 2 * Real.sin t ^ p := by rw [hsp]
  have hae_F_rhs : (fun t : ℝ => (wallisBeta p ∘ sqSin) t * sqSinDeriv t) =ᵐ[
      volume.restrict (Set.uIcc (0 : ℝ) (Real.pi / 2))]
      (fun t : ℝ => 2 * Real.sin t ^ p) := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)]
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    rw [MeasureTheory.ae_iff]
    apply measure_mono_null _ (measure_singleton (Real.pi / 2))
    intro t ht
    simp only [Set.mem_ofPred_eq, not_imp] at ht
    have htI := ht.1
    have hne := ht.2
    by_contra hnt
    have ht0 : t ≠ 0 := by
      intro ht0eq
      apply hne
      rw [ht0eq]
      simp [wallisBeta, sqSin, sqSinDeriv, Real.zero_rpow hp0.ne']
    have hmem : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
      ⟨lt_of_le_of_ne htI.1 (Ne.symm ht0), lt_of_le_of_ne htI.2 hnt⟩
    exact hne (hpointwise t hmem)
  have hcont_sinp : ContinuousOn (fun t : ℝ => 2 * Real.sin t ^ p)
      (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    have h1 : ContinuousOn (fun t : ℝ => Real.sin t ^ p)
        (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
      Real.continuous_sin.continuousOn.rpow continuousOn_const (fun t _ => Or.inr hp0)
    exact continuousOn_const.mul h1
  have hInt_rhs_Icc : IntegrableOn (fun t : ℝ => 2 * Real.sin t ^ p)
      (Set.Icc (0 : ℝ) (Real.pi / 2)) volume :=
    hcont_sinp.integrableOn_Icc
  have hInt_rhs_uIcc : IntegrableOn (fun t : ℝ => 2 * Real.sin t ^ p)
      (Set.uIcc (0 : ℝ) (Real.pi / 2)) volume := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)]
    exact hInt_rhs_Icc
  have hint_F_uIcc : IntegrableOn (fun t : ℝ => (wallisBeta p ∘ sqSin) t * sqSinDeriv t)
      (Set.uIcc (0 : ℝ) (Real.pi / 2)) volume :=
    hInt_rhs_uIcc.congr hae_F_rhs.symm
  have hderiv' : ∀ t ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivWithinAt sqSin (sqSinDeriv t) (Set.Ioi t) t := by
    intro t ht
    have hmin : min (0 : ℝ) (Real.pi / 2) = 0 := min_eq_left (by linarith [Real.pi_pos])
    have hmax : max (0 : ℝ) (Real.pi / 2) = Real.pi / 2 :=
      max_eq_right (by linarith [Real.pi_pos])
    rw [hmin, hmax] at ht
    exact hderiv t ht
  have hcont_g_img' : ContinuousOn (wallisBeta p)
      (sqSin '' Set.Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2))) := by
    have hmin : min (0 : ℝ) (Real.pi / 2) = 0 := min_eq_left (by linarith [Real.pi_pos])
    have hmax : max (0 : ℝ) (Real.pi / 2) = Real.pi / 2 :=
      max_eq_right (by linarith [Real.pi_pos])
    simpa [hmin, hmax] using hcont_g_img
  have hsubst := intervalIntegral.integral_comp_mul_deriv'''
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := sqSin) (f' := sqSinDeriv) (g := wallisBeta p)
    hφcont hderiv' hcont_g_img' hInt_g_img hint_F_uIcc
  have hφ0 : sqSin 0 = 0 := by simp [sqSin]
  have hφpi : sqSin (Real.pi / 2) = 1 := by simp [sqSin, Real.sin_pi_div_two]
  rw [hφ0, hφpi] at hsubst
  have hint_eq : ∫ t in (0 : ℝ)..(Real.pi / 2), (wallisBeta p ∘ sqSin) t * sqSinDeriv t =
      ∫ t in (0 : ℝ)..(Real.pi / 2), 2 * Real.sin t ^ p :=
    intervalIntegral.integral_congr_ae
      (ae_uIoc_of_forall_Ioo (by linarith [Real.pi_pos]) hpointwise)
  have h2 : ∫ t in (0 : ℝ)..(Real.pi / 2), 2 * Real.sin t ^ p =
      2 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ p := by
    rw [intervalIntegral.integral_const_mul]
  rw [← h2, ← hint_eq, hsubst]

/-- Scaling `u ↦ π u` for the Wallis integrand. -/
private lemma integral_sin_pi_mul_rpow (p : ℝ) :
    ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) ^ p =
      Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ p := by
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := Real.pi)
    (f := fun t : ℝ => Real.sin t ^ p) Real.pi_ne_zero
  simpa [smul_eq_mul, mul_one, mul_zero] using h

/-- Symmetry `sin(π - t) = sin t` halves the interval `[0, π]`. -/
private lemma integral_sin_pow_pi_eq_two_mul {p : ℝ} (hp0 : 0 < p) :
    ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ p =
      2 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ p := by
  let f : ℝ → ℝ := fun t => Real.sin t ^ p
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Real.continuous_sin.continuousAt).rpow continuousAt_const (Or.inr hp0)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := f) (hcont.intervalIntegrable 0 (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)
  have hsecond : ∫ t in (Real.pi / 2)..Real.pi, f t =
      ∫ t in (0 : ℝ)..(Real.pi / 2), f t := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := f) (d := Real.pi) (a := Real.pi / 2) (b := Real.pi)
    have hEq : EqOn (fun x : ℝ => f (Real.pi - x)) f (Set.uIcc (Real.pi / 2) Real.pi) := by
      intro x _
      dsimp [f]
      rw [Real.sin_pi_sub]
    rw [intervalIntegral.integral_congr hEq] at hcomp
    have hlo : Real.pi - Real.pi = 0 := by ring
    have hhi : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [hlo, hhi] at hcomp
    exact hcomp
  linarith

/-- Exact Wallis arch integral `∫_0^1 sin(π u)^p du = Γ((p+1)/2) / (√π * Γ(p/2 + 1))`. -/
theorem integral_sin_pi_rpow_eq_wallis {p : ℝ} (hp0 : 0 < p) :
    ∫ u in (0 : ℝ)..1, (Real.sin (Real.pi * u)) ^ p = lpWallisArch p := by
  rw [integral_sin_pi_mul_rpow p, integral_sin_pow_pi_eq_two_mul hp0,
    integral_wallisBeta_eq_sin hp0, integral_wallisBeta hp0]
  dsimp [lpWallisArch]
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := by
    rw [← pow_two]
    exact Real.sq_sqrt Real.pi_pos.le
  have hGpos : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  field_simp [Real.pi_ne_zero, hsqrt_pos.ne', hGpos.ne']
  simpa [pow_two] using hsq

/-- The Wallis arch integral is positive. -/
theorem lpWallisArch_pos {p : ℝ} (hp0 : 0 < p) : 0 < lpWallisArch p := by
  unfold lpWallisArch
  have h1 : 0 < Real.Gamma ((p + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h3 : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact div_pos h1 (mul_pos h2 h3)

/-- The Wallis arch integral is at most one. -/
private lemma lpWallisArch_le_one {p : ℝ} (hp0 : 0 < p) : lpWallisArch p ≤ 1 := by
  rw [← integral_sin_pi_rpow_eq_wallis hp0]
  have hcont : Continuous (fun u : ℝ => Real.sin (Real.pi * u) ^ p) := by
    have h1 : Continuous (fun u : ℝ => Real.sin (Real.pi * u)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    rw [continuous_iff_continuousAt]
    intro t
    exact h1.continuousAt.rpow continuousAt_const (Or.inr hp0)
  have hInt : IntervalIntegrable (fun u : ℝ => Real.sin (Real.pi * u) ^ p) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hInt1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hmono : ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) ^ p ≤ (1 : ℝ) := by
    calc ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) ^ p
        ≤ ∫ u in (0 : ℝ)..1, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hInt hInt1
          intro u hu
          have hsin0 : 0 ≤ Real.sin (Real.pi * u) :=
            Real.sin_nonneg_of_mem_Icc
              ⟨by nlinarith [hu.1, Real.pi_pos], by nlinarith [hu.2, Real.pi_pos]⟩
          have hsin1 : Real.sin (Real.pi * u) ≤ 1 := Real.sin_le_one _
          exact Real.rpow_le_one hsin0 hsin1 hp0.le
      _ = 1 := by simp
  exact hmono

/-! ## Dirichlet kernel algebra -/

private lemma continuous_dirichletKernelC (B : ℕ) :
    Continuous (fun θ : ℝ => dirichletKernelC B θ) := by
  induction B with
  | zero =>
      have h : (fun θ : ℝ => dirichletKernelC 0 θ) = fun _ => (0 : ℂ) := by
        funext θ
        simp [dirichletKernelC]
      rw [h]
      exact continuous_const
  | succ B ih =>
      have hterm : Continuous (fun θ : ℝ =>
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (B : ℂ) * (θ : ℂ))) := by
        exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have heq : (fun θ : ℝ => dirichletKernelC (B + 1) θ) =
          fun θ => dirichletKernelC B θ +
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (B : ℂ) * (θ : ℂ)) := by
        funext θ
        simp [dirichletKernelC, Finset.sum_range_succ]
      rw [heq]
      exact ih.add hterm

private lemma dirichletKernelC_eq_geom (B : ℕ) (θ : ℝ) :
    dirichletKernelC B θ =
      ∑ z ∈ Finset.range B,
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))) ^ z := by
  unfold dirichletKernelC
  apply Finset.sum_congr rfl
  intro z _
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma norm_exp_neg_two_pi_I_mul_sub_one (x : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (-2 * Real.pi * x)
  have harg : Complex.I * ((-2 * Real.pi * x : ℝ) : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) := by
    push_cast
    ring
  rw [harg] at h
  have hsin : |2 * Real.sin ((-2 * Real.pi * x) / 2)| = 2 * |Real.sin (Real.pi * x)| := by
    have hdiv : (-2 * Real.pi * x) / 2 = -(Real.pi * x) := by ring
    rw [hdiv, Real.sin_neg, abs_mul, abs_neg]
    norm_num
  have hnorm : ‖2 * Real.sin ((-2 * Real.pi * x) / 2)‖ =
      |2 * Real.sin ((-2 * Real.pi * x) / 2)| := Real.norm_eq_abs _
  rw [hnorm, hsin] at h
  exact h

private lemma norm_dirichletKernelC_eq_abs_sin_div {B : ℕ} {θ : ℝ}
    (h : Real.sin (Real.pi * θ) ≠ 0) :
    ‖dirichletKernelC B θ‖ =
      |Real.sin (Real.pi * (B : ℝ) * θ) / Real.sin (Real.pi * θ)| := by
  set q : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))
  have hsum : dirichletKernelC B θ = ∑ z ∈ Finset.range B, q ^ z :=
    dirichletKernelC_eq_geom B θ
  have hqnorm : ‖q - 1‖ = 2 * |Real.sin (Real.pi * θ)| :=
    norm_exp_neg_two_pi_I_mul_sub_one θ
  have hq1 : q ≠ 1 := by
    intro hq
    have hzero : ‖q - 1‖ = 0 := by simp [hq]
    rw [hqnorm] at hzero
    have hsinzero : |Real.sin (Real.pi * θ)| = 0 := by
      have := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
      exact this
    exact h (abs_eq_zero.mp hsinzero)
  rw [hsum, geom_sum_eq hq1 B]
  have hqB : q ^ B = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((B : ℝ) * θ : ℝ)) := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hqBnorm : ‖q ^ B - 1‖ = 2 * |Real.sin (Real.pi * (B : ℝ) * θ)| := by
    rw [hqB]
    have := norm_exp_neg_two_pi_I_mul_sub_one ((B : ℝ) * θ)
    simpa [mul_assoc] using this
  rw [norm_div, hqBnorm, hqnorm, abs_div]
  have habs : |Real.sin (Real.pi * θ)| ≠ 0 := abs_ne_zero.mpr h
  field_simp [habs]

private lemma dirichletKernelC_neg_conj (B : ℕ) (θ : ℝ) :
    dirichletKernelC B (-θ) = starRingEnd ℂ (dirichletKernelC B θ) := by
  unfold dirichletKernelC
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  push_cast
  ring

private lemma norm_dirichletKernelC_neg (B : ℕ) (θ : ℝ) :
    ‖dirichletKernelC B (-θ)‖ = ‖dirichletKernelC B θ‖ := by
  rw [dirichletKernelC_neg_conj, Complex.norm_conj]

private lemma norm_dirichletKernelC_le (B : ℕ) (θ : ℝ) :
    ‖dirichletKernelC B θ‖ ≤ (B : ℝ) := by
  unfold dirichletKernelC
  calc ‖∑ z ∈ Finset.range B,
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ))‖
      ≤ ∑ z ∈ Finset.range B,
        ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ z ∈ Finset.range B, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Complex.norm_exp]
        simp
    _ = (B : ℝ) := by simp

private lemma even_weighted_dirichlet (B : ℕ) (p : ℝ) (θ : ℝ) :
    ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) =
      ‖dirichletKernelC B (-θ)‖ ^ p * |-θ| ^ (p - 1) := by
  rw [norm_dirichletKernelC_neg, abs_neg]

private lemma intervalIntegrable_weighted_dirichlet_nonneg {B : ℕ}
    {p : ℝ} (hp0 : 0 < p) {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable
      (fun θ : ℝ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)) volume (0 : ℝ) x := by
  let f : ℝ → ℝ := fun θ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)
  have hf_meas : Measurable f := by
    dsimp [f]
    exact ((continuous_dirichletKernelC B).norm.measurable.pow_const p).mul
      (measurable_id.abs.pow_const (p - 1))
  have hg_int : IntervalIntegrable (fun θ : ℝ => (B : ℝ) ^ p * θ ^ (p - 1))
      volume (0 : ℝ) x := by
    have hpow : IntervalIntegrable (fun θ : ℝ => θ ^ (p - 1)) volume (0 : ℝ) x :=
      intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (a := (0 : ℝ)) (b := x)
        (by linarith [hp0])
    exact hpow.const_mul ((B : ℝ) ^ p)
  have hle : (fun θ : ℝ => ‖f θ‖) ≤ᵐ[volume.restrict (Set.uIoc (0 : ℝ) x)]
      (fun θ : ℝ => (B : ℝ) ^ p * θ ^ (p - 1)) := by
    rw [Set.uIoc_of_le hx.le]
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hf_nonneg : 0 ≤ f θ := by
      dsimp [f]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
        (Real.rpow_nonneg (abs_nonneg θ) (p - 1))
    change ‖f θ‖ ≤ (B : ℝ) ^ p * θ ^ (p - 1)
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nonneg]
    dsimp only [f]
    have h1 : ‖dirichletKernelC B θ‖ ^ p ≤ (B : ℝ) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_dirichletKernelC_le B θ) hp0.le
    have h2 : 0 ≤ |θ| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg θ) (p - 1)
    calc ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)
        ≤ (B : ℝ) ^ p * |θ| ^ (p - 1) := mul_le_mul_of_nonneg_right h1 h2
      _ = (B : ℝ) ^ p * θ ^ (p - 1) := by rw [abs_of_pos hθ0]
  exact IntervalIntegrable.mono_fun' hg_int hf_meas.aestronglyMeasurable hle

private lemma intervalIntegrable_weighted_dirichlet {B : ℕ}
    {p : ℝ} (hp0 : 0 < p) (a b : ℝ) :
    IntervalIntegrable
      (fun θ : ℝ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)) volume a b := by
  refine intervalIntegrable_of_even (f := fun θ : ℝ =>
    ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)) ?_ ?_
  · intro x
    rw [norm_dirichletKernelC_neg, abs_neg]
  · intro x hx
    exact intervalIntegrable_weighted_dirichlet_nonneg hp0 hx

private lemma pi_sq_lt_twelve : Real.pi ^ 2 < 12 := by
  have hpi := Real.pi_lt_d2
  have hp := Real.pi_pos
  nlinarith

/-! ## The arch kernel `sin(π u)^p / (π^p u)` on `[0,1]` -/

private def archKernel (p u : ℝ) : ℝ :=
  (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * u)

private lemma archKernel_nonneg {p u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ archKernel p u := by
  dsimp [archKernel]
  have hs : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith [hu1, Real.pi_pos]⟩
  exact div_nonneg (Real.rpow_nonneg hs p)
    (mul_nonneg (Real.rpow_pos_of_pos Real.pi_pos p).le hu0)

private lemma archKernel_le_rpow_sub_one {p : ℝ} (hp0 : 0 < p) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    archKernel p u ≤ u ^ (p - 1) := by
  dsimp [archKernel]
  have hs0 : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith [hu1, Real.pi_pos]⟩
  have hsle : Real.sin (Real.pi * u) ≤ Real.pi * u := Real.sin_le (by positivity)
  have hpow : Real.sin (Real.pi * u) ^ p ≤ (Real.pi * u) ^ p :=
    Real.rpow_le_rpow hs0 hsle hp0.le
  rw [Real.mul_rpow Real.pi_pos.le hu0.le] at hpow
  have hden : 0 < Real.pi ^ p * u := mul_pos (Real.rpow_pos_of_pos Real.pi_pos p) hu0
  rw [div_le_iff₀ hden]
  have hup : u ^ (p - 1) * u = u ^ p := by
    calc u ^ (p - 1) * u = u ^ (p - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ ((p - 1) + 1) := (Real.rpow_add hu0 (p - 1) 1).symm
      _ = u ^ p := by congr 1; ring
  calc Real.sin (Real.pi * u) ^ p
      ≤ Real.pi ^ p * u ^ p := hpow
    _ = u ^ (p - 1) * (Real.pi ^ p * u) := by rw [← hup]; ring

private lemma archKernel_integrable {p : ℝ} (hp0 : 0 < p) :
    IntervalIntegrable (archKernel p) volume 0 1 := by
  have hg : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := p - 1) (by linarith)
  have hmeas_sin : Measurable (fun u : ℝ => (Real.sin (Real.pi * u)) ^ p) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.pow_const p
  have hmeas_den : Measurable (fun u : ℝ => Real.pi ^ p * u) :=
    measurable_const.mul measurable_id
  have hmeas : Measurable (archKernel p) := hmeas_sin.div hmeas_den
  refine IntervalIntegrable.mono_fun' hg hmeas.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro u hu
  have hu0 : 0 < u := hu.1
  have hu1 : u ≤ 1 := hu.2
  change ‖archKernel p u‖ ≤ u ^ (p - 1)
  have hnorm : ‖archKernel p u‖ = archKernel p u := by
    rw [Real.norm_eq_abs, abs_of_nonneg (archKernel_nonneg hu0.le hu1)]
  rw [hnorm]
  exact archKernel_le_rpow_sub_one hp0 hu0 hu1

private lemma archKernel_ge_first {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u ^ (p - 1) - lpMainLobeSlope p * u ^ (p + 1) ≤ archKernel p u := by
  rcases eq_or_lt_of_le hu0 with h | hu
  · subst h
    have hp1n : p - 1 ≠ 0 := by linarith
    have hp2n : p + 1 ≠ 0 := by linarith
    simp [archKernel, Real.zero_rpow hp0.ne', Real.zero_rpow hp1n, Real.zero_rpow hp2n]
  have hpi2 : Real.pi ^ 2 < 12 := pi_sq_lt_twelve
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ hu.le hu1 2
    norm_num at h
    exact h
  have hprod : Real.pi ^ 2 * u ^ 2 ≤ 12 * (1 / 4 : ℝ) :=
    mul_le_mul hpi2.le hu2 (sq_nonneg u) (by linarith [Real.pi_pos])
  have hx_nonneg : 0 ≤ 1 - (Real.pi * u) ^ 2 / 6 := by
    have h1 : (Real.pi * u) ^ 2 / 6 = Real.pi ^ 2 * u ^ 2 / 6 := by ring
    rw [h1]
    linarith
  have hsin_ge : Real.pi * u * (1 - (Real.pi * u) ^ 2 / 6) ≤ Real.sin (Real.pi * u) :=
    sin_ge_mul_one_sub_sq_div_six (mul_nonneg Real.pi_pos.le hu.le)
  have hsin_ge0 : 0 ≤ Real.pi * u * (1 - (Real.pi * u) ^ 2 / 6) :=
    mul_nonneg (by positivity) hx_nonneg
  have hpow_ge : (Real.pi * u * (1 - (Real.pi * u) ^ 2 / 6)) ^ p ≤
      Real.sin (Real.pi * u) ^ p :=
    Real.rpow_le_rpow hsin_ge0 hsin_ge hp0.le
  have hc1 : Real.pi ^ 2 / 24 ≤ 1 := by linarith [hpi2, Real.pi_pos]
  have hy0 : (0 : ℝ) ≤ 4 * u ^ 2 := by positivity
  have hy1 : 4 * u ^ 2 ≤ 1 := by linarith [hu2]
  have hchord := rpow_chord hp0.le hp1.le hc1 hy0 hy1
  have hchord' : 1 - lpMainLobeSlope p * u ^ 2 ≤ (1 - (Real.pi * u) ^ 2 / 6) ^ p := by
    have harg1 : (4 * u ^ 2) * (1 - (1 - Real.pi ^ 2 / 24) ^ p) =
        lpMainLobeSlope p * u ^ 2 := by
      dsimp [lpMainLobeSlope]; ring
    have harg2 : 1 - Real.pi ^ 2 / 24 * (4 * u ^ 2) = 1 - (Real.pi * u) ^ 2 / 6 := by ring
    rw [harg1, harg2] at hchord
    exact hchord
  have hAu_nonneg : 0 ≤ 1 - lpMainLobeSlope p * u ^ 2 := by
    have hApos : 0 < (1 - Real.pi ^ 2 / 24) ^ p :=
      Real.rpow_pos_of_pos (by linarith [hpi2, Real.pi_pos] : 0 < 1 - Real.pi ^ 2 / 24) p
    have hAlt : lpMainLobeSlope p ≤ 4 := by
      dsimp [lpMainLobeSlope]
      linarith [hApos]
    have hAu : lpMainLobeSlope p * u ^ 2 ≤ 4 * u ^ 2 :=
      mul_le_mul_of_nonneg_right hAlt (sq_nonneg u)
    linarith [hAu, hy1]
  have hpow2 : (Real.pi * u) ^ p * (1 - lpMainLobeSlope p * u ^ 2) ≤
      (Real.pi * u) ^ p * (1 - (Real.pi * u) ^ 2 / 6) ^ p :=
    mul_le_mul_of_nonneg_left hchord' (Real.rpow_nonneg (by positivity) p)
  have hsin_pow_ge : (Real.pi * u) ^ p * (1 - lpMainLobeSlope p * u ^ 2) ≤
      Real.sin (Real.pi * u) ^ p := by
    calc (Real.pi * u) ^ p * (1 - lpMainLobeSlope p * u ^ 2)
        ≤ (Real.pi * u) ^ p * (1 - (Real.pi * u) ^ 2 / 6) ^ p := hpow2
      _ = (Real.pi * u * (1 - (Real.pi * u) ^ 2 / 6)) ^ p :=
            (Real.mul_rpow (by positivity) hx_nonneg).symm
      _ ≤ Real.sin (Real.pi * u) ^ p := hpow_ge
  have hden : 0 < Real.pi ^ p * u := mul_pos (Real.rpow_pos_of_pos Real.pi_pos p) hu
  rw [Real.mul_rpow Real.pi_pos.le hu.le] at hsin_pow_ge
  have h1 : (Real.pi ^ p * u ^ p * (1 - lpMainLobeSlope p * u ^ 2)) / (Real.pi ^ p * u) ≤
      archKernel p u := by
    dsimp [archKernel]
    exact div_le_div_of_nonneg_right hsin_pow_ge hden.le
  have hpi_ne : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos p).ne'
  have h2 : (Real.pi ^ p * u ^ p * (1 - lpMainLobeSlope p * u ^ 2)) / (Real.pi ^ p * u) =
      u ^ (p - 1) - lpMainLobeSlope p * u ^ (p + 1) := by
    have hup_div : u ^ p / u = u ^ (p - 1) := by
      rw [Real.rpow_sub hu p 1, Real.rpow_one]
    have hup2 : u ^ (p - 1) * u ^ 2 = u ^ (p + 1) := by
      have h := Real.rpow_add hu (p - 1) (2 : ℝ)
      rw [show (p - 1) + 2 = p + 1 by ring] at h
      have h2 : (u ^ 2 : ℝ) = u ^ (2 : ℝ) := (Real.rpow_natCast u 2).symm
      rw [h2]
      exact h.symm
    calc (Real.pi ^ p * u ^ p * (1 - lpMainLobeSlope p * u ^ 2)) / (Real.pi ^ p * u)
        = (u ^ p / u) * (1 - lpMainLobeSlope p * u ^ 2) := by
          field_simp [hpi_ne, hu.ne']
      _ = u ^ (p - 1) * (1 - lpMainLobeSlope p * u ^ 2) := by rw [hup_div]
      _ = u ^ (p - 1) - lpMainLobeSlope p * u ^ (p + 1) := by
          have h3 : u ^ (p - 1) * (lpMainLobeSlope p * u ^ 2) =
              lpMainLobeSlope p * u ^ (p + 1) := by
            calc u ^ (p - 1) * (lpMainLobeSlope p * u ^ 2)
                = lpMainLobeSlope p * (u ^ (p - 1) * u ^ 2) := by ring
              _ = lpMainLobeSlope p * u ^ (p + 1) := by rw [hup2]
          rw [mul_sub, mul_one, h3]
  linarith [h1, h2]

private lemma archKernel_one_sub_ge_second {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    v ^ p * (1 - lpMainLobeSlope p * v ^ 2) * (1 + v + v ^ 2 + v ^ 3) ≤
      archKernel p (1 - v) := by
  rcases eq_or_lt_of_le hv0 with h | hv
  · subst h
    simp [archKernel, Real.sin_pi, Real.zero_rpow hp0.ne']
  have hpi2 : Real.pi ^ 2 < 12 := pi_sq_lt_twelve
  have hv2 : v ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ hv.le hv1 2
    norm_num at h
    exact h
  have hprod : Real.pi ^ 2 * v ^ 2 ≤ 12 * (1 / 4 : ℝ) :=
    mul_le_mul hpi2.le hv2 (sq_nonneg v) (by linarith [Real.pi_pos])
  have hx_nonneg : 0 ≤ 1 - (Real.pi * v) ^ 2 / 6 := by
    have h1 : (Real.pi * v) ^ 2 / 6 = Real.pi ^ 2 * v ^ 2 / 6 := by ring
    rw [h1]
    linarith
  have hsin_ge : Real.pi * v * (1 - (Real.pi * v) ^ 2 / 6) ≤ Real.sin (Real.pi * v) :=
    sin_ge_mul_one_sub_sq_div_six (mul_nonneg Real.pi_pos.le hv.le)
  have hsin_ge0 : 0 ≤ Real.pi * v * (1 - (Real.pi * v) ^ 2 / 6) :=
    mul_nonneg (by positivity) hx_nonneg
  have hpow_ge : (Real.pi * v * (1 - (Real.pi * v) ^ 2 / 6)) ^ p ≤
      Real.sin (Real.pi * v) ^ p :=
    Real.rpow_le_rpow hsin_ge0 hsin_ge hp0.le
  have hc1 : Real.pi ^ 2 / 24 ≤ 1 := by linarith [hpi2, Real.pi_pos]
  have hy0 : (0 : ℝ) ≤ 4 * v ^ 2 := by positivity
  have hy1 : 4 * v ^ 2 ≤ 1 := by linarith [hv2]
  have hchord := rpow_chord hp0.le hp1.le hc1 hy0 hy1
  have hchord' : 1 - lpMainLobeSlope p * v ^ 2 ≤ (1 - (Real.pi * v) ^ 2 / 6) ^ p := by
    have harg1 : (4 * v ^ 2) * (1 - (1 - Real.pi ^ 2 / 24) ^ p) =
        lpMainLobeSlope p * v ^ 2 := by
      dsimp [lpMainLobeSlope]; ring
    have harg2 : 1 - Real.pi ^ 2 / 24 * (4 * v ^ 2) = 1 - (Real.pi * v) ^ 2 / 6 := by ring
    rw [harg1, harg2] at hchord
    exact hchord
  have hAu_nonneg : 0 ≤ 1 - lpMainLobeSlope p * v ^ 2 := by
    have hApos : 0 < (1 - Real.pi ^ 2 / 24) ^ p :=
      Real.rpow_pos_of_pos (by linarith [hpi2, Real.pi_pos] : 0 < 1 - Real.pi ^ 2 / 24) p
    have hAlt : lpMainLobeSlope p ≤ 4 := by
      dsimp [lpMainLobeSlope]
      linarith [hApos]
    have hAv : lpMainLobeSlope p * v ^ 2 ≤ 4 * v ^ 2 :=
      mul_le_mul_of_nonneg_right hAlt (sq_nonneg v)
    linarith [hAv, hy1]
  have hpow2 : (Real.pi * v) ^ p * (1 - lpMainLobeSlope p * v ^ 2) ≤
      (Real.pi * v) ^ p * (1 - (Real.pi * v) ^ 2 / 6) ^ p :=
    mul_le_mul_of_nonneg_left hchord' (Real.rpow_nonneg (by positivity) p)
  have hsin_pow_ge : (Real.pi * v) ^ p * (1 - lpMainLobeSlope p * v ^ 2) ≤
      Real.sin (Real.pi * v) ^ p := by
    calc (Real.pi * v) ^ p * (1 - lpMainLobeSlope p * v ^ 2)
        ≤ (Real.pi * v) ^ p * (1 - (Real.pi * v) ^ 2 / 6) ^ p := hpow2
      _ = (Real.pi * v * (1 - (Real.pi * v) ^ 2 / 6)) ^ p :=
            (Real.mul_rpow (by positivity) hx_nonneg).symm
      _ ≤ Real.sin (Real.pi * v) ^ p := hpow_ge
  rw [Real.mul_rpow Real.pi_pos.le hv.le] at hsin_pow_ge
  have h1v : (0 : ℝ) < 1 - v := by linarith [hv1]
  have hgeom : 1 + v + v ^ 2 + v ^ 3 ≤ (1 - v)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1v]
    have hmul : (1 + v + v ^ 2 + v ^ 3) * (1 - v) = 1 - v ^ 4 := by ring
    rw [hmul]
    linarith [pow_nonneg hv.le 4]
  have hpi_ne : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos p).ne'
  have hden : 0 < Real.pi ^ p * (1 - v) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos p) h1v
  have hsin_eq : Real.sin (Real.pi * (1 - v)) = Real.sin (Real.pi * v) := by
    have harg : Real.pi * (1 - v) = Real.pi - Real.pi * v := by ring
    rw [harg, Real.sin_pi_sub]
  have h1 : (Real.pi ^ p * v ^ p * (1 - lpMainLobeSlope p * v ^ 2)) /
        (Real.pi ^ p * (1 - v)) ≤
      Real.sin (Real.pi * (1 - v)) ^ p / (Real.pi ^ p * (1 - v)) := by
    apply div_le_div_of_nonneg_right ?_ hden.le
    rw [hsin_eq]
    exact hsin_pow_ge
  have hcoef_nonneg : 0 ≤ v ^ p * (1 - lpMainLobeSlope p * v ^ 2) :=
    mul_nonneg (Real.rpow_nonneg hv.le p) hAu_nonneg
  have h2 : v ^ p * (1 - lpMainLobeSlope p * v ^ 2) * (1 + v + v ^ 2 + v ^ 3) ≤
      (Real.pi ^ p * v ^ p * (1 - lpMainLobeSlope p * v ^ 2)) /
        (Real.pi ^ p * (1 - v)) := by
    have hfrac : (Real.pi ^ p * v ^ p * (1 - lpMainLobeSlope p * v ^ 2)) /
          (Real.pi ^ p * (1 - v)) =
        v ^ p * (1 - lpMainLobeSlope p * v ^ 2) * (1 - v)⁻¹ := by
      field_simp [hpi_ne, h1v.ne']
    rw [hfrac]
    exact mul_le_mul_of_nonneg_left hgeom hcoef_nonneg
  dsimp [archKernel]
  exact le_trans h2 h1

private def Pfirst (p A u : ℝ) : ℝ :=
  u ^ (p - 1) - A * u ^ (p + 1)

private def Qfirst (p A u : ℝ) : ℝ :=
  u ^ p / p - A * (u ^ (p + 2) / (p + 2))

private def Psecond (p A v : ℝ) : ℝ :=
  v ^ p + v ^ (p + 1) + (1 - A) * v ^ (p + 2) + (1 - A) * v ^ (p + 3) -
    A * v ^ (p + 4) - A * v ^ (p + 5)

private def Qsecond (p A v : ℝ) : ℝ :=
  v ^ (p + 1) / (p + 1) + v ^ (p + 2) / (p + 2) +
    (1 - A) * (v ^ (p + 3) / (p + 3)) + (1 - A) * (v ^ (p + 4) / (p + 4)) -
    A * (v ^ (p + 5) / (p + 5)) - A * (v ^ (p + 6) / (p + 6))

private lemma Psecond_eq_factored {p A v : ℝ} (hp0 : 0 < p) (hv0 : 0 ≤ v) :
    v ^ p * (1 - A * v ^ 2) * (1 + v + v ^ 2 + v ^ 3) = Psecond p A v := by
  rcases eq_or_lt_of_le hv0 with h | hv
  · subst h
    have h1 : p + 1 ≠ 0 := by linarith
    have h2 : p + 2 ≠ 0 := by linarith
    have h3 : p + 3 ≠ 0 := by linarith
    have h4 : p + 4 ≠ 0 := by linarith
    have h5 : p + 5 ≠ 0 := by linarith
    simp [Psecond, Real.zero_rpow hp0.ne', Real.zero_rpow h1, Real.zero_rpow h2,
      Real.zero_rpow h3, Real.zero_rpow h4, Real.zero_rpow h5]
  · have hpow1 : v ^ (p + 1) = v ^ p * v := by
      rw [show p + 1 = p + (1 : ℝ) by ring, Real.rpow_add hv p (1 : ℝ), Real.rpow_one]
    have hpow2 : v ^ (p + 2) = v ^ p * v ^ 2 := by
      rw [show p + 2 = p + (2 : ℝ) by ring, Real.rpow_add hv p (2 : ℝ), Real.rpow_two]
    have hpow3 : v ^ (p + 3) = v ^ p * v ^ 3 := by
      rw [show p + 3 = p + (3 : ℝ) by ring, Real.rpow_add hv p (3 : ℝ), Real.rpow_ofNat]
    have hpow4 : v ^ (p + 4) = v ^ p * v ^ 4 := by
      rw [show p + 4 = p + (4 : ℝ) by ring, Real.rpow_add hv p (4 : ℝ), Real.rpow_ofNat]
    have hpow5 : v ^ (p + 5) = v ^ p * v ^ 5 := by
      rw [show p + 5 = p + (5 : ℝ) by ring, Real.rpow_add hv p (5 : ℝ), Real.rpow_ofNat]
    dsimp [Psecond]
    rw [hpow1, hpow2, hpow3, hpow4, hpow5]
    ring

private lemma integral_rpow_zero_half {q : ℝ} (hq : -1 < q) :
    ∫ v in (0 : ℝ)..(1 / 2), v ^ q = (1 / 2 : ℝ) ^ (q + 1) / (q + 1) := by
  have h := integral_rpow (a := (0 : ℝ)) (b := 1 / 2) (r := q) (Or.inl hq)
  rw [h, Real.zero_rpow (by linarith : q + 1 ≠ 0), sub_zero]

private lemma intervalIntegrable_rpow_zero_half (q : ℝ) (hq : -1 < q) :
    IntervalIntegrable (fun v : ℝ => v ^ q) volume (0 : ℝ) (1 / 2) :=
  intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2) (r := q) hq

private lemma intervalIntegrable_Pfirst {p A : ℝ} (hp0 : 0 < p) :
    IntervalIntegrable (Pfirst p A) volume 0 (1 / 2) := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2) (r := p - 1)
      (by linarith)
  have h2 : IntervalIntegrable (fun u : ℝ => A * u ^ (p + 1)) volume 0 (1 / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2) (r := p + 1)
      (by linarith)).const_mul A
  change IntervalIntegrable (fun u : ℝ => u ^ (p - 1) - A * u ^ (p + 1)) volume 0 (1 / 2)
  exact h1.sub h2

private lemma intervalIntegrable_Psecond {p A : ℝ} (hp0 : 0 < p) :
    IntervalIntegrable (Psecond p A) volume 0 (1 / 2) := by
  have h0 : IntervalIntegrable (fun v : ℝ => v ^ p) volume (0 : ℝ) (1 / 2) :=
    intervalIntegrable_rpow_zero_half p (by linarith)
  have h1 : IntervalIntegrable (fun v : ℝ => v ^ (p + 1)) volume (0 : ℝ) (1 / 2) :=
    intervalIntegrable_rpow_zero_half (p + 1) (by linarith)
  have h2 : IntervalIntegrable (fun v : ℝ => (1 - A) * v ^ (p + 2)) volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_rpow_zero_half (p + 2) (by linarith)).const_mul (1 - A)
  have h3 : IntervalIntegrable (fun v : ℝ => (1 - A) * v ^ (p + 3)) volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_rpow_zero_half (p + 3) (by linarith)).const_mul (1 - A)
  have h4 : IntervalIntegrable (fun v : ℝ => A * v ^ (p + 4)) volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_rpow_zero_half (p + 4) (by linarith)).const_mul A
  have h5 : IntervalIntegrable (fun v : ℝ => A * v ^ (p + 5)) volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_rpow_zero_half (p + 5) (by linarith)).const_mul A
  change IntervalIntegrable (fun v : ℝ => v ^ p + v ^ (p + 1) + (1 - A) * v ^ (p + 2) +
    (1 - A) * v ^ (p + 3) - A * v ^ (p + 4) - A * v ^ (p + 5)) volume (0 : ℝ) (1 / 2)
  exact (((((h0.add h1).add h2).add h3).sub h4).sub h5)

private lemma integral_Pfirst {p A : ℝ} (hp0 : 0 < p) :
    ∫ u in (0 : ℝ)..(1 / 2), Pfirst p A u = Qfirst p A (1 / 2) := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume (0 : ℝ) (1 / 2) :=
    intervalIntegrable_rpow_zero_half (p - 1) (by linarith)
  have h2 : IntervalIntegrable (fun u : ℝ => A * u ^ (p + 1)) volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_rpow_zero_half (p + 1) (by linarith)).const_mul A
  show ∫ u in (0 : ℝ)..(1 / 2), (u ^ (p - 1) - A * u ^ (p + 1)) = Qfirst p A (1 / 2)
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_rpow_zero_half (by linarith : -1 < p - 1),
    integral_rpow_zero_half (by linarith : -1 < p + 1),
    show p - 1 + 1 = p by ring,
    show p + 1 + 1 = p + 2 by ring]
  dsimp [Qfirst]

private lemma integral_Psecond {p A : ℝ} (hp0 : 0 < p) :
    ∫ v in (0 : ℝ)..(1 / 2), Psecond p A v = Qsecond p A (1 / 2) := by
  have h0 : IntervalIntegrable (fun v : ℝ => v ^ p) volume (0 : ℝ) (1 / 2) :=
    intervalIntegrable_rpow_zero_half p (by linarith)
  have h1 : IntervalIntegrable (fun v : ℝ => v ^ (p + 1)) volume (0 : ℝ) (1 / 2) :=
    intervalIntegrable_rpow_zero_half (p + 1) (by linarith)
  have h2 : IntervalIntegrable (fun v : ℝ => (1 - A) * v ^ (p + 2)) volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_rpow_zero_half (p + 2) (by linarith)).const_mul (1 - A)
  have h3 : IntervalIntegrable (fun v : ℝ => (1 - A) * v ^ (p + 3)) volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_rpow_zero_half (p + 3) (by linarith)).const_mul (1 - A)
  have h4 : IntervalIntegrable (fun v : ℝ => A * v ^ (p + 4)) volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_rpow_zero_half (p + 4) (by linarith)).const_mul A
  have h5 : IntervalIntegrable (fun v : ℝ => A * v ^ (p + 5)) volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_rpow_zero_half (p + 5) (by linarith)).const_mul A
  have h012 : IntervalIntegrable (fun v : ℝ => v ^ p + v ^ (p + 1)) volume (0 : ℝ) (1 / 2) :=
    h0.add h1
  have h0123 : IntervalIntegrable
      (fun v : ℝ => v ^ p + v ^ (p + 1) + (1 - A) * v ^ (p + 2)) volume (0 : ℝ) (1 / 2) :=
    h012.add h2
  have h01234 : IntervalIntegrable
      (fun v : ℝ => v ^ p + v ^ (p + 1) + (1 - A) * v ^ (p + 2) +
        (1 - A) * v ^ (p + 3)) volume (0 : ℝ) (1 / 2) :=
    h0123.add h3
  have h012345 : IntervalIntegrable
      (fun v : ℝ => v ^ p + v ^ (p + 1) + (1 - A) * v ^ (p + 2) +
        (1 - A) * v ^ (p + 3) - A * v ^ (p + 4)) volume (0 : ℝ) (1 / 2) :=
    h01234.sub h4
  show ∫ v in (0 : ℝ)..(1 / 2), (v ^ p + v ^ (p + 1) + (1 - A) * v ^ (p + 2) +
    (1 - A) * v ^ (p + 3) - A * v ^ (p + 4) - A * v ^ (p + 5)) = Qsecond p A (1 / 2)
  rw [intervalIntegral.integral_sub h012345 h5, intervalIntegral.integral_sub h01234 h4,
    intervalIntegral.integral_add h0123 h3, intervalIntegral.integral_add h012 h2,
    intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow_zero_half (by linarith : -1 < p),
    integral_rpow_zero_half (by linarith : -1 < p + 1),
    integral_rpow_zero_half (by linarith : -1 < p + 2),
    integral_rpow_zero_half (by linarith : -1 < p + 3),
    integral_rpow_zero_half (by linarith : -1 < p + 4),
    integral_rpow_zero_half (by linarith : -1 < p + 5),
    show p + 1 + 1 = p + 2 by ring,
    show p + 2 + 1 = p + 3 by ring,
    show p + 3 + 1 = p + 4 by ring,
    show p + 4 + 1 = p + 5 by ring,
    show p + 5 + 1 = p + 6 by ring]
  dsimp [Qsecond]

private lemma integral_archKernel_ge_brackets {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Qfirst p (lpMainLobeSlope p) (1 / 2) + Qsecond p (lpMainLobeSlope p) (1 / 2) ≤
      ∫ u in (0 : ℝ)..1, archKernel p u := by
  let A := lpMainLobeSlope p
  have hG := archKernel_integrable hp0
  have hG_first : IntervalIntegrable (archKernel p) volume 0 (1 / 2) := by
    refine hG.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc le_rfl (by norm_num)
  have hG_second : IntervalIntegrable (archKernel p) volume (1 / 2) 1 := by
    refine hG.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) hG_first hG_second
  have hP1_int := intervalIntegrable_Pfirst (A := A) hp0
  have hP2_int := intervalIntegrable_Psecond (A := A) hp0
  have hmono1 : ∫ u in (0 : ℝ)..(1 / 2), Pfirst p A u ≤
      ∫ u in (0 : ℝ)..(1 / 2), archKernel p u := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2) hP1_int hG_first
    intro u hu
    exact archKernel_ge_first hp0 hp1 hu.1 hu.2
  have hGcomp : IntervalIntegrable (fun v : ℝ => archKernel p (1 - v)) volume 0 (1 / 2) := by
    have h := hG_second.comp_sub_left (1 : ℝ)
    have h' : IntervalIntegrable (fun v : ℝ => archKernel p (1 - v)) volume (1 / 2) 0 := by
      simpa [one_div, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
        show (1 : ℝ) - 1 = 0 by norm_num] using h
    exact h'.symm
  have hmono2 : ∫ v in (0 : ℝ)..(1 / 2), Psecond p A v ≤
      ∫ v in (0 : ℝ)..(1 / 2), archKernel p (1 - v) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2) hP2_int hGcomp
    intro v hv
    have hfact := Psecond_eq_factored (A := A) hp0 hv.1
    rw [← hfact]
    exact archKernel_one_sub_ge_second hp0 hp1 hv.1 hv.2
  have hsubst : ∫ v in (0 : ℝ)..(1 / 2), archKernel p (1 - v) =
      ∫ u in (1 / 2 : ℝ)..1, archKernel p u := by
    have h := intervalIntegral.integral_comp_sub_left (f := archKernel p) (d := 1)
      (a := (0 : ℝ)) (b := 1 / 2)
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h2 : (1 : ℝ) - 0 = 1 := by norm_num
    rw [h1, h2] at h
    exact h
  have hIntP1 : ∫ u in (0 : ℝ)..(1 / 2), Pfirst p A u = Qfirst p A (1 / 2) := by
    exact integral_Pfirst (A := A) hp0
  have hIntP2 : ∫ v in (0 : ℝ)..(1 / 2), Psecond p A v = Qsecond p A (1 / 2) := by
    exact integral_Psecond (A := A) hp0
  calc Qfirst p A (1 / 2) + Qsecond p A (1 / 2)
      = (∫ u in (0 : ℝ)..(1 / 2), Pfirst p A u) +
          (∫ v in (0 : ℝ)..(1 / 2), Psecond p A v) := by rw [hIntP1, hIntP2]
    _ ≤ (∫ u in (0 : ℝ)..(1 / 2), archKernel p u) +
          (∫ v in (0 : ℝ)..(1 / 2), archKernel p (1 - v)) := add_le_add hmono1 hmono2
    _ = (∫ u in (0 : ℝ)..(1 / 2), archKernel p u) +
          (∫ u in (1 / 2 : ℝ)..1, archKernel p u) := by rw [hsubst]
    _ = ∫ u in (0 : ℝ)..1, archKernel p u := hsplit

private lemma norm_dirichletKernelC_div_ge {B : ℕ} (hB : 2 ≤ B) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (B : ℝ) * Real.sin (Real.pi * u) / (Real.pi * u) ≤
      ‖dirichletKernelC B (u / (B : ℝ))‖ := by
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  set θ : ℝ := u / (B : ℝ) with hθdef
  have hθpos : 0 < θ := div_pos hu0 hBpos
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hθle : θ ≤ 1 / 2 := by
    rw [hθdef, div_le_iff₀ hBpos]
    linarith
  have hθpi : Real.pi * θ ≤ Real.pi / 2 := by
    have h := mul_le_mul_of_nonneg_left hθle Real.pi_pos.le
    linarith
  have hsinθpos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_mem_Ioo ⟨mul_pos Real.pi_pos hθpos, by linarith [hθpi, Real.pi_pos]⟩
  have harg : Real.pi * (B : ℝ) * θ = Real.pi * u := by
    rw [hθdef]
    calc Real.pi * (B : ℝ) * (u / (B : ℝ))
        = Real.pi * ((B : ℝ) * (u / (B : ℝ))) := by ring
      _ = Real.pi * u := by rw [mul_div_cancel₀ u hBne]
  have hnorm := norm_dirichletKernelC_eq_abs_sin_div (B := B) (θ := θ) hsinθpos.ne'
  rw [harg] at hnorm
  have hpiu_le : Real.pi * u ≤ Real.pi := by
    calc Real.pi * u ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hu1 Real.pi_pos.le
      _ = Real.pi := by ring
  have hsinpu : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hu0.le, hpiu_le⟩
  rw [hnorm, abs_div, abs_of_pos hsinθpos, abs_of_nonneg hsinpu]
  have hsinθ_le : Real.sin (Real.pi * θ) ≤ Real.pi * u / (B : ℝ) :=
    calc Real.sin (Real.pi * θ) ≤ Real.pi * θ :=
          Real.sin_le (le_of_lt (mul_pos Real.pi_pos hθpos))
      _ = Real.pi * u / (B : ℝ) := by rw [hθdef, mul_div_assoc']
  have hden1 : 0 < Real.pi * u := mul_pos Real.pi_pos hu0
  rw [div_le_div_iff₀ hden1 hsinθpos]
  calc (B : ℝ) * Real.sin (Real.pi * u) * Real.sin (Real.pi * θ)
      = Real.sin (Real.pi * u) * ((B : ℝ) * Real.sin (Real.pi * θ)) := by ring
    _ ≤ Real.sin (Real.pi * u) * (Real.pi * u) := by
        apply mul_le_mul_of_nonneg_left _ hsinpu
        calc (B : ℝ) * Real.sin (Real.pi * θ) ≤ (B : ℝ) * (Real.pi * u / (B : ℝ)) :=
              mul_le_mul_of_nonneg_left hsinθ_le hBpos.le
          _ = Real.pi * u := mul_div_cancel₀ (Real.pi * u) hBne

private lemma main_lobe_integral_ge {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    lpMainLobeSharp p ≤
      2 * ∫ θ in (0 : ℝ)..(1 / (B : ℝ)),
        ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) := by
  let F : ℝ → ℝ := fun θ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)
  let A := lpMainLobeSlope p
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  have hscale : ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ =
      (1 / (B : ℝ)) * ∫ u in (0 : ℝ)..1, F (u / (B : ℝ)) := by
    have h := intervalIntegral.integral_comp_div (f := F) (c := (B : ℝ))
      (a := (0 : ℝ)) (b := 1) hBne
    have h' : ∫ u in (0 : ℝ)..1, F (u / (B : ℝ)) =
        (B : ℝ) * ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ := by
      simpa [smul_eq_mul] using h
    rw [h']
    field_simp [hBne]
  have hF_lower : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      archKernel p u ≤ (1 / (B : ℝ)) * F (u / (B : ℝ)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hθpos : 0 < u / (B : ℝ) := div_pos hu0 hBpos
    have hnorm := norm_dirichletKernelC_div_ge (B := B) hB hu0 hu1
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * u) :=
      Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith [hu1, Real.pi_pos]⟩
    have hbase_nonneg : 0 ≤ (B : ℝ) * Real.sin (Real.pi * u) / (Real.pi * u) := by
      apply div_nonneg
      · exact mul_nonneg hBpos.le hsin_nonneg
      · positivity
    have hpow := Real.rpow_le_rpow hbase_nonneg hnorm hp0.le
    have hmult := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt hθpos) (p - 1))
    have habs : |u / (B : ℝ)| = u / (B : ℝ) := abs_of_pos hθpos
    have hF_eq : F (u / (B : ℝ)) =
        ‖dirichletKernelC B (u / (B : ℝ))‖ ^ p * (u / (B : ℝ)) ^ (p - 1) := by
      dsimp [F]
      rw [habs]
    have hBp_pos : 0 < (B : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hBpos _
    have hup_pos : 0 < u ^ p := Real.rpow_pos_of_pos hu0 _
    have hpip_pos : 0 < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos _
    have hBratio : (B : ℝ) ^ p / (B : ℝ) ^ (p - 1) = (B : ℝ) := by
      rw [← Real.rpow_sub hBpos p (p - 1)]
      have h1 : p - (p - 1) = 1 := by ring
      rw [h1, Real.rpow_one]
    have huratio : u ^ (p - 1) / u ^ p = u⁻¹ := by
      rw [← Real.rpow_sub hu0 (p - 1) p]
      have h1 : (p - 1) - p = -1 := by ring
      rw [h1, show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg hu0.le (1 : ℝ),
        Real.rpow_one]
    have halg : (1 / (B : ℝ)) *
        (((B : ℝ) * Real.sin (Real.pi * u) / (Real.pi * u)) ^ p *
          (u / (B : ℝ)) ^ (p - 1)) = archKernel p u := by
      dsimp [archKernel]
      rw [Real.div_rpow (mul_nonneg hBpos.le hsin_nonneg) (by positivity : (0 : ℝ) ≤ Real.pi * u),
        Real.mul_rpow hBpos.le hsin_nonneg,
        Real.mul_rpow Real.pi_pos.le hu0.le,
        Real.div_rpow hu0.le hBpos.le]
      calc (1 / (B : ℝ)) *
            ((B : ℝ) ^ p * Real.sin (Real.pi * u) ^ p / (Real.pi ^ p * u ^ p) *
              (u ^ (p - 1) / (B : ℝ) ^ (p - 1)))
          = ((B : ℝ) ^ p / (B : ℝ) ^ (p - 1) / (B : ℝ)) *
              (Real.sin (Real.pi * u) ^ p / Real.pi ^ p) * (u ^ (p - 1) / u ^ p) := by
            field_simp [hBp_pos.ne', hup_pos.ne', hpip_pos.ne', hBne, hu0.ne']
        _ = ((B : ℝ) / (B : ℝ)) *
              (Real.sin (Real.pi * u) ^ p / Real.pi ^ p) * u⁻¹ := by rw [hBratio, huratio]
        _ = Real.sin (Real.pi * u) ^ p / (Real.pi ^ p * u) := by
            field_simp [hBne, hpip_pos.ne', hu0.ne']
    have hstep : archKernel p u ≤ (1 / (B : ℝ)) * F (u / (B : ℝ)) := by
      rw [hF_eq, ← halg]
      exact mul_le_mul_of_nonneg_left hmult (show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity)
    exact hstep
  have hFbase : IntervalIntegrable F volume 0 (1 / (B : ℝ)) :=
    intervalIntegrable_weighted_dirichlet (B := B) hp0 0 (1 / (B : ℝ))
  have hFcomp0 : IntervalIntegrable (fun u : ℝ => F ((1 / (B : ℝ)) * u)) volume 0 1 := by
    have h := hFbase.comp_mul_left (c := 1 / (B : ℝ))
    have hcne : (1 / (B : ℝ)) ≠ 0 := by positivity
    simpa [hcne, inv_mul_cancel₀ hBne] using h
  have hFcomp_int : IntervalIntegrable (fun u : ℝ => (1 / (B : ℝ)) * F (u / (B : ℝ)))
      volume 0 1 := by
    have h := hFcomp0.const_mul (1 / (B : ℝ))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hIntG := archKernel_integrable hp0
  have hmono : ∫ u in (0 : ℝ)..1, archKernel p u ≤
      ∫ u in (0 : ℝ)..1, (1 / (B : ℝ)) * F (u / (B : ℝ)) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hIntG hFcomp_int
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | hpos
    · subst h0
      have hp1n : p - 1 ≠ 0 := by linarith
      simp [archKernel, F, Real.zero_rpow hp0.ne', Real.zero_rpow hp1n]
    · exact hF_lower u ⟨hpos, hu.2⟩
  have hIntValue : ∫ u in (0 : ℝ)..1, (1 / (B : ℝ)) * F (u / (B : ℝ)) =
      ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ := by
    rw [intervalIntegral.integral_const_mul, ← hscale]
  have hbrackets := integral_archKernel_ge_brackets hp0 hp1
  calc lpMainLobeSharp p
      = 2 * (Qfirst p A (1 / 2) + Qsecond p A (1 / 2)) := by
          dsimp [lpMainLobeSharp, A, Qfirst, Qsecond]
    _ ≤ 2 * ∫ u in (0 : ℝ)..1, archKernel p u := by linarith [hbrackets]
    _ ≤ 2 * ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ := by
          have h' : ∫ u in (0 : ℝ)..1, archKernel p u ≤
              ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ := by
            calc ∫ u in (0 : ℝ)..1, archKernel p u
                ≤ ∫ u in (0 : ℝ)..1, (1 / (B : ℝ)) * F (u / (B : ℝ)) := hmono
              _ = ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ := hIntValue
          linarith

/-! ## Side lobes and sharp Dirichlet bound -/

private lemma continuous_sin_pi_rpow {p : ℝ} (hp0 : 0 < p) :
    Continuous (fun u : ℝ => (Real.sin (Real.pi * u)) ^ p) := by
  have h1 : Continuous (fun u : ℝ => Real.sin (Real.pi * u)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [continuous_iff_continuousAt]
  intro t
  exact h1.continuousAt.rpow continuousAt_const (Or.inr hp0)

private lemma inv_add_inv_ge {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    2 / (k + 1 / 2) ≤ 1 / (k + v) + 1 / (k + 1 - v) := by
  have h1 : 0 < k + v := by linarith
  have h2 : 0 < k + 1 - v := by linarith
  have h3 : 0 < k + 1 / 2 := by linarith
  have hsum : 1 / (k + v) + 1 / (k + 1 - v) =
      (2 * k + 1) / ((k + v) * (k + 1 - v)) := by
    field_simp [h1.ne', h2.ne']
    ring
  rw [hsum, div_le_div_iff₀ h3 (mul_pos h1 h2)]
  have hR : (2 * k + 1) * (k + 1 / 2) = 2 * (k + 1 / 2) ^ 2 := by ring
  rw [hR]
  have hprod : (k + v) * (k + 1 - v) ≤ (k + 1 / 2) ^ 2 := by
    nlinarith [sq_nonneg (v - 1 / 2)]
  nlinarith [hprod]

private lemma integral_sin_div_add_ge {p : ℝ} (hp0 : 0 < p) {k : ℝ} (hk : 0 < k) :
    lpWallisArch p / (k + 1 / 2) ≤
      ∫ u in (0 : ℝ)..1, (Real.sin (Real.pi * u)) ^ p / (k + u) := by
  let H : ℝ → ℝ := fun u => (Real.sin (Real.pi * u)) ^ p / (k + u)
  have hHcont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := by
    apply ContinuousOn.div (continuous_sin_pi_rpow hp0).continuousOn
      (continuous_const.add continuous_id).continuousOn
    intro u hu
    exact ne_of_gt (by linarith [hk, hu.1] : 0 < k + u)
  have hH_uIcc : ContinuousOn H (Set.uIcc (0 : ℝ) 1) := by
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hH01 : IntervalIntegrable H volume 0 1 := hH_uIcc.intervalIntegrable (μ := volume)
  have hH_first : IntervalIntegrable H volume 0 (1 / 2) := hH01.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc le_rfl (by norm_num))
  have hH_second : IntervalIntegrable H volume (1 / 2) 1 := hH01.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) hH_first hH_second
  have hH_comp : IntervalIntegrable (fun v : ℝ => H (1 - v)) volume 0 (1 / 2) := by
    have h := hH_second.comp_sub_left (1 : ℝ)
    have h' : IntervalIntegrable (fun v : ℝ => H (1 - v)) volume (1 / 2) 0 := by
      simpa [one_div, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
        show (1 : ℝ) - 1 = 0 by norm_num] using h
    exact h'.symm
  have hHsum_int : IntervalIntegrable (fun v : ℝ => H v + H (1 - v)) volume 0 (1 / 2) :=
    hH_first.add hH_comp
  have hsin_cont : ContinuousOn (fun v : ℝ => (2 / (k + 1 / 2)) * Real.sin (Real.pi * v) ^ p)
      (Set.uIcc (0 : ℝ) (1 / 2)) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcont1 : ContinuousOn (fun v : ℝ => Real.sin (Real.pi * v) ^ p) (Set.Icc (0 : ℝ) 1) :=
      (continuous_sin_pi_rpow hp0).continuousOn
    exact continuousOn_const.mul (hcont1.mono (by
      intro v hv
      exact ⟨hv.1, by linarith [hv.2]⟩))
  have hsin_int : IntervalIntegrable
      (fun v : ℝ => (2 / (k + 1 / 2)) * Real.sin (Real.pi * v) ^ p) volume 0 (1 / 2) :=
    hsin_cont.intervalIntegrable (μ := volume)
  have hpt : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 2),
      (2 / (k + 1 / 2)) * (Real.sin (Real.pi * v)) ^ p ≤ H v + H (1 - v) := by
    intro v hv
    have hinv := inv_add_inv_ge hk hv.1 hv.2
    have hsin0 : 0 ≤ Real.sin (Real.pi * v) :=
      Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hv.1,
        by
          have h := mul_le_mul_of_nonneg_left hv.2 Real.pi_pos.le
          linarith [h, Real.pi_pos]⟩
    have hsp : 0 ≤ (Real.sin (Real.pi * v)) ^ p := Real.rpow_nonneg hsin0 p
    have hmul := mul_le_mul_of_nonneg_left hinv hsp
    have hsin_eq : Real.sin (Real.pi * (1 - v)) = Real.sin (Real.pi * v) := by
      have harg : Real.pi * (1 - v) = Real.pi - Real.pi * v := by ring
      rw [harg, Real.sin_pi_sub]
    have hH1 : H v = (Real.sin (Real.pi * v)) ^ p / (k + v) := rfl
    have hH2 : H (1 - v) = (Real.sin (Real.pi * v)) ^ p / (k + 1 - v) := by
      dsimp [H]
      rw [hsin_eq]
      ring_nf
    rw [hH1, hH2]
    calc (2 / (k + 1 / 2)) * (Real.sin (Real.pi * v)) ^ p
        = (Real.sin (Real.pi * v)) ^ p * (2 / (k + 1 / 2)) := by ring
      _ ≤ (Real.sin (Real.pi * v)) ^ p * (1 / (k + v) + 1 / (k + 1 - v)) := hmul
      _ = (Real.sin (Real.pi * v)) ^ p / (k + v) +
            (Real.sin (Real.pi * v)) ^ p / (k + 1 - v) := by ring
  have hmono : ∫ v in (0 : ℝ)..(1 / 2),
        (2 / (k + 1 / 2)) * Real.sin (Real.pi * v) ^ p ≤
      ∫ v in (0 : ℝ)..(1 / 2), (H v + H (1 - v)) :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2) hsin_int hHsum_int hpt
  have hsin_integral : ∫ v in (0 : ℝ)..(1 / 2),
        (2 / (k + 1 / 2)) * Real.sin (Real.pi * v) ^ p =
      (2 / (k + 1 / 2)) * ∫ v in (0 : ℝ)..(1 / 2), Real.sin (Real.pi * v) ^ p := by
    rw [intervalIntegral.integral_const_mul]
  have hhalf_wallis : 2 * ∫ v in (0 : ℝ)..(1 / 2), Real.sin (Real.pi * v) ^ p =
      lpWallisArch p := by
    have h := integral_sin_pi_mul_rpow p
    have hscale : ∫ v in (0 : ℝ)..(1 / 2), Real.sin (Real.pi * v) ^ p =
        Real.pi⁻¹ * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ p := by
      have hh := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1 / 2)
        (c := Real.pi) (f := fun t : ℝ => Real.sin t ^ p) Real.pi_ne_zero
      have hpi_half : Real.pi * (2⁻¹ : ℝ) = Real.pi / 2 := by ring
      simpa [smul_eq_mul, mul_zero, one_div, hpi_half] using hh
    have hpi := integral_sin_pow_pi_eq_two_mul hp0
    rw [integral_sin_pi_rpow_eq_wallis hp0] at h
    rw [hpi] at h
    rw [hscale]
    linarith
  have hH_add : ∫ v in (0 : ℝ)..(1 / 2), (H v + H (1 - v)) =
      (∫ v in (0 : ℝ)..(1 / 2), H v) + ∫ v in (0 : ℝ)..(1 / 2), H (1 - v) := by
    rw [intervalIntegral.integral_add hH_first hH_comp]
  have hH_sub : ∫ v in (0 : ℝ)..(1 / 2), H (1 - v) = ∫ u in (1 / 2 : ℝ)..1, H u := by
    have h := intervalIntegral.integral_comp_sub_left (f := H) (d := 1)
      (a := (0 : ℝ)) (b := 1 / 2)
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h2 : (1 : ℝ) - 0 = 1 := by norm_num
    rw [h1, h2] at h
    exact h
  have hfinal : (2 / (k + 1 / 2)) * ∫ v in (0 : ℝ)..(1 / 2),
        Real.sin (Real.pi * v) ^ p ≤ ∫ u in (0 : ℝ)..1, H u := by
    rw [← hsin_integral]
    calc ∫ v in (0 : ℝ)..(1 / 2),
            (2 / (k + 1 / 2)) * Real.sin (Real.pi * v) ^ p
        ≤ ∫ v in (0 : ℝ)..(1 / 2), (H v + H (1 - v)) := hmono
      _ = ∫ u in (0 : ℝ)..1, H u := by rw [hH_add, hH_sub]; exact hsplit
  have hL : (2 / (k + 1 / 2)) * ∫ v in (0 : ℝ)..(1 / 2),
        Real.sin (Real.pi * v) ^ p = lpWallisArch p / (k + 1 / 2) := by
    calc (2 / (k + 1 / 2)) * (∫ v in (0 : ℝ)..(1 / 2), Real.sin (Real.pi * v) ^ p)
        = (1 / (k + 1 / 2)) * (2 * ∫ v in (0 : ℝ)..(1 / 2),
            Real.sin (Real.pi * v) ^ p) := by ring
      _ = (1 / (k + 1 / 2)) * lpWallisArch p := by rw [hhalf_wallis]
      _ = lpWallisArch p / (k + 1 / 2) := by ring
  change lpWallisArch p / (k + 1 / 2) ≤ ∫ u in (0 : ℝ)..1, H u
  rw [← hL]
  exact hfinal

private lemma side_lobe_interval_ge {B k : ℕ} (hB : 2 ≤ B) (hk1 : 1 ≤ k)
    (hk2 : k ≤ B / 2 - 1) {p : ℝ} (hp0 : 0 < p) :
    (lpWallisArch p / Real.pi ^ p) * (1 / ((k : ℝ) + 1 / 2)) ≤
      ∫ θ in ((k : ℝ) / (B : ℝ))..(((k : ℝ) + 1) / (B : ℝ)),
        ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) := by
  let F : ℝ → ℝ := fun θ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hscale : ∫ θ in ((k : ℝ) / (B : ℝ))..(((k : ℝ) + 1) / (B : ℝ)), F θ =
      (1 / (B : ℝ)) * ∫ u in (0 : ℝ)..1, F ((k : ℝ) / (B : ℝ) + u / (B : ℝ)) := by
    have h := intervalIntegral.inv_mul_integral_comp_add_div (f := F) (c := (B : ℝ))
      (d := (k : ℝ) / (B : ℝ)) (a := (0 : ℝ)) (b := 1)
    have h1 : (k : ℝ) / (B : ℝ) + 0 / (B : ℝ) = (k : ℝ) / (B : ℝ) := by ring
    have h2 : (k : ℝ) / (B : ℝ) + 1 / (B : ℝ) = ((k : ℝ) + 1) / (B : ℝ) := by
      rw [← add_div]
    rw [h1, h2] at h
    have hinv : (B : ℝ)⁻¹ = 1 / (B : ℝ) := by rw [one_div]
    rw [← h, hinv]
  have h2k : 2 * (k + 1) ≤ B := by omega
  have hpt_lower : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * ((k : ℝ) + u)) ≤
        (1 / (B : ℝ)) * F ((k : ℝ) / (B : ℝ) + u / (B : ℝ)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    set X : ℝ := (k : ℝ) + u with hXdef
    have hXpos : 0 < X := by linarith
    set θ : ℝ := (k : ℝ) / (B : ℝ) + u / (B : ℝ) with hθdef
    have hθ_eq : θ = X / (B : ℝ) := by
      rw [hθdef, hXdef, add_div]
    have hθpos : 0 < θ := by rw [hθ_eq]; exact div_pos hXpos hBpos
    have hθle : θ ≤ 1 / 2 := by
      rw [hθ_eq, div_le_iff₀ hBpos]
      have h2 : (2 : ℝ) * ((k : ℝ) + 1) ≤ (B : ℝ) := by exact_mod_cast h2k
      have hnat : ((k : ℝ) + 1) ≤ (B : ℝ) / 2 := by linarith
      linarith
    have hθpi : Real.pi * θ ≤ Real.pi / 2 := by
      have h := mul_le_mul_of_nonneg_left hθle Real.pi_pos.le
      linarith
    have hsinθpos : 0 < Real.sin (Real.pi * θ) :=
      Real.sin_pos_of_mem_Ioo ⟨mul_pos Real.pi_pos hθpos, by linarith [hθpi, Real.pi_pos]⟩
    have harg : Real.pi * (B : ℝ) * θ = Real.pi * X := by
      rw [hθ_eq]
      calc Real.pi * (B : ℝ) * (X / (B : ℝ))
          = Real.pi * ((B : ℝ) * (X / (B : ℝ))) := by ring
        _ = Real.pi * X := by rw [mul_div_cancel₀ X hBne]
    have hnorm := norm_dirichletKernelC_eq_abs_sin_div (B := B) (θ := θ) hsinθpos.ne'
    rw [harg] at hnorm
    have hpiu_le : Real.pi * u ≤ Real.pi := by
      calc Real.pi * u ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hu1 Real.pi_pos.le
        _ = Real.pi := by ring
    have hsinu0 : 0 ≤ Real.sin (Real.pi * u) :=
      Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hu0.le, hpiu_le⟩
    have hsinX_abs : |Real.sin (Real.pi * X)| = Real.sin (Real.pi * u) := by
      have hXeq : Real.pi * X = Real.pi * u + (k : ℝ) * Real.pi := by rw [hXdef]; ring
      rw [hXeq, Real.sin_add_nat_mul_pi]
      rw [abs_mul, abs_of_nonneg hsinu0]
      have habs1 : |((-1 : ℝ) ^ k)| = 1 := by rw [abs_pow]; norm_num
      rw [habs1, one_mul]
    have hsinθ_le : Real.sin (Real.pi * θ) ≤ Real.pi * X / (B : ℝ) :=
      calc Real.sin (Real.pi * θ) ≤ Real.pi * θ :=
            Real.sin_le (le_of_lt (mul_pos Real.pi_pos hθpos))
        _ = Real.pi * X / (B : ℝ) := by rw [hθ_eq, mul_div_assoc']
    have hden1 : 0 < Real.pi * X := mul_pos Real.pi_pos hXpos
    have hnorm_ge : (B : ℝ) * Real.sin (Real.pi * u) / (Real.pi * X) ≤
        ‖dirichletKernelC B θ‖ := by
      rw [hnorm, abs_div, abs_of_pos hsinθpos, hsinX_abs]
      rw [div_le_div_iff₀ hden1 hsinθpos]
      calc (B : ℝ) * Real.sin (Real.pi * u) * Real.sin (Real.pi * θ)
          = Real.sin (Real.pi * u) * ((B : ℝ) * Real.sin (Real.pi * θ)) := by ring
        _ ≤ Real.sin (Real.pi * u) * (Real.pi * X) := by
            apply mul_le_mul_of_nonneg_left _ hsinu0
            calc (B : ℝ) * Real.sin (Real.pi * θ) ≤ (B : ℝ) * (Real.pi * X / (B : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsinθ_le hBpos.le
              _ = Real.pi * X := mul_div_cancel₀ (Real.pi * X) hBne
    have hbase_nonneg : 0 ≤ (B : ℝ) * Real.sin (Real.pi * u) / (Real.pi * X) :=
      div_nonneg (mul_nonneg hBpos.le hsinu0) (by positivity)
    have hpow := Real.rpow_le_rpow hbase_nonneg hnorm_ge hp0.le
    have hmult := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt hθpos) (p - 1))
    have hθabs : F θ = ‖dirichletKernelC B θ‖ ^ p * θ ^ (p - 1) := by
      dsimp [F]; rw [abs_of_pos hθpos]
    have hXpow_pos : 0 < X ^ p := Real.rpow_pos_of_pos hXpos p
    have hBp_pos : 0 < (B : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hBpos _
    have hpip_pos : 0 < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos p
    have hBratio : (B : ℝ) ^ p / (B : ℝ) ^ (p - 1) = (B : ℝ) := by
      rw [← Real.rpow_sub hBpos p (p - 1)]
      have h1 : p - (p - 1) = 1 := by ring
      rw [h1, Real.rpow_one]
    have hXratio : X ^ (p - 1) / X ^ p = X⁻¹ := by
      rw [← Real.rpow_sub hXpos (p - 1) p]
      have h1 : (p - 1) - p = -1 := by ring
      rw [h1, show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg hXpos.le (1 : ℝ),
        Real.rpow_one]
    have halg : (1 / (B : ℝ)) *
        (((B : ℝ) * Real.sin (Real.pi * u) / (Real.pi * X)) ^ p * (X / (B : ℝ)) ^ (p - 1)) =
        Real.sin (Real.pi * u) ^ p / (Real.pi ^ p * X) := by
      rw [Real.div_rpow (mul_nonneg hBpos.le hsinu0) (by positivity : (0 : ℝ) ≤ Real.pi * X),
        Real.mul_rpow hBpos.le hsinu0,
        Real.mul_rpow Real.pi_pos.le hXpos.le,
        Real.div_rpow hXpos.le hBpos.le]
      calc (1 / (B : ℝ)) *
            ((B : ℝ) ^ p * Real.sin (Real.pi * u) ^ p / (Real.pi ^ p * X ^ p) *
              (X ^ (p - 1) / (B : ℝ) ^ (p - 1)))
          = ((B : ℝ) ^ p / (B : ℝ) ^ (p - 1) / (B : ℝ)) *
              (Real.sin (Real.pi * u) ^ p / Real.pi ^ p) * (X ^ (p - 1) / X ^ p) := by
            field_simp [hBp_pos.ne', hXpow_pos.ne', hpip_pos.ne', hBne, hXpos.ne']
        _ = ((B : ℝ) / (B : ℝ)) * (Real.sin (Real.pi * u) ^ p / Real.pi ^ p) * X⁻¹ := by
            rw [hBratio, hXratio]
        _ = Real.sin (Real.pi * u) ^ p / (Real.pi ^ p * X) := by
            field_simp [hBne, hpip_pos.ne', hXpos.ne']
    have hstep : Real.sin (Real.pi * u) ^ p / (Real.pi ^ p * X) ≤
        (1 / (B : ℝ)) * F θ := by
      have hFθ' : (1 / (B : ℝ)) * F θ =
          (1 / (B : ℝ)) * (‖dirichletKernelC B θ‖ ^ p * θ ^ (p - 1)) := by
        rw [hθabs]
      rw [hθ_eq] at hmult
      rw [hFθ', hθ_eq, ← halg]
      exact mul_le_mul_of_nonneg_left hmult (show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity)
    rw [hθdef, hXdef] at hstep
    exact hstep
  have hF_cont_pos : ContinuousOn F (Set.Ioi (0 : ℝ)) := by
    have h1 : Continuous (fun θ : ℝ => ‖dirichletKernelC B θ‖ ^ p) := by
      rw [continuous_iff_continuousAt]
      intro θ
      exact ((continuous_dirichletKernelC B).norm.continuousAt).rpow continuousAt_const
        (Or.inr hp0)
    have h2 : ContinuousOn (fun θ : ℝ => |θ| ^ (p - 1)) (Set.Ioi (0 : ℝ)) :=
      continuous_abs.continuousOn.rpow continuousOn_const
        (fun θ hθ => Or.inl (abs_ne_zero.mpr (ne_of_gt hθ)))
    dsimp [F]
    exact h1.continuousOn.mul h2
  have hcomp_cont : ContinuousOn (fun u : ℝ => F ((k : ℝ) / (B : ℝ) + u / (B : ℝ)))
      (Set.Icc (0 : ℝ) 1) := by
    have haff : Continuous (fun u : ℝ => (k : ℝ) / (B : ℝ) + u / (B : ℝ)) :=
      continuous_const.add (continuous_id.div_const (B : ℝ))
    refine hF_cont_pos.comp haff.continuousOn ?_
    intro u hu
    have hku : (0 : ℝ) < (k : ℝ) / (B : ℝ) := div_pos hkposR hBpos
    have huB : 0 ≤ u / (B : ℝ) := div_nonneg hu.1 hBpos.le
    exact add_pos_of_pos_of_nonneg hku huB
  have hcomp_uIcc : ContinuousOn (fun u : ℝ => F ((k : ℝ) / (B : ℝ) + u / (B : ℝ)))
      (Set.uIcc (0 : ℝ) 1) := by
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcomp_int : IntervalIntegrable
      (fun u : ℝ => (1 / (B : ℝ)) * F ((k : ℝ) / (B : ℝ) + u / (B : ℝ))) volume 0 1 :=
    (hcomp_uIcc.intervalIntegrable (μ := volume)).const_mul (1 / (B : ℝ))
  have hdencont : Continuous (fun u : ℝ => Real.pi ^ p * ((k : ℝ) + u)) :=
    continuous_const.mul (continuous_const.add continuous_id)
  have hsinp_cont : ContinuousOn
      (fun u : ℝ => (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * ((k : ℝ) + u)))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply ContinuousOn.div (continuous_sin_pi_rpow hp0).continuousOn hdencont.continuousOn
    intro u hu
    have hpi_ne : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos p).ne'
    have hku : (k : ℝ) + u ≠ 0 := by linarith [hkposR, hu.1]
    exact mul_ne_zero hpi_ne hku
  have hsinp_int : IntervalIntegrable
      (fun u : ℝ => (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * ((k : ℝ) + u))) volume 0 1 :=
    hsinp_cont.intervalIntegrable (μ := volume)
  have hmono : ∫ u in (0 : ℝ)..1,
        (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * ((k : ℝ) + u)) ≤
      ∫ u in (0 : ℝ)..1,
        (1 / (B : ℝ)) * F ((k : ℝ) / (B : ℝ) + u / (B : ℝ)) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hsinp_int hcomp_int
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | hpos
    · subst h0
      have hzero : (Real.sin (Real.pi * 0)) ^ p / (Real.pi ^ p * ((k : ℝ) + 0)) = 0 := by
        simp [Real.zero_rpow hp0.ne']
      rw [hzero]
      exact mul_nonneg (by positivity) (by
        dsimp [F]
        exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
          (Real.rpow_nonneg (abs_nonneg _) (p - 1)))
    · exact hpt_lower u ⟨hpos, hu.2⟩
  have hfactor : ∫ u in (0 : ℝ)..1,
        (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * ((k : ℝ) + u)) =
      (Real.pi ^ p)⁻¹ * ∫ u in (0 : ℝ)..1,
        (Real.sin (Real.pi * u)) ^ p / ((k : ℝ) + u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    have hpi_ne : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos p).ne'
    field_simp [hpi_ne]
  calc (lpWallisArch p / Real.pi ^ p) * (1 / ((k : ℝ) + 1 / 2))
      = (Real.pi ^ p)⁻¹ * (lpWallisArch p / ((k : ℝ) + 1 / 2)) := by
        have hpi_ne : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos p).ne'
        field_simp [hpi_ne]
    _ ≤ (Real.pi ^ p)⁻¹ * ∫ u in (0 : ℝ)..1,
          (Real.sin (Real.pi * u)) ^ p / ((k : ℝ) + u) := by
        exact mul_le_mul_of_nonneg_left (integral_sin_div_add_ge hp0 hkposR) (by positivity)
    _ = ∫ u in (0 : ℝ)..1,
          (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * ((k : ℝ) + u)) := hfactor.symm
    _ ≤ ∫ u in (0 : ℝ)..1,
          (1 / (B : ℝ)) * F ((k : ℝ) / (B : ℝ) + u / (B : ℝ)) := hmono
    _ = ∫ θ in ((k : ℝ) / (B : ℝ))..(((k : ℝ) + 1) / (B : ℝ)), F θ := by
        rw [intervalIntegral.integral_const_mul]
        exact hscale.symm

theorem dirichlet_weighted_lp_sharp_ge {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    lpDirichletLowerSharp B p ≤
      ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) := by
  let F : ℝ → ℝ := fun θ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)
  change lpDirichletLowerSharp B p ≤
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), F θ
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hF_nonneg : ∀ θ : ℝ, 0 ≤ F θ := fun θ =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) (p - 1))
  have hFint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b =>
    intervalIntegrable_weighted_dirichlet (B := B) hp0 a b
  have hneg : ∫ θ in (-(1 / 2) : ℝ)..0, F θ = ∫ θ in (0 : ℝ)..(1 / 2), F θ := by
    have h := intervalIntegral.integral_comp_neg (f := F) (a := (0 : ℝ)) (b := 1 / 2)
    have hfn : (fun x : ℝ => F (-x)) = fun x : ℝ => F x := by
      funext x
      dsimp [F]
      rw [norm_dirichletKernelC_neg, abs_neg]
    rw [hfn, neg_zero] at h
    exact h.symm
  have hIcc : ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), F θ =
      ∫ θ in (-(1 / 2) : ℝ)..(1 / 2), F θ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)]
  have hsym : ∫ θ in (-(1 / 2) : ℝ)..(1 / 2), F θ = 2 * ∫ θ in (0 : ℝ)..(1 / 2), F θ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hFint (-(1 / 2) : ℝ) 0) (hFint 0 (1 / 2))
    linarith [hsplit, hneg]
  have hsplit2 : ∫ θ in (0 : ℝ)..(1 / 2), F θ =
      (∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ) +
        ∫ θ in (1 / (B : ℝ))..(1 / 2), F θ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hFint 0 (1 / (B : ℝ))) (hFint (1 / (B : ℝ)) (1 / 2))
    linarith [hsplit]
  have hmain := main_lobe_integral_ge (B := B) hB hp0 hp1
  have hM : (1 : ℕ) ≤ B / 2 := by omega
  have hside_sum : ∑ k ∈ Finset.Icc 1 (B / 2 - 1),
        (lpWallisArch p / Real.pi ^ p) * (1 / ((k : ℝ) + 1 / 2)) ≤
      ∑ k ∈ Finset.Icc 1 (B / 2 - 1),
        ∫ θ in ((k : ℝ) / (B : ℝ))..(((k : ℝ) + 1) / (B : ℝ)), F θ := by
    apply Finset.sum_le_sum
    intro k hk
    exact side_lobe_interval_ge hB (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hp0
  have hsum_eq : ∑ k ∈ Finset.Icc 1 (B / 2 - 1),
        ∫ θ in ((k : ℝ) / (B : ℝ))..(((k : ℝ) + 1) / (B : ℝ)), F θ =
      ∫ θ in ((1 : ℝ) / (B : ℝ))..(((B / 2 : ℕ) : ℝ) / (B : ℝ)), F θ := by
    have hIco : Finset.Ico 1 (B / 2) = Finset.Icc 1 (B / 2 - 1) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [← hIco]
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := F) (μ := volume)
      (a := fun k : ℕ => (k : ℝ) / (B : ℝ)) (m := 1) (n := B / 2) hM (by
        intro k _
        exact hFint _ _)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hMle : ((B / 2 : ℕ) : ℝ) / (B : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hBpos]
    have h2 : (2 : ℝ) * ((B / 2 : ℕ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (by omega : 2 * (B / 2) ≤ B)
    linarith
  have htail_split : ∫ θ in (1 / (B : ℝ))..(1 / 2), F θ =
      (∫ θ in (1 / (B : ℝ))..(((B / 2 : ℕ) : ℝ) / (B : ℝ)), F θ) +
        ∫ θ in (((B / 2 : ℕ) : ℝ) / (B : ℝ))..(1 / 2), F θ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hFint (1 / (B : ℝ)) (((B / 2 : ℕ) : ℝ) / (B : ℝ)))
      (hFint (((B / 2 : ℕ) : ℝ) / (B : ℝ)) (1 / 2))
    linarith [hsplit]
  have htail_nonneg : 0 ≤ ∫ θ in (((B / 2 : ℕ) : ℝ) / (B : ℝ))..(1 / 2), F θ :=
    intervalIntegral.integral_nonneg hMle (fun θ _ => hF_nonneg θ)
  have htail_ge : ∫ θ in (1 / (B : ℝ))..(((B / 2 : ℕ) : ℝ) / (B : ℝ)), F θ ≤
      ∫ θ in (1 / (B : ℝ))..(1 / 2), F θ := by linarith [htail_split, htail_nonneg]
  have hsum_factored : ∑ k ∈ Finset.Icc 1 (B / 2 - 1),
        (lpWallisArch p / Real.pi ^ p) * (1 / ((k : ℝ) + 1 / 2)) =
      (lpWallisArch p / Real.pi ^ p) *
        ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 / ((k : ℝ) + 1 / 2)) := by
    rw [Finset.mul_sum]
  have hside_ge : (lpWallisArch p / Real.pi ^ p) *
        ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 / ((k : ℝ) + 1 / 2)) ≤
      ∫ θ in (1 / (B : ℝ))..(1 / 2), F θ := by
    calc (lpWallisArch p / Real.pi ^ p) *
          ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 / ((k : ℝ) + 1 / 2))
        = ∑ k ∈ Finset.Icc 1 (B / 2 - 1),
            (lpWallisArch p / Real.pi ^ p) * (1 / ((k : ℝ) + 1 / 2)) := hsum_factored.symm
      _ ≤ ∑ k ∈ Finset.Icc 1 (B / 2 - 1),
            ∫ θ in ((k : ℝ) / (B : ℝ))..(((k : ℝ) + 1) / (B : ℝ)), F θ := hside_sum
      _ = ∫ θ in (1 / (B : ℝ))..(((B / 2 : ℕ) : ℝ) / (B : ℝ)), F θ := hsum_eq
      _ ≤ ∫ θ in (1 / (B : ℝ))..(1 / 2), F θ := htail_ge
  have hpi_ne : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos p).ne'
  have hcombine : lpDirichletLowerSharp B p =
      lpMainLobeSharp p + 2 * (lpWallisArch p / Real.pi ^ p) *
        ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 / ((k : ℝ) + 1 / 2)) := by
    dsimp [lpDirichletLowerSharp]
    field_simp [hpi_ne]
  change lpMainLobeSharp p ≤ 2 * ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ at hmain
  have hside2 : 2 * (lpWallisArch p / Real.pi ^ p) *
        ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 / ((k : ℝ) + 1 / 2)) ≤
      2 * ∫ θ in (1 / (B : ℝ))..(1 / 2), F θ := by
    have h := mul_le_mul_of_nonneg_left hside_ge (by norm_num : (0 : ℝ) ≤ 2)
    calc 2 * (lpWallisArch p / Real.pi ^ p) *
          ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 / ((k : ℝ) + 1 / 2))
        = 2 * ((lpWallisArch p / Real.pi ^ p) *
            ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 / ((k : ℝ) + 1 / 2))) := by ring
      _ ≤ 2 * ∫ θ in (1 / (B : ℝ))..(1 / 2), F θ := h
  rw [hcombine, hIcc, hsym, hsplit2]
  linarith [hmain, hside2]

/-! ## Midpoint harmonic bound -/

private def midHarm (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((k : ℝ) + 1 / 2)

private lemma midHarm_succ {M : ℕ} (hM : 1 ≤ M) :
    midHarm (M + 1) = midHarm M + 1 / ((M : ℝ) + 1 / 2) := by
  dsimp [midHarm]
  have h := Finset.sum_Icc_succ_top (a := 1) (b := M - 1) (by omega : 1 ≤ M - 1 + 1)
    (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 2))
  have hsub : M - 1 + 1 = M := by omega
  simpa [hsub] using h

private lemma inv_mid_le_log_succ_sub {M : ℕ} (hM : 1 ≤ M) :
    1 / ((M : ℝ) + 1 / 2) ≤ Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  rw [← Real.log_div (by linarith : ((M : ℝ) + 1) ≠ 0) hMpos.ne']
  have hInt : Real.log (((M : ℝ) + 1) / (M : ℝ)) =
      ∫ t in (M : ℝ)..((M : ℝ) + 1), 1 / t := by
    have h := integral_inv_of_pos (a := (M : ℝ)) (b := (M : ℝ) + 1) hMpos (by linarith)
    simpa [one_div] using h.symm
  rw [hInt]
  have hint1 : IntervalIntegrable (fun t : ℝ => 1 / t) volume (M : ℝ) ((M : ℝ) + 1 / 2) := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / t)
        (Set.uIcc (M : ℝ) ((M : ℝ) + 1 / 2)) := by
      rw [Set.uIcc_of_le (by linarith : (M : ℝ) ≤ (M : ℝ) + 1 / 2)]
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro t ht
      have htpos : 0 < t := by linarith [hMpos, ht.1]
      exact ne_of_gt htpos
    exact hcont.intervalIntegrable (μ := volume)
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / t) volume ((M : ℝ) + 1 / 2) ((M : ℝ) + 1) := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / t)
        (Set.uIcc ((M : ℝ) + 1 / 2) ((M : ℝ) + 1)) := by
      rw [Set.uIcc_of_le (by linarith : (M : ℝ) + 1 / 2 ≤ (M : ℝ) + 1)]
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro t ht
      have htpos : 0 < t := by linarith [hMpos, ht.1]
      exact ne_of_gt htpos
    exact hcont.intervalIntegrable (μ := volume)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) hint1 hint2
  have hsub1 : ∫ t in (M : ℝ)..((M : ℝ) + 1 / 2), 1 / t =
      ∫ s in (0 : ℝ)..(1 / 2), 1 / ((M : ℝ) + s) := by
    simp [add_zero, add_comm]
  have hsub2 : ∫ t in ((M : ℝ) + 1 / 2)..((M : ℝ) + 1), 1 / t =
      ∫ s in (0 : ℝ)..(1 / 2), 1 / ((M : ℝ) + 1 - s) := by
    have h := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => 1 / t)
      (d := (M : ℝ) + 1) (a := (0 : ℝ)) (b := 1 / 2)
    have h1 : (M : ℝ) + 1 - 1 / 2 = (M : ℝ) + 1 / 2 := by ring
    have h2 : (M : ℝ) + 1 - 0 = (M : ℝ) + 1 := by ring
    rw [h1, h2] at h
    exact h.symm
  have hintA : IntervalIntegrable (fun s : ℝ => 1 / ((M : ℝ) + s)) volume 0 (1 / 2) := by
    have hc : ContinuousOn (fun s : ℝ => 1 / ((M : ℝ) + s))
        (Set.uIcc (0 : ℝ) (1 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine ContinuousOn.div continuousOn_const
        (continuous_const.add continuous_id).continuousOn ?_
      intro s hs
      exact ne_of_gt (add_pos_of_pos_of_nonneg hMpos hs.1)
    exact hc.intervalIntegrable (μ := volume)
  have hintB : IntervalIntegrable (fun s : ℝ => 1 / ((M : ℝ) + 1 - s)) volume 0 (1 / 2) := by
    have hc : ContinuousOn (fun s : ℝ => 1 / ((M : ℝ) + 1 - s))
        (Set.uIcc (0 : ℝ) (1 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine ContinuousOn.div continuousOn_const
        (continuous_const.sub continuous_id).continuousOn ?_
      intro s hs
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hsM : s < (M : ℝ) :=
        lt_of_le_of_lt hs.2 (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) hM1)
      exact ne_of_gt (sub_pos.mpr (lt_trans hsM (lt_add_one (M : ℝ))))
    exact hc.intervalIntegrable (μ := volume)
  have hsum_int : IntervalIntegrable
      (fun s : ℝ => 1 / ((M : ℝ) + s) + 1 / ((M : ℝ) + 1 - s)) volume 0 (1 / 2) :=
    hintA.add hintB
  have hcomb : (∫ s in (0 : ℝ)..(1 / 2), 1 / ((M : ℝ) + s)) +
      ∫ s in (0 : ℝ)..(1 / 2), 1 / ((M : ℝ) + 1 - s) =
      ∫ s in (0 : ℝ)..(1 / 2),
        (1 / ((M : ℝ) + s) + 1 / ((M : ℝ) + 1 - s)) := by
    exact (intervalIntegral.integral_add hintA hintB).symm
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      2 / ((M : ℝ) + 1 / 2) ≤ 1 / ((M : ℝ) + s) + 1 / ((M : ℝ) + 1 - s) := by
    intro s hs
    exact inv_add_inv_ge hMpos hs.1 hs.2
  have hmono : ∫ s in (0 : ℝ)..(1 / 2), (2 / ((M : ℝ) + 1 / 2)) ≤
      ∫ s in (0 : ℝ)..(1 / 2),
        (1 / ((M : ℝ) + s) + 1 / ((M : ℝ) + 1 - s)) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      intervalIntegrable_const hsum_int hpt
  have hconst : ∫ s in (0 : ℝ)..(1 / 2), (2 / ((M : ℝ) + 1 / 2)) =
      1 / ((M : ℝ) + 1 / 2) := by
    rw [intervalIntegral.integral_const]
    norm_num
    ring
  calc 1 / ((M : ℝ) + 1 / 2)
      = ∫ s in (0 : ℝ)..(1 / 2), (2 / ((M : ℝ) + 1 / 2)) := hconst.symm
    _ ≤ ∫ s in (0 : ℝ)..(1 / 2),
          (1 / ((M : ℝ) + s) + 1 / ((M : ℝ) + 1 - s)) := hmono
    _ = (∫ s in (0 : ℝ)..(1 / 2), 1 / ((M : ℝ) + s)) +
          ∫ s in (0 : ℝ)..(1 / 2), 1 / ((M : ℝ) + 1 - s) := hcomb.symm
    _ = (∫ t in (M : ℝ)..((M : ℝ) + 1 / 2), 1 / t) +
          ∫ t in ((M : ℝ) + 1 / 2)..((M : ℝ) + 1), 1 / t := by rw [hsub1, hsub2]
    _ = ∫ t in (M : ℝ)..((M : ℝ) + 1), 1 / t := hsplit

private lemma midHarm_eq_harmonic {M : ℕ} (hM : 1 ≤ M) :
    midHarm M = 2 * (harmonic (2 * M - 1) : ℝ) - (harmonic (M - 1) : ℝ) - 2 := by
  induction M, hM using Nat.le_induction with
  | base =>
      dsimp [midHarm]
      norm_num [harmonic]
  | succ m hm ih =>
      have hm1 : m + 1 - 1 = m := by omega
      have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hA : (harmonic (2 * m + 1) : ℝ) =
          (harmonic (2 * m) : ℝ) + 1 / ((2 * m + 1 : ℕ) : ℝ) := by
        simp [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hB : (harmonic (2 * m) : ℝ) =
          (harmonic (2 * m - 1) : ℝ) + 1 / ((2 * m : ℕ) : ℝ) := by
        have h := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_succ (2 * m - 1))
        have hsub : 2 * m - 1 + 1 = 2 * m := by omega
        simpa [hsub, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast] using h
      have hC : (harmonic m : ℝ) = (harmonic (m - 1) : ℝ) + 1 / (m : ℝ) := by
        have h := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_succ (m - 1))
        have hsub : m - 1 + 1 = m := by omega
        simpa [hsub, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast] using h
      rw [midHarm_succ hm, ih, hm1, h2m, hA, hB, hC]
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have h2m0 : (2 * (m : ℝ)) ≠ 0 := by positivity
      have hmid0 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
      push_cast
      field_simp [hm0, h2m1, h2m0, hmid0]
      ring

private lemma midHarm_tendsto :
    Tendsto (fun M : ℕ => midHarm M - Real.log (M : ℝ)) atTop
      (𝓝 (Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)) := by
  have hlin1 : Tendsto (fun M : ℕ => 2 * M - 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b + 1, fun M hM => by omega⟩
  have hlin2 : Tendsto (fun M : ℕ => M - 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b + 1, fun M hM => by omega⟩
  have hH1 : Tendsto (fun M : ℕ => (harmonic (2 * M - 1) : ℝ) -
      Real.log ((2 * M - 1 : ℕ) : ℝ)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h := Real.tendsto_harmonic_sub_log.comp hlin1
    simpa [Function.comp_def] using h
  have hH2 : Tendsto (fun M : ℕ => (harmonic (M - 1) : ℝ) -
      Real.log ((M - 1 : ℕ) : ℝ)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h := Real.tendsto_harmonic_sub_log.comp hlin2
    simpa [Function.comp_def] using h
  have hA : Tendsto (fun M : ℕ => 2 * ((harmonic (2 * M - 1) : ℝ) -
      Real.log ((2 * M - 1 : ℕ) : ℝ)) - ((harmonic (M - 1) : ℝ) -
      Real.log ((M - 1 : ℕ) : ℝ))) atTop
      (𝓝 (2 * Real.eulerMascheroniConstant - Real.eulerMascheroniConstant)) :=
    (hH1.const_mul 2).sub hH2
  have hinv0 : Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio1 : Tendsto (fun M : ℕ => (((2 * M - 1 : ℕ) : ℝ) / (M : ℝ)))
      atTop (𝓝 2) := by
    have hEq : (fun M : ℕ => (((2 * M - 1 : ℕ) : ℝ) / (M : ℝ))) =ᶠ[atTop]
        (fun M : ℕ => 2 - (M : ℝ)⁻¹) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMpos : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have h2M : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * M)]
        push_cast
        ring
      rw [h2M]
      field_simp [hMpos]
    have hT : Tendsto (fun M : ℕ => 2 - (M : ℝ)⁻¹) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub hinv0
    exact Filter.Tendsto.congr' hEq.symm hT
  have hratio2 : Tendsto (fun M : ℕ => (M : ℝ) / ((M - 1 : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have hcast_top : Tendsto (fun M : ℕ => ((M - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hlin2
    have hinv2 : Tendsto (fun M : ℕ => (((M - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hcast_top
    have hEq : (fun M : ℕ => (M : ℝ) / ((M - 1 : ℕ) : ℝ)) =ᶠ[atTop]
        (fun M : ℕ => 1 + (((M - 1 : ℕ) : ℝ))⁻¹) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with M hM
      have hM1 : (M - 1 : ℕ) + 1 = M := by omega
      have hcast : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
        rw [← hM1]
        push_cast
        ring
      have hne : ((M - 1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : (M - 1 : ℕ) ≠ 0)
      rw [hcast]
      field_simp [hne]
    have hT : Tendsto (fun M : ℕ => 1 + (((M - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv2
    exact Filter.Tendsto.congr' hEq.symm hT
  have hlog1 : Tendsto (fun M : ℕ => Real.log ((((2 * M - 1 : ℕ) : ℝ) / (M : ℝ))))
      atTop (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hratio1
  have hlog2 : Tendsto (fun M : ℕ => Real.log ((M : ℝ) / ((M - 1 : ℕ) : ℝ)))
      atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio2
  have hBlim : Tendsto (fun M : ℕ => 2 * Real.log (((2 * M - 1 : ℕ) : ℝ)) -
      Real.log ((M - 1 : ℕ) : ℝ) - Real.log (M : ℝ)) atTop (𝓝 (2 * Real.log 2)) := by
    have hEq : (fun M : ℕ => 2 * Real.log (((2 * M - 1 : ℕ) : ℝ)) -
          Real.log ((M - 1 : ℕ) : ℝ) - Real.log (M : ℝ)) =ᶠ[atTop]
        (fun M : ℕ => 2 * Real.log ((((2 * M - 1 : ℕ) : ℝ) / (M : ℝ))) +
          Real.log ((M : ℝ) / ((M - 1 : ℕ) : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < M - 1)
      have h2Mpos : (0 : ℝ) < ((2 * M - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * M - 1)
      have hlogM : Real.log ((2 * M - 1 : ℕ) : ℝ) =
          Real.log ((((2 * M - 1 : ℕ) : ℝ) / (M : ℝ))) + Real.log (M : ℝ) := by
        rw [Real.log_div h2Mpos.ne' hMpos.ne']
        ring
      have hlogM1 : Real.log ((M - 1 : ℕ) : ℝ) =
          Real.log (M : ℝ) - Real.log ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) := by
        rw [Real.log_div hMpos.ne' hM1pos.ne']
        ring
      rw [hlogM, hlogM1]
      ring
    have hT : Tendsto (fun M : ℕ => 2 * Real.log ((((2 * M - 1 : ℕ) : ℝ) / (M : ℝ))) +
        Real.log ((M : ℝ) / ((M - 1 : ℕ) : ℝ))) atTop (𝓝 (2 * Real.log 2)) := by
      have h := (hlog1.const_mul 2).add hlog2
      simpa using h
    exact Filter.Tendsto.congr' hEq.symm hT
  have hEqf : (fun M : ℕ => midHarm M - Real.log (M : ℝ)) =ᶠ[atTop]
      (fun M : ℕ =>
        (2 * ((harmonic (2 * M - 1) : ℝ) - Real.log ((2 * M - 1 : ℕ) : ℝ)) -
          ((harmonic (M - 1) : ℝ) - Real.log ((M - 1 : ℕ) : ℝ))) +
        (2 * Real.log ((2 * M - 1 : ℕ) : ℝ) - Real.log ((M - 1 : ℕ) : ℝ) -
          Real.log (M : ℝ)) - 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    rw [midHarm_eq_harmonic hM]
    ring
  have hT : Tendsto (fun M : ℕ =>
        (2 * ((harmonic (2 * M - 1) : ℝ) - Real.log ((2 * M - 1 : ℕ) : ℝ)) -
          ((harmonic (M - 1) : ℝ) - Real.log ((M - 1 : ℕ) : ℝ))) +
        (2 * Real.log ((2 * M - 1 : ℕ) : ℝ) - Real.log ((M - 1 : ℕ) : ℝ) -
          Real.log (M : ℝ)) - 2) atTop
      (𝓝 ((2 * Real.eulerMascheroniConstant - Real.eulerMascheroniConstant) +
        2 * Real.log 2 - 2)) :=
    (hA.add hBlim).sub tendsto_const_nhds
  refine Filter.Tendsto.congr' hEqf.symm ?_
  have hlim_eq : (2 * Real.eulerMascheroniConstant - Real.eulerMascheroniConstant) +
      2 * Real.log 2 - 2 =
      Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 := by ring
  rwa [hlim_eq] at hT

private lemma midHarm_antitone {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    midHarm N - Real.log (N : ℝ) ≤ midHarm M - Real.log (M : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
      have hn1 : 1 ≤ n := le_trans hM hn
      have hstep : midHarm (n + 1) - Real.log (((n + 1 : ℕ)) : ℝ) ≤
          midHarm n - Real.log (n : ℝ) := by
        rw [midHarm_succ hn1]
        have hlog := inv_mid_le_log_succ_sub hn1
        push_cast at hlog ⊢
        linarith
      exact le_trans hstep ih

theorem midpoint_harmonic_ge_log_eulerMascheroni {M : ℕ} (hM : 1 ≤ M) :
    Real.log (M : ℝ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 ≤
      ∑ k ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
  change Real.log (M : ℝ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 ≤ midHarm M
  have hlim := midHarm_tendsto
  have hle : Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 ≤
      midHarm M - Real.log (M : ℝ) := by
    apply le_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop M] with N hN
    exact midHarm_antitone hM hN
  linarith

/-! ## Positivity and logarithmic bounds -/

private lemma rpow_half_add_div_le {p : ℝ} (hp0 : 0 < p) {k : ℕ} (hk : 3 ≤ k) :
    (1 / 2 : ℝ) ^ (p + k) / (p + k) ≤ 1 / ((2 : ℝ) ^ k * k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdenpos : (0 : ℝ) < p + (k : ℝ) := by linarith
  have hpowlt : (1 / 2 : ℝ) ^ (p + (k : ℝ)) < (1 / 2 : ℝ) ^ (k : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1) (y := p + (k : ℝ)) (z := (k : ℝ)) (by linarith)
  have hpowle : (1 / 2 : ℝ) ^ (k : ℝ) = 1 / (2 : ℝ) ^ k := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  rw [hpowle] at hpowlt
  rw [div_le_div_iff₀ hdenpos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k * k)]
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hpowlt)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k * (k : ℝ))
  have hR : (1 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * (k : ℝ)) = (k : ℝ) := by
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2k]
  have hk_le : (k : ℝ) ≤ p + (k : ℝ) := by linarith
  linarith

private lemma lpMainLobeSharp_gt_quarter {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / 4 : ℝ) < lpMainLobeSharp p := by
  let A := lpMainLobeSlope p
  have hpi2 := pi_sq_lt_twelve
  have hcpos : (0 : ℝ) < 1 - Real.pi ^ 2 / 24 := by linarith only [hpi2, Real.pi_pos]
  have hx1 : 1 - Real.pi ^ 2 / 24 < 1 := by
    have : (0 : ℝ) < Real.pi ^ 2 / 24 := by positivity
    linarith only [this]
  have hcp_pos : 0 < (1 - Real.pi ^ 2 / 24) ^ p := Real.rpow_pos_of_pos hcpos p
  have hcp_lt : (1 - Real.pi ^ 2 / 24) ^ p < 1 :=
    (Real.rpow_lt_one_iff_of_pos hcpos).mpr (Or.inr ⟨hx1, hp0⟩)
  have hA0 : 0 < A := by dsimp [A, lpMainLobeSlope]; linarith only [hcp_lt]
  have hA4 : A < 4 := by dsimp [A, lpMainLobeSlope]; linarith only [hcp_pos]
  have ha_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1) (y := (1 : ℝ)) (z := p) hp1
    norm_num at h
    exact h.le
  have hp2_eq : (1 / 2 : ℝ) ^ (p + 2) = (1 / 2 : ℝ) ^ p / 4 := by
    rw [show p + 2 = p + (2 : ℝ) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)
      p (2 : ℝ), Real.rpow_two]
    ring
  have hQ1 : (1 / 3 : ℝ) < Qfirst p A (1 / 2) := by
    dsimp [Qfirst]
    rw [hp2_eq]
    have hterm_pos : 0 < (1 / 2 : ℝ) ^ p / 4 / (p + 2) := by
      apply div_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) p) (by norm_num))
      linarith only [hp0]
    have hterm_lt : A * ((1 / 2 : ℝ) ^ p / 4 / (p + 2)) < (1 / 2 : ℝ) ^ p / (p + 2) := by
      calc A * ((1 / 2 : ℝ) ^ p / 4 / (p + 2))
          < 4 * ((1 / 2 : ℝ) ^ p / 4 / (p + 2)) := mul_lt_mul_of_pos_right hA4 hterm_pos
        _ = (1 / 2 : ℝ) ^ p / (p + 2) := by field_simp
    have hpp_pos : 0 < p * (p + 2) := mul_pos hp0 (by linarith only [hp0])
    have hpp_lt : p * (p + 2) < 3 := by
      have hp_sq : p ^ 2 < 1 := by
        have h := mul_lt_mul_of_pos_right hp1 hp0
        have h2 : p * p < p := by simpa using h
        calc p ^ 2 = p * p := by ring
          _ < p := h2
          _ < 1 := hp1
      have h2p : 2 * p < 2 := by
        have h := mul_lt_mul_of_pos_left hp1 (by norm_num : (0 : ℝ) < 2)
        simpa using h
      calc p * (p + 2) = p ^ 2 + 2 * p := by ring
        _ < 1 + 2 := by linarith only [hp_sq, h2p]
        _ = 3 := by norm_num
    have hdiff : (1 / 2 : ℝ) ^ p / p - (1 / 2 : ℝ) ^ p / (p + 2) =
        (1 / 2 : ℝ) ^ p * (2 / (p * (p + 2))) := by
      field_simp [hp0.ne', (by linarith only [hp0] : p + 2 ≠ 0), hpp_pos.ne']
      ring
    have hprod_ge : (1 / 3 : ℝ) < (1 / 2 : ℝ) ^ p * (2 / (p * (p + 2))) := by
      have hfrac : (2 / 3 : ℝ) < 2 / (p * (p + 2)) :=
        (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hpp_pos).mpr (by linarith only [hpp_lt])
      calc (1 / 3 : ℝ) = (1 / 2 : ℝ) * (2 / 3) := by norm_num
        _ < (1 / 2 : ℝ) * (2 / (p * (p + 2))) :=
            mul_lt_mul_of_pos_left hfrac (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ p * (2 / (p * (p + 2))) :=
            mul_le_mul_of_nonneg_right ha_ge (by positivity)
    linarith only [hterm_lt, hdiff, hprod_ge]
  have hpos_term : ∀ q : ℝ, 0 < q → 0 ≤ (1 / 2 : ℝ) ^ q / q := by
    intro q hq
    exact div_nonneg (Real.rpow_pos_of_pos (by norm_num) q).le hq.le
  have hT1 : 0 ≤ (1 / 2 : ℝ) ^ (p + 1) / (p + 1) := hpos_term _ (by linarith only [hp0])
  have hT2 : 0 ≤ (1 / 2 : ℝ) ^ (p + 2) / (p + 2) := hpos_term _ (by linarith only [hp0])
  have h3p : 0 ≤ (1 / 2 : ℝ) ^ (p + 3) / (p + 3) := hpos_term _ (by linarith only [hp0])
  have h4p : 0 ≤ (1 / 2 : ℝ) ^ (p + 4) / (p + 4) := hpos_term _ (by linarith only [hp0])
  have h5p : 0 ≤ (1 / 2 : ℝ) ^ (p + 5) / (p + 5) := hpos_term _ (by linarith only [hp0])
  have h6p : 0 ≤ (1 / 2 : ℝ) ^ (p + 6) / (p + 6) := hpos_term _ (by linarith only [hp0])
  have hT3 : -(1 / 8 : ℝ) ≤ (1 - A) * ((1 / 2 : ℝ) ^ (p + 3) / (p + 3)) := by
    have h1 : (-3 : ℝ) * ((1 / 2 : ℝ) ^ (p + 3) / (p + 3)) ≤
        (1 - A) * ((1 / 2 : ℝ) ^ (p + 3) / (p + 3)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hA4.le] : (-3 : ℝ) ≤ 1 - A) h3p
    have hb := rpow_half_add_div_le (p := p) hp0 (k := 3) (by norm_num)
    have h2 : -(1 / 8 : ℝ) ≤ (-3 : ℝ) * ((1 / 2 : ℝ) ^ (p + 3) / (p + 3)) := by
      have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 3)
      norm_num at hm
      linarith only [hm]
    linarith only [h1, h2]
  have hT4 : -(3 / 64 : ℝ) ≤ (1 - A) * ((1 / 2 : ℝ) ^ (p + 4) / (p + 4)) := by
    have h1 : (-3 : ℝ) * ((1 / 2 : ℝ) ^ (p + 4) / (p + 4)) ≤
        (1 - A) * ((1 / 2 : ℝ) ^ (p + 4) / (p + 4)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hA4.le] : (-3 : ℝ) ≤ 1 - A) h4p
    have hb := rpow_half_add_div_le (p := p) hp0 (k := 4) (by norm_num)
    have h2 : -(3 / 64 : ℝ) ≤ (-3 : ℝ) * ((1 / 2 : ℝ) ^ (p + 4) / (p + 4)) := by
      have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 3)
      norm_num at hm
      linarith only [hm]
    linarith only [h1, h2]
  have hT5 : -(1 / 40 : ℝ) ≤ -(A * ((1 / 2 : ℝ) ^ (p + 5) / (p + 5))) := by
    have hb : (1 / 2 : ℝ) ^ (p + 5) / (p + 5) ≤ 1 / 160 := by
      have h := rpow_half_add_div_le (p := p) hp0 (k := 5) (by norm_num)
      norm_num at h
      simpa using h
    have hmul : A * ((1 / 2 : ℝ) ^ (p + 5) / (p + 5)) ≤ 1 / 40 := by
      calc A * ((1 / 2 : ℝ) ^ (p + 5) / (p + 5))
          ≤ 4 * ((1 / 2 : ℝ) ^ (p + 5) / (p + 5)) :=
              mul_le_mul_of_nonneg_right hA4.le h5p
        _ ≤ 4 * (1 / 160) := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ = 1 / 40 := by norm_num
    linarith only [hmul]
  have hT6 : -(1 / 96 : ℝ) ≤ -(A * ((1 / 2 : ℝ) ^ (p + 6) / (p + 6))) := by
    have hb : (1 / 2 : ℝ) ^ (p + 6) / (p + 6) ≤ 1 / 384 := by
      have h := rpow_half_add_div_le (p := p) hp0 (k := 6) (by norm_num)
      norm_num at h
      simpa using h
    have hmul : A * ((1 / 2 : ℝ) ^ (p + 6) / (p + 6)) ≤ 1 / 96 := by
      calc A * ((1 / 2 : ℝ) ^ (p + 6) / (p + 6))
          ≤ 4 * ((1 / 2 : ℝ) ^ (p + 6) / (p + 6)) :=
              mul_le_mul_of_nonneg_right hA4.le h6p
        _ ≤ 4 * (1 / 384) := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ = 1 / 96 := by norm_num
    linarith only [hmul]
  have hQ2 : -(199 / 960 : ℝ) ≤ Qsecond p A (1 / 2) := by
    dsimp [Qsecond]
    linarith only [hT1, hT2, hT3, hT4, hT5, hT6]
  have hQsum : (1 / 8 : ℝ) < Qfirst p A (1 / 2) + Qsecond p A (1 / 2) := by
    linarith only [hQ1, hQ2]
  have hEq : lpMainLobeSharp p = 2 * (Qfirst p A (1 / 2) + Qsecond p A (1 / 2)) := by
    dsimp [lpMainLobeSharp, A, Qfirst, Qsecond]
  rw [hEq]
  linarith only [hQsum]

theorem lpMainLobeSharp_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < lpMainLobeSharp p :=
  lt_trans (by norm_num : (0 : ℝ) < 1 / 4) (lpMainLobeSharp_gt_quarter hp0 hp1)

theorem lpDirichletLowerSharp_pos {B : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < lpDirichletLowerSharp B p := by
  dsimp [lpDirichletLowerSharp]
  have h1 := lpMainLobeSharp_pos hp0 hp1
  have hW := (lpWallisArch_pos hp0).le
  have hpi : 0 < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos p
  have hcoef : 0 ≤ 2 * lpWallisArch p / Real.pi ^ p :=
    div_nonneg (mul_nonneg (by norm_num) hW) hpi.le
  have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
    apply Finset.sum_nonneg
    intro k _
    positivity
  linarith [mul_nonneg hcoef hsum]

theorem lpDirichletLowerSharp_ge_log_eulerMascheroni {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) :
    lpMainLobeSharp p + (2 * lpWallisArch p / Real.pi ^ p) *
      (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2) ≤
      lpDirichletLowerSharp B p := by
  dsimp [lpDirichletLowerSharp]
  have hM : 1 ≤ B / 2 := by omega
  have hmid := midpoint_harmonic_ge_log_eulerMascheroni hM
  have hW := (lpWallisArch_pos hp0).le
  have hpi : 0 < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos p
  have hcoef : 0 ≤ 2 * lpWallisArch p / Real.pi ^ p :=
    div_nonneg (mul_nonneg (by norm_num) hW) hpi.le
  have hmul := mul_le_mul_of_nonneg_left hmid hcoef
  linarith [hmul]

private lemma eulerMascheroni_log_term_ge : (-(1 / 8) : ℝ) ≤
    Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 := by
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  have hl := Real.log_two_gt_d9
  linarith

theorem lpDirichletLowerSharp_ge_log_neg_one_eighth {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) :
    lpMainLobeSharp p + (2 * lpWallisArch p / Real.pi ^ p) * (Real.log (B / 2 : ℕ) - 1 / 8) ≤
      lpDirichletLowerSharp B p := by
  have hdir := lpDirichletLowerSharp_ge_log_eulerMascheroni hB hp0
  have hM : 1 ≤ B / 2 := by omega
  have hlog0 : 0 ≤ Real.log (B / 2 : ℕ) := Real.log_nonneg (by exact_mod_cast hM)
  have hbase := eulerMascheroni_log_term_ge
  have hstep : Real.log (B / 2 : ℕ) - 1 / 8 ≤
      Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 := by
    linarith
  have hW := (lpWallisArch_pos hp0).le
  have hpi : 0 < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos p
  have hcoef : 0 ≤ 2 * lpWallisArch p / Real.pi ^ p :=
    div_nonneg (mul_nonneg (by norm_num) hW) hpi.le
  have hmul := mul_le_mul_of_nonneg_left hstep hcoef
  linarith [hdir, hmul]

private lemma coeff_mul_ge_neg_quarter {p X : ℝ} (hp0 : 0 < p)
    (hX : -(1 / 8 : ℝ) ≤ X) :
    -(1 / 4 : ℝ) ≤ (2 * lpWallisArch p / Real.pi ^ p) * X := by
  have hW1 : lpWallisArch p ≤ 1 := lpWallisArch_le_one hp0
  have hpi1 : (1 : ℝ) ≤ Real.pi ^ p :=
    Real.one_le_rpow (by linarith [Real.pi_gt_three]) hp0.le
  have hpi0 : 0 < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos p
  have hW0 : 0 ≤ lpWallisArch p := (lpWallisArch_pos hp0).le
  have hcoef0 : 0 ≤ 2 * lpWallisArch p / Real.pi ^ p :=
    div_nonneg (mul_nonneg (by norm_num) hW0) hpi0.le
  have hcoef2 : 2 * lpWallisArch p / Real.pi ^ p ≤ 2 := by
    rw [div_le_iff₀ hpi0]
    linarith
  by_cases hx : 0 ≤ X
  · exact le_trans (by norm_num : (-(1 / 4 : ℝ)) ≤ 0) (mul_nonneg hcoef0 hx)
  · have hxneg : X ≤ 0 := le_of_not_ge hx
    have hneg : 0 ≤ -X := neg_nonneg.mpr hxneg
    have hh := mul_le_mul_of_nonneg_right hcoef2 hneg
    nlinarith [hh, hX]

theorem lpDirichletLowerSharpLog_pos {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 < lpMainLobeSharp p + (2 * lpWallisArch p / Real.pi ^ p) *
      (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2) := by
  have hM : 1 ≤ B / 2 := by omega
  have hlog0 : 0 ≤ Real.log (B / 2 : ℕ) := Real.log_nonneg (by exact_mod_cast hM)
  have hbase := eulerMascheroni_log_term_ge
  have hX : -(1 / 8 : ℝ) ≤
      Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 := by
    linarith
  have hprod := coeff_mul_ge_neg_quarter hp0 hX
  have hmain := lpMainLobeSharp_gt_quarter hp0 hp1
  linarith

theorem lpDirichletLowerSharpLog_neg_one_eighth_pos {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 < lpMainLobeSharp p + (2 * lpWallisArch p / Real.pi ^ p) *
      (Real.log (B / 2 : ℕ) - 1 / 8) := by
  have hM : 1 ≤ B / 2 := by omega
  have hlog0 : 0 ≤ Real.log (B / 2 : ℕ) := Real.log_nonneg (by exact_mod_cast hM)
  have hX : -(1 / 8 : ℝ) ≤ Real.log (B / 2 : ℕ) - 1 / 8 := by linarith
  have hprod := coeff_mul_ge_neg_quarter hp0 hX
  have hmain := lpMainLobeSharp_gt_quarter hp0 hp1
  linarith

end SharpDirichletWeightedLp
