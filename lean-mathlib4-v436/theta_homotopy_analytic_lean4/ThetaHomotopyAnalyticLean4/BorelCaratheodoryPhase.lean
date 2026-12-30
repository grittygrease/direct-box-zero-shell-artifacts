import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace BorelCaratheodoryPhase

open Complex Metric Set Filter

/-! ## Sub-item (c): Borel–Carathéodory, holomorphic log branch, and `C_Φ = 2 * C_f` -/

theorem borel_caratheodory_sub_zero {g : ℂ → ℂ} {B R r : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (hre : ∀ z ∈ ball 0 R, (g z).re ≤ B)
    {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖g w - g 0‖ ≤ (2 * r / (R - r)) * (B - (g 0).re) := by
  have hw_ball : w ∈ ball (0 : ℂ) R := by simp only [mem_ball, dist_zero_right]; linarith
  have hc_nn : 0 ≤ B - (g 0).re := sub_nonneg.mpr (hre 0 (mem_ball_self hR))
  by_cases hc0 : B - (g 0).re = 0
  · rw [hc0, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    by_cases hr_zero : r = 0
    · have hw0 : w = 0 := norm_eq_zero.mp (le_antisymm (hr_zero ▸ hw) (norm_nonneg w))
      subst hw0; simpa using hε.le
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have hfrac_pos : 0 < 2 * r / (R - r) := div_pos (by linarith) (by linarith)
      set M := ε / (2 * r / (R - r))
      have hM_pos : 0 < M := div_pos hε hfrac_pos
      have hbc := Complex.borelCaratheodory_zero hM_pos (hg.sub (differentiableOn_const _))
        (fun z hz => by change (g z - g 0).re ≤ M; simp only [Complex.sub_re]; linarith [hre z hz])
        hR hw_ball (by simp)
      calc ‖g w - g 0‖
          ≤ 2 * M * ‖w‖ / (R - ‖w‖) := hbc
        _ = (2 * ‖w‖ / (R - ‖w‖)) * M := by ring
        _ ≤ (2 * r / (R - r)) * M := mul_le_mul_of_nonneg_right
            (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith) hM_pos.le
        _ = ε := by simp only [M]; field_simp [hfrac_pos.ne']
  · have hM_pos : 0 < B - (g 0).re := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    have hbc := Complex.borelCaratheodory_zero hM_pos (hg.sub (differentiableOn_const _))
      (fun z hz => by change (g z - g 0).re ≤ B - (g 0).re; simp only [Complex.sub_re]; linarith [hre z hz])
      hR hw_ball (by simp)
    refine le_trans hbc ?_
    rw [show 2 * (B - (g 0).re) * ‖w‖ / (R - ‖w‖) = (2 * ‖w‖ / (R - ‖w‖)) * (B - (g 0).re) by ring]
    exact mul_le_mul_of_nonneg_right
      (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith) hM_pos.le

theorem borel_caratheodory_center {g : ℂ → ℂ} {w₀ : ℂ} {B R r : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (hg : DifferentiableOn ℂ g (ball w₀ R))
    (hre : ∀ z ∈ ball w₀ R, (g z).re ≤ B)
    {w : ℂ} (hw : ‖w - w₀‖ ≤ r) :
    ‖g w - g w₀‖ ≤ (2 * r / (R - r)) * (B - (g w₀).re) := by
  let g₀ : ℂ → ℂ := fun z => g (w₀ + z)
  have hg₀ : DifferentiableOn ℂ g₀ (ball 0 R) :=
    hg.comp ((differentiableOn_const w₀).add differentiableOn_id) fun z hz => by
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [mem_ball, dist_zero_right] using hz
  have hre₀ : ∀ z ∈ ball 0 R, (g₀ z).re ≤ B := fun z hz =>
    hre (w₀ + z) (by simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa using hz)
  have h := borel_caratheodory_sub_zero hR hr0 hrR hg₀ hre₀ (w := w - w₀) hw
  simpa [g₀, add_sub_cancel] using h

theorem exists_holomorphic_log_on_ball {f : ℂ → ℂ} {w₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball w₀ R))
    (hne : ∀ z ∈ ball w₀ R, f z ≠ 0) :
    ∃ L : ℂ → ℂ,
      L w₀ = Complex.log (f w₀) ∧
      (∀ z ∈ ball w₀ R, HasDerivAt L (deriv f z / f z) z) ∧
      (∀ z ∈ ball w₀ R, Complex.exp (L z) = f z) := by
  have hlogderiv_diff : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball w₀ R) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨L, hLw₀, hL_deriv⟩ := hlogderiv_diff.isExactOn_ball.with_val_at w₀ (Complex.log (f w₀))
  let h : ℂ → ℂ := fun z => f z * Complex.exp (-L z)
  have hh_deriv : ∀ z ∈ ball w₀ R, HasDerivAt h 0 z := by
    intro z hz
    have hprod := ((hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      ((hL_deriv z hz).neg.cexp)
    convert hprod using 1
    have hfz := hne z hz
    field_simp [hfz]; ring
  have hh_const : ∀ z ∈ ball w₀ R, h z = h w₀ := fun z hz =>
    (convex_ball w₀ R).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hh_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen isOpen_ball hx, (hh_deriv x hx).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self hR)
  have hhw₀ : h w₀ = 1 := by
    simp only [h, hLw₀, Complex.exp_neg, Complex.exp_log (hne w₀ (mem_ball_self hR))]
    exact mul_inv_cancel₀ (hne w₀ (mem_ball_self hR))
  refine ⟨L, hLw₀, hL_deriv, fun z hz => ?_⟩
  have h1 : f z * (Complex.exp (L z))⁻¹ = 1 := by
    have := hh_const z hz
    rw [hhw₀] at this
    simpa [h, Complex.exp_neg] using this
  have hez_ne : Complex.exp (L z) ≠ 0 := Complex.exp_ne_zero _
  calc Complex.exp (L z) = 1 * Complex.exp (L z) := (one_mul _).symm
    _ = (f z * (Complex.exp (L z))⁻¹) * Complex.exp (L z) := by rw [← h1]
    _ = f z := by field_simp [hez_ne]

theorem log_phase_bound_on_disk {f : ℂ → ℂ} {w₀ : ℂ} {M B R r : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball w₀ R))
    (hne : ∀ z ∈ ball w₀ R, f z ≠ 0)
    (hlog_le : ∀ z ∈ ball w₀ R, Real.log (M / ‖f z‖) ≤ B) :
    ∃ L : ℂ → ℂ,
      L w₀ = Complex.log (f w₀) ∧
      (∀ z ∈ ball w₀ R, Complex.exp (L z) = f z) ∧
      ∀ w : ℂ, ‖w - w₀‖ ≤ r →
        ‖L w - L w₀‖ ≤ (2 * r / (R - r)) * (B - Real.log (M / ‖f w₀‖)) ∧
        |(L w - L w₀).im| ≤ (2 * r / (R - r)) * (B - Real.log (M / ‖f w₀‖)) := by
  obtain ⟨L, hLw₀, hL_deriv, hexp⟩ := exists_holomorphic_log_on_ball hR hf hne
  let g : ℂ → ℂ := fun z => (Real.log M : ℂ) - L z
  have hg_diff : DifferentiableOn ℂ g (ball w₀ R) :=
    (differentiableOn_const _).sub fun z hz => (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hre_g : ∀ z ∈ ball w₀ R, (g z).re = Real.log (M / ‖f z‖) := by
    intro z hz
    have hnorm : ‖f z‖ = Real.exp (L z).re := by rw [← hexp z hz, Complex.norm_exp]
    have hLre : (L z).re = Real.log ‖f z‖ := by rw [hnorm, Real.log_exp]
    have hf_pos : 0 < ‖f z‖ := norm_pos_iff.mpr (hne z hz)
    simp only [g, Complex.sub_re, Complex.ofReal_re, hLre]
    rw [Real.log_div hM.ne' hf_pos.ne']
  refine ⟨L, hLw₀, hexp, fun w hw => ?_⟩
  have hbc := borel_caratheodory_center hR hr0 hrR hg_diff
    (fun z hz => by rw [hre_g z hz]; exact hlog_le z hz) hw
  have hsub : ‖g w - g w₀‖ = ‖L w - L w₀‖ := by
    have : g w - g w₀ = -(L w - L w₀) := by simp only [g]; ring
    rw [this, norm_neg]
  rw [hsub, hre_g w₀ (mem_ball_self hR)] at hbc
  exact ⟨hbc, le_trans (Complex.abs_im_le_norm _) hbc⟩

theorem phi_sq_log_norm_bound {f : ℂ → ℂ} {M A C_f : ℝ} {w : ℂ}
    (_hM : 0 < M) (_hfw : f w ≠ 0)
    (hf_bound : Real.log (M / ‖f w‖) ≤ C_f * Real.log (M / A)) :
    Real.log (M ^ 2 / ‖(f w) ^ 2‖) ≤ (2 * C_f) * Real.log (M / A) := by
  have heq : M ^ 2 / ‖(f w) ^ 2‖ = (M / ‖f w‖) ^ 2 := by rw [norm_pow, div_pow]
  rw [heq, Real.log_pow]; push_cast; linarith

theorem log_f_phase_bound_at_half_radius {f : ℂ → ℂ} {w₀ : ℂ} {M A C_f R : ℝ}
    (hM : 0 < M) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball w₀ R))
    (hne : ∀ z ∈ ball w₀ R, f z ≠ 0)
    (hf_le : ∀ z ∈ ball w₀ R, ‖f z‖ ≤ M)
    (hlog_le : ∀ z ∈ ball w₀ R, Real.log (M / ‖f z‖) ≤ C_f * Real.log (M / A)) :
    ∃ L : ℂ → ℂ,
      L w₀ = Complex.log (f w₀) ∧
      (∀ z ∈ ball w₀ R, Complex.exp (L z) = f z) ∧
      ∀ w : ℂ, ‖w - w₀‖ ≤ R / 2 →
        |(L w - L w₀).im| ≤ (2 * C_f) * Real.log (M / A) := by
  obtain ⟨L, hLw₀, hexp, hbd⟩ :=
    log_phase_bound_on_disk hM hR (by linarith : 0 ≤ R / 2) (by linarith : R / 2 < R)
      hf hne hlog_le
  refine ⟨L, hLw₀, hexp, fun w hw => ?_⟩
  have h1 := (hbd w hw).2
  have hfac : 2 * (R / 2) / (R - R / 2) = 2 := by field_simp [hR.ne']; ring
  have h0_nn : 0 ≤ Real.log (M / ‖f w₀‖) :=
    Real.log_nonneg ((one_le_div (norm_pos_iff.mpr (hne w₀ (mem_ball_self hR)))).mpr
      (hf_le w₀ (mem_ball_self hR)))
  rw [hfac] at h1; linarith

theorem phi_sq_phase_bound_at_third_radius {f : ℂ → ℂ} {w₀ : ℂ} {M A C_f R : ℝ}
    (hM : 0 < M) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball w₀ R))
    (hne : ∀ z ∈ ball w₀ R, f z ≠ 0)
    (hf_le : ∀ z ∈ ball w₀ R, ‖f z‖ ≤ M)
    (hlog_le : ∀ z ∈ ball w₀ R, Real.log (M / ‖f z‖) ≤ C_f * Real.log (M / A)) :
    let Φ : ℂ → ℂ := fun z => (f z) ^ 2
    ∃ L : ℂ → ℂ,
      L w₀ = Complex.log (Φ w₀) ∧
      (∀ z ∈ ball w₀ R, Complex.exp (L z) = Φ z) ∧
      ∀ w : ℂ, ‖w - w₀‖ ≤ R / 3 →
        |(L w - L w₀).im| ≤ (2 * C_f) * Real.log (M / A) := by
  intro Φ
  have hΦ_diff : DifferentiableOn ℂ Φ (ball w₀ R) := hf.pow 2
  have hΦ_ne : ∀ z ∈ ball w₀ R, Φ z ≠ 0 := fun z hz => pow_ne_zero 2 (hne z hz)
  have hΦ_log : ∀ z ∈ ball w₀ R, Real.log (M ^ 2 / ‖Φ z‖) ≤ (2 * C_f) * Real.log (M / A) :=
    fun z hz => phi_sq_log_norm_bound hM (hne z hz) (hlog_le z hz)
  obtain ⟨L, hLw₀, hexp, hbd⟩ :=
    log_phase_bound_on_disk (sq_pos_of_pos hM) hR (by linarith : 0 ≤ R / 3) (by linarith : R / 3 < R)
      hΦ_diff hΦ_ne hΦ_log
  refine ⟨L, hLw₀, hexp, fun w hw => ?_⟩
  have h1 := (hbd w hw).2
  have hfac : 2 * (R / 3) / (R - R / 3) = 1 := by field_simp [hR.ne']; ring
  have h0_nn : 0 ≤ Real.log (M ^ 2 / ‖Φ w₀‖) :=
    Real.log_nonneg ((one_le_div (norm_pos_iff.mpr (hΦ_ne w₀ (mem_ball_self hR)))).mpr
      (by simp only [Φ, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hf_le w₀ (mem_ball_self hR)) 2))
  rw [hfac, one_mul] at h1; linarith

#print axioms borel_caratheodory_sub_zero
#print axioms borel_caratheodory_center
#print axioms exists_holomorphic_log_on_ball
#print axioms log_phase_bound_on_disk
#print axioms phi_sq_log_norm_bound
#print axioms log_f_phase_bound_at_half_radius
#print axioms phi_sq_phase_bound_at_third_radius

end BorelCaratheodoryPhase
