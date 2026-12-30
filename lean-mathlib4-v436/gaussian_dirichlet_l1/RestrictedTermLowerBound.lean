import Mathlib
import ExactGaussianLargeY
import ExactGaussianSmallY
import ExactGaussianSmallYCore
import SharpDirichletWeightedLp

noncomputable section

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

/-!
# Restricted-term lower bounds for Gaussian box-indicator approximations

This module formalizes the two halves of the mathematical truth for the
Gaussian box-indicator approximation problem on `ℤ^D`:

1. Unrestricted complex-modulated construction error bounds.
2. Sharp lower bounds on `N(D, B, ε)` inside restricted classes.
-/

/-- Gaussian-smoothed box integral on `[-1/2, B - 1/2]`, evaluated at `x`
with Gaussian scale parameter `s`. -/
def smoothBox (B : ℕ) (s x : ℝ) : ℝ :=
  ∫ t in (-(1 / 2 : ℝ))..((B : ℝ) - 1 / 2),
    Real.sqrt s * Real.exp (-Real.pi * s * (x - t) ^ 2)

/-- Heat kernel along the logarithmic scale variable `u` at spatial point `v`. -/
def heatKernel (u v : ℝ) : ℝ :=
  (v / 2) * Real.exp (u / 2) * Real.exp (-Real.pi * Real.exp u * v ^ 2)

/-- Two-term complex-modulated derivative approximation kernel. -/
def modHeatKernel (η u v : ℝ) : ℂ :=
  (1 / (8 * (Real.pi : ℂ) * Complex.I * (η : ℂ))) *
    (Complex.exp (-(Real.pi : ℂ) * (Real.exp u * v ^ 2 : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (η * Real.exp (u / 2) * v : ℂ)) -
      Complex.exp (-(Real.pi : ℂ) * (Real.exp u * v ^ 2 : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (η * Real.exp (u / 2) * v : ℂ)))

/-- Degree-5 polynomial sausage map on `ℂ`. -/
def sausage5 (z : ℂ) : ℂ :=
  (120 * z + 20 * z ^ 3 + 9 * z ^ 5) / 149

/-- Real restriction of the degree-5 polynomial sausage map. -/
def sausage5Real (x : ℝ) : ℝ :=
  (120 * x + 20 * x ^ 3 + 9 * x ^ 5) / 149

/-- Positive diagonal unmodulated Gaussian atom on `ℤ^D`. -/
def posDiagAtom {D : ℕ} (w : ℝ) (y c : Fin D → ℝ) (z : Fin D → ℤ) : ℝ :=
  w * Real.exp (-Real.pi * ∑ j : Fin D, y j * ((z j : ℝ) - c j) ^ 2)

/-- Distance from `x` to the boundary of the discrete box `{0, ..., B - 1}`. -/
def bdist (B : ℕ) (x : ℤ) : ℝ :=
  min ((x : ℝ) + 1) ((B : ℝ) - x)

/-- Harmonic boundary-distance sum over the interior interval `[r, B - 1 - r]`. -/
def S1 (B r : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc (r : ℤ) ((B : ℤ) - 1 - r), (bdist B x)⁻¹

/-- Box indicator function on `ℤ^D` with values in `ℝ`. -/
def boxIndicatorReal {D : ℕ} (B : ℕ) (z : Fin D → ℤ) : ℝ :=
  if (∀ j : Fin D, 0 ≤ z j ∧ z j < B) then 1 else 0

/-! ## Section 1.1: 1D Gaussian-smoothed box and heat-equation identity -/

lemma hasDerivAt_gaussian_scale_u {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun u : ℝ => (u / (2 * Real.sqrt s)) * Real.exp (-Real.pi * s * u ^ 2))
      ((1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * u ^ 2) *
        Real.exp (-Real.pi * s * u ^ 2)) u := by
  have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
  have h1 : HasDerivAt (fun u : ℝ => u / (2 * Real.sqrt s)) (1 / (2 * Real.sqrt s)) u := by
    simpa using (hasDerivAt_id u).div_const (2 * Real.sqrt s)
  have h2 : HasDerivAt (fun u : ℝ => -Real.pi * s * u ^ 2) ((-Real.pi * s) * (2 * u)) u := by
    have h := (hasDerivAt_pow 2 u).const_mul (-Real.pi * s)
    simpa [mul_assoc] using h
  have h3 : HasDerivAt (fun u : ℝ => Real.exp (-Real.pi * s * u ^ 2))
      (Real.exp (-Real.pi * s * u ^ 2) * ((-Real.pi * s) * (2 * u))) u :=
    h2.exp
  have h4 := h1.mul h3
  convert h4 using 1
  have hexp_ne : Real.exp (-Real.pi * s * u ^ 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hsqrt_ne, hexp_ne]
  rw [hsq]
  ring

theorem hasDerivAt_gaussian_scale {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt s * Real.exp (-Real.pi * s * u ^ 2))
      (deriv (fun u : ℝ => (u / (2 * Real.sqrt s)) * Real.exp (-Real.pi * s * u ^ 2)) u) s := by
  rw [(hasDerivAt_gaussian_scale_u hs u).deriv]
  have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
  have h1 : HasDerivAt (fun s : ℝ => Real.sqrt s) (1 / (2 * Real.sqrt s)) s :=
    Real.hasDerivAt_sqrt (ne_of_gt hs)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-Real.pi * s * u ^ 2))
      (Real.exp (-Real.pi * s * u ^ 2) * (-Real.pi * u ^ 2)) s := by
    have hpoly : HasDerivAt (fun s : ℝ => -Real.pi * s * u ^ 2) (-Real.pi * u ^ 2) s := by
      have h := (hasDerivAt_id s).const_mul (-Real.pi * u ^ 2)
      convert h using 1
      · funext y
        dsimp
        ring
      · ring
    exact hpoly.exp
  have h3 := h1.mul h2
  convert h3 using 1
  have hexp_ne : Real.exp (-Real.pi * s * u ^ 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hsqrt_ne, hexp_ne]
  rw [hsq]
  ring

lemma hasDerivAt_gaussian_t {s : ℝ} (hs : 0 < s) (x t : ℝ) :
    HasDerivAt (fun t : ℝ => ((t - x) / (2 * Real.sqrt s)) * Real.exp (-Real.pi * s * (x - t) ^ 2))
      ((1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2) *
        Real.exp (-Real.pi * s * (x - t) ^ 2)) t := by
  have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
  have h1 : HasDerivAt (fun t : ℝ => (t - x) / (2 * Real.sqrt s)) (1 / (2 * Real.sqrt s)) t := by
    have h := ((hasDerivAt_id t).sub_const x).div_const (2 * Real.sqrt s)
    simpa only [id] using h
  have hinner : HasDerivAt (fun t : ℝ => x - t) (-1) t := by
    have h := (hasDerivAt_const t x).sub (hasDerivAt_id t)
    convert h using 1
    · funext y; rfl
    · ring
  have hsqderiv : HasDerivAt (fun t : ℝ => (x - t) ^ 2) (2 * (x - t) * (-1)) t := by
    have h := hinner.pow 2
    convert h using 1
    ring
  have hpoly : HasDerivAt (fun t : ℝ => -Real.pi * s * (x - t) ^ 2)
      (-Real.pi * s * (2 * (x - t) * (-1))) t := hsqderiv.const_mul (-Real.pi * s)
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (-Real.pi * s * (x - t) ^ 2))
      (Real.exp (-Real.pi * s * (x - t) ^ 2) * (-Real.pi * s * (2 * (x - t) * (-1)))) t :=
    hpoly.exp
  have h4 := h1.mul h3
  convert h4 using 1
  have hexp_ne : Real.exp (-Real.pi * s * (x - t) ^ 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hsqrt_ne, hexp_ne]
  rw [hsq]
  ring

private lemma hasDerivAt_smoothBox_boundary (B : ℕ) (x : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (fun s : ℝ => smoothBox B s x)
      ((x + 1 / 2) / (2 * Real.sqrt s₀) * Real.exp (-Real.pi * s₀ * (x + 1 / 2) ^ 2) +
       (((B : ℝ) - 1 / 2 - x) / (2 * Real.sqrt s₀) *
          Real.exp (-Real.pi * s₀ * (x - ((B : ℝ) - 1 / 2)) ^ 2))) s₀ := by
  let l : ℝ := -(1 / 2)
  let r : ℝ := (B : ℝ) - 1 / 2
  have hlr : l ≤ r := by
    dsimp [l, r]
    have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioc l r)
  let F : ℝ → ℝ → ℝ := fun s t => Real.sqrt s * Real.exp (-Real.pi * s * (x - t) ^ 2)
  let F' : ℝ → ℝ → ℝ := fun s t =>
    (1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2) *
      Real.exp (-Real.pi * s * (x - t) ^ 2)
  let M : ℝ := max |x - l| |x - r|
  let C : ℝ := 1 / (2 * Real.sqrt (s₀ / 2)) + Real.pi * Real.sqrt (2 * s₀) * M ^ 2
  have hs_nhds : Set.Ioo (s₀ / 2) (2 * s₀) ∈ 𝓝 s₀ :=
    isOpen_Ioo.mem_nhds (by constructor <;> linarith)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ := by
    refine Eventually.of_forall ?_
    intro s
    exact (by fun_prop : Continuous (fun t : ℝ => F s t)).aestronglyMeasurable
  have hF_int : Integrable (F s₀) μ := by
    change IntegrableOn (fun t : ℝ => F s₀ t) (Set.Ioc l r) volume
    exact Continuous.integrableOn_Ioc (by fun_prop : Continuous (fun t : ℝ => F s₀ t))
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    exact (by fun_prop : Continuous (fun t : ℝ => F' s₀ t)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ Set.Ioo (s₀ / 2) (2 * s₀), ‖F' s t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht s hs
    have ht_lr : l < t ∧ t ≤ r := ht
    have hs_lo : s₀ / 2 < s := hs.1
    have hs_hi : s < 2 * s₀ := hs.2
    have hs_pos : 0 < s := by linarith
    have hsqrt_le : Real.sqrt s ≤ Real.sqrt (2 * s₀) := Real.sqrt_le_sqrt (le_of_lt hs_hi)
    have hsqrt_ge : Real.sqrt (s₀ / 2) ≤ Real.sqrt s := Real.sqrt_le_sqrt (le_of_lt hs_lo)
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos_of_pos hs_pos
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have hxt : |x - t| ≤ M := by
      apply abs_le.mpr
      constructor
      · have htr : t ≤ r := ht_lr.2
        have h1 : t - x ≤ r - x := by linarith
        have h2 : r - x ≤ |x - r| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        have h3 : |x - r| ≤ M := le_max_right _ _
        linarith
      · have htl : l ≤ t := le_of_lt ht_lr.1
        have h1 : x - t ≤ x - l := by linarith
        have h2 : x - l ≤ |x - l| := le_abs_self _
        have h3 : |x - l| ≤ M := le_max_left _ _
        linarith
    have hxt2 : (x - t) ^ 2 ≤ M ^ 2 := by
      have h1 : |x - t| ^ 2 ≤ M ^ 2 := by
        nlinarith [hxt, abs_nonneg (x - t), hM_nonneg]
      simpa [sq_abs] using h1
    have hexp_le_one : Real.exp (-Real.pi * s * (x - t) ^ 2) ≤ 1 := by
      have hnonneg : 0 ≤ Real.pi * s * (x - t) ^ 2 := by positivity
      calc
        Real.exp (-Real.pi * s * (x - t) ^ 2) ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          linarith
        _ = 1 := Real.exp_zero
    have hinv_le : 1 / (2 * Real.sqrt s) ≤ 1 / (2 * Real.sqrt (s₀ / 2)) := by
      have hpos : 0 < 2 * Real.sqrt (s₀ / 2) := by
        have : 0 < Real.sqrt (s₀ / 2) := Real.sqrt_pos_of_pos (by linarith)
        positivity
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith [hsqrt_ge]
    have hterm_le : Real.pi * Real.sqrt s * (x - t) ^ 2 ≤ Real.pi * Real.sqrt (2 * s₀) * M ^ 2 := by
      have h1 : Real.sqrt s * (x - t) ^ 2 ≤ Real.sqrt (2 * s₀) * M ^ 2 := by
        apply mul_le_mul hsqrt_le hxt2 (sq_nonneg _) (Real.sqrt_nonneg _)
      calc
        Real.pi * Real.sqrt s * (x - t) ^ 2 = Real.pi * (Real.sqrt s * (x - t) ^ 2) := by ring
        _ ≤ Real.pi * (Real.sqrt (2 * s₀) * M ^ 2) :=
          mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        _ = Real.pi * Real.sqrt (2 * s₀) * M ^ 2 := by ring
    have hA : 0 ≤ 1 / (2 * Real.sqrt s) := by positivity
    have hBterm : 0 ≤ Real.pi * Real.sqrt s * (x - t) ^ 2 := by positivity
    have hsum : |1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2| ≤ C := by
      have h1 : 1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2 ≤ C := by
        dsimp [C]
        linarith
      have h2 : Real.pi * Real.sqrt s * (x - t) ^ 2 - 1 / (2 * Real.sqrt s) ≤ C := by
        dsimp [C]
        linarith
      exact abs_le.mpr ⟨by linarith, h1⟩
    calc
      ‖F' s t‖ = |(1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2) *
          Real.exp (-Real.pi * s * (x - t) ^ 2)| := rfl
      _ = |1 / (2 * Real.sqrt s) - Real.pi * Real.sqrt s * (x - t) ^ 2| *
          Real.exp (-Real.pi * s * (x - t) ^ 2) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ C * 1 := by
        apply mul_le_mul hsum hexp_le_one (Real.exp_pos _).le (by
          dsimp [C]
          positivity)
      _ = C := mul_one C
  have hC_int : Integrable (fun _ : ℝ => C) μ := by
    change IntegrableOn (fun _ : ℝ => C) (Set.Ioc l r) volume
    exact Continuous.integrableOn_Ioc continuous_const
  have h_diff : ∀ᵐ t ∂μ, ∀ s ∈ Set.Ioo (s₀ / 2) (2 * s₀),
      HasDerivAt (fun s : ℝ => F s t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _ht s hs
    have hs_pos : 0 < s := by linarith [hs.1, hs₀]
    have h := hasDerivAt_gaussian_scale hs_pos (x - t)
    rw [(hasDerivAt_gaussian_scale_u hs_pos (x - t)).deriv] at h
    simpa [F, F'] using h
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (𝕜 := ℝ) (E := ℝ) (F := F) (F' := F') (x₀ := s₀)
    (bound := fun _ => C) hs_nhds hF_meas hF_int hF'_meas h_bound hC_int h_diff
  have hfun : (fun s : ℝ => ∫ t, F s t ∂μ) = fun s : ℝ => smoothBox B s x := by
    funext s
    rw [smoothBox, ← intervalIntegral.integral_of_le hlr]
  let G : ℝ → ℝ := fun t =>
    ((t - x) / (2 * Real.sqrt s₀)) * Real.exp (-Real.pi * s₀ * (x - t) ^ 2)
  have hF'_eq : (∫ t, F' s₀ t ∂μ) = G r - G l := by
    change (∫ t in Set.Ioc l r, F' s₀ t) = G r - G l
    rw [← intervalIntegral.integral_of_le hlr]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro t _ht
      exact hasDerivAt_gaussian_t hs₀ x t
    · exact Continuous.intervalIntegrable (by fun_prop : Continuous (fun t : ℝ => F' s₀ t)) l r
  have hGrGl : G r - G l =
      ((x + 1 / 2) / (2 * Real.sqrt s₀) * Real.exp (-Real.pi * s₀ * (x + 1 / 2) ^ 2) +
       (((B : ℝ) - 1 / 2 - x) / (2 * Real.sqrt s₀) *
          Real.exp (-Real.pi * s₀ * (x - ((B : ℝ) - 1 / 2)) ^ 2))) := by
    dsimp [G, l, r]
    have hBx : (B : ℝ) - 1 / 2 - x = -(x - ((B : ℝ) - 1 / 2)) := by ring
    have hlx : -(1 / 2 : ℝ) - x = -(x + 1 / 2) := by ring
    have hxr : x - ((B : ℝ) - 1 / 2) = x - ((B : ℝ) - 1 / 2) := rfl
    rw [hBx, hlx]
    ring_nf
  rw [hfun, hF'_eq, hGrGl] at hmain
  exact hmain.2

private lemma sqrt_exp_eq (u : ℝ) : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp]
  ring_nf

private lemma heatKernel_boundary_eq (B : ℕ) (x u : ℝ) :
    ((x + 1 / 2) / (2 * Real.sqrt (Real.exp u)) *
        Real.exp (-Real.pi * Real.exp u * (x + 1 / 2) ^ 2) +
      (((B : ℝ) - 1 / 2 - x) / (2 * Real.sqrt (Real.exp u)) *
        Real.exp (-Real.pi * Real.exp u * (x - ((B : ℝ) - 1 / 2)) ^ 2))) * Real.exp u =
    heatKernel u (x + 1 / 2) - heatKernel u (x - (B : ℝ) + 1 / 2) := by
  rw [sqrt_exp_eq]
  have hne : Real.exp (u / 2) ≠ 0 := Real.exp_ne_zero _
  have hEu : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have harg2 : x - (B : ℝ) + 1 / 2 = x - ((B : ℝ) - 1 / 2) := by ring
  have harg1 : (B : ℝ) - 1 / 2 - x = -(x - ((B : ℝ) - 1 / 2)) := by ring
  rw [harg2, harg1]
  dsimp [heatKernel]
  rw [hEu]
  field_simp [hne]
  ring

theorem heat_equation_box_identity (B : ℕ) (hB : 2 ≤ B) (α : ℝ)
    (hα : 1 / (B : ℝ) ^ 2 < α) (x : ℝ) :
    smoothBox B α x = smoothBox B (1 / (B : ℝ) ^ 2) x +
      ∫ u in (-2 * Real.log B)..(Real.log α),
        (heatKernel u (x + 1 / 2) - heatKernel u (x - (B : ℝ) + 1 / 2)) := by
  let a : ℝ := 1 / (B : ℝ) ^ 2
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have ha_pos : 0 < a := by
    dsimp [a]
    positivity
  have ha_lt : a < α := hα
  have hα_pos : 0 < α := lt_trans ha_pos ha_lt
  let H : ℝ → ℝ := fun s =>
    (x + 1 / 2) / (2 * Real.sqrt s) * Real.exp (-Real.pi * s * (x + 1 / 2) ^ 2) +
    (((B : ℝ) - 1 / 2 - x) / (2 * Real.sqrt s) *
      Real.exp (-Real.pi * s * (x - ((B : ℝ) - 1 / 2)) ^ 2))
  have hH_Ioi : ContinuousOn H (Set.Ioi (0 : ℝ)) := by
    have hsqrt : ContinuousOn (fun s : ℝ => Real.sqrt s) (Set.Ioi (0 : ℝ)) :=
      Real.continuous_sqrt.continuousOn
    have hne : ∀ s ∈ Set.Ioi (0 : ℝ), 2 * Real.sqrt s ≠ 0 := by
      intro s hs
      have hs0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
      positivity
    have hc1 : ContinuousOn (fun s : ℝ => (x + 1 / 2) / (2 * Real.sqrt s)) (Set.Ioi (0 : ℝ)) :=
      ContinuousOn.div continuousOn_const (continuousOn_const.mul hsqrt) hne
    have hc2 : ContinuousOn (fun s : ℝ =>
        Real.exp (-Real.pi * s * (x + 1 / 2) ^ 2)) (Set.Ioi (0 : ℝ)) :=
      Real.continuous_exp.comp_continuousOn
        (((continuous_const.mul continuous_id).mul continuous_const).continuousOn)
    have hc3 : ContinuousOn (fun s : ℝ =>
        ((B : ℝ) - 1 / 2 - x) / (2 * Real.sqrt s)) (Set.Ioi (0 : ℝ)) :=
      ContinuousOn.div continuousOn_const (continuousOn_const.mul hsqrt) hne
    have hc4 : ContinuousOn (fun s : ℝ =>
        Real.exp (-Real.pi * s * (x - ((B : ℝ) - 1 / 2)) ^ 2)) (Set.Ioi (0 : ℝ)) :=
      Real.continuous_exp.comp_continuousOn
        (((continuous_const.mul continuous_id).mul continuous_const).continuousOn)
    exact (hc1.mul hc2).add (hc3.mul hc4)
  have hH_Icc : ContinuousOn H (Set.Icc a α) :=
    hH_Ioi.mono (by intro s hs; exact lt_of_lt_of_le ha_pos hs.1)
  have hH_uIcc : ContinuousOn H (Set.uIcc a α) := by
    rw [Set.uIcc_of_le (le_of_lt ha_lt)]
    exact hH_Icc
  have hint_H : IntervalIntegrable H volume a α := hH_uIcc.intervalIntegrable
  have hderiv : ∀ s ∈ Set.uIcc a α, HasDerivAt (fun s : ℝ => smoothBox B s x) (H s) s := by
    rw [Set.uIcc_of_le (le_of_lt ha_lt)]
    intro s hs
    exact hasDerivAt_smoothBox_boundary B x (lt_of_lt_of_le ha_pos hs.1)
  have hftc : ∫ s in a..α, H s = smoothBox B α x - smoothBox B a x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_H
  have hchange : ∫ s in a..α, H s =
      ∫ u in Real.log a..Real.log α, H (Real.exp u) * Real.exp u := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := Real.exp) (f' := Real.exp) (g := H)
      (a := Real.log a) (b := Real.log α)
      (fun u _hu => Real.hasDerivAt_exp u)
      Real.continuous_exp.continuousOn
      (hH_Ioi.mono (by
        rintro _ ⟨u, _hu, rfl⟩
        exact Real.exp_pos u))
    rw [Real.exp_log ha_pos, Real.exp_log hα_pos] at hcomp
    exact hcomp.symm
  have hintegrand : ∀ u : ℝ, H (Real.exp u) * Real.exp u =
      heatKernel u (x + 1 / 2) - heatKernel u (x - (B : ℝ) + 1 / 2) := by
    intro u
    dsimp [H]
    exact heatKernel_boundary_eq B x u
  have hlog_a : Real.log a = -2 * Real.log B := by
    dsimp [a]
    rw [one_div, Real.log_inv, Real.log_pow]
    norm_num
  calc
    smoothBox B α x = smoothBox B a x + ∫ s in a..α, H s := by
      rw [hftc]
      ring
    _ = smoothBox B a x +
        ∫ u in Real.log a..Real.log α, H (Real.exp u) * Real.exp u := by
      rw [hchange]
    _ = smoothBox B a x +
        ∫ u in (-2 * Real.log B)..(Real.log α),
          (heatKernel u (x + 1 / 2) - heatKernel u (x - (B : ℝ) + 1 / 2)) := by
      rw [hlog_a]
      congr 1
      exact intervalIntegral.integral_congr (fun u _hu => hintegrand u)

/-! ## Section 1.2: 1D pointwise and weighted `ℓ¹(ℤ)` error bounds -/

private def gaussian1D (s u : ℝ) : ℝ :=
  Real.sqrt s * Real.exp (-Real.pi * s * u ^ 2)

private lemma smoothBox_eq_gaussian1D_interval (B : ℕ) (s x : ℝ) :
    smoothBox B s x =
      ∫ u in (-(1 / 2) - x)..((B : ℝ) - 1 / 2 - x), gaussian1D s u := by
  rw [smoothBox]
  rw [← intervalIntegral.integral_comp_sub_right (f := gaussian1D s) (d := x)
    (a := -(1 / 2 : ℝ)) (b := (B : ℝ) - 1 / 2)]
  apply intervalIntegral.integral_congr
  intro t _ht
  dsimp [gaussian1D]
  rw [show (x - t) ^ 2 = (t - x) ^ 2 by ring]

private lemma gaussian1D_nonneg (s u : ℝ) : 0 ≤ gaussian1D s u := by
  dsimp [gaussian1D]
  positivity

private lemma gaussian1D_even (s u : ℝ) : gaussian1D s (-u) = gaussian1D s u := by
  dsimp [gaussian1D]
  rw [neg_sq]

private lemma continuous_gaussian1D (s : ℝ) : Continuous (gaussian1D s) := by
  change Continuous (fun u : ℝ => Real.sqrt s * Real.exp (-Real.pi * s * u ^ 2))
  fun_prop

private lemma integrable_gaussian1D {s : ℝ} (hs : 0 < s) :
    Integrable (gaussian1D s) volume := by
  have hb : 0 < Real.pi * s := by positivity
  have h := (integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt s)
  convert h using 1
  funext u
  dsimp [gaussian1D]
  ring_nf

private lemma integrableOn_gaussian1D_Ioi {s : ℝ} (hs : 0 < s) (d : ℝ) :
    IntegrableOn (gaussian1D s) (Set.Ioi d) volume :=
  (integrable_gaussian1D hs).integrableOn

private lemma integrableOn_gaussian1D_Iic {s : ℝ} (hs : 0 < s) (d : ℝ) :
    IntegrableOn (gaussian1D s) (Set.Iic d) volume :=
  (integrable_gaussian1D hs).integrableOn

private lemma gaussian1D_total_integral {s : ℝ} (hs : 0 < s) :
    ∫ u : ℝ, gaussian1D s u = 1 := by
  dsimp [gaussian1D]
  have hb : 0 < Real.pi * s := by positivity
  have hg : ∫ u : ℝ, Real.exp (-Real.pi * s * u ^ 2) =
      Real.sqrt (Real.pi / (Real.pi * s)) := by
    simpa [neg_mul, mul_assoc] using integral_gaussian (Real.pi * s)
  rw [MeasureTheory.integral_const_mul, hg]
  have hratio : Real.pi / (Real.pi * s) = 1 / s := by
    field_simp [Real.pi_ne_zero, hs.ne']
  rw [hratio, Real.sqrt_div' 1 (le_of_lt hs), Real.sqrt_one]
  have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  field_simp [hsqrt_ne]

theorem erfc_gaussian_tail_bound {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∫ t in Set.Ioi d, Real.sqrt a * Real.exp (-Real.pi * a * t ^ 2) ≤
      (1 / (2 * Real.pi * Real.sqrt a * d)) * Real.exp (-Real.pi * a * d ^ 2) := by
  let f : ℝ → ℝ := fun t => -Real.exp (-Real.pi * a * t ^ 2) / (2 * Real.pi * a)
  have hderiv : ∀ t ∈ Set.Ici d, HasDerivAt f (t * Real.exp (-Real.pi * a * t ^ 2)) t := by
    intro t _ht
    have hpoly : HasDerivAt (fun t : ℝ => -Real.pi * a * t ^ 2) ((-Real.pi * a) * (2 * t)) t := by
      have h := (hasDerivAt_pow 2 t).const_mul (-Real.pi * a)
      convert h using 1
      ring
    have hexp := hpoly.exp
    have hdiv := hexp.neg.div_const (2 * Real.pi * a)
    convert hdiv using 1
    have hne : 2 * Real.pi * a ≠ 0 := by positivity
    field_simp [hne]
  have hpoly_tendsto : Tendsto (fun t : ℝ => (-Real.pi * a) * t ^ 2) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by have hpi := Real.pi_pos; nlinarith : -Real.pi * a < 0)
      (Filter.tendsto_pow_atTop (n := 2) (by norm_num))
  have hexp_tendsto : Tendsto (fun t : ℝ => Real.exp (-Real.pi * a * t ^ 2)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp hpoly_tendsto
    simpa [Function.comp_def, neg_mul, mul_assoc] using h
  have hf_tendsto : Tendsto f atTop (𝓝 0) := by
    have h := hexp_tendsto.const_mul (-1 / (2 * Real.pi * a))
    have hfun : (fun t : ℝ => (-1 / (2 * Real.pi * a)) * Real.exp (-Real.pi * a * t ^ 2)) = f := by
      funext t
      dsimp [f]
      ring_nf
    rw [hfun] at h
    simpa using h
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-Real.pi * a * t ^ 2)) (Set.Ioi d) := by
    have hb : 0 < Real.pi * a := by positivity
    have h0 := (integrable_mul_exp_neg_mul_sq hb).integrableOn (s := Set.Ioi d)
    convert h0 using 1
    funext t
    ring_nf
  have hInt : ∫ t in Set.Ioi d, t * Real.exp (-Real.pi * a * t ^ 2) =
      Real.exp (-Real.pi * a * d ^ 2) / (2 * Real.pi * a) := by
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := d) (f := f) (f' := fun t : ℝ => t * Real.exp (-Real.pi * a * t ^ 2))
      hderiv hint hf_tendsto
    dsimp [f] at hftc
    rw [hftc]
    ring
  have hmono : ∫ t in Set.Ioi d, Real.sqrt a * Real.exp (-Real.pi * a * t ^ 2) ≤
      (Real.sqrt a / d) * ∫ t in Set.Ioi d, t * Real.exp (-Real.pi * a * t ^ 2) := by
    have heq : (Real.sqrt a / d) * ∫ t in Set.Ioi d, t * Real.exp (-Real.pi * a * t ^ 2) =
        ∫ t in Set.Ioi d, (Real.sqrt a / d) * t * Real.exp (-Real.pi * a * t ^ 2) := by
      rw [show (∫ t in Set.Ioi d, (Real.sqrt a / d) * t * Real.exp (-Real.pi * a * t ^ 2)) =
          ∫ t in Set.Ioi d, (Real.sqrt a / d) * (t * Real.exp (-Real.pi * a * t ^ 2)) by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        intro t _ht
        ring]
      rw [MeasureTheory.integral_const_mul]
    rw [heq]
    have hintL : IntegrableOn (fun t : ℝ => Real.sqrt a * Real.exp (-Real.pi * a * t ^ 2))
        (Set.Ioi d) := by
      have h := (integrable_gaussian1D ha).integrableOn (s := Set.Ioi d)
      convert h using 1
      funext t
      dsimp [gaussian1D]
    have hintR : IntegrableOn (fun t : ℝ => (Real.sqrt a / d) * t * Real.exp (-Real.pi * a * t ^ 2))
        (Set.Ioi d) := by
      have hb : 0 < Real.pi * a := by positivity
      have h0 := ((integrable_mul_exp_neg_mul_sq hb).const_mul (Real.sqrt a / d)).integrableOn
        (s := Set.Ioi d)
      convert h0 using 1
      funext t
      ring_nf
    apply MeasureTheory.setIntegral_mono_on hintL hintR measurableSet_Ioi
    intro t ht
    have ht_gt : d < t := ht
    have hratio : 1 ≤ t / d := (one_le_div hd).mpr (le_of_lt ht_gt)
    have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hcoef : Real.sqrt a ≤ (Real.sqrt a / d) * t := by
      have h1 : Real.sqrt a * 1 ≤ Real.sqrt a * (t / d) :=
        mul_le_mul_of_nonneg_left hratio (le_of_lt hsqrt_pos)
      calc
        Real.sqrt a = Real.sqrt a * 1 := (mul_one _).symm
        _ ≤ Real.sqrt a * (t / d) := h1
        _ = (Real.sqrt a / d) * t := by field_simp [hd.ne']
    calc
      Real.sqrt a * Real.exp (-Real.pi * a * t ^ 2)
          ≤ ((Real.sqrt a / d) * t) * Real.exp (-Real.pi * a * t ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef (le_of_lt (Real.exp_pos _))
      _ = (Real.sqrt a / d) * t * Real.exp (-Real.pi * a * t ^ 2) := by ring
  calc
    ∫ t in Set.Ioi d, Real.sqrt a * Real.exp (-Real.pi * a * t ^ 2)
        ≤ (Real.sqrt a / d) * ∫ t in Set.Ioi d, t * Real.exp (-Real.pi * a * t ^ 2) := hmono
    _ = (Real.sqrt a / d) * (Real.exp (-Real.pi * a * d ^ 2) / (2 * Real.pi * a)) := by
      rw [hInt]
    _ = (1 / (2 * Real.pi * Real.sqrt a * d)) * Real.exp (-Real.pi * a * d ^ 2) := by
      have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
      have hsqrt_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
      field_simp [hsqrt_ne, hd.ne', Real.pi_ne_zero, ha.ne']
      nlinarith [hsq]

private lemma erfc_coeff_le_one {a d : ℝ} (ha : 4 ≤ a) (hd : 1 / 2 ≤ d) :
    1 / (2 * Real.pi * Real.sqrt a * d) ≤ 1 := by
  have hsqrt : (2 : ℝ) ≤ Real.sqrt a := by
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg a, hsq]
  have hdpos : 0 < d := by linarith
  have hprod : (1 : ℝ) ≤ Real.sqrt a * d := by
    have h := mul_le_mul hsqrt hd (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by linarith : (0 : ℝ) ≤ Real.sqrt a)
    norm_num at h
    exact h
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hden : (1 : ℝ) ≤ 2 * Real.pi * Real.sqrt a * d := by
    have h := mul_le_mul h2pi hprod (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    simpa [mul_assoc] using h
  rw [div_le_one (by positivity)]
  exact hden

private lemma gaussian1D_Ioi_bound {s : ℝ} (hs : 4 ≤ s) {d : ℝ} (hd : 1 / 2 ≤ d) :
    ∫ u in Set.Ioi d, gaussian1D s u ≤ Real.exp (-Real.pi * s * d ^ 2) := by
  have hdpos : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  change ∫ t in Set.Ioi d, Real.sqrt s * Real.exp (-Real.pi * s * t ^ 2) ≤
    Real.exp (-Real.pi * s * d ^ 2)
  have h := erfc_gaussian_tail_bound hs0 hdpos
  have hcoeff := erfc_coeff_le_one hs hd
  calc
    ∫ t in Set.Ioi d, Real.sqrt s * Real.exp (-Real.pi * s * t ^ 2)
        ≤ (1 / (2 * Real.pi * Real.sqrt s * d)) * Real.exp (-Real.pi * s * d ^ 2) := h
    _ ≤ 1 * Real.exp (-Real.pi * s * d ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * s * d ^ 2) := one_mul _

private lemma smoothBox_nonneg (B : ℕ) (s x : ℝ) :
    0 ≤ smoothBox B s x := by
  rw [smoothBox_eq_gaussian1D_interval]
  apply intervalIntegral.integral_nonneg
  · have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    linarith
  · intro u _hu
    exact gaussian1D_nonneg s u

private lemma smoothBox_neg_bound {B : ℕ} {α : ℝ} (hα : 4 ≤ α) (z : ℤ) (hz : z < 0) :
    0 ≤ smoothBox B α (z : ℝ) ∧
      smoothBox B α (z : ℝ) ≤ Real.exp (-Real.pi * α * ((z : ℝ) + 1 / 2) ^ 2) := by
  have hα0 : 0 < α := by linarith
  constructor
  · exact smoothBox_nonneg B α (z : ℝ)
  · rw [smoothBox_eq_gaussian1D_interval]
    have hz1 : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    set a : ℝ := -(1 / 2) - (z : ℝ) with ha_def
    set b : ℝ := (B : ℝ) - 1 / 2 - (z : ℝ) with hb_def
    have ha_ge : 1 / 2 ≤ a := by dsimp [a]; linarith
    have hsplit : (∫ u in a..b, gaussian1D α u) + (∫ u in Set.Ioi b, gaussian1D α u) =
        ∫ u in Set.Ioi a, gaussian1D α u :=
      intervalIntegral.integral_interval_add_Ioi'
        ((continuous_gaussian1D α).intervalIntegrable a b)
        (integrableOn_gaussian1D_Ioi hα0 b)
    have htail_nonneg : 0 ≤ ∫ u in Set.Ioi b, gaussian1D α u :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun u _ => gaussian1D_nonneg α u)
    have hle : ∫ u in a..b, gaussian1D α u ≤ ∫ u in Set.Ioi a, gaussian1D α u := by
      linarith
    calc
      ∫ u in a..b, gaussian1D α u ≤ ∫ u in Set.Ioi a, gaussian1D α u := hle
      _ ≤ Real.exp (-Real.pi * α * a ^ 2) := gaussian1D_Ioi_bound hα ha_ge
      _ = Real.exp (-Real.pi * α * ((z : ℝ) + 1 / 2) ^ 2) := by
        congr 1
        dsimp [a]
        ring

private lemma smoothBox_ge_B_bound {B : ℕ} {α : ℝ} (hα : 4 ≤ α) (z : ℤ)
    (hz : (B : ℤ) ≤ z) :
    0 ≤ smoothBox B α (z : ℝ) ∧
      smoothBox B α (z : ℝ) ≤
        Real.exp (-Real.pi * α * ((z : ℝ) - (B : ℝ) + 1 / 2) ^ 2) := by
  have hα0 : 0 < α := by linarith
  constructor
  · exact smoothBox_nonneg B α (z : ℝ)
  · rw [smoothBox_eq_gaussian1D_interval]
    set a : ℝ := -(1 / 2) - (z : ℝ)
    set b : ℝ := (B : ℝ) - 1 / 2 - (z : ℝ)
    set d : ℝ := (z : ℝ) - (B : ℝ) + 1 / 2
    have hzB : (B : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hd_ge : 1 / 2 ≤ d := by dsimp [d]; linarith
    have hneg_b : -b = d := by dsimp [b, d]; ring
    have hneg_a : -a = (z : ℝ) + 1 / 2 := by dsimp [a]; ring
    have hsub : ∫ u in a..b, gaussian1D α u = ∫ u in -b..-a, gaussian1D α u := by
      have hcomp := intervalIntegral.integral_comp_neg (f := gaussian1D α) (a := a) (b := b)
      simpa [gaussian1D_even] using hcomp
    rw [hsub, hneg_b, hneg_a]
    have hsplit : (∫ u in d..((z : ℝ) + 1 / 2), gaussian1D α u) +
          (∫ u in Set.Ioi ((z : ℝ) + 1 / 2), gaussian1D α u) =
        ∫ u in Set.Ioi d, gaussian1D α u :=
      intervalIntegral.integral_interval_add_Ioi'
        ((continuous_gaussian1D α).intervalIntegrable d ((z : ℝ) + 1 / 2))
        (integrableOn_gaussian1D_Ioi hα0 ((z : ℝ) + 1 / 2))
    have htail_nonneg : 0 ≤ ∫ u in Set.Ioi ((z : ℝ) + 1 / 2), gaussian1D α u :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun u _ => gaussian1D_nonneg α u)
    have hle : ∫ u in d..((z : ℝ) + 1 / 2), gaussian1D α u ≤ ∫ u in Set.Ioi d, gaussian1D α u := by
      linarith
    calc
      ∫ u in d..((z : ℝ) + 1 / 2), gaussian1D α u ≤ ∫ u in Set.Ioi d, gaussian1D α u := hle
      _ ≤ Real.exp (-Real.pi * α * d ^ 2) := gaussian1D_Ioi_bound hα hd_ge
      _ = Real.exp (-Real.pi * α * ((z : ℝ) - (B : ℝ) + 1 / 2) ^ 2) := by rfl

private lemma smoothBox_interior_bound {B : ℕ} {α : ℝ} (hB : 2 ≤ B) (hα : 4 ≤ α)
    (z : ℤ) (hz0 : 0 ≤ z) (hzB : z < B) :
    |smoothBox B α (z : ℝ) - 1| ≤
      Real.exp (-Real.pi * α * ((z : ℝ) + 1 / 2) ^ 2) +
        Real.exp (-Real.pi * α * ((B : ℝ) - 1 / 2 - (z : ℝ)) ^ 2) := by
  have hα0 : 0 < α := by linarith
  rw [smoothBox_eq_gaussian1D_interval]
  set a : ℝ := -(1 / 2) - (z : ℝ)
  set b : ℝ := (B : ℝ) - 1 / 2 - (z : ℝ)
  have hzB' : (z : ℝ) ≤ (B : ℝ) - 1 := by
    have h : z ≤ (B : ℤ) - 1 := by omega
    have h' : (z : ℝ) ≤ ((B : ℤ) - 1 : ℤ) := by exact_mod_cast h
    norm_num at h'
    exact h'
  have ha_neg : a = -((z : ℝ) + 1 / 2) := by dsimp [a]; ring
  have hdL : 1 / 2 ≤ (z : ℝ) + 1 / 2 := by
    have hz0' : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
    linarith
  have hdR : 1 / 2 ≤ b := by
    dsimp [b]
    have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hint_a_ic : IntegrableOn (gaussian1D α) (Set.Iic a) volume :=
    integrableOn_gaussian1D_Iic hα0 a
  have hint_a_ioi : IntegrableOn (gaussian1D α) (Set.Ioi a) volume :=
    integrableOn_gaussian1D_Ioi hα0 a
  have hint_b_ioi : IntegrableOn (gaussian1D α) (Set.Ioi b) volume :=
    integrableOn_gaussian1D_Ioi hα0 b
  have hsplit_Iic := intervalIntegral.integral_Iic_add_Ioi
    (f := gaussian1D α) (b := a) hint_a_ic hint_a_ioi
  have hsplit_ab := intervalIntegral.integral_interval_add_Ioi
    (f := gaussian1D α) (a := a) (b := b) hint_a_ioi hint_b_ioi
  have htotal : ∫ u : ℝ, gaussian1D α u = 1 := gaussian1D_total_integral hα0
  have hone_minus : 1 - (∫ u in a..b, gaussian1D α u) =
      (∫ u in Set.Iic a, gaussian1D α u) + (∫ u in Set.Ioi b, gaussian1D α u) := by
    linarith [hsplit_Iic, hsplit_ab, htotal]
  have hleft_eq : ∫ u in Set.Iic a, gaussian1D α u =
      ∫ u in Set.Ioi ((z : ℝ) + 1 / 2), gaussian1D α u := by
    have hcomp := integral_comp_neg_Iic (c := a) (f := gaussian1D α)
    have hneg_a : -a = (z : ℝ) + 1 / 2 := by rw [ha_neg]; ring
    rw [hneg_a] at hcomp
    simpa [gaussian1D_even] using hcomp
  have hleft_bound : ∫ u in Set.Iic a, gaussian1D α u ≤
      Real.exp (-Real.pi * α * ((z : ℝ) + 1 / 2) ^ 2) := by
    rw [hleft_eq]
    exact gaussian1D_Ioi_bound (s := α) hα hdL
  have hright_bound : ∫ u in Set.Ioi b, gaussian1D α u ≤
      Real.exp (-Real.pi * α * ((B : ℝ) - 1 / 2 - (z : ℝ)) ^ 2) := by
    simpa [b] using gaussian1D_Ioi_bound (s := α) hα (d := b) hdR
  have hnonneg_tail : 0 ≤
      (∫ u in Set.Iic a, gaussian1D α u) + (∫ u in Set.Ioi b, gaussian1D α u) := by
    apply add_nonneg
    · exact MeasureTheory.setIntegral_nonneg measurableSet_Iic (fun u _ => gaussian1D_nonneg α u)
    · exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun u _ => gaussian1D_nonneg α u)
  have hsub_nonneg : 0 ≤ 1 - (∫ u in a..b, gaussian1D α u) := by
    rw [hone_minus]
    exact hnonneg_tail
  have habs : |(∫ u in a..b, gaussian1D α u) - 1| =
      1 - (∫ u in a..b, gaussian1D α u) := by
    rw [abs_of_nonpos (by linarith [hsub_nonneg])]
    ring
  rw [habs, hone_minus]
  exact add_le_add hleft_bound hright_bound

theorem smoothBox_int_pointwise_error {B : ℕ} {α : ℝ} (hB : 2 ≤ B) (hα : 4 ≤ α) (z : ℤ) :
    (z < 0 → 0 ≤ smoothBox B α (z : ℝ) ∧
      smoothBox B α (z : ℝ) ≤ Real.exp (-Real.pi * α * ((z : ℝ) + 1 / 2) ^ 2)) ∧
    ((B : ℤ) ≤ z → 0 ≤ smoothBox B α (z : ℝ) ∧
      smoothBox B α (z : ℝ) ≤
        Real.exp (-Real.pi * α * ((z : ℝ) - (B : ℝ) + 1 / 2) ^ 2)) ∧
    ((0 ≤ z ∧ z < B) → |smoothBox B α (z : ℝ) - 1| ≤
      Real.exp (-Real.pi * α * ((z : ℝ) + 1 / 2) ^ 2) +
        Real.exp (-Real.pi * α * ((B : ℝ) - 1 / 2 - (z : ℝ)) ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    exact smoothBox_neg_bound hα z hz
  · intro hz
    exact smoothBox_ge_B_bound hα z hz
  · rintro ⟨hz0, hzB⟩
    exact smoothBox_interior_bound hB hα z hz0 hzB

/-! ## Section 1.3: 2-term complex-modulated derivative approximation -/

theorem modHeatKernel_eq_sin {η : ℝ} (hη : η ≠ 0) (u v : ℝ) :
    modHeatKernel η u v =
      (((Real.sin (2 * Real.pi * η * Real.exp (u / 2) * v) / (4 * Real.pi * η)) *
        Real.exp (-Real.pi * Real.exp u * v ^ 2) : ℝ) : ℂ) := by
  have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set θ : ℝ := 2 * Real.pi * η * Real.exp (u / 2) * v
  set A : ℝ := -Real.pi * Real.exp u * v ^ 2
  have hplus : -(Real.pi : ℂ) * (Real.exp u * v ^ 2 : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (η * Real.exp (u / 2) * v : ℂ) =
      (A : ℂ) + (θ : ℂ) * Complex.I := by
    dsimp [A, θ]
    push_cast
    ring
  have hminus : -(Real.pi : ℂ) * (Real.exp u * v ^ 2 : ℂ) -
      2 * (Real.pi : ℂ) * Complex.I * (η * Real.exp (u / 2) * v : ℂ) =
      (A : ℂ) - (θ : ℂ) * Complex.I := by
    dsimp [A, θ]
    push_cast
    ring
  have hdiff : Complex.exp (-(Real.pi : ℂ) * (Real.exp u * v ^ 2 : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (η * Real.exp (u / 2) * v : ℂ)) -
      Complex.exp (-(Real.pi : ℂ) * (Real.exp u * v ^ 2 : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (η * Real.exp (u / 2) * v : ℂ)) =
      ((Real.sin θ : ℝ) : ℂ) * (2 * Complex.I) * (Real.exp A : ℂ) := by
    rw [hplus, hminus]
    have hsub_eq : (A : ℂ) - (θ : ℂ) * Complex.I = (A : ℂ) + (-((θ : ℂ) * Complex.I)) := by
      ring
    rw [hsub_eq]
    simp only [Complex.exp_add, ← Complex.ofReal_exp]
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := Complex.exp_ofReal_mul_I θ
    have h2 : Complex.exp (-((θ : ℂ) * Complex.I)) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      have h := Complex.exp_ofReal_mul_I (-θ)
      rw [Complex.ofReal_neg, neg_mul] at h
      rw [h, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [h1, h2]
    ring
  unfold modHeatKernel
  rw [hdiff]
  have hcoeff : (1 / (8 * (Real.pi : ℂ) * Complex.I * (η : ℂ))) *
      (((Real.sin θ : ℝ) : ℂ) * (2 * Complex.I) * (Real.exp A : ℂ)) =
      (((Real.sin θ / (4 * Real.pi * η)) * Real.exp A : ℝ) : ℂ) := by
    push_cast
    field_simp [hηc, hpic, Complex.I_ne_zero]
    ring
  rw [hcoeff]

theorem abs_sin_sub_le_cube_div_six (t : ℝ) :
    |Real.sin t - t| ≤ |t| ^ 3 / 6 := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → |Real.sin s - s| ≤ |s| ^ 3 / 6 := by
    intro s hs
    let f : ℝ → ℝ := fun x => x ^ 3 / 6 - x + Real.sin x
    let g : ℝ → ℝ := fun x => x ^ 2 / 2 - 1 + Real.cos x
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (g x) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
        have h := (hasDerivAt_pow 3 x).div_const 6
        convert h using 1
        norm_num
        ring
      have h2 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
      have h3 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
      have h4 := (h1.sub h2).add h3
      have hder : (x ^ 2 / 2 - 1 + Real.cos x) = g x := by dsimp [g]
      rw [← hder]
      convert h4 using 1
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (x - Real.sin x) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        have h := (hasDerivAt_pow 2 x).div_const 2
        convert h using 1
        norm_num
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - 1) x x := h1.sub_const 1
      have h3 : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
      have h4 := h2.add h3
      have hder : (x + -Real.sin x) = x - Real.sin x := by ring
      rw [← hder]
      convert h4 using 1
    have hg0 : g 0 = 0 := by dsimp [g]; norm_num
    have hf0 : f 0 = 0 := by dsimp [f]; norm_num
    have hg_smooth : Continuous g := by dsimp [g]; fun_prop
    have hsub_cont : Continuous (fun x : ℝ => x - Real.sin x) :=
      continuous_id.sub Real.continuous_sin
    have hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := by
      intro r hr
      have hint : IntervalIntegrable (fun x : ℝ => x - Real.sin x) volume 0 r :=
        hsub_cont.intervalIntegrable 0 r
      have hftc : ∫ x in (0 : ℝ)..r, (x - Real.sin x) = g r - g 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg_deriv x) hint
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..r, (x - Real.sin x) := by
        apply intervalIntegral.integral_nonneg hr
        intro x hx
        exact sub_nonneg.mpr (Real.sin_le hx.1)
      rw [hg0, sub_zero] at hftc
      linarith
    have hf_int : IntervalIntegrable g volume 0 s := hg_smooth.intervalIntegrable 0 s
    have hftc : ∫ x in (0 : ℝ)..s, g x = f s - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf_deriv x) hf_int
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..s, g x := by
      apply intervalIntegral.integral_nonneg hs
      intro x hx
      exact hg_nonneg x hx.1
    rw [hf0, sub_zero] at hftc
    have hf_nonneg : 0 ≤ f s := by linarith
    have h1 : s - Real.sin s ≤ s ^ 3 / 6 := by
      dsimp [f] at hf_nonneg
      linarith
    have h2 : 0 ≤ s - Real.sin s := sub_nonneg.mpr (Real.sin_le hs)
    have h3 : |Real.sin s - s| = s - Real.sin s := by
      rw [abs_of_nonpos (by linarith : Real.sin s - s ≤ 0)]
      ring
    rw [h3, abs_of_nonneg hs]
    exact h1
  by_cases ht : 0 ≤ t
  · exact hnonneg t ht
  · have hpos : 0 ≤ -t := le_of_lt (neg_pos.mpr (not_le.mp ht))
    have h := hnonneg (-t) hpos
    have hfun : Real.sin (-t) - (-t) = -(Real.sin t - t) := by
      rw [Real.sin_neg]; ring
    have hcube : |-t| ^ 3 / 6 = |t| ^ 3 / 6 := by rw [abs_neg]
    have hsym : |Real.sin (-t) - (-t)| = |Real.sin t - t| := by
      rw [hfun, abs_neg]
    rw [← hsym, ← hcube]
    exact h

theorem modHeatKernel_error {η : ℝ} (hη : 0 < η) (u v : ℝ) :
    ‖modHeatKernel η u v - (heatKernel u v : ℂ)‖ ≤
      ((2 * Real.pi * η) ^ 2 / 12) *
        (Real.exp (u / 2) * |v|) ^ 3 *
          Real.exp (-Real.pi * Real.exp u * v ^ 2) := by
  set θ : ℝ := 2 * Real.pi * η * Real.exp (u / 2) * v
  set A : ℝ := -Real.pi * Real.exp u * v ^ 2
  have hmod : modHeatKernel η u v =
      (((Real.sin θ / (4 * Real.pi * η)) * Real.exp A : ℝ) : ℂ) := by
    rw [modHeatKernel_eq_sin (ne_of_gt hη) u v]
  have hθ_coef : θ / (4 * Real.pi * η) = (v / 2) * Real.exp (u / 2) := by
    dsimp [θ]
    have hne : 4 * Real.pi * η ≠ 0 := by positivity
    field_simp [hne, hη.ne', Real.pi_ne_zero]
    ring
  have hheat : (heatKernel u v : ℂ) =
      (((θ / (4 * Real.pi * η)) * Real.exp A : ℝ) : ℂ) := by
    rw [hθ_coef]
    dsimp [heatKernel, A]
  have hdiff : modHeatKernel η u v - (heatKernel u v : ℂ) =
      ((((Real.sin θ - θ) / (4 * Real.pi * η)) * Real.exp A : ℝ) : ℂ) := by
    rw [hmod, hheat]
    push_cast
    ring
  have hθ_abs : |θ| = 2 * Real.pi * η * Real.exp (u / 2) * |v| := by
    have hnonneg : 0 ≤ 2 * Real.pi * η * Real.exp (u / 2) := by positivity
    dsimp [θ]
    rw [abs_mul, abs_of_nonneg hnonneg]
  have hcoef : |θ| ^ 3 / (24 * Real.pi * η) =
      ((2 * Real.pi * η) ^ 2 / 12) * (Real.exp (u / 2) * |v|) ^ 3 := by
    rw [hθ_abs]
    have hne : 24 * Real.pi * η ≠ 0 := by positivity
    field_simp [hne, hη.ne', Real.pi_ne_zero]
    ring
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
  have hpos4 : 0 < 4 * Real.pi * η := by positivity
  have hexpA : 0 < Real.exp A := Real.exp_pos A
  rw [abs_mul, abs_div, abs_of_pos hpos4, abs_of_pos hexpA]
  calc
    |Real.sin θ - θ| / (4 * Real.pi * η) * Real.exp A
        ≤ (|θ| ^ 3 / 6) / (4 * Real.pi * η) * Real.exp A := by
          apply mul_le_mul_of_nonneg_right _ hexpA.le
          exact div_le_div_of_nonneg_right (abs_sin_sub_le_cube_div_six θ) hpos4.le
    _ = (|θ| ^ 3 / (24 * Real.pi * η)) * Real.exp A := by
          field_simp [hpos4.ne']
          ring
    _ = ((2 * Real.pi * η) ^ 2 / 12) * (Real.exp (u / 2) * |v|) ^ 3 * Real.exp A := by
          rw [hcoef]
    _ = ((2 * Real.pi * η) ^ 2 / 12) * (Real.exp (u / 2) * |v|) ^ 3 *
          Real.exp (-Real.pi * Real.exp u * v ^ 2) := by
          dsimp [A]

theorem far_field_scale_ge_inv_B_sq {B : ℕ} (hB : 2 ≤ B) {α u : ℝ}
    (hu : u ∈ Set.Icc (-2 * Real.log B) (Real.log α)) :
    1 / (B : ℝ) ^ 2 ≤ Real.exp u := by
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hu_ge : -2 * Real.log B ≤ u := hu.1
  have hexp_le : Real.exp (-2 * Real.log B) ≤ Real.exp u := Real.exp_le_exp.mpr hu_ge
  have hval : Real.exp (-2 * Real.log B) = 1 / (B : ℝ) ^ 2 := by
    have hlog : (-2 * Real.log B : ℝ) = Real.log ((B : ℝ) ^ 2)⁻¹ := by
      rw [Real.log_inv, Real.log_pow]
      push_cast
      ring
    rw [hlog, Real.exp_log (by positivity)]
    field_simp [hBpos.ne']
  rwa [hval] at hexp_le

/-! ## Section 1.4: Degree-5 polynomial sausage map -/

private lemma hasDerivAt_sausage5Real (x : ℝ) :
    HasDerivAt sausage5Real ((120 + 60 * x ^ 2 + 45 * x ^ 4) / 149) x := by
  unfold sausage5Real
  have h1 : HasDerivAt (fun x : ℝ => 120 * x) 120 x := by
    simpa using (hasDerivAt_id x).const_mul 120
  have h2 : HasDerivAt (fun x : ℝ => 20 * x ^ 3) (20 * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul 20
  have h3 : HasDerivAt (fun x : ℝ => 9 * x ^ 5) (9 * (5 * x ^ 4)) x := by
    simpa using (hasDerivAt_pow 5 x).const_mul 9
  have h4 := ((h1.add h2).add h3).div_const 149
  convert h4 using 1
  ring

theorem sausage5Real_endpoints :
    sausage5Real (-1) = -1 ∧ sausage5Real 1 = 1 ∧ StrictMono sausage5Real ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        120 / 149 ≤ deriv sausage5Real x ∧ deriv sausage5Real x ≤ 225 / 149) := by
  have hderiv : ∀ x : ℝ, deriv sausage5Real x = (120 + 60 * x ^ 2 + 45 * x ^ 4) / 149 :=
    fun x => (hasDerivAt_sausage5Real x).deriv
  have hpos : ∀ x : ℝ, 0 < deriv sausage5Real x := by
    intro x
    rw [hderiv]
    have h2 : 0 ≤ x ^ 2 := sq_nonneg x
    have h4 : 0 ≤ x ^ 4 := by positivity
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [sausage5Real]
  · norm_num [sausage5Real]
  · exact strictMono_of_deriv_pos hpos
  · intro x hx
    rw [hderiv]
    have hx2_le : x ^ 2 ≤ 1 := by
      have h := mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : (0 : ℝ) ≤ 1 + x)
      nlinarith [h]
    have hx2n : 0 ≤ x ^ 2 := sq_nonneg x
    have hx4_le : x ^ 4 ≤ 1 := by
      have h := mul_le_mul hx2_le hx2_le hx2n (by norm_num : (0 : ℝ) ≤ 1)
      simpa [show x ^ 4 = x ^ 2 * x ^ 2 by ring] using h
    have hx4n : 0 ≤ x ^ 4 := by positivity
    constructor <;> nlinarith [hx2n, hx4n, hx2_le, hx4_le]

private lemma sausage5_im_formula (c s x y : ℝ) :
    (sausage5 ((c * x : ℂ) + (s * y : ℂ) * Complex.I)).im =
      (s * y * (120 + 60 * c ^ 2 * x ^ 2 - 20 * s ^ 2 * y ^ 2 +
        45 * c ^ 4 * x ^ 4 - 90 * c ^ 2 * x ^ 2 * s ^ 2 * y ^ 2 +
        9 * s ^ 4 * y ^ 4)) / 149 := by
  simp [sausage5, Complex.div_ofNat, Complex.add_im, Complex.mul_im, Complex.mul_re,
    pow_succ, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

private lemma sausage5_ellipse_imag_bound_aux (c s x y : ℝ) (hs0 : 0 ≤ s)
    (hcs : c ^ 2 = s ^ 2 + 1) (hxy : x ^ 2 + y ^ 2 = 1) (hs : s ≤ 12 / 100) :
    |(sausage5 ((c * x : ℂ) + (s * y : ℂ) * Complex.I)).im| ≤ (122 / 149) * s := by
  let E : ℝ := 120 + 60 * c ^ 2 * x ^ 2 - 20 * s ^ 2 * y ^ 2 +
    45 * c ^ 4 * x ^ 4 - 90 * c ^ 2 * x ^ 2 * s ^ 2 * y ^ 2 + 9 * s ^ 4 * y ^ 4
  have hs2n : 0 ≤ s ^ 2 := sq_nonneg s
  have hx2n : 0 ≤ x ^ 2 := sq_nonneg x
  have hy2n : 0 ≤ y ^ 2 := sq_nonneg y
  have hc2n : 0 ≤ c ^ 2 := sq_nonneg c
  have hs2_le : s ^ 2 ≤ 9 / 625 := by
    have hprod : s * s ≤ (12 / 100) * (12 / 100) := mul_le_mul hs hs hs0 (by norm_num)
    have h : s ^ 2 ≤ (12 / 100) ^ 2 := by simpa [sq] using hprod
    norm_num at h ⊢
    exact h
  have hc2_le : c ^ 2 ≤ 634 / 625 := by rw [hcs]; linarith [hs2_le]
  have hc4_le : c ^ 4 ≤ (634 / 625) ^ 2 := by
    have h := mul_le_mul hc2_le hc2_le hc2n (by norm_num : (0 : ℝ) ≤ 634 / 625)
    calc
      c ^ 4 = c ^ 2 * c ^ 2 := by ring
      _ ≤ (634 / 625) * (634 / 625) := h
      _ = (634 / 625) ^ 2 := by ring
  have hterm1 : 20 * s ^ 2 * y ^ 2 ≤ 180 / 625 := by
    have hy2_le1 : y ^ 2 ≤ 1 := by nlinarith [hxy, hx2n]
    calc
      20 * s ^ 2 * y ^ 2 ≤ 20 * s ^ 2 * 1 := by
        apply mul_le_mul_of_nonneg_left hy2_le1
        positivity
      _ = 20 * s ^ 2 := by ring
      _ ≤ 20 * (9 / 625) := by linarith [hs2_le]
      _ = 180 / 625 := by norm_num
  have hterm2 : 90 * c ^ 2 * x ^ 2 * s ^ 2 * y ^ 2 ≤
      90 * (634 / 625) * (9 / 625) * (1 / 4) := by
    have hcs_prod : c ^ 2 * s ^ 2 ≤ (634 / 625) * (9 / 625) :=
      mul_le_mul hc2_le hs2_le hs2n (by norm_num : (0 : ℝ) ≤ 634 / 625)
    have hxy_prod : x ^ 2 * y ^ 2 ≤ 1 / 4 := by
      nlinarith [hxy, sq_nonneg (x ^ 2 - y ^ 2)]
    have hxy_prod_nn : 0 ≤ x ^ 2 * y ^ 2 := mul_nonneg hx2n hy2n
    calc
      90 * c ^ 2 * x ^ 2 * s ^ 2 * y ^ 2 = 90 * (c ^ 2 * s ^ 2) * (x ^ 2 * y ^ 2) := by ring
      _ ≤ 90 * ((634 / 625) * (9 / 625)) * (1 / 4) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hcs_prod (by norm_num)
        · exact hxy_prod
        · exact hxy_prod_nn
        · positivity
      _ = 90 * (634 / 625) * (9 / 625) * (1 / 4) := by ring
  have hE_nonneg : 0 ≤ E := by
    dsimp [E]
    have hpos_sum : 0 ≤ 60 * c ^ 2 * x ^ 2 + 45 * c ^ 4 * x ^ 4 + 9 * s ^ 4 * y ^ 4 := by positivity
    linarith [hterm1, hterm2, hpos_sum]
  have hcancel : 9 * s ^ 4 * y ^ 4 ≤ 20 * s ^ 2 * y ^ 2 := by
    have hs2_le1 : s ^ 2 ≤ 1 := by linarith [hs2_le]
    have hy2_le1 : y ^ 2 ≤ 1 := by nlinarith [hxy, hx2n]
    have hs4_le : s ^ 4 ≤ s ^ 2 := by
      have h := mul_le_mul hs2_le1 (le_refl (s ^ 2)) hs2n (by norm_num : (0 : ℝ) ≤ 1)
      simpa [show s ^ 4 = s ^ 2 * s ^ 2 by ring, mul_comm] using h
    have hy4_le : y ^ 4 ≤ y ^ 2 := by
      have h := mul_le_mul hy2_le1 (le_refl (y ^ 2)) hy2n (by norm_num : (0 : ℝ) ≤ 1)
      simpa [show y ^ 4 = y ^ 2 * y ^ 2 by ring, mul_comm] using h
    have hprod_le : s ^ 4 * y ^ 4 ≤ s ^ 2 * y ^ 2 :=
      mul_le_mul hs4_le hy4_le (by positivity : 0 ≤ y ^ 4) (by positivity : 0 ≤ s ^ 2)
    have h9 : 9 * s ^ 4 * y ^ 4 ≤ 9 * s ^ 2 * y ^ 2 := by
      calc
        9 * s ^ 4 * y ^ 4 = 9 * (s ^ 4 * y ^ 4) := by ring
        _ ≤ 9 * (s ^ 2 * y ^ 2) := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
        _ = 9 * s ^ 2 * y ^ 2 := by ring
    have h20 : 9 * s ^ 2 * y ^ 2 ≤ 20 * s ^ 2 * y ^ 2 := by
      have hnn : 0 ≤ s ^ 2 * y ^ 2 := mul_nonneg hs2n hy2n
      nlinarith [hnn]
    linarith
  have h60 : 60 * c ^ 2 * x ^ 2 ≤ 61 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hc2_le hx2n
    nlinarith [h, hx2n]
  have h45 : 45 * c ^ 4 * x ^ 4 ≤ 47 * x ^ 4 := by
    have hx4n : 0 ≤ x ^ 4 := by positivity
    have h := mul_le_mul_of_nonneg_right hc4_le hx4n
    nlinarith [h, hx4n]
  have hE_le : E ≤ 120 + 61 * x ^ 2 + 47 * x ^ 4 := by
    dsimp [E]
    have hneg2 : 0 ≤ 90 * c ^ 2 * x ^ 2 * s ^ 2 * y ^ 2 := by positivity
    linarith [hcancel, h60, h45, hneg2]
  have hpoly : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (1 - u) * (120 + 61 * u + 47 * u ^ 2) ^ 2 ≤ 122 ^ 2 := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    have hid : 122 ^ 2 - (1 - u) * (120 + 61 * u + 47 * u ^ 2) ^ 2 =
        484 * (1 - u) ^ 5 + 2180 * u * (1 - u) ^ 4 + 3519 * u ^ 2 * (1 - u) ^ 3 +
          11584 * u ^ 3 * (1 - u) ^ 2 + 22436 * u ^ 4 * (1 - u) + 14884 * u ^ 5 := by ring
    have hnn : 0 ≤ 484 * (1 - u) ^ 5 + 2180 * u * (1 - u) ^ 4 +
        3519 * u ^ 2 * (1 - u) ^ 3 + 11584 * u ^ 3 * (1 - u) ^ 2 +
        22436 * u ^ 4 * (1 - u) + 14884 * u ^ 5 := by positivity
    linarith [hid, hnn]
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith [hxy, hy2n]
  have hpoly_x' : y ^ 2 * (120 + 61 * x ^ 2 + 47 * x ^ 4) ^ 2 ≤ 122 ^ 2 := by
    have hy2_eq : y ^ 2 = 1 - x ^ 2 := by linarith [hxy]
    have hx4_eq : x ^ 4 = (x ^ 2) ^ 2 := by ring
    simpa [← hy2_eq, hx4_eq] using hpoly (x ^ 2) ⟨hx2n, hx2_le1⟩
  have hsquare : (|y| * (120 + 61 * x ^ 2 + 47 * x ^ 4)) ^ 2 ≤ 122 ^ 2 := by
    rw [mul_pow, sq_abs]
    exact hpoly_x'
  have hle_yR : |y| * (120 + 61 * x ^ 2 + 47 * x ^ 4) ≤ 122 := by
    have h := sq_le_sq.mp hsquare
    have hR_nn : 0 ≤ 120 + 61 * x ^ 2 + 47 * x ^ 4 := by positivity
    have habs : abs (|y| * (120 + 61 * x ^ 2 + 47 * x ^ 4)) =
        |y| * (120 + 61 * x ^ 2 + 47 * x ^ 4) :=
      abs_of_nonneg (mul_nonneg (abs_nonneg y) hR_nn)
    rw [habs, abs_of_pos (by norm_num : (0 : ℝ) < 122)] at h
    exact h
  rw [sausage5_im_formula]
  change |(s * y * E) / 149| ≤ (122 / 149) * s
  have hE_abs : |E| = E := abs_of_nonneg hE_nonneg
  have hstep : |(s * y * E) / 149| ≤ (122 / 149) * s := by
    calc
      |(s * y * E) / 149| = |s * y * E| / 149 := by rw [abs_div]; norm_num
      _ = s * |y| * |E| / 149 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs0]
      _ = s * |y| * E / 149 := by rw [hE_abs]
      _ ≤ s * 122 / 149 := by
        apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 149)
        have hmul : |y| * E ≤ |y| * (120 + 61 * x ^ 2 + 47 * x ^ 4) :=
          mul_le_mul_of_nonneg_left hE_le (abs_nonneg y)
        have hnum : s * |y| * E ≤ s * 122 := by
          calc
            s * |y| * E = s * (|y| * E) := by ring
            _ ≤ s * (|y| * (120 + 61 * x ^ 2 + 47 * x ^ 4)) :=
              mul_le_mul_of_nonneg_left hmul hs0
            _ ≤ s * 122 := mul_le_mul_of_nonneg_left hle_yR hs0
        exact hnum
      _ = (122 / 149) * s := by ring
  exact hstep

theorem sausage5_ellipse_imag_bound (α θ : ℝ) (hα : 0 ≤ α) (hs : Real.sinh α ≤ 12 / 100) :
    |(sausage5 (((Real.cosh α * Real.cos θ : ℝ) : ℂ) +
        ((Real.sinh α * Real.sin θ : ℝ) : ℂ) * Complex.I)).im| ≤
      (122 / 149) * Real.sinh α := by
  simpa only [Complex.ofReal_mul] using
    sausage5_ellipse_imag_bound_aux (Real.cosh α) (Real.sinh α) (Real.cos θ) (Real.sin θ)
      (Real.sinh_nonneg_iff.mpr hα) (Real.cosh_sq α) (Real.cos_sq_add_sin_sq θ) hs

private lemma sausage5_ellipse_re_bound_aux (c s x y : ℝ) (hc_nn : 0 ≤ c)
    (hcs : c ^ 2 = s ^ 2 + 1) (hxy : x ^ 2 + y ^ 2 = 1) :
    |(sausage5 ((c * x : ℂ) + (s * y : ℂ) * Complex.I)).re| ≤ sausage5Real c := by
  let z : ℂ := (c * x : ℂ) + (s * y : ℂ) * Complex.I
  change |(sausage5 z).re| ≤ sausage5Real c
  have hzre : z.re = c * x := by simp [z]
  have hzim : z.im = s * y := by simp [z]
  have hznorm_le_sq : ‖z‖ ^ 2 ≤ c ^ 2 := by
    have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [h1, hzre, hzim]
    calc
      (c * x) ^ 2 + (s * y) ^ 2 = c ^ 2 * x ^ 2 + s ^ 2 * y ^ 2 := by ring
      _ = (s ^ 2 + 1) * x ^ 2 + s ^ 2 * y ^ 2 := by rw [hcs]
      _ = x ^ 2 + s ^ 2 * (x ^ 2 + y ^ 2) := by ring
      _ = x ^ 2 + s ^ 2 := by rw [hxy]; ring
      _ ≤ 1 + s ^ 2 := by nlinarith [hxy, sq_nonneg y]
      _ = s ^ 2 + 1 := by ring
      _ = c ^ 2 := by rw [hcs]
  have hnorm_le : ‖z‖ ≤ c := by
    have h := sq_le_sq.mp hznorm_le_sq
    simpa [abs_of_nonneg (norm_nonneg z), abs_of_nonneg hc_nn] using h
  have hpow_le : ∀ n : ℕ, ‖z‖ ^ n ≤ c ^ n :=
    fun n => pow_le_pow_left₀ (norm_nonneg z) hnorm_le n
  have hnorm_sausage : ‖sausage5 z‖ ≤ (120 * c + 20 * c ^ 3 + 9 * c ^ 5) / 149 := by
    unfold sausage5
    rw [norm_div]
    have h149 : ‖(149 : ℂ)‖ = 149 := by norm_num
    rw [h149]
    have h1 : ‖120 * z + 20 * z ^ 3 + 9 * z ^ 5‖ ≤
        ‖(120 : ℂ) * z‖ + ‖(20 : ℂ) * z ^ 3‖ + ‖(9 : ℂ) * z ^ 5‖ := by
      calc
        ‖120 * z + 20 * z ^ 3 + 9 * z ^ 5‖
            ≤ ‖120 * z + 20 * z ^ 3‖ + ‖9 * z ^ 5‖ := norm_add_le _ _
        _ ≤ ‖120 * z‖ + ‖20 * z ^ 3‖ + ‖9 * z ^ 5‖ := by
          linarith [norm_add_le (120 * z) (20 * z ^ 3)]
    have h2 : ‖(120 : ℂ) * z‖ = 120 * ‖z‖ := by rw [norm_mul]; norm_num
    have h3 : ‖(20 : ℂ) * z ^ 3‖ = 20 * ‖z‖ ^ 3 := by rw [norm_mul, norm_pow]; norm_num
    have h4 : ‖(9 : ℂ) * z ^ 5‖ = 9 * ‖z‖ ^ 5 := by rw [norm_mul, norm_pow]; norm_num
    rw [h2, h3, h4] at h1
    have h5 : 120 * ‖z‖ ≤ 120 * c := mul_le_mul_of_nonneg_left hnorm_le (by norm_num)
    have h6 : 20 * ‖z‖ ^ 3 ≤ 20 * c ^ 3 := mul_le_mul_of_nonneg_left (hpow_le 3) (by norm_num)
    have h7 : 9 * ‖z‖ ^ 5 ≤ 9 * c ^ 5 := mul_le_mul_of_nonneg_left (hpow_le 5) (by norm_num)
    calc
      ‖120 * z + 20 * z ^ 3 + 9 * z ^ 5‖ / 149
          ≤ (120 * ‖z‖ + 20 * ‖z‖ ^ 3 + 9 * ‖z‖ ^ 5) / 149 :=
            div_le_div_of_nonneg_right h1 (by norm_num)
      _ ≤ (120 * c + 20 * c ^ 3 + 9 * c ^ 5) / 149 :=
            div_le_div_of_nonneg_right (by linarith [h5, h6, h7]) (by norm_num)
  have hre : |(sausage5 z).re| ≤ ‖sausage5 z‖ := Complex.abs_re_le_norm (sausage5 z)
  have hreal : (120 * c + 20 * c ^ 3 + 9 * c ^ 5) / 149 = sausage5Real c := by
    dsimp [sausage5Real]
  calc
    |(sausage5 z).re| ≤ ‖sausage5 z‖ := hre
    _ ≤ (120 * c + 20 * c ^ 3 + 9 * c ^ 5) / 149 := hnorm_sausage
    _ = sausage5Real c := hreal

theorem sausage5_ellipse_re_bound (α θ : ℝ) (_hα : 0 ≤ α) :
    |(sausage5 (((Real.cosh α * Real.cos θ : ℝ) : ℂ) +
        ((Real.sinh α * Real.sin θ : ℝ) : ℂ) * Complex.I)).re| ≤
      sausage5Real (Real.cosh α) := by
  simpa only [Complex.ofReal_mul] using
    sausage5_ellipse_re_bound_aux (Real.cosh α) (Real.sinh α) (Real.cos θ) (Real.sin θ)
      (Real.cosh_pos α).le (Real.cosh_sq α) (Real.cos_sq_add_sin_sq θ)

/-! ## Section 1.5: Quadrature, Smolyak, and weighted factorization bounds -/

theorem quadrature_chebyshev_tail_bound {ρ M : ℝ} {m : ℕ} (hρ : 1 < ρ) (hM : 0 ≤ M) (_hm : 1 ≤ m)
    (a E : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 2 * M * ρ⁻¹ ^ k)
    (hE_zero : ∀ k < 2 * m, E k = 0)
    (hE_odd : ∀ k, Odd k → E k = 0)
    (hE_bound : ∀ k, |E k| ≤ 4) :
    ∑' k : ℕ, |a k * E k| ≤ (8 * M * ρ ^ 2 / (ρ ^ 2 - 1)) * ρ⁻¹ ^ (2 * m) := by
  have hρpos : 0 < ρ := by linarith
  have hρinv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρpos
  have hρinv_lt : ρ⁻¹ < 1 := by
    have h1 : ρ⁻¹ * 1 < ρ⁻¹ * ρ := mul_lt_mul_of_pos_left hρ hρinv_pos
    rw [mul_one, inv_mul_cancel₀ hρpos.ne'] at h1
    exact h1
  let F : ℕ → ℝ := fun k => |a k * E k|
  have hF_le : ∀ k, F k ≤ 8 * M * (ρ⁻¹) ^ k := by
    intro k
    have h1 : |a k| ≤ 2 * M * (ρ⁻¹) ^ k := ha k
    have h2 : |E k| ≤ 4 := hE_bound k
    have h1_nn : 0 ≤ 2 * M * (ρ⁻¹) ^ k := by positivity
    calc
      F k = |a k| * |E k| := abs_mul _ _
      _ ≤ (2 * M * (ρ⁻¹) ^ k) * 4 := mul_le_mul h1 h2 (abs_nonneg _) h1_nn
      _ = 8 * M * (ρ⁻¹) ^ k := by ring
  have hgeom : Summable (fun k : ℕ => (ρ⁻¹) ^ k) :=
    summable_geometric_of_lt_one (le_of_lt hρinv_pos) hρinv_lt
  have hgs : Summable (fun k : ℕ => 8 * M * (ρ⁻¹) ^ k) := Summable.mul_left (8 * M) hgeom
  have hF_summ : Summable F :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hF_le hgs
  have hF_even_summ : Summable (fun j : ℕ => F (2 * j)) :=
    hF_summ.comp_injective (fun i j h => by omega)
  have hF_odd_summ : Summable (fun j : ℕ => F (2 * j + 1)) :=
    hF_summ.comp_injective (fun i j h => by omega)
  have hodd_zero : ∑' j : ℕ, F (2 * j + 1) = 0 := by
    have hzero : ∀ j : ℕ, F (2 * j + 1) = 0 := by
      intro j
      dsimp [F]
      rw [hE_odd (2 * j + 1) ⟨j, by ring⟩]
      simp
    rw [show (fun j : ℕ => F (2 * j + 1)) = fun _ => 0 from funext hzero]
    exact tsum_zero
  have heven_shift : ∑' j : ℕ, F (2 * j) = ∑' j : ℕ, F (2 * (j + m)) := by
    have hshift := Summable.sum_add_tsum_nat_add (f := fun j : ℕ => F (2 * j)) (k := m)
      hF_even_summ
    have hfin : ∑ i ∈ Finset.range m, F (2 * i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      dsimp [F]
      have hilt : 2 * i < 2 * m := by
        have : i < m := Finset.mem_range.mp hi
        omega
      rw [hE_zero (2 * i) hilt]
      simp
    rw [hfin, zero_add] at hshift
    exact hshift.symm
  have hsq_lt : (ρ⁻¹) ^ 2 < 1 := by nlinarith [hρinv_pos, hρinv_lt]
  have hsum_geometric : ∑' i : ℕ, ((ρ⁻¹) ^ 2) ^ i = (1 - (ρ⁻¹) ^ 2)⁻¹ :=
    tsum_geometric_of_lt_one (sq_nonneg _) hsq_lt
  have htail : ∑' i : ℕ, F (2 * (i + m)) ≤
      (8 * M * (ρ⁻¹) ^ (2 * m)) * (1 - (ρ⁻¹) ^ 2)⁻¹ := by
    have hterm : ∀ i : ℕ, F (2 * (i + m)) ≤
        (8 * M * (ρ⁻¹) ^ (2 * m)) * ((ρ⁻¹) ^ 2) ^ i := by
      intro i
      calc
        F (2 * (i + m)) ≤ 8 * M * (ρ⁻¹) ^ (2 * (i + m)) := hF_le _
        _ = 8 * M * ((ρ⁻¹) ^ (2 * m) * ((ρ⁻¹) ^ 2) ^ i) := by
          have hpow : 2 * (i + m) = 2 * m + 2 * i := by ring
          rw [hpow, pow_add, pow_mul (ρ⁻¹) 2 i]
        _ = (8 * M * (ρ⁻¹) ^ (2 * m)) * ((ρ⁻¹) ^ 2) ^ i := by ring
    have hshift_summ : Summable (fun i : ℕ => F (2 * (i + m))) :=
      hF_summ.comp_injective (fun i j h => by omega)
    have hgeom_summ : Summable (fun i : ℕ => (8 * M * (ρ⁻¹) ^ (2 * m)) * ((ρ⁻¹) ^ 2) ^ i) :=
      Summable.mul_left _ (summable_geometric_of_lt_one (sq_nonneg _) hsq_lt)
    calc
      ∑' i : ℕ, F (2 * (i + m))
          ≤ ∑' i : ℕ, (8 * M * (ρ⁻¹) ^ (2 * m)) * ((ρ⁻¹) ^ 2) ^ i :=
            Summable.tsum_le_tsum (fun i => hterm i) hshift_summ hgeom_summ
      _ = (8 * M * (ρ⁻¹) ^ (2 * m)) * ∑' i : ℕ, ((ρ⁻¹) ^ 2) ^ i := by
            rw [tsum_mul_left]
      _ = (8 * M * (ρ⁻¹) ^ (2 * m)) * (1 - (ρ⁻¹) ^ 2)⁻¹ := by rw [hsum_geometric]
  have hmul : (1 - (ρ⁻¹) ^ 2)⁻¹ = ρ ^ 2 / (ρ ^ 2 - 1) := by
    have hρ2 : ρ ^ 2 - 1 ≠ 0 := by nlinarith [hρ]
    field_simp [hρpos.ne', hρ2]
  calc
    ∑' k : ℕ, F k = ∑' j : ℕ, F (2 * j) + ∑' j : ℕ, F (2 * j + 1) :=
      (tsum_even_add_odd hF_even_summ hF_odd_summ).symm
    _ = ∑' j : ℕ, F (2 * j) := by rw [hodd_zero, add_zero]
    _ = ∑' j : ℕ, F (2 * (j + m)) := heven_shift
    _ ≤ (8 * M * (ρ⁻¹) ^ (2 * m)) * (1 - (ρ⁻¹) ^ 2)⁻¹ := htail
    _ = (8 * M * ρ ^ 2 / (ρ ^ 2 - 1)) * ρ⁻¹ ^ (2 * m) := by rw [hmul]; ring

theorem smolyak_chernoff_tail_bound {D : ℕ} (_hD : 1 ≤ D) (L : Finset ℕ) (c : ℕ → ℕ)
    {C_dim β lam : ℝ} {Q : ℕ} (hC : 0 < C_dim) (_hβ : 0 < β) (hlam : lam ∈ Set.Ioo 0 β) :
    ∑ ℓ ∈ (Fintype.piFinset (fun _ : Fin D => L)).filter (fun ℓ => Q < ∑ d : Fin D, c (ℓ d)),
        ∏ d : Fin D, (C_dim * Real.exp (-β * (c (ℓ d) : ℝ))) ≤
      Real.exp (-lam * (Q : ℝ)) *
        (∑ l ∈ L, C_dim * Real.exp (-(β - lam) * (c l : ℝ))) ^ D := by
  let f : ℕ → ℝ := fun l => C_dim * Real.exp (-(β - lam) * (c l : ℝ))
  have hterm : ∀ ℓ : Fin D → ℕ,
      (∏ d : Fin D, (C_dim * Real.exp (-β * (c (ℓ d) : ℝ)))) =
      (∏ d : Fin D, f (ℓ d)) *
        Real.exp (-lam * ((∑ d : Fin D, c (ℓ d) : ℕ) : ℝ)) := by
    intro ℓ
    have hpoint : ∀ d : Fin D,
        C_dim * Real.exp (-β * (c (ℓ d) : ℝ)) =
        f (ℓ d) * Real.exp (-lam * (c (ℓ d) : ℝ)) := by
      intro d
      dsimp [f]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [Finset.prod_congr rfl (fun d _ => hpoint d), Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum]
  have hfilter_le : ∀ ℓ ∈ (Fintype.piFinset (fun _ : Fin D => L)).filter
      (fun ℓ => Q < ∑ d : Fin D, c (ℓ d)),
      (∏ d : Fin D, (C_dim * Real.exp (-β * (c (ℓ d) : ℝ)))) ≤
      (∏ d : Fin D, f (ℓ d)) * Real.exp (-lam * (Q : ℝ)) := by
    intro ℓ hℓ
    rw [hterm ℓ]
    have hQlt : Q < ∑ d : Fin D, c (ℓ d) := (Finset.mem_filter.mp hℓ).2
    have hQle : (Q : ℝ) ≤ ((∑ d : Fin D, c (ℓ d) : ℕ) : ℝ) := by exact_mod_cast (le_of_lt hQlt)
    have hneg : -lam * ((∑ d : Fin D, c (ℓ d) : ℕ) : ℝ) ≤ -lam * (Q : ℝ) := by
      have hlam0 : 0 < lam := hlam.1
      nlinarith
    have hexp := Real.exp_le_exp.mpr hneg
    exact mul_le_mul_of_nonneg_left hexp
      (Finset.prod_nonneg (fun d _ => by dsimp [f]; positivity))
  have hnonneg_prod : ∀ ℓ : Fin D → ℕ, 0 ≤ ∏ d : Fin D, f (ℓ d) :=
    fun ℓ => Finset.prod_nonneg (fun d _ => by dsimp [f]; positivity)
  calc
    ∑ ℓ ∈ (Fintype.piFinset (fun _ : Fin D => L)).filter (fun ℓ => Q < ∑ d, c (ℓ d)),
        ∏ d : Fin D, (C_dim * Real.exp (-β * (c (ℓ d) : ℝ)))
        ≤ ∑ ℓ ∈ (Fintype.piFinset (fun _ : Fin D => L)).filter (fun ℓ => Q < ∑ d, c (ℓ d)),
            ((∏ d : Fin D, f (ℓ d)) * Real.exp (-lam * (Q : ℝ))) := Finset.sum_le_sum hfilter_le
    _ = (∑ ℓ ∈ (Fintype.piFinset (fun _ : Fin D => L)).filter (fun ℓ => Q < ∑ d, c (ℓ d)),
            ∏ d : Fin D, f (ℓ d)) * Real.exp (-lam * (Q : ℝ)) := by
          rw [Finset.sum_mul]
    _ ≤ (∑ ℓ ∈ Fintype.piFinset (fun _ : Fin D => L), ∏ d : Fin D, f (ℓ d)) *
          Real.exp (-lam * (Q : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ℓ _ _ => hnonneg_prod ℓ)
    _ = Real.exp (-lam * (Q : ℝ)) * (∑ l ∈ L, f l) ^ D := by
          rw [Finset.sum_pow' L f D]
          ring
    _ = Real.exp (-lam * (Q : ℝ)) *
          (∑ l ∈ L, C_dim * Real.exp (-(β - lam) * (c l : ℝ))) ^ D := rfl

theorem weighted_sup_pow4_le_sum {D : ℕ} (hD : 1 ≤ D) {B : ℝ} (hB : 0 < B) (z : Fin D → ℝ) :
    (1 + (Finset.univ.sup' (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty)
      (fun i => |z i|)) / B) ^ 4 ≤
      ∑ i : Fin D, (1 + |z i| / B) ^ 4 := by
  obtain ⟨i0, hi0mem, hi0eq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ)
    (H := (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty))
    (f := fun i => |z i|)
  calc
    (1 + (Finset.univ.sup' (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty)
      (fun i => |z i|)) / B) ^ 4 = (1 + |z i0| / B) ^ 4 := by rw [hi0eq]
    _ ≤ ∑ i : Fin D, (1 + |z i| / B) ^ 4 := by
      apply Finset.single_le_sum (s := Finset.univ)
        (f := fun i : Fin D => (1 + |z i| / B) ^ 4)
      · intro i _
        positivity
      · exact Finset.mem_univ i0

/-! ## Section 2.1: Bounded-amplitude term lower bound -/

theorem bounded_amplitude_term_lower_bound {N : ℕ} (w : Fin N → ℂ) {w_max L_bound ε : ℝ}
    (hwmax : 0 < w_max) (hL : L_bound - ε ≤ ∑ k : Fin N, ‖w k‖)
    (hw : ∀ k, ‖w k‖ ≤ w_max) : (L_bound - ε) / w_max ≤ (N : ℝ) := by
  have hsum : ∑ k : Fin N, ‖w k‖ ≤ (N : ℝ) * w_max := by
    calc
      ∑ k : Fin N, ‖w k‖ ≤ ∑ _k : Fin N, w_max := Finset.sum_le_sum (fun k _ => hw k)
      _ = (N : ℝ) * w_max := by simp [mul_comm]
  rw [div_le_iff₀ hwmax]
  linarith [le_trans hL hsum]

private lemma posDiagAtom_nonneg {D : ℕ} (w : ℝ) (y c : Fin D → ℝ) (z : Fin D → ℤ)
    (hw : 0 ≤ w) : 0 ≤ posDiagAtom w y c z := by
  unfold posDiagAtom
  exact mul_nonneg hw (Real.exp_pos _).le

private lemma posDiagAtom_update_eq {D : ℕ} (w : ℝ) (y c : Fin D → ℝ)
    (z : Fin D → ℤ) (j : Fin D) (u : ℤ) :
    posDiagAtom w y c (Function.update z j u) =
      w * Real.exp (-Real.pi * (y j * ((u : ℝ) - c j) ^ 2 +
        ∑ k ∈ Finset.univ.erase j, y k * ((z k : ℝ) - c k) ^ 2)) := by
  unfold posDiagAtom
  congr 2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hne : k ≠ j := (Finset.mem_erase.mp hk).1
  rw [Function.update_of_ne hne]

private lemma posDiagAtom_eq_max_mul_prod {D : ℕ} (w : ℝ) (y c : Fin D → ℝ)
    (zStar z : Fin D → ℤ) :
    posDiagAtom w y c z =
      posDiagAtom w y c zStar *
        ∏ j : Fin D, Real.exp (-Real.pi * y j *
          (((z j : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2)) := by
  unfold posDiagAtom
  have hsplit : (∑ j : Fin D, y j * ((z j : ℝ) - c j) ^ 2) =
      (∑ j : Fin D, y j * ((zStar j : ℝ) - c j) ^ 2) +
        ∑ j : Fin D, y j * (((z j : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hexp_sum : Real.exp (-Real.pi *
      ∑ j : Fin D, y j * (((z j : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2)) =
      ∏ j : Fin D, Real.exp (-Real.pi * y j *
        (((z j : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have harg : -Real.pi * ((∑ j : Fin D, y j * ((zStar j : ℝ) - c j) ^ 2) +
        ∑ j : Fin D, y j * (((z j : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2)) =
      (-Real.pi * ∑ j : Fin D, y j * ((zStar j : ℝ) - c j) ^ 2) +
        (-Real.pi * ∑ j : Fin D, y j * (((z j : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2)) := by
    ring
  rw [hsplit, harg, Real.exp_add, hexp_sum]
  ring

private lemma abs_int_cast_eq_natAbs (n : ℤ) :
    |(n : ℝ)| = (n.natAbs : ℝ) := by
  rcases Int.natAbs_eq n with h | h
  · have hnn : (0 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Nat.zero_le n.natAbs
    have hnR : (n : ℝ) = (n.natAbs : ℝ) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast (R := ℝ) n.natAbs
    rw [hnR, abs_of_nonneg hnn]
  · have hnn : (0 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Nat.zero_le n.natAbs
    have hnR : (n : ℝ) = -(n.natAbs : ℝ) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hnR, abs_neg, abs_of_nonneg hnn]

private lemma abs_bdist_sub_bdist_le (B : ℕ) (x y : ℤ) :
    |bdist B x - bdist B y| ≤ |(x : ℝ) - (y : ℝ)| := by
  unfold bdist
  have h1 : |(x : ℝ) + 1 - ((y : ℝ) + 1)| = |(x : ℝ) - (y : ℝ)| := by
    congr 1
    ring
  have h2 : |(B : ℝ) - (x : ℝ) - ((B : ℝ) - (y : ℝ))| = |(x : ℝ) - (y : ℝ)| := by
    rw [show (B : ℝ) - (x : ℝ) - ((B : ℝ) - (y : ℝ)) = -((x : ℝ) - (y : ℝ)) by ring,
      abs_neg]
  have hmain := abs_min_sub_min_le_max ((x : ℝ) + 1) ((B : ℝ) - (x : ℝ))
    ((y : ℝ) + 1) ((B : ℝ) - (y : ℝ))
  calc
    |min ((x : ℝ) + 1) ((B : ℝ) - (x : ℝ)) -
        min ((y : ℝ) + 1) ((B : ℝ) - (y : ℝ))|
        ≤ max |((x : ℝ) + 1) - ((y : ℝ) + 1)|
            |((B : ℝ) - (x : ℝ)) - ((B : ℝ) - (y : ℝ))| := hmain
    _ = |(x : ℝ) - (y : ℝ)| := by rw [h1, h2, max_self]

private lemma bdist_pos_of_mem_Icc {B r : ℕ} {x : ℤ}
    (hx : x ∈ Finset.Icc (r : ℤ) ((B : ℤ) - 1 - r)) : 0 < bdist B x := by
  have hxB := Finset.mem_Icc.mp hx
  have hxge : (r : ℤ) ≤ x := hxB.1
  have hxle : x ≤ (B : ℤ) - 1 - r := hxB.2
  have h1 : 0 < (x : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have h1' : (r : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxge
    linarith
  have h2 : 0 < (B : ℝ) - (x : ℝ) := by
    have h0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have h1' : (x : ℝ) ≤ (B : ℝ) - 1 - (r : ℝ) := by exact_mod_cast hxle
    linarith
  unfold bdist
  exact lt_min h1 h2

theorem pos_diag_parallelogram_scale_lb {D B : ℕ} (_hB : 2 ≤ B)
    (w : ℝ) (y c : Fin D → ℝ) (zStar : Fin D → ℤ)
    (hw : 0 ≤ w) (_hy : ∀ j, 0 < y j)
    (hzStar : ∀ j, 0 ≤ zStar j ∧ zStar j < (B : ℤ))
    {ε : ℝ} (hε : 0 < ε)
    (hMgt : ε < posDiagAtom w y c zStar)
    (hbox : ∀ z : Fin D → ℤ, (∀ j, 0 ≤ z j ∧ z j < (B : ℤ)) →
      posDiagAtom w y c z ≤ posDiagAtom w y c zStar)
    (hout : ∀ z : Fin D → ℤ, ¬ (∀ j, 0 ≤ z j ∧ z j < (B : ℤ)) →
      posDiagAtom w y c z ≤ ε)
    (j : Fin D) :
    Real.log (posDiagAtom w y c zStar / ε) /
      (2 * Real.pi * (bdist B (zStar j)) ^ 2) ≤ y j := by
  let G : (Fin D → ℤ) → ℝ := fun z => posDiagAtom w y c z
  let M : ℝ := G zStar
  have hMpos : 0 < M := lt_trans hε hMgt
  have hGnonneg : ∀ z, 0 ≤ G z := fun z => posDiagAtom_nonneg w y c z hw
  have hGleM : ∀ z, G z ≤ M := by
    intro z
    by_cases hz : ∀ k, 0 ≤ z k ∧ z k < (B : ℤ)
    · exact hbox z hz
    · exact le_trans (hout z hz) (le_of_lt hMgt)
  have hdpos : 0 < bdist B (zStar j) := by
    have hmem : zStar j ∈ Finset.Icc (0 : ℤ) ((B : ℤ) - 1) := by
      rw [Finset.mem_Icc]
      exact ⟨(hzStar j).1, by have hlt := (hzStar j).2; omega⟩
    have h := bdist_pos_of_mem_Icc (B := B) (r := 0) (x := zStar j)
    simpa using h (by simpa using hmem)
  let dInt : ℤ := if zStar j + 1 ≤ (B : ℤ) - zStar j then zStar j + 1
    else (B : ℤ) - zStar j
  have hdInt_pos : 0 < dInt := by
    dsimp [dInt]
    split_ifs with h
    · have := (hzStar j).1
      omega
    · have := (hzStar j).2
      omega
  have hdR_eq : ((dInt : ℤ) : ℝ) = bdist B (zStar j) := by
    dsimp [dInt]
    unfold bdist
    split_ifs with h
    · have hreal : ((zStar j : ℤ) : ℝ) + 1 ≤ (B : ℝ) - (zStar j : ℝ) := by
        exact_mod_cast h
      rw [min_eq_left hreal]
      push_cast
      ring
    · have hreal : ¬ ((zStar j : ℝ) + 1 ≤ (B : ℝ) - (zStar j : ℝ)) := by
        intro hr
        exact h (by exact_mod_cast hr)
      rw [min_eq_right (le_of_not_ge hreal)]
      push_cast
      ring
  let dR : ℝ := (dInt : ℝ)
  have hdRpos : 0 < dR := by
    have : (0 : ℝ) < (dInt : ℝ) := by exact_mod_cast hdInt_pos
    simpa [dR] using this
  have hdR_val : dR = bdist B (zStar j) := hdR_eq
  let zMinus : Fin D → ℤ := Function.update zStar j (zStar j - dInt)
  let zPlus : Fin D → ℤ := Function.update zStar j (zStar j + dInt)
  have hM_eq : M = w * Real.exp (-Real.pi * (y j * ((zStar j : ℝ) - c j) ^ 2 +
      ∑ k ∈ Finset.univ.erase j, y k * ((zStar k : ℝ) - c k) ^ 2)) := by
    dsimp [M, G]
    have hupd : zStar = Function.update zStar j (zStar j) := (Function.update_eq_self j zStar).symm
    conv_lhs => rw [hupd]
    exact posDiagAtom_update_eq w y c zStar j (zStar j)
  have hMinus_eq : G zMinus =
      w * Real.exp (-Real.pi * (y j * (((zStar j - dInt : ℤ) : ℝ) - c j) ^ 2 +
        ∑ k ∈ Finset.univ.erase j, y k * ((zStar k : ℝ) - c k) ^ 2)) := by
    dsimp [G, zMinus]
    exact posDiagAtom_update_eq w y c zStar j (zStar j - dInt)
  have hPlus_eq : G zPlus =
      w * Real.exp (-Real.pi * (y j * (((zStar j + dInt : ℤ) : ℝ) - c j) ^ 2 +
        ∑ k ∈ Finset.univ.erase j, y k * ((zStar k : ℝ) - c k) ^ 2)) := by
    dsimp [G, zPlus]
    exact posDiagAtom_update_eq w y c zStar j (zStar j + dInt)
  have hprod_eq : G zMinus * G zPlus =
      Real.exp (-2 * Real.pi * (bdist B (zStar j)) ^ 2 * y j) * M ^ 2 := by
    rw [hMinus_eq, hPlus_eq, hM_eq]
    let A : ℝ := ∑ k ∈ Finset.univ.erase j, y k * ((zStar k : ℝ) - c k) ^ 2
    let x : ℝ := (zStar j : ℝ)
    let cj : ℝ := c j
    let yj : ℝ := y j
    let dr : ℝ := dR
    have hminus_cast : (((zStar j - dInt : ℤ) : ℝ)) = x - dr := by
      dsimp [x, dr, dR]; push_cast; ring
    have hplus_cast : (((zStar j + dInt : ℤ) : ℝ)) = x + dr := by
      dsimp [x, dr, dR]; push_cast; ring
    have hdr_sq : dr ^ 2 = (bdist B (zStar j)) ^ 2 := by
      dsimp [dr, dR]; rw [hdR_eq]
    rw [hminus_cast, hplus_cast]
    let Em := -Real.pi * (yj * ((x - dr) - cj) ^ 2 + A)
    let Ep := -Real.pi * (yj * ((x + dr) - cj) ^ 2 + A)
    let Es := -Real.pi * (yj * (x - cj) ^ 2 + A)
    have hEm : Em = -Real.pi * (yj * ((x - dr) - cj) ^ 2 + A) := rfl
    have hEp : Ep = -Real.pi * (yj * ((x + dr) - cj) ^ 2 + A) := rfl
    have hEs : Es = -Real.pi * (yj * (x - cj) ^ 2 + A) := rfl
    have harg : Em + Ep = 2 * Es + (-2 * Real.pi * dr ^ 2 * yj) := by
      dsimp [Em, Ep, Es]
      ring
    have hexp : Real.exp Em * Real.exp Ep = Real.exp (2 * Es) * Real.exp (-2 * Real.pi * dr ^ 2 * yj) := by
      rw [← Real.exp_add, harg, Real.exp_add]
    have hM_sq : (w * Real.exp Es) ^ 2 = w ^ 2 * Real.exp (2 * Es) := by
      have hsq_exp : (Real.exp Es) ^ 2 = Real.exp (2 * Es) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [mul_pow, hsq_exp]
    calc
      (w * Real.exp Em) * (w * Real.exp Ep)
          = w ^ 2 * (Real.exp Em * Real.exp Ep) := by ring
      _ = w ^ 2 * (Real.exp (2 * Es) * Real.exp (-2 * Real.pi * dr ^ 2 * yj)) := by rw [hexp]
      _ = (w ^ 2 * Real.exp (2 * Es)) * Real.exp (-2 * Real.pi * dr ^ 2 * yj) := by ring
      _ = (w * Real.exp Es) ^ 2 * Real.exp (-2 * Real.pi * dr ^ 2 * yj) := by rw [hM_sq]
      _ = Real.exp (-2 * Real.pi * (bdist B (zStar j)) ^ 2 * y j) *
            (w * Real.exp Es) ^ 2 := by
            rw [hdr_sq]
            dsimp [yj]
            ring
  have houtside : ¬ (∀ k, 0 ≤ zMinus k ∧ zMinus k < (B : ℤ)) ∨
      ¬ (∀ k, 0 ≤ zPlus k ∧ zPlus k < (B : ℤ)) := by
    by_cases h : zStar j + 1 ≤ (B : ℤ) - zStar j
    · left
      have hd : dInt = zStar j + 1 := by dsimp [dInt]; simp [h]
      intro hall
      have hk := hall j
      simp [zMinus, Function.update_self, hd] at hk
    · right
      have hd : dInt = (B : ℤ) - zStar j := by dsimp [dInt]; simp [h]
      intro hall
      have hk := hall j
      simp [zPlus, Function.update_self, hd] at hk
  have hprod_le : Real.exp (-2 * Real.pi * (bdist B (zStar j)) ^ 2 * y j) * M ^ 2 ≤ ε * M := by
    have h1 : G zMinus * G zPlus ≤ ε * M := by
      rcases houtside with hneg | hpos
      · have hA : G zMinus ≤ ε := hout zMinus hneg
        have hB' : G zPlus ≤ M := hGleM zPlus
        have hnonneg : 0 ≤ G zPlus := hGnonneg zPlus
        have hεle : 0 ≤ ε := le_of_lt hε
        exact mul_le_mul hA hB' hnonneg hεle
      · have hA : G zPlus ≤ ε := hout zPlus hpos
        have hB' : G zMinus ≤ M := hGleM zMinus
        have hnonneg : 0 ≤ G zMinus := hGnonneg zMinus
        have hεle : 0 ≤ ε := le_of_lt hε
        calc
          G zMinus * G zPlus = G zPlus * G zMinus := by ring
          _ ≤ ε * M := mul_le_mul hA hB' hnonneg hεle
    rwa [hprod_eq] at h1
  have hdiv : Real.exp (-2 * Real.pi * (bdist B (zStar j)) ^ 2 * y j) * M ≤ ε := by
    have hMpos' : 0 < M := hMpos
    nlinarith [hprod_le]
  have hlog_le : Real.log (Real.exp (-2 * Real.pi * (bdist B (zStar j)) ^ 2 * y j) * M) ≤
      Real.log ε := by
    exact Real.log_le_log (mul_pos (Real.exp_pos _) hMpos) hdiv
  rw [Real.log_mul (Real.exp_ne_zero _) hMpos.ne', Real.log_exp] at hlog_le
  have hlog_div : Real.log (M / ε) = Real.log M - Real.log ε :=
    Real.log_div hMpos.ne' hε.ne'
  have hlogMε : Real.log M - Real.log ε ≤
      2 * Real.pi * (bdist B (zStar j)) ^ 2 * y j := by linarith
  rw [hlog_div]
  have hdenpos : 0 < 2 * Real.pi * (bdist B (zStar j)) ^ 2 := by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  rw [div_le_iff₀ hdenpos]
  linarith

theorem int_sq_shift_ge_mul_pred {B : ℕ} (_hB : 2 ≤ B) {s x : ℤ} (c : ℝ)
    (hs0 : 0 ≤ s) (hsB : s < (B : ℤ))
    (hmin : ∀ y : ℤ, 0 ≤ y → y < (B : ℤ) → ((s : ℝ) - c) ^ 2 ≤ ((y : ℝ) - c) ^ 2)
    (hx0 : 0 ≤ x) (hxB : x < (B : ℤ)) :
    |(x : ℝ) - (s : ℝ)| * (|(x : ℝ) - (s : ℝ)| - 1) ≤
      ((x : ℝ) - c) ^ 2 - ((s : ℝ) - c) ^ 2 := by
  by_cases hxs : x = s
  · subst x
    simp
  · rcases lt_or_gt_of_ne hxs with hlt | hgt
    · let k : ℝ := (s : ℝ) - (x : ℝ)
      have hkpos : 0 < k := by
        have : (x : ℝ) < (s : ℝ) := by exact_mod_cast hlt
        dsimp [k]
        linarith
      have hk_abs : |(x : ℝ) - (s : ℝ)| = k := by
        have hxle : (x : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_of_lt hlt
        rw [abs_of_nonpos (by linarith)]
        dsimp [k]
        ring
      have hsmem0 : 0 ≤ s - 1 := by omega
      have hsmemB : s - 1 < (B : ℤ) := by omega
      have hmin_s1 := hmin (s - 1) hsmem0 hsmemB
      have hmin_s1' : ((s : ℝ) - c) ^ 2 ≤ ((s : ℝ) - 1 - c) ^ 2 := by
        simpa using hmin_s1
      have ha : -(1 / 2 : ℝ) ≤ c - (s : ℝ) := by nlinarith [hmin_s1']
      have hdiff : ((x : ℝ) - c) ^ 2 - ((s : ℝ) - c) ^ 2 =
          k * (k + 2 * (c - (s : ℝ))) := by
        have hx_eq : (x : ℝ) = (s : ℝ) - k := by dsimp [k]; ring
        rw [hx_eq]
        dsimp [k]
        ring
      rw [hk_abs, hdiff]
      have hk0 : 0 ≤ k := le_of_lt hkpos
      have hstep : k - 1 ≤ k + 2 * (c - (s : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_left hstep hk0
    · let k : ℝ := (x : ℝ) - (s : ℝ)
      have hkpos : 0 < k := by
        have : (s : ℝ) < (x : ℝ) := by exact_mod_cast hgt
        dsimp [k]
        linarith
      have hk_abs : |(x : ℝ) - (s : ℝ)| = k := by
        have hxge : (s : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]
      have hsp1_0 : 0 ≤ s + 1 := by omega
      have hsp1_B : s + 1 < (B : ℤ) := by omega
      have hmin_s1 := hmin (s + 1) hsp1_0 hsp1_B
      have hmin_s1' : ((s : ℝ) - c) ^ 2 ≤ ((s : ℝ) + 1 - c) ^ 2 := by
        simpa using hmin_s1
      have ha : c - (s : ℝ) ≤ 1 / 2 := by nlinarith [hmin_s1']
      have hdiff : ((x : ℝ) - c) ^ 2 - ((s : ℝ) - c) ^ 2 =
          k * (k - 2 * (c - (s : ℝ))) := by
        have hx_eq : (x : ℝ) = (s : ℝ) + k := by dsimp [k]; ring
        rw [hx_eq]
        dsimp [k]
        ring
      rw [hk_abs, hdiff]
      have hk0 : 0 ≤ k := le_of_lt hkpos
      have hstep : k - 1 ≤ k - 2 * (c - (s : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_left hstep hk0

private lemma summable_exp_neg_pi_mul_sq {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℕ => Real.exp (-Real.pi * y * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
  have hc : -Real.pi * y < 0 := by
    have hpi := Real.pi_pos
    nlinarith
  have hge : ∀ i : ℕ, (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ 2 := by
    intro i
    push_cast
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith [sq_nonneg ((i : ℝ))]
  have h := Real.summable_exp_nat_mul_of_ge (c := -Real.pi * y) hc
    (f := fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ 2) hge
  simpa using h

theorem tsum_exp_neg_pi_mul_sq_le {y : ℝ} (hy : 0 < y) :
    (∑' m : ℕ, Real.exp (-Real.pi * y * ((m + 1 : ℕ) : ℝ) ^ 2)) ≤
      1 / (2 * Real.sqrt y) := by
  let f : ℝ → ℝ := fun x => Real.exp (-Real.pi * y * x ^ 2)
  have hanti : AntitoneOn f (Set.Ici 0) := by
    intro a ha b hb hab
    dsimp [f]
    apply Real.exp_le_exp.mpr
    have hsq : a ^ 2 ≤ b ^ 2 := by
      have ha0 : 0 ≤ a := ha
      nlinarith
    have hpiy : 0 < Real.pi * y := mul_pos Real.pi_pos hy
    nlinarith
  have hfun : f = fun x : ℝ => Real.exp (-(Real.pi * y) * x ^ 2) := by
    funext x
    dsimp [f]
    ring_nf
  have hint : IntegrableOn f (Set.Ioi 0) := by
    have hb : 0 < Real.pi * y := mul_pos Real.pi_pos hy
    rw [hfun]
    exact (integrableOn_Ioi_exp_neg_mul_sq_iff (b := Real.pi * y)).mpr hb
  have hnonneg : ∀ t ∈ Set.Ioi 0, 0 ≤ f t := by
    intro t _
    dsimp [f]
    positivity
  have hmain : (∑' n : ℕ, f (n + 1 : ℕ)) ≤ ∫ x in Set.Ioi (0 : ℝ), f x :=
    AntitoneOn.tsum_add_one_le_integral hanti hint hnonneg
  have hint_val : ∫ x in Set.Ioi (0 : ℝ), f x = 1 / (2 * Real.sqrt y) := by
    rw [hfun, integral_gaussian_Ioi (Real.pi * y)]
    have hpy : Real.pi * y ≠ 0 := (mul_pos Real.pi_pos hy).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsqrt_eq : Real.sqrt (Real.pi / (Real.pi * y)) = Real.sqrt (1 / y) := by
      congr 1
      field_simp [hpi, hy.ne']
    rw [hsqrt_eq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) y]
    rw [Real.sqrt_one]
    have hsqrty : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    field_simp [hsqrty]
  calc
    (∑' m : ℕ, Real.exp (-Real.pi * y * ((m + 1 : ℕ) : ℝ) ^ 2))
        = ∑' n : ℕ, f (n + 1 : ℕ) := rfl
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), f x := hmain
    _ = 1 / (2 * Real.sqrt y) := hint_val

private lemma abs_int_sub_cast (x z : ℤ) :
    |(x : ℝ) - (z : ℝ)| = ((x - z).natAbs : ℝ) := by
  have h1 : (x : ℝ) - (z : ℝ) = ((x - z : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h1]
  exact abs_int_cast_eq_natAbs (x - z)

private lemma sum_exp_abs_shift_le {y : ℝ} (hy : 0 < y) (S : Finset ℤ) (z : ℤ) :
    ∑ x ∈ S, Real.exp (-Real.pi * y *
      (|(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1))) ≤
      3 + 1 / Real.sqrt y := by
  let F : ℕ → ℝ := fun n => Real.exp (-Real.pi * y * ((n : ℝ) * ((n : ℝ) - 1)))
  let g : ℤ → ℕ := fun x => (x - z).natAbs
  have hterm : ∀ x : ℤ,
      Real.exp (-Real.pi * y *
        (|(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1))) = F (g x) := by
    intro x
    dsimp [F, g]
    rw [abs_int_sub_cast x z]
  have hsum1 : ∑ x ∈ S, Real.exp (-Real.pi * y *
      (|(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1))) = ∑ x ∈ S, F (g x) := by
    apply Finset.sum_congr rfl
    intro x _
    exact hterm x
  let T : Finset ℕ := S.image g
  have hfiber : ∑ x ∈ S, F (g x) =
      ∑ n ∈ T, ∑ x ∈ S.filter (fun x => g x = n), F (g x) := by
    have hall : ∀ x ∈ S, g x ∈ T := by
      intro x hx
      exact Finset.mem_image_of_mem g hx
    have h := Finset.sum_fiberwise_eq_sum_filter S T g (fun x => F (g x))
    have hfilter : S.filter (fun x => g x ∈ T) = S := Finset.filter_true_of_mem hall
    rw [hfilter] at h
    exact h.symm
  have hfiber_inner : ∀ n ∈ T,
      ∑ x ∈ S.filter (fun x => g x = n), F (g x) =
        ((S.filter (fun x => g x = n)).card : ℝ) * F n := by
    intro n _
    have hconst : ∀ x ∈ S.filter (fun x => g x = n), F (g x) = F n := by
      intro x hx
      have hgx : g x = n := (Finset.mem_filter.mp hx).2
      rw [hgx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ∀ n ∈ T,
      ((S.filter (fun x => g x = n)).card : ℝ) ≤ if n = 0 then 1 else 2 := by
    intro n _
    by_cases hn0 : n = 0
    · have hite : (if n = 0 then (1 : ℝ) else 2) = 1 := by simp [hn0]
      rw [hite]
      have hcard : (S.filter (fun x => g x = n)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have hga : g a = n := (Finset.mem_filter.mp ha).2
        have hgb : g b = n := (Finset.mem_filter.mp hb).2
        have haz : a - z = 0 := by
          apply Int.natAbs_eq_zero.mp
          dsimp [g] at hga
          rw [hga, hn0]
        have hbz : b - z = 0 := by
          apply Int.natAbs_eq_zero.mp
          dsimp [g] at hgb
          rw [hgb, hn0]
        omega
      exact_mod_cast hcard
    · have hite : (if n = 0 then (1 : ℝ) else 2) = 2 := by simp [hn0]
      rw [hite]
      have hcard : (S.filter (fun x => g x = n)).card ≤ 2 := by
        have hsub : S.filter (fun x => g x = n) ⊆
            ({z + (n : ℤ), z - (n : ℤ)} : Finset ℤ) := by
          intro a ha
          have hga : g a = n := (Finset.mem_filter.mp ha).2
          rcases (Int.natAbs_eq_iff.mp hga) with h | h
          · have haeq : a = z + (n : ℤ) := by omega
            simp [haeq]
          · have haeq : a = z - (n : ℤ) := by omega
            simp [haeq]
        calc
          (S.filter (fun x => g x = n)).card
              ≤ ({z + (n : ℤ), z - (n : ℤ)} : Finset ℤ).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      exact_mod_cast hcard
  have hstep1 : ∑ n ∈ T, ((S.filter (fun x => g x = n)).card : ℝ) * F n ≤
      ∑ n ∈ T, (if n = 0 then 1 else 2) * F n := by
    apply Finset.sum_le_sum
    intro n hn
    have hFnn : 0 ≤ F n := by dsimp [F]; positivity
    exact mul_le_mul_of_nonneg_right (hcard_le n hn) hFnn
  have hsplit : ∑ n ∈ T, (if n = 0 then 1 else 2) * F n ≤
      1 + ∑ n ∈ T.filter (fun n => n ≠ 0), 2 * F n := by
    have h := Finset.sum_filter_add_sum_filter_not T (fun n => n = 0)
      (fun n => (if n = 0 then 1 else 2) * F n)
    have hzero : ∑ n ∈ T.filter (fun n => n = 0),
        (if n = 0 then 1 else 2) * F n ≤ 1 := by
      have hsub : T.filter (fun n => n = 0) ⊆ ({0} : Finset ℕ) := by
        intro n hn
        have hn0 : n = 0 := (Finset.mem_filter.mp hn).2
        simp [hn0]
      have hcard : (T.filter (fun n => n = 0)).card ≤ 1 := by
        calc
          (T.filter (fun n => n = 0)).card ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
          _ ≤ 1 := by simp
      calc
        ∑ n ∈ T.filter (fun n => n = 0), (if n = 0 then 1 else 2) * F n
            ≤ ∑ _n ∈ T.filter (fun n => n = 0), (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro n hn
              have hn0 : n = 0 := (Finset.mem_filter.mp hn).2
              dsimp [F]
              simp [hn0]
        _ = ((T.filter (fun n => n = 0)).card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard
    have hnonzero : ∑ n ∈ T.filter (fun n => n ≠ 0),
        (if n = 0 then 1 else 2) * F n =
        ∑ n ∈ T.filter (fun n => n ≠ 0), 2 * F n := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      simp [hn0]
    linarith
  have hsum_nonzero : ∑ n ∈ T.filter (fun n => n ≠ 0), 2 * F n ≤ 2 + 1 / Real.sqrt y := by
    let U : Finset ℕ := T.filter (fun n => n ≠ 0)
    have hU : ∑ n ∈ U, 2 * F n = 2 * ∑ n ∈ U, F n := by
      rw [Finset.mul_sum]
    have hU1 : ∑ n ∈ U.filter (fun n => n = 1), F n ≤ 1 := by
      have hsub : U.filter (fun n => n = 1) ⊆ ({1} : Finset ℕ) := by
        intro n hn
        have hn1 : n = 1 := (Finset.mem_filter.mp hn).2
        simp [hn1]
      have hcard : (U.filter (fun n => n = 1)).card ≤ 1 := by
        calc
          (U.filter (fun n => n = 1)).card ≤ ({1} : Finset ℕ).card := Finset.card_le_card hsub
          _ ≤ 1 := by simp
      calc
        ∑ n ∈ U.filter (fun n => n = 1), F n ≤ ∑ _n ∈ U.filter (fun n => n = 1), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          have hn1 : n = 1 := (Finset.mem_filter.mp hn).2
          dsimp [F]
          simp [hn1]
        _ = ((U.filter (fun n => n = 1)).card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard
    have hU2 : ∑ n ∈ U.filter (fun n => n ≠ 1), F n ≤ 1 / (2 * Real.sqrt y) := by
      let U2 : Finset ℕ := U.filter (fun n => n ≠ 1)
      let g2 : ℕ → ℕ := fun n => n - 2
      have hge2 : ∀ n ∈ U2, 2 ≤ n := by
        intro n hn
        have hnU := (Finset.mem_filter.mp hn).1
        have hne1 := (Finset.mem_filter.mp hn).2
        have hne0 := (Finset.mem_filter.mp hnU).2
        omega
      have hinj : Set.InjOn g2 (↑U2 : Set ℕ) := by
        intro a ha b hb hab
        have ha2 : 2 ≤ a := hge2 a ha
        have hb2 : 2 ≤ b := hge2 b hb
        dsimp [g2] at hab
        omega
      let V : Finset ℕ := U2.image g2
      have himg := Finset.sum_image (s := U2) (g := g2) (f := fun r => F (r + 2)) hinj
      have hcongr : ∑ x ∈ U2, F (g2 x + 2) = ∑ x ∈ U2, F x := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn2 : 2 ≤ n := hge2 n hn
        have hsub : n - 2 + 2 = n := by omega
        rw [hsub]
      rw [hcongr] at himg
      let H : ℕ → ℝ := fun r => Real.exp (-Real.pi * y * (((r + 1 : ℕ) : ℝ) ^ 2))
      have hterm_le : ∀ r ∈ V, F (r + 2) ≤ H r := by
        intro r _
        dsimp [F, H]
        apply Real.exp_le_exp.mpr
        have hpiy : 0 < Real.pi * y := mul_pos Real.pi_pos hy
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hsq_le : (((r + 1 : ℕ) : ℝ) ^ 2) ≤
            ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) := by
          push_cast
          nlinarith [hr0]
        have h1 := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hpiy)
        nlinarith [h1]
      have hV_le : ∑ r ∈ V, F (r + 2) ≤ ∑ r ∈ V, H r :=
        Finset.sum_le_sum hterm_le
      have hsumH : ∑ r ∈ V, H r ≤ ∑' r : ℕ, H r := by
        exact Summable.sum_le_tsum V (fun r _ => by dsimp [H]; positivity)
          (summable_exp_neg_pi_mul_sq hy)
      have htsumH : ∑' r : ℕ, H r ≤ 1 / (2 * Real.sqrt y) := by
        simpa [H] using tsum_exp_neg_pi_mul_sq_le hy
      rw [← himg]
      exact le_trans hV_le (le_trans hsumH htsumH)
    have hsplitU := Finset.sum_filter_add_sum_filter_not U (fun n => n = 1) F
    have hcomp1 : ∑ n ∈ U.filter (fun n => ¬n = 1), F n =
        ∑ n ∈ U.filter (fun n => n ≠ 1), F n := rfl
    rw [hcomp1] at hsplitU
    have hUF : ∑ n ∈ U, F n ≤ 1 + 1 / (2 * Real.sqrt y) := by
      rw [← hsplitU]
      linarith [hU1, hU2]
    rw [hU]
    have hsq : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have htwice : 2 * (1 / (2 * Real.sqrt y)) = 1 / Real.sqrt y := by
      field_simp [hsq]
    calc
      2 * ∑ n ∈ U, F n ≤ 2 * (1 + 1 / (2 * Real.sqrt y)) := by linarith [hUF]
      _ = 2 + 1 / Real.sqrt y := by rw [mul_add, htwice]; ring
  calc
    ∑ x ∈ S, Real.exp (-Real.pi * y *
      (|(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1)))
        = ∑ x ∈ S, F (g x) := hsum1
    _ = ∑ n ∈ T, ∑ x ∈ S.filter (fun x => g x = n), F (g x) := hfiber
    _ = ∑ n ∈ T, ((S.filter (fun x => g x = n)).card : ℝ) * F n := by
          apply Finset.sum_congr rfl
          intro n hn
          exact hfiber_inner n hn
    _ ≤ ∑ n ∈ T, (if n = 0 then 1 else 2) * F n := hstep1
    _ ≤ 1 + ∑ n ∈ T.filter (fun n => n ≠ 0), 2 * F n := hsplit
    _ ≤ 1 + (2 + 1 / Real.sqrt y) := by linarith [hsum_nonzero]
    _ = 3 + 1 / Real.sqrt y := by ring

private lemma bdist_ge_r_of_mem_Icc {B r : ℕ} {x : ℤ}
    (hx : x ∈ Finset.Icc (r : ℤ) ((B : ℤ) - 1 - r)) : (r : ℝ) ≤ bdist B x := by
  have hxI := Finset.mem_Icc.mp hx
  have h1 : (r : ℝ) ≤ (x : ℝ) + 1 := by
    have hxr : (r : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxI.1
    linarith
  have h2 : (r : ℝ) ≤ (B : ℝ) - (x : ℝ) := by
    have hxle : (x : ℝ) ≤ (B : ℝ) - 1 - (r : ℝ) := by exact_mod_cast hxI.2
    linarith
  unfold bdist
  exact le_min h1 h2

private lemma S1_nonneg {B r : ℕ} : 0 ≤ S1 B r := by
  unfold S1
  apply Finset.sum_nonneg
  intro x hx
  exact inv_nonneg.mpr (le_of_lt (bdist_pos_of_mem_Icc hx))

private lemma inv_mul_sqrt_le_of_scale {y d L0 : ℝ} (hy : 0 < y) (hd : 0 < d)
    (hL0 : 0 < L0) (h : L0 / (2 * Real.pi * d ^ 2) ≤ y) :
    1 / (d * Real.sqrt y) ≤ Real.sqrt (2 * Real.pi / L0) := by
  have hden : 0 < 2 * Real.pi * d ^ 2 := by positivity
  have hL0_le : L0 ≤ 2 * Real.pi * d ^ 2 * y := by
    have h1 := (div_le_iff₀ hden).mp h
    nlinarith [h1]
  let A : ℝ := 1 / (d * Real.sqrt y)
  let B : ℝ := Real.sqrt (2 * Real.pi / L0)
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hA2 : A ^ 2 = 1 / (d ^ 2 * y) := by
    dsimp [A]
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
    have hsqy_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    field_simp [hd.ne', hsqy_ne]
    rw [hsqy]
  have hB2 : B ^ 2 = 2 * Real.pi / L0 := by
    dsimp [B]
    exact Real.sq_sqrt (by positivity)
  have hsq_le : A ^ 2 ≤ B ^ 2 := by
    rw [hA2, hB2]
    rw [div_le_div_iff₀ (by positivity : 0 < d ^ 2 * y) hL0]
    nlinarith [hL0_le]
  have habs := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (le_of_lt hApos), abs_of_nonneg hBnonneg] at habs

theorem pos_atom_interior_harmonic_ub {B r : ℕ} (hB : 2 ≤ B) (hr : 12 ≤ r)
    (_h2r : 2 * r < B) (z : ℤ) (c y L0 : ℝ) (hz0 : 0 ≤ z) (hzB : z < (B : ℤ))
    (hmin : ∀ x : ℤ, 0 ≤ x → x < (B : ℤ) → ((z : ℝ) - c) ^ 2 ≤ ((x : ℝ) - c) ^ 2)
    (hy : 0 < y) (hL0 : 4 ≤ L0)
    (hyL : L0 / (2 * Real.pi * (bdist B z) ^ 2) ≤ y) :
    ∑ x ∈ Finset.Icc (r : ℤ) ((B : ℤ) - 1 - r),
      (bdist B x)⁻¹ * Real.exp (-Real.pi * y * (((x : ℝ) - c) ^ 2 - ((z : ℝ) - c) ^ 2)) ≤
    9 / (r : ℝ) + 2 * Real.sqrt (2 * Real.pi / L0) + Real.exp (-3 * L0 / 32) * S1 B r := by
  let T : Finset ℤ := Finset.Icc (r : ℤ) ((B : ℤ) - 1 - r)
  let d : ℝ := bdist B z
  let term : ℤ → ℝ := fun x =>
    (bdist B x)⁻¹ * Real.exp (-Real.pi * y * (((x : ℝ) - c) ^ 2 - ((z : ℝ) - c) ^ 2))
  have hrpos_nat : 0 < r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos_nat
  have hdpos : 0 < d := by
    dsimp [d]
    unfold bdist
    have h1 : 0 < (z : ℝ) + 1 := by
      have hz0R : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
      linarith
    have h2 : 0 < (B : ℝ) - (z : ℝ) := by
      have hzBR : (z : ℝ) < (B : ℝ) := by exact_mod_cast hzB
      linarith
    exact lt_min h1 h2
  have hbox_of_mem_T : ∀ x ∈ T, 0 ≤ x ∧ x < (B : ℤ) := by
    intro x hx
    have hxI := Finset.mem_Icc.mp hx
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
    omega
  have hp_eventually : ∀ x ∈ T,
      |(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1) ≤
        ((x : ℝ) - c) ^ 2 - ((z : ℝ) - c) ^ 2 := by
    intro x hx
    have hxb := hbox_of_mem_T x hx
    exact int_sq_shift_ge_mul_pred (s := z) (x := x) hB c hz0 hzB hmin hxb.1 hxb.2
  let p : ℤ → Prop := fun x => |(x : ℝ) - (z : ℝ)| ≤ d / 2
  let Near : Finset ℤ := T.filter p
  let Far : Finset ℤ := T.filter (fun x => ¬ p x)
  have hNear_bound : ∑ x ∈ Near, term x ≤ 9 / (r : ℝ) + 2 * Real.sqrt (2 * Real.pi / L0) := by
    by_cases hNear_empty : Near = ∅
    · rw [hNear_empty]
      simp only [Finset.sum_empty]
      have h9 : 0 ≤ 9 / (r : ℝ) := by positivity
      have hsq : 0 ≤ 2 * Real.sqrt (2 * Real.pi / L0) := by positivity
      have hS := S1_nonneg (B := B) (r := r)
      have hexp : 0 ≤ Real.exp (-3 * L0 / 32) := (Real.exp_pos _).le
      have hprod : 0 ≤ Real.exp (-3 * L0 / 32) * S1 B r := mul_nonneg hexp hS
      linarith
    · have hNear_ne : Near.Nonempty := Finset.nonempty_iff_ne_empty.mpr hNear_empty
      rcases hNear_ne with ⟨x0, hx0mem⟩
      have hx0T : x0 ∈ T := (Finset.mem_filter.mp hx0mem).1
      have hx0p : |(x0 : ℝ) - (z : ℝ)| ≤ d / 2 := (Finset.mem_filter.mp hx0mem).2
      have hlip0 : |bdist B x0 - d| ≤ |(x0 : ℝ) - (z : ℝ)| := by
        dsimp [d]
        exact abs_bdist_sub_bdist_le B x0 z
      have hbx0_le : bdist B x0 ≤ d + |(x0 : ℝ) - (z : ℝ)| := by
        have h2 := (abs_le.mp hlip0).2
        linarith
      have hbx0_ge : (r : ℝ) ≤ bdist B x0 := bdist_ge_r_of_mem_Icc hx0T
      have hd_ge : 2 * (r : ℝ) / 3 ≤ d := by linarith
      have hterm_near : ∀ x ∈ Near,
          term x ≤ (2 / d) *
            Real.exp (-Real.pi * y *
              (|(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1))) := by
        intro x hx
        have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
        have hxp : |(x : ℝ) - (z : ℝ)| ≤ d / 2 := (Finset.mem_filter.mp hx).2
        have hbxpos : 0 < bdist B x := bdist_pos_of_mem_Icc hxT
        have hlip : |bdist B x - d| ≤ |(x : ℝ) - (z : ℝ)| := by
          dsimp [d]
          exact abs_bdist_sub_bdist_le B x z
        have hbx_ge : d / 2 ≤ bdist B x := by
          have h1 := (abs_le.mp hlip).1
          linarith
        have hinv_le : (bdist B x)⁻¹ ≤ 2 / d := by
          have h1 : 1 / bdist B x ≤ 1 / (d / 2) :=
            one_div_le_one_div_of_le (by positivity) hbx_ge
          have h2 : 1 / (d / 2) = 2 / d := by
            field_simp [hdpos.ne']
          have h1' : (bdist B x)⁻¹ ≤ 1 / (d / 2) := by
            simpa [one_div] using h1
          exact le_trans h1' (le_of_eq h2)
        have hdiff : |(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1) ≤
            ((x : ℝ) - c) ^ 2 - ((z : ℝ) - c) ^ 2 := hp_eventually x hxT
        have hpiy : 0 < Real.pi * y := mul_pos Real.pi_pos hy
        have hmul := mul_le_mul_of_nonneg_left hdiff (le_of_lt hpiy)
        have hexp_le : Real.exp (-Real.pi * y * (((x : ℝ) - c) ^ 2 - ((z : ℝ) - c) ^ 2)) ≤
            Real.exp (-Real.pi * y *
              (|(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1))) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hmul]
        dsimp [term]
        exact mul_le_mul hinv_le hexp_le (Real.exp_pos _).le (by positivity)
      have hsum_near_le : ∑ x ∈ Near, term x ≤
          (2 / d) * ∑ x ∈ Near,
            Real.exp (-Real.pi * y *
              (|(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1))) := by
        calc
          ∑ x ∈ Near, term x
              ≤ ∑ x ∈ Near, (2 / d) *
                  Real.exp (-Real.pi * y *
                    (|(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1))) :=
                Finset.sum_le_sum hterm_near
          _ = (2 / d) * ∑ x ∈ Near,
                  Real.exp (-Real.pi * y *
                    (|(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1))) := by
                rw [Finset.mul_sum]
      have hkernel := sum_exp_abs_shift_le hy Near z
      have hsecond_le : (2 / d) * ∑ x ∈ Near,
            Real.exp (-Real.pi * y *
              (|(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1))) ≤
          (2 / d) * (3 + 1 / Real.sqrt y) :=
        mul_le_mul_of_nonneg_left hkernel (by positivity)
      have h6d : 6 / d ≤ 9 / (r : ℝ) := by
        rw [div_le_div_iff₀ hdpos hrpos]
        nlinarith [hd_ge]
      have hscale := inv_mul_sqrt_le_of_scale (y := y) (d := d) (L0 := L0) hy hdpos
        (by linarith) hyL
      have h2scale : 2 / (d * Real.sqrt y) ≤ 2 * Real.sqrt (2 * Real.pi / L0) := by
        have hthis := mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 2)
        have heq : 2 * (1 / (d * Real.sqrt y)) = 2 / (d * Real.sqrt y) := by ring
        rwa [heq] at hthis
      have hsqy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
      calc
        ∑ x ∈ Near, term x ≤ (2 / d) * (3 + 1 / Real.sqrt y) :=
          le_trans hsum_near_le hsecond_le
        _ = 6 / d + 2 / (d * Real.sqrt y) := by
          field_simp [hdpos.ne', hsqy]
          ring
        _ ≤ 9 / (r : ℝ) + 2 * Real.sqrt (2 * Real.pi / L0) := by linarith [h6d, h2scale]
  have hFar_bound : ∑ x ∈ Far, term x ≤ Real.exp (-3 * L0 / 32) * S1 B r := by
    have hterm_far : ∀ x ∈ Far,
        term x ≤ (bdist B x)⁻¹ * Real.exp (-3 * L0 / 32) := by
      intro x hx
      have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
      have hxnot : ¬ p x := (Finset.mem_filter.mp hx).2
      have hk_gt : d / 2 < |(x : ℝ) - (z : ℝ)| := lt_of_not_ge hxnot
      have hbxpos : 0 < bdist B x := bdist_pos_of_mem_Icc hxT
      have hk_ge : (r : ℝ) / 3 ≤ |(x : ℝ) - (z : ℝ)| := by
        by_contra hlt
        have hlt' : |(x : ℝ) - (z : ℝ)| < (r : ℝ) / 3 := not_le.mp hlt
        have hlip : |bdist B x - d| ≤ |(x : ℝ) - (z : ℝ)| := by
          dsimp [d]
          exact abs_bdist_sub_bdist_le B x z
        have hbx_le : bdist B x ≤ d + |(x : ℝ) - (z : ℝ)| := by
          have h2 := (abs_le.mp hlip).2
          linarith
        have hbx_ge : (r : ℝ) ≤ bdist B x := bdist_ge_r_of_mem_Icc hxT
        nlinarith [hk_gt, hlt', hbx_le, hbx_ge]
      have hk_ge4 : (4 : ℝ) ≤ |(x : ℝ) - (z : ℝ)| := by
        have hr12 : (12 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hkdiff : (3 * d ^ 2) / 16 ≤ ((x : ℝ) - c) ^ 2 - ((z : ℝ) - c) ^ 2 := by
        have hquad : (3 / 4 : ℝ) * |(x : ℝ) - (z : ℝ)| ^ 2 ≤
            |(x : ℝ) - (z : ℝ)| * (|(x : ℝ) - (z : ℝ)| - 1) := by
          set k := |(x : ℝ) - (z : ℝ)|
          have hk4 : 0 ≤ k - 4 := by linarith
          have hprod : 0 ≤ k * (k - 4) := mul_nonneg (by linarith) hk4
          dsimp [k] at hprod ⊢
          nlinarith [hprod]
        have hsqle : (d / 2) ^ 2 ≤ |(x : ℝ) - (z : ℝ)| ^ 2 := by
          have hd2 : 0 ≤ d / 2 := le_of_lt (by positivity : 0 < d / 2)
          have hk2 : d / 2 ≤ |(x : ℝ) - (z : ℝ)| := le_of_lt hk_gt
          exact pow_le_pow_left₀ hd2 hk2 2
        have hshift := hp_eventually x hxT
        have hcomb : (3 * d ^ 2) / 16 ≤ (3 / 4 : ℝ) * |(x : ℝ) - (z : ℝ)| ^ 2 := by
          nlinarith [hsqle]
        linarith
      have hpiy : 0 < Real.pi * y := mul_pos Real.pi_pos hy
      have hL0le : L0 ≤ 2 * Real.pi * d ^ 2 * y := by
        have hden : 0 < 2 * Real.pi * d ^ 2 := by positivity
        have h1 := (div_le_iff₀ hden).mp hyL
        nlinarith [h1]
      have hprod1 : Real.pi * y * ((3 * d ^ 2) / 16) ≤
          Real.pi * y * (((x : ℝ) - c) ^ 2 - ((z : ℝ) - c) ^ 2) :=
        mul_le_mul_of_nonneg_left hkdiff (le_of_lt hpiy)
      have hprod2 : 3 * L0 / 32 ≤ Real.pi * y * ((3 * d ^ 2) / 16) := by
        nlinarith [hL0le]
      have hexp_arg : -Real.pi * y * (((x : ℝ) - c) ^ 2 - ((z : ℝ) - c) ^ 2) ≤
          -3 * L0 / 32 := by nlinarith [hprod1, hprod2]
      have hexp_le : Real.exp (-Real.pi * y * (((x : ℝ) - c) ^ 2 - ((z : ℝ) - c) ^ 2)) ≤
          Real.exp (-3 * L0 / 32) := Real.exp_le_exp.mpr hexp_arg
      dsimp [term]
      exact mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (le_of_lt hbxpos))
    have hsum_far : ∑ x ∈ Far, term x ≤
        ∑ x ∈ Far, (bdist B x)⁻¹ * Real.exp (-3 * L0 / 32) :=
      Finset.sum_le_sum hterm_far
    have hsum_far_eq : ∑ x ∈ Far, (bdist B x)⁻¹ * Real.exp (-3 * L0 / 32) =
        Real.exp (-3 * L0 / 32) * ∑ x ∈ Far, (bdist B x)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    have hS1_far : ∑ x ∈ Far, (bdist B x)⁻¹ ≤ S1 B r := by
      unfold S1
      dsimp [Far, T]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro x hx _hxnot
      exact inv_nonneg.mpr (le_of_lt (bdist_pos_of_mem_Icc hx))
    have hfar_le : Real.exp (-3 * L0 / 32) * ∑ x ∈ Far, (bdist B x)⁻¹ ≤
        Real.exp (-3 * L0 / 32) * S1 B r :=
      mul_le_mul_of_nonneg_left hS1_far (Real.exp_pos _).le
    calc
      ∑ x ∈ Far, term x ≤ ∑ x ∈ Far, (bdist B x)⁻¹ * Real.exp (-3 * L0 / 32) := hsum_far
      _ = Real.exp (-3 * L0 / 32) * ∑ x ∈ Far, (bdist B x)⁻¹ := hsum_far_eq
      _ ≤ Real.exp (-3 * L0 / 32) * S1 B r := hfar_le
  have hsplit := Finset.sum_filter_add_sum_filter_not T p term
  dsimp [Near, Far, T, term] at hNear_bound hFar_bound hsplit ⊢
  rw [← hsplit]
  linarith [hNear_bound, hFar_bound]

private lemma harmonic_sub_eq_sum_Icc {r m : ℕ} (h : r ≤ m) :
    (harmonic m : ℝ) - (harmonic r : ℝ) =
      ∑ k ∈ Finset.Icc (r + 1) m, ((k : ℝ)⁻¹) := by
  induction m, h using Nat.le_induction with
  | base =>
      rw [sub_self]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_Icc] at hx
      omega
  | succ n hrn ih =>
      have hstep : (harmonic (n + 1) : ℝ) =
          (harmonic n : ℝ) + (((n + 1 : ℕ) : ℝ))⁻¹ := by
        rw [harmonic_succ n]
        push_cast
        ring
      rw [hstep]
      rw [Finset.sum_Icc_succ_top (a := r + 1) (b := n)
        (by omega : r + 1 ≤ n + 1) (f := fun k : ℕ => ((k : ℝ)⁻¹))]
      rw [← ih]
      ring

theorem S1_ge_two_harmonic_diff {B r : ℕ} (h2r : 2 * r < B) :
    2 * ((harmonic (B / 2) : ℝ) - (harmonic r : ℝ)) ≤ S1 B r := by
  have hr_le_m : r ≤ B / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    omega
  have hKsum := harmonic_sub_eq_sum_Icc (r := r) (m := B / 2) hr_le_m
  let K : Finset ℕ := Finset.Icc (r + 1) (B / 2)
  let T : Finset ℤ := Finset.Icc (r : ℤ) ((B : ℤ) - 1 - r)
  let L : Finset ℤ := K.image (fun k : ℕ => (k : ℤ) - 1)
  let R : Finset ℤ := K.image (fun k : ℕ => (B : ℤ) - (k : ℤ))
  have hLinj : Set.InjOn (fun k : ℕ => (k : ℤ) - 1) (↑K : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hab' : (a : ℤ) = (b : ℤ) := by omega
    exact_mod_cast hab'
  have hRinj : Set.InjOn (fun k : ℕ => (B : ℤ) - (k : ℤ)) (↑K : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hab' : (a : ℤ) = (b : ℤ) := by omega
    exact_mod_cast hab'
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨a, haK, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨b, hbK, hxb⟩
    have ha2 : (a : ℤ) * 2 ≤ (B : ℤ) := by
      have hN := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp
        (Finset.mem_Icc.mp haK).2
      exact_mod_cast hN
    have hb2 : (b : ℤ) * 2 ≤ (B : ℤ) := by
      have hN := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp
        (Finset.mem_Icc.mp hbK).2
      exact_mod_cast hN
    omega
  have hsubset : L ∪ R ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxL | hxR
    · rcases Finset.mem_image.mp hxL with ⟨k, hkK, rfl⟩
      have hkI := Finset.mem_Icc.mp hkK
      have hk_low : (r : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hkI.1
      have hk2 : (k : ℤ) * 2 ≤ (B : ℤ) := by
        have hN := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hkI.2
        exact_mod_cast hN
      have h2rZ : 2 * (r : ℤ) < (B : ℤ) := by exact_mod_cast h2r
      dsimp [T]
      rw [Finset.mem_Icc]
      constructor <;> omega
    · rcases Finset.mem_image.mp hxR with ⟨k, hkK, rfl⟩
      have hkI := Finset.mem_Icc.mp hkK
      have hk_low : (r : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hkI.1
      have hk2 : (k : ℤ) * 2 ≤ (B : ℤ) := by
        have hN := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hkI.2
        exact_mod_cast hN
      have h2rZ : 2 * (r : ℤ) < (B : ℤ) := by exact_mod_cast h2r
      dsimp [T]
      rw [Finset.mem_Icc]
      constructor <;> omega
  have hLsum : ∑ x ∈ L, (bdist B x)⁻¹ = ∑ k ∈ K, (k : ℝ)⁻¹ := by
    have himg := Finset.sum_image (s := K)
      (g := fun k : ℕ => (k : ℤ) - 1) (f := fun x : ℤ => (bdist B x)⁻¹) hLinj
    have hval : ∀ k ∈ K, (bdist B ((k : ℤ) - 1))⁻¹ = (k : ℝ)⁻¹ := by
      intro k hk
      have hk2N := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp
        (Finset.mem_Icc.mp hk).2
      have hk2R : (k : ℝ) * 2 ≤ (B : ℝ) := by exact_mod_cast hk2N
      have hb : bdist B ((k : ℤ) - 1) = (k : ℝ) := by
        unfold bdist
        have hcast1 : ((((k : ℤ) - 1 : ℤ) : ℝ) + 1) = (k : ℝ) := by push_cast; ring
        have hcast2 : ((B : ℝ) - (((k : ℤ) - 1 : ℤ) : ℝ)) = (B : ℝ) - (k : ℝ) + 1 := by
          push_cast; ring
        rw [hcast1, hcast2, min_eq_left]
        linarith
      rw [hb]
    rw [himg]
    exact Finset.sum_congr rfl hval
  have hRsum : ∑ x ∈ R, (bdist B x)⁻¹ = ∑ k ∈ K, (k : ℝ)⁻¹ := by
    have himg := Finset.sum_image (s := K)
      (g := fun k : ℕ => (B : ℤ) - (k : ℤ)) (f := fun x : ℤ => (bdist B x)⁻¹) hRinj
    have hval : ∀ k ∈ K, (bdist B ((B : ℤ) - (k : ℤ)))⁻¹ = (k : ℝ)⁻¹ := by
      intro k hk
      have hk2N := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp
        (Finset.mem_Icc.mp hk).2
      have hk2R : (k : ℝ) * 2 ≤ (B : ℝ) := by exact_mod_cast hk2N
      have hb : bdist B ((B : ℤ) - (k : ℤ)) = (k : ℝ) := by
        unfold bdist
        have hcast1 : ((((B : ℤ) - (k : ℤ) : ℤ) : ℝ) + 1) = (B : ℝ) - (k : ℝ) + 1 := by
          push_cast; ring
        have hcast2 : ((B : ℝ) - (((B : ℤ) - (k : ℤ) : ℤ) : ℝ)) = (k : ℝ) := by
          push_cast; ring
        rw [hcast1, hcast2, min_eq_right]
        linarith
      rw [hb]
    rw [himg]
    exact Finset.sum_congr rfl hval
  have hle_union : ∑ x ∈ L ∪ R, (bdist B x)⁻¹ ≤ S1 B r := by
    unfold S1
    dsimp [T] at hsubset ⊢
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun x hx _ => inv_nonneg.mpr (le_of_lt (bdist_pos_of_mem_Icc hx)))
  have hunion_sum : ∑ x ∈ L ∪ R, (bdist B x)⁻¹ =
      ∑ x ∈ L, (bdist B x)⁻¹ + ∑ x ∈ R, (bdist B x)⁻¹ :=
    Finset.sum_union hdisj
  rw [hKsum]
  calc
    2 * ∑ k ∈ K, (k : ℝ)⁻¹ = ∑ k ∈ K, (k : ℝ)⁻¹ + ∑ k ∈ K, (k : ℝ)⁻¹ := by ring
    _ = ∑ x ∈ L, (bdist B x)⁻¹ + ∑ x ∈ R, (bdist B x)⁻¹ := by rw [hLsum, hRsum]
    _ = ∑ x ∈ L ∪ R, (bdist B x)⁻¹ := hunion_sum.symm
    _ ≤ S1 B r := hle_union

private lemma bdist_pos_of_coord {B : ℕ} {x : ℤ} (h0 : 0 ≤ x) (hB : x < (B : ℤ)) :
    0 < bdist B x := by
  unfold bdist
  have h1 : 0 < (x : ℝ) + 1 := by
    have hx0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h0
    linarith
  have h2 : 0 < (B : ℝ) - (x : ℝ) := by
    have hxB : (x : ℝ) < (B : ℝ) := by exact_mod_cast hB
    linarith
  exact lt_min h1 h2

private lemma L_cut_lt_log_div {ε M θ : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1)
    (_hθ0 : 0 < θ) (_hθ1 : θ < 1) (hM : ε ^ θ < M) :
    (1 - θ) * Real.log (1 / ε) < Real.log (M / ε) := by
  have hpowpos : 0 < ε ^ θ := Real.rpow_pos_of_pos hε0 θ
  have hMpos : 0 < M := lt_trans hpowpos hM
  have hloglt : Real.log (ε ^ θ) < Real.log M := Real.log_lt_log hpowpos hM
  rw [Real.log_rpow hε0] at hloglt
  have hlogdiv : Real.log (M / ε) = Real.log M - Real.log ε :=
    Real.log_div hMpos.ne' hε0.ne'
  have hloginv : Real.log (1 / ε) = -Real.log ε := by
    rw [one_div, Real.log_inv]
  rw [hlogdiv, hloginv]
  nlinarith [hloglt]

private lemma posDiagAtom_update_le_coord {D : ℕ} (w : ℝ) (y c : Fin D → ℝ)
    (zStar : Fin D → ℤ) (j : Fin D) (x : ℤ)
    (hw : 0 < w) (hy : 0 < y j)
    (hle : posDiagAtom w y c (Function.update zStar j x) ≤ posDiagAtom w y c zStar) :
    ((zStar j : ℝ) - c j) ^ 2 ≤ ((x : ℝ) - c j) ^ 2 := by
  have hupd := posDiagAtom_update_eq w y c zStar j x
  have hupdz : posDiagAtom w y c zStar =
      w * Real.exp (-Real.pi * (y j * ((zStar j : ℝ) - c j) ^ 2 +
        ∑ k ∈ Finset.univ.erase j, y k * ((zStar k : ℝ) - c k) ^ 2)) := by
    have hself : zStar = Function.update zStar j (zStar j) :=
      (Function.update_eq_self j zStar).symm
    conv_lhs => rw [hself]
    exact posDiagAtom_update_eq w y c zStar j (zStar j)
  rw [hupd, hupdz] at hle
  let A : ℝ := ∑ k ∈ Finset.univ.erase j, y k * ((zStar k : ℝ) - c k) ^ 2
  have hexp_le : Real.exp (-Real.pi * (y j * ((x : ℝ) - c j) ^ 2 + A)) ≤
      Real.exp (-Real.pi * (y j * ((zStar j : ℝ) - c j) ^ 2 + A)) := by
    by_contra h
    have hlt : Real.exp (-Real.pi * (y j * ((zStar j : ℝ) - c j) ^ 2 + A)) <
        Real.exp (-Real.pi * (y j * ((x : ℝ) - c j) ^ 2 + A)) := lt_of_not_ge h
    have hm := mul_lt_mul_of_pos_left hlt hw
    linarith
  have harg := Real.exp_le_exp.mp hexp_le
  have hmul : y j * ((zStar j : ℝ) - c j) ^ 2 ≤ y j * ((x : ℝ) - c j) ^ 2 := by
    have hpi := Real.pi_pos
    nlinarith [harg]
  by_contra h
  have hlt : ((x : ℝ) - c j) ^ 2 < ((zStar j : ℝ) - c j) ^ 2 := not_le.mp h
  have hm := mul_lt_mul_of_pos_left hlt hy
  linarith

private lemma weighted_posDiagAtom_sum_eq {D B : ℕ} (w : ℝ) (y c : Fin D → ℝ)
    (zStar : Fin D → ℤ) (T : Finset ℤ) :
    ∑ z ∈ Fintype.piFinset (fun _ : Fin D => T),
      (∏ j : Fin D, (bdist B (z j))⁻¹) * posDiagAtom w y c z =
      posDiagAtom w y c zStar *
        ∏ j : Fin D, ∑ x ∈ T, (bdist B x)⁻¹ * Real.exp (-Real.pi * y j *
          (((x : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2)) := by
  have hstep : ∀ z : Fin D → ℤ,
      (∏ j : Fin D, (bdist B (z j))⁻¹) * posDiagAtom w y c z =
        posDiagAtom w y c zStar * ∏ j : Fin D,
          ((bdist B (z j))⁻¹ * Real.exp (-Real.pi * y j *
            (((z j : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2))) := by
    intro z
    rw [posDiagAtom_eq_max_mul_prod w y c zStar z, Finset.prod_mul_distrib]
    ring
  calc
    ∑ z ∈ Fintype.piFinset (fun _ : Fin D => T),
        (∏ j : Fin D, (bdist B (z j))⁻¹) * posDiagAtom w y c z
        = ∑ z ∈ Fintype.piFinset (fun _ : Fin D => T),
            posDiagAtom w y c zStar * ∏ j : Fin D,
              ((bdist B (z j))⁻¹ * Real.exp (-Real.pi * y j *
                (((z j : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2))) :=
          Finset.sum_congr rfl (fun z _ => hstep z)
    _ = posDiagAtom w y c zStar *
          ∑ z ∈ Fintype.piFinset (fun _ : Fin D => T), ∏ j : Fin D,
            ((bdist B (z j))⁻¹ * Real.exp (-Real.pi * y j *
              (((z j : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2))) := by
          rw [Finset.mul_sum]
    _ = posDiagAtom w y c zStar *
          ∏ j : Fin D, ∑ x ∈ T,
            (bdist B x)⁻¹ * Real.exp (-Real.pi * y j *
              (((x : ℝ) - c j) ^ 2 - ((zStar j : ℝ) - c j) ^ 2)) := by
          rw [Finset.prod_univ_sum]

private lemma summable_exp_neg_sq_int {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hnat_le : ∀ n : ℕ, (n : ℝ) ≤ ((n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one h1
      have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg hn0 (by linarith)
      nlinarith [hprod]
  have hpos : Summable (fun n : ℕ => Real.exp (-a * (((n : ℤ) : ℝ) ^ 2))) := by
    have h := Real.summable_exp_nat_mul_of_ge (c := -a) (by linarith)
      (f := fun n : ℕ => (n : ℝ) ^ 2) hnat_le
    simpa using h
  have hneg : Summable (fun n : ℕ => Real.exp (-a * (((-(n : ℤ)) : ℝ) ^ 2))) := by
    simpa [Int.cast_neg, Int.cast_natCast, neg_sq] using
      (Real.summable_exp_nat_mul_of_ge (c := -a) (by linarith)
        (f := fun n : ℕ => (n : ℝ) ^ 2) hnat_le)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hpos, by simpa using hneg⟩

private lemma summable_fin_prod {D : ℕ} {g : ℤ → ℝ} (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) :
    Summable (fun z : Fin D → ℤ => ∏ j : Fin D, g (z j)) := by
  induction D with
  | zero =>
      exact Summable.of_finite
  | succ n ih =>
      let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
      have hcomp : (fun z : Fin (n + 1) → ℤ => ∏ j : Fin (n + 1), g (z j)) ∘ e =
          fun p : ℤ × (Fin n → ℤ) => g p.1 * ∏ j : Fin n, g (p.2 j) := by
        funext p
        dsimp [Function.comp]
        rw [Fin.consEquiv_apply, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← Equiv.summable_iff e, hcomp]
      apply Summable.mul_of_nonneg hg ih hg0
      intro q
      exact Finset.prod_nonneg (fun j _ => hg0 (q j))

private lemma summable_exp_neg_sum_sq {D : ℕ} {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Fin D → ℤ => Real.exp (-a * ∑ j : Fin D, (z j : ℝ) ^ 2)) := by
  have hg : Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := summable_exp_neg_sq_int ha
  have hprod := summable_fin_prod (D := D) hg (fun n => (Real.exp_pos _).le)
  have heq : (fun z : Fin D → ℤ => Real.exp (-a * ∑ j : Fin D, (z j : ℝ) ^ 2)) =
      fun z : Fin D → ℤ => ∏ j : Fin D, Real.exp (-a * (z j : ℝ) ^ 2) := by
    funext z
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
  rw [heq]
  exact hprod

private lemma summable_posDiagAtom {D : ℕ} (w : ℝ) (y c : Fin D → ℝ) (hw : 0 ≤ w)
    (hy : ∀ j, 0 < y j) : Summable (fun z : Fin D → ℤ => posDiagAtom w y c z) := by
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · subst D
    exact Summable.of_finite
  · obtain ⟨j0, _, hj0min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin D)) y
      (by exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hDpos⟩⟩)
    let y0 : ℝ := y j0
    have hy0pos : 0 < y0 := hy j0
    have hy0le : ∀ j, y0 ≤ y j := fun j => hj0min j (Finset.mem_univ j)
    have hsumm_decay : Summable (fun z : Fin D → ℤ =>
        Real.exp (-(Real.pi * y0 / 2) * ∑ j : Fin D, (z j : ℝ) ^ 2)) :=
      summable_exp_neg_sum_sq (D := D) (a := Real.pi * y0 / 2) (by positivity)
    let C : ℝ := w * Real.exp (Real.pi * y0 * ∑ j : Fin D, (c j) ^ 2)
    have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
    have hbound : ∀ z : Fin D → ℤ, posDiagAtom w y c z ≤
        C * Real.exp (-(Real.pi * y0 / 2) * ∑ j : Fin D, (z j : ℝ) ^ 2) := by
      intro z
      unfold posDiagAtom
      have hterm : ∀ j : Fin D,
          y0 * ((1 / 2 : ℝ) * (z j : ℝ) ^ 2 - (c j) ^ 2) ≤
            y j * ((z j : ℝ) - c j) ^ 2 := by
        intro j
        have hsq_nn : 0 ≤ ((z j : ℝ) - c j) ^ 2 := sq_nonneg _
        have hstep1 : y0 * (((z j : ℝ) - c j) ^ 2) ≤ y j * (((z j : ℝ) - c j) ^ 2) :=
          mul_le_mul_of_nonneg_right (hy0le j) hsq_nn
        have hcauchy : (1 / 2 : ℝ) * (z j : ℝ) ^ 2 - (c j) ^ 2 ≤ ((z j : ℝ) - c j) ^ 2 := by
          nlinarith [sq_nonneg ((z j : ℝ) - 2 * c j)]
        have hstep2 : y0 * ((1 / 2 : ℝ) * (z j : ℝ) ^ 2 - (c j) ^ 2) ≤
            y0 * (((z j : ℝ) - c j) ^ 2) :=
          mul_le_mul_of_nonneg_left hcauchy (le_of_lt hy0pos)
        exact le_trans hstep2 hstep1
      have hsum_lower : (y0 / 2) * (∑ j : Fin D, (z j : ℝ) ^ 2) -
          y0 * (∑ j : Fin D, (c j) ^ 2) ≤
          ∑ j : Fin D, y j * ((z j : ℝ) - c j) ^ 2 := by
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
        have heq : ∑ j : Fin D, y0 * ((1 / 2 : ℝ) * (z j : ℝ) ^ 2 - (c j) ^ 2) =
            (y0 / 2) * (∑ j : Fin D, (z j : ℝ) ^ 2) -
              y0 * (∑ j : Fin D, (c j) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rwa [heq] at hsum_le
      have hexp_le : Real.exp (-Real.pi * ∑ j : Fin D, y j * ((z j : ℝ) - c j) ^ 2) ≤
          Real.exp (Real.pi * y0 * ∑ j : Fin D, (c j) ^ 2) *
            Real.exp (-(Real.pi * y0 / 2) * ∑ j : Fin D, (z j : ℝ) ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hpi : 0 < Real.pi := Real.pi_pos
        have hmul := mul_le_mul_of_nonneg_left hsum_lower (le_of_lt hpi)
        nlinarith [hmul]
      calc
        w * Real.exp (-Real.pi * ∑ j : Fin D, y j * ((z j : ℝ) - c j) ^ 2)
            ≤ w * (Real.exp (Real.pi * y0 * ∑ j : Fin D, (c j) ^ 2) *
                Real.exp (-(Real.pi * y0 / 2) * ∑ j : Fin D, (z j : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_le hw
        _ = C * Real.exp (-(Real.pi * y0 / 2) * ∑ j : Fin D, (z j : ℝ) ^ 2) := by
              dsimp [C]; ring
    have hdom : Summable (fun z : Fin D → ℤ =>
        C * Real.exp (-(Real.pi * y0 / 2) * ∑ j : Fin D, (z j : ℝ) ^ 2)) :=
      Summable.mul_left C hsumm_decay
    exact Summable.of_nonneg_of_le (fun z => posDiagAtom_nonneg w y c z hw) hbound hdom

private lemma summable_boxIndicatorReal {D B : ℕ} :
    Summable (boxIndicatorReal B : (Fin D → ℤ) → ℝ) := by
  let box : Finset (Fin D → ℤ) :=
    Fintype.piFinset (fun _ : Fin D => Finset.Icc (0 : ℤ) ((B : ℤ) - 1))
  apply summable_of_ne_finset_zero (s := box)
  intro z hz
  have hnotall : ¬ (∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ)) := by
    intro hall
    apply hz
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    exact ⟨(hall j).1, by have := (hall j).2; omega⟩
  unfold boxIndicatorReal
  simp [hnotall]

def U1 (B r : ℕ) (L_cut : ℝ) : ℝ :=
  9 / (r : ℝ) + 2 * Real.sqrt (2 * Real.pi / L_cut) + Real.exp (-3 * L_cut / 32) * S1 B r

theorem positive_diagonal_gaussian_term_lower_bound
    {D B r N : ℕ} (_hD : 1 ≤ D) (hB : 2 ≤ B) (hr : 12 ≤ r) (h2r : 2 * r < B)
    {ε θ : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 4)) (hθ : θ ∈ Set.Ioo 0 1)
    (hLcut : 4 ≤ (1 - θ) * Real.log (1 / ε))
    (w : Fin N → ℝ) (y c : Fin N → Fin D → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hy : ∀ k j, 0 < y k j)
    (herror : ∑' z : Fin D → ℤ,
      |(∑ k : Fin N, posDiagAtom (w k) (y k) (c k) z) -
        (if ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) then 1 else 0)| ≤ ε)
    (hS : 0 < S1 B r)
    (hU : 0 < U1 B r ((1 - θ) * Real.log (1 / ε))) :
    min ((1 - ε / (S1 B r) ^ D) / ε ^ θ)
        ((4 / 5) * ((S1 B r) ^ D - ε) /
          (U1 B r ((1 - θ) * Real.log (1 / ε))) ^ D) ≤ (N : ℝ) := by
  let Lc : ℝ := (1 - θ) * Real.log (1 / ε)
  let A : (Fin D → ℤ) → ℝ := fun z => ∑ k : Fin N, posDiagAtom (w k) (y k) (c k) z
  let ind : (Fin D → ℤ) → ℝ := fun z =>
    if ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) then 1 else 0
  change ∑' z : Fin D → ℤ, |A z - ind z| ≤ ε at herror
  have hAtom_summ : ∀ k : Fin N,
      Summable (fun z : Fin D → ℤ => posDiagAtom (w k) (y k) (c k) z) :=
    fun k => summable_posDiagAtom (D := D) (w k) (y k) (c k) (hw k) (hy k)
  have hA_summ : Summable A := by
    have h := summable_sum (s := Finset.univ)
      (f := fun k : Fin N => fun z : Fin D → ℤ => posDiagAtom (w k) (y k) (c k) z)
      (fun k _ => hAtom_summ k)
    simpa [A] using h
  have hind_summ : Summable ind := by
    have hfun : ind = (boxIndicatorReal B : (Fin D → ℤ) → ℝ) := by
      funext z
      simp only [ind, boxIndicatorReal]
    rw [hfun]
    exact summable_boxIndicatorReal (D := D) (B := B)
  have herr_summ : Summable (fun z : Fin D → ℤ => |A z - ind z|) :=
    (hA_summ.sub hind_summ).abs
  have herr_term : ∀ z0 : Fin D → ℤ, |A z0 - ind z0| ≤ ε := by
    intro z0
    have h := Summable.sum_le_tsum ({z0} : Finset (Fin D → ℤ))
      (fun z _ => abs_nonneg (A z - ind z)) herr_summ
    simp only [Finset.sum_singleton] at h
    exact le_trans h herror
  let box : Finset (Fin D → ℤ) :=
    Fintype.piFinset (fun _ : Fin D => Finset.Icc (0 : ℤ) ((B : ℤ) - 1))
  have hbox_ne : box.Nonempty := by
    dsimp [box]
    rw [Fintype.piFinset_nonempty]
    intro j
    exact ⟨0, by rw [Finset.mem_Icc]; omega⟩
  have hmax_exists : ∀ k : Fin N, ∃ z ∈ box, ∀ z' ∈ box,
      posDiagAtom (w k) (y k) (c k) z' ≤ posDiagAtom (w k) (y k) (c k) z :=
    fun k => Finset.exists_max_image box (fun z => posDiagAtom (w k) (y k) (c k) z) hbox_ne
  let zStar : Fin N → (Fin D → ℤ) := fun k => Classical.choose (hmax_exists k)
  have hzStar_mem : ∀ k, zStar k ∈ box := fun k => (Classical.choose_spec (hmax_exists k)).1
  have hzStar_max : ∀ k z', z' ∈ box →
      posDiagAtom (w k) (y k) (c k) z' ≤ posDiagAtom (w k) (y k) (c k) (zStar k) :=
    fun k => (Classical.choose_spec (hmax_exists k)).2
  have hzStar_coord : ∀ k j, 0 ≤ zStar k j ∧ zStar k j < (B : ℤ) := by
    intro k j
    have hmem := (Fintype.mem_piFinset.mp (hzStar_mem k)) j
    rw [Finset.mem_Icc] at hmem
    exact ⟨hmem.1, by omega⟩
  have hbox_all : ∀ k z, (∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ)) →
      posDiagAtom (w k) (y k) (c k) z ≤ posDiagAtom (w k) (y k) (c k) (zStar k) := by
    intro k z hz
    have hzbox : z ∈ box := by
      dsimp [box]
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      exact ⟨(hz j).1, by have := (hz j).2; omega⟩
    exact hzStar_max k z hzbox
  let T : Finset ℤ := Finset.Icc (r : ℤ) ((B : ℤ) - 1 - r)
  let inner : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => T)
  let ω : (Fin D → ℤ) → ℝ := fun z => ∏ j : Fin D, (bdist B (z j))⁻¹
  have hinner_subset_box : inner ⊆ box := by
    intro z hz
    rw [Fintype.mem_piFinset] at hz ⊢
    intro j
    have hj := Finset.mem_Icc.mp (hz j)
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
    rw [Finset.mem_Icc]
    have hge : (0 : ℤ) ≤ z j := le_trans hr0 hj.1
    have hlt : z j < (B : ℤ) := by omega
    exact ⟨hge, by omega⟩
  have hinner_ind : ∀ z ∈ inner, ind z = 1 := by
    intro z hz
    have hmem := hinner_subset_box hz
    have hall : ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) := by
      intro j
      have hj := (Fintype.mem_piFinset.mp hmem) j
      rw [Finset.mem_Icc] at hj
      exact ⟨hj.1, by omega⟩
    dsimp [ind]
    simp [hall]
  have hinner_bdist_pos : ∀ z ∈ inner, ∀ j : Fin D, 0 < bdist B (z j) := by
    intro z hz j
    have hmem := (Fintype.mem_piFinset.mp (hinner_subset_box hz)) j
    rw [Finset.mem_Icc] at hmem
    exact bdist_pos_of_coord hmem.1 (by omega)
  have hω_nonneg : ∀ z ∈ inner, 0 ≤ ω z := by
    intro z hz
    exact Finset.prod_nonneg (fun j _ => inv_nonneg.mpr (le_of_lt (hinner_bdist_pos z hz j)))
  have hω_le1 : ∀ z ∈ inner, ω z ≤ 1 := by
    intro z hz
    have hr12 : (12 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hinv_le1 : ∀ j : Fin D, (bdist B (z j))⁻¹ ≤ 1 := by
      intro j
      have hjT := (Fintype.mem_piFinset.mp hz) j
      have hge12 : (12 : ℝ) ≤ bdist B (z j) := le_trans hr12 (bdist_ge_r_of_mem_Icc hjT)
      have h1 : (1 : ℝ) ≤ bdist B (z j) := by linarith
      have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h1
      simpa [one_div] using hdiv
    calc
      ω z = ∏ j : Fin D, (bdist B (z j))⁻¹ := rfl
      _ ≤ ∏ _j : Fin D, (1 : ℝ) :=
        Finset.prod_le_prod₀ (s := Finset.univ)
          (f := fun j : Fin D => (bdist B (z j))⁻¹)
          (g := fun _ : Fin D => (1 : ℝ))
          (fun j _ => inv_nonneg.mpr (le_of_lt (hinner_bdist_pos z hz j)))
          (fun j _ => hinv_le1 j)
      _ = 1 := by simp
  have hω_sum : ∑ z ∈ inner, ω z = (S1 B r) ^ D := by
    unfold S1
    dsimp [inner, ω, T]
    rw [Finset.sum_pow' (Finset.Icc (r : ℤ) ((B : ℤ) - 1 - r))
      (fun x => (bdist B x)⁻¹) D]
  have hfin_err : ∑ z ∈ inner, |A z - ind z| ≤ ε := by
    have hle := Summable.sum_le_tsum inner (fun z _ => abs_nonneg (A z - ind z)) herr_summ
    exact le_trans hle herror
  have hweighted_err : ∑ z ∈ inner, ω z * |A z - ind z| ≤ ε := by
    calc
      ∑ z ∈ inner, ω z * |A z - ind z| ≤ ∑ z ∈ inner, |A z - ind z| := by
        apply Finset.sum_le_sum
        intro z hz
        have hw1 := hω_le1 z hz
        have hnn := abs_nonneg (A z - ind z)
        have := mul_le_mul_of_nonneg_right hw1 hnn
        linarith
      _ ≤ ε := hfin_err
  have hinner_lower : (S1 B r) ^ D - ε ≤ ∑ z ∈ inner, ω z * A z := by
    have hpoint : ∀ z ∈ inner, ω z * (1 - |A z - ind z|) ≤ ω z * A z := by
      intro z hz
      have hind := hinner_ind z hz
      have hA : 1 - |A z - ind z| ≤ A z := by
        have h := neg_le_abs (A z - ind z)
        rw [hind] at h ⊢
        linarith
      exact mul_le_mul_of_nonneg_left hA (hω_nonneg z hz)
    have hsum_ge := Finset.sum_le_sum hpoint
    have hsum_eq : ∑ z ∈ inner, ω z * (1 - |A z - ind z|) =
        (S1 B r) ^ D - ∑ z ∈ inner, ω z * |A z - ind z| := by
      calc
        ∑ z ∈ inner, ω z * (1 - |A z - ind z|)
            = ∑ z ∈ inner, (ω z - ω z * |A z - ind z|) := by
              apply Finset.sum_congr rfl
              intro z _
              ring
        _ = ∑ z ∈ inner, ω z - ∑ z ∈ inner, ω z * |A z - ind z| := by
              simp
        _ = (S1 B r) ^ D - ∑ z ∈ inner, ω z * |A z - ind z| := by rw [hω_sum]
    rw [hsum_eq] at hsum_ge
    linarith [hsum_ge, hweighted_err]
  have hout_atom : ∀ (k : Fin N) z, ¬ (∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ)) →
      posDiagAtom (w k) (y k) (c k) z ≤ ε := by
    intro k z hz
    have hAz_nn : 0 ≤ A z := by
      dsimp [A]
      exact Finset.sum_nonneg (fun l _ => posDiagAtom_nonneg (w l) (y l) (c l) z (hw l))
    have hG_le : posDiagAtom (w k) (y k) (c k) z ≤ A z := by
      dsimp [A]
      exact Finset.single_le_sum
        (f := fun l : Fin N => posDiagAtom (w l) (y l) (c l) z)
        (s := Finset.univ)
        (fun l _ => posDiagAtom_nonneg (w l) (y l) (c l) z (hw l))
        (Finset.mem_univ k)
    have hterm := herr_term z
    dsimp [ind] at hterm
    simp [hz] at hterm
    have hA_le : A z ≤ ε := by
      rw [abs_of_nonneg hAz_nn] at hterm
      exact hterm
    exact le_trans hG_le hA_le
  let M : Fin N → ℝ := fun k => posDiagAtom (w k) (y k) (c k) (zStar k)
  have hM_le_1e : ∀ k : Fin N, M k ≤ 1 + ε := by
    intro k
    have hcoord := hzStar_coord k
    have hind1 : ind (zStar k) = 1 := by
      dsimp [ind]
      simp [hcoord]
    have herr := herr_term (zStar k)
    rw [hind1] at herr
    have hub := (abs_le.mp herr).2
    have hMleA : M k ≤ A (zStar k) := by
      dsimp [M, A]
      exact Finset.single_le_sum
        (f := fun l : Fin N => posDiagAtom (w l) (y l) (c l) (zStar k))
        (s := Finset.univ)
        (fun l _ => posDiagAtom_nonneg (w l) (y l) (c l) (zStar k) (hw l))
        (Finset.mem_univ k)
    linarith
  let C : Fin N → ℝ := fun k =>
    ∑ z ∈ inner, ω z * posDiagAtom (w k) (y k) (c k) z
  let X : ℝ := ε ^ θ * (S1 B r) ^ D
  let Y : ℝ := (5 / 4) * (U1 B r Lc) ^ D
  have hXpos : 0 < X := mul_pos (Real.rpow_pos_of_pos hε.1 θ) (pow_pos hS D)
  have hYpos : 0 < Y := mul_pos (by norm_num) (pow_pos hU D)
  have hCmax : ∀ k : Fin N, C k ≤ max X Y := by
    intro k
    by_cases hMlow : M k ≤ ε ^ θ
    · have hlow : C k ≤ X := by
        have hterm : ∀ z ∈ inner, ω z * posDiagAtom (w k) (y k) (c k) z ≤ ω z * M k := by
          intro z hz
          have hzb := hinner_subset_box hz
          have hcoord : ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) := by
            intro j
            have hj := (Fintype.mem_piFinset.mp hzb) j
            rw [Finset.mem_Icc] at hj
            exact ⟨hj.1, by omega⟩
          exact mul_le_mul_of_nonneg_left (hbox_all k z hcoord) (hω_nonneg z hz)
        calc
          C k = ∑ z ∈ inner, ω z * posDiagAtom (w k) (y k) (c k) z := rfl
          _ ≤ ∑ z ∈ inner, ω z * M k := Finset.sum_le_sum hterm
          _ = (∑ z ∈ inner, ω z) * M k := by rw [Finset.sum_mul]
          _ = (S1 B r) ^ D * M k := by rw [hω_sum]
          _ = M k * (S1 B r) ^ D := by ring
          _ ≤ ε ^ θ * (S1 B r) ^ D :=
            mul_le_mul_of_nonneg_right hMlow (le_of_lt (pow_pos hS D))
        -- hmm target X definitional
      dsimp [X]
      exact le_trans hlow (le_max_left _ _)
    · have hMgt_pow : ε ^ θ < M k := lt_of_not_ge hMlow
      have hε1 : ε < 1 := by linarith [hε.2]
      have hMpos : 0 < M k := lt_trans (Real.rpow_pos_of_pos hε.1 θ) hMgt_pow
      have hwpos : 0 < w k := by
        by_contra hwle
        have hw0 : w k = 0 := le_antisymm (le_of_not_gt hwle) (hw k)
        dsimp [M, posDiagAtom] at hMpos
        simp [hw0] at hMpos
      have hmin_coord : ∀ j : Fin D, ∀ x : ℤ, 0 ≤ x → x < (B : ℤ) →
          ((zStar k j : ℝ) - c k j) ^ 2 ≤ ((x : ℝ) - c k j) ^ 2 := by
        intro j x hx0 hxB
        let z' : Fin D → ℤ := Function.update (zStar k) j x
        have hz'box : z' ∈ box := by
          dsimp [box]
          rw [Fintype.mem_piFinset]
          intro l
          rw [Finset.mem_Icc]
          by_cases hlj : l = j
          · subst l
            simp [z', Function.update_self]
            exact ⟨hx0, by omega⟩
          · have hcoord := hzStar_coord k l
            simp [z', Function.update_of_ne hlj]
            exact ⟨hcoord.1, by omega⟩
        have hle := hzStar_max k z' hz'box
        exact posDiagAtom_update_le_coord (w k) (y k) (c k) (zStar k) j x hwpos (hy k j) hle
      have hHle : ∀ j : Fin D,
          (∑ x ∈ T, (bdist B x)⁻¹ * Real.exp (-Real.pi * y k j *
            (((x : ℝ) - c k j) ^ 2 - ((zStar k j : ℝ) - c k j) ^ 2))) ≤ U1 B r Lc := by
        intro j
        have hz0 := (hzStar_coord k j).1
        have hzB := (hzStar_coord k j).2
        have hdposj : 0 < bdist B (zStar k j) := bdist_pos_of_coord hz0 hzB
        have hden : 0 < 2 * Real.pi * (bdist B (zStar k j)) ^ 2 := by
          have hpi := Real.pi_pos
          positivity
        have heps_lt_pow : ε < ε ^ θ := by
          have hpow := Real.rpow_lt_rpow_of_exponent_gt (x := ε) (y := 1) (z := θ)
            hε.1 hε1 hθ.2
          simpa using hpow
        have hMgt_eps : ε < posDiagAtom (w k) (y k) (c k) (zStar k) :=
          lt_trans heps_lt_pow hMgt_pow
        have hscale := pos_diag_parallelogram_scale_lb (D := D) (B := B) hB
          (w k) (y k) (c k) (zStar k) (hw k) (hy k) (hzStar_coord k) hε.1 hMgt_eps
          (fun z hz => hbox_all k z hz) (fun z hz => hout_atom k z hz) j
        have hlogcut := L_cut_lt_log_div hε.1 hε1 hθ.1 hθ.2 hMgt_pow
        have hratio : Lc / (2 * Real.pi * (bdist B (zStar k j)) ^ 2) ≤ y k j := by
          have h1 : Lc / (2 * Real.pi * (bdist B (zStar k j)) ^ 2) ≤
              Real.log (posDiagAtom (w k) (y k) (c k) (zStar k) / ε) /
                (2 * Real.pi * (bdist B (zStar k j)) ^ 2) :=
            div_le_div_of_nonneg_right (le_of_lt hlogcut) hden.le
          exact le_trans h1 hscale
        have hmainj := pos_atom_interior_harmonic_ub (B := B) (r := r) hB hr h2r
          (zStar k j) (c k j) (y k j) Lc hz0 hzB (hmin_coord j) (hy k j) hLcut hratio
        simpa [U1, Lc, T] using hmainj
      let H : Fin D → ℝ := fun j =>
        ∑ x ∈ T, (bdist B x)⁻¹ * Real.exp (-Real.pi * y k j *
          (((x : ℝ) - c k j) ^ 2 - ((zStar k j : ℝ) - c k j) ^ 2))
      have hHnonneg : ∀ j : Fin D, 0 ≤ H j := by
        intro j
        dsimp [H]
        apply Finset.sum_nonneg
        intro x hx
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt (bdist_pos_of_mem_Icc hx)))
          (Real.exp_pos _).le
      have hprod_le : (∏ j : Fin D, H j) ≤ (U1 B r Lc) ^ D := by
        calc
          ∏ j : Fin D, H j ≤ ∏ _j : Fin D, U1 B r Lc :=
            Finset.prod_le_prod₀ (s := Finset.univ) (f := H)
              (g := fun _ : Fin D => U1 B r Lc)
              (fun j _ => hHnonneg j) (fun j _ => hHle j)
          _ = (U1 B r Lc) ^ D := by rw [Finset.prod_const]; simp
      have hCfac : C k = M k * ∏ j : Fin D, H j := by
        dsimp [C, ω, inner, M, H, T]
        exact weighted_posDiagAtom_sum_eq (D := D) (B := B) (w k) (y k) (c k) (zStar k) T
      have hC_high : C k ≤ (5 / 4) * (U1 B r Lc) ^ D := by
        rw [hCfac]
        have hUposD : 0 ≤ (U1 B r Lc) ^ D := (pow_pos hU D).le
        have hM_le_54 : M k ≤ 5 / 4 := by
          have h1 := hM_le_1e k
          linarith [hε.2]
        calc
          M k * ∏ j : Fin D, H j ≤ M k * (U1 B r Lc) ^ D :=
            mul_le_mul_of_nonneg_left hprod_le (le_of_lt hMpos)
          _ ≤ (5 / 4) * (U1 B r Lc) ^ D :=
            mul_le_mul_of_nonneg_right hM_le_54 hUposD
      dsimp [Y]
      exact le_trans hC_high (le_max_right _ _)
  have hsumC_le : ∑ k : Fin N, C k ≤ (N : ℝ) * max X Y := by
    calc
      ∑ k : Fin N, C k ≤ ∑ _k : Fin N, max X Y := Finset.sum_le_sum (fun k _ => hCmax k)
      _ = (N : ℝ) * max X Y := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp
  have hinterchange : ∑ k : Fin N, C k = ∑ z ∈ inner, ω z * A z := by
    dsimp [C, A]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.mul_sum]
  let L : ℝ := (S1 B r) ^ D - ε
  have hmain_ineq : L ≤ (N : ℝ) * max X Y := by
    have h1 := hinner_lower
    have h2 := hsumC_le
    rw [hinterchange] at h2
    dsimp [L]
    linarith
  have hSDpos : 0 < (S1 B r) ^ D := pow_pos hS D
  have hB1 : (1 - ε / (S1 B r) ^ D) / ε ^ θ = L / X := by
    dsimp [L, X]
    field_simp [hSDpos.ne', (Real.rpow_pos_of_pos hε.1 θ).ne']
  have hB2 : ((4 / 5) * L / (U1 B r Lc) ^ D) = L / Y := by
    dsimp [Y]
    have hUD : (U1 B r Lc) ^ D ≠ 0 := (pow_pos hU D).ne'
    field_simp [hUD]
  by_cases hLpos : 0 < L
  · have hmaxpos : 0 < max X Y := lt_of_lt_of_le hXpos (le_max_left _ _)
    have hdiv_le : L / max X Y ≤ (N : ℝ) := (div_le_iff₀ hmaxpos).mpr hmain_ineq
    rw [hB1, hB2]
    rcases le_total X Y with hXY | hYX
    · have hLY_le_LX : L / Y ≤ L / X := by
        rw [div_le_div_iff₀ hYpos hXpos]
        exact mul_le_mul_of_nonneg_left hXY (le_of_lt hLpos)
      rw [min_eq_right hLY_le_LX]
      have h := hdiv_le
      rw [max_eq_right hXY] at h
      exact h
    · have hLX_le_LY : L / X ≤ L / Y := by
        rw [div_le_div_iff₀ hXpos hYpos]
        exact mul_le_mul_of_nonneg_left hYX (le_of_lt hLpos)
      rw [min_eq_left hLX_le_LY]
      have h := hdiv_le
      rw [max_eq_left hYX] at h
      exact h
  · have hLnonpos : L ≤ 0 := le_of_not_gt hLpos
    have hB1_le : (1 - ε / (S1 B r) ^ D) / ε ^ θ ≤ 0 := by
      rw [hB1]
      exact div_nonpos_of_nonpos_of_nonneg hLnonpos (le_of_lt hXpos)
    exact le_trans (min_le_left _ _) (le_trans hB1_le (Nat.cast_nonneg N))

end

noncomputable section

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

/-! ## Section 2.2: Periodic Gaussian, Fourier, and Dirichlet weighted `L^p` bounds -/

/-- Complex diagonal Gaussian atom on `ℤ^D`. -/
def complexDiagAtom {D : ℕ} (y c ξ : Fin D → ℝ) (z : Fin D → ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * ((∑ r : Fin D, y r * (z r - c r) ^ 2 : ℝ) : ℂ) +
    2 * (Real.pi : ℂ) * Complex.I * ((∑ r : Fin D, (z r - c r) * ξ r : ℝ) : ℂ))

/-- Complex diagonal Gaussian superposition on `ℤ^D`. -/
def complexDiagSuperposition {N D : ℕ} (w : Fin N → ℂ) (y c ξ : Fin N → Fin D → ℝ)
    (z : Fin D → ℤ) : ℂ :=
  ∑ k : Fin N, w k * complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ))

/-- Complex box indicator on `ℤ^D`. -/
def boxIndicatorC {D : ℕ} (B : ℕ) (z : Fin D → ℤ) : ℂ :=
  if ∀ r : Fin D, (0 : ℤ) ≤ z r ∧ z r < (B : ℤ) then 1 else 0

/-- One-dimensional Dirichlet kernel. -/
def dirichletKernelC (B : ℕ) (θ : ℝ) : ℂ :=
  ∑ z ∈ Finset.range B, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ))

/-- Concave-chord slope constant for the sharp main-lobe weighted `L^p` lower bound. -/
def lpMainLobeSlope (p : ℝ) : ℝ :=
  SharpDirichletWeightedLp.lpMainLobeSlope p

/-- Main-lobe weighted `L^p` lower bound (sharp Taylor + concave-chord). -/
def lpMainLobeBound (p : ℝ) : ℝ :=
  SharpDirichletWeightedLp.lpMainLobeSharp p

/-- Exact Wallis arch integral `∫_0^1 sin(π u)^p du = Γ((p+1)/2) / (√π * Γ(p/2 + 1))`. -/
def lpWallisArch (p : ℝ) : ℝ :=
  SharpDirichletWeightedLp.lpWallisArch p

/-- Dirichlet weighted `L^p` lower bound with exact Wallis arch and midpoint harmonic sum. -/
def lpDirichletLower (B : ℕ) (p : ℝ) : ℝ :=
  SharpDirichletWeightedLp.lpDirichletLowerSharp B p

/-- Exact 1D Gaussian weighted `L^p` constant `I_p(1, 0) = Γ(p/2) / (p π)^{p/2}` (sharp `1.0`). -/
def lpGaussianConst (p : ℝ) : ℝ :=
  Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)

/-- Periodized one-dimensional Gaussian. -/
def periodicGaussian1D (y ξ θ : ℝ) : ℝ :=
  ∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + m) ^ 2 / y)

/-! ## Elementary `L^p` sum inequalities -/

private lemma rpow_finset_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, a i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [Real.zero_rpow hp0.ne']
  | insert i s hi ih =>
      have hia : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
      have hsa : 0 ≤ ∑ j ∈ s, a j :=
        Finset.sum_nonneg (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      have hih : (∑ j ∈ s, a j) ^ p ≤ ∑ j ∈ s, a j ^ p :=
        ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact le_trans (Real.rpow_add_le_add_rpow hia hsa hp0.le hp1)
        (add_le_add le_rfl hih)

private lemma sum_rpow_le_card_mul_rpow_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ i ∈ s, a i ^ p ≤ (s.card : ℝ) ^ (1 - p) * (∑ i ∈ s, a i) ^ p := by
  classical
  by_cases hs : s = ∅
  · subst hs
    simp [Real.zero_rpow hp0.ne']
  · have hcard : (0 : ℝ) < (s.card : ℝ) := by
      have : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      exact_mod_cast this
    have hq : (1 : ℝ) ≤ 1 / p := by
      rw [le_div_iff₀ hp0]
      simpa using hp1.le
    have hHolder := Real.rpow_sum_le_const_mul_sum_rpow s (fun i => a i ^ p) hq
    have hnonneg : ∀ i ∈ s, 0 ≤ a i ^ p := by
      intro i hi
      exact Real.rpow_nonneg (ha i hi) p
    have hsum1 : (∑ i ∈ s, |a i ^ p|) = ∑ i ∈ s, a i ^ p := by
      apply Finset.sum_congr rfl
      intro i hi
      exact abs_of_nonneg (hnonneg i hi)
    have hsum2 : (∑ i ∈ s, |a i ^ p| ^ (1 / p)) =
        ∑ i ∈ s, (a i ^ p) ^ (1 / p) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_of_nonneg (hnonneg i hi)]
    rw [hsum1, hsum2] at hHolder
    have hroot : ∀ i ∈ s, (a i ^ p) ^ (1 / p) = a i := by
      intro i hi
      have h := Real.rpow_mul (ha i hi) p (1 / p)
      rw [mul_one_div_cancel hp0.ne', Real.rpow_one] at h
      exact h.symm
    have hsum3 : (∑ i ∈ s, (a i ^ p) ^ (1 / p)) = ∑ i ∈ s, a i := by
      exact Finset.sum_congr rfl (fun i hi => hroot i hi)
    rw [hsum3] at hHolder
    have hcardpow : ((s.card : ℝ) ^ (1 / p - 1)) ^ p = (s.card : ℝ) ^ (1 - p) := by
      have h := Real.rpow_mul (le_of_lt hcard) (1 / p - 1) p
      have hexp : (1 / p - 1) * p = 1 - p := by field_simp [hp0.ne']
      rw [← h, hexp]
    have hSnonneg : 0 ≤ ∑ i ∈ s, a i ^ p := Finset.sum_nonneg hnonneg
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hSnonneg (1 / p)) hHolder hp0.le
    have hlhs : ((∑ i ∈ s, a i ^ p) ^ (1 / p)) ^ p = ∑ i ∈ s, a i ^ p := by
      have h := Real.rpow_mul hSnonneg (1 / p) p
      rw [one_div_mul_cancel hp0.ne', Real.rpow_one] at h
      exact h.symm
    rw [hlhs] at hpow
    have hrhs : ((s.card : ℝ) ^ (1 / p - 1) * ∑ i ∈ s, a i) ^ p =
        (s.card : ℝ) ^ (1 - p) * (∑ i ∈ s, a i) ^ p := by
      rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg ha), hcardpow]
    rw [hrhs] at hpow
    exact hpow

private lemma lpMainLobeBound_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < lpMainLobeBound p :=
  SharpDirichletWeightedLp.lpMainLobeSharp_pos hp0 hp1

private lemma lpDirichletLower_nonneg {B : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ lpDirichletLower B p :=
  (SharpDirichletWeightedLp.lpDirichletLowerSharp_pos hp0 hp1).le

private lemma harmonic_cast_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
  simp [harmonic, Rat.cast_sum, Rat.cast_inv]

private lemma harmonic_eq_one_add_sum_Icc (M : ℕ) (hM : 1 ≤ M) :
    (harmonic M : ℝ) = 1 + ∑ k ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((k : ℝ) + 1) := by
  induction M, hM using Nat.le_induction with
  | base =>
      norm_num [harmonic]
  | succ m hm ih =>
      have hm1 : m + 1 - 1 = m := by omega
      have hstep : ∑ k ∈ Finset.Icc 1 (m + 1 - 1), (1 : ℝ) / ((k : ℝ) + 1) =
          ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k : ℝ) + 1) +
            (1 : ℝ) / ((m : ℝ) + 1) := by
        rw [hm1]
        have h := Finset.sum_Icc_succ_top (a := 1) (b := m - 1) (by omega)
          (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
        have hm_eq : m - 1 + 1 = m := Nat.succ_pred_eq_of_pos (by omega : 0 < m)
        simpa [hm_eq] using h
      rw [harmonic_succ (m : ℕ), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih, hstep]
      push_cast
      ring

private lemma harmonic_cast_ge_log_add_euler (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) + Real.eulerMascheroniConstant ≤ (harmonic n : ℝ) := by
  have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hn0 : n ≠ 0 := by omega
  unfold Real.eulerMascheroniSeq' at hlt
  simp only [hn0, ite_false] at hlt
  linarith

private def lpDirichletLowerLog (B : ℕ) (p : ℝ) : ℝ :=
  lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
    (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)

private lemma lpDirichletLowerLog_le_lpDirichletLower {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) (_hp1 : p < 1) :
    lpDirichletLowerLog B p ≤ lpDirichletLower B p :=
  SharpDirichletWeightedLp.lpDirichletLowerSharp_ge_log_eulerMascheroni hB hp0

private lemma lpMainLobeBound_ge_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ lpMainLobeBound p := by
  dsimp [lpMainLobeBound, SharpDirichletWeightedLp.lpMainLobeSharp]
  set A : ℝ := SharpDirichletWeightedLp.lpMainLobeSlope p with hAdef
  have hpi2 : Real.pi ^ 2 < 10 := by
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    nlinarith
  have hc_gt : (7 / 12 : ℝ) < 1 - Real.pi ^ 2 / 24 := by linarith
  have hcp_gt : (7 / 12 : ℝ) < (1 - Real.pi ^ 2 / 24) ^ p := by
    have hc1 : 1 - Real.pi ^ 2 / 24 < 1 := by
      have : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      linarith
    have h1 := Real.rpow_lt_rpow_of_exponent_gt (by linarith : (0 : ℝ) < 1 - Real.pi ^ 2 / 24)
      hc1 hp1
    rw [Real.rpow_one] at h1
    linarith
  have hA_lt : A < 5 / 3 := by
    rw [hAdef, SharpDirichletWeightedLp.lpMainLobeSlope]
    linarith
  have hA_pos : 0 < A := by
    rw [hAdef, SharpDirichletWeightedLp.lpMainLobeSlope]
    have hc1 : 1 - Real.pi ^ 2 / 24 < 1 := by
      have : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      linarith
    have hlt : (1 - Real.pi ^ 2 / 24) ^ p < 1 :=
      Real.rpow_lt_one (by linarith) hc1 hp0
    linarith
  have ha_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hp1
    rw [Real.rpow_one] at h
    exact h.le
  have ha_pos : 0 < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hpow : ∀ k : ℕ, (1 / 2 : ℝ) ^ (p + (k : ℝ)) = (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast]
  have hp1_le : (1 : ℝ) / p ≥ 1 := by
    rw [ge_iff_le, le_div_iff₀ hp0]; linarith
  have hp2_ge : (2 : ℝ) ≤ p + 2 := by linarith
  have h1 : (19 / 24 : ℝ) ≤ 1 / p - A * ((1 / 2 : ℝ) ^ (2 : ℕ) / (p + 2)) := by
    have hdiv : A * ((1 / 2 : ℝ) ^ (2 : ℕ) / (p + 2)) ≤ (5 / 3) * ((1 / 4 : ℝ) / 2) := by
      have hd : (1 / 2 : ℝ) ^ (2 : ℕ) / (p + 2) ≤ (1 / 4 : ℝ) / 2 := by
        rw [show (1 / 2 : ℝ) ^ (2 : ℕ) = 1 / 4 by norm_num]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2_ge
      nlinarith [hA_lt, hA_pos, hd]
    linarith
  have ht1 : (19 / 24 : ℝ) * (1 / 2 : ℝ) ^ p ≤
      (1 / 2 : ℝ) ^ p / p - A * ((1 / 2 : ℝ) ^ (p + 2) / (p + 2)) := by
    have h2 := hpow 2
    norm_num at h2
    rw [h2]
    have hmul := mul_le_mul_of_nonneg_right h1 ha_pos.le
    calc (19 / 24 : ℝ) * (1 / 2 : ℝ) ^ p
        ≤ (1 / p - A * ((1 / 2 : ℝ) ^ (2 : ℕ) / (p + 2))) * (1 / 2 : ℝ) ^ p := hmul
      _ = (1 / 2 : ℝ) ^ p / p - A * ((1 / 2 : ℝ) ^ p * (1 / 4) / (p + 2)) := by ring
  have hT1 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ (p + 1) / (p + 1) := by
    have h := hpow 1; norm_num at h; rw [h]
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < p + 1)]; nlinarith [ha_pos, hp1]
  have hT2 : (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ (p + 2) / (p + 2) := by
    have h := hpow 2; norm_num at h; rw [h]
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < p + 2)]; nlinarith [ha_pos, hp1]
  have hT3 : -(1 / 36 : ℝ) * (1 / 2 : ℝ) ^ p ≤
      (1 - A) * ((1 / 2 : ℝ) ^ (p + 3) / (p + 3)) := by
    have h := hpow 3; norm_num at h; rw [h]
    have hd : (1 / 2 : ℝ) ^ p * (1 / 8) / (p + 3) ≤ (1 / 2 : ℝ) ^ p * (1 / 8) / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ p * (1 / 8) / (p + 3) := by positivity
    nlinarith [hA_lt, hd, hpos]
  have hT4 : -(1 / 96 : ℝ) * (1 / 2 : ℝ) ^ p ≤
      (1 - A) * ((1 / 2 : ℝ) ^ (p + 4) / (p + 4)) := by
    have h := hpow 4; norm_num at h; rw [h]
    have hd : (1 / 2 : ℝ) ^ p * (1 / 16) / (p + 4) ≤ (1 / 2 : ℝ) ^ p * (1 / 16) / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ p * (1 / 16) / (p + 4) := by positivity
    nlinarith [hA_lt, hd, hpos]
  have hT5 : -(1 / 96 : ℝ) * (1 / 2 : ℝ) ^ p ≤
      -(A * ((1 / 2 : ℝ) ^ (p + 5) / (p + 5))) := by
    have h := hpow 5; norm_num at h; rw [h]
    have hd : (1 / 2 : ℝ) ^ p * (1 / 32) / (p + 5) ≤ (1 / 2 : ℝ) ^ p * (1 / 32) / 5 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ p * (1 / 32) / (p + 5) := by positivity
    nlinarith [hA_lt, hA_pos, hd, hpos]
  have hT6 : -(1 / 230 : ℝ) * (1 / 2 : ℝ) ^ p ≤
      -(A * ((1 / 2 : ℝ) ^ (p + 6) / (p + 6))) := by
    have h := hpow 6; norm_num at h; rw [h]
    have hd : (1 / 2 : ℝ) ^ p * (1 / 64) / (p + 6) ≤ (1 / 2 : ℝ) ^ p * (1 / 64) / 6 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ p * (1 / 64) / (p + 6) := by positivity
    nlinarith [hA_lt, hA_pos, hd, hpos]
  have hsum : (1 : ℝ) * (1 / 2 : ℝ) ^ p ≤
      ((1 / 2 : ℝ) ^ p / p - A * ((1 / 2 : ℝ) ^ (p + 2) / (p + 2))) +
        ((1 / 2 : ℝ) ^ (p + 1) / (p + 1) +
         (1 / 2 : ℝ) ^ (p + 2) / (p + 2) +
         (1 - A) * ((1 / 2 : ℝ) ^ (p + 3) / (p + 3)) +
         (1 - A) * ((1 / 2 : ℝ) ^ (p + 4) / (p + 4)) -
         A * ((1 / 2 : ℝ) ^ (p + 5) / (p + 5)) -
         A * ((1 / 2 : ℝ) ^ (p + 6) / (p + 6))) := by
    linarith [ht1, hT1, hT2, hT3, hT4, hT5, hT6, ha_pos]
  nlinarith [hsum, ha_ge]

private lemma lpDirichletLowerLog_pos {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : 0 < lpDirichletLowerLog B p :=
  SharpDirichletWeightedLp.lpDirichletLowerSharpLog_pos hB hp0 hp1

private lemma lpGaussianConst_pos {p : ℝ} (hp0 : 0 < p) : 0 < lpGaussianConst p := by
  unfold lpGaussianConst
  have hgamma : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hden : 0 < (p * Real.pi) ^ (p / 2) :=
    Real.rpow_pos_of_pos (mul_pos hp0 Real.pi_pos) (p / 2)
  exact div_pos hgamma hden

private lemma bounded_total_weight_algebra {D N : ℕ} {ε p W_max L LG : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max) (hLG : 0 < LG)
    (hMain : L ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p * LG ^ D)
    (hpos : 0 ≤ (L / LG) ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * LG)) ^ D) :
    (((L / LG) ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * LG)) ^ D) / W_max ^ p) ^
        (1 / (1 - p)) ≤ (N : ℝ) := by
  have hLGpow : 0 < LG ^ D := pow_pos hLG D
  have hWmaxpow : 0 < W_max ^ p := Real.rpow_pos_of_pos hWmax p
  have hJrewrite : (2 : ℝ) ^ (1 - p) / (p * LG) = ((2 : ℝ) ^ (1 - p) / p) / LG := by
    field_simp [hp0.ne', hLG.ne']
  have hMainDiv : (L ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D) / LG ^ D ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p := by
    rw [div_le_iff₀ hLGpow]
    calc L ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D
        ≤ (N : ℝ) ^ (1 - p) * W_max ^ p * LG ^ D := hMain
      _ = (N : ℝ) ^ (1 - p) * W_max ^ p * LG ^ D := rfl
  have hExprEq : (L / LG) ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * LG)) ^ D =
      (L ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D) / LG ^ D := by
    rw [hJrewrite, div_pow, div_pow]
    ring
  let X : ℝ := ((L / LG) ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * LG)) ^ D) / W_max ^ p
  have hXle : X ≤ (N : ℝ) ^ (1 - p) := by
    rw [div_le_iff₀ hWmaxpow]
    calc (L / LG) ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * LG)) ^ D
        = (L ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D) / LG ^ D := hExprEq
      _ ≤ (N : ℝ) ^ (1 - p) * W_max ^ p := hMainDiv
  have hXnonneg : 0 ≤ X := div_nonneg hpos hWmaxpow.le
  have hexp_pos : 0 ≤ 1 / (1 - p) := by positivity
  have hraise := Real.rpow_le_rpow hXnonneg hXle hexp_pos
  have hrhs : ((N : ℝ) ^ (1 - p)) ^ (1 / (1 - p)) = (N : ℝ) := by
    have hmul : (1 - p) * (1 / (1 - p)) = 1 := by field_simp [sub_ne_zero.mpr hp1.ne']
    rw [← Real.rpow_mul (Nat.cast_nonneg N) (1 - p) (1 / (1 - p)), hmul, Real.rpow_one]
  rw [hrhs] at hraise
  simpa [X] using hraise

/-! ## Periodic Gaussian weighted `L^p` bound -/

private lemma intervalIntegrable_abs_rpow_of_nonneg {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume 0 a := by
  have hpow : IntervalIntegrable (fun x : ℝ => x ^ s) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hs
  refine hpow.congr_uIoo ?_
  intro x hx
  have hxpos : 0 < x := by
    have h := hx.1
    rwa [min_eq_left ha] at h
  change x ^ s = |x| ^ s
  rw [abs_of_pos hxpos]

private lemma intervalIntegrable_abs_rpow_neg {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume (-a) 0 := by
  have h0a := intervalIntegrable_abs_rpow_of_nonneg (s := s) (a := a) hs ha
  have href : IntervalIntegrable (fun x : ℝ => |x| ^ s) volume 0 (-a) := by
    have h := (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => |x| ^ s)
      (a := 0) (b := a)).mp h0a
    simpa using h
  exact IntervalIntegrable.symm_iff.mp href

private lemma intervalIntegrable_abs_rpow_symm {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume (-a) a := by
  exact (intervalIntegrable_abs_rpow_neg hs ha).trans
    (intervalIntegrable_abs_rpow_of_nonneg hs ha)

private lemma integral_abs_rpow_Icc_symm (p a : ℝ) (hp : 0 < p) (ha : 0 ≤ a) :
    ∫ θ in Set.Icc (-a) a, |θ| ^ (p - 1) = 2 * a ^ p / p := by
  have hs : -1 < p - 1 := by linarith
  have hIntNeg : IntervalIntegrable (fun x : ℝ => |x| ^ (p - 1)) volume (-a) 0 :=
    intervalIntegrable_abs_rpow_neg hs ha
  have hIntPos : IntervalIntegrable (fun x : ℝ => |x| ^ (p - 1)) volume 0 a :=
    intervalIntegrable_abs_rpow_of_nonneg hs ha
  have hsymm : ∫ x in (-a)..0, |x| ^ (p - 1) = ∫ x in 0..a, |x| ^ (p - 1) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := a)
      (f := fun x : ℝ => |x| ^ (p - 1))
    simpa [abs_neg] using hcomp.symm
  have hsplit : ∫ x in (-a)..a, |x| ^ (p - 1) =
      (∫ x in (-a)..0, |x| ^ (p - 1)) + ∫ x in 0..a, |x| ^ (p - 1) := by
    exact (intervalIntegral.integral_add_adjacent_intervals hIntNeg hIntPos).symm
  have hinterval : ∫ x in (-a)..a, |x| ^ (p - 1) = 2 * ∫ x in 0..a, |x| ^ (p - 1) := by
    rw [hsplit, hsymm]
    ring
  have h0a_eq : ∫ x in 0..a, |x| ^ (p - 1) = ∫ x in 0..a, x ^ (p - 1) := by
    refine intervalIntegral.integral_congr_Ioo_of_le ha ?_
    intro x hx
    change |x| ^ (p - 1) = x ^ (p - 1)
    rw [abs_of_pos hx.1]
  have hrpow : ∫ x in 0..a, x ^ (p - 1) = a ^ p / p := by
    have h := integral_rpow (a := (0 : ℝ)) (b := a) (r := p - 1) (Or.inl hs)
    have hsub : p - 1 + 1 = p := by ring
    rw [hsub] at h
    have hzero : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
    rw [hzero] at h
    simpa [sub_eq_add_neg, div_eq_mul_inv] using h
  have hset : ∫ θ in Set.Icc (-a) a, |θ| ^ (p - 1) =
      ∫ x in (-a)..a, |x| ^ (p - 1) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le]
    linarith
  rw [hset, hinterval, h0a_eq, hrpow]
  ring

theorem integral_rpow_abs_sub_one_Icc (p : ℝ) (hp : 0 < p) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), |θ| ^ (p - 1) = (2 : ℝ) ^ (1 - p) / p := by
  have h := integral_abs_rpow_Icc_symm p (1 / 2) hp (by norm_num)
  rw [h]
  have hpow : (2 : ℝ) ^ (1 - p) = 2 * (1 / 2 : ℝ) ^ p := by
    have hhalf : (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (-p) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    rw [hhalf, show (1 : ℝ) - p = 1 + (-p) by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hpow]

private lemma integrable_abs_rpow_mul_exp_neg_mul_sq {s b : ℝ} (hb : 0 < b) (hs : -1 < s) :
    Integrable (fun t : ℝ => |t| ^ s * Real.exp (-b * t ^ 2)) := by
  let f : ℝ → ℝ := fun t => |t| ^ s * Real.exp (-b * t ^ 2)
  have hIoiG : IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-b * t ^ 2)) (Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_sq hb hs
  have hIoi : IntegrableOn f (Ioi 0) volume := by
    refine hIoiG.congr_fun ?_ measurableSet_Ioi
    intro t ht
    change t ^ s * Real.exp (-b * t ^ 2) = |t| ^ s * Real.exp (-b * t ^ 2)
    rw [abs_of_pos ht]
  have hIio : IntegrableOn f (Iio 0) volume := by
    have h := hIoi.comp_neg
    simpa [f, abs_neg] using h
  have hIic : IntegrableOn f (Iic 0) volume := by
    exact (integrableOn_Iic_iff_integrableOn_Iio (f := f) (b := 0) (by finiteness)).mpr hIio
  have hunion : IntegrableOn f (Iic 0 ∪ Ioi 0) volume := hIic.union hIoi
  have huniv : IntegrableOn f univ volume := by
    simpa [Set.Iic_union_Ioi] using hunion
  exact MeasureTheory.integrableOn_univ.mp huniv

private lemma integral_abs_rpow_mul_exp_neg_mul_sq {s b : ℝ} (hb : 0 < b) (hs : -1 < s) :
    ∫ t : ℝ, |t| ^ s * Real.exp (-b * t ^ 2) =
      2 * ∫ t in Ioi 0, t ^ s * Real.exp (-b * t ^ 2) := by
  let f : ℝ → ℝ := fun t => |t| ^ s * Real.exp (-b * t ^ 2)
  have hfull : Integrable f := integrable_abs_rpow_mul_exp_neg_mul_sq hb hs
  have hIoiF : IntegrableOn f (Ioi 0) volume := hfull.integrableOn.mono_set (subset_univ _)
  have hIicF : IntegrableOn f (Iic 0) volume := hfull.integrableOn.mono_set (subset_univ _)
  have hIic_eq : ∫ x in Iic 0, f x = ∫ x in Ioi 0, f x := by
    have h := integral_comp_neg_Iic (c := 0) (f := f)
    simpa [f, abs_neg] using h
  have hIoi_eq : ∫ x in Ioi 0, f x = ∫ x in Ioi 0, x ^ s * Real.exp (-b * x ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    change |x| ^ s * Real.exp (-b * x ^ 2) = x ^ s * Real.exp (-b * x ^ 2)
    rw [abs_of_pos hx]
  have hsplit := intervalIntegral.integral_Iic_add_Ioi hIicF hIoiF
  have hsum : (∫ x in Iic 0, f x) + (∫ x in Ioi 0, f x) = ∫ t : ℝ, f t := by
    simpa using hsplit
  calc
    ∫ t : ℝ, |t| ^ s * Real.exp (-b * t ^ 2)
        = ∫ t : ℝ, f t := rfl
    _ = (∫ x in Iic 0, f x) + (∫ x in Ioi 0, f x) := hsum.symm
    _ = (∫ x in Ioi 0, f x) + (∫ x in Ioi 0, f x) := by rw [hIic_eq]
    _ = 2 * ∫ x in Ioi 0, f x := by rw [two_mul]
    _ = 2 * ∫ x in Ioi 0, x ^ s * Real.exp (-b * x ^ 2) := by rw [hIoi_eq]

private lemma gaussian_rpow_integrand_eq {y p t : ℝ} (hy : 0 < y) :
    (y ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t ^ 2 / y)) ^ p * |t| ^ (p - 1)
      = y ^ (-(p / 2)) * (|t| ^ (p - 1) * Real.exp (-(p * Real.pi / y) * t ^ 2)) := by
  have hA : 0 ≤ y ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hy.le _
  have hB : 0 ≤ Real.exp (-Real.pi * t ^ 2 / y) := (Real.exp_pos _).le
  rw [Real.mul_rpow hA hB]
  have h1 : (y ^ (-(1 / 2 : ℝ))) ^ p = y ^ (-(p / 2)) := by
    rw [← Real.rpow_mul hy.le]
    congr 1
    ring
  have h2 : (Real.exp (-Real.pi * t ^ 2 / y)) ^ p =
      Real.exp (-(p * Real.pi / y) * t ^ 2) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hy.ne']
  rw [h1, h2]
  ring

private lemma integral_gaussian_aux {y p : ℝ} (hy : 0 < y) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ t : ℝ, (y ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t ^ 2 / y)) ^ p * |t| ^ (p - 1)
      = y ^ (-(p / 2)) * ((p * Real.pi / y) ^ (-(p / 2)) * Real.Gamma (p / 2)) := by
  have _hp1 : p < 1 := hp1
  let b : ℝ := p * Real.pi / y
  have hb : 0 < b := by
    unfold b
    positivity
  have hs : -1 < p - 1 := by linarith [hp0, hp1]
  have hinner : ∫ t : ℝ, |t| ^ (p - 1) * Real.exp (-b * t ^ 2) =
      b ^ (-(p / 2)) * Real.Gamma (p / 2) := by
    rw [integral_abs_rpow_mul_exp_neg_mul_sq hb hs]
    have hIoi : ∫ t in Ioi 0, t ^ (p - 1) * Real.exp (-b * t ^ 2) =
        b ^ (-(p / 2)) * (1 / 2) * Real.Gamma (p / 2) := by
      have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p - 1) (b := b)
        (by norm_num) hs hb
      have hpe : p - 1 + 1 = p := by ring
      have hneg : -p / 2 = -(p / 2) := by ring
      simpa [Real.rpow_natCast, hpe, hneg] using h
    rw [hIoi]
    ring
  calc
    ∫ t : ℝ, (y ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t ^ 2 / y)) ^ p * |t| ^ (p - 1)
        = ∫ t : ℝ, y ^ (-(p / 2)) * (|t| ^ (p - 1) * Real.exp (-b * t ^ 2)) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with t
            exact gaussian_rpow_integrand_eq hy
    _ = y ^ (-(p / 2)) * ∫ t : ℝ, |t| ^ (p - 1) * Real.exp (-b * t ^ 2) := by
            rw [MeasureTheory.integral_const_mul]
    _ = y ^ (-(p / 2)) * (b ^ (-(p / 2)) * Real.Gamma (p / 2)) := by rw [hinner]

theorem integral_gaussian_rpow_abs_sub_one {y p : ℝ} (hy : 0 < y) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ t : ℝ, (y ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t ^ 2 / y)) ^ p * |t| ^ (p - 1) =
      Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := by
  have h := integral_gaussian_aux hy hp0 hp1
  rw [h]
  let b : ℝ := p * Real.pi / y
  have hc : 0 ≤ p * Real.pi := (mul_pos hp0 Real.pi_pos).le
  have hcombine : y ^ (-(p / 2)) * b ^ (-(p / 2)) = ((p * Real.pi) ^ (p / 2))⁻¹ := by
    have hdiv : 0 ≤ p * Real.pi / y := div_nonneg hc hy.le
    rw [show b = p * Real.pi / y from rfl]
    rw [← Real.mul_rpow hy.le hdiv]
    have hcancel : y * (p * Real.pi / y) = p * Real.pi := by
      field_simp [hy.ne']
    rw [hcancel, Real.rpow_neg hc]
  calc
    y ^ (-(p / 2)) * (b ^ (-(p / 2)) * Real.Gamma (p / 2))
        = (y ^ (-(p / 2)) * b ^ (-(p / 2))) * Real.Gamma (p / 2) := by ring
    _ = ((p * Real.pi) ^ (p / 2))⁻¹ * Real.Gamma (p / 2) := by rw [hcombine]
    _ = Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := by ring

private lemma five_four_mul_exp_le :
    (5 / 4 : ℝ) * Real.exp (4 * Real.pi / 25) ≤ 21 / 10 := by
  set x : ℝ := 4 * Real.pi / 25 with hxdef
  have hx0 : 0 ≤ x := by
    rw [hxdef]
    positivity
  have hx1 : x ≤ 1 := by
    rw [hxdef]
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hxle : x ≤ 63 / 125 := by
    rw [hxdef]
    nlinarith [Real.pi_lt_d2]
  have hExp := Real.exp_bound' hx0 hx1 (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) +
      x ^ 3 * ((3 : ℝ) + 1) / ((Nat.factorial 3 : ℕ) * (3 : ℝ)) ≤ 42 / 25 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    have hx2 : x ^ 2 ≤ (63 / 125 : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ hx0 hxle 2
    have hx3 : x ^ 3 ≤ (63 / 125 : ℝ) ^ 3 := by
      exact pow_le_pow_left₀ hx0 hxle 3
    nlinarith [hx0, hxle, hx2, hx3, sq_nonneg x, pow_nonneg hx0 2]
  have hExpUpper : Real.exp x ≤ 42 / 25 := by
    linarith
  nlinarith [hExpUpper]

private lemma two_rpow_le_scaled (p : ℝ) (hp0 : 0 < p) :
    (2 : ℝ) ^ (1 - p) / p ≤
      (21 / 10 : ℝ) ^ p * (Real.exp (-(4 * Real.pi * p / 25)) * (2 * (2 / 5 : ℝ) ^ p / p)) := by
  set E : ℝ := Real.exp (4 * Real.pi / 25) with hEdef
  set Einv : ℝ := Real.exp (-(4 * Real.pi / 25)) with hEinvdef
  have hEpos : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  have hfive := five_four_mul_exp_le
  change (5 / 4 : ℝ) * E ≤ 21 / 10 at hfive
  have hE_le : E ≤ 42 / 25 := by nlinarith
  have hbase : (1 / 2 : ℝ) ≤ (21 / 10 : ℝ) * (2 / 5 : ℝ) * Einv := by
    rw [hEinvdef, Real.exp_neg]
    field_simp [hEpos.ne']
    nlinarith [hE_le]
  have hraise := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hbase hp0.le
  have hA : 0 ≤ (21 / 10 : ℝ) := by norm_num
  have hB : 0 ≤ (2 / 5 : ℝ) := by norm_num
  have hEinv : 0 ≤ Einv := by rw [hEinvdef]; exact (Real.exp_pos _).le
  have hrhs :
      ((21 / 10 : ℝ) * (2 / 5 : ℝ) * Einv) ^ p =
        (21 / 10 : ℝ) ^ p * ((2 / 5 : ℝ) ^ p * Einv ^ p) := by
    rw [show ((21 / 10 : ℝ) * (2 / 5 : ℝ) * Einv) =
        (21 / 10 : ℝ) * ((2 / 5 : ℝ) * Einv) by ring]
    rw [Real.mul_rpow hA (mul_nonneg hB hEinv), Real.mul_rpow hB hEinv]
  rw [hrhs] at hraise
  have hle : 2 * (1 / 2 : ℝ) ^ p ≤
      2 * ((21 / 10 : ℝ) ^ p * ((2 / 5 : ℝ) ^ p * Einv ^ p)) := by
    nlinarith [hraise]
  have hEinv_pow : Einv ^ p = Real.exp (-(4 * Real.pi * p / 25)) := by
    rw [hEinvdef, ← Real.exp_mul]
    congr 1
    ring
  rw [hEinv_pow] at hle
  have h2pow : (2 : ℝ) ^ (1 - p) = 2 * (1 / 2 : ℝ) ^ p := by
    have hhalf : (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (-p) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    rw [hhalf, show (1 : ℝ) - p = 1 + (-p) by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h2pow]
  have hdiv := div_le_div_of_nonneg_right hle hp0.le
  calc
    (2 * (1 / 2 : ℝ) ^ p) / p
        ≤ (2 * ((21 / 10 : ℝ) ^ p * ((2 / 5 : ℝ) ^ p *
            Real.exp (-(4 * Real.pi * p / 25))))) / p := hdiv
    _ = (21 / 10 : ℝ) ^ p *
        (Real.exp (-(4 * Real.pi * p / 25)) * (2 * (2 / 5 : ℝ) ^ p / p)) := by ring

private lemma gaussian_y_one_integrand_eq (p t : ℝ) :
    Real.exp (-(p * Real.pi) * t ^ 2) * |t| ^ (p - 1)
      = (1 ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t ^ 2 / 1)) ^ p * |t| ^ (p - 1) := by
  rw [Real.one_rpow, one_mul, div_one]
  rw [← Real.exp_mul]
  congr 1
  ring_nf

theorem two_rpow_one_sub_div_le_gamma_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 : ℝ) ^ (1 - p) / p ≤
      (21 / 10 : ℝ) ^ p * (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) := by
  let F : ℝ → ℝ := fun t => Real.exp (-(p * Real.pi) * t ^ 2) * |t| ^ (p - 1)
  let C : ℝ := Real.exp (-(4 * Real.pi * p / 25))
  have hs : -1 < p - 1 := by linarith
  have hb : 0 < p * Real.pi := mul_pos hp0 Real.pi_pos
  have hfull : ∫ t : ℝ, F t = Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := by
    have h2 := integral_gaussian_rpow_abs_sub_one (y := 1) (p := p) zero_lt_one hp0 hp1
    calc
      ∫ t : ℝ, F t
          = ∫ t : ℝ,
              (1 ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t ^ 2 / 1)) ^ p *
                |t| ^ (p - 1) := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with t
              exact gaussian_y_one_integrand_eq p t
      _ = Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := h2
  have hIntegrableF : Integrable F := by
    have h := integrable_abs_rpow_mul_exp_neg_mul_sq (s := p - 1) (b := p * Real.pi) hb hs
    simpa [F, mul_comm] using h
  have hCont : Continuous (fun t : ℝ => Real.exp (-(p * Real.pi) * t ^ 2)) := by
    continuity
  have hIntAbs : IntervalIntegrable (fun t : ℝ => |t| ^ (p - 1)) volume
      (-(2 / 5 : ℝ)) (2 / 5) :=
    intervalIntegrable_abs_rpow_symm hs (by norm_num)
  have hIntC : IntervalIntegrable (fun t : ℝ => C * |t| ^ (p - 1)) volume
      (-(2 / 5 : ℝ)) (2 / 5) :=
    hIntAbs.const_mul C
  have hIntF : IntervalIntegrable F volume (-(2 / 5 : ℝ)) (2 / 5) := by
    have h := hIntAbs.continuousOn_mul (g := fun t : ℝ => Real.exp (-(p * Real.pi) * t ^ 2))
      hCont.continuousOn
    simpa [F] using h
  have hMono : ∫ t in (-(2 / 5 : ℝ))..(2 / 5), C * |t| ^ (p - 1) ≤
      ∫ t in (-(2 / 5 : ℝ))..(2 / 5), F t := by
    refine intervalIntegral.integral_mono_on (by norm_num) hIntC hIntF ?_
    intro t ht
    have ht_abs : |t| ≤ (2 / 5 : ℝ) := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have ht2 : t ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
      have hsq : |t| ^ 2 ≤ (2 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
      simpa [sq_abs] using hsq
    have ht2' : t ^ 2 ≤ 4 / 25 := by
      have hsq : (2 / 5 : ℝ) ^ 2 = 4 / 25 := by norm_num
      linarith
    have hprod0 : (p * Real.pi) * t ^ 2 ≤ (p * Real.pi) * (4 / 25) :=
      mul_le_mul_of_nonneg_left ht2' hb.le
    have hprod : p * Real.pi * t ^ 2 ≤ 4 * Real.pi * p / 25 := by
      nlinarith [hprod0]
    have hexp : C ≤ Real.exp (-(p * Real.pi) * t ^ 2) := by
      change Real.exp (-(4 * Real.pi * p / 25)) ≤
        Real.exp (-(p * Real.pi) * t ^ 2)
      apply Real.exp_le_exp_of_le
      linarith
    exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (abs_nonneg t) (p - 1))
  have hconvC : ∫ t in Set.Icc (-(2 / 5 : ℝ)) (2 / 5), C * |t| ^ (p - 1) =
      ∫ t in (-(2 / 5 : ℝ))..(2 / 5), C * |t| ^ (p - 1) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num)]
  have hconvF : ∫ t in Set.Icc (-(2 / 5 : ℝ)) (2 / 5), F t =
      ∫ t in (-(2 / 5 : ℝ))..(2 / 5), F t := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num)]
  have hIccMono : ∫ t in Set.Icc (-(2 / 5 : ℝ)) (2 / 5), C * |t| ^ (p - 1) ≤
      ∫ t in Set.Icc (-(2 / 5 : ℝ)) (2 / 5), F t := by
    calc
      ∫ t in Set.Icc (-(2 / 5 : ℝ)) (2 / 5), C * |t| ^ (p - 1)
          = ∫ t in (-(2 / 5 : ℝ))..(2 / 5), C * |t| ^ (p - 1) := hconvC
      _ ≤ ∫ t in (-(2 / 5 : ℝ))..(2 / 5), F t := hMono
      _ = ∫ t in Set.Icc (-(2 / 5 : ℝ)) (2 / 5), F t := hconvF.symm
  have hCint : ∫ t in Set.Icc (-(2 / 5 : ℝ)) (2 / 5), C * |t| ^ (p - 1) =
      C * (2 * (2 / 5 : ℝ) ^ p / p) := by
    rw [MeasureTheory.integral_const_mul,
      integral_abs_rpow_Icc_symm p (2 / 5) hp0 (by norm_num)]
  have hIccLower : C * (2 * (2 / 5 : ℝ) ^ p / p) ≤
      ∫ t in Set.Icc (-(2 / 5 : ℝ)) (2 / 5), F t := by
    rwa [hCint] at hIccMono
  have hIccLeFull : ∫ t in Set.Icc (-(2 / 5 : ℝ)) (2 / 5), F t ≤ ∫ t : ℝ, F t := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.univ : Set ℝ)] F := by
      filter_upwards with t
      simp only [F]
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg t) (p - 1))
    have hsub : Set.Icc (-(2 / 5 : ℝ)) (2 / 5) ≤ᵐ[volume] (Set.univ : Set ℝ) := by
      filter_upwards with x hx using Set.mem_univ x
    have hmono := MeasureTheory.setIntegral_mono_set (μ := volume) (f := F)
      (s := Set.Icc (-(2 / 5 : ℝ)) (2 / 5)) (t := (Set.univ : Set ℝ))
      hIntegrableF.integrableOn hnonneg hsub
    simpa using hmono
  have htotalLower : C * (2 * (2 / 5 : ℝ) ^ p / p) ≤
      Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) := by
    have h := le_trans hIccLower hIccLeFull
    rwa [hfull] at h
  have hA_nonneg : 0 ≤ (21 / 10 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  have hmul := mul_le_mul_of_nonneg_left htotalLower hA_nonneg
  exact le_trans (two_rpow_le_scaled p hp0) hmul

private lemma periodicGaussian1D_nonneg {y ξ θ : ℝ} (_hy : 0 < y) :
    0 ≤ periodicGaussian1D y ξ θ := by
  unfold periodicGaussian1D
  exact tsum_nonneg fun m =>
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg y)) (Real.exp_pos _).le

private lemma summable_shifted_gaussian {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun n : ℤ => Real.exp (-a * ((n : ℝ) - c) ^ 2)) := by
  let b : ℝ := a / 2
  have hb : 0 < b := by dsimp [b]; linarith
  let r : ℝ := Real.exp (-b)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_lt_one hr0 hr1
  let C : ℝ := Real.exp (a * c ^ 2)
  have hgeomC : Summable (fun k : ℕ => C * r ^ k) := hgeom.mul_left C
  have hgeomC' : Summable (fun k : ℕ => C * r ^ (k + 1)) := by
    have h := hgeom.mul_left (C * r)
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
  have hrpow : ∀ k : ℕ, r ^ k = Real.exp ((k : ℝ) * (-b)) := by
    intro k
    dsimp [r]
    rw [← Real.exp_nat_mul]
  have hreal_bound : ∀ x : ℝ, -a * (x - c) ^ 2 ≤ a * c ^ 2 - b * x ^ 2 := by
    intro x
    have hnonneg : 0 ≤ (x - 2 * c) ^ 2 := sq_nonneg _
    have hquad : x ^ 2 / 2 - c ^ 2 ≤ (x - c) ^ 2 := by nlinarith
    have hmul : a * (x ^ 2 / 2 - c ^ 2) ≤ a * (x - c) ^ 2 :=
      mul_le_mul_of_nonneg_left hquad ha.le
    dsimp [b]
    nlinarith
  have hle_sq : ∀ k : ℕ, (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        exact_mod_cast this
      nlinarith
  have hbound_nat : ∀ k : ℕ,
      Real.exp (-a * (((k : ℕ) : ℝ) - c) ^ 2) ≤ C * r ^ k := by
    intro k
    have h1 := hreal_bound (k : ℝ)
    have h2 : a * c ^ 2 - b * (k : ℝ) ^ 2 ≤ a * c ^ 2 - b * (k : ℝ) := by
      nlinarith [hle_sq k, hb]
    have harg : -a * (((k : ℕ) : ℝ) - c) ^ 2 ≤ a * c ^ 2 + (k : ℝ) * (-b) := by
      have := le_trans h1 h2
      linarith
    calc Real.exp (-a * (((k : ℕ) : ℝ) - c) ^ 2)
        ≤ Real.exp (a * c ^ 2 + (k : ℝ) * (-b)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (a * c ^ 2) * Real.exp ((k : ℝ) * (-b)) := Real.exp_add _ _
      _ = C * r ^ k := by dsimp [C]; rw [← hrpow k]
  have hbound_neg : ∀ k : ℕ,
      Real.exp (-a * (((-(k + 1) : ℤ) : ℝ) - c) ^ 2) ≤ C * r ^ (k + 1) := by
    intro k
    have hx : (((-(k + 1) : ℤ) : ℝ)) = -(((k + 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hx]
    set j : ℕ := k + 1
    have h1 := hreal_bound (-(j : ℝ))
    have hsqj : ((-(j : ℝ)) ^ 2) = (j : ℝ) ^ 2 := by ring
    rw [hsqj] at h1
    have h2 : a * c ^ 2 - b * (j : ℝ) ^ 2 ≤ a * c ^ 2 - b * (j : ℝ) := by
      nlinarith [hle_sq j, hb]
    have harg : -a * (-(j : ℝ) - c) ^ 2 ≤ a * c ^ 2 + (j : ℝ) * (-b) := by
      have := le_trans h1 h2
      linarith
    calc Real.exp (-a * (-(j : ℝ) - c) ^ 2)
        ≤ Real.exp (a * c ^ 2 + (j : ℝ) * (-b)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (a * c ^ 2) * Real.exp ((j : ℝ) * (-b)) := Real.exp_add _ _
      _ = C * r ^ j := by dsimp [C]; rw [← hrpow j]
  apply Summable.of_nat_of_neg_add_one
  · exact Summable.of_norm_bounded hgeomC (fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hbound_nat k)
  · exact Summable.of_norm_bounded hgeomC' (fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hbound_neg k)

private lemma inv_cpow_half_of_pos {a : ℝ} (ha : 0 < a) :
    1 / (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ)⁻¹ := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, ← Complex.ofReal_cpow ha.le, ← Real.sqrt_eq_rpow, one_div]

private lemma norm_exp_add_I_mul (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) + Complex.I * (b : ℂ))‖ = Real.exp a := by
  rw [Complex.norm_exp]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

private lemma periodicGaussian1D_le_theta_sum {y : ℝ} (hy : 0 < y) (t : ℝ) :
    periodicGaussian1D y 0 t ≤ ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := by
  let b : ℂ := -((t : ℂ) * Complex.I)
  have htheta := Complex.tsum_exp_neg_quadratic (a := (y : ℂ)) (by simpa using hy) b
  have hIb : Complex.I * b = (t : ℂ) := by
    have h1 : Complex.I * (-((t : ℂ) * Complex.I)) = -((t : ℂ) * (Complex.I * Complex.I)) := by
      ring
    dsimp [b]
    rw [h1, Complex.I_mul_I]
    ring
  have hterm : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2)
        = (Real.exp (-Real.pi * (t + (n : ℝ)) ^ 2 / y) : ℂ) := by
    intro n
    rw [hIb]
    have harg : -(Real.pi : ℂ) / (y : ℂ) * ((n : ℂ) + (t : ℂ)) ^ 2
        = ((-Real.pi * (t + (n : ℝ)) ^ 2 / y : ℝ) : ℂ) := by
      push_cast
      field_simp [hy.ne']
      ring
    rw [harg]
    exact (Complex.ofReal_exp (-Real.pi * (t + (n : ℝ)) ^ 2 / y)).symm
  have hRHS : 1 / (y : ℂ) ^ (1 / 2 : ℂ) *
      ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2)
      = (periodicGaussian1D y 0 t : ℂ) := by
    rw [inv_cpow_half_of_pos hy, tsum_congr hterm, ← Complex.ofReal_tsum]
    have hmulcast :
        (Real.sqrt y : ℂ)⁻¹ *
            (↑(∑' n : ℤ, Real.exp (-Real.pi * (t + (n : ℝ)) ^ 2 / y)) : ℂ)
          = ((Real.sqrt y)⁻¹ *
              (∑' n : ℤ, Real.exp (-Real.pi * (t + (n : ℝ)) ^ 2 / y)) : ℝ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv]
    rw [hmulcast]
    have hper : (Real.sqrt y)⁻¹ *
        (∑' n : ℤ, Real.exp (-Real.pi * (t + (n : ℝ)) ^ 2 / y))
        = periodicGaussian1D y 0 t := by
      unfold periodicGaussian1D
      rw [tsum_mul_left]
      exact congrArg (fun z => (Real.sqrt y)⁻¹ * z) (tsum_congr fun n => by
        congr 1
        have h0 : t - 0 + (n : ℝ) = t + (n : ℝ) := by ring
        rw [h0])
    rw [hper]
  have hcast : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * b * (n : ℂ))) = (periodicGaussian1D y 0 t : ℂ) := by
    exact htheta.trans hRHS
  have hnorm_term : ∀ n : ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * b * (n : ℂ))‖ =
      Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := by
    intro n
    have hexp : -(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * b * (n : ℂ)
        = ((-Real.pi * y * (n : ℝ) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((-2 * Real.pi * t * (n : ℝ) : ℝ) : ℂ) := by
      dsimp [b]
      push_cast
      ring
    rw [hexp, norm_exp_add_I_mul]
  have hsumm_norm : Summable (fun n : ℤ => ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * b * (n : ℂ))‖) := by
    refine (summable_shifted_gaussian (mul_pos Real.pi_pos hy) 0).congr ?_
    intro n
    rw [hnorm_term n]
    congr 1
    ring
  calc
    periodicGaussian1D y 0 t
        = ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * b * (n : ℂ))‖ := by
            rw [hcast, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (periodicGaussian1D_nonneg hy)]
    _ ≤ ∑' n : ℤ, ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * b * (n : ℂ))‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
    _ = ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) := by
          apply tsum_congr
          intro n
          exact hnorm_term n

private lemma exp_neg_four_le_one_div_43 :
    Real.exp (-4 : ℝ) ≤ (1 / 43 : ℝ) := by
  have h4 : Real.exp (-4 : ℝ) = Real.exp (-1) ^ 4 := by
    have h := Real.exp_nat_mul (-1 : ℝ) 4
    norm_num at h
    exact h
  have hbase : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
  have hpow : Real.exp (-1) ^ 4 < (0.3678794412 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hbase (Real.exp_pos (-1)).le (by norm_num : (4 : ℕ) ≠ 0)
  have hnum : (0.3678794412 : ℝ) ^ 4 < (1 / 43 : ℝ) := by norm_num
  linarith

private lemma theta_sum_le_22_21 {y : ℝ} (hy : (4 / 3 : ℝ) ≤ y) :
    (∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) ≤ (22 / 21 : ℝ) := by
  let f : ℤ → ℝ := fun n => Real.exp (-Real.pi * y * (n : ℝ) ^ 2)
  let r : ℝ := Real.exp (-4)
  have hy0 : 0 ≤ y := by linarith
  have hpiy : (4 : ℝ) ≤ Real.pi * y := by
    have h3y : (4 : ℝ) ≤ 3 * y := by nlinarith
    have h3pi : 3 * y ≤ Real.pi * y :=
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le hy0
    linarith
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hgeom : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_lt_one hr0 hr1
  have hgeom_shift : Summable (fun k : ℕ => r ^ (k + 1)) := by
    have h := hgeom.mul_left r
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
  have hterm_pos : ∀ k : ℕ, f ((k : ℤ) + 1) ≤ r ^ (k + 1) := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
    have hm1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hle_sq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hexp_le : -Real.pi * y * ((((k : ℤ) + 1 : ℤ) : ℝ) ^ 2) ≤
        -4 * ((k : ℝ) + 1) := by
      have hcast : ((((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1) := by push_cast; ring
      rw [hcast]
      have hsq0 : 0 ≤ ((k : ℝ) + 1) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hpiy hsq0, hle_sq,
        mul_le_mul_of_nonneg_left hle_sq (show 0 ≤ Real.pi * y by linarith)]
    have hcalc : f ((k : ℤ) + 1) ≤ Real.exp (-4 * ((k : ℝ) + 1)) := by
      dsimp [f]
      exact Real.exp_le_exp.mpr hexp_le
    have hpow : Real.exp (-4 * ((k : ℝ) + 1)) = r ^ (k + 1) := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    exact hcalc.trans_eq hpow
  have hterm_neg : ∀ k : ℕ, f (-((k : ℤ) + 1)) ≤ r ^ (k + 1) := by
    intro k
    have hsame : f (-((k : ℤ) + 1)) = f ((k : ℤ) + 1) := by
      dsimp [f]
      congr 1
      push_cast
      ring
    rw [hsame]
    exact hterm_pos k
  have hpos_summ : Summable (fun k : ℕ => f ((k : ℤ) + 1)) :=
    Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) hterm_pos hgeom_shift
  have hneg_summ : Summable (fun k : ℕ => f (-((k : ℤ) + 1))) :=
    Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) hterm_neg hgeom_shift
  have hsplit : (∑' n : ℤ, f n) =
      (∑' k : ℕ, f ((k : ℤ) + 1)) + f 0 +
        (∑' k : ℕ, f (-((k : ℤ) + 1))) :=
    tsum_of_add_one_of_neg_add_one hpos_summ hneg_summ
  have hA_eq_B : (∑' k : ℕ, f (-((k : ℤ) + 1))) =
      (∑' k : ℕ, f ((k : ℤ) + 1)) := by
    apply tsum_congr
    intro k
    dsimp [f]
    congr 1
    push_cast
    ring
  have hA_le : (∑' k : ℕ, f ((k : ℤ) + 1)) ≤ ∑' k : ℕ, r ^ (k + 1) :=
    Summable.tsum_le_tsum hterm_pos hpos_summ hgeom_shift
  have hgeom_sum : (∑' k : ℕ, r ^ (k + 1)) = r * (∑' k : ℕ, r ^ k) := by
    calc
      (∑' k : ℕ, r ^ (k + 1)) = ∑' k : ℕ, r * r ^ k := by
        apply tsum_congr
        intro k
        rw [pow_succ']
      _ = r * (∑' k : ℕ, r ^ k) := tsum_mul_left
  have hgeom_eval : (∑' k : ℕ, r ^ k) = (1 - r)⁻¹ :=
    tsum_geometric_of_lt_one hr0 hr1
  have hr_le : r ≤ (1 / 43 : ℝ) := by
    dsimp [r]
    exact exp_neg_four_le_one_div_43
  have hden : 0 < 1 - r := by linarith
  have hfrac : r / (1 - r) ≤ (1 / 42 : ℝ) := by
    rw [div_le_iff₀ hden]
    nlinarith
  have hf0 : f 0 = 1 := by
    dsimp [f]
    simp
  calc
    (∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
        = (∑' n : ℤ, f n) := rfl
    _ = (∑' k : ℕ, f ((k : ℤ) + 1)) + f 0 +
          (∑' k : ℕ, f (-((k : ℤ) + 1))) := hsplit
    _ = 1 + 2 * (∑' k : ℕ, f ((k : ℤ) + 1)) := by
          rw [hA_eq_B, hf0]
          ring
    _ ≤ 1 + 2 * (∑' k : ℕ, r ^ (k + 1)) := by linarith
    _ = 1 + 2 * (r * (1 - r)⁻¹) := by
          rw [hgeom_sum, hgeom_eval]
    _ = 1 + 2 * (r / (1 - r)) := by rw [div_eq_mul_inv]
    _ ≤ 1 + 2 * (1 / 42 : ℝ) := by linarith
    _ = 22 / 21 := by norm_num

private lemma exp_neg_nine_four_le_one_div_nine :
    Real.exp (-(9 / 4 : ℝ)) ≤ (1 / 9 : ℝ) := by
  have hsum : (9 : ℝ) ≤
      ∑ i ∈ Finset.range 6, (9 / 4 : ℝ) ^ i / ((i.factorial : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hexp : (9 : ℝ) ≤ Real.exp (9 / 4 : ℝ) :=
    le_trans hsum (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) 6)
  rw [Real.exp_neg]
  simpa [one_div] using
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 9)).mpr hexp

private lemma relative_sum_le_of_nonneg {y s : ℝ} (hy0 : 0 < y) (hy1 : y < 4 / 3)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (∑' m : ℤ, Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y)) ≤
      (11 / 5 : ℝ) := by
  let F : ℤ → ℝ := fun m => Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y)
  let R : ℝ := Real.exp (-Real.pi / y)
  have hpi_div_ge : (9 / 4 : ℝ) ≤ Real.pi / y := by
    rw [le_div_iff₀ hy0]
    nlinarith [Real.pi_gt_three, hy1]
  have hpi_y_pos : 0 < Real.pi / y := div_pos Real.pi_pos hy0
  have hneg_div : -Real.pi / y = -(Real.pi / y) := by rw [neg_div]
  have hR0 : 0 ≤ R := (Real.exp_pos _).le
  have hR1 : R < 1 := by
    dsimp [R]
    rw [hneg_div, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith [hpi_div_ge])
  have hR_le : R ≤ (1 / 9 : ℝ) := by
    calc R = Real.exp (-(Real.pi / y)) := by dsimp [R]; rw [hneg_div]
      _ ≤ Real.exp (-(9 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (1 / 9 : ℝ) := exp_neg_nine_four_le_one_div_nine
  have hgeomR : Summable (fun n : ℕ => R ^ n) :=
    summable_geometric_of_lt_one hR0 hR1
  have hgeomR_shift : Summable (fun n : ℕ => R ^ (n + 1)) := by
    have h := hgeomR.mul_left R
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
  have hR1' : R ^ 2 < 1 := by nlinarith [hR0, hR1]
  have hgeomR2 : Summable (fun n : ℕ => (R ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg R) hR1'
  have hterm_pos : ∀ n : ℕ, F ((n : ℤ) + 1) ≤ R ^ (n + 1) := by
    intro n
    set m : ℝ := (n : ℝ) + 1 with hm
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
    have hm1 : (1 : ℝ) ≤ m := by dsimp [m]; linarith
    have hm_ge : m ≤ (s + m) ^ 2 - s ^ 2 := by
      have hsquare : (s + m) ^ 2 - s ^ 2 = m ^ 2 + 2 * s * m := by ring
      rw [hsquare]
      nlinarith [sq_nonneg (m - 1)]
    have hstep : (Real.pi / y) * m ≤
        (Real.pi / y) * ((s + m) ^ 2 - s ^ 2) :=
      mul_le_mul_of_nonneg_left hm_ge (div_pos Real.pi_pos hy0).le
    have hcast : ((((n : ℤ) + 1 : ℤ) : ℝ) = m) := by dsimp [m]; push_cast; ring
    have hexp : -Real.pi * ((s + (((n : ℤ) + 1 : ℤ) : ℝ)) ^ 2 - s ^ 2) / y ≤
        -Real.pi * m / y := by
      rw [hcast]
      have hrew1 : -Real.pi * ((s + m) ^ 2 - s ^ 2) / y =
          -(Real.pi / y) * ((s + m) ^ 2 - s ^ 2) := by ring
      have hrew2 : -Real.pi * m / y = -(Real.pi / y) * m := by ring
      rw [hrew1, hrew2]
      linarith
    have hcalc : F ((n : ℤ) + 1) ≤ Real.exp (-Real.pi * m / y) := by
      dsimp [F]
      exact Real.exp_le_exp.mpr hexp
    have hpow : Real.exp (-Real.pi * m / y) = R ^ (n + 1) := by
      dsimp [R]
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [m]
      push_cast
      ring
    exact hcalc.trans_eq hpow
  have hterm_neg : ∀ n : ℕ, F (-((n : ℤ) + 1)) ≤ R ^ (2 * n) := by
    intro n
    set m : ℝ := (n : ℝ) + 1 with hm
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
    have hm1 : (1 : ℝ) ≤ m := by dsimp [m]; linarith
    have hge : 2 * (n : ℝ) ≤ (s + (-m)) ^ 2 - s ^ 2 := by
      have hrew : (s + (-m)) ^ 2 - s ^ 2 = m ^ 2 - 2 * s * m := by ring
      rw [hrew]
      set N : ℝ := (n : ℝ) with hN
      have hN0 : 0 ≤ N := by dsimp [N]; exact_mod_cast Nat.zero_le n
      have hmN : m = N + 1 := rfl
      rw [hmN]
      have h2s : 2 * s ≤ 1 := by linarith
      have hm_nonneg : 0 ≤ N + 1 := by linarith
      have hcore : 2 * s * (N + 1) ≤ N + 1 := by
        simpa using mul_le_mul_of_nonneg_right h2s hm_nonneg
      have hN_le_sq : N ≤ N ^ 2 := by
        by_cases hn : n = 0
        · subst n
          dsimp [N]
          norm_num
        · have hn1 : (1 : ℝ) ≤ N := by
            dsimp [N]
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          nlinarith
      have hbase : 2 * N ≤ (N + 1) ^ 2 - (N + 1) := by nlinarith
      linarith
    have hstep : (Real.pi / y) * (2 * (n : ℝ)) ≤
        (Real.pi / y) * ((s + (-m)) ^ 2 - s ^ 2) :=
      mul_le_mul_of_nonneg_left hge (div_pos Real.pi_pos hy0).le
    have hcast : ((((-((n : ℤ) + 1) : ℤ)) : ℝ) = -m) := by dsimp [m]; push_cast; ring
    have hexp : -Real.pi * ((s + (((-((n : ℤ) + 1)) : ℤ) : ℝ)) ^ 2 - s ^ 2) / y ≤
        -Real.pi * (2 * (n : ℝ)) / y := by
      rw [hcast]
      have hrew1 : -Real.pi * ((s + (-m)) ^ 2 - s ^ 2) / y =
          -(Real.pi / y) * ((s + (-m)) ^ 2 - s ^ 2) := by ring
      have hrew2 : -Real.pi * (2 * (n : ℝ)) / y =
          -(Real.pi / y) * (2 * (n : ℝ)) := by ring
      rw [hrew1, hrew2]
      linarith
    have hcalc : F (-((n : ℤ) + 1)) ≤ Real.exp (-Real.pi * (2 * (n : ℝ)) / y) := by
      dsimp [F]
      exact Real.exp_le_exp.mpr hexp
    have hpow : Real.exp (-Real.pi * (2 * (n : ℝ)) / y) = R ^ (2 * n) := by
      dsimp [R]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    exact hcalc.trans_eq hpow
  have hpos_summ : Summable (fun n : ℕ => F ((n : ℤ) + 1)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hterm_pos hgeomR_shift
  have hterm_neg' : ∀ n : ℕ, F (-((n : ℤ) + 1)) ≤ (R ^ 2) ^ n := by
    intro n
    have := hterm_neg n
    rw [show R ^ (2 * n) = (R ^ 2) ^ n by rw [pow_mul]] at this
    exact this
  have hneg_summ : Summable (fun n : ℕ => F (-((n : ℤ) + 1))) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hterm_neg' hgeomR2
  have hsplit : (∑' m : ℤ, F m) =
      (∑' n : ℕ, F ((n : ℤ) + 1)) + F 0 +
        (∑' n : ℕ, F (-((n : ℤ) + 1))) :=
    tsum_of_add_one_of_neg_add_one hpos_summ hneg_summ
  have hF0 : F 0 = 1 := by
    dsimp [F]
    simp
  have hpos_le : (∑' n : ℕ, F ((n : ℤ) + 1)) ≤ ∑' n : ℕ, R ^ (n + 1) :=
    Summable.tsum_le_tsum hterm_pos hpos_summ hgeomR_shift
  have hneg_le : (∑' n : ℕ, F (-((n : ℤ) + 1))) ≤ ∑' n : ℕ, (R ^ 2) ^ n :=
    Summable.tsum_le_tsum hterm_neg' hneg_summ hgeomR2
  have hgeomR_shift_eval : (∑' n : ℕ, R ^ (n + 1)) = R * (∑' n : ℕ, R ^ n) := by
    calc
      (∑' n : ℕ, R ^ (n + 1)) = ∑' n : ℕ, R * R ^ n := by
        apply tsum_congr
        intro n
        rw [pow_succ']
      _ = R * (∑' n : ℕ, R ^ n) := tsum_mul_left
  have hpos_sum_le : (∑' n : ℕ, R ^ (n + 1)) ≤ (1 / 8 : ℝ) := by
    rw [hgeomR_shift_eval, tsum_geometric_of_lt_one hR0 hR1]
    have hden : 0 < 1 - R := by linarith
    have hfrac : R * (1 - R)⁻¹ = R / (1 - R) := by rw [div_eq_mul_inv]
    rw [hfrac, div_le_iff₀ hden]
    nlinarith [hR_le]
  have hneg_sum_le : (∑' n : ℕ, (R ^ 2) ^ n) ≤ (81 / 80 : ℝ) := by
    rw [tsum_geometric_of_lt_one (sq_nonneg R) hR1']
    have hden : 0 < 1 - R ^ 2 := by nlinarith [hR0, hR1]
    rw [inv_eq_one_div, div_le_iff₀ hden]
    nlinarith [hR_le, hR0]
  calc
    (∑' m : ℤ, Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y))
        = (∑' m : ℤ, F m) := rfl
    _ = (∑' n : ℕ, F ((n : ℤ) + 1)) + F 0 +
          (∑' n : ℕ, F (-((n : ℤ) + 1))) := hsplit
    _ ≤ (1 / 8 : ℝ) + 1 + (81 / 80 : ℝ) := by
          rw [hF0]
          linarith
    _ ≤ (11 / 5 : ℝ) := by norm_num

private lemma periodicGaussian1D_relative_sum_le {y s : ℝ} (hy0 : 0 < y) (hy1 : y < 4 / 3)
    (hs : |s| ≤ 1 / 2) :
    (∑' m : ℤ, Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y)) ≤
      (11 / 5 : ℝ) := by
  by_cases hs0 : 0 ≤ s
  · exact relative_sum_le_of_nonneg hy0 hy1 hs0 (by simpa [abs_of_nonneg hs0] using hs)
  · have hsneg : s ≤ 0 := le_of_not_ge hs0
    have hspos : 0 ≤ -s := by linarith
    have hspos_le : -s ≤ 1 / 2 := by
      have h := abs_of_nonpos hsneg
      rw [h] at hs
      linarith
    have hbound := relative_sum_le_of_nonneg hy0 hy1 hspos hspos_le
    have heq :
        (∑' m : ℤ, Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y))
          = (∑' m : ℤ, Real.exp (-Real.pi * (((-s) + (m : ℝ)) ^ 2 - (-s) ^ 2) / y)) := by
      let G : ℤ → ℝ := fun m => Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y)
      have hneg : (∑' m : ℤ, G (-m)) = (∑' m : ℤ, G m) := by simp
      calc
        (∑' m : ℤ, Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y))
            = (∑' m : ℤ, G (-m)) := hneg.symm
        _ = (∑' m : ℤ, Real.exp (-Real.pi * (((-s) + (m : ℝ)) ^ 2 - (-s) ^ 2) / y)) := by
              apply tsum_congr
              intro m
              dsimp [G]
              congr 1
              push_cast
              ring
    rw [heq]
    exact hbound

private lemma periodicGaussian1D_eq_factor {y s : ℝ} (_hy : 0 < y) :
    periodicGaussian1D y 0 s =
      (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * s ^ 2 / y) *
        (∑' m : ℤ, Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y)) := by
  unfold periodicGaussian1D
  rw [tsum_mul_left]
  simp only [sub_zero]
  have hterm : ∀ m : ℤ,
      Real.exp (-Real.pi * (s + (m : ℝ)) ^ 2 / y) =
        Real.exp (-Real.pi * s ^ 2 / y) *
          Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y) := by
    intro m
    rw [← Real.exp_add]
    congr 1
    ring
  rw [tsum_congr hterm, tsum_mul_left]
  ring

private lemma periodicGaussian1D_pointwise_le {y s : ℝ} (hy0 : 0 < y) (hy1 : y < 4 / 3)
    (hs : |s| ≤ 1 / 2) :
    periodicGaussian1D y 0 s ≤
      (11 / 5 : ℝ) * (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * s ^ 2 / y) := by
  rw [periodicGaussian1D_eq_factor hy0]
  have hA : 0 ≤ (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * s ^ 2 / y) := by
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg y)) (Real.exp_pos _).le
  have hT := periodicGaussian1D_relative_sum_le hy0 hy1 hs
  have hmul := mul_le_mul_of_nonneg_left hT hA
  calc
    (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * s ^ 2 / y) *
        (∑' m : ℤ, Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y))
        = ((Real.sqrt y)⁻¹ * Real.exp (-Real.pi * s ^ 2 / y)) *
            (∑' m : ℤ, Real.exp (-Real.pi * ((s + (m : ℝ)) ^ 2 - s ^ 2) / y)) := by ring
    _ ≤ ((Real.sqrt y)⁻¹ * Real.exp (-Real.pi * s ^ 2 / y)) * (11 / 5 : ℝ) := hmul
    _ = (11 / 5 : ℝ) * (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * s ^ 2 / y) := by ring

private lemma tsum_int_shift (f : ℤ → ℝ) (k : ℤ) :
    (∑' m : ℤ, f (m + k)) = ∑' m : ℤ, f m := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun m => m + k
      invFun := fun m => m - k
      left_inv := by intro m; ring
      right_inv := by intro m; ring }
  simpa [e] using Equiv.tsum_eq e f

private def sawtooth (ξ θ : ℝ) : ℝ :=
  θ - ξ - (⌊θ - ξ + 1 / 2⌋ : ℝ)

private lemma abs_sawtooth_le_half (ξ θ : ℝ) : |sawtooth ξ θ| ≤ (1 / 2 : ℝ) := by
  unfold sawtooth
  have h1 : (⌊θ - ξ + 1 / 2⌋ : ℝ) ≤ θ - ξ + 1 / 2 := Int.floor_le _
  have h2 : θ - ξ + 1 / 2 < (⌊θ - ξ + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

private lemma periodicGaussian1D_shift (y ξ θ : ℝ) :
    periodicGaussian1D y ξ θ = periodicGaussian1D y 0 (sawtooth ξ θ) := by
  let k : ℤ := ⌊θ - ξ + 1 / 2⌋
  let f : ℤ → ℝ := fun m =>
    (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y)
  have hshift : (∑' m : ℤ, f m) = ∑' m : ℤ, f (m - k) := by
    have h := (tsum_int_shift f (-k)).symm
    have hfun : (fun m : ℤ => f (m + -k)) = (fun m : ℤ => f (m - k)) := by
      funext m
      rw [sub_eq_add_neg]
    rw [hfun] at h
    exact h
  unfold periodicGaussian1D
  unfold sawtooth
  have h1 : (∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y))
      = ∑' m : ℤ, f m := by
    apply tsum_congr
    intro m
    dsimp [f]
  have h2 : (∑' m : ℤ, (Real.sqrt y)⁻¹ *
        Real.exp (-Real.pi * (θ - ξ - (k : ℝ) + (m : ℝ)) ^ 2 / y))
      = ∑' m : ℤ, f (m - k) := by
    apply tsum_congr
    intro m
    dsimp [f]
    congr 1
    congr 1
    push_cast
    ring
  rw [h1, hshift, ← h2]
  apply tsum_congr
  intro m
  congr 1
  congr 1
  dsimp [k]
  ring

private lemma periodicGaussian1D_pointwise_any {y : ℝ} (hy0 : 0 < y) (hy1 : y < 4 / 3)
    (ξ θ : ℝ) :
    periodicGaussian1D y ξ θ ≤
      (11 / 5 : ℝ) * (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (sawtooth ξ θ) ^ 2 / y) := by
  rw [periodicGaussian1D_shift]
  exact periodicGaussian1D_pointwise_le hy0 hy1 (abs_sawtooth_le_half ξ θ)

private lemma exp_rpow_eq_exp_mul (x p : ℝ) :
    Real.exp x ^ p = Real.exp (x * p) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]

private lemma integral_abs_rpow_Icc_half {q : ℝ} (hq : -1 < q) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), |θ| ^ q =
      2 * (1 / 2 : ℝ) ^ (q + 1) / (q + 1) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  have hpos_rpow : IntervalIntegrable (fun x : ℝ => x ^ q) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) hq
  have hpos_abs : IntervalIntegrable (fun x : ℝ => |x| ^ q) volume 0 (1 / 2) := by
    refine hpos_rpow.congr_uIoo ?_
    intro x hx
    have hx0 : 0 < x := by
      have h1 : min (0 : ℝ) (1 / 2) < x := hx.1
      rwa [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    change x ^ q = |x| ^ q
    rw [abs_of_pos hx0]
  have hneg_pow : IntervalIntegrable (fun x : ℝ => (-x) ^ q) volume (-(1 / 2 : ℝ)) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => x ^ q)
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ))).mp hpos_rpow
    simpa using h.symm
  have hneg_abs : IntervalIntegrable (fun x : ℝ => |x| ^ q) volume (-(1 / 2 : ℝ)) 0 := by
    refine hneg_pow.congr_uIoo ?_
    intro x hx
    have hx0 : x < 0 := by
      have h2 : x < max (-(1 / 2 : ℝ)) 0 := hx.2
      rwa [max_eq_right (by norm_num : -(1 / 2 : ℝ) ≤ 0)] at h2
    change (-x) ^ q = |x| ^ q
    rw [abs_of_neg hx0]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hneg_abs hpos_abs
  rw [← hsplit]
  have hpos_eval : ∫ x in (0 : ℝ)..(1 / 2), |x| ^ q =
      (1 / 2 : ℝ) ^ (q + 1) / (q + 1) := by
    rw [intervalIntegral.integral_congr]
    · rw [integral_rpow (Or.inl hq)]
      have hq1 : q + 1 ≠ 0 := by linarith
      rw [Real.zero_rpow hq1]
      ring
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      change |x| ^ q = x ^ q
      rw [abs_of_nonneg hx.1]
  have hneg_eval : ∫ x in (-(1 / 2 : ℝ))..0, |x| ^ q =
      ∫ x in (0 : ℝ)..(1 / 2), |x| ^ q := by
    have h := intervalIntegral.integral_comp_neg (f := fun x : ℝ => |x| ^ q)
      (a := -(1 / 2 : ℝ)) (b := 0)
    simpa using h
  rw [hneg_eval, hpos_eval]
  ring

private lemma measurable_sawtooth (ξ : ℝ) : Measurable (sawtooth ξ) := by
  unfold sawtooth
  measurability

private lemma measurable_periodicGaussian1D (y ξ : ℝ) :
    Measurable (periodicGaussian1D y ξ) := by
  unfold periodicGaussian1D
  apply Measurable.tsum
  intro m
  measurability

private lemma inv_sqrt_rpow_eq {y p : ℝ} (hy : 0 < y) :
    ((Real.sqrt y)⁻¹) ^ p = y ^ (-(p / 2)) := by
  have hy0 : 0 ≤ y := hy.le
  rw [Real.sqrt_eq_rpow, Real.inv_rpow (Real.rpow_nonneg hy0 _)]
  rw [← Real.rpow_mul hy0, ← Real.rpow_neg hy0]
  congr 1
  ring

private lemma exp_gauss_rpow_eq {y p s : ℝ} :
    (Real.exp (-Real.pi * s ^ 2 / y)) ^ p =
      Real.exp (-(p * Real.pi / y) * s ^ 2) := by
  rw [exp_rpow_eq_exp_mul]
  congr 1
  ring

private lemma periodic_pointwise_rpow_eq {y p s : ℝ} (hy : 0 < y) :
    ((11 / 5 : ℝ) * (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * s ^ 2 / y)) ^ p =
      (11 / 5 : ℝ) ^ p * y ^ (-(p / 2)) * Real.exp (-(p * Real.pi / y) * s ^ 2) := by
  have hA : 0 ≤ (11 / 5 : ℝ) := by norm_num
  have hB : 0 ≤ (Real.sqrt y)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg y)
  have hC : 0 ≤ Real.exp (-Real.pi * s ^ 2 / y) := (Real.exp_pos _).le
  rw [Real.mul_rpow (mul_nonneg hA hB) hC, Real.mul_rpow hA hB]
  rw [inv_sqrt_rpow_eq hy, exp_gauss_rpow_eq]

private lemma exp_neg_mul_sq_le_one {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Real.exp (-a * t ^ 2) ≤ 1 := by
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg t, ha]

private lemma measurable_exp_sawtooth (a : ℝ) (ξ : ℝ) :
    Measurable (fun θ : ℝ => Real.exp (-a * (sawtooth ξ θ) ^ 2)) := by
  have h1 : Measurable (fun θ : ℝ => sawtooth ξ θ) := measurable_sawtooth ξ
  have h2 : Measurable (fun θ : ℝ => (sawtooth ξ θ) ^ 2) := h1.pow_const 2
  have h3 : Measurable (fun θ : ℝ => -a * (sawtooth ξ θ) ^ 2) := measurable_const.mul h2
  exact Real.measurable_exp.comp h3

private lemma measurable_exp_sq (a : ℝ) :
    Measurable (fun t : ℝ => Real.exp (-a * t ^ 2)) := by
  have h1 : Measurable (fun t : ℝ => t ^ 2) := measurable_id.pow_const 2
  have h2 : Measurable (fun t : ℝ => -a * t ^ 2) := measurable_const.mul h1
  exact Real.measurable_exp.comp h2

private lemma y_mul_a_rpow_cancel {y p : ℝ} (hy : 0 < y) (hp0 : 0 < p) :
    y ^ (-(p / 2)) * (p * Real.pi / y) ^ (-(p / 2)) =
      ((p * Real.pi) ^ (p / 2))⁻¹ := by
  have hpπ_pos : 0 < p * Real.pi := mul_pos hp0 Real.pi_pos
  have hdiv_pos : 0 < p * Real.pi / y := div_pos hpπ_pos hy
  rw [← Real.mul_rpow hy.le hdiv_pos.le]
  have hcancel : y * (p * Real.pi / y) = p * Real.pi := by field_simp [hy.ne']
  rw [hcancel, Real.rpow_neg hpπ_pos.le]

private lemma ofReal_eq_lintegral_indicator_Ioc (x : ℝ) :
    ENNReal.ofReal x =
      ∫⁻ u : ℝ, (Set.Ioc (0 : ℝ) x).indicator (fun _ => (1 : ENNReal)) u := by
  change ENNReal.ofReal x = ∫⁻ u : ℝ, (Set.Ioc (0 : ℝ) x).indicator (1 : ℝ → ENNReal) u
  rw [MeasureTheory.lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc]
  simp

private lemma exp_neg_mul_sq_ge_iff {a : ℝ} (ha : 0 < a) {u s : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u ≤ Real.exp (-a * s ^ 2) ↔ |s| ≤ Real.sqrt (-Real.log u / a) := by
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have hdiv_nonneg : 0 ≤ -Real.log u / a := div_nonneg (by linarith) ha.le
  have h1 : u ≤ Real.exp (-a * s ^ 2) ↔ Real.log u ≤ -a * s ^ 2 :=
    (Real.log_le_iff_le_exp hu0).symm
  have h2 : Real.log u ≤ -a * s ^ 2 ↔ a * s ^ 2 ≤ -Real.log u := by
    constructor <;> intro h <;> linarith
  have h3 : a * s ^ 2 ≤ -Real.log u ↔ s ^ 2 ≤ -Real.log u / a := by
    rw [le_div_iff₀ ha, mul_comm (s ^ 2) a]
  have h4 : s ^ 2 ≤ -Real.log u / a ↔ |s| ≤ Real.sqrt (-Real.log u / a) := by
    constructor
    · exact Real.abs_le_sqrt
    · intro h
      have h' := (Real.le_sqrt (abs_nonneg s) hdiv_nonneg).mp h
      simpa [sq_abs] using h'
  exact h1.trans (h2.trans (h3.trans h4))

private lemma setLIntegral_rpow_abs_le_of_volume_le {p R : ℝ} (hp1 : p < 1) (hR : 0 ≤ R)
    {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hvol : volume E ≤ volume (Set.Icc (-R) R)) :
    ∫⁻ t in E, ENNReal.ofReal (|t| ^ (p - 1)) ≤
      ∫⁻ t in Set.Icc (-R) R, ENNReal.ofReal (|t| ^ (p - 1)) := by
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  have hw_meas : Measurable w := by measurability
  let A : Set ℝ := Set.Icc (-R) R
  have hA_meas : MeasurableSet A := measurableSet_Icc
  have hpm1 : p - 1 ≤ 0 := by linarith
  by_cases hR0 : R = 0
  · have hA0 : A = {0} := by simp [A, hR0]
    have hvolA0 : volume A = 0 := by rw [hA0, Real.volume_singleton]
    have hvolE0 : volume E = 0 := le_antisymm (by rwa [hvolA0] at hvol) (zero_le)
    rw [MeasureTheory.setLIntegral_measure_zero E w hvolE0,
      MeasureTheory.setLIntegral_measure_zero A w hvolA0]
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hEA_pointwise : ∀ t ∈ E \ A, t ≠ 0 → w t ≤ ENNReal.ofReal (R ^ (p - 1)) := by
      intro t ht ht0
      rcases ht with ⟨_, htA⟩
      have hnotA : ¬ (-R ≤ t ∧ t ≤ R) := htA
      have habs_gt : R < |t| := by
        by_cases htneg : t < 0
        · rw [abs_of_neg htneg]
          have : ¬ (-R ≤ t) := fun hle => hnotA ⟨hle, by linarith⟩
          linarith
        · rw [abs_of_nonneg (le_of_not_gt htneg)]
          have : ¬ (t ≤ R) := fun hle => hnotA ⟨by linarith, hle⟩
          linarith
      have hrpow_le : |t| ^ (p - 1) ≤ R ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hRpos (le_of_lt habs_gt) hpm1
      exact ENNReal.ofReal_le_ofReal hrpow_le
    have hAE_pointwise : ∀ t ∈ A \ E, t ≠ 0 → ENNReal.ofReal (R ^ (p - 1)) ≤ w t := by
      intro t ht ht0
      rcases ht with ⟨htA, _⟩
      have habs_le : |t| ≤ R := by
        rw [abs_le]
        exact htA
      have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have hrpow_le : R ^ (p - 1) ≤ |t| ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos habs_pos habs_le hpm1
      exact ENNReal.ofReal_le_ofReal hrpow_le
    have hmono_EA : ∫⁻ t in E \ A, w t ≤
        ∫⁻ t in E \ A, ENNReal.ofReal (R ^ (p - 1)) := by
      apply MeasureTheory.lintegral_mono_ae
      rw [MeasureTheory.ae_iff]
      have hset_meas : MeasurableSet {t : ℝ | ¬ w t ≤ ENNReal.ofReal (R ^ (p - 1))} := by measurability
      rw [MeasureTheory.Measure.restrict_apply hset_meas]
      refine MeasureTheory.measure_mono_null (t := {0}) ?_ Real.volume_singleton
      intro t ht
      rcases ht with ⟨hnot, htEA⟩
      by_contra ht0
      exact hnot (hEA_pointwise t htEA ht0)
    have hEA_bound : ∫⁻ t in E \ A, w t ≤
        ENNReal.ofReal (R ^ (p - 1)) * volume (E \ A) := by
      refine le_trans hmono_EA ?_
      exact le_of_eq (MeasureTheory.setLIntegral_const (E \ A) (ENNReal.ofReal (R ^ (p - 1))))
    have hmono_AE : ∫⁻ t in A \ E, ENNReal.ofReal (R ^ (p - 1)) ≤
        ∫⁻ t in A \ E, w t := by
      apply MeasureTheory.lintegral_mono_ae
      rw [MeasureTheory.ae_iff]
      have hset_meas : MeasurableSet {t : ℝ | ¬ ENNReal.ofReal (R ^ (p - 1)) ≤ w t} := by measurability
      rw [MeasureTheory.Measure.restrict_apply hset_meas]
      refine MeasureTheory.measure_mono_null (t := {0}) ?_ Real.volume_singleton
      intro t ht
      rcases ht with ⟨hnot, htAE⟩
      by_contra ht0
      exact hnot (hAE_pointwise t htAE ht0)
    have hAE_bound : ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) ≤
        ∫⁻ t in A \ E, w t := by
      have hconst : ∫⁻ t in A \ E, ENNReal.ofReal (R ^ (p - 1)) =
          ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) :=
        MeasureTheory.setLIntegral_const (A \ E) _
      rw [← hconst]
      exact hmono_AE
    have hvolA_fin : volume A ≠ ⊤ := by
      rw [show A = Set.Icc (-R) R from rfl, Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hvolE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top hvolA_fin hvol
    have hfinEA : volume (E ∩ A) ≠ ⊤ :=
      ne_top_of_le_ne_top hvolE_fin (measure_mono Set.inter_subset_left)
    have hfinAE : volume (A ∩ E) ≠ ⊤ :=
      ne_top_of_le_ne_top hvolA_fin (measure_mono Set.inter_subset_left)
    have hvolEA : volume (E \ A) = volume E - volume (E ∩ A) := by
      have hdiff : E \ A = E \ (E ∩ A) := by
        ext t; constructor
        · rintro ⟨htE, htA⟩; exact ⟨htE, fun h => htA h.2⟩
        · rintro ⟨htE, hnot⟩; exact ⟨htE, fun h => hnot ⟨htE, h⟩⟩
      rw [hdiff]
      exact MeasureTheory.measure_sdiff Set.inter_subset_left
        (hE_meas.inter hA_meas).nullMeasurableSet hfinEA
    have hvolAE : volume (A \ E) = volume A - volume (A ∩ E) := by
      have hdiff : A \ E = A \ (A ∩ E) := by
        ext t; constructor
        · rintro ⟨htA, htE⟩; exact ⟨htA, fun h => htE h.2⟩
        · rintro ⟨htA, hnot⟩; exact ⟨htA, fun h => hnot ⟨htA, h⟩⟩
      rw [hdiff]
      exact MeasureTheory.measure_sdiff Set.inter_subset_left
        (hA_meas.inter hE_meas).nullMeasurableSet hfinAE
    have hvol_le : volume (E \ A) ≤ volume (A \ E) := by
      rw [hvolEA, hvolAE, Set.inter_comm A E]
      exact tsub_le_tsub_right hvol (volume (E ∩ A))
    have hsplitE : ∫⁻ t in E, w t =
        (∫⁻ t in E \ A, w t) + (∫⁻ t in E ∩ A, w t) := by
      have hU : (E \ A) ∪ (E ∩ A) = E := by
        ext t; constructor
        · rintro (⟨htE, _⟩ | ⟨htE, _⟩) <;> exact htE
        · intro htE
          by_cases htA : t ∈ A
          · exact Or.inr ⟨htE, htA⟩
          · exact Or.inl ⟨htE, htA⟩
      calc ∫⁻ t in E, w t = ∫⁻ t in (E \ A) ∪ (E ∩ A), w t := by rw [hU]
        _ = (∫⁻ t in E \ A, w t) + (∫⁻ t in E ∩ A, w t) :=
            MeasureTheory.lintegral_union (μ := volume) (f := w)
              (A := E \ A) (B := E ∩ A) (hE_meas.inter hA_meas)
              (Set.disjoint_sdiff_inter (s := E) (t := A))
    have hsplitA : ∫⁻ t in A, w t =
        (∫⁻ t in A \ E, w t) + (∫⁻ t in A ∩ E, w t) := by
      have hU : (A \ E) ∪ (A ∩ E) = A := by
        ext t; constructor
        · rintro (⟨htA, _⟩ | ⟨htA, _⟩) <;> exact htA
        · intro htA
          by_cases htE : t ∈ E
          · exact Or.inr ⟨htA, htE⟩
          · exact Or.inl ⟨htA, htE⟩
      calc ∫⁻ t in A, w t = ∫⁻ t in (A \ E) ∪ (A ∩ E), w t := by rw [hU]
        _ = (∫⁻ t in A \ E, w t) + (∫⁻ t in A ∩ E, w t) :=
            MeasureTheory.lintegral_union (μ := volume) (f := w)
              (A := A \ E) (B := A ∩ E) (hA_meas.inter hE_meas)
              (Set.disjoint_sdiff_inter (s := A) (t := E))
    rw [hsplitE, hsplitA]
    have hcommon : ∫⁻ t in E ∩ A, w t = ∫⁻ t in A ∩ E, w t := by
      rw [Set.inter_comm E A]
    rw [hcommon]
    calc (∫⁻ t in E \ A, w t) + (∫⁻ t in A ∩ E, w t)
        ≤ ENNReal.ofReal (R ^ (p - 1)) * volume (E \ A) +
            (∫⁻ t in A ∩ E, w t) :=
              add_le_add_left hEA_bound (∫⁻ t in A ∩ E, w t)
      _ ≤ ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) +
            (∫⁻ t in A ∩ E, w t) := by
            exact add_le_add_left (mul_le_mul_of_nonneg_left hvol_le (zero_le)) _
      _ ≤ (∫⁻ t in A \ E, w t) + (∫⁻ t in A ∩ E, w t) :=
            add_le_add_left hAE_bound (∫⁻ t in A ∩ E, w t)

private lemma volume_sawtooth_sublevel_eq {ξ R : ℝ} :
    volume {θ ∈ Set.Ico (-(1/2 : ℝ)) (1/2) | |sawtooth ξ θ| ≤ R} =
      volume (Set.Ico (-(1/2 : ℝ)) (1/2) ∩ Set.Icc (-R) R) := by
  let I : Set ℝ := Set.Ico (-(1/2 : ℝ)) (1/2)
  let A : Set ℝ := Set.Icc (-R) R
  let k : ℤ := ⌊-ξ⌋
  let a : ℝ := ξ + (k : ℝ)
  let m : ℝ := a + 1/2
  let b : ℝ := -(1/2 : ℝ) - a
  let P1 : Set ℝ := Set.Ico (-(1/2 : ℝ)) m
  let P2 : Set ℝ := Set.Ico m (1/2)
  let T1 : ℝ → ℝ := fun θ => θ - a
  let T2 : ℝ → ℝ := fun θ => θ - (a + 1)
  have hk1 : (k : ℝ) ≤ -ξ := Int.floor_le (-ξ)
  have hk2 : -ξ < (k : ℝ) + 1 := Int.lt_floor_add_one (-ξ)
  have ha_low : -1 < a := by dsimp [a]; linarith
  have ha_high : a ≤ 0 := by dsimp [a]; linarith
  have hm_low : -(1/2 : ℝ) < m := by dsimp [m]; linarith
  have hm_high : m ≤ 1/2 := by dsimp [m]; linarith
  have hb_low : -(1/2 : ℝ) ≤ b := by dsimp [b]; linarith
  have hb_high : b < 1/2 := by dsimp [b]; linarith
  have hP_union : P1 ∪ P2 = I := by
    dsimp [P1, P2, I]
    exact Set.Ico_union_Ico_eq_Ico (by linarith : -(1/2 : ℝ) ≤ m) hm_high
  have hP_disj : Disjoint P1 P2 := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt_of_ge ht2.1 ht1.2
  have hP2_meas : MeasurableSet P2 := measurableSet_Ico
  have hI_meas : MeasurableSet I := measurableSet_Ico
  have hA_meas : MeasurableSet A := measurableSet_Icc
  have hsaw1 : ∀ θ ∈ P1, sawtooth ξ θ = T1 θ := by
    intro θ hθ
    have hfloor : ⌊θ - ξ + 1/2⌋ = k := by
      apply Int.floor_eq_iff.mpr
      constructor
      · have h1 : -(1/2 : ℝ) ≤ θ := hθ.1
        linarith [h1, hk1]
      · have h2 : θ < m := hθ.2
        dsimp [m, a] at h2
        linarith [h2]
    dsimp [sawtooth, T1, a]
    rw [hfloor]
    ring
  have hsaw2 : ∀ θ ∈ P2, sawtooth ξ θ = T2 θ := by
    intro θ hθ
    have hfloor : ⌊θ - ξ + 1/2⌋ = k + 1 := by
      apply Int.floor_eq_iff.mpr
      constructor
      · have h1 : m ≤ θ := hθ.1
        dsimp [m, a] at h1
        push_cast
        linarith [h1]
      · have h2 : θ < (1/2 : ℝ) := hθ.2
        have hcast : ((k + 1 : ℤ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        linarith [h2, hk2]
    dsimp [sawtooth, T2, a]
    rw [hfloor]
    push_cast
    ring
  have hT1_img_P1 : T1 '' P1 = Set.Ico b (1/2) := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      dsimp [T1, P1, m, b, a] at hθ ⊢
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · intro hx
      refine ⟨x + a, ?_, ?_⟩
      · dsimp [P1, m, b, a] at hx ⊢
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · dsimp [T1]
        ring
  have hT2_img_P2 : T2 '' P2 = Set.Ico (-(1/2 : ℝ)) b := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      dsimp [T2, P2, m, a, b] at hθ ⊢
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · intro hx
      refine ⟨x + (a + 1), ?_, ?_⟩
      · dsimp [P2, m, b, a] at hx ⊢
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · dsimp [T2]
        ring
  have hT1_inj : Function.Injective T1 := by
    intro x y h
    dsimp [T1] at h
    linarith
  have hT2_inj : Function.Injective T2 := by
    intro x y h
    dsimp [T2] at h
    linarith
  have hT1_pre : ∀ s : Set ℝ, volume (T1 ⁻¹' s) = volume s := by
    intro s
    have h := MeasureTheory.measure_preimage_add volume (-a) s
    have hfun : (fun x : ℝ => -a + x) = T1 := by
      funext x; dsimp [T1]; ring
    rwa [← hfun]
  have hT2_pre : ∀ s : Set ℝ, volume (T2 ⁻¹' s) = volume s := by
    intro s
    have h := MeasureTheory.measure_preimage_add volume (-(a + 1)) s
    have hfun : (fun x : ℝ => -(a + 1) + x) = T2 := by
      funext x; dsimp [T2]; ring
    rwa [← hfun]
  let E : Set ℝ := {θ ∈ I | |sawtooth ξ θ| ≤ R}
  have hsub_meas : MeasurableSet {θ : ℝ | |sawtooth ξ θ| ≤ R} :=
    measurableSet_le (measurable_sawtooth ξ).abs measurable_const
  have hE_meas : MeasurableSet E := by
    change MeasurableSet (I ∩ {θ : ℝ | |sawtooth ξ θ| ≤ R})
    exact hI_meas.inter hsub_meas
  have hE1_eq : E ∩ P1 = P1 ∩ T1 ⁻¹' A := by
    ext θ
    constructor
    · rintro ⟨⟨hθI, hθR⟩, hθP1⟩
      refine ⟨hθP1, ?_⟩
      have h1 : |T1 θ| ≤ R := by
        rw [← hsaw1 θ hθP1]
        exact hθR
      exact abs_le.mp h1
    · rintro ⟨hθP1, hθA⟩
      have hθI : θ ∈ I := by
        have h := hθP1
        dsimp [P1, I] at h ⊢
        exact ⟨h.1, by linarith [h.2, hm_high]⟩
      have h1 : |sawtooth ξ θ| ≤ R := by
        rw [hsaw1 θ hθP1]
        exact abs_le.mpr hθA
      exact ⟨⟨hθI, h1⟩, hθP1⟩
  have hE2_eq : E ∩ P2 = P2 ∩ T2 ⁻¹' A := by
    ext θ
    constructor
    · rintro ⟨⟨hθI, hθR⟩, hθP2⟩
      refine ⟨hθP2, ?_⟩
      have h1 : |T2 θ| ≤ R := by
        rw [← hsaw2 θ hθP2]
        exact hθR
      exact abs_le.mp h1
    · rintro ⟨hθP2, hθA⟩
      have hθI : θ ∈ I := by
        have h := hθP2
        dsimp [P2, I] at h ⊢
        exact ⟨by linarith [h.1, hm_low], h.2⟩
      have h1 : |sawtooth ξ θ| ≤ R := by
        rw [hsaw2 θ hθP2]
        exact abs_le.mpr hθA
      exact ⟨⟨hθI, h1⟩, hθP2⟩
  have hE_disj : Disjoint (E ∩ P1) (E ∩ P2) := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    exact (Set.disjoint_left.mp hP_disj) h1.2 h2.2
  have hE_union : E = (E ∩ P1) ∪ (E ∩ P2) := by
    have hsub : E ⊆ I := fun θ hθ => hθ.1
    calc
      E = E ∩ I := (Set.inter_eq_left.mpr hsub).symm
      _ = E ∩ (P1 ∪ P2) := by rw [hP_union]
      _ = (E ∩ P1) ∪ (E ∩ P2) := Set.inter_union_distrib_left E P1 P2
  have hvol_split : volume E = volume (E ∩ P1) + volume (E ∩ P2) := by
    conv_lhs => rw [hE_union]
    exact MeasureTheory.measure_union hE_disj (hE_meas.inter hP2_meas)
  have hvolE1 : volume (E ∩ P1) = volume (Set.Ico b (1/2) ∩ A) := by
    have himg : T1 '' (E ∩ P1) = T1 '' P1 ∩ A := by
      rw [hE1_eq]
      exact Set.image_inter_preimage T1 P1 A
    calc
      volume (E ∩ P1) = volume (T1 '' (E ∩ P1)) := by
        rw [← hT1_pre (T1 '' (E ∩ P1))]
        rw [Set.preimage_image_eq (E ∩ P1) hT1_inj]
      _ = volume (T1 '' P1 ∩ A) := by rw [himg]
      _ = volume (Set.Ico b (1/2) ∩ A) := by rw [hT1_img_P1]
  have hvolE2 : volume (E ∩ P2) = volume (Set.Ico (-(1/2 : ℝ)) b ∩ A) := by
    have himg : T2 '' (E ∩ P2) = T2 '' P2 ∩ A := by
      rw [hE2_eq]
      exact Set.image_inter_preimage T2 P2 A
    calc
      volume (E ∩ P2) = volume (T2 '' (E ∩ P2)) := by
        rw [← hT2_pre (T2 '' (E ∩ P2))]
        rw [Set.preimage_image_eq (E ∩ P2) hT2_inj]
      _ = volume (T2 '' P2 ∩ A) := by rw [himg]
      _ = volume (Set.Ico (-(1/2 : ℝ)) b ∩ A) := by rw [hT2_img_P2]
  have hdisj_Ico : Disjoint (Set.Ico b (1/2)) (Set.Ico (-(1/2 : ℝ)) b) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt_of_ge ht1.1 ht2.2
  have hdisj_inter : Disjoint (Set.Ico b (1/2) ∩ A) (Set.Ico (-(1/2 : ℝ)) b ∩ A) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact (Set.disjoint_left.mp hdisj_Ico) ht1.1 ht2.1
  have hunion_inter : (Set.Ico b (1/2) ∩ A) ∪ (Set.Ico (-(1/2 : ℝ)) b ∩ A) = I ∩ A := by
    rw [← Set.union_inter_distrib_right]
    congr 1
    rw [Set.union_comm]
    exact Set.Ico_union_Ico_eq_Ico hb_low hb_high.le
  calc
    volume E = volume (E ∩ P1) + volume (E ∩ P2) := hvol_split
    _ = volume (Set.Ico b (1/2) ∩ A) + volume (Set.Ico (-(1/2 : ℝ)) b ∩ A) := by
          rw [hvolE1, hvolE2]
    _ = volume ((Set.Ico b (1/2) ∩ A) ∪ (Set.Ico (-(1/2 : ℝ)) b ∩ A)) :=
          (MeasureTheory.measure_union hdisj_inter
            ((measurableSet_Ico : MeasurableSet (Set.Ico (-(1/2 : ℝ)) b)).inter hA_meas)).symm
    _ = volume (I ∩ A) := by rw [hunion_inter]

private lemma lintegral_sawtooth_indicator_le {a p : ℝ} (ha : 0 < a) (hp1 : p < 1) (ξ u : ℝ) :
    ∫⁻ θ in Set.Ico (-(1/2 : ℝ)) (1/2),
      (Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2))).indicator
          (fun _ => (1 : ENNReal)) u * ENNReal.ofReal (|θ| ^ (p - 1)) ≤
    ∫⁻ t in Set.Ico (-(1/2 : ℝ)) (1/2),
      (Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2))).indicator
          (fun _ => (1 : ENNReal)) u * ENNReal.ofReal (|t| ^ (p - 1)) := by
  let I : Set ℝ := Set.Ico (-(1/2 : ℝ)) (1/2)
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  have hI_meas : MeasurableSet I := measurableSet_Ico
  by_cases hu0 : u ≤ 0
  · have hzeroL : ∀ θ : ℝ,
        (Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2))).indicator
          (fun _ => (1 : ENNReal)) u * w θ = 0 := by
      intro θ
      have hnot : u ∉ Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2)) :=
        fun h => not_lt_of_ge hu0 h.1
      rw [Set.indicator_of_notMem hnot, zero_mul]
    have hzeroR : ∀ t : ℝ,
        (Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2))).indicator
          (fun _ => (1 : ENNReal)) u * w t = 0 := by
      intro t
      have hnot : u ∉ Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2)) :=
        fun h => not_lt_of_ge hu0 h.1
      rw [Set.indicator_of_notMem hnot, zero_mul]
    rw [MeasureTheory.lintegral_congr hzeroL, MeasureTheory.lintegral_congr hzeroR]
  · have hu_pos : 0 < u := lt_of_not_ge hu0
    by_cases hu1 : u ≤ 1
    · let R : ℝ := Real.sqrt (-Real.log u / a)
      have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
      have hexp_iff : ∀ s : ℝ, u ≤ Real.exp (-a * s ^ 2) ↔ |s| ≤ R :=
        fun s => exp_neg_mul_sq_ge_iff ha hu_pos hu1
      by_cases hRle : R ≤ 1 / 2
      · let A : Set ℝ := Set.Icc (-R) R
        have hA_meas : MeasurableSet A := measurableSet_Icc
        let E : Set ℝ := {θ ∈ I | |sawtooth ξ θ| ≤ R}
        have hsub_meas : MeasurableSet {θ : ℝ | |sawtooth ξ θ| ≤ R} :=
          measurableSet_le (measurable_sawtooth ξ).abs measurable_const
        have hE_meas : MeasurableSet E := by
          change MeasurableSet (I ∩ {θ : ℝ | |sawtooth ξ θ| ≤ R})
          exact hI_meas.inter hsub_meas
        have hFL : ∀ θ : ℝ,
            (Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2))).indicator
              (fun _ => (1 : ENNReal)) u * w θ =
              ({θ : ℝ | |sawtooth ξ θ| ≤ R}).indicator w θ := by
          intro θ
          by_cases hle : u ≤ Real.exp (-a * (sawtooth ξ θ) ^ 2)
          · have hmem : u ∈ Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2)) :=
              ⟨hu_pos, hle⟩
            rw [Set.indicator_of_mem hmem, one_mul]
            have hmem2 : θ ∈ {θ : ℝ | |sawtooth ξ θ| ≤ R} := (hexp_iff (sawtooth ξ θ)).mp hle
            rw [Set.indicator_of_mem hmem2]
          · have hnot : u ∉ Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2)) :=
              fun h => hle h.2
            rw [Set.indicator_of_notMem hnot, zero_mul]
            have hnot2 : θ ∉ {θ : ℝ | |sawtooth ξ θ| ≤ R} :=
              fun h => hle ((hexp_iff (sawtooth ξ θ)).mpr h)
            rw [Set.indicator_of_notMem hnot2]
        have hFR : ∀ t : ℝ,
            (Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2))).indicator
              (fun _ => (1 : ENNReal)) u * w t = A.indicator w t := by
          intro t
          by_cases hle : u ≤ Real.exp (-a * t ^ 2)
          · have hmem : u ∈ Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2)) := ⟨hu_pos, hle⟩
            rw [Set.indicator_of_mem hmem, one_mul]
            have hmem2 : t ∈ A := abs_le.mp ((hexp_iff t).mp hle)
            rw [Set.indicator_of_mem hmem2]
          · have hnot : u ∉ Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2)) :=
              fun h => hle h.2
            rw [Set.indicator_of_notMem hnot, zero_mul]
            have hnot2 : t ∉ A := by
              intro hA
              exact hle ((hexp_iff t).mpr (abs_le.mpr hA))
            rw [Set.indicator_of_notMem hnot2]
        have hI_L : ∫⁻ θ in I,
              (Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2))).indicator
                (fun _ => (1 : ENNReal)) u * w θ = ∫⁻ θ in E, w θ := by
          rw [MeasureTheory.setLIntegral_congr_fun hI_meas (fun θ _ => hFL θ)]
          rw [MeasureTheory.setLIntegral_indicator hsub_meas w]
          have hE'_inter : {θ : ℝ | |sawtooth ξ θ| ≤ R} ∩ I = E := by
            ext θ
            simp [E, and_comm]
          rw [hE'_inter]
        have hIcap : I ∩ A = A \ {1 / 2} := by
          ext t
          constructor
          · rintro ⟨htI, htA⟩
            refine ⟨htA, ?_⟩
            intro ht
            have hteq : t = (1 / 2 : ℝ) := Set.mem_singleton_iff.mp ht
            have htlt : t < (1 / 2 : ℝ) := htI.2
            linarith
          · rintro ⟨htA, ht_not⟩
            have htA' : -R ≤ t ∧ t ≤ R := htA
            have ht_low : -(1 / 2 : ℝ) ≤ t := by linarith [htA'.1, hRle]
            have ht_high : t < (1 / 2 : ℝ) := by
              by_contra hge
              have hge' : (1 / 2 : ℝ) ≤ t := le_of_not_gt hge
              have hteq : t = (1 / 2 : ℝ) := by linarith [htA'.2, hRle, hge']
              exact ht_not (Set.mem_singleton_iff.mpr hteq)
            exact ⟨⟨ht_low, ht_high⟩, htA⟩
        have hA_int_eq : ∫⁻ t in A, w t = ∫⁻ t in A \ {1 / 2}, w t := by
          have hA_split : A = (A \ {1 / 2}) ∪ (A ∩ {1 / 2}) := by
            ext t
            by_cases h : t = (1 / 2 : ℝ) <;> simp [h]
          conv_lhs => rw [hA_split]
          rw [MeasureTheory.lintegral_union (μ := volume) (f := w)
            (A := A \ {1 / 2}) (B := A ∩ {1 / 2})
            (hA_meas.inter (measurableSet_singleton (1 / 2)))
            (Set.disjoint_sdiff_inter (s := A) (t := {1 / 2}))]
          have hzero : ∫⁻ t in A ∩ {1 / 2}, w t = 0 := by
            apply MeasureTheory.setLIntegral_measure_zero
            exact MeasureTheory.measure_mono_null Set.inter_subset_right Real.volume_singleton
          rw [hzero, add_zero]
        have hI_R : ∫⁻ t in I,
              (Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2))).indicator
                (fun _ => (1 : ENNReal)) u * w t = ∫⁻ t in A, w t := by
          rw [MeasureTheory.setLIntegral_congr_fun hI_meas (fun t _ => hFR t)]
          rw [MeasureTheory.setLIntegral_indicator hA_meas w]
          have hAI : A ∩ I = A \ {1 / 2} := by
            rw [Set.inter_comm]
            exact hIcap
          rw [hAI, ← hA_int_eq]
        have hvolE : volume E = volume (I ∩ A) := by
          dsimp [E, I, A]
          exact volume_sawtooth_sublevel_eq
        have hvol_le : volume E ≤ volume A := by
          rw [hvolE]
          exact MeasureTheory.measure_mono Set.inter_subset_right
        have hbathtub := setLIntegral_rpow_abs_le_of_volume_le hp1 hR_nonneg hE_meas hvol_le
        rw [hI_L, hI_R]
        exact hbathtub
      · have hRgt : (1 / 2 : ℝ) < R := lt_of_not_ge hRle
        have hFL : ∀ θ ∈ I,
            (Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2))).indicator
              (fun _ => (1 : ENNReal)) u * w θ = w θ := by
          intro θ _
          have habs : |sawtooth ξ θ| ≤ R := le_trans (abs_sawtooth_le_half ξ θ) (le_of_lt hRgt)
          have hle : u ≤ Real.exp (-a * (sawtooth ξ θ) ^ 2) := (hexp_iff _).mpr habs
          have hmem : u ∈ Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2)) :=
            ⟨hu_pos, hle⟩
          rw [Set.indicator_of_mem hmem, one_mul]
        have hFR : ∀ t ∈ I,
            (Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2))).indicator
              (fun _ => (1 : ENNReal)) u * w t = w t := by
          intro t ht
          have ht' : -(1 / 2 : ℝ) ≤ t ∧ t < (1 / 2 : ℝ) := ht
          have habs : |t| ≤ (1 / 2 : ℝ) :=
            abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
          have habsR : |t| ≤ R := le_trans habs (le_of_lt hRgt)
          have hle : u ≤ Real.exp (-a * t ^ 2) := (hexp_iff t).mpr habsR
          have hmem : u ∈ Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2)) := ⟨hu_pos, hle⟩
          rw [Set.indicator_of_mem hmem, one_mul]
        have hL : ∫⁻ θ in I,
              (Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2))).indicator
                (fun _ => (1 : ENNReal)) u * w θ = ∫⁻ θ in I, w θ :=
          MeasureTheory.setLIntegral_congr_fun hI_meas hFL
        have hR : ∫⁻ t in I,
              (Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2))).indicator
                (fun _ => (1 : ENNReal)) u * w t = ∫⁻ t in I, w t :=
          MeasureTheory.setLIntegral_congr_fun hI_meas hFR
        rw [hL, hR]
    · have hu1' : (1 : ℝ) < u := lt_of_not_ge hu1
      have hzeroL : ∀ θ : ℝ,
          (Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2))).indicator
            (fun _ => (1 : ENNReal)) u * w θ = 0 := by
        intro θ
        have hle1 : Real.exp (-a * (sawtooth ξ θ) ^ 2) ≤ 1 :=
          exp_neg_mul_sq_le_one ha _
        have hnot : u ∉ Set.Ioc (0 : ℝ) (Real.exp (-a * (sawtooth ξ θ) ^ 2)) :=
          fun h => not_le_of_gt hu1' (le_trans h.2 hle1)
        rw [Set.indicator_of_notMem hnot, zero_mul]
      have hzeroR : ∀ t : ℝ,
          (Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2))).indicator
            (fun _ => (1 : ENNReal)) u * w t = 0 := by
        intro t
        have hle1 : Real.exp (-a * t ^ 2) ≤ 1 := exp_neg_mul_sq_le_one ha t
        have hnot : u ∉ Set.Ioc (0 : ℝ) (Real.exp (-a * t ^ 2)) :=
          fun h => not_le_of_gt hu1' (le_trans h.2 hle1)
        rw [Set.indicator_of_notMem hnot, zero_mul]
      rw [MeasureTheory.lintegral_congr hzeroL, MeasureTheory.lintegral_congr hzeroR]

private lemma measurableSet_prod_Ioc {G : ℝ → ℝ} (hG : Measurable G) :
    MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (G q.1)} := by
  have h1 : MeasurableSet {q : ℝ × ℝ | (0 : ℝ) < q.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h2 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ G q.1} :=
    measurableSet_le measurable_snd (hG.comp measurable_fst)
  convert h1.inter h2 using 1
  ext q
  simp [Set.mem_Ioc]

private lemma setLIntegral_sawtooth_exp_le {a p : ℝ} (ha : 0 < a) (hp1 : p < 1) (ξ : ℝ) :
    ∫⁻ θ in Set.Ico (-(1/2 : ℝ)) (1/2),
      ENNReal.ofReal (Real.exp (-a * (sawtooth ξ θ) ^ 2) * |θ| ^ (p - 1)) ≤
    ∫⁻ t in Set.Ico (-(1/2 : ℝ)) (1/2),
      ENNReal.ofReal (Real.exp (-a * t ^ 2) * |t| ^ (p - 1)) := by
  let I : Set ℝ := Set.Ico (-(1/2 : ℝ)) (1/2)
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  have hw_meas : Measurable w := by measurability
  let G : ℝ → ℝ := fun θ => Real.exp (-a * (sawtooth ξ θ) ^ 2)
  let G0 : ℝ → ℝ := fun t => Real.exp (-a * t ^ 2)
  have hG_meas : Measurable G := by
    dsimp [G]
    exact measurable_exp_sawtooth a ξ
  have hG0_meas : Measurable G0 := by
    dsimp [G0]
    exact measurable_exp_sq a
  have hG_pos : ∀ θ, 0 < G θ := fun θ => Real.exp_pos _
  have hG0_pos : ∀ t, 0 < G0 t := fun t => Real.exp_pos _
  have hfac : ∀ θ : ℝ,
      ENNReal.ofReal (G θ * |θ| ^ (p - 1)) = ENNReal.ofReal (G θ) * w θ := by
    intro θ
    rw [ENNReal.ofReal_mul (le_of_lt (hG_pos θ))]
  have hfac0 : ∀ t : ℝ,
      ENNReal.ofReal (G0 t * |t| ^ (p - 1)) = ENNReal.ofReal (G0 t) * w t := by
    intro t
    rw [ENNReal.ofReal_mul (le_of_lt (hG0_pos t))]
  have hlayer : ∀ θ : ℝ, ENNReal.ofReal (G θ) =
      ∫⁻ u : ℝ, (Set.Ioc (0 : ℝ) (G θ)).indicator (fun _ => (1 : ENNReal)) u :=
    fun θ => ofReal_eq_lintegral_indicator_Ioc (G θ)
  have hlayer0 : ∀ t : ℝ, ENNReal.ofReal (G0 t) =
      ∫⁻ u : ℝ, (Set.Ioc (0 : ℝ) (G0 t)).indicator (fun _ => (1 : ENNReal)) u :=
    fun t => ofReal_eq_lintegral_indicator_Ioc (G0 t)
  have hin_single : ∀ c : ℝ, Measurable
      (fun u : ℝ => (Set.Ioc (0 : ℝ) c).indicator (fun _ => (1 : ENNReal)) u) := by
    intro c
    exact (measurable_const (a := (1 : ENNReal))).indicator measurableSet_Ioc
  let F : ℝ → ℝ → ENNReal := fun θ u =>
    (Set.Ioc (0 : ℝ) (G θ)).indicator (fun _ => (1 : ENNReal)) u * w θ
  let F0 : ℝ → ℝ → ENNReal := fun t u =>
    (Set.Ioc (0 : ℝ) (G0 t)).indicator (fun _ => (1 : ENNReal)) u * w t
  have hF_meas : Measurable (Function.uncurry F) := by
    have h : Measurable (fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (G q.1)}).indicator
          (fun _ => (1 : ENNReal)) q * w q.1) :=
      ((measurable_const (a := (1 : ENNReal))).indicator (measurableSet_prod_Ioc hG_meas)).mul
        (hw_meas.comp measurable_fst)
    have hF_eq : Function.uncurry F = fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (G q.1)}).indicator
          (fun _ => (1 : ENNReal)) q * w q.1 := by
      funext q
      rcases q with ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, F, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioc]
    rw [hF_eq]
    exact h
  have hF0_meas : Measurable (Function.uncurry F0) := by
    have h : Measurable (fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (G0 q.1)}).indicator
          (fun _ => (1 : ENNReal)) q * w q.1) :=
      ((measurable_const (a := (1 : ENNReal))).indicator (measurableSet_prod_Ioc hG0_meas)).mul
        (hw_meas.comp measurable_fst)
    have hF0_eq : Function.uncurry F0 = fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (G0 q.1)}).indicator
          (fun _ => (1 : ENNReal)) q * w q.1 := by
      funext q
      rcases q with ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, F0, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioc]
    rw [hF0_eq]
    exact h
  calc
    ∫⁻ θ in I, ENNReal.ofReal (G θ * |θ| ^ (p - 1))
        = ∫⁻ θ in I, ENNReal.ofReal (G θ) * w θ := by
            apply MeasureTheory.lintegral_congr
            intro θ
            exact hfac θ
    _ = ∫⁻ θ in I, (∫⁻ u : ℝ,
          (Set.Ioc (0 : ℝ) (G θ)).indicator (fun _ => (1 : ENNReal)) u) * w θ := by
            apply MeasureTheory.lintegral_congr
            intro θ
            rw [hlayer θ]
    _ = ∫⁻ θ in I, ∫⁻ u : ℝ, F θ u := by
            apply MeasureTheory.lintegral_congr
            intro θ
            exact (MeasureTheory.lintegral_mul_const (w θ) (hin_single (G θ))).symm
    _ = ∫⁻ u : ℝ, ∫⁻ θ in I, F θ u := by
            exact MeasureTheory.lintegral_lintegral_swap (μ := volume.restrict I) (ν := volume)
              (f := F) hF_meas.aemeasurable
    _ ≤ ∫⁻ u : ℝ, ∫⁻ t in I, F0 t u := by
            apply MeasureTheory.lintegral_mono
            intro u
            exact lintegral_sawtooth_indicator_le ha hp1 ξ u
    _ = ∫⁻ t in I, ∫⁻ u : ℝ, F0 t u := by
            exact (MeasureTheory.lintegral_lintegral_swap (μ := volume.restrict I) (ν := volume)
              (f := F0) hF0_meas.aemeasurable).symm
    _ = ∫⁻ t in I, ENNReal.ofReal (G0 t) * w t := by
            apply MeasureTheory.lintegral_congr
            intro t
            rw [MeasureTheory.lintegral_mul_const (w t) (hin_single (G0 t)), hlayer0 t]
    _ = ∫⁻ t in I, ENNReal.ofReal (G0 t * |t| ^ (p - 1)) := by
            apply MeasureTheory.lintegral_congr
            intro t
            exact (hfac0 t).symm

private lemma integral_exp_neg_mul_sq_abs_rpow {a p : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ t : ℝ, Real.exp (-a * t ^ 2) * |t| ^ (p - 1) =
      a ^ (-(p / 2)) * Real.Gamma (p / 2) := by
  let y0 : ℝ := p * Real.pi / a
  have hy0 : 0 < y0 := by dsimp [y0]; positivity
  have hcongr_fun : ∀ t : ℝ,
      (y0 ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t ^ 2 / y0)) ^ p * |t| ^ (p - 1) =
        y0 ^ (-(p / 2)) * (Real.exp (-a * t ^ 2) * |t| ^ (p - 1)) := by
    intro t
    have hA : 0 ≤ y0 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hy0.le _
    have hB : 0 ≤ Real.exp (-Real.pi * t ^ 2 / y0) := (Real.exp_pos _).le
    rw [Real.mul_rpow hA hB]
    have hpow1 : (y0 ^ (-(1 / 2 : ℝ))) ^ p = y0 ^ (-(p / 2)) := by
      rw [← Real.rpow_mul hy0.le]
      congr 1
      ring
    have hpow2 : (Real.exp (-Real.pi * t ^ 2 / y0)) ^ p = Real.exp (-a * t ^ 2) := by
      rw [exp_rpow_eq_exp_mul]
      congr 1
      dsimp [y0]
      field_simp [ha.ne', hp0.ne', Real.pi_ne_zero]
    rw [hpow1, hpow2]
    ring
  have h := integral_gaussian_rpow_abs_sub_one (y := y0) (p := p) hy0 hp0 hp1
  have hleft : ∫ t : ℝ, (y0 ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * t ^ 2 / y0)) ^ p * |t| ^ (p - 1) =
      y0 ^ (-(p / 2)) * ∫ t : ℝ, Real.exp (-a * t ^ 2) * |t| ^ (p - 1) := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hcongr_fun)]
    rw [MeasureTheory.integral_const_mul]
  rw [hleft] at h
  have hpow_zero : y0 ^ (-(p / 2)) * y0 ^ (p / 2) = 1 := by
    rw [← Real.rpow_add hy0]
    norm_num
  have hpow_eq : y0 ^ (p / 2) * (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) =
      a ^ (-(p / 2)) * Real.Gamma (p / 2) := by
    have hpπ_pos : 0 < p * Real.pi := mul_pos hp0 Real.pi_pos
    have h1 : y0 ^ (p / 2) = (p * Real.pi) ^ (p / 2) / a ^ (p / 2) := by
      dsimp [y0]
      exact Real.div_rpow hpπ_pos.le ha.le (p / 2)
    rw [h1, Real.rpow_neg ha.le]
    have hπne : (p * Real.pi) ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hpπ_pos _).ne'
    have hane : a ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    field_simp [hπne, hane]
  calc
    ∫ t : ℝ, Real.exp (-a * t ^ 2) * |t| ^ (p - 1)
        = (y0 ^ (-(p / 2)) * y0 ^ (p / 2)) *
            ∫ t : ℝ, Real.exp (-a * t ^ 2) * |t| ^ (p - 1) := by
            rw [hpow_zero, one_mul]
    _ = y0 ^ (p / 2) * (y0 ^ (-(p / 2)) *
            ∫ t : ℝ, Real.exp (-a * t ^ 2) * |t| ^ (p - 1)) := by ring
    _ = y0 ^ (p / 2) * (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) := by rw [h]
    _ = a ^ (-(p / 2)) * Real.Gamma (p / 2) := hpow_eq

private lemma lintegral_exp_neg_mul_sq_abs_rpow {a p : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-a * t ^ 2) * |t| ^ (p - 1)) =
      ENNReal.ofReal (a ^ (-(p / 2)) * Real.Gamma (p / 2)) := by
  have hf_int : Integrable (fun t : ℝ => Real.exp (-a * t ^ 2) * |t| ^ (p - 1)) volume := by
    have h := integrable_abs_rpow_mul_exp_neg_mul_sq (s := p - 1) (b := a) ha (by linarith)
    simpa [mul_comm] using h
  have hf_nn : 0 ≤ᵐ[volume] fun t : ℝ => Real.exp (-a * t ^ 2) * |t| ^ (p - 1) := by
    filter_upwards with t
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg t) _)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  rw [integral_exp_neg_mul_sq_abs_rpow ha hp0 hp1]

theorem periodicGaussian1D_weighted_lp_le {y p : ℝ} (hy : 0 < y) (hp0 : 0 < p) (hp1 : p < 1)
    (ξ : ℝ) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1) ≤
      lpGaussianConst p := by
  by_cases hyl : (5 / 4 : ℝ) ≤ y
  · simpa [periodicGaussian1D, lpGaussianConst] using
      ExactGaussianLargeY.periodicGaussian1D_weighted_lp_le_large_y hyl hp0 hp1 ξ
  · have hy1 : y ≤ 5 / 4 := le_of_not_ge hyl
    have hcenter := ExactGaussianSmallY.periodicGaussian1D_weighted_lp_le_center hy hp0 hp1 ξ
    have hzero := ExactGaussianSmallYCore.periodicGaussian1D_weighted_lp_le_small_y_zero
      hy hy1 hp0 hp1
    exact le_trans (by simpa [periodicGaussian1D] using hcenter)
      (by simpa [lpGaussianConst] using hzero)

/-! ## One-dimensional Fourier bound for the diagonal Gaussian atom -/

private lemma fourier1d_complete_square (y c ξ θ : ℝ) (z : ℤ) :
    Complex.exp (-(Real.pi : ℂ) * ((y * ((z : ℝ) - c) ^ 2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((((z : ℝ) - c) * ξ : ℝ) : ℂ)) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((z : ℝ) * θ : ℂ))
    =
    Complex.exp (-(Real.pi : ℂ) * ((y * c ^ 2 : ℝ) : ℂ) -
      2 * (Real.pi : ℂ) * Complex.I * ((c * ξ : ℝ) : ℂ)) *
    Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (z : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * ((y : ℂ) * (c : ℂ) + Complex.I * ((ξ - θ : ℝ) : ℂ)) * (z : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

private lemma fourier1d_exponent_eq {y : ℝ} (hy : 0 < y) (c ξ θ : ℝ) (m : ℤ) :
    ((-(Real.pi : ℂ) * ((y * c ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((c * ξ : ℝ) : ℂ)) +
      (-(Real.pi : ℂ) / (y : ℂ) *
        ((m : ℂ) + Complex.I * ((y : ℂ) * (c : ℂ) + Complex.I * ((ξ - θ : ℝ) : ℂ))) ^ 2))
    = (((-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y : ℝ)) : ℂ) +
        Complex.I * (((-2 * Real.pi * (c * ξ) - 2 * Real.pi * (θ - ξ + (m : ℝ)) * c : ℝ)) : ℂ) := by
  have hW : ((m : ℂ) + Complex.I * ((y : ℂ) * (c : ℂ) + Complex.I * ((ξ - θ : ℝ) : ℂ))) =
      (((θ - ξ + (m : ℝ)) : ℝ) : ℂ) + Complex.I * ((y * c : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hdiv : -(Real.pi : ℂ) / (y : ℂ) = ((-(Real.pi / y) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hW, hdiv]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp
  ring

private lemma fourier1d_term_norm {y : ℝ} (hy : 0 < y) (c ξ θ : ℝ) (m : ℤ) :
    ‖Complex.exp (-(Real.pi : ℂ) * ((y * c ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((c * ξ : ℝ) : ℂ)) *
      ((Real.sqrt y : ℂ)⁻¹ *
        Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
          ((m : ℂ) + Complex.I * ((y : ℂ) * (c : ℂ) + Complex.I * ((ξ - θ : ℝ) : ℂ))) ^ 2))‖
    = (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y) := by
  let D : ℂ := -(Real.pi : ℂ) * ((y * c ^ 2 : ℝ) : ℂ) -
    2 * (Real.pi : ℂ) * Complex.I * ((c * ξ : ℝ) : ℂ)
  let W : ℂ := -(Real.pi : ℂ) / (y : ℂ) *
    ((m : ℂ) + Complex.I * ((y : ℂ) * (c : ℂ) + Complex.I * ((ξ - θ : ℝ) : ℂ))) ^ 2
  have hDW : D + W =
      (((-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y : ℝ)) : ℂ) +
        Complex.I * (((-2 * Real.pi * (c * ξ) - 2 * Real.pi * (θ - ξ + (m : ℝ)) * c : ℝ)) : ℂ) := by
    simpa [D, W] using fourier1d_exponent_eq hy c ξ θ m
  have hre : (D + W).re = -Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y := by
    rw [hDW]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hrew : Complex.exp D * ((Real.sqrt y : ℂ)⁻¹ * Complex.exp W)
      = (Real.sqrt y : ℂ)⁻¹ * Complex.exp (D + W) := by
    calc Complex.exp D * ((Real.sqrt y : ℂ)⁻¹ * Complex.exp W)
        = (Real.sqrt y : ℂ)⁻¹ * (Complex.exp D * Complex.exp W) := by ring
      _ = (Real.sqrt y : ℂ)⁻¹ * Complex.exp (D + W) := by rw [← Complex.exp_add]
  have hsqrtpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsqrtnorm : ‖(Real.sqrt y : ℂ)⁻¹‖ = (Real.sqrt y)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrtpos]
  change ‖Complex.exp D * ((Real.sqrt y : ℂ)⁻¹ * Complex.exp W)‖ = _
  rw [hrew, norm_mul, hsqrtnorm, Complex.norm_exp, hre]

theorem complexDiagAtom_1d_fourier_norm_le {y : ℝ} (hy : 0 < y) (c ξ θ : ℝ) :
    ‖∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) * ((y * ((z : ℝ) - c) ^ 2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((((z : ℝ) - c) * ξ : ℝ) : ℂ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((z : ℝ) * θ : ℂ))‖
    ≤ periodicGaussian1D y ξ θ := by
  let b : ℂ := (y : ℂ) * (c : ℂ) + Complex.I * ((ξ - θ : ℝ) : ℂ)
  let D : ℂ := -(Real.pi : ℂ) * ((y * c ^ 2 : ℝ) : ℂ) -
    2 * (Real.pi : ℂ) * Complex.I * ((c * ξ : ℝ) : ℂ)
  have hterm1 : ∀ z : ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((y * ((z : ℝ) - c) ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((((z : ℝ) - c) * ξ : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((z : ℝ) * θ : ℂ))
      = Complex.exp D *
        Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (z : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * b * (z : ℂ)) := by
    intro z
    simpa [D, b] using fourier1d_complete_square y c ξ θ z
  have hstep1 : (∑' z : ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((y * ((z : ℝ) - c) ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((((z : ℝ) - c) * ξ : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((z : ℝ) * θ : ℂ))) =
      Complex.exp D *
        (∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (z : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * b * (z : ℂ))) := by
    rw [tsum_congr hterm1, tsum_mul_left]
  have hyC : 0 < (y : ℂ).re := by simpa using hy
  have htheta := Complex.tsum_exp_neg_quadratic (a := (y : ℂ)) hyC b
  have hstep2 : (∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (z : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * b * (z : ℂ))) =
      1 / (y : ℂ) ^ (1 / 2 : ℂ) *
        ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
          ((m : ℂ) + Complex.I * b) ^ 2) := htheta
  rw [hstep1, hstep2, inv_cpow_half_of_pos hy]
  let g : ℤ → ℂ := fun m =>
    Complex.exp D * ((Real.sqrt y : ℂ)⁻¹ *
      Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2))
  have hpull : Complex.exp D * ((Real.sqrt y : ℂ)⁻¹ *
      ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2))
      = ∑' m : ℤ, g m := by
    rw [← tsum_mul_left, ← tsum_mul_left]
  rw [hpull]
  have hg_norm : ∀ m : ℤ, ‖g m‖ =
      (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y) := by
    intro m
    simpa [g, b, D] using fourier1d_term_norm hy c ξ θ m
  have hsumm_exp : Summable (fun m : ℤ =>
      Real.exp (-(Real.pi / y) * ((m : ℝ) - (ξ - θ)) ^ 2)) :=
    summable_shifted_gaussian (div_pos Real.pi_pos hy) (ξ - θ)
  have hsumm_rhs : Summable (fun m : ℤ =>
      (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y)) := by
    refine hsumm_exp.mul_left (Real.sqrt y)⁻¹ |>.congr ?_
    intro m
    congr 1
    have harg : -(Real.pi / y) * ((m : ℝ) - (ξ - θ)) ^ 2 =
        -Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y := by
      field_simp [hy.ne']
      ring
    exact congrArg Real.exp harg
  have hsumm_norm : Summable (fun m : ℤ => ‖g m‖) := by
    refine hsumm_rhs.congr ?_
    intro m
    exact (hg_norm m).symm
  calc ‖∑' m : ℤ, g m‖
      ≤ ∑' m : ℤ, ‖g m‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ = ∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y) := by
        apply tsum_congr
        intro m
        exact hg_norm m
    _ = periodicGaussian1D y ξ θ := rfl

/-! ## One-dimensional Dirichlet weighted `L^p` lower bound -/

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

private lemma sin_pi_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.pi * u * (1 - u) ≤ Real.sin (Real.pi * u) := by
  have hπu : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
  have hsin := Real.sin_ge_sub_cube (x := Real.pi * u) hπu
  have hpi2 := pi_sq_lt_twelve
  have hpi2u : Real.pi ^ 2 * u ≤ 6 := by
    nlinarith [hpi2, hu1, hu0, Real.pi_pos]
  have hpi2u2 : Real.pi ^ 2 * u ^ 2 ≤ 6 * u := by
    have := mul_le_mul_of_nonneg_right hpi2u hu0
    nlinarith
  have h1 : (Real.pi * u) ^ 3 / 6 ≤ Real.pi * u * u := by
    have hmul := mul_le_mul_of_nonneg_left hpi2u2 hπu
    nlinarith
  nlinarith [hsin, h1]

private lemma sin_pi_mul_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.pi * u * (1 - u) ≤ Real.sin (Real.pi * u) := by
  rcases le_total u (1 / 2) with h | h
  · exact sin_pi_ge_half hu0 h
  · have hv0 : 0 ≤ 1 - u := by linarith
    have hv1 : 1 - u ≤ 1 / 2 := by linarith
    have h' := sin_pi_ge_half (u := 1 - u) hv0 hv1
    have hs : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
      have harg : Real.pi * u = Real.pi - Real.pi * (1 - u) := by ring
      rw [harg, Real.sin_pi_sub]
    rw [hs]
    convert h' using 1
    ring

private lemma two_mul_le_sin_pi_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have h := Real.mul_le_sin (x := Real.pi * u)
    (mul_nonneg Real.pi_pos.le hu0) (by nlinarith [Real.pi_pos, hu1])
  have harg : 2 / Real.pi * (Real.pi * u) = 2 * u := by
    field_simp [Real.pi_ne_zero]
  rwa [harg] at h

private lemma two_mul_one_sub_le_sin_pi {u : ℝ} (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1) :
    2 * (1 - u) ≤ Real.sin (Real.pi * u) := by
  have hv0 : 0 ≤ 1 - u := by linarith
  have hv1 : 1 - u ≤ 1 / 2 := by linarith
  have h := two_mul_le_sin_pi_half (u := 1 - u) hv0 hv1
  have hs : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
    have harg : Real.pi * u = Real.pi - Real.pi * (1 - u) := by ring
    rw [harg, Real.sin_pi_sub]
  rw [hs]
  exact h

private lemma one_sub_rpow_chord_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    1 - 2 * (1 - (1 / 2 : ℝ) ^ p) * u ≤ (1 - u) ^ p := by
  have hconc := Real.concaveOn_rpow hp0.le hp1.le
  have hx : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have hy : (1 / 2 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have ha : 0 ≤ 1 - 2 * u := by linarith
  have hb : 0 ≤ 2 * u := by linarith
  have hab : (1 - 2 * u) + (2 * u) = 1 := by ring
  have h := hconc.2 hx hy ha hb hab
  simp only [smul_eq_mul, Real.one_rpow] at h
  have hR : (1 - 2 * u) * 1 + 2 * u * (1 / 2 : ℝ) = 1 - u := by ring
  rw [hR] at h
  calc 1 - 2 * (1 - (1 / 2 : ℝ) ^ p) * u
      = (1 - 2 * u) * 1 + 2 * u * (1 / 2 : ℝ) ^ p := by ring
    _ ≤ (1 - u) ^ p := h

private lemma two_mul_half_rpow_eq {p : ℝ} :
    (2 : ℝ) * (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (1 - p) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  calc (2 : ℝ) * (1 / 2 : ℝ) ^ p
      = 2 * ((2 : ℝ) ^ p)⁻¹ := by
          rw [one_div, Real.inv_rpow h2.le]
    _ = 2 / (2 : ℝ) ^ p := by rw [div_eq_mul_inv]
    _ = (2 : ℝ) ^ (1 - p) := by
          rw [Real.rpow_sub h2 (1 : ℝ) p, Real.rpow_one]

private lemma two_pow_one_sub_mul_one_sub_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u : ℝ}
    (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1) :
    (2 : ℝ) ^ (1 - p) * (1 - u) ≤ (1 - u) ^ p := by
  have hconc := Real.concaveOn_rpow hp0.le hp1.le
  have hx : (1 / 2 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have hy : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have ha : 0 ≤ 2 * (1 - u) := by linarith
  have hb : 0 ≤ 2 * u - 1 := by linarith
  have hab : 2 * (1 - u) + (2 * u - 1) = 1 := by ring
  have h := hconc.2 hx hy ha hb hab
  have h0p : (0 : ℝ) ^ p = 0 := Real.zero_rpow (ne_of_gt hp0)
  simp only [smul_eq_mul, h0p, mul_zero, add_zero] at h
  have hR : 2 * (1 - u) * (1 / 2 : ℝ) = 1 - u := by ring
  rw [hR] at h
  calc (2 : ℝ) ^ (1 - p) * (1 - u)
      = (2 * (1 / 2 : ℝ) ^ p) * (1 - u) := by rw [two_mul_half_rpow_eq]
    _ = 2 * (1 - u) * (1 / 2 : ℝ) ^ p := by ring
    _ ≤ (1 - u) ^ p := h

theorem dirichlet_weighted_lp_ge {B : ℕ} (hB : 2 ≤ B) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    lpDirichletLower B p ≤
      ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) := by
  simpa [lpDirichletLower, dirichletKernelC, SharpDirichletWeightedLp.dirichletKernelC] using
    SharpDirichletWeightedLp.dirichlet_weighted_lp_sharp_ge hB hp0 hp1

theorem lpDirichletLower_ge_log_eulerMascheroni {B : ℕ} (hB : 2 ≤ B) {p : ℝ} (hp0 : 0 < p) :
    lpMainLobeBound p +
      (2 * lpWallisArch p / Real.pi ^ p) *
        (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2) ≤
      lpDirichletLower B p :=
  SharpDirichletWeightedLp.lpDirichletLowerSharp_ge_log_eulerMascheroni hB hp0

theorem lpDirichletLower_ge_log_neg_one_eighth {B : ℕ} (hB : 2 ≤ B) {p : ℝ} (hp0 : 0 < p) :
    lpMainLobeBound p +
      (2 * lpWallisArch p / Real.pi ^ p) *
        (Real.log (B / 2 : ℕ) - (1 / 8 : ℝ)) ≤
      lpDirichletLower B p :=
  SharpDirichletWeightedLp.lpDirichletLowerSharp_ge_log_neg_one_eighth hB hp0

theorem lpDirichletLower_ge_log_half {B : ℕ} (hB : 2 ≤ B) {p : ℝ} (hp0 : 0 < p) :
    lpMainLobeBound p +
      (2 * lpWallisArch p / Real.pi ^ p) *
        (Real.log (B / 2 : ℕ) + -(1 / 2 : ℝ)) ≤
      lpDirichletLower B p := by
  have h1 := lpDirichletLower_ge_log_neg_one_eighth (B := B) hB (p := p) hp0
  have hW : 0 ≤ lpWallisArch p := (SharpDirichletWeightedLp.lpWallisArch_pos hp0).le
  have hpi : (0 : ℝ) < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos p
  have hcoef : 0 ≤ 2 * lpWallisArch p / Real.pi ^ p :=
    div_nonneg (mul_nonneg (by norm_num) hW) hpi.le
  have hle : Real.log (B / 2 : ℕ) + -(1 / 2 : ℝ) ≤ Real.log (B / 2 : ℕ) - (1 / 8 : ℝ) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle hcoef
  linarith [h1, hmul]

/-! ## Section 2.3: Complex diagonal weighted `L^p` core -/

private lemma complexDiagAtom_eq_prod {D : ℕ} (y c ξ : Fin D → ℝ) (z : Fin D → ℝ) :
    complexDiagAtom y c ξ z =
      ∏ r : Fin D,
        Complex.exp (-(Real.pi : ℂ) * ((y r * (z r - c r) ^ 2 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (((z r - c r) * ξ r : ℝ) : ℂ)) := by
  unfold complexDiagAtom
  rw [← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma summable_one_dim_shifted_gaussian {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun n : ℤ => Real.exp (-a * ((n : ℝ) - c) ^ 2)) := by
  let b : ℝ := a / 2
  have hb : 0 < b := by dsimp [b]; linarith
  let r : ℝ := Real.exp (-b)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_lt_one hr0 hr1
  let C : ℝ := Real.exp (a * c ^ 2)
  have hgeomC : Summable (fun k : ℕ => C * r ^ k) := hgeom.mul_left C
  have hgeomC' : Summable (fun k : ℕ => C * r ^ (k + 1)) := by
    have h := hgeom.mul_left (C * r)
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
  have hreal_bound : ∀ x : ℝ, -a * (x - c) ^ 2 ≤ a * c ^ 2 - b * x ^ 2 := by
    intro x
    have hsq : 0 ≤ (x - 2 * c) ^ 2 := sq_nonneg _
    have hquad : x ^ 2 / 2 - c ^ 2 ≤ (x - c) ^ 2 := by nlinarith
    have hmul : a * (x ^ 2 / 2 - c ^ 2) ≤ a * (x - c) ^ 2 :=
      mul_le_mul_of_nonneg_left hquad ha.le
    dsimp [b]
    nlinarith
  have hle_sq : ∀ k : ℕ, (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        exact_mod_cast this
      nlinarith
  have hrpow : ∀ k : ℕ, r ^ k = Real.exp ((k : ℝ) * (-b)) := by
    intro k
    dsimp [r]
    rw [← Real.exp_nat_mul]
  have hbound_nat : ∀ k : ℕ,
      Real.exp (-a * (((k : ℕ) : ℝ) - c) ^ 2) ≤ C * r ^ k := by
    intro k
    have h1 := hreal_bound (k : ℝ)
    have h2 : a * c ^ 2 - b * (k : ℝ) ^ 2 ≤ a * c ^ 2 - b * (k : ℝ) := by
      nlinarith [hle_sq k, hb]
    have harg : -a * (((k : ℕ) : ℝ) - c) ^ 2 ≤ a * c ^ 2 + (k : ℝ) * (-b) := by
      have := le_trans h1 h2
      linarith
    calc Real.exp (-a * (((k : ℕ) : ℝ) - c) ^ 2)
        ≤ Real.exp (a * c ^ 2 + (k : ℝ) * (-b)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (a * c ^ 2) * Real.exp ((k : ℝ) * (-b)) := Real.exp_add _ _
      _ = C * r ^ k := by dsimp [C]; rw [← hrpow k]
  have hbound_neg : ∀ k : ℕ,
      Real.exp (-a * (((-(k + 1) : ℤ) : ℝ) - c) ^ 2) ≤ C * r ^ (k + 1) := by
    intro k
    have hx : (((-(k + 1) : ℤ) : ℝ)) = -(((k + 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hx]
    set j : ℕ := k + 1
    have h1 := hreal_bound (-(j : ℝ))
    have hsqj : ((-(j : ℝ)) ^ 2) = (j : ℝ) ^ 2 := by ring
    rw [hsqj] at h1
    have h2 : a * c ^ 2 - b * (j : ℝ) ^ 2 ≤ a * c ^ 2 - b * (j : ℝ) := by
      nlinarith [hle_sq j, hb]
    have harg : -a * (-(j : ℝ) - c) ^ 2 ≤ a * c ^ 2 + (j : ℝ) * (-b) := by
      have := le_trans h1 h2
      linarith
    calc Real.exp (-a * (-(j : ℝ) - c) ^ 2)
        ≤ Real.exp (a * c ^ 2 + (j : ℝ) * (-b)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (a * c ^ 2) * Real.exp ((j : ℝ) * (-b)) := Real.exp_add _ _
      _ = C * r ^ j := by dsimp [C]; rw [← hrpow j]
  apply Summable.of_nat_of_neg_add_one
  · exact Summable.of_norm_bounded hgeomC (fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hbound_nat k)
  · exact Summable.of_norm_bounded hgeomC' (fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hbound_neg k)

private lemma summable_fin_prod_of_summable {D : ℕ} {f : Fin D → ℤ → ℝ}
    (hf : ∀ i, Summable (f i)) (hnonneg : ∀ i n, 0 ≤ f i n) :
    Summable (fun z : Fin D → ℤ => ∏ i : Fin D, f i (z i)) := by
  revert f
  induction D with
  | zero =>
      intro f hf hnonneg
      exact Summable.of_finite
  | succ D ih =>
      intro f hf hnonneg
      let e : ℤ × (Fin D → ℤ) ≃ (Fin (D + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (D + 1) => ℤ)
      let g : (Fin D → ℤ) → ℝ := fun z => ∏ i : Fin D, f i.succ (z i)
      have hrest : Summable g :=
        ih (fun i => hf i.succ) (fun i n => hnonneg i.succ n)
      have hgn : ∀ z, 0 ≤ g z := fun z =>
        Finset.prod_nonneg (fun i _ => hnonneg i.succ (z i))
      have hpair : Summable (fun p : ℤ × (Fin D → ℤ) => f 0 p.1 * g p.2) :=
        Summable.mul_of_nonneg (hf 0) hrest (fun n => hnonneg 0 n) hgn
      have hcomp : Summable ((fun p : ℤ × (Fin D → ℤ) =>
          f 0 p.1 * g p.2) ∘ e.symm) :=
        hpair.comp_injective e.symm.injective
      have hfun : ((fun p : ℤ × (Fin D → ℤ) =>
          f 0 p.1 * g p.2) ∘ e.symm) =
          (fun z : Fin (D + 1) → ℤ => ∏ i : Fin (D + 1), f i (z i)) := by
        funext z
        dsimp [e, g]
        rw [Fin.consEquiv_symm_apply]
        simp [Fin.tail, Fin.prod_univ_succ]
      rw [← hfun]
      exact hcomp

private lemma norm_exp_neg_two_pi_I_mul_real (x : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
  rw [hre, Real.exp_zero]

private lemma norm_diagExp1D (y c ξ z : ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * ((y * (z - c) ^ 2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (((z - c) * ξ : ℝ) : ℂ))‖ =
      Real.exp (-(Real.pi * y) * (z - c) ^ 2) := by
  have harg : (-(Real.pi : ℂ) * ((y * (z - c) ^ 2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (((z - c) * ξ : ℝ) : ℂ)) =
      ((-(Real.pi * y) * (z - c) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * ((z - c) * ξ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, norm_exp_add_I_mul]

private lemma norm_complexDiagAtom {D : ℕ} (y c ξ : Fin D → ℝ) (z : Fin D → ℝ) :
    ‖complexDiagAtom y c ξ z‖ =
      ∏ r : Fin D, Real.exp (-(Real.pi * y r) * (z r - c r) ^ 2) := by
  rw [complexDiagAtom_eq_prod, norm_prod]
  apply Finset.prod_congr rfl
  intro r _
  exact norm_diagExp1D (y r) (c r) (ξ r) (z r)

private lemma summable_norm_complexDiagAtom {D : ℕ} {y : Fin D → ℝ} (hy : ∀ r, 0 < y r)
    (c ξ : Fin D → ℝ) :
    Summable (fun z : Fin D → ℤ =>
      ‖complexDiagAtom y c ξ (fun r => (z r : ℝ))‖) := by
  have hf : ∀ r : Fin D, Summable (fun n : ℤ =>
      Real.exp (-(Real.pi * y r) * ((n : ℝ) - c r) ^ 2)) :=
    fun r => summable_one_dim_shifted_gaussian (mul_pos Real.pi_pos (hy r)) (c r)
  have hnonneg : ∀ (r : Fin D) (n : ℤ),
      0 ≤ Real.exp (-(Real.pi * y r) * ((n : ℝ) - c r) ^ 2) :=
    fun r n => (Real.exp_pos _).le
  have hprod := summable_fin_prod_of_summable hf hnonneg
  refine hprod.congr (fun z => ?_)
  exact (norm_complexDiagAtom y c ξ (fun r => (z r : ℝ))).symm

private def diagTerm1D (y c ξ θ : ℝ) (z : ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * ((y * ((z : ℝ) - c) ^ 2 : ℝ) : ℂ) +
    2 * (Real.pi : ℂ) * Complex.I * ((((z : ℝ) - c) * ξ : ℝ) : ℂ)) *
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((z : ℝ) * θ : ℝ) : ℂ))

private lemma norm_diagTerm1D (y c ξ θ : ℝ) (z : ℤ) :
    ‖diagTerm1D y c ξ θ z‖ = Real.exp (-(Real.pi * y) * ((z : ℝ) - c) ^ 2) := by
  unfold diagTerm1D
  rw [norm_mul, norm_diagExp1D]
  rw [norm_exp_neg_two_pi_I_mul_real (((z : ℝ) * θ)), mul_one]

private lemma summable_norm_diagTerm1D {y : ℝ} (hy : 0 < y) (c ξ θ : ℝ) :
    Summable (fun z : ℤ => ‖diagTerm1D y c ξ θ z‖) := by
  refine (summable_one_dim_shifted_gaussian (mul_pos Real.pi_pos hy) c).congr ?_
  intro z
  rw [norm_diagTerm1D]

private lemma summable_diagTerm1D {y : ℝ} (hy : 0 < y) (c ξ θ : ℝ) :
    Summable (fun z : ℤ => diagTerm1D y c ξ θ z) :=
  Summable.of_norm (summable_norm_diagTerm1D hy c ξ θ)

private def quadTerm (a b : ℂ) (z : ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * a * (z : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (z : ℂ))

private lemma quadTerm_tsum_eq {y : ℝ} (hy : 0 < y) (b : ℂ) :
    (∑' z : ℤ, quadTerm (y : ℂ) b z) =
      1 / (y : ℂ) ^ (1 / 2 : ℂ) *
        ∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
          ((z : ℂ) + Complex.I * b) ^ 2) := by
  simpa [quadTerm] using Complex.tsum_exp_neg_quadratic (a := (y : ℂ))
    (by simpa using hy) b

private lemma diagTerm1D_eq_const_mul_quadTerm (y c ξ θ : ℝ) (z : ℤ) :
    diagTerm1D y c ξ θ z =
      Complex.exp (-((Real.pi * y * c ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((c * ξ : ℝ) : ℂ)) *
      quadTerm (y : ℂ) (((y * c : ℝ) : ℂ) + Complex.I * ((ξ - θ : ℝ) : ℂ)) z := by
  unfold diagTerm1D quadTerm
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma re_sq_add_I_mul (a b : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) ^ 2).re = a ^ 2 - b ^ 2 := by
  rw [sq, Complex.mul_re]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma add_I_mul_quad (y c δ : ℝ) (z : ℤ) :
    (z : ℂ) + Complex.I * (((y * c : ℝ) : ℂ) + Complex.I * (δ : ℂ)) =
      (((z : ℝ) - δ : ℝ) : ℂ) + Complex.I * ((y * c : ℝ) : ℂ) := by
  calc
    (z : ℂ) + Complex.I * (((y * c : ℝ) : ℂ) + Complex.I * (δ : ℂ))
        = (z : ℂ) + Complex.I * ((y * c : ℝ) : ℂ) +
            (Complex.I * Complex.I) * (δ : ℂ) := by ring
    _ = (z : ℂ) + Complex.I * ((y * c : ℝ) : ℂ) - (δ : ℂ) := by
          rw [Complex.I_mul_I]
          ring
    _ = (((z : ℝ) - δ : ℝ) : ℂ) + Complex.I * ((y * c : ℝ) : ℂ) := by
          push_cast
          ring

private lemma norm_quadDualTerm {y : ℝ} (hy : 0 < y) (c δ : ℝ) (z : ℤ) :
    ‖Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
      ((z : ℂ) + Complex.I * (((y * c : ℝ) : ℂ) + Complex.I * (δ : ℂ))) ^ 2)‖ =
      Real.exp (Real.pi * y * c ^ 2) *
        Real.exp (-(Real.pi / y) * ((z : ℝ) - δ) ^ 2) := by
  have hcoef : -(Real.pi : ℂ) / (y : ℂ) = ((-(Real.pi / y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_div]
    ring
  rw [add_I_mul_quad y c δ z, hcoef, Complex.norm_exp, Complex.re_ofReal_mul]
  rw [re_sq_add_I_mul]
  rw [← Real.exp_add]
  congr 1
  field_simp [hy.ne']
  ring

private lemma summable_norm_quadDualTerm {y : ℝ} (hy : 0 < y) (c δ : ℝ) :
    Summable (fun z : ℤ =>
      ‖Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
        ((z : ℂ) + Complex.I * (((y * c : ℝ) : ℂ) + Complex.I * (δ : ℂ))) ^ 2)‖) := by
  have h := (summable_one_dim_shifted_gaussian (div_pos Real.pi_pos hy) δ).mul_left
    (Real.exp (Real.pi * y * c ^ 2))
  refine h.congr ?_
  intro z
  rw [norm_quadDualTerm hy c δ z]

private lemma norm_tsum_diagTerm1D_le {y : ℝ} (hy : 0 < y) (c ξ θ : ℝ) :
    ‖(∑' z : ℤ, diagTerm1D y c ξ θ z)‖ ≤ periodicGaussian1D y ξ θ := by
  let δ : ℝ := ξ - θ
  let b : ℂ := ((y * c : ℝ) : ℂ) + Complex.I * (δ : ℂ)
  let C : ℂ := Complex.exp (-((Real.pi * y * c ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((c * ξ : ℝ) : ℂ))
  have htsum : (∑' z : ℤ, diagTerm1D y c ξ θ z) =
      C * (1 / (y : ℂ) ^ (1 / 2 : ℂ) *
        ∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
          ((z : ℂ) + Complex.I * b) ^ 2)) := by
    calc
      ∑' z : ℤ, diagTerm1D y c ξ θ z
          = ∑' z : ℤ, C * quadTerm (y : ℂ) b z := by
              apply tsum_congr
              intro z
              simpa [C, b, δ] using diagTerm1D_eq_const_mul_quadTerm y c ξ θ z
      _ = C * ∑' z : ℤ, quadTerm (y : ℂ) b z := by rw [tsum_mul_left]
      _ = C * (1 / (y : ℂ) ^ (1 / 2 : ℂ) *
          ∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
            ((z : ℂ) + Complex.I * b) ^ 2)) := by rw [quadTerm_tsum_eq hy b]
  have hnormC : ‖C‖ = Real.exp (-(Real.pi * y * c ^ 2)) := by
    dsimp [C]
    have harg : (-((Real.pi * y * c ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ((c * ξ : ℝ) : ℂ)) =
        ((-(Real.pi * y * c ^ 2) : ℝ) : ℂ) +
          Complex.I * ((-(2 * Real.pi * ((c * ξ))) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, norm_exp_add_I_mul]
  have hnormCpow : ‖1 / (y : ℂ) ^ (1 / 2 : ℂ)‖ = (Real.sqrt y)⁻¹ := by
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hre : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by norm_num
    rw [hre, ← Real.sqrt_eq_rpow]
    rw [one_div]
  have hsumNorm : Summable (fun z : ℤ =>
      ‖Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
        ((z : ℂ) + Complex.I * b) ^ 2)‖) := by
    simpa [b, δ] using summable_norm_quadDualTerm (y := y) hy c δ
  have hnormSum : ‖(∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
      ((z : ℂ) + Complex.I * b) ^ 2))‖ ≤
      Real.exp (Real.pi * y * c ^ 2) *
        ∑' z : ℤ, Real.exp (-(Real.pi / y) * ((z : ℝ) - δ) ^ 2) := by
    calc
      ‖(∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
          ((z : ℂ) + Complex.I * b) ^ 2))‖
          ≤ ∑' z : ℤ, ‖Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
              ((z : ℂ) + Complex.I * b) ^ 2)‖ :=
              norm_tsum_le_tsum_norm hsumNorm
      _ = ∑' z : ℤ, (Real.exp (Real.pi * y * c ^ 2) *
            Real.exp (-(Real.pi / y) * ((z : ℝ) - δ) ^ 2)) := by
              apply tsum_congr
              intro z
              simpa [b, δ] using norm_quadDualTerm (y := y) hy c δ z
      _ = Real.exp (Real.pi * y * c ^ 2) *
            ∑' z : ℤ, Real.exp (-(Real.pi / y) * ((z : ℝ) - δ) ^ 2) := by
              rw [tsum_mul_left]
  have hperiod : (∑' z : ℤ, Real.exp (-(Real.pi / y) * ((z : ℝ) - δ) ^ 2)) =
      ∑' m : ℤ, Real.exp (-Real.pi * (θ - ξ + m) ^ 2 / y) := by
    apply tsum_congr
    intro m
    congr 1
    dsimp [δ]
    field_simp [hy.ne']
    ring
  rw [htsum, norm_mul]
  calc
    ‖C‖ * ‖1 / (y : ℂ) ^ (1 / 2 : ℂ) *
        (∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
          ((z : ℂ) + Complex.I * b) ^ 2))‖
        = ‖C‖ * (‖1 / (y : ℂ) ^ (1 / 2 : ℂ)‖ *
            ‖(∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
              ((z : ℂ) + Complex.I * b) ^ 2))‖) := by
            rw [norm_mul]
    _ = Real.exp (-(Real.pi * y * c ^ 2)) * ((Real.sqrt y)⁻¹ *
          ‖(∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) / (y : ℂ) *
            ((z : ℂ) + Complex.I * b) ^ 2))‖) := by
            rw [hnormC, hnormCpow]
    _ ≤ Real.exp (-(Real.pi * y * c ^ 2)) * ((Real.sqrt y)⁻¹ *
          (Real.exp (Real.pi * y * c ^ 2) *
            ∑' z : ℤ, Real.exp (-(Real.pi / y) * ((z : ℝ) - δ) ^ 2))) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_left hnormSum (by positivity)
            · positivity
    _ = (Real.sqrt y)⁻¹ *
          ∑' z : ℤ, Real.exp (-(Real.pi / y) * ((z : ℝ) - δ) ^ 2) := by
            have hE : Real.exp (-(Real.pi * y * c ^ 2)) *
                Real.exp (Real.pi * y * c ^ 2) = 1 := by
              rw [← Real.exp_add]
              norm_num
            calc
              Real.exp (-(Real.pi * y * c ^ 2)) * ((Real.sqrt y)⁻¹ *
                  (Real.exp (Real.pi * y * c ^ 2) *
                    ∑' z : ℤ, Real.exp (-(Real.pi / y) * ((z : ℝ) - δ) ^ 2)))
                  = (Real.exp (-(Real.pi * y * c ^ 2)) *
                      Real.exp (Real.pi * y * c ^ 2)) *
                    ((Real.sqrt y)⁻¹ *
                      ∑' z : ℤ, Real.exp (-(Real.pi / y) * ((z : ℝ) - δ) ^ 2)) := by
                      ring
              _ = (Real.sqrt y)⁻¹ *
                    ∑' z : ℤ, Real.exp (-(Real.pi / y) * ((z : ℝ) - δ) ^ 2) := by
                      rw [hE, one_mul]
    _ = (Real.sqrt y)⁻¹ *
          ∑' m : ℤ, Real.exp (-Real.pi * (θ - ξ + m) ^ 2 / y) := by rw [hperiod]
    _ = periodicGaussian1D y ξ θ := by
          rw [periodicGaussian1D, tsum_mul_left]

private lemma tsum_fin_prod_norm {D : ℕ} {f : Fin D → ℤ → ℂ}
    (hf : ∀ r : Fin D, Summable (fun n : ℤ => ‖f r n‖)) :
    (∑' z : Fin D → ℤ, ∏ r : Fin D, f r (z r)) =
      ∏ r : Fin D, ∑' n : ℤ, f r n := by
  revert f
  induction D with
  | zero =>
      intro f hf
      simp
  | succ D ih =>
      intro f hf
      let e : ℤ × (Fin D → ℤ) ≃ (Fin (D + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (D + 1) => ℤ)
      let g : (Fin D → ℤ) → ℂ := fun z' => ∏ r : Fin D, f r.succ (z' r)
      have hgnorm : Summable (fun z' : Fin D → ℤ => ‖g z'‖) := by
        have hprod := summable_fin_prod_of_summable
          (f := fun (r : Fin D) (n : ℤ) => ‖f r.succ n‖)
          (fun r => hf r.succ) (fun r n => norm_nonneg _)
        refine hprod.congr (fun z' => ?_)
        dsimp [g]
        rw [norm_prod]
      have hpairNorm : Summable (fun p : ℤ × (Fin D → ℤ) =>
          ‖f 0 p.1‖ * ‖g p.2‖) :=
        Summable.mul_of_nonneg (hf 0) hgnorm (fun n => norm_nonneg _)
          (fun z' => norm_nonneg _)
      have hpairNorm' : Summable (fun p : ℤ × (Fin D → ℤ) =>
          ‖f 0 p.1 * g p.2‖) := by
        refine hpairNorm.congr (fun p => ?_)
        rw [norm_mul]
      have hpair : Summable (fun p : ℤ × (Fin D → ℤ) => f 0 p.1 * g p.2) :=
        Summable.of_norm hpairNorm'
      calc
        (∑' z : Fin (D + 1) → ℤ, ∏ r : Fin (D + 1), f r (z r))
            = ∑' p : ℤ × (Fin D → ℤ),
                ∏ r : Fin (D + 1), f r (e p r) := by
                rw [← Equiv.tsum_eq e (fun z => ∏ r : Fin (D + 1), f r (z r))]
        _ = ∑' p : ℤ × (Fin D → ℤ), f 0 p.1 * g p.2 := by
                apply tsum_congr
                rintro ⟨n, z'⟩
                have he : e (n, z') = Fin.cons n z' := by
                  simp [e, Fin.consEquiv_apply]
                rw [he, Fin.prod_univ_succ]
                simp [g]
        _ = ∑' n : ℤ, ∑' z' : Fin D → ℤ, f 0 n * g z' := hpair.tsum_prod
        _ = ∑' n : ℤ, f 0 n * ∑' z' : Fin D → ℤ, g z' := by
                apply tsum_congr
                intro n
                rw [tsum_mul_left]
        _ = (∑' n : ℤ, f 0 n) * ∑' z' : Fin D → ℤ, g z' := by
                rw [tsum_mul_right]
        _ = (∑' n : ℤ, f 0 n) * ∏ r : Fin D, ∑' n : ℤ, f r.succ n := by
                rw [ih (f := fun r => f r.succ) (fun r => hf r.succ)]
        _ = ∏ r : Fin (D + 1), ∑' n : ℤ, f r n := by
                rw [Fin.prod_univ_succ]

private def diagAtomFourierTerm {D : ℕ} (y c ξ θ : Fin D → ℝ) (z : Fin D → ℤ) : ℂ :=
  complexDiagAtom y c ξ (fun r => (z r : ℝ)) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))

private lemma diagAtomFourierTerm_eq_prod {D : ℕ} (y c ξ θ : Fin D → ℝ)
    (z : Fin D → ℤ) :
    diagAtomFourierTerm y c ξ θ z =
      ∏ r : Fin D, diagTerm1D (y r) (c r) (ξ r) (θ r) (z r) := by
  unfold diagAtomFourierTerm
  rw [complexDiagAtom_eq_prod]
  have houter : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ))) =
      ∏ r : Fin D, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((z r : ℝ) * θ r : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_sum, Finset.mul_sum]
  rw [houter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rfl

private lemma summable_norm_diagAtomFourierTerm {D : ℕ} {y c ξ θ : Fin D → ℝ}
    (hy : ∀ r, 0 < y r) :
    Summable (fun z : Fin D → ℤ => ‖diagAtomFourierTerm y c ξ θ z‖) := by
  have hf : ∀ r : Fin D, Summable (fun n : ℤ =>
      ‖diagTerm1D (y r) (c r) (ξ r) (θ r) n‖) :=
    fun r => summable_norm_diagTerm1D (hy r) (c r) (ξ r) (θ r)
  have hprod := summable_fin_prod_of_summable
    (f := fun (r : Fin D) (n : ℤ) =>
      ‖diagTerm1D (y r) (c r) (ξ r) (θ r) n‖)
    hf (fun r n => norm_nonneg _)
  refine hprod.congr (fun z => ?_)
  rw [diagAtomFourierTerm_eq_prod, norm_prod]

private lemma summable_diagAtomFourierTerm {D : ℕ} {y c ξ θ : Fin D → ℝ}
    (hy : ∀ r, 0 < y r) :
    Summable (fun z : Fin D → ℤ => diagAtomFourierTerm y c ξ θ z) :=
  Summable.of_norm (summable_norm_diagAtomFourierTerm hy)

private lemma complexDiagFourier_eq_prod {D : ℕ} {y c ξ θ : Fin D → ℝ}
    (hy : ∀ r, 0 < y r) :
    (∑' z : Fin D → ℤ, complexDiagAtom y c ξ (fun r => (z r : ℝ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))) =
    ∏ r : Fin D,
      (∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) *
          ((y r * ((z : ℝ) - c r) ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((((z : ℝ) - c r) * ξ r : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((z : ℝ) * θ r : ℝ) : ℂ))) := by
  change (∑' z : Fin D → ℤ, diagAtomFourierTerm y c ξ θ z) =
    ∏ r : Fin D, ∑' z : ℤ, diagTerm1D (y r) (c r) (ξ r) (θ r) z
  calc
    (∑' z : Fin D → ℤ, diagAtomFourierTerm y c ξ θ z)
        = ∑' z : Fin D → ℤ,
            ∏ r : Fin D, diagTerm1D (y r) (c r) (ξ r) (θ r) (z r) := by
            apply tsum_congr
            intro z
            exact diagAtomFourierTerm_eq_prod y c ξ θ z
    _ = ∏ r : Fin D, ∑' z : ℤ, diagTerm1D (y r) (c r) (ξ r) (θ r) z :=
            tsum_fin_prod_norm
              (fun r => summable_norm_diagTerm1D (hy r) (c r) (ξ r) (θ r))

private lemma norm_tsum_diagAtomFourierTerm_le {D : ℕ} {y c ξ θ : Fin D → ℝ}
    (hy : ∀ r, 0 < y r) :
    ‖(∑' z : Fin D → ℤ, diagAtomFourierTerm y c ξ θ z)‖ ≤
      ∏ r : Fin D, periodicGaussian1D (y r) (ξ r) (θ r) := by
  have hprod : (∑' z : Fin D → ℤ, diagAtomFourierTerm y c ξ θ z) =
      ∏ r : Fin D, ∑' z : ℤ, diagTerm1D (y r) (c r) (ξ r) (θ r) z := by
    calc
      (∑' z : Fin D → ℤ, diagAtomFourierTerm y c ξ θ z)
          = ∑' z : Fin D → ℤ,
              ∏ r : Fin D, diagTerm1D (y r) (c r) (ξ r) (θ r) (z r) := by
              apply tsum_congr
              intro z
              exact diagAtomFourierTerm_eq_prod y c ξ θ z
      _ = ∏ r : Fin D, ∑' z : ℤ, diagTerm1D (y r) (c r) (ξ r) (θ r) z :=
              tsum_fin_prod_norm
                (fun r => summable_norm_diagTerm1D (hy r) (c r) (ξ r) (θ r))
  rw [hprod, norm_prod]
  apply Finset.prod_le_prod₀
  · intro r _
    exact norm_nonneg _
  · intro r _
    exact norm_tsum_diagTerm1D_le (hy r) (c r) (ξ r) (θ r)

private lemma summable_finset_sum {ι β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → β → E} (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun b => ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : Summable (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Summable (fun b => ∑ i ∈ s, f i b) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1.add h2

private lemma complexDiagSuperposition_fourier_eq {N D : ℕ} {w : Fin N → ℂ}
    {y c ξ : Fin N → Fin D → ℝ} (hy : ∀ k r, 0 < y k r) (θ : Fin D → ℝ) :
    (∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))) =
    ∑ k : Fin N, w k * ∏ r : Fin D,
      (∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) *
          ((y k r * ((z : ℝ) - c k r) ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((((z : ℝ) - c k r) * ξ k r : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((z : ℝ) * θ r : ℝ) : ℂ))) := by
  let E : (Fin D → ℤ) → ℂ := fun z =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))
  have hsuper_eq : (fun z : Fin D → ℤ =>
      complexDiagSuperposition w y c ξ z * E z) =
      fun z => ∑ k : Fin N, w k *
        (complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) * E z) := by
    funext z
    unfold complexDiagSuperposition
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsumAtom : ∀ k : Fin N, Summable (fun z : Fin D → ℤ =>
      complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) * E z) := by
    intro k
    exact summable_diagAtomFourierTerm (y := y k) (c := c k) (ξ := ξ k) (θ := θ)
      (fun r => hy k r)
  calc
    (∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ))))
        = ∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z * E z := by rfl
    _ = ∑' z : Fin D → ℤ, ∑ k : Fin N, w k *
          (complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) * E z) := by
          rw [hsuper_eq]
    _ = ∑ k : Fin N, ∑' z : Fin D → ℤ, w k *
          (complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) * E z) := by
          exact Summable.tsum_finsetSum (s := Finset.univ)
            (f := fun (k : Fin N) (z : Fin D → ℤ) => w k *
              (complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) * E z))
            (fun k _ => (hsumAtom k).mul_left (w k))
    _ = ∑ k : Fin N, w k * ∑' z : Fin D → ℤ,
          (complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) * E z) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [tsum_mul_left]
    _ = ∑ k : Fin N, w k * ∏ r : Fin D,
          (∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) *
              ((y k r * ((z : ℝ) - c k r) ^ 2 : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((((z : ℝ) - c k r) * ξ k r : ℝ) : ℂ)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              (((z : ℝ) * θ r : ℝ) : ℂ))) := by
          apply Finset.sum_congr rfl
          intro k _
          congr 1
          simpa [E] using complexDiagFourier_eq_prod (D := D) (y := y k)
            (c := c k) (ξ := ξ k) (θ := θ) (fun r => hy k r)

private lemma boxIndicatorC_fourier_eq_prod_dirichletKernelC {D : ℕ} (B : ℕ)
    (θ : Fin D → ℝ) :
    (∑' z : Fin D → ℤ, boxIndicatorC B z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))) =
    ∏ r : Fin D, dirichletKernelC B (θ r) := by
  classical
  let sℤ : Finset ℤ := (Finset.range B).image (fun n : ℕ => (n : ℤ))
  let s : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => sℤ)
  have hmemℤ : ∀ x : ℤ, x ∈ sℤ ↔ 0 ≤ x ∧ x < (B : ℤ) := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      have hlt : n < B := Finset.mem_range.mp hn
      omega
    · intro hx
      refine Finset.mem_image.mpr ⟨x.toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        have h0 : 0 ≤ x := hx.1
        have hto : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
        omega
      · exact Int.toNat_of_nonneg hx.1
  have hmem : ∀ z : Fin D → ℤ, z ∈ s ↔ ∀ i, 0 ≤ z i ∧ z i < (B : ℤ) := by
    intro z
    rw [show s = Fintype.piFinset (fun _ : Fin D => sℤ) from rfl]
    rw [Fintype.mem_piFinset]
    exact ⟨fun h i => (hmemℤ (z i)).mp (h i),
      fun h i => (hmemℤ (z i)).mpr (h i)⟩
  have hzero : ∀ z ∉ s, boxIndicatorC B z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ))) = 0 := by
    intro z hz
    have hnot : ¬ (∀ i, (0 : ℤ) ≤ z i ∧ z i < (B : ℤ)) := by
      intro h
      exact hz ((hmem z).mpr h)
    simp [boxIndicatorC, hnot]
  rw [tsum_eq_sum hzero]
  have hval : ∀ z ∈ s, boxIndicatorC B z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ))) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ))) := by
    intro z hz
    have hbox : boxIndicatorC B z = 1 := by
      have h := (hmem z).mp hz
      simp [boxIndicatorC, h]
    rw [hbox, one_mul]
  have hexp_prod : ∀ z : Fin D → ℤ,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ))) =
      ∏ r : Fin D, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((z r : ℝ) : ℂ) * (θ r : ℂ)) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    push_cast
    ring
  have hfac : ∀ r : Fin D,
      ∑ w ∈ sℤ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((w : ℝ) : ℂ) * (θ r : ℂ)) = dirichletKernelC B (θ r) := by
    intro r
    rw [show sℤ = (Finset.range B).image (fun n : ℕ => (n : ℤ)) from rfl]
    rw [Finset.sum_image (by
      intro a _ b _ h
      exact Nat.cast_injective h)]
    unfold dirichletKernelC
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  calc
    ∑ z ∈ s, boxIndicatorC B z *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))
        = ∑ z ∈ s, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ))) := by
          apply Finset.sum_congr rfl
          intro z hz
          exact hval z hz
    _ = ∑ z ∈ s, ∏ r : Fin D, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((z r : ℝ) : ℂ) * (θ r : ℂ)) := by
          apply Finset.sum_congr rfl
          intro z _
          exact hexp_prod z
    _ = ∏ r : Fin D, ∑ w ∈ sℤ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((w : ℝ) : ℂ) * (θ r : ℂ)) := by
          exact Finset.sum_prod_piFinset sℤ
            (fun r w => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((w : ℝ) : ℂ) * (θ r : ℂ)))
    _ = ∏ r : Fin D, dirichletKernelC B (θ r) := by
          apply Finset.prod_congr rfl
          intro r _
          exact hfac r

private lemma summable_norm_boxIndicatorC {D : ℕ} (B : ℕ) :
    Summable (fun z : Fin D → ℤ => ‖boxIndicatorC B z‖) := by
  classical
  let sℤ : Finset ℤ := (Finset.range B).image (fun n : ℕ => (n : ℤ))
  let s : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => sℤ)
  apply summable_of_ne_finset_zero (s := s)
  intro z hz
  have hnot : ¬ (∀ i, (0 : ℤ) ≤ z i ∧ z i < (B : ℤ)) := by
    intro h
    apply hz
    change z ∈ Fintype.piFinset (fun _ : Fin D => sℤ)
    rw [Fintype.mem_piFinset]
    intro i
    have hi := h i
    refine Finset.mem_image.mpr ⟨(z i).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hto : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg hi.1
      omega
    · exact Int.toNat_of_nonneg hi.1
  simp [boxIndicatorC, hnot]

private lemma summable_norm_complexDiagSuperposition_sub_box {D N B : ℕ}
    (w : Fin N → ℂ) (y c ξ : Fin N → Fin D → ℝ) (hy : ∀ k r, 0 < y k r) :
    Summable (fun z : Fin D → ℤ =>
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖) := by
  classical
  have hG : Summable (fun z : Fin D → ℤ =>
      ∑ k : Fin N, ‖w k‖ *
        ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) := by
    apply summable_finset_sum Finset.univ
    intro k _
    exact (summable_norm_complexDiagAtom (fun r => hy k r) (c k) (ξ k)).mul_left (‖w k‖)
  have hbox : Summable (fun z : Fin D → ℤ => ‖boxIndicatorC B z‖) :=
    summable_norm_boxIndicatorC B
  have hbound : Summable (fun z : Fin D → ℤ =>
      (∑ k : Fin N, ‖w k‖ *
        ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) +
        ‖boxIndicatorC B z‖) := hG.add hbox
  apply Summable.of_nonneg_of_le (f := fun z : Fin D → ℤ =>
      (∑ k : Fin N, ‖w k‖ *
        ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) +
        ‖boxIndicatorC B z‖)
  · intro z
    positivity
  · intro z
    have hG' : ‖complexDiagSuperposition w y c ξ z‖ ≤
        ∑ k : Fin N, ‖w k‖ *
          ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := by
      calc
        ‖complexDiagSuperposition w y c ξ z‖
            = ‖∑ k : Fin N,
                w k * complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := rfl
        _ ≤ ∑ k : Fin N,
              ‖w k * complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ :=
              norm_sum_le _ _
        _ = ∑ k : Fin N, ‖w k‖ *
              ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := by
              apply Finset.sum_congr rfl
              intro k _
              rw [norm_mul]
    calc
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖
          ≤ ‖complexDiagSuperposition w y c ξ z‖ + ‖boxIndicatorC B z‖ := norm_sub_le _ _
      _ ≤ (∑ k : Fin N, ‖w k‖ *
            ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) +
            ‖boxIndicatorC B z‖ := by
          linarith
  · exact hbound

private lemma summable_weighted_one_dim {a : ℝ} (ha : 0 < a) {B : ℕ} (hB : 1 ≤ B)
    (c : ℝ) :
    Summable (fun n : ℤ =>
      (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 * Real.exp (-a * ((n : ℝ) - c) ^ 2)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
  have hshift : ∀ n : ℝ, -a * (n - c) ^ 2 ≤ a * c ^ 2 - (a / 2) * n ^ 2 := by
    intro n
    nlinarith [sq_nonneg (n - 2 * c)]
  have hpoly : ∀ n : ℝ, 4 * |n| ≤ (a / 4) * n ^ 2 + 16 / a := by
    intro n
    have hsq : 0 ≤ (a / 4) * (|n| - 8 / a) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hexpand : (a / 4) * (|n| - 8 / a) ^ 2 =
        (a / 4) * n ^ 2 - 4 * |n| + 16 / a := by
      have h1 : (|n| - 8 / a) ^ 2 = |n| ^ 2 - 16 / a * |n| + 64 / a ^ 2 := by ring
      rw [h1, sq_abs n]
      field_simp [ha.ne']
      ring
    linarith
  have hbound : ∀ n : ℤ,
      (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 * Real.exp (-a * ((n : ℝ) - c) ^ 2) ≤
        Real.exp (a * c ^ 2 + 16 / a) * Real.exp (-(a / 4) * (n : ℝ) ^ 2) := by
    intro n
    have h1 : (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 ≤ Real.exp (4 * |(n : ℝ)|) := by
      have hle : 1 + |(n : ℝ)| / (B : ℝ) ≤ 1 + |(n : ℝ)| := by
        have hdiv : |(n : ℝ)| / (B : ℝ) ≤ |(n : ℝ)| := by
          rw [div_le_iff₀ hBpos]
          have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
          nlinarith [abs_nonneg (n : ℝ)]
        linarith
      have hle2 : (1 : ℝ) + |(n : ℝ)| ≤ Real.exp |(n : ℝ)| := by
        have := Real.add_one_le_exp |(n : ℝ)|
        linarith
      calc
        (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 ≤ (Real.exp |(n : ℝ)|) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (le_trans hle hle2) 4
        _ = Real.exp (4 * |(n : ℝ)|) := by
          rw [← Real.exp_nat_mul]
          norm_num
    have h2 : Real.exp (-a * ((n : ℝ) - c) ^ 2) ≤
        Real.exp (a * c ^ 2 - (a / 2) * (n : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (hshift (n : ℝ))
    have h4 := hpoly (n : ℝ)
    calc
      (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 * Real.exp (-a * ((n : ℝ) - c) ^ 2)
          ≤ Real.exp (4 * |(n : ℝ)|) *
              Real.exp (a * c ^ 2 - (a / 2) * (n : ℝ) ^ 2) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (4 * |(n : ℝ)| + (a * c ^ 2 - (a / 2) * (n : ℝ) ^ 2)) := by
            rw [← Real.exp_add]
      _ ≤ Real.exp (a * c ^ 2 + 16 / a + (-(a / 4) * (n : ℝ) ^ 2)) := by
            apply Real.exp_le_exp.mpr
            linarith
      _ = Real.exp (a * c ^ 2 + 16 / a) * Real.exp (-(a / 4) * (n : ℝ) ^ 2) := by
            rw [Real.exp_add]
  have hsum_base : Summable (fun n : ℤ =>
      Real.exp (a * c ^ 2 + 16 / a) * Real.exp (-(a / 4) * ((n : ℝ) - 0) ^ 2)) := by
    have h := summable_one_dim_shifted_gaussian (by linarith : 0 < a / 4) 0
    exact h.mul_left (Real.exp (a * c ^ 2 + 16 / a))
  apply Summable.of_nonneg_of_le (f := fun n : ℤ =>
    Real.exp (a * c ^ 2 + 16 / a) * Real.exp (-(a / 4) * ((n : ℝ) - 0) ^ 2))
  · intro n
    positivity
  · intro n
    simpa using hbound n
  · exact hsum_base

private lemma summable_norm_complexDiagSuperposition_sub_box_weighted {D N B : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) (w : Fin N → ℂ)
    (y c ξ : Fin N → Fin D → ℝ) (hy : ∀ k r, 0 < y k r) :
    Summable (fun z : Fin D → ℤ =>
      (1 + (Finset.univ.sup'
        (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty)
        (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 *
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖) := by
  classical
  have hB1 : 1 ≤ B := by omega
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (by omega : 0 < B)
  let H : (Finset.univ : Finset (Fin D)).Nonempty :=
    ⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩
  let wt : (Fin D → ℤ) → ℝ := fun z =>
    (1 + (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4
  have hwt_ge_one : ∀ z : Fin D → ℤ, 1 ≤ wt z := by
    intro z
    have hsup : 0 ≤ Finset.univ.sup' H (fun i => |(z i : ℝ)|) := by
      have h := Finset.le_sup' (s := Finset.univ) (f := fun i : Fin D => |(z i : ℝ)|)
        (b := (⟨0, by omega⟩ : Fin D)) (Finset.mem_univ _)
      exact le_trans (abs_nonneg _) h
    have hbase : (1 : ℝ) ≤
        1 + (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ) := by
      have hnn : 0 ≤ (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ) :=
        div_nonneg hsup hBpos.le
      linarith
    calc
      (1 : ℝ) = 1 ^ 4 := by norm_num
      _ ≤ (1 + (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) hbase 4
  have hwt_le_prod : ∀ z : Fin D → ℤ, wt z ≤
      ∏ i : Fin D, (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4 := by
    intro z
    obtain ⟨i0, _, hi0eq⟩ :=
      Finset.exists_mem_eq_sup' (s := Finset.univ) H (fun i => |(z i : ℝ)|)
    have hwt_eq : wt z = (1 + |(z i0 : ℝ)| / (B : ℝ)) ^ 4 := by
      dsimp [wt]
      rw [hi0eq]
    have hfac : ∀ i : Fin D, 1 ≤ (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4 := by
      intro i
      have hbase : (1 : ℝ) ≤ 1 + |(z i : ℝ)| / (B : ℝ) := by
        have hnn : 0 ≤ |(z i : ℝ)| / (B : ℝ) := div_nonneg (abs_nonneg _) hBpos.le
        linarith
      calc
        (1 : ℝ) = 1 ^ 4 := by norm_num
        _ ≤ (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by norm_num) hbase 4
    rw [hwt_eq]
    have hprod_erase : 1 ≤ ∏ i ∈ Finset.univ.erase i0,
        (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4 :=
      Finset.one_le_prod₀ (fun i _ => hfac i)
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin D => (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4) (Finset.mem_univ i0)]
    exact le_mul_of_one_le_right (by positivity) hprod_erase
  have hsum_atom_weighted : ∀ k : Fin N, Summable (fun z : Fin D → ℤ =>
      wt z * ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) := by
    intro k
    let F : Fin D → ℤ → ℝ := fun i n =>
      (1 + |(n : ℝ)| / (B : ℝ)) ^ 4 *
        Real.exp (-(Real.pi * y k i) * ((n : ℝ) - c k i) ^ 2)
    have hFsum : ∀ i, Summable (F i) := fun i =>
      summable_weighted_one_dim (mul_pos Real.pi_pos (hy k i)) hB1 (c k i)
    have hFnonneg : ∀ i n, 0 ≤ F i n := fun i n => by
      dsimp [F]
      positivity
    have hprodsum : Summable (fun z : Fin D → ℤ => ∏ i : Fin D, F i (z i)) :=
      summable_fin_prod_of_summable hFsum hFnonneg
    apply Summable.of_nonneg_of_le (f := fun z : Fin D → ℤ =>
      ∏ i : Fin D, F i (z i))
    · intro z
      exact mul_nonneg (le_trans zero_le_one (hwt_ge_one z)) (norm_nonneg _)
    · intro z
      have hwt := hwt_le_prod z
      have hnorm : ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ =
          ∏ i : Fin D, Real.exp (-(Real.pi * y k i) * ((z i : ℝ) - c k i) ^ 2) :=
        norm_complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))
      calc
        wt z * ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖
            ≤ (∏ i : Fin D, (1 + |(z i : ℝ)| / (B : ℝ)) ^ 4) *
                (∏ i : Fin D,
                  Real.exp (-(Real.pi * y k i) * ((z i : ℝ) - c k i) ^ 2)) := by
              rw [hnorm]
              exact mul_le_mul_of_nonneg_right hwt
                (Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le))
        _ = ∏ i : Fin D, F i (z i) := by
              rw [← Finset.prod_mul_distrib]
    · exact hprodsum
  have hsum_G_weighted : Summable (fun z : Fin D → ℤ =>
      wt z * ‖complexDiagSuperposition w y c ξ z‖) := by
    have hbound : ∀ z : Fin D → ℤ,
        wt z * ‖complexDiagSuperposition w y c ξ z‖ ≤
          ∑ k : Fin N, ‖w k‖ * (wt z *
            ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) := by
      intro z
      have hnorm : ‖complexDiagSuperposition w y c ξ z‖ ≤
          ∑ k : Fin N, ‖w k‖ *
            ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := by
        calc
          ‖complexDiagSuperposition w y c ξ z‖
              = ‖∑ k : Fin N,
                  w k * complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := rfl
          _ ≤ ∑ k : Fin N,
                ‖w k * complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ :=
                norm_sum_le _ _
          _ = ∑ k : Fin N, ‖w k‖ *
                ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖ := by
                apply Finset.sum_congr rfl
                intro k _
                rw [norm_mul]
      calc
        wt z * ‖complexDiagSuperposition w y c ξ z‖
            ≤ wt z * (∑ k : Fin N, ‖w k‖ *
                ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) :=
              mul_le_mul_of_nonneg_left hnorm (le_trans zero_le_one (hwt_ge_one z))
        _ = ∑ k : Fin N, ‖w k‖ * (wt z *
              ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
    have hRHS : Summable (fun z : Fin D → ℤ =>
        ∑ k : Fin N, ‖w k‖ * (wt z *
          ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖)) := by
      apply summable_finset_sum Finset.univ
      intro k _
      exact (hsum_atom_weighted k).mul_left (‖w k‖)
    apply Summable.of_nonneg_of_le (f := fun z : Fin D → ℤ =>
      ∑ k : Fin N, ‖w k‖ * (wt z *
        ‖complexDiagAtom (y k) (c k) (ξ k) (fun i => (z i : ℝ))‖))
    · intro z
      exact mul_nonneg (le_trans zero_le_one (hwt_ge_one z)) (norm_nonneg _)
    · intro z
      exact hbound z
    · exact hRHS
  have hsum_box_weighted : Summable (fun z : Fin D → ℤ =>
      wt z * ‖boxIndicatorC B z‖) := by
    let sℤ : Finset ℤ := (Finset.range B).image (fun n : ℕ => (n : ℤ))
    let s : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => sℤ)
    apply summable_of_ne_finset_zero (s := s)
    intro z hz
    have hnot : ¬ (∀ i, (0 : ℤ) ≤ z i ∧ z i < (B : ℤ)) := by
      intro h
      apply hz
      change z ∈ Fintype.piFinset (fun _ : Fin D => sℤ)
      rw [Fintype.mem_piFinset]
      intro i
      have hi := h i
      refine Finset.mem_image.mpr ⟨(z i).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hto : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg hi.1
        omega
      · exact Int.toNat_of_nonneg hi.1
    simp [boxIndicatorC, hnot]
  have hsum_diff_weighted : Summable (fun z : Fin D → ℤ =>
      wt z * ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖) := by
    have hbound : ∀ z : Fin D → ℤ,
        wt z * ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤
          wt z * ‖complexDiagSuperposition w y c ξ z‖ + wt z * ‖boxIndicatorC B z‖ := by
      intro z
      have hwtnn : 0 ≤ wt z := le_trans zero_le_one (hwt_ge_one z)
      calc
        wt z * ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖
            ≤ wt z * (‖complexDiagSuperposition w y c ξ z‖ + ‖boxIndicatorC B z‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) hwtnn
        _ = wt z * ‖complexDiagSuperposition w y c ξ z‖ + wt z * ‖boxIndicatorC B z‖ := by
              ring
    have hRHS : Summable (fun z : Fin D → ℤ =>
        wt z * ‖complexDiagSuperposition w y c ξ z‖ + wt z * ‖boxIndicatorC B z‖) :=
      hsum_G_weighted.add hsum_box_weighted
    apply Summable.of_nonneg_of_le (f := fun z : Fin D → ℤ =>
      wt z * ‖complexDiagSuperposition w y c ξ z‖ + wt z * ‖boxIndicatorC B z‖)
    · intro z
      exact mul_nonneg (le_trans zero_le_one (hwt_ge_one z)) (norm_nonneg _)
    · intro z
      exact hbound z
    · exact hRHS
  simpa [wt, H] using hsum_diff_weighted

private lemma norm_fourier_sub_prod_le {D N B : ℕ}
    (w : Fin N → ℂ) (y c ξ : Fin N → Fin D → ℝ)
    (hy : ∀ k r, 0 < y k r) (θ : Fin D → ℝ) :
    ‖(∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))) -
      ∏ r : Fin D, dirichletKernelC B (θ r)‖ ≤
    ∑' z : Fin D → ℤ, ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ := by
  let E : (Fin D → ℤ) → ℂ := fun z =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))
  change ‖(∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z * E z) -
      ∏ r : Fin D, dirichletKernelC B (θ r)‖ ≤
    ∑' z : Fin D → ℤ, ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖
  have hE_norm : ∀ z : Fin D → ℤ, ‖E z‖ = 1 := by
    intro z
    exact norm_exp_neg_two_pi_I_mul_real
      ((∑ r : Fin D, (z r : ℝ) * θ r : ℝ))
  have hsumAtom : ∀ k : Fin N, Summable (fun z : Fin D → ℤ =>
      complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) * E z) :=
    fun k => summable_diagAtomFourierTerm (y := y k) (c := c k) (ξ := ξ k) (θ := θ)
      (fun r => hy k r)
  have hsuper_eq : (fun z : Fin D → ℤ =>
      complexDiagSuperposition w y c ξ z * E z) =
      fun z => ∑ k : Fin N, w k *
        (complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) * E z) := by
    funext z
    unfold complexDiagSuperposition
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsumG : Summable (fun z : Fin D → ℤ =>
      complexDiagSuperposition w y c ξ z * E z) := by
    rw [hsuper_eq]
    apply summable_finset_sum Finset.univ
    intro k _
    exact (hsumAtom k).mul_left (w k)
  have hsumBoxNorm : Summable (fun z : Fin D → ℤ =>
      ‖boxIndicatorC B z * E z‖) := by
    refine (summable_norm_boxIndicatorC (D := D) B).congr (fun z => ?_)
    rw [norm_mul, hE_norm z, mul_one]
  have hsumBox : Summable (fun z : Fin D → ℤ =>
      boxIndicatorC B z * E z) :=
    Summable.of_norm hsumBoxNorm
  have hsumNorm : Summable (fun z : Fin D → ℤ =>
      ‖(complexDiagSuperposition w y c ξ z - boxIndicatorC B z) * E z‖) := by
    refine (summable_norm_complexDiagSuperposition_sub_box
      (D := D) (N := N) (B := B) w y c ξ hy).congr (fun z => ?_)
    rw [norm_mul, hE_norm z, mul_one]
  have hdiff : (∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z * E z) -
      ∏ r : Fin D, dirichletKernelC B (θ r) =
      ∑' z : Fin D → ℤ,
        (complexDiagSuperposition w y c ξ z - boxIndicatorC B z) * E z := by
    rw [← boxIndicatorC_fourier_eq_prod_dirichletKernelC B θ]
    rw [← Summable.tsum_sub hsumG hsumBox]
    apply tsum_congr
    intro z
    ring
  rw [hdiff]
  calc
    ‖(∑' z : Fin D → ℤ,
        (complexDiagSuperposition w y c ξ z - boxIndicatorC B z) * E z)‖
        ≤ ∑' z : Fin D → ℤ,
            ‖(complexDiagSuperposition w y c ξ z - boxIndicatorC B z) * E z‖ :=
          norm_tsum_le_tsum_norm hsumNorm
    _ = ∑' z : Fin D → ℤ,
          ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ := by
          apply tsum_congr
          intro z
          rw [norm_mul, hE_norm z, mul_one]

private lemma rpow_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [Real.zero_rpow hp0.ne']
  | insert i s hi ih =>
      have hia : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
      have hsa : 0 ≤ ∑ j ∈ s, f j :=
        Finset.sum_nonneg (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hih : (∑ j ∈ s, f j) ^ p ≤ ∑ j ∈ s, f j ^ p :=
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact le_trans (Real.rpow_add_le_add_rpow hia hsa hp0.le hp1.le)
        (add_le_add le_rfl hih)

private lemma finset_sum_rpow_le_card_mul_sum_rpow {N : ℕ} (a : Fin N → ℝ)
    (ha : ∀ k, 0 ≤ a k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ k : Fin N, (a k) ^ p ≤ (N : ℝ) ^ (1 - p) * (∑ k : Fin N, a k) ^ p := by
  classical
  by_cases hN : N = 0
  · subst hN
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
    rw [Real.zero_rpow (show (1 - p) ≠ 0 by linarith), Real.zero_rpow hp0.ne']
    simp
  · have hcard : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hq : (1 : ℝ) ≤ 1 / p := by
      rw [le_div_iff₀ hp0]
      simpa using hp1.le
    have hHolder := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin N))
      (fun k : Fin N => (a k) ^ p) hq
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (a k) ^ p :=
      fun k _ => Real.rpow_nonneg (ha k) p
    have hsum1 : (∑ k : Fin N, |(a k) ^ p|) = ∑ k : Fin N, (a k) ^ p :=
      Finset.sum_congr rfl (fun k hk => abs_of_nonneg (hnonneg k hk))
    have hsum2 : (∑ k : Fin N, |(a k) ^ p| ^ (1 / p)) =
        ∑ k : Fin N, ((a k) ^ p) ^ (1 / p) :=
      Finset.sum_congr rfl (fun k hk => by rw [abs_of_nonneg (hnonneg k hk)])
    rw [hsum1, hsum2] at hHolder
    have hroot : ∀ k ∈ (Finset.univ : Finset (Fin N)), ((a k) ^ p) ^ (1 / p) = a k := by
      intro k _
      have h := Real.rpow_mul (ha k) p (1 / p)
      rw [mul_one_div_cancel hp0.ne', Real.rpow_one] at h
      exact h.symm
    have hsum3 : (∑ k : Fin N, ((a k) ^ p) ^ (1 / p)) = ∑ k : Fin N, a k :=
      Finset.sum_congr rfl hroot
    rw [hsum3] at hHolder
    have hcard_eq : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by
      simp
    rw [hcard_eq] at hHolder
    have hcardpow : ((N : ℝ) ^ (1 / p - 1)) ^ p = (N : ℝ) ^ (1 - p) := by
      have h := Real.rpow_mul hcard.le (1 / p - 1) p
      have hexp : (1 / p - 1) * p = 1 - p := by field_simp [hp0.ne']
      rw [← h, hexp]
    have hSnonneg : 0 ≤ ∑ k : Fin N, (a k) ^ p :=
      Finset.sum_nonneg (fun k _ => ha k |> fun hk => Real.rpow_nonneg hk p)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hSnonneg (1 / p)) hHolder hp0.le
    have hlhs : ((∑ k : Fin N, (a k) ^ p) ^ (1 / p)) ^ p = ∑ k : Fin N, (a k) ^ p := by
      have h := Real.rpow_mul hSnonneg (1 / p) p
      rw [one_div_mul_cancel hp0.ne', Real.rpow_one] at h
      exact h.symm
    rw [hlhs] at hpow
    have hrhs : ((N : ℝ) ^ (1 / p - 1) * ∑ k : Fin N, a k) ^ p =
        (N : ℝ) ^ (1 - p) * (∑ k : Fin N, a k) ^ p := by
      rw [Real.mul_rpow (Real.rpow_nonneg hcard.le _)
        (Finset.sum_nonneg (fun k _ => ha k)), hcardpow]
    rw [hrhs] at hpow
    exact hpow

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (p : ℝ) :
    (∏ i ∈ s, a i) ^ p = ∏ i ∈ s, (a i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s hi ih =>
      have hia : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
      have hsa : 0 ≤ ∏ j ∈ s, a j :=
        Finset.prod_nonneg (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      have hih : (∏ j ∈ s, a j) ^ p = ∏ j ∈ s, (a j) ^ p :=
        ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.mul_rpow hia hsa, hih]

private lemma integral_cube_prod {D : ℕ} (g : Fin D → ℝ → ℝ) :
    ∫ x in Set.univ.pi (fun _ : Fin D => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)),
      ∏ r : Fin D, g r (x r)
    = ∏ r : Fin D, ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), g r t := by
  change ∫ x : Fin D → ℝ, (∏ r : Fin D, g r (x r)) ∂
    (volume.restrict (Set.univ.pi fun _ : Fin D =>
      Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) = _
  rw [volume_pi]
  rw [MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.integral_fintype_prod_eq_prod (fun r => g r)

private lemma periodicGaussian1D_nonneg_any {y : ℝ} (ξ θ : ℝ) :
    0 ≤ periodicGaussian1D y ξ θ := by
  unfold periodicGaussian1D
  exact tsum_nonneg fun m =>
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg y)) (Real.exp_pos _).le

private lemma periodicGaussian1D_measurable (y ξ : ℝ) :
    Measurable (periodicGaussian1D y ξ) := by
  unfold periodicGaussian1D
  apply Measurable.tsum
  intro m
  have hcont : Continuous (fun θ : ℝ =>
      Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y)) := by
    apply Real.continuous_exp.comp
    continuity
  exact hcont.measurable.const_mul ((Real.sqrt y)⁻¹)

private lemma periodicGaussian1D_le_const_on_Icc {y : ℝ} (hy : 0 < y) (ξ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      periodicGaussian1D y ξ t ≤ K := by
  by_cases hy43 : (4 / 3 : ℝ) ≤ y
  · refine ⟨22 / 21, by norm_num, fun t _ => ?_⟩
    have h1 : periodicGaussian1D y ξ t = periodicGaussian1D y 0 (sawtooth ξ t) :=
      periodicGaussian1D_shift y ξ t
    have h2 : periodicGaussian1D y 0 (sawtooth ξ t) ≤
        ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) :=
      periodicGaussian1D_le_theta_sum hy (sawtooth ξ t)
    have h3 : (∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) ≤ (22 / 21 : ℝ) :=
      theta_sum_le_22_21 hy43
    exact le_trans (le_of_eq h1) (le_trans h2 h3)
  · have hy_lt : y < 4 / 3 := lt_of_not_ge hy43
    refine ⟨(11 / 5 : ℝ) * (Real.sqrt y)⁻¹, ?_, fun t _ => ?_⟩
    · exact mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg y))
    · have h1 : periodicGaussian1D y ξ t ≤
          (11 / 5 : ℝ) * (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (sawtooth ξ t) ^ 2 / y) :=
        periodicGaussian1D_pointwise_any hy hy_lt ξ t
      have hnn : 0 ≤ Real.pi * (sawtooth ξ t) ^ 2 / y := by positivity
      have hexp : Real.exp (-Real.pi * (sawtooth ξ t) ^ 2 / y) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        calc -Real.pi * (sawtooth ξ t) ^ 2 / y
            = -(Real.pi * (sawtooth ξ t) ^ 2 / y) := by ring
          _ ≤ 0 := neg_nonpos.mpr hnn
      have hcoef : 0 ≤ (11 / 5 : ℝ) * (Real.sqrt y)⁻¹ :=
        mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg y))
      calc periodicGaussian1D y ξ t
          ≤ (11 / 5 : ℝ) * (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (sawtooth ξ t) ^ 2 / y) := h1
        _ ≤ (11 / 5 : ℝ) * (Real.sqrt y)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp hcoef
        _ = (11 / 5 : ℝ) * (Real.sqrt y)⁻¹ := mul_one _

private lemma integrableOn_abs_rpow_Icc_of_integral_eq {p : ℝ} (hp0 : 0 < p)
    (habs : ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), |θ| ^ (p - 1) =
      (2 : ℝ) ^ (1 - p) / p) :
    IntegrableOn (fun θ : ℝ => |θ| ^ (p - 1))
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
  let f : ℝ → ℝ := fun θ => |θ| ^ (p - 1)
  have hmeas : AEStronglyMeasurable f μ := by
    have hm : Measurable f := measurable_id.abs.pow_const (p - 1)
    exact hm.aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[μ] f := by
    filter_upwards with θ
    exact Real.rpow_nonneg (abs_nonneg θ) (p - 1)
  have hfin_ne_top : (∫⁻ θ, ENNReal.ofReal (f θ) ∂μ) ≠ ⊤ := by
    have hint_eq : ∫ θ, f θ ∂μ = ENNReal.toReal (∫⁻ θ, ENNReal.ofReal (f θ) ∂μ) :=
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg hmeas
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 - p) / p :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) (1 - p)) hp0
    have hval : ∫ θ, f θ ∂μ = (2 : ℝ) ^ (1 - p) / p := by
      change ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), |θ| ^ (p - 1) = _
      exact habs
    have hto : ENNReal.toReal (∫⁻ θ, ENNReal.ofReal (f θ) ∂μ) =
        (2 : ℝ) ^ (1 - p) / p := by
      rw [← hint_eq, hval]
    intro htop
    rw [htop, ENNReal.toReal_top] at hto
    linarith
  change Integrable f μ
  exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).mp hfin_ne_top

private lemma periodicGaussian_weighted_integrable {y : ℝ} (ξ : ℝ) (hy : 0 < y)
    {p : ℝ} (hp0 : 0 < p)
    (habs_int : IntegrableOn (fun θ : ℝ => |θ| ^ (p - 1))
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume) :
    IntegrableOn (fun t : ℝ => (periodicGaussian1D y ξ t) ^ p * |t| ^ (p - 1))
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume := by
  obtain ⟨K, _hK0, hK⟩ := periodicGaussian1D_le_const_on_Icc hy ξ
  let μ : Measure ℝ := volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
  let h : ℝ → ℝ := fun t => (periodicGaussian1D y ξ t) ^ p * |t| ^ (p - 1)
  have hmeas : AEStronglyMeasurable h μ := by
    have hper : Measurable (periodicGaussian1D y ξ) := periodicGaussian1D_measurable y ξ
    have hpow : Measurable (fun t : ℝ => (periodicGaussian1D y ξ t) ^ p) :=
      hper.pow_const p
    have habs : Measurable (fun t : ℝ => |t| ^ (p - 1)) :=
      measurable_id.abs.pow_const (p - 1)
    exact (hpow.mul habs).aestronglyMeasurable
  have hdom : Integrable (fun t : ℝ => K ^ p * |t| ^ (p - 1)) μ := by
    have h1 : Integrable (fun θ : ℝ => |θ| ^ (p - 1)) μ := habs_int
    exact h1.const_mul (K ^ p)
  have hbound : ∀ᵐ t ∂μ, ‖h t‖ ≤ K ^ p * |t| ^ (p - 1) := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    have hper_nn : 0 ≤ periodicGaussian1D y ξ t := periodicGaussian1D_nonneg_any ξ t
    have hh_nn : 0 ≤ h t :=
      mul_nonneg (Real.rpow_nonneg hper_nn p)
        (Real.rpow_nonneg (abs_nonneg t) (p - 1))
    rw [Real.norm_eq_abs, abs_of_nonneg hh_nn]
    dsimp [h]
    have hle : periodicGaussian1D y ξ t ≤ K := hK t ht
    have hpow_le : (periodicGaussian1D y ξ t) ^ p ≤ K ^ p :=
      Real.rpow_le_rpow hper_nn hle hp0.le
    exact mul_le_mul_of_nonneg_right hpow_le
      (Real.rpow_nonneg (abs_nonneg t) (p - 1))
  exact Integrable.mono' hdom hmeas hbound

private lemma integrable_cube_prod {D : ℕ} (f : Fin D → ℝ → ℝ)
    (hf : ∀ r, IntegrableOn (f r) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume) :
    Integrable (fun θ : Fin D → ℝ => ∏ r : Fin D, f r (θ r))
      (volume.restrict (Set.univ.pi fun _ : Fin D =>
        Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) := by
  classical
  have hpi := MeasureTheory.Integrable.fintype_prod
    (μ := fun _ : Fin D => (volume : Measure ℝ).restrict
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)))
    (f := f) (fun r => hf r)
  have hmeas_eq : Measure.pi (fun _ : Fin D =>
      (volume : Measure ℝ).restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) =
      volume.restrict (Set.univ.pi fun _ : Fin D =>
        Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    rw [volume_pi]
    rw [MeasureTheory.Measure.restrict_pi_pi]
  rwa [hmeas_eq] at hpi

theorem complexDiag_weighted_lp_bound_core
    {D N B : ℕ}
    {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε L_dir W_max C_atom : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hC : 0 < C_atom) (hL_nonneg : 0 ≤ L_dir)
    (hy : ∀ k r, 0 < y k r)
    (hErr : ∑' z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε)
    (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (h1d_fourier : ∀ (y : ℝ) (_hy : 0 < y) (c ξ θ : ℝ),
      ‖∑' z : ℤ, diagTerm1D y c ξ θ z‖ ≤ periodicGaussian1D y ξ θ)
    (hper : ∀ (y : ℝ) (_hy : 0 < y) (ξ : ℝ),
      ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1) ≤ C_atom)
    (hdir : L_dir ≤
      ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1))
    (habs : ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), |θ| ^ (p - 1) =
      (2 : ℝ) ^ (1 - p) / p) :
    (L_dir) ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p * (C_atom) ^ D := by
  classical
  let Icc1 : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let Q : Set (Fin D → ℝ) := Set.univ.pi (fun _ : Fin D => Icc1)
  let E : (Fin D → ℤ) → (Fin D → ℝ) → ℂ := fun z θ =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))
  let F : (Fin D → ℝ) → ℂ := fun θ =>
    ∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z * E z θ
  let Wt : (Fin D → ℝ) → ℝ := fun θ =>
    ∏ r : Fin D, |θ r| ^ (p - 1)
  let g1 : Fin N → Fin D → ℝ → ℂ := fun k r θ =>
    ∑' z : ℤ, diagTerm1D (y k r) (c k r) (ξ k r) θ z
  let h1d : Fin N → Fin D → ℝ → ℝ := fun k r t =>
    (periodicGaussian1D (y k r) (ξ k r) t) ^ p * |t| ^ (p - 1)
  let μ1 : Measure ℝ := volume.restrict Icc1
  let μQ : Measure (Fin D → ℝ) := volume.restrict Q
  have hF_eq : ∀ θ : Fin D → ℝ,
      F θ = ∑ k : Fin N, w k * ∏ r : Fin D, g1 k r (θ r) := by
    intro θ
    dsimp [F, E, g1]
    exact complexDiagSuperposition_fourier_eq (N := N) (D := D) (w := w)
      (y := y) (c := c) (ξ := ξ) hy θ
  have hg1_meas : ∀ k r, Measurable (g1 k r) := by
    intro k r
    dsimp [g1]
    apply Measurable.tsum
    intro z
    change Measurable (fun θ : ℝ => diagTerm1D (y k r) (c k r) (ξ k r) θ z)
    unfold diagTerm1D
    have hcont1 : Continuous (fun θ : ℝ =>
        Complex.exp (-(Real.pi : ℂ) * ((y k r * ((z : ℝ) - c k r) ^ 2 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((((z : ℝ) - c k r) * ξ k r : ℝ) : ℂ))) :=
      continuous_const
    have hcont2 : Continuous (fun θ : ℝ =>
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((((z : ℝ) * θ : ℝ) : ℂ)))) := by
      have hcast : Continuous (fun θ : ℝ => (((z : ℝ) * θ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
      exact Complex.continuous_exp.comp (continuous_const.mul hcast)
    exact (hcont1.mul hcont2).measurable
  have hF_meas : Measurable F := by
    have hfun : F = fun θ : Fin D → ℝ =>
        ∑ k : Fin N, w k * ∏ r : Fin D, g1 k r (θ r) := funext hF_eq
    rw [hfun]
    apply Finset.measurable_sum
    intro k _
    exact (Finset.measurable_prod Finset.univ (fun r _ =>
      (hg1_meas k r).comp (measurable_pi_apply r))).const_mul (w k)
  have hWt_meas : Measurable Wt := by
    dsimp [Wt]
    exact Finset.measurable_prod Finset.univ (fun r _ =>
      (measurable_pi_apply r).abs.pow_const (p - 1))
  have hint_abs : IntegrableOn (fun t : ℝ => |t| ^ (p - 1)) Icc1 volume := by
    simpa [Icc1] using integrableOn_abs_rpow_Icc_of_integral_eq (p := p) hp0 habs
  have hh_int : ∀ k r, IntegrableOn (h1d k r) Icc1 volume := by
    intro k r
    exact periodicGaussian_weighted_integrable (y := y k r) (ξ := ξ k r) (hy k r) hp0
      (by simpa [Icc1] using hint_abs)
  have hWt_int : Integrable Wt μQ := by
    have hprod := integrable_cube_prod (D := D)
      (fun (_ : Fin D) (t : ℝ) => |t| ^ (p - 1)) (fun _ => hint_abs)
    simpa [μQ, Q, Icc1, Wt] using hprod
  have hprod_int : ∀ k : Fin N, Integrable
      (fun θ : Fin D → ℝ => ∏ r : Fin D, h1d k r (θ r)) μQ := by
    intro k
    have hprod := integrable_cube_prod (D := D) (f := fun r => h1d k r)
      (fun r => by simpa [Icc1] using hh_int k r)
    simpa [μQ, Q, Icc1] using hprod
  have hG_int : Integrable (fun θ : Fin D → ℝ => ∑ k : Fin N, ‖w k‖ ^ p *
      ∏ r : Fin D, h1d k r (θ r)) μQ := by
    apply MeasureTheory.integrable_finsetSum Finset.univ
    intro k _
    exact (hprod_int k).const_mul (‖w k‖ ^ p)
  have hErr_theta : ∀ θ : Fin D → ℝ,
      ‖F θ - ∏ r : Fin D, dirichletKernelC B (θ r)‖ ≤ ε := by
    intro θ
    have h1 := norm_fourier_sub_prod_le (D := D) (N := N) (B := B) w y c ξ hy θ
    exact le_trans (by simpa [F, E] using h1) hErr
  have hε_nonneg : 0 ≤ ε :=
    le_trans (tsum_nonneg (fun z : Fin D → ℤ => norm_nonneg _)) hErr
  have hF_bound : ∀ θ : Fin D → ℝ,
      ‖F θ‖ ^ p * Wt θ ≤
        ∑ k : Fin N, ‖w k‖ ^ p * ∏ r : Fin D, h1d k r (θ r) := by
    intro θ
    have hnorm : ‖F θ‖ ≤ ∑ k : Fin N, ‖w k‖ * ∏ r : Fin D, ‖g1 k r (θ r)‖ := by
      calc ‖F θ‖
          = ‖∑ k : Fin N, w k * ∏ r : Fin D, g1 k r (θ r)‖ := by rw [hF_eq θ]
        _ ≤ ∑ k : Fin N, ‖w k * ∏ r : Fin D, g1 k r (θ r)‖ := norm_sum_le _ _
        _ = ∑ k : Fin N, ‖w k‖ * ∏ r : Fin D, ‖g1 k r (θ r)‖ := by
            apply Finset.sum_congr rfl
            intro k _
            rw [norm_mul, norm_prod]
    have hterms_nn : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ ‖w k‖ * ∏ r : Fin D, ‖g1 k r (θ r)‖ := by
      intro k _
      exact mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg (fun r _ => norm_nonneg _))
    have hpow_le : ‖F θ‖ ^ p ≤
        ∑ k : Fin N, (‖w k‖ * ∏ r : Fin D, ‖g1 k r (θ r)‖) ^ p :=
      le_trans (Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le)
        (rpow_finset_sum_le Finset.univ
          (fun k : Fin N => ‖w k‖ * ∏ r : Fin D, ‖g1 k r (θ r)‖)
          hterms_nn hp0 hp1)
    have hterm_eq : ∀ k : Fin N,
        (‖w k‖ * ∏ r : Fin D, ‖g1 k r (θ r)‖) ^ p =
          ‖w k‖ ^ p * ∏ r : Fin D, ‖g1 k r (θ r)‖ ^ p := by
      intro k
      rw [Real.mul_rpow (norm_nonneg _)
        (Finset.prod_nonneg (fun r _ => norm_nonneg _)),
        prod_rpow_eq Finset.univ (fun r => ‖g1 k r (θ r)‖)
          (fun r _ => norm_nonneg _) p]
    have hper_g : ∀ k r, ‖g1 k r (θ r)‖ ≤
        periodicGaussian1D (y k r) (ξ k r) (θ r) := by
      intro k r
      exact h1d_fourier (y k r) (hy k r) (c k r) (ξ k r) (θ r)
    have hterm_bound : ∀ k : Fin N,
        (‖w k‖ * ∏ r : Fin D, ‖g1 k r (θ r)‖) ^ p * Wt θ ≤
          ‖w k‖ ^ p * ∏ r : Fin D, h1d k r (θ r) := by
      intro k
      rw [hterm_eq k]
      have hper_pow : ∀ r : Fin D, ‖g1 k r (θ r)‖ ^ p ≤
          (periodicGaussian1D (y k r) (ξ k r) (θ r)) ^ p := by
        intro r
        exact Real.rpow_le_rpow (norm_nonneg _) (hper_g k r) hp0.le
      have hprod_h : (∏ r : Fin D, ‖g1 k r (θ r)‖ ^ p) * Wt θ ≤
          ∏ r : Fin D, h1d k r (θ r) := by
        dsimp [Wt, h1d]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_le_prod₀
        · intro r _
          exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
            (Real.rpow_nonneg (abs_nonneg _) (p - 1))
        · intro r _
          exact mul_le_mul_of_nonneg_right (hper_pow r)
            (Real.rpow_nonneg (abs_nonneg _) (p - 1))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_h (Real.rpow_nonneg (norm_nonneg _) p)
    have hWt_nn : 0 ≤ Wt θ := by
      dsimp [Wt]
      exact Finset.prod_nonneg (fun r _ => Real.rpow_nonneg (abs_nonneg _) (p - 1))
    calc ‖F θ‖ ^ p * Wt θ
        ≤ (∑ k : Fin N, (‖w k‖ * ∏ r : Fin D, ‖g1 k r (θ r)‖) ^ p) * Wt θ :=
          mul_le_mul_of_nonneg_right hpow_le hWt_nn
      _ = ∑ k : Fin N, (‖w k‖ * ∏ r : Fin D, ‖g1 k r (θ r)‖) ^ p * Wt θ := by
          rw [Finset.sum_mul]
      _ ≤ ∑ k : Fin N, ‖w k‖ ^ p * ∏ r : Fin D, h1d k r (θ r) :=
          Finset.sum_le_sum (fun k _ => hterm_bound k)
  have hF_integrable : Integrable (fun θ : Fin D → ℝ => ‖F θ‖ ^ p * Wt θ) μQ := by
    have hmeas : AEStronglyMeasurable (fun θ : Fin D → ℝ => ‖F θ‖ ^ p * Wt θ) μQ :=
      ((hF_meas.norm.pow_const p).mul hWt_meas).aestronglyMeasurable
    have hbound : ∀ᵐ θ ∂μQ,
        ‖(fun θ : Fin D → ℝ => ‖F θ‖ ^ p * Wt θ) θ‖ ≤
          ∑ k : Fin N, ‖w k‖ ^ p * ∏ r : Fin D, h1d k r (θ r) := by
      filter_upwards with θ
      have hnn : 0 ≤ ‖F θ‖ ^ p * Wt θ := by
        have hWt_nn : 0 ≤ Wt θ := by
          dsimp [Wt]
          exact Finset.prod_nonneg (fun r _ => Real.rpow_nonneg (abs_nonneg _) (p - 1))
        exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hWt_nn
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hF_bound θ
    exact Integrable.mono' hG_int hmeas hbound
  have hWt_integral : ∫ θ in Q, Wt θ = ((2 : ℝ) ^ (1 - p) / p) ^ D := by
    have h1 : ∫ θ in Q, Wt θ =
        ∏ r : Fin D, ∫ t in Icc1, |t| ^ (p - 1) := by
      have hcube := integral_cube_prod (D := D)
        (fun (_ : Fin D) (t : ℝ) => |t| ^ (p - 1))
      simpa [Q, Icc1, Wt] using hcube
    have h2 : (∏ r : Fin D, ∫ t in Icc1, |t| ^ (p - 1)) =
        ∏ _r : Fin D, ((2 : ℝ) ^ (1 - p) / p) := by
      apply Finset.prod_congr rfl
      intro r _
      simpa [Icc1] using habs
    calc ∫ θ in Q, Wt θ
        = ∏ r : Fin D, ∫ t in Icc1, |t| ^ (p - 1) := h1
      _ = ∏ _r : Fin D, ((2 : ℝ) ^ (1 - p) / p) := h2
      _ = ((2 : ℝ) ^ (1 - p) / p) ^ D := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hDir_eq : ∫ θ in Q, ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * Wt θ =
      (∫ t in Icc1, ‖dirichletKernelC B t‖ ^ p * |t| ^ (p - 1)) ^ D := by
    have hfun : (fun θ : Fin D → ℝ =>
        ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * Wt θ) =
        fun θ : Fin D → ℝ => ∏ r : Fin D,
          (‖dirichletKernelC B (θ r)‖ ^ p * |θ r| ^ (p - 1)) := by
      funext θ
      dsimp [Wt]
      have hnorm : ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ =
          ∏ r : Fin D, ‖dirichletKernelC B (θ r)‖ := norm_prod _ _
      rw [hnorm, Finset.prod_mul_distrib,
        prod_rpow_eq Finset.univ (fun r : Fin D => ‖dirichletKernelC B (θ r)‖)
          (fun r _ => norm_nonneg _) p]
    rw [hfun]
    have hcube := integral_cube_prod (D := D)
      (fun (_ : Fin D) (t : ℝ) => ‖dirichletKernelC B t‖ ^ p * |t| ^ (p - 1))
    have h1 : ∫ θ in Q, ∏ r : Fin D,
        (‖dirichletKernelC B (θ r)‖ ^ p * |θ r| ^ (p - 1)) =
        ∏ r : Fin D,
          ∫ t in Icc1, ‖dirichletKernelC B t‖ ^ p * |t| ^ (p - 1) := by
      simpa [Q, Icc1] using hcube
    rw [h1]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hDir_ge : L_dir ^ D ≤
      ∫ θ in Q, ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * Wt θ := by
    rw [hDir_eq]
    exact pow_le_pow_left₀ hL_nonneg (by simpa [Icc1] using hdir) D
  have hLower : L_dir ^ D ≤
      (∫ θ in Q, ‖F θ‖ ^ p * Wt θ) + ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D := by
    have hf_nn : 0 ≤ᵐ[μQ] (fun θ : Fin D → ℝ =>
        ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * Wt θ) := by
      filter_upwards with θ
      have hWt_nn : 0 ≤ Wt θ := by
        dsimp [Wt]
        exact Finset.prod_nonneg (fun r _ => Real.rpow_nonneg (abs_nonneg _) (p - 1))
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hWt_nn
    have hg_int : Integrable (fun θ : Fin D → ℝ =>
        ‖F θ‖ ^ p * Wt θ + ε ^ p * Wt θ) μQ :=
      hF_integrable.add (hWt_int.const_mul (ε ^ p))
    have hpoint : ∀ᵐ θ ∂μQ,
        ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * Wt θ ≤
          ‖F θ‖ ^ p * Wt θ + ε ^ p * Wt θ := by
      filter_upwards with θ
      have htri : ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ≤ ‖F θ‖ + ε := by
        calc ‖∏ r : Fin D, dirichletKernelC B (θ r)‖
            = ‖F θ + (∏ r : Fin D, dirichletKernelC B (θ r) - F θ)‖ := by ring_nf
          _ ≤ ‖F θ‖ + ‖∏ r : Fin D, dirichletKernelC B (θ r) - F θ‖ := norm_add_le _ _
          _ = ‖F θ‖ + ‖F θ - ∏ r : Fin D, dirichletKernelC B (θ r)‖ := by rw [norm_sub_rev]
          _ ≤ ‖F θ‖ + ε := by linarith [hErr_theta θ]
      have hpow := Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
      have hsum : (‖F θ‖ + ε) ^ p ≤ ‖F θ‖ ^ p + ε ^ p :=
        Real.rpow_add_le_add_rpow (a := ‖F θ‖) (b := ε) (p := p)
          (norm_nonneg _) hε_nonneg hp0.le hp1.le
      have hWt_nn : 0 ≤ Wt θ := by
        dsimp [Wt]
        exact Finset.prod_nonneg (fun r _ => Real.rpow_nonneg (abs_nonneg _) (p - 1))
      calc ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * Wt θ
          ≤ (‖F θ‖ + ε) ^ p * Wt θ := mul_le_mul_of_nonneg_right hpow hWt_nn
        _ ≤ (‖F θ‖ ^ p + ε ^ p) * Wt θ := mul_le_mul_of_nonneg_right hsum hWt_nn
        _ = ‖F θ‖ ^ p * Wt θ + ε ^ p * Wt θ := by ring
    have hmono := MeasureTheory.integral_mono_of_nonneg hf_nn hg_int hpoint
    calc L_dir ^ D
        ≤ ∫ θ in Q, ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * Wt θ := hDir_ge
      _ ≤ ∫ θ in Q, (‖F θ‖ ^ p * Wt θ + ε ^ p * Wt θ) := hmono
      _ = (∫ θ in Q, ‖F θ‖ ^ p * Wt θ) + ∫ θ in Q, ε ^ p * Wt θ := by
          rw [MeasureTheory.integral_add hF_integrable (hWt_int.const_mul (ε ^ p))]
      _ = (∫ θ in Q, ‖F θ‖ ^ p * Wt θ) + ε ^ p * ∫ θ in Q, Wt θ := by
          rw [MeasureTheory.integral_const_mul]
      _ = (∫ θ in Q, ‖F θ‖ ^ p * Wt θ) +
            ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D := by
          rw [hWt_integral]
  have hUpper : (∫ θ in Q, ‖F θ‖ ^ p * Wt θ) ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p * C_atom ^ D := by
    have hI_le_G : ∫ θ in Q, ‖F θ‖ ^ p * Wt θ ≤
        ∫ θ in Q, (∑ k : Fin N, ‖w k‖ ^ p *
          ∏ r : Fin D, h1d k r (θ r)) := by
      have hf_nn : 0 ≤ᵐ[μQ] (fun θ : Fin D → ℝ => ‖F θ‖ ^ p * Wt θ) := by
        filter_upwards with θ
        have hWt_nn : 0 ≤ Wt θ := by
          dsimp [Wt]
          exact Finset.prod_nonneg (fun r _ => Real.rpow_nonneg (abs_nonneg _) (p - 1))
        exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hWt_nn
      exact MeasureTheory.integral_mono_of_nonneg hf_nn hG_int
        (Filter.Eventually.of_forall hF_bound)
    have hG_eq : ∫ θ in Q, (∑ k : Fin N, ‖w k‖ ^ p *
        ∏ r : Fin D, h1d k r (θ r)) =
        ∑ k : Fin N, ‖w k‖ ^ p * ∏ r : Fin D, ∫ t in Icc1, h1d k r t := by
      change ∫ θ : Fin D → ℝ, (∑ k : Fin N, ‖w k‖ ^ p *
        ∏ r : Fin D, h1d k r (θ r)) ∂μQ = _
      rw [MeasureTheory.integral_finsetSum Finset.univ]
      · apply Finset.sum_congr rfl
        intro k _
        rw [MeasureTheory.integral_const_mul]
        congr 1
        have hcube := integral_cube_prod (D := D) (fun r (t : ℝ) => h1d k r t)
        simpa [Q, Icc1, μQ] using hcube
      · intro k _
        exact (hprod_int k).const_mul (‖w k‖ ^ p)
    have hper_le : ∀ k : Fin N, ∀ r : Fin D,
        ∫ t in Icc1, h1d k r t ≤ C_atom := by
      intro k r
      simpa [h1d, Icc1] using hper (y k r) (hy k r) (ξ k r)
    have hfactor_le : ∀ k : Fin N,
        ∏ r : Fin D, ∫ t in Icc1, h1d k r t ≤ C_atom ^ D := by
      intro k
      have hnonneg : ∀ r ∈ (Finset.univ : Finset (Fin D)),
          0 ≤ ∫ t in Icc1, h1d k r t := by
        intro r _
        apply MeasureTheory.integral_nonneg
        intro t
        dsimp [h1d]
        exact mul_nonneg
          (Real.rpow_nonneg (periodicGaussian1D_nonneg_any (ξ k r) t) p)
          (Real.rpow_nonneg (abs_nonneg t) (p - 1))
      calc ∏ r : Fin D, ∫ t in Icc1, h1d k r t
          ≤ ∏ _r : Fin D, C_atom :=
            Finset.prod_le_prod₀ hnonneg (fun r _ => hper_le k r)
        _ = C_atom ^ D := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum_le : ∑ k : Fin N, ‖w k‖ ^ p *
        ∏ r : Fin D, ∫ t in Icc1, h1d k r t ≤
        C_atom ^ D * ∑ k : Fin N, ‖w k‖ ^ p := by
      calc ∑ k : Fin N, ‖w k‖ ^ p * ∏ r : Fin D, ∫ t in Icc1, h1d k r t
          ≤ ∑ k : Fin N, ‖w k‖ ^ p * C_atom ^ D := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul_of_nonneg_left (hfactor_le k)
              (Real.rpow_nonneg (norm_nonneg _) p)
        _ = (∑ k : Fin N, ‖w k‖ ^ p) * C_atom ^ D := by
            rw [Finset.sum_mul]
        _ = C_atom ^ D * ∑ k : Fin N, ‖w k‖ ^ p := by ring
    have hpow_sum := finset_sum_rpow_le_card_mul_sum_rpow
      (fun k : Fin N => ‖w k‖) (fun k => norm_nonneg _) hp0 hp1
    have hW_le : (∑ k : Fin N, ‖w k‖) ^ p ≤ W_max ^ p :=
      Real.rpow_le_rpow (Finset.sum_nonneg (fun k _ => norm_nonneg _)) hW hp0.le
    calc ∫ θ in Q, ‖F θ‖ ^ p * Wt θ
        ≤ ∫ θ in Q, (∑ k : Fin N, ‖w k‖ ^ p *
            ∏ r : Fin D, h1d k r (θ r)) := hI_le_G
      _ = ∑ k : Fin N, ‖w k‖ ^ p *
            ∏ r : Fin D, ∫ t in Icc1, h1d k r t := hG_eq
      _ ≤ C_atom ^ D * ∑ k : Fin N, ‖w k‖ ^ p := hsum_le
      _ ≤ C_atom ^ D * ((N : ℝ) ^ (1 - p) * (∑ k : Fin N, ‖w k‖) ^ p) :=
          mul_le_mul_of_nonneg_left hpow_sum (pow_nonneg hC.le D)
      _ ≤ C_atom ^ D * ((N : ℝ) ^ (1 - p) * W_max ^ p) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC.le D)
          exact mul_le_mul_of_nonneg_left hW_le
            (Real.rpow_nonneg (Nat.cast_nonneg N) (1 - p))
      _ = (N : ℝ) ^ (1 - p) * W_max ^ p * C_atom ^ D := by ring
  have h1 : L_dir ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D ≤
      ∫ θ in Q, ‖F θ‖ ^ p * Wt θ := sub_le_iff_le_add.mpr hLower
  exact le_trans h1 hUpper

theorem bounded_total_weight_complex_term_lower_bound_core {D N : ℕ}
    {ε p L_dir W_max C_atom : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hC : 0 < C_atom) (hWmax : 0 < W_max)
    (hMain : L_dir ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p * C_atom ^ D)
    (hpos : 0 ≤ (L_dir / C_atom) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * C_atom)) ^ D) :
    (((L_dir / C_atom) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * C_atom)) ^ D) / W_max ^ p) ^
        (1 / (1 - p)) ≤ (N : ℝ) := by
  have hCpow : 0 < C_atom ^ D := pow_pos hC D
  have hWmaxpow : 0 < W_max ^ p := Real.rpow_pos_of_pos hWmax p
  have hJrewrite : (2 : ℝ) ^ (1 - p) / (p * C_atom) =
      ((2 : ℝ) ^ (1 - p) / p) / C_atom := by
    field_simp [hp0.ne', hC.ne']
  have hMainDiv : (L_dir ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D) / C_atom ^ D ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p := by
    rw [div_le_iff₀ hCpow]
    calc L_dir ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D
        ≤ (N : ℝ) ^ (1 - p) * W_max ^ p * C_atom ^ D := hMain
      _ = (N : ℝ) ^ (1 - p) * W_max ^ p * C_atom ^ D := rfl
  have hExprEq : (L_dir / C_atom) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * C_atom)) ^ D =
      (L_dir ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D) / C_atom ^ D := by
    rw [hJrewrite, div_pow, div_pow]
    ring
  let X : ℝ := ((L_dir / C_atom) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * C_atom)) ^ D) / W_max ^ p
  have hXle : X ≤ (N : ℝ) ^ (1 - p) := by
    rw [div_le_iff₀ hWmaxpow]
    calc (L_dir / C_atom) ^ D -
          ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * C_atom)) ^ D
        = (L_dir ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D) / C_atom ^ D := hExprEq
      _ ≤ (N : ℝ) ^ (1 - p) * W_max ^ p := hMainDiv
  have hXnonneg : 0 ≤ X := div_nonneg hpos hWmaxpow.le
  have hexp_pos : 0 ≤ 1 / (1 - p) := by positivity
  have hraise := Real.rpow_le_rpow hXnonneg hXle hexp_pos
  have hrhs : ((N : ℝ) ^ (1 - p)) ^ (1 / (1 - p)) = (N : ℝ) := by
    have hmul : (1 - p) * (1 / (1 - p)) = 1 := by
      field_simp [sub_ne_zero.mpr hp1.ne']
    rw [← Real.rpow_mul (Nat.cast_nonneg N) (1 - p) (1 / (1 - p)), hmul, Real.rpow_one]
  rw [hrhs] at hraise
  simpa [X] using hraise

theorem weighted_l1_to_unweighted_l1_complexDiag {D N B : ℕ} (hD : 1 ≤ D) (hB : 2 ≤ B)
    {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ} (hy : ∀ k r, 0 < y k r)
    {ε : ℝ}
    (hErr : ∑' z : Fin D → ℤ,
      (1 + (Finset.univ.sup'
        (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty)
        (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 *
        ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε) :
    ∑' z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε := by
  classical
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    have hBnat : 0 < B := by omega
    exact_mod_cast hBnat
  let H : (Finset.univ : Finset (Fin D)).Nonempty :=
    ⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩
  let wt : (Fin D → ℤ) → ℝ := fun z =>
    (1 + (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4
  have hwt_ge_one : ∀ z : Fin D → ℤ, 1 ≤ wt z := by
    intro z
    have hsup : 0 ≤ Finset.univ.sup' H (fun i => |(z i : ℝ)|) := by
      have h := Finset.le_sup' (s := Finset.univ) (f := fun i : Fin D => |(z i : ℝ)|)
        (b := (⟨0, by omega⟩ : Fin D)) (Finset.mem_univ _)
      exact le_trans (abs_nonneg _) h
    have hbase : (1 : ℝ) ≤
        1 + (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ) := by
      have hnn : 0 ≤ (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ) :=
        div_nonneg hsup hBpos.le
      linarith
    calc (1 : ℝ) = 1 ^ 4 := by norm_num
      _ ≤ (1 + (Finset.univ.sup' H (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) hbase 4
  have hsum_unweighted : Summable (fun z : Fin D → ℤ =>
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖) :=
    summable_norm_complexDiagSuperposition_sub_box w y c ξ hy
  have hsum_weighted : Summable (fun z : Fin D → ℤ =>
      wt z * ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖) :=
    summable_norm_complexDiagSuperposition_sub_box_weighted hD hB w y c ξ hy
  have hle : ∀ z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤
        wt z * ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ := by
    intro z
    calc ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖
        = 1 * ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ := by ring
      _ ≤ wt z * ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ :=
          mul_le_mul_of_nonneg_right (hwt_ge_one z) (norm_nonneg _)
  have hsum_le : (∑' z : Fin D → ℤ,
        ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖) ≤
      ∑' z : Fin D → ℤ,
        wt z * ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ :=
    Summable.tsum_le_tsum hle hsum_unweighted hsum_weighted
  refine le_trans hsum_le ?_
  simpa [wt, H] using hErr

/-! ## Section 2.3: Unconditional complex-diagonal weighted `L^p` and total-weight lower bounds -/

theorem complexDiag_weighted_lp_bound {D N B : ℕ}
    (_hD : 1 ≤ D) (hB : 2 ≤ B) {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε W_max : ℝ} (_hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) (_hWmax : 0 < W_max)
    (hy : ∀ k r, 0 < y k r) (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε) :
    (lpDirichletLower B p) ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p * (lpGaussianConst p) ^ D := by
  exact complexDiag_weighted_lp_bound_core (D := D) (N := N) (B := B)
    (w := w) (y := y) (c := c) (ξ := ξ) (p := p) (ε := ε) (W_max := W_max)
    (L_dir := lpDirichletLower B p) (C_atom := lpGaussianConst p)
    hp0 hp1 (lpGaussianConst_pos hp0) (lpDirichletLower_nonneg hp0 hp1) hy hErr hW
    (fun y hy c ξ θ => by
      simpa [diagTerm1D] using complexDiagAtom_1d_fourier_norm_le hy c ξ θ)
    (fun y hy ξ => periodicGaussian1D_weighted_lp_le hy hp0 hp1 ξ)
    (dirichlet_weighted_lp_ge hB hp0 hp1)
    (integral_rpow_abs_sub_one_Icc p hp0)

theorem bounded_total_weight_complex_term_lower_bound {D N B : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε W_max : ℝ} (hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max)
    (hy : ∀ k r, 0 < y k r) (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε)
    (hpos : 0 ≤ (lpDirichletLower B p / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) :
    (((lpDirichletLower B p / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^
      (1 / (1 - p)) ≤ (N : ℝ) := by
  have hMain := complexDiag_weighted_lp_bound (D := D) (N := N) (B := B)
    hD hB hε hp0 hp1 hWmax hy hW hErr
  exact bounded_total_weight_complex_term_lower_bound_core (D := D) (N := N)
    (ε := ε) (p := p) (L_dir := lpDirichletLower B p)
    (W_max := W_max) (C_atom := lpGaussianConst p)
    hp0 hp1 (lpGaussianConst_pos hp0) hWmax hMain hpos

theorem bounded_total_weight_complex_term_lower_bound_weighted_l1 {D N B : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε W_max : ℝ} (hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max)
    (hy : ∀ k r, 0 < y k r) (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      (1 + (Finset.univ.sup'
        (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty)
        (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 *
        ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε)
    (hpos : 0 ≤ (lpDirichletLower B p / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) :
    (((lpDirichletLower B p / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^
      (1 / (1 - p)) ≤ (N : ℝ) := by
  have hErrU : ∑' z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε :=
    weighted_l1_to_unweighted_l1_complexDiag hD hB (w := w) hy (ε := ε) hErr
  exact bounded_total_weight_complex_term_lower_bound hD hB hε hp0 hp1 hWmax hy hW hErrU hpos

theorem bounded_total_weight_complex_term_lower_bound_log_eulerMascheroni {D N B : ℕ}
    (_hD : 1 ≤ D) (hB : 2 ≤ B) {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε W_max : ℝ} (_hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max)
    (hy : ∀ k r, 0 < y k r) (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε)
    (hpos_log : 0 ≤
      ((lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
          (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)) /
        lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) :
    ((((lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
          (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)) /
        lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^
        (1 / (1 - p)) ≤ (N : ℝ) := by
  let L : ℝ := lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
    (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)
  have hLdef : L = lpDirichletLowerLog B p := rfl
  have hL_nonneg : 0 ≤ L := by
    rw [hLdef]
    exact (lpDirichletLowerLog_pos hB hp0 hp1).le
  have h1d : ∀ (y : ℝ) (_hy : 0 < y) (c ξ θ : ℝ),
      ‖∑' z : ℤ, diagTerm1D y c ξ θ z‖ ≤ periodicGaussian1D y ξ θ :=
    fun y hy c ξ θ => by
      simpa [diagTerm1D] using complexDiagAtom_1d_fourier_norm_le hy c ξ θ
  have hper : ∀ (y : ℝ) (_hy : 0 < y) (ξ : ℝ),
      ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1) ≤ lpGaussianConst p :=
    fun y hy ξ => periodicGaussian1D_weighted_lp_le hy hp0 hp1 ξ
  have hdir : L ≤ ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) := by
    have h1 := lpDirichletLower_ge_log_eulerMascheroni (B := B) hB (p := p) hp0
    have h2 := dirichlet_weighted_lp_ge (B := B) hB (p := p) hp0 hp1
    exact le_trans (by simpa [L] using h1) h2
  have hMain : L ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p * (lpGaussianConst p) ^ D :=
    complexDiag_weighted_lp_bound_core (D := D) (N := N) (B := B)
      (w := w) (y := y) (c := c) (ξ := ξ) (p := p) (ε := ε) (W_max := W_max)
      (L_dir := L) (C_atom := lpGaussianConst p)
      hp0 hp1 (lpGaussianConst_pos hp0) hL_nonneg hy hErr hW h1d hper hdir
      (integral_rpow_abs_sub_one_Icc p hp0)
  have hposL : 0 ≤ (L / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D := by
    simpa [L] using hpos_log
  have hcore := bounded_total_weight_complex_term_lower_bound_core
    (D := D) (N := N) (ε := ε) (p := p) (L_dir := L)
    (W_max := W_max) (C_atom := lpGaussianConst p)
    hp0 hp1 (lpGaussianConst_pos hp0) hWmax hMain hposL
  simpa [L] using hcore

theorem bounded_total_weight_complex_term_lower_bound_log_neg_one_eighth {D N B : ℕ}
    (_hD : 1 ≤ D) (hB : 2 ≤ B) {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε W_max : ℝ} (_hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max)
    (hy : ∀ k r, 0 < y k r) (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε)
    (hpos_log : 0 ≤
      ((lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
          (Real.log (B / 2 : ℕ) - (1 / 8 : ℝ))) / lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) :
    ((((lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
          (Real.log (B / 2 : ℕ) - (1 / 8 : ℝ))) / lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^
        (1 / (1 - p)) ≤ (N : ℝ) := by
  let L : ℝ := lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
    (Real.log (B / 2 : ℕ) - (1 / 8 : ℝ))
  have hL_nonneg : 0 ≤ L :=
    (SharpDirichletWeightedLp.lpDirichletLowerSharpLog_neg_one_eighth_pos hB hp0 hp1).le
  have h1d : ∀ (y : ℝ) (_hy : 0 < y) (c ξ θ : ℝ),
      ‖∑' z : ℤ, diagTerm1D y c ξ θ z‖ ≤ periodicGaussian1D y ξ θ :=
    fun y hy c ξ θ => by
      simpa [diagTerm1D] using complexDiagAtom_1d_fourier_norm_le hy c ξ θ
  have hper : ∀ (y : ℝ) (_hy : 0 < y) (ξ : ℝ),
      ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1) ≤ lpGaussianConst p :=
    fun y hy ξ => periodicGaussian1D_weighted_lp_le hy hp0 hp1 ξ
  have hdir : L ≤ ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) := by
    have h1 := lpDirichletLower_ge_log_neg_one_eighth (B := B) hB (p := p) hp0
    have h2 := dirichlet_weighted_lp_ge (B := B) hB (p := p) hp0 hp1
    exact le_trans (by simpa [L] using h1) h2
  have hMain : L ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p * (lpGaussianConst p) ^ D :=
    complexDiag_weighted_lp_bound_core (D := D) (N := N) (B := B)
      (w := w) (y := y) (c := c) (ξ := ξ) (p := p) (ε := ε) (W_max := W_max)
      (L_dir := L) (C_atom := lpGaussianConst p)
      hp0 hp1 (lpGaussianConst_pos hp0) hL_nonneg hy hErr hW h1d hper hdir
      (integral_rpow_abs_sub_one_Icc p hp0)
  have hposL : 0 ≤ (L / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D := by
    simpa [L] using hpos_log
  have hcore := bounded_total_weight_complex_term_lower_bound_core
    (D := D) (N := N) (ε := ε) (p := p) (L_dir := L)
    (W_max := W_max) (C_atom := lpGaussianConst p)
    hp0 hp1 (lpGaussianConst_pos hp0) hWmax hMain hposL
  simpa [L] using hcore

theorem bounded_total_weight_complex_term_lower_bound_log_half {D N B : ℕ}
    (_hD : 1 ≤ D) (hB : 2 ≤ B) {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε W_max : ℝ} (_hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max)
    (hy : ∀ k r, 0 < y k r) (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε)
    (hpos_log : 0 ≤
      ((lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
          (Real.log (B / 2 : ℕ) + -(1 / 2 : ℝ))) / lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) :
    ((((lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
          (Real.log (B / 2 : ℕ) + -(1 / 2 : ℝ))) / lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^
        (1 / (1 - p)) ≤ (N : ℝ) := by
  let L : ℝ := lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
    (Real.log (B / 2 : ℕ) + -(1 / 2 : ℝ))
  have hL_nonneg : 0 ≤ L := by
    have hM : 1 ≤ B / 2 := by omega
    have hlogM : 0 ≤ Real.log (B / 2 : ℕ) := by
      apply Real.log_nonneg
      exact_mod_cast hM
    have hmain := lpMainLobeBound_ge_one hp0 hp1
    have hpi : (1 : ℝ) ≤ Real.pi ^ p := by
      have h1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      exact Real.one_le_rpow h1 hp0.le
    have hW1 : lpWallisArch p ≤ 1 := by
      have hEq := SharpDirichletWeightedLp.integral_sin_pi_rpow_eq_wallis hp0
      have hle : ∫ u in (0 : ℝ)..1, (Real.sin (Real.pi * u)) ^ p ≤ ∫ _u in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact ((Real.continuous_rpow_const hp0.le).comp
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
        · exact intervalIntegrable_const
        · intro u hu
          have hs0 : 0 ≤ Real.sin (Real.pi * u) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1)
              (by nlinarith [Real.pi_pos, hu.2])
          have hs1 : Real.sin (Real.pi * u) ≤ 1 := Real.sin_le_one _
          have hr := Real.rpow_le_rpow hs0 hs1 hp0.le
          simpa using hr
      rw [hEq] at hle
      simpa [lpWallisArch] using hle
    have hW0 : 0 ≤ lpWallisArch p := (SharpDirichletWeightedLp.lpWallisArch_pos hp0).le
    have hpi0 : (0 : ℝ) < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos p
    have hcoef_le : 2 * lpWallisArch p / Real.pi ^ p ≤ 2 := by
      rw [div_le_iff₀ hpi0]
      nlinarith [hpi, hW1]
    have hcoef_nonneg : 0 ≤ 2 * lpWallisArch p / Real.pi ^ p :=
      div_nonneg (mul_nonneg (by norm_num) hW0) hpi0.le
    have hbr : -(1 / 2 : ℝ) ≤ Real.log (B / 2 : ℕ) + -(1 / 2 : ℝ) := by linarith
    have hmul1 : 2 * (-(1 / 2 : ℝ)) ≤
        (2 * lpWallisArch p / Real.pi ^ p) * (-(1 / 2 : ℝ)) := by
      nlinarith [hcoef_nonneg, hcoef_le]
    have hmul2 := mul_le_mul_of_nonneg_left hbr hcoef_nonneg
    dsimp [L]
    linarith
  have h1d : ∀ (y : ℝ) (_hy : 0 < y) (c ξ θ : ℝ),
      ‖∑' z : ℤ, diagTerm1D y c ξ θ z‖ ≤ periodicGaussian1D y ξ θ :=
    fun y hy c ξ θ => by
      simpa [diagTerm1D] using complexDiagAtom_1d_fourier_norm_le hy c ξ θ
  have hper : ∀ (y : ℝ) (_hy : 0 < y) (ξ : ℝ),
      ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1) ≤ lpGaussianConst p :=
    fun y hy ξ => periodicGaussian1D_weighted_lp_le hy hp0 hp1 ξ
  have hdir : L ≤ ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) := by
    have h1 := lpDirichletLower_ge_log_half (B := B) hB (p := p) hp0
    have h2 := dirichlet_weighted_lp_ge (B := B) hB (p := p) hp0 hp1
    exact le_trans (by simpa [L] using h1) h2
  have hMain : L ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p * (lpGaussianConst p) ^ D :=
    complexDiag_weighted_lp_bound_core (D := D) (N := N) (B := B)
      (w := w) (y := y) (c := c) (ξ := ξ) (p := p) (ε := ε) (W_max := W_max)
      (L_dir := L) (C_atom := lpGaussianConst p)
      hp0 hp1 (lpGaussianConst_pos hp0) hL_nonneg hy hErr hW h1d hper hdir
      (integral_rpow_abs_sub_one_Icc p hp0)
  have hposL : 0 ≤ (L / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D := by
    simpa [L] using hpos_log
  have hcore := bounded_total_weight_complex_term_lower_bound_core
    (D := D) (N := N) (ε := ε) (p := p) (L_dir := L)
    (W_max := W_max) (C_atom := lpGaussianConst p)
    hp0 hp1 (lpGaussianConst_pos hp0) hWmax hMain hposL
  simpa [L] using hcore

/-! ## Section 2.4: SPD Gaussian weighted `L^p` bound -/

private lemma integrableOn_exp_neg_mul_sq_abs_rpow {α : ℝ} (hα : 0 < α)
    {p : ℝ} (hp0 : 0 < p) :
    IntegrableOn (fun t : ℝ => Real.exp (-α * t ^ 2) * |t| ^ (p - 1)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := α) hα (s := p - 1) (by linarith)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  dsimp only
  rw [abs_of_pos ht0, mul_comm]

private lemma integrable_exp_neg_mul_sq_abs_rpow {α : ℝ} (hα : 0 < α)
    {p : ℝ} (hp0 : 0 < p) :
    Integrable (fun t : ℝ => Real.exp (-α * t ^ 2) * |t| ^ (p - 1)) := by
  let f : ℝ → ℝ := fun t => Real.exp (-α * t ^ 2) * |t| ^ (p - 1)
  have hf_even : ∀ t : ℝ, f (-t) = f t := by
    intro t; simp [f]
  have hpos : IntegrableOn f (Ioi 0) volume := integrableOn_exp_neg_mul_sq_abs_rpow hα hp0
  have hnegPres : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hneg_emb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := measurableEmbedding_neg
  have hneg_img : (Neg.neg : ℝ → ℝ) '' (Ioi 0) = Iio 0 := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩
      have hs0 : 0 < s := hs
      change -s < 0
      linarith
    · intro ht
      have ht0 : t < 0 := ht
      exact ⟨-t, by show 0 < -t; linarith, by simp⟩
  have hfun : f ∘ Neg.neg = f := by
    funext t; exact hf_even t
  have hneg : IntegrableOn f (Iio 0) volume := by
    rw [← hneg_img, hnegPres.integrableOn_image hneg_emb, hfun]
    exact hpos
  have hneg' : IntegrableOn f (Iic 0) volume :=
    hneg.congr_set_ae MeasureTheory.Iio_ae_eq_Iic.symm
  have hunion : IntegrableOn f (Iic 0 ∪ Ioi 0) volume := hneg'.union hpos
  have hu : (Iic (0:ℝ) ∪ Ioi 0) = univ := Set.Iic_union_Ioi
  rw [hu, integrableOn_univ] at hunion
  exact hunion

private lemma integral_exp_neg_mul_sq_abs_rpow_spd {α : ℝ} (hα : 0 < α)
    {p : ℝ} (hp0 : 0 < p) :
    ∫ t : ℝ, Real.exp (-α * t ^ 2) * |t| ^ (p - 1) =
      α ^ (-(p / 2)) * Real.Gamma (p / 2) := by
  let f : ℝ → ℝ := fun t => Real.exp (-α * t ^ 2) * |t| ^ (p - 1)
  have hf_int : Integrable f volume := integrable_exp_neg_mul_sq_abs_rpow hα hp0
  have hpos : IntegrableOn f (Ioi 0) volume := integrableOn_exp_neg_mul_sq_abs_rpow hα hp0
  have hneg : IntegrableOn f (Iic 0) volume := hf_int.restrict
  have hsplit : ∫ t : ℝ, f t = (∫ t in Iic 0, f t) + (∫ t in Ioi 0, f t) :=
    (intervalIntegral.integral_Iic_add_Ioi (f := f) (b := 0) hneg hpos).symm
  have hneg_eq : ∫ t in Iic 0, f t = ∫ t in Ioi 0, f t := by
    have h := integral_comp_neg_Iic (0 : ℝ) (fun t => f (-t))
    simp only [neg_zero, neg_neg] at h
    have h2 : ∫ x in Ioi (0 : ℝ), f (-x) = ∫ x in Ioi 0, f x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      simp [f]
    rw [h, h2]
  have hpos_eval : ∫ t in Ioi 0, f t = α ^ (-(p / 2)) * (1 / 2) * Real.Gamma (p / 2) := by
    have h1 : ∫ t in Ioi 0, f t = ∫ t in Ioi 0, t ^ (p - 1) * Real.exp (-α * t ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := ht
      dsimp only [f]
      rw [abs_of_pos ht0, mul_comm]
    rw [h1]
    have h2 := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := p - 1) (b := α)
      (by norm_num) (by linarith) hα
    have h3 : α ^ (-(p - 1 + 1) / 2) = α ^ (-(p / 2)) := by
      congr 1; ring
    have h4 : Real.Gamma ((p - 1 + 1) / 2) = Real.Gamma (p / 2) := by
      congr 1; ring
    rw [h3, h4] at h2
    have hEq : (∫ t in Ioi 0, t ^ (p - 1) * Real.exp (-α * t ^ 2)) =
        (∫ x in Ioi 0, x ^ (p - 1) * Real.exp (-α * x ^ (2 : ℝ))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp only
      rw [← Real.rpow_two]
    calc (∫ t in Ioi 0, t ^ (p - 1) * Real.exp (-α * t ^ 2))
        = (∫ x in Ioi 0, x ^ (p - 1) * Real.exp (-α * x ^ (2 : ℝ))) := hEq
      _ = α ^ (-(p / 2)) * (1 / 2) * Real.Gamma (p / 2) := h2
  rw [hsplit, hneg_eq, hpos_eval]
  ring

private lemma set_exp_ge_eq_Icc {α : ℝ} (hα : 0 < α) {u μ : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    {t : ℝ | u ≤ Real.exp (-α * (t - μ) ^ 2)} =
      Icc (μ - Real.sqrt (-Real.log u / α)) (μ + Real.sqrt (-Real.log u / α)) := by
  have hlog_nonneg : 0 ≤ -Real.log u := by
    have h := Real.log_nonpos (le_of_lt hu0) hu1
    linarith
  have hsqR : 0 ≤ -Real.log u / α := div_nonneg hlog_nonneg (le_of_lt hα)
  ext t
  have hmem : u ≤ Real.exp (-α * (t - μ) ^ 2) ↔
      |t - μ| ≤ Real.sqrt (-Real.log u / α) := by
    rw [← Real.log_le_iff_le_exp hu0]
    have h1 : Real.log u ≤ -α * (t - μ) ^ 2 ↔ α * (t - μ) ^ 2 ≤ -Real.log u := by
      constructor <;> intro h <;> linarith
    have h2 : α * (t - μ) ^ 2 ≤ -Real.log u ↔ (t - μ) ^ 2 ≤ -Real.log u / α := by
      rw [mul_comm α]
      exact (le_div_iff₀ hα).symm
    have h3 : (t - μ) ^ 2 ≤ -Real.log u / α ↔ |t - μ| ≤ Real.sqrt (-Real.log u / α) := by
      constructor
      · exact Real.abs_le_sqrt
      · intro h
        have h' := (Real.le_sqrt (abs_nonneg (t - μ)) hsqR).mp h
        simpa [sq_abs] using h'
    exact h1.trans (h2.trans h3)
  change (u ≤ Real.exp (-α * (t - μ) ^ 2)) ↔
    μ - Real.sqrt (-Real.log u / α) ≤ t ∧ t ≤ μ + Real.sqrt (-Real.log u / α)
  rw [hmem, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

private lemma set_exp_ge_zero_eq_Icc {α : ℝ} (hα : 0 < α) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    {t : ℝ | u ≤ Real.exp (-α * t ^ 2)} =
      Icc (-Real.sqrt (-Real.log u / α)) (Real.sqrt (-Real.log u / α)) := by
  have h := set_exp_ge_eq_Icc hα (μ := 0) hu0 hu1
  simpa using h

private lemma bathtub_Icc_le {p : ℝ} (hp1 : p < 1)
    {R μ : ℝ} (hR : 0 ≤ R) :
    ∫⁻ t in Icc (μ - R) (μ + R), ENNReal.ofReal (|t| ^ (p - 1)) ≤
      ∫⁻ t in Icc (-R) R, ENNReal.ofReal (|t| ^ (p - 1)) := by
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  have hw_meas : Measurable w := by measurability
  have hpm1 : p - 1 ≤ 0 := by linarith
  have hw_zero : w 0 = 0 := by
    simp only [w, abs_zero]
    rw [Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
    simp
  rcases eq_or_lt_of_le hR with hR0 | hRpos
  · have hE : Icc (μ - R) (μ + R) = {μ} := by
      rw [← hR0]; simp [Set.Icc_self]
    have hA : Icc (-R) R = {0} := by
      rw [← hR0]; simp [Set.Icc_self]
    rw [hE, hA, lintegral_singleton w μ, lintegral_singleton w 0,
      Real.volume_singleton, Real.volume_singleton, mul_zero, mul_zero]
  · let A : Set ℝ := Icc (-R) R
    let E : Set ℝ := Icc (μ - R) (μ + R)
    have hA_meas : MeasurableSet A := measurableSet_Icc
    have hE_meas : MeasurableSet E := measurableSet_Icc
    have hEA_pointwise : ∀ t ∈ E \ A, t ≠ 0 → w t ≤ ENNReal.ofReal (R ^ (p - 1)) := by
      intro t ht ht0
      rcases ht with ⟨_, htA⟩
      have hnotA : ¬ (-R ≤ t ∧ t ≤ R) := htA
      have habs_gt : R < |t| := by
        by_cases htneg : t < 0
        · rw [abs_of_neg htneg]
          have : ¬ (-R ≤ t) := fun hle => hnotA ⟨hle, by linarith⟩
          linarith
        · rw [abs_of_nonneg (le_of_not_gt htneg)]
          have : ¬ (t ≤ R) := fun hle => hnotA ⟨by linarith, hle⟩
          linarith
      have hrpow_le : |t| ^ (p - 1) ≤ R ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hRpos (le_of_lt habs_gt) hpm1
      exact ENNReal.ofReal_le_ofReal hrpow_le
    have hAE_pointwise : ∀ t ∈ A \ E, t ≠ 0 → ENNReal.ofReal (R ^ (p - 1)) ≤ w t := by
      intro t ht ht0
      rcases ht with ⟨htA, _⟩
      have habs_le : |t| ≤ R := by
        rw [abs_le]
        exact htA
      have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have hrpow_le : R ^ (p - 1) ≤ |t| ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos habs_pos habs_le hpm1
      exact ENNReal.ofReal_le_ofReal hrpow_le
    have hmono_EA : ∫⁻ t in E \ A, w t ≤
        ∫⁻ t in E \ A, ENNReal.ofReal (R ^ (p - 1)) := by
      apply MeasureTheory.lintegral_mono_ae
      rw [MeasureTheory.ae_iff]
      have hset_meas : MeasurableSet
          {t : ℝ | ¬ w t ≤ ENNReal.ofReal (R ^ (p - 1))} := by measurability
      rw [MeasureTheory.Measure.restrict_apply hset_meas]
      refine MeasureTheory.measure_mono_null (t := {0}) ?_ Real.volume_singleton
      intro t ht
      rcases ht with ⟨hnot, htEA⟩
      by_contra ht0
      exact hnot (hEA_pointwise t htEA ht0)
    have hEA_bound : ∫⁻ t in E \ A, w t ≤
        ENNReal.ofReal (R ^ (p - 1)) * volume (E \ A) := by
      refine le_trans hmono_EA ?_
      exact le_of_eq (MeasureTheory.setLIntegral_const _ _)
    have hmono_AE : ∫⁻ t in A \ E, ENNReal.ofReal (R ^ (p - 1)) ≤
        ∫⁻ t in A \ E, w t := by
      apply MeasureTheory.lintegral_mono_ae
      rw [MeasureTheory.ae_iff]
      have hset_meas : MeasurableSet
          {t : ℝ | ¬ ENNReal.ofReal (R ^ (p - 1)) ≤ w t} := by measurability
      rw [MeasureTheory.Measure.restrict_apply hset_meas]
      refine MeasureTheory.measure_mono_null (t := {0}) ?_ Real.volume_singleton
      intro t ht
      rcases ht with ⟨hnot, htAE⟩
      by_contra ht0
      exact hnot (hAE_pointwise t htAE ht0)
    have hAE_bound : ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) ≤
        ∫⁻ t in A \ E, w t := by
      have hconst : ∫⁻ t in A \ E, ENNReal.ofReal (R ^ (p - 1)) =
          ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) :=
        MeasureTheory.setLIntegral_const _ _
      rw [← hconst]
      exact hmono_AE
    have hvolE : volume E = ENNReal.ofReal (2 * R) := by
      rw [show E = Icc (μ - R) (μ + R) from rfl, Real.volume_Icc]
      congr 1
      ring
    have hvolA : volume A = ENNReal.ofReal (2 * R) := by
      rw [show A = Icc (-R) R from rfl, Real.volume_Icc]
      congr 1
      ring
    have hfinEA : volume (E ∩ A) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hvolE]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left)
    have hfinAE : volume (A ∩ E) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hvolA]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left)
    have hvolEA : volume (E \ A) = volume E - volume (E ∩ A) := by
      have hdiff : E \ A = E \ (E ∩ A) := by
        ext t
        constructor
        · rintro ⟨htE, htA⟩
          exact ⟨htE, fun h => htA h.2⟩
        · rintro ⟨htE, hnot⟩
          exact ⟨htE, fun h => hnot ⟨htE, h⟩⟩
      rw [hdiff]
      exact MeasureTheory.measure_sdiff Set.inter_subset_left
        (hE_meas.inter hA_meas).nullMeasurableSet hfinEA
    have hvolAE : volume (A \ E) = volume A - volume (A ∩ E) := by
      have hdiff : A \ E = A \ (A ∩ E) := by
        ext t
        constructor
        · rintro ⟨htA, htE⟩
          exact ⟨htA, fun h => htE h.2⟩
        · rintro ⟨htA, hnot⟩
          exact ⟨htA, fun h => hnot ⟨htA, h⟩⟩
      rw [hdiff]
      exact MeasureTheory.measure_sdiff Set.inter_subset_left
        (hA_meas.inter hE_meas).nullMeasurableSet hfinAE
    have hvol_eq : volume (E \ A) = volume (A \ E) := by
      rw [hvolEA, hvolAE, hvolE, hvolA, Set.inter_comm A E]
    have hsplitE : ∫⁻ t in E, w t =
        (∫⁻ t in E \ A, w t) + (∫⁻ t in E ∩ A, w t) := by
      have hU : (E \ A) ∪ (E ∩ A) = E := by
        ext t
        constructor
        · rintro (⟨htE, _⟩ | ⟨htE, _⟩) <;> exact htE
        · intro htE
          by_cases htA : t ∈ A
          · exact Or.inr ⟨htE, htA⟩
          · exact Or.inl ⟨htE, htA⟩
      calc ∫⁻ t in E, w t = ∫⁻ t in (E \ A) ∪ (E ∩ A), w t := by
              conv_lhs => rw [← hU]
        _ = (∫⁻ t in E \ A, w t) + (∫⁻ t in E ∩ A, w t) :=
            MeasureTheory.lintegral_union (μ := volume) (f := w)
              (A := E \ A) (B := E ∩ A) (hE_meas.inter hA_meas)
              (Set.disjoint_sdiff_inter (s := E) (t := A))
    have hsplitA : ∫⁻ t in A, w t =
        (∫⁻ t in A \ E, w t) + (∫⁻ t in A ∩ E, w t) := by
      have hU : (A \ E) ∪ (A ∩ E) = A := by
        ext t
        constructor
        · rintro (⟨htA, _⟩ | ⟨htA, _⟩) <;> exact htA
        · intro htA
          by_cases htE : t ∈ E
          · exact Or.inr ⟨htA, htE⟩
          · exact Or.inl ⟨htA, htE⟩
      calc ∫⁻ t in A, w t = ∫⁻ t in (A \ E) ∪ (A ∩ E), w t := by
              conv_lhs => rw [← hU]
        _ = (∫⁻ t in A \ E, w t) + (∫⁻ t in A ∩ E, w t) :=
            MeasureTheory.lintegral_union (μ := volume) (f := w)
              (A := A \ E) (B := A ∩ E) (hA_meas.inter hE_meas)
              (Set.disjoint_sdiff_inter (s := A) (t := E))
    rw [hsplitE, hsplitA]
    have hcommon : ∫⁻ t in E ∩ A, w t = ∫⁻ t in A ∩ E, w t := by
      rw [Set.inter_comm E A]
    rw [hcommon]
    calc (∫⁻ t in E \ A, w t) + (∫⁻ t in A ∩ E, w t)
        ≤ ENNReal.ofReal (R ^ (p - 1)) * volume (E \ A) +
            (∫⁻ t in A ∩ E, w t) :=
              add_le_add_left hEA_bound (∫⁻ t in A ∩ E, w t)
      _ = ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) +
            (∫⁻ t in A ∩ E, w t) := by rw [hvol_eq]
      _ ≤ (∫⁻ t in A \ E, w t) + (∫⁻ t in A ∩ E, w t) :=
            add_le_add_left hAE_bound (∫⁻ t in A ∩ E, w t)

private lemma lintegral_exp_neg_mul_sq_abs_rpow_eq {α : ℝ} (hα : 0 < α)
    {p : ℝ} (hp0 : 0 < p) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-α * t ^ 2) * |t| ^ (p - 1)) =
      ENNReal.ofReal (α ^ (-(p / 2)) * Real.Gamma (p / 2)) := by
  have hf_int : Integrable (fun t : ℝ => Real.exp (-α * t ^ 2) * |t| ^ (p - 1)) volume :=
    integrable_exp_neg_mul_sq_abs_rpow hα hp0
  have hf_nn : 0 ≤ᵐ[volume] fun t : ℝ => Real.exp (-α * t ^ 2) * |t| ^ (p - 1) := by
    filter_upwards with t
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (abs_nonneg t) _)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  rw [integral_exp_neg_mul_sq_abs_rpow_spd hα hp0]

private lemma lintegral_Ioc_exp_indicator_mul_le {α p : ℝ} (hα : 0 < α) (hp1 : p < 1)
    (μ u : ℝ) :
    ∫⁻ t : ℝ, (Ioc (0 : ℝ) (Real.exp (-α * (t - μ) ^ 2))).indicator
        (fun _ => (1 : ENNReal)) u * ENNReal.ofReal (|t| ^ (p - 1)) ≤
      ∫⁻ t : ℝ, (Ioc (0 : ℝ) (Real.exp (-α * t ^ 2))).indicator
        (fun _ => (1 : ENNReal)) u * ENNReal.ofReal (|t| ^ (p - 1)) := by
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  have hw_meas : Measurable w := by measurability
  by_cases hu0 : u ≤ 0
  · have hzeroL : ∀ t : ℝ,
        (Ioc (0 : ℝ) (Real.exp (-α * (t - μ) ^ 2))).indicator
          (fun _ => (1 : ENNReal)) u * w t = 0 := by
      intro t
      have hnot : u ∉ Ioc (0 : ℝ) (Real.exp (-α * (t - μ) ^ 2)) :=
        fun h => not_lt_of_ge hu0 h.1
      rw [Set.indicator_of_notMem hnot, zero_mul]
    have hzeroR : ∀ t : ℝ,
        (Ioc (0 : ℝ) (Real.exp (-α * t ^ 2))).indicator
          (fun _ => (1 : ENNReal)) u * w t = 0 := by
      intro t
      have hnot : u ∉ Ioc (0 : ℝ) (Real.exp (-α * t ^ 2)) :=
        fun h => not_lt_of_ge hu0 h.1
      rw [Set.indicator_of_notMem hnot, zero_mul]
    rw [MeasureTheory.lintegral_congr hzeroL, MeasureTheory.lintegral_congr hzeroR]
  · have hu_pos : 0 < u := lt_of_not_ge hu0
    by_cases hu1 : u ≤ 1
    · have hfunL : ∀ t : ℝ,
          (Ioc (0 : ℝ) (Real.exp (-α * (t - μ) ^ 2))).indicator
              (fun _ => (1 : ENNReal)) u * w t =
            ({t : ℝ | u ≤ Real.exp (-α * (t - μ) ^ 2)}).indicator w t := by
        intro t
        by_cases hle : u ≤ Real.exp (-α * (t - μ) ^ 2)
        · have hmem : u ∈ Ioc (0 : ℝ) (Real.exp (-α * (t - μ) ^ 2)) := ⟨hu_pos, hle⟩
          rw [Set.indicator_of_mem hmem]
          rw [one_mul, Set.indicator_of_mem hle]
        · have hnot : u ∉ Ioc (0 : ℝ) (Real.exp (-α * (t - μ) ^ 2)) :=
            fun h => hle h.2
          rw [Set.indicator_of_notMem hnot, zero_mul, Set.indicator_of_notMem hle]
      have hfunR : ∀ t : ℝ,
          (Ioc (0 : ℝ) (Real.exp (-α * t ^ 2))).indicator
              (fun _ => (1 : ENNReal)) u * w t =
            ({t : ℝ | u ≤ Real.exp (-α * t ^ 2)}).indicator w t := by
        intro t
        by_cases hle : u ≤ Real.exp (-α * t ^ 2)
        · have hmem : u ∈ Ioc (0 : ℝ) (Real.exp (-α * t ^ 2)) := ⟨hu_pos, hle⟩
          rw [Set.indicator_of_mem hmem]
          rw [one_mul, Set.indicator_of_mem hle]
        · have hnot : u ∉ Ioc (0 : ℝ) (Real.exp (-α * t ^ 2)) :=
            fun h => hle h.2
          rw [Set.indicator_of_notMem hnot, zero_mul, Set.indicator_of_notMem hle]
      rw [MeasureTheory.lintegral_congr hfunL, MeasureTheory.lintegral_congr hfunR]
      have hmeasL : MeasurableSet {t : ℝ | u ≤ Real.exp (-α * (t - μ) ^ 2)} := by
        measurability
      have hmeasR : MeasurableSet {t : ℝ | u ≤ Real.exp (-α * t ^ 2)} := by
        measurability
      rw [MeasureTheory.lintegral_indicator hmeasL w, MeasureTheory.lintegral_indicator hmeasR w]
      rw [set_exp_ge_eq_Icc hα hu_pos hu1, set_exp_ge_zero_eq_Icc hα hu_pos hu1]
      exact bathtub_Icc_le (p := p) hp1 (Real.sqrt_nonneg _)
    · have hlt1 : 1 < u := lt_of_not_ge hu1
      have hzeroL : ∀ t : ℝ,
          (Ioc (0 : ℝ) (Real.exp (-α * (t - μ) ^ 2))).indicator
            (fun _ => (1 : ENNReal)) u * w t = 0 := by
        intro t
        have hle1 : Real.exp (-α * (t - μ) ^ 2) ≤ 1 :=
          exp_neg_mul_sq_le_one hα (t - μ)
        have hnot : u ∉ Ioc (0 : ℝ) (Real.exp (-α * (t - μ) ^ 2)) :=
          fun h => not_le_of_gt hlt1 (le_trans h.2 hle1)
        rw [Set.indicator_of_notMem hnot, zero_mul]
      have hzeroR : ∀ t : ℝ,
          (Ioc (0 : ℝ) (Real.exp (-α * t ^ 2))).indicator
            (fun _ => (1 : ENNReal)) u * w t = 0 := by
        intro t
        have hle1 : Real.exp (-α * t ^ 2) ≤ 1 := exp_neg_mul_sq_le_one hα t
        have hnot : u ∉ Ioc (0 : ℝ) (Real.exp (-α * t ^ 2)) :=
          fun h => not_le_of_gt hlt1 (le_trans h.2 hle1)
        rw [Set.indicator_of_notMem hnot, zero_mul]
      rw [MeasureTheory.lintegral_congr hzeroL, MeasureTheory.lintegral_congr hzeroR]

private lemma lintegral_exp_neg_mul_sq_abs_rpow_shift_le {α : ℝ} (hα : 0 < α)
    {p : ℝ} (hp1 : p < 1) (μ : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-α * (t - μ) ^ 2) * |t| ^ (p - 1)) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-α * t ^ 2) * |t| ^ (p - 1)) := by
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  have hw_meas : Measurable w := by measurability
  have hind_single : ∀ c : ℝ, Measurable
      (fun u : ℝ => (Ioc (0 : ℝ) c).indicator (fun _ => (1 : ENNReal)) u) := by
    intro c
    exact (measurable_const (a := (1 : ENNReal))).indicator measurableSet_Ioc
  let F1 : ℝ → ℝ → ENNReal := fun t u =>
    (Ioc (0 : ℝ) (Real.exp (-α * (t - μ) ^ 2))).indicator
      (fun _ => (1 : ENNReal)) u * w t
  let F0 : ℝ → ℝ → ENNReal := fun t u =>
    (Ioc (0 : ℝ) (Real.exp (-α * t ^ 2))).indicator
      (fun _ => (1 : ENNReal)) u * w t
  have hc1 : Measurable (fun t : ℝ => Real.exp (-α * (t - μ) ^ 2)) := by measurability
  have hc0 : Measurable (fun t : ℝ => Real.exp (-α * t ^ 2)) := by measurability
  have hind_prod : ∀ c : ℝ → ℝ, Measurable c → MeasurableSet
      {q : ℝ × ℝ | q.2 ∈ Ioc (0 : ℝ) (c q.1)} := by
    intro c hc
    have h1 : MeasurableSet {q : ℝ × ℝ | (0 : ℝ) < q.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ c q.1} :=
      measurableSet_le measurable_snd (hc.comp measurable_fst)
    convert h1.inter h2 using 1
    ext q
    simp [Set.mem_Ioc]
  have hF1_meas : AEMeasurable (Function.uncurry F1) (volume.prod volume) := by
    have h : Measurable (fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Ioc (0 : ℝ) (Real.exp (-α * (q.1 - μ) ^ 2))}).indicator
          (fun _ => (1 : ENNReal)) q * w q.1) :=
      ((measurable_const (a := (1 : ENNReal))).indicator
        (hind_prod _ hc1)).mul (hw_meas.comp measurable_fst)
    exact h.aemeasurable
  have hF0_meas : AEMeasurable (Function.uncurry F0) (volume.prod volume) := by
    have h : Measurable (fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Ioc (0 : ℝ) (Real.exp (-α * q.1 ^ 2))}).indicator
          (fun _ => (1 : ENNReal)) q * w q.1) :=
      ((measurable_const (a := (1 : ENNReal))).indicator
        (hind_prod _ hc0)).mul (hw_meas.comp measurable_fst)
    exact h.aemeasurable
  have hfactor1 : ∀ t : ℝ,
      ENNReal.ofReal (Real.exp (-α * (t - μ) ^ 2) * |t| ^ (p - 1)) =
        ENNReal.ofReal (Real.exp (-α * (t - μ) ^ 2)) * w t := by
    intro t
    rw [ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
  have hfactor0 : ∀ t : ℝ,
      ENNReal.ofReal (Real.exp (-α * t ^ 2) * |t| ^ (p - 1)) =
        ENNReal.ofReal (Real.exp (-α * t ^ 2)) * w t := by
    intro t
    rw [ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
  calc ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-α * (t - μ) ^ 2) * |t| ^ (p - 1))
      = ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-α * (t - μ) ^ 2)) * w t :=
          MeasureTheory.lintegral_congr hfactor1
    _ = ∫⁻ t : ℝ, (∫⁻ u : ℝ,
          (Ioc (0 : ℝ) (Real.exp (-α * (t - μ) ^ 2))).indicator
            (fun _ => (1 : ENNReal)) u) * w t := by
          apply MeasureTheory.lintegral_congr
          intro t
          rw [ofReal_eq_lintegral_indicator_Ioc]
    _ = ∫⁻ t : ℝ, ∫⁻ u : ℝ, F1 t u := by
          apply MeasureTheory.lintegral_congr
          intro t
          exact (MeasureTheory.lintegral_mul_const (w t) (hind_single _)).symm
    _ = ∫⁻ u : ℝ, ∫⁻ t : ℝ, F1 t u :=
          MeasureTheory.lintegral_lintegral_swap hF1_meas
    _ ≤ ∫⁻ u : ℝ, ∫⁻ t : ℝ, F0 t u := by
          apply MeasureTheory.lintegral_mono
          intro u
          exact lintegral_Ioc_exp_indicator_mul_le hα hp1 μ u
    _ = ∫⁻ t : ℝ, ∫⁻ u : ℝ, F0 t u :=
          (MeasureTheory.lintegral_lintegral_swap hF0_meas).symm
    _ = ∫⁻ t : ℝ, (∫⁻ u : ℝ,
          (Ioc (0 : ℝ) (Real.exp (-α * t ^ 2))).indicator
            (fun _ => (1 : ENNReal)) u) * w t := by
          apply MeasureTheory.lintegral_congr
          intro t
          exact MeasureTheory.lintegral_mul_const (w t) (hind_single _)
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-α * t ^ 2)) * w t := by
          apply MeasureTheory.lintegral_congr
          intro t
          rw [ofReal_eq_lintegral_indicator_Ioc]
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-α * t ^ 2) * |t| ^ (p - 1)) :=
          MeasureTheory.lintegral_congr (fun t => (hfactor0 t).symm)

private lemma sqrt_rpow_eq_rpow_half {a p : ℝ} (ha : 0 ≤ a) :
    Real.sqrt a ^ p = a ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha]
  congr 1
  ring

private lemma lintegral_one_dim_factor_le {a p : ℝ} (ha : 0 < a)
    (hp0 : 0 < p) (hp1 : p < 1) (μ : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal
        ((Real.sqrt a * Real.exp (-Real.pi * a * (t - μ) ^ 2)) ^ p * |t| ^ (p - 1)) ≤
      ENNReal.ofReal (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) := by
  have hα : 0 < p * Real.pi * a := mul_pos (mul_pos hp0 Real.pi_pos) ha
  have hfac : ∀ t : ℝ,
      ENNReal.ofReal ((Real.sqrt a * Real.exp (-Real.pi * a * (t - μ) ^ 2)) ^ p *
          |t| ^ (p - 1)) =
        ENNReal.ofReal (a ^ (p / 2)) *
          ENNReal.ofReal (Real.exp (-(p * Real.pi * a) * (t - μ) ^ 2) * |t| ^ (p - 1)) := by
    intro t
    have hreal : (Real.sqrt a * Real.exp (-Real.pi * a * (t - μ) ^ 2)) ^ p * |t| ^ (p - 1) =
        a ^ (p / 2) * (Real.exp (-(p * Real.pi * a) * (t - μ) ^ 2) * |t| ^ (p - 1)) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg a) (le_of_lt (Real.exp_pos _))]
      rw [sqrt_rpow_eq_rpow_half (le_of_lt ha)]
      rw [exp_rpow_eq_exp_mul]
      have hexp : -Real.pi * a * (t - μ) ^ 2 * p = -(p * Real.pi * a) * (t - μ) ^ 2 := by ring
      rw [hexp]
      ring
    rw [hreal, ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ha) _)]
  rw [MeasureTheory.lintegral_congr hfac]
  rw [MeasureTheory.lintegral_const_mul (ENNReal.ofReal (a ^ (p / 2))) (by measurability)]
  have hle := lintegral_exp_neg_mul_sq_abs_rpow_shift_le hα hp1 μ
  have heq := lintegral_exp_neg_mul_sq_abs_rpow_eq hα hp0
  have hbound : ∫⁻ t : ℝ,
      ENNReal.ofReal (Real.exp (-(p * Real.pi * a) * (t - μ) ^ 2) * |t| ^ (p - 1)) ≤
      ENNReal.ofReal ((p * Real.pi * a) ^ (-(p / 2)) * Real.Gamma (p / 2)) :=
    le_trans hle (le_of_eq heq)
  calc ENNReal.ofReal (a ^ (p / 2)) *
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(p * Real.pi * a) * (t - μ) ^ 2) * |t| ^ (p - 1))
      ≤ ENNReal.ofReal (a ^ (p / 2)) *
          ENNReal.ofReal ((p * Real.pi * a) ^ (-(p / 2)) * Real.Gamma (p / 2)) := by
        gcongr
    _ = ENNReal.ofReal (a ^ (p / 2) *
          ((p * Real.pi * a) ^ (-(p / 2)) * Real.Gamma (p / 2))) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ha) _)]
    _ = ENNReal.ofReal (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) := by
        congr 1
        have hπp : 0 < p * Real.pi := mul_pos hp0 Real.pi_pos
        have ha_nonneg : 0 ≤ p * Real.pi * a := le_of_lt hα
        have hpow_inv : (p * Real.pi * a) ^ (-(p / 2)) =
            (((p * Real.pi) ^ (p / 2)) * (a ^ (p / 2)))⁻¹ := by
          rw [Real.rpow_neg ha_nonneg, show p * Real.pi * a = (p * Real.pi) * a by ring,
            Real.mul_rpow (le_of_lt hπp) (le_of_lt ha)]
        rw [hpow_inv]
        have ha_ne : a ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
        have hπ_ne : (p * Real.pi) ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hπp _).ne'
        field_simp [ha_ne, hπ_ne]

private def spdTailRow {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) : Fin D → ℝ :=
  fun j => A 0 j.succ

private def spdTailMat {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  A.submatrix Fin.succ Fin.succ

private def spdSchur {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  spdTailMat A - (A 0 0)⁻¹ • Matrix.vecMulVec (spdTailRow A) (spdTailRow A)

private lemma spdRow_succ_zero_eq {D : ℕ} {A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ}
    (hA : A.IsHermitian) (j : Fin D) : A j.succ 0 = A 0 j.succ := by
  have h := hA.apply j.succ 0
  simpa using h.symm

private lemma spdDotProduct_smul_real {D : ℕ} (c : ℝ) (v w : Fin D → ℝ) :
    dotProduct v (c • w) = c * dotProduct v w := by
  rw [dotProduct, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma spdDotProduct_vecMulVec_mulVec {D : ℕ} (b x : Fin D → ℝ) :
    dotProduct x ((Matrix.vecMulVec b b).mulVec x) = (dotProduct b x) ^ 2 := by
  have hvec : ∀ i : Fin D, ((Matrix.vecMulVec b b).mulVec x) i =
      b i * (∑ j, b j * x j) := by
    intro i
    simp only [Matrix.mulVec_apply, Matrix.row_apply, Matrix.vecMulVec_apply,
      dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc dotProduct x ((Matrix.vecMulVec b b).mulVec x)
      = ∑ i, x i * (b i * (∑ j, b j * x j)) := by
        simp only [dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        rw [hvec i]
    _ = (∑ i, x i * b i) * (∑ j, b j * x j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = (dotProduct b x) ^ 2 := by
        have hcomm : (∑ i, x i * b i) = dotProduct b x := by
          simp only [dotProduct]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have hsum : (∑ j, b j * x j) = dotProduct b x := rfl
        rw [hcomm, hsum, pow_two]

private lemma spdQuad_cons {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hA : A.IsHermitian) (u : ℝ) (x : Fin D → ℝ) :
    dotProduct (Fin.cons u x) (A.mulVec (Fin.cons u x)) =
      A 0 0 * u ^ 2 + 2 * u * dotProduct (spdTailRow A) x +
        dotProduct x ((spdTailMat A).mulVec x) := by
  let v : Fin (D + 1) → ℝ := Fin.cons u x
  have hv0 : v 0 = u := by simp [v]
  have hvsucc : ∀ j : Fin D, v j.succ = x j := fun j => by simp [v]
  have hsym : ∀ j : Fin D, A j.succ 0 = A 0 j.succ := fun j => spdRow_succ_zero_eq hA j
  have hmul0 : (A.mulVec v) 0 = A 0 0 * u + ∑ j : Fin D, A 0 j.succ * x j := by
    simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_succ, hv0, hvsucc]
  have hmul_succ : ∀ j : Fin D, (A.mulVec v) j.succ =
      A j.succ 0 * u + ∑ i : Fin D, A j.succ i.succ * x i := by
    intro j
    simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_succ, hv0, hvsucc]
  change dotProduct v (A.mulVec v) = _
  rw [dotProduct, Fin.sum_univ_succ, hmul0, hv0]
  have hsum : ∑ j : Fin D, v j.succ * (A.mulVec v) j.succ =
      ∑ j : Fin D, x j * (A j.succ 0 * u + ∑ i : Fin D, A j.succ i.succ * x i) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hvsucc, hmul_succ j]
  rw [hsum]
  simp only [hsym]
  have hsplit : ∑ j : Fin D, x j * (A 0 j.succ * u +
        ∑ i : Fin D, A j.succ i.succ * x i) =
      (∑ j : Fin D, x j * (A 0 j.succ * u)) +
        ∑ j : Fin D, x j * ∑ i : Fin D, A j.succ i.succ * x i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit]
  have h1 : ∑ j : Fin D, x j * (A 0 j.succ * u) =
      u * ∑ j : Fin D, A 0 j.succ * x j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : ∑ j : Fin D, x j * ∑ i : Fin D, A j.succ i.succ * x i =
      dotProduct x ((spdTailMat A).mulVec x) := by
    simp [spdTailMat, dotProduct, Matrix.mulVec_apply]
  rw [h1, h2]
  simp only [dotProduct, spdTailMat, spdTailRow]
  ring

private lemma spdQuad_schur {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (x : Fin D → ℝ) :
    dotProduct x ((spdSchur A).mulVec x) =
      dotProduct x ((spdTailMat A).mulVec x) -
        (A 0 0)⁻¹ * (dotProduct (spdTailRow A) x) ^ 2 := by
  have hmul : (spdSchur A).mulVec x = (spdTailMat A).mulVec x -
      (A 0 0)⁻¹ • (Matrix.vecMulVec (spdTailRow A) (spdTailRow A)).mulVec x := by
    rw [spdSchur, Matrix.sub_mulVec, Matrix.smul_mulVec]
  calc dotProduct x ((spdSchur A).mulVec x)
      = dotProduct x ((spdTailMat A).mulVec x -
          (A 0 0)⁻¹ • (Matrix.vecMulVec (spdTailRow A) (spdTailRow A)).mulVec x) := by
        rw [hmul]
    _ = dotProduct x ((spdTailMat A).mulVec x) -
          dotProduct x ((A 0 0)⁻¹ •
            (Matrix.vecMulVec (spdTailRow A) (spdTailRow A)).mulVec x) := by
        rw [dotProduct_sub]
    _ = dotProduct x ((spdTailMat A).mulVec x) -
          (A 0 0)⁻¹ *
            dotProduct x ((Matrix.vecMulVec (spdTailRow A) (spdTailRow A)).mulVec x) := by
        rw [spdDotProduct_smul_real]
    _ = dotProduct x ((spdTailMat A).mulVec x) -
          (A 0 0)⁻¹ * (dotProduct (spdTailRow A) x) ^ 2 := by
        rw [spdDotProduct_vecMulVec_mulVec]

private lemma spdQuad_schur_eq_cons {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hA : A.PosDef) (x : Fin D → ℝ) :
    dotProduct x ((spdSchur A).mulVec x) =
      dotProduct (Fin.cons (-(A 0 0)⁻¹ * dotProduct (spdTailRow A) x) x)
        (A.mulVec (Fin.cons (-(A 0 0)⁻¹ * dotProduct (spdTailRow A) x) x)) := by
  have ha : A 0 0 ≠ 0 := (hA.diag_pos (i := 0)).ne'
  rw [spdQuad_cons A hA.isHermitian, spdQuad_schur]
  field_simp [ha]
  ring

private lemma spdSchur_posDef {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hA : A.PosDef) : (spdSchur A).PosDef := by
  have hHerm : (spdSchur A).IsHermitian := by
    refine Matrix.IsHermitian.ext ?_
    intro i j
    simp only [star_trivial]
    unfold spdSchur spdTailMat spdTailRow
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    have hsym : A j.succ i.succ = A i.succ j.succ := by
      have h := hA.isHermitian.apply i.succ j.succ
      simpa using h
    rw [hsym]
    ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro x hx
  let v : Fin (D + 1) → ℝ :=
    Fin.cons (-(A 0 0)⁻¹ * dotProduct (spdTailRow A) x) x
  have hvne : v ≠ 0 := by
    intro hv
    apply hx
    funext j
    have h := congrFun hv j.succ
    simpa [v] using h
  have hpos : 0 < dotProduct v (A.mulVec v) := by
    have h := hA.dotProduct_mulVec_pos hvne
    have hstar : star v = v := by funext i; simp
    rw [hstar] at h
    exact h
  have hq : dotProduct x ((spdSchur A).mulVec x) = dotProduct v (A.mulVec v) := by
    simpa [v] using spdQuad_schur_eq_cons A hA x
  have hstarx : star x = x := by funext i; simp
  rw [hstarx]
  exact hq ▸ hpos

private lemma spdQuad_cons_sub_schur {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hA : A.PosDef) (ξ : Fin (D + 1) → ℝ) (t : ℝ) (x' : Fin D → ℝ) :
    dotProduct (Fin.cons t x' - ξ) (A.mulVec (Fin.cons t x' - ξ)) =
      A 0 0 * (t - (ξ 0 - (A 0 0)⁻¹ * dotProduct (spdTailRow A) (x' - fun j => ξ j.succ))) ^ 2 +
        dotProduct (x' - fun j => ξ j.succ) ((spdSchur A).mulVec (x' - fun j => ξ j.succ)) := by
  have h1 : Fin.cons t x' - ξ = Fin.cons (t - ξ 0) (x' - fun j => ξ j.succ) := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  rw [h1]
  have h2 := spdQuad_cons A hA.isHermitian (t - ξ 0) (x' - fun j => ξ j.succ)
  rw [h2, spdQuad_schur]
  have ha : A 0 0 ≠ 0 := (hA.diag_pos (i := 0)).ne'
  field_simp [ha]
  ring

private def spdFinSuccEquiv (D : ℕ) : Fin 1 ⊕ Fin D ≃ Fin (D + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 D))

private lemma spdFinSuccEquiv_inl (D : ℕ) :
    spdFinSuccEquiv D (Sum.inl (0 : Fin 1)) = (0 : Fin (D + 1)) := by
  apply Fin.ext
  simp [spdFinSuccEquiv, finSumFinEquiv, Fin.castAdd]

private lemma spdFinSuccEquiv_inr (D : ℕ) (j : Fin D) :
    spdFinSuccEquiv D (Sum.inr j) = j.succ := by
  apply Fin.ext
  simp [spdFinSuccEquiv, finSumFinEquiv, Fin.castAdd, Fin.natAdd, Fin.val_succ, Nat.add_comm]

private lemma spdDet_eq_mul_schur {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hA : A.PosDef) :
    A.det = A 0 0 * (spdSchur A).det := by
  let a : ℝ := A 0 0
  have ha : a ≠ 0 := (hA.diag_pos (i := 0)).ne'
  let A11 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => a
  let A12 : Matrix (Fin 1) (Fin D) ℝ := Matrix.of fun _ j => A 0 j.succ
  let A21 : Matrix (Fin D) (Fin 1) ℝ := Matrix.of fun i _ => A i.succ 0
  let A22 : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j => A i.succ j.succ
  let B11 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => a⁻¹
  have hA11B : A11 * B11 = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [A11, B11, Matrix.mul_apply, mul_inv_cancel₀ ha]
  have hB11A : B11 * A11 = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [A11, B11, Matrix.mul_apply, inv_mul_cancel₀ ha]
  have : Invertible A11 := ⟨B11, hB11A, hA11B⟩
  have hblock : A.submatrix (spdFinSuccEquiv D) (spdFinSuccEquiv D) =
      Matrix.fromBlocks A11 A12 A21 A22 := by
    ext i j
    rcases i with i | i
    · fin_cases i
      rcases j with j | j
      · fin_cases j
        simp [Matrix.submatrix_apply, A11, spdFinSuccEquiv_inl, a]
      · simp [Matrix.submatrix_apply, A12, spdFinSuccEquiv_inl, spdFinSuccEquiv_inr]
    · rcases j with j | j
      · fin_cases j
        simp [Matrix.submatrix_apply, A21, spdFinSuccEquiv_inr, spdFinSuccEquiv_inl]
      · simp [Matrix.submatrix_apply, A22, spdFinSuccEquiv_inr]
  have hschur : A22 - A21 * (⅟A11) * A12 = spdSchur A := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, A22, A21, A12, spdSchur,
      spdTailMat, spdTailRow, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul]
    simp only [Fin.sum_univ_one]
    have hinv : ⅟A11 = B11 := by
      rw [Matrix.invOf_eq_nonsing_inv, Matrix.inv_eq_right_inv hA11B]
    rw [hinv]
    simp only [B11, Matrix.of_apply]
    have hsym_i : A i.succ 0 = A 0 i.succ := spdRow_succ_zero_eq hA.isHermitian i
    have hsym_j : A 0 j.succ = A j.succ 0 := by
      have h := spdRow_succ_zero_eq hA.isHermitian j
      exact h.symm
    rw [hsym_i, hsym_j]
    ring
  have hdet0 : A.det = (Matrix.fromBlocks A11 A12 A21 A22).det := by
    rw [← Matrix.det_submatrix_equiv_self (spdFinSuccEquiv D) A, hblock]
  rw [hdet0, Matrix.det_fromBlocks₁₁, hschur, Matrix.det_fin_one]
  rfl

private lemma spd_integrand_cons_factor {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hA : A.PosDef) (ξ : Fin (D + 1) → ℝ) {p : ℝ} (t : ℝ) (x' : Fin D → ℝ) :
    ENNReal.ofReal ((Real.sqrt A.det *
        Real.exp (-Real.pi * dotProduct (Fin.cons t x' - ξ)
          (A.mulVec (Fin.cons t x' - ξ)))) ^ p *
        (∏ r : Fin (D + 1), |(Fin.cons t x' : Fin (D + 1) → ℝ) r| ^ (p - 1))) =
      ENNReal.ofReal ((Real.sqrt (A 0 0) *
          Real.exp (-Real.pi * A 0 0 * (t - (ξ 0 - (A 0 0)⁻¹ * dotProduct (spdTailRow A)
            (x' - fun j => ξ j.succ))) ^ 2)) ^ p * |t| ^ (p - 1)) *
        ENNReal.ofReal ((Real.sqrt (spdSchur A).det *
          Real.exp (-Real.pi * dotProduct (x' - fun j => ξ j.succ)
            ((spdSchur A).mulVec (x' - fun j => ξ j.succ)))) ^ p *
          (∏ j : Fin D, |x' j| ^ (p - 1))) := by
  let a : ℝ := A 0 0
  let S : Matrix (Fin D) (Fin D) ℝ := spdSchur A
  let ξ' : Fin D → ℝ := fun j => ξ j.succ
  let μx : ℝ := ξ 0 - a⁻¹ * dotProduct (spdTailRow A) (x' - ξ')
  let QS : ℝ := dotProduct (x' - ξ') (S.mulVec (x' - ξ'))
  have hQ : dotProduct (Fin.cons t x' - ξ) (A.mulVec (Fin.cons t x' - ξ)) =
      a * (t - μx) ^ 2 + QS := by
    simpa [a, S, μx, QS, ξ'] using spdQuad_cons_sub_schur A hA ξ t x'
  have hdet : Real.sqrt A.det = Real.sqrt a * Real.sqrt S.det := by
    rw [spdDet_eq_mul_schur A hA, Real.sqrt_mul (le_of_lt (hA.diag_pos (i := 0)))]
  have hprod : (∏ r : Fin (D + 1), |(Fin.cons t x' : Fin (D + 1) → ℝ) r| ^ (p - 1)) =
      |t| ^ (p - 1) * ∏ j : Fin D, |x' j| ^ (p - 1) := by
    rw [Fin.prod_univ_succ]
    simp
  have hreal : (Real.sqrt a * Real.sqrt S.det *
        Real.exp (-Real.pi * (a * (t - μx) ^ 2 + QS))) ^ p *
        (|t| ^ (p - 1) * ∏ j : Fin D, |x' j| ^ (p - 1)) =
      ((Real.sqrt a * Real.exp (-Real.pi * a * (t - μx) ^ 2)) ^ p * |t| ^ (p - 1)) *
      ((Real.sqrt S.det * Real.exp (-Real.pi * QS)) ^ p *
        ∏ j : Fin D, |x' j| ^ (p - 1)) := by
    have hexp : -Real.pi * (a * (t - μx) ^ 2 + QS) =
        (-Real.pi * a * (t - μx) ^ 2) + (-Real.pi * QS) := by ring
    rw [hexp, Real.exp_add]
    have hmul : Real.sqrt a * Real.sqrt S.det *
        (Real.exp (-Real.pi * a * (t - μx) ^ 2) * Real.exp (-Real.pi * QS)) =
        (Real.sqrt a * Real.exp (-Real.pi * a * (t - μx) ^ 2)) *
        (Real.sqrt S.det * Real.exp (-Real.pi * QS)) := by ring
    rw [hmul, Real.mul_rpow
      (mul_nonneg (Real.sqrt_nonneg a) (le_of_lt (Real.exp_pos _)))
      (mul_nonneg (Real.sqrt_nonneg S.det) (le_of_lt (Real.exp_pos _)))]
    ring
  have hnonneg : 0 ≤ (Real.sqrt a * Real.exp (-Real.pi * a * (t - μx) ^ 2)) ^ p *
      |t| ^ (p - 1) :=
    mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (Real.sqrt_nonneg a) (le_of_lt (Real.exp_pos _))) _)
      (Real.rpow_nonneg (abs_nonneg t) _)
  rw [hQ, hdet, hprod, hreal, ENNReal.ofReal_mul hnonneg]

private lemma spd_inv_gaussian_weighted_lp_lintegral_le (D : ℕ) :
    ∀ (A : Matrix (Fin D) (Fin D) ℝ), A.PosDef → ∀ (ξ : Fin D → ℝ) {p : ℝ},
      0 < p → p < 1 →
      ∫⁻ θ : Fin D → ℝ, ENNReal.ofReal ((Real.sqrt A.det *
        Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
        (∏ r : Fin D, |θ r| ^ (p - 1))) ≤
      ENNReal.ofReal ((Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) ^ D) := by
  induction D with
  | zero =>
      intro A hA ξ p hp0 hp1
      have hfun : (fun θ : Fin 0 → ℝ => ENNReal.ofReal ((Real.sqrt A.det *
          Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
          (∏ r : Fin 0, |θ r| ^ (p - 1)))) = fun _ => 1 := by
        funext θ
        simp
      rw [hfun, MeasureTheory.lintegral_one]
      have hvol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
        rw [MeasureTheory.volume_pi]
        exact MeasureTheory.Measure.pi_empty_univ _
      rw [hvol]
      simp
  | succ D ih =>
      intro A hA ξ p hp0 hp1
      let a : ℝ := A 0 0
      let S : Matrix (Fin D) (Fin D) ℝ := spdSchur A
      let ξ' : Fin D → ℝ := fun j => ξ j.succ
      have ha_pos : 0 < a := hA.diag_pos (i := 0)
      have hS : S.PosDef := spdSchur_posDef A hA
      let F : (Fin (D + 1) → ℝ) → ENNReal := fun θ =>
        ENNReal.ofReal ((Real.sqrt A.det *
          Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
          (∏ r : Fin (D + 1), |θ r| ^ (p - 1)))
      let e : (Fin (D + 1) → ℝ) ≃ᵐ ℝ × (Fin D → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) 0
      have hesym : ∀ q : ℝ × (Fin D → ℝ), e.symm q = Fin.cons q.1 q.2 := by
        intro q
        ext i
        refine Fin.cases ?_ ?_ i <;> simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      have hpres : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) 0
      let consPair : ℝ × (Fin D → ℝ) → (Fin (D + 1) → ℝ) := fun q => Fin.cons q.1 q.2
      have hF_meas : Measurable F := by
        change Measurable (fun θ : Fin (D + 1) → ℝ =>
          ENNReal.ofReal ((Real.sqrt A.det *
            Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
            (∏ r : Fin (D + 1), |θ r| ^ (p - 1))))
        measurability
      have hcons_meas : Measurable consPair := by
        have hEq : consPair = e.symm := by
          funext q
          exact (hesym q).symm
        rw [hEq]
        exact e.symm.measurable
      have hFprod_meas : Measurable (fun q : ℝ × (Fin D → ℝ) => F (consPair q)) :=
        hF_meas.comp hcons_meas
      have hvar : ∫⁻ θ : Fin (D + 1) → ℝ, F θ =
          ∫⁻ q : ℝ × (Fin D → ℝ), F (consPair q) := by
        have h := MeasureTheory.MeasurePreserving.lintegral_map_equiv F e.symm hpres.symm
        rw [h]
        apply MeasureTheory.lintegral_congr
        intro q
        rw [hesym q]
      have hiter : ∫⁻ q : ℝ × (Fin D → ℝ), F (consPair q) =
          ∫⁻ x' : Fin D → ℝ, ∫⁻ t : ℝ, F (Fin.cons t x') :=
        MeasureTheory.lintegral_prod_symm (fun q : ℝ × (Fin D → ℝ) => F (consPair q))
          hFprod_meas.aemeasurable
      have hinner : ∀ x' : Fin D → ℝ,
          ∫⁻ t : ℝ, F (Fin.cons t x') =
            (∫⁻ t : ℝ, ENNReal.ofReal ((Real.sqrt a *
              Real.exp (-Real.pi * a * (t - (ξ 0 - a⁻¹ * dotProduct (spdTailRow A) (x' - ξ'))) ^ 2)) ^ p *
                |t| ^ (p - 1))) *
            ENNReal.ofReal ((Real.sqrt S.det *
              Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p *
              (∏ j : Fin D, |x' j| ^ (p - 1))) := by
        intro x'
        have hpoint : ∀ t : ℝ, F (Fin.cons t x') =
            ENNReal.ofReal ((Real.sqrt a *
              Real.exp (-Real.pi * a * (t - (ξ 0 - a⁻¹ * dotProduct (spdTailRow A) (x' - ξ'))) ^ 2)) ^ p *
                |t| ^ (p - 1)) *
            ENNReal.ofReal ((Real.sqrt S.det *
              Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p *
              (∏ j : Fin D, |x' j| ^ (p - 1))) := by
          intro t
          exact spd_integrand_cons_factor A hA ξ t x'
        rw [MeasureTheory.lintegral_congr hpoint]
        rw [MeasureTheory.lintegral_mul_const _
          (by measurability : Measurable (fun t : ℝ => ENNReal.ofReal ((Real.sqrt a *
            Real.exp (-Real.pi * a * (t - (ξ 0 - a⁻¹ * dotProduct (spdTailRow A) (x' - ξ'))) ^ 2)) ^ p *
              |t| ^ (p - 1))))]
      let C : ℝ := Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)
      have hC_nonneg : 0 ≤ C :=
        div_nonneg (le_of_lt (Real.Gamma_pos_of_pos (by linarith)))
          (Real.rpow_nonneg (mul_nonneg (le_of_lt hp0) (le_of_lt Real.pi_pos)) _)
      calc ∫⁻ θ : Fin (D + 1) → ℝ, F θ
          = ∫⁻ x' : Fin D → ℝ, ∫⁻ t : ℝ, F (Fin.cons t x') := hvar.trans hiter
        _ = ∫⁻ x' : Fin D → ℝ,
              (∫⁻ t : ℝ, ENNReal.ofReal ((Real.sqrt a *
                Real.exp (-Real.pi * a * (t - (ξ 0 - a⁻¹ * dotProduct (spdTailRow A) (x' - ξ'))) ^ 2)) ^ p *
                  |t| ^ (p - 1))) *
              ENNReal.ofReal ((Real.sqrt S.det *
                Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p *
                (∏ j : Fin D, |x' j| ^ (p - 1))) := by
            apply MeasureTheory.lintegral_congr
            intro x'
            exact hinner x'
        _ ≤ ∫⁻ x' : Fin D → ℝ, ENNReal.ofReal C *
              ENNReal.ofReal ((Real.sqrt S.det *
                Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p *
                (∏ j : Fin D, |x' j| ^ (p - 1))) := by
            apply MeasureTheory.lintegral_mono
            intro x'
            have h1 := lintegral_one_dim_factor_le ha_pos hp0 hp1
              (ξ 0 - a⁻¹ * dotProduct (spdTailRow A) (x' - ξ'))
            exact mul_le_mul_of_nonneg_right h1 zero_le
        _ = ENNReal.ofReal C *
              ∫⁻ x' : Fin D → ℝ, ENNReal.ofReal ((Real.sqrt S.det *
                Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p *
                (∏ j : Fin D, |x' j| ^ (p - 1))) := by
            rw [MeasureTheory.lintegral_const_mul _ (by measurability)]
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (C ^ D) := by
            gcongr; exact ih S hS ξ' hp0 hp1
        _ = ENNReal.ofReal (C ^ (D + 1)) := by
            rw [← ENNReal.ofReal_mul hC_nonneg, pow_succ']

theorem spd_inv_gaussian_weighted_lp_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (hA : A.PosDef)
    (ξ : Fin D → ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ θ : Fin D → ℝ,
      (Real.sqrt A.det *
        Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
        (∏ r : Fin D, |θ r| ^ (p - 1)) ≤
      (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) ^ D := by
  let f : (Fin D → ℝ) → ℝ := fun θ =>
    (Real.sqrt A.det *
      Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
      (∏ r : Fin D, |θ r| ^ (p - 1))
  have hf_nn : 0 ≤ᵐ[volume] f := by
    filter_upwards with θ
    apply mul_nonneg
    · exact Real.rpow_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.exp_pos _))) _
    · exact Finset.prod_nonneg (fun r _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hf_meas : AEStronglyMeasurable f volume := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun θ : Fin D → ℝ =>
      (Real.sqrt A.det *
        Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
        (∏ r : Fin D, |θ r| ^ (p - 1)))
    measurability
  have hlin := spd_inv_gaussian_weighted_lp_lintegral_le D A hA ξ hp0 hp1
  have hC_nonneg : 0 ≤ Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) :=
    div_nonneg (le_of_lt (Real.Gamma_pos_of_pos (by linarith)))
      (Real.rpow_nonneg (mul_nonneg (le_of_lt hp0) (le_of_lt Real.pi_pos)) _)
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas]
  calc (∫⁻ θ : Fin D → ℝ, ENNReal.ofReal (f θ)).toReal
      ≤ (ENNReal.ofReal ((Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) ^ D)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) ^ D := by
        rw [ENNReal.toReal_ofReal (pow_nonneg hC_nonneg D)]

theorem spd_gaussian_weighted_lp_le {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef)
    (ξ : Fin D → ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ θ : Fin D → ℝ,
      ((Real.sqrt Y.det)⁻¹ *
        Real.exp (-Real.pi * dotProduct (θ - ξ) (Y⁻¹.mulVec (θ - ξ)))) ^ p *
        (∏ r : Fin D, |θ r| ^ (p - 1)) ≤
      (Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)) ^ D := by
  have hdet : Real.sqrt (Y⁻¹).det = (Real.sqrt Y.det)⁻¹ := by
    have hinv : (Y⁻¹).det = Y.det⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    rw [hinv, Real.sqrt_inv]
  rw [← hdet]
  exact spd_inv_gaussian_weighted_lp_le Y⁻¹ hY.inv ξ hp0 hp1

end

#print axioms hasDerivAt_gaussian_scale_u
#print axioms hasDerivAt_gaussian_scale
#print axioms hasDerivAt_gaussian_t
#print axioms heat_equation_box_identity
#print axioms erfc_gaussian_tail_bound
#print axioms smoothBox_int_pointwise_error
#print axioms modHeatKernel_eq_sin
#print axioms abs_sin_sub_le_cube_div_six
#print axioms modHeatKernel_error
#print axioms far_field_scale_ge_inv_B_sq
#print axioms sausage5Real_endpoints
#print axioms sausage5_ellipse_imag_bound
#print axioms sausage5_ellipse_re_bound
#print axioms quadrature_chebyshev_tail_bound
#print axioms smolyak_chernoff_tail_bound
#print axioms weighted_sup_pow4_le_sum
#print axioms bounded_amplitude_term_lower_bound
#print axioms pos_diag_parallelogram_scale_lb
#print axioms int_sq_shift_ge_mul_pred
#print axioms tsum_exp_neg_pi_mul_sq_le
#print axioms pos_atom_interior_harmonic_ub
#print axioms S1_ge_two_harmonic_diff
#print axioms positive_diagonal_gaussian_term_lower_bound
#print axioms complexDiagAtom_1d_fourier_norm_le
#print axioms integral_rpow_abs_sub_one_Icc
#print axioms integral_gaussian_rpow_abs_sub_one
#print axioms two_rpow_one_sub_div_le_gamma_bound
#print axioms periodicGaussian1D_weighted_lp_le
#print axioms dirichlet_weighted_lp_ge
#print axioms lpDirichletLower_ge_log_eulerMascheroni
#print axioms lpDirichletLower_ge_log_neg_one_eighth
#print axioms lpDirichletLower_ge_log_half
#print axioms complexDiag_weighted_lp_bound_core
#print axioms bounded_total_weight_complex_term_lower_bound_core
#print axioms weighted_l1_to_unweighted_l1_complexDiag
#print axioms complexDiag_weighted_lp_bound
#print axioms bounded_total_weight_complex_term_lower_bound
#print axioms bounded_total_weight_complex_term_lower_bound_weighted_l1
#print axioms bounded_total_weight_complex_term_lower_bound_log_eulerMascheroni
#print axioms bounded_total_weight_complex_term_lower_bound_log_neg_one_eighth
#print axioms bounded_total_weight_complex_term_lower_bound_log_half
#print axioms spd_inv_gaussian_weighted_lp_le
#print axioms spd_gaussian_weighted_lp_le
