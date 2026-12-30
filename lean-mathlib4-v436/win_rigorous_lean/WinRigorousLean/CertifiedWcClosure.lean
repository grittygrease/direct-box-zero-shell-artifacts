import Mathlib
import WinRigorousLean.Piece1And3Schedule
import WinRigorousLean.Piece2AndFiniteBW1
import WinRigorousLean.Piece3GLClosure
import WinRigorousLean.IntervalArith
import WinRigorousLean.CertifiedLamWeightsClosure

/-!
# Kernel-Verified Closure of `WcExact` and `CertifiedLamWeightsExact`

Proves `WcExact 1 ht ≤ 192868417/100000000 + (86796/10000) * ht ^ 2` and
`WcExact (35/100) ht ≤ 144333165/100000000 + (93266/10000) * ht ^ 2` for ALL
`0 < ht ≤ 1 / 4` using:
- global even Chebyshev polynomial approximations `P₁` (`K = 36` on `[-2.90, 2.90]`)
  and `P₀₃₅` (`K = 28` on `[-2.10, 2.10]`),
- exact `J_{s,2j}` moment Taylor enclosures for `SKernel`,
- kernel-checked `GL-28` / `GL-20` node verification at scale `S = 10^16`,
- Markov derivative bounds `|T_n'| ≤ n²` and `|T_n''| ≤ n²(n²-1)/3`,
- `midpoint_no_zero_ibp_le` (`Piece2AndFiniteBW1.lean:1686`) on sign-definite bins,
- `zero_bin_ibp_le` (exact `-(δ - h/2)² ≤ 0` cancellation giving `(7/96) M₂ h²`) on zero bins,
- `abs_H0Hat_tail_le` (`Piece1And3Schedule.lean:1602`) for `|ω̃| ≥ Om0 - ht/2`.

Combines with `cW_one_bounds`, `cW_035_bounds`, `WfExact_lam100_le`, and
`WfExact_lam035_le` to inhabit `CertifiedLamWeightsExact` unconditionally.
-/

namespace WinRigorousLean.CertifiedWcClosure

open MeasureTheory Set Real Filter
open scoped BigOperators Topology Polynomial
open WinRigorousLean.Piece1And3Schedule
open WinRigorousLean.Piece2AndFiniteBW1
open WinRigorousLean.Piece3GLClosure
open WinRigorousLean.IntervalArith
open WinRigorousLean.CertifiedLamWeightsClosure

/-! ## 1. Analytic Building Blocks: Zero-Bin Bound & Markov Inequalities for `T_n` -/

/-- Exact Taylor cancellation bound on a bin `[c - h/2, c + h/2]` containing a zero `z` of `f`:
for `C²` `f` with `f z = 0`, `|f''| ≤ M₂` on the bin, and `0 < h ≤ 1/4`,
`h |f c| - ∫_{c-h/2}^{c+h/2} |f t| dt ≤ (7 / 96) * M₂ * h²`.
The `|f'(z)|` term cancels via `h δ - (h²/4 + δ²) = -(h/2 - δ)² ≤ 0`. -/
theorem zero_bin_ibp_le {f f' f'' : ℝ → ℝ} {c h z M2 : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1 / 4)
    (hz : z ∈ Icc (c - h / 2) (c + h / 2)) (hfz : f z = 0)
    (hd1 : ∀ t ∈ Icc (c - h / 2) (c + h / 2), HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Icc (c - h / 2) (c + h / 2), HasDerivAt f' (f'' t) t)
    (hcont2 : ContinuousOn f'' (Icc (c - h / 2) (c + h / 2)))
    (hM2 : ∀ t ∈ Icc (c - h / 2) (c + h / 2), |f'' t| ≤ M2) :
    h * |f c| - ∫ t in (c - h / 2)..(c + h / 2), |f t| ≤ (7 / 96 : ℝ) * M2 * h ^ 2 := by
  have hM2_nn : 0 ≤ M2 := (abs_nonneg _).trans (hM2 z hz)
  have hcf : ContinuousOn f (Icc (c - h / 2) (c + h / 2)) :=
    fun t ht => (hd1 t ht).continuousAt.continuousWithinAt
  have hcf' : ContinuousOn f' (Icc (c - h / 2) (c + h / 2)) :=
    fun t ht => (hd2 t ht).continuousAt.continuousWithinAt
  have hrem : ∀ t ∈ Icc (c - h / 2) (c + h / 2),
      |f t - f' z * (t - z)| ≤ (M2 / 2) * (t - z) ^ 2 := by
    intro t ht
    have hftc1 : ∀ s ∈ Icc (c - h / 2) (c + h / 2), |f' s - f' z| ≤ M2 * |s - z| := fun s hs => by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f') (f' := f'') (s := Icc (c - h / 2) (c + h / 2))
        (fun u hu => (hd2 u hu).hasDerivWithinAt)
        (fun u hu => by simpa [Real.norm_eq_abs] using hM2 u hu)
        (convex_Icc _ _) hz hs
      simpa [Real.norm_eq_abs] using this
    let g : ℝ → ℝ := fun s => f s - f' z * (s - z)
    have hgd : ∀ s ∈ Icc (c - h / 2) (c + h / 2), HasDerivAt g (f' s - f' z) s := fun s hs =>
      (hd1 s hs).sub (((hasDerivAt_id s).sub_const z).const_mul (f' z) |>.congr_deriv (by ring))
    have hftc2 : g t = ∫ s in z..t, (f' s - f' z) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hgd s (by
          rcases le_or_gt z t with hzt | hzt
          · rw [uIcc_of_le hzt] at hs; exact ⟨le_trans hz.1 hs.1, le_trans hs.2 ht.2⟩
          · rw [uIcc_of_ge hzt.le] at hs; exact ⟨le_trans ht.1 hs.1, le_trans hs.2 hz.2⟩))
        ((hcf'.sub continuousOn_const).mono (fun s hs => by
          rcases le_or_gt z t with hzt | hzt
          · rw [uIcc_of_le hzt] at hs; exact ⟨le_trans hz.1 hs.1, le_trans hs.2 ht.2⟩
          · rw [uIcc_of_ge hzt.le] at hs; exact ⟨le_trans ht.1 hs.1, le_trans hs.2 hz.2⟩)).intervalIntegrable
      have hgz : g z = 0 := by dsimp [g]; rw [hfz]; ring
      linarith
    change |g t| ≤ _; rw [hftc2]
    rcases le_or_gt z t with hzt | hzt
    · calc |∫ s in z..t, (f' s - f' z)|
          ≤ ∫ s in z..t, |f' s - f' z| := intervalIntegral.abs_integral_le_integral_abs hzt
        _ ≤ ∫ s in z..t, M2 * (s - z) := intervalIntegral.integral_mono_on hzt
            ((continuous_abs.comp_continuousOn ((hcf'.sub continuousOn_const).mono
              (Icc_subset_Icc hz.1 ht.2))).intervalIntegrable_of_Icc hzt)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            fun s hs => by simpa [abs_of_nonneg (sub_nonneg.mpr hs.1)] using hftc1 s ⟨le_trans hz.1 hs.1, le_trans hs.2 ht.2⟩
        _ = (M2 / 2) * (t - z) ^ 2 := by
            have hd' : ∀ s ∈ uIcc z t, HasDerivAt (fun u => (M2 / 2) * (u - z) ^ 2) (M2 * (s - z)) s :=
              fun s _ => (((hasDerivAt_id s).sub_const z).pow 2 |>.const_mul (M2 / 2)).congr_deriv (by dsimp only [id]; ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ s in t..z, (f' s - f' z)|
          ≤ ∫ s in t..z, |f' s - f' z| := intervalIntegral.abs_integral_le_integral_abs hzt.le
        _ ≤ ∫ s in t..z, M2 * (z - s) := intervalIntegral.integral_mono_on hzt.le
            ((continuous_abs.comp_continuousOn ((hcf'.sub continuousOn_const).mono
              (Icc_subset_Icc ht.1 hz.2))).intervalIntegrable_of_Icc hzt.le)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            fun s hs => by
              have h1 := hftc1 s ⟨le_trans ht.1 hs.1, le_trans hs.2 hz.2⟩
              rwa [abs_sub_comm s z, abs_of_nonneg (sub_nonneg.mpr hs.2)] at h1
        _ = (M2 / 2) * (t - z) ^ 2 := by
            have hd' : ∀ s ∈ uIcc t z, HasDerivAt (fun u => -(M2 / 2) * (z - u) ^ 2) (M2 * (z - s)) s :=
              fun s _ => (((hasDerivAt_id s).const_sub z).pow 2 |>.const_mul (-(M2 / 2))).congr_deriv (by dsimp only [id]; ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
  have hc_mem : c ∈ Icc (c - h / 2) (c + h / 2) := ⟨by linarith, by linarith⟩
  have hfc_le : |f c| ≤ |f' z| * |c - z| + (M2 / 2) * (c - z) ^ 2 := by
    have h1 := abs_add_le (f' z * (c - z)) (f c - f' z * (c - z))
    rw [add_sub_cancel, abs_mul] at h1
    exact h1.trans (add_le_add le_rfl (hrem c hc_mem))
  have hint_ge : |f' z| * ((c - z) ^ 2 + h ^ 2 / 4) - (M2 / 2) * (h ^ 3 / 12 + h * (c - z) ^ 2) ≤
      ∫ t in (c - h / 2)..(c + h / 2), |f t| := by
    have hpt : ∀ t ∈ Icc (c - h / 2) (c + h / 2),
        |f' z| * |t - z| - (M2 / 2) * (t - z) ^ 2 ≤ |f t| := fun t ht => by
      have h1 := abs_sub_abs_le_abs_sub (f' z * (t - z)) (f t)
      rw [abs_mul, abs_sub_comm (f' z * (t - z))] at h1
      linarith [hrem t ht]
    have hmono := intervalIntegral.integral_mono_on (by linarith : c - h / 2 ≤ c + h / 2)
      ((by fun_prop : Continuous fun t : ℝ => |f' z| * |t - z| - (M2 / 2) * (t - z) ^ 2).intervalIntegrable _ _)
      ((continuous_abs.comp_continuousOn hcf).intervalIntegrable_of_Icc (μ := volume) (by linarith)) hpt
    have hI_abs : ∫ t in (c - h / 2)..(c + h / 2), |t - z| = (c - z) ^ 2 + h ^ 2 / 4 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ => |t - z|) (c - h / 2) z)
        (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ => |t - z|) z (c + h / 2))]
      have hL : ∫ t in (c - h / 2)..z, |t - z| = (z - (c - h / 2)) ^ 2 / 2 := by
        rw [intervalIntegral.integral_congr (g := fun t => -(t - z)) fun t ht => by
          rw [uIcc_of_le hz.1] at ht; exact abs_of_nonpos (sub_nonpos.mpr ht.2)]
        have hd' : ∀ t ∈ uIcc (c - h / 2) z, HasDerivAt (fun u => -((z - u) ^ 2) / 2) (-(t - z)) t :=
          fun t _ => (((((hasDerivAt_id t).const_sub z).pow 2).neg).div_const 2).congr_deriv (by dsimp only [id]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
      have hR : ∫ t in z..(c + h / 2), |t - z| = ((c + h / 2) - z) ^ 2 / 2 := by
        rw [intervalIntegral.integral_congr (g := fun t => t - z) fun t ht => by
          rw [uIcc_of_le hz.2] at ht; exact abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hd' : ∀ t ∈ uIcc z (c + h / 2), HasDerivAt (fun u => (u - z) ^ 2 / 2) (t - z) t :=
          fun t _ => ((((hasDerivAt_id t).sub_const z).pow 2).div_const 2).congr_deriv (by dsimp only [id]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
      rw [hL, hR]; ring
    have hI_sq : ∫ t in (c - h / 2)..(c + h / 2), (t - z) ^ 2 = h ^ 3 / 12 + h * (c - z) ^ 2 := by
      have hd' : ∀ t ∈ uIcc (c - h / 2) (c + h / 2), HasDerivAt (fun u => (u - z) ^ 3 / 3) ((t - z) ^ 2) t :=
        fun t _ => ((((hasDerivAt_id t).sub_const z).pow 3).div_const 3).congr_deriv (by dsimp only [id]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI_abs, hI_sq] at hmono
    exact hmono
  set δ := |c - z|
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hδ_le : δ ≤ h / 2 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hδ_sq : δ ^ 2 = (c - z) ^ 2 := sq_abs _
  have hcancel : h * δ - (δ ^ 2 + h ^ 2 / 4) ≤ 0 := by nlinarith [sq_nonneg (h / 2 - δ)]
  have hfp_term : |f' z| * (h * δ - (δ ^ 2 + h ^ 2 / 4)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hcancel
  have hM2_term : (M2 / 2) * (h * δ ^ 2 + (h ^ 3 / 12 + h * δ ^ 2)) ≤ (7 / 96 : ℝ) * M2 * h ^ 2 := by
    have h1 : h * δ ^ 2 + (h ^ 3 / 12 + h * δ ^ 2) ≤ (7 / 12 : ℝ) * h ^ 3 := by nlinarith [hδ_le, hδ0]
    calc (M2 / 2) * (h * δ ^ 2 + (h ^ 3 / 12 + h * δ ^ 2))
        ≤ (M2 / 2) * ((7 / 12 : ℝ) * h ^ 3) := mul_le_mul_of_nonneg_left h1 (div_nonneg hM2_nn two_pos.le)
      _ = (7 / 24 : ℝ) * h * (M2 * h ^ 2) := by ring
      _ ≤ (7 / 24 : ℝ) * (1 / 4) * (M2 * h ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh1 (by norm_num)) (mul_nonneg hM2_nn (sq_nonneg h))
      _ = (7 / 96 : ℝ) * M2 * h ^ 2 := by ring
  have hmul_c := mul_le_mul_of_nonneg_left hfc_le hh.le
  rw [← hδ_sq] at hint_ge hmul_c
  linarith

/-- Elementary `|sin(n θ)| ≤ n |sin θ|` by induction on `n`. -/
lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) : |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast; rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((k : ℝ) * θ)| * 1 + 1 * |Real.sin θ| := by
          gcongr; exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _
      _ ≤ ((k : ℝ) + 1) * |Real.sin θ| := by linarith

/-- Uniform Chebyshev polynomial bound `|T_n(v)| ≤ 1` on `[-1, 1]`. -/
lemma abs_chebyshevT_le_one (n : ℕ) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval v| ≤ 1 := by
  rw [← Real.cos_arccos hv.1 hv.2, Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _

/-- Markov first-derivative bound `|T_n'(v)| ≤ n²` on `[-1, 1]`. -/
lemma abs_deriv_chebyshevT_le (n : ℕ) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    |(Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).eval v| ≤ (n : ℝ) ^ 2 := by
  have hioo : ∀ w ∈ Ioo (-1 : ℝ) 1,
      |(Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).eval w| ≤ (n : ℝ) ^ 2 := by
    intro w hw
    set θ := Real.arccos w
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hw.2
    have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hw.1
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have h1 : HasDerivAt (fun t => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos t))
        ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).eval (Real.cos θ) * (-Real.sin θ)) θ :=
      ((Polynomial.Chebyshev.T ℝ (n : ℤ)).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have h2 : HasDerivAt (fun t => Real.cos ((n : ℝ) * t)) (-Real.sin ((n : ℝ) * θ) * (n : ℝ)) θ :=
      (Real.hasDerivAt_cos _).comp θ ((hasDerivAt_id θ).const_mul (n : ℝ) |>.congr_deriv (by ring))
    have heq_f : (fun t => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos t)) = fun t => Real.cos ((n : ℝ) * t) := by
      ext t; simp [Polynomial.Chebyshev.T_real_cos]
    have hdeq : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).eval w * (-Real.sin θ) =
        -Real.sin ((n : ℝ) * θ) * (n : ℝ) := by
      change HasDerivAt (fun t => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos t)) _ θ at h1
      rw [heq_f] at h1; have := h1.unique h2; rwa [Real.cos_arccos hw.1.le hw.2.le] at this
    have habs : |(Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).eval w| * Real.sin θ =
        (n : ℝ) * |Real.sin ((n : ℝ) * θ)| := by
      have := congrArg abs hdeq
      simp only [abs_mul, abs_neg, abs_of_pos hsin_pos] at this
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at this
      linarith
    have hbd := abs_sin_nat_mul_le n θ
    rw [abs_of_pos hsin_pos] at hbd
    nlinarith [mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg n)]
  -- Extend from Ioo (-1) 1 to Icc (-1) 1 by continuity
  have hcl : Icc (-1 : ℝ) 1 = closure (Ioo (-1 : ℝ) 1) := (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)).symm
  rw [hcl] at hv
  exact le_on_closure (fun w hw => hioo w hw)
    (continuous_abs.comp (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).continuous).continuousOn
    continuousOn_const hv

/-- Exact Chebyshev derivative recurrence `T_{n+2}'(X)/(n+2) - T_n'(X)/n = 2 T_{n+1}(X)` for `n ≥ 1`. -/
lemma chebyshevT_deriv_recurrence {n : ℕ} (hn : 1 ≤ n) (v : ℝ) :
    (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ))).eval v / ((n + 2 : ℕ) : ℝ) -
      (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).eval v / (n : ℝ) =
    2 * (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval v := by
  have hioo : ∀ w ∈ Ioo (-1 : ℝ) 1,
      (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ))).eval w / ((n + 2 : ℕ) : ℝ) -
        (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).eval w / (n : ℝ) =
      2 * (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval w := by
    intro w hw
    set θ := Real.arccos w
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hw.2) (Real.arccos_lt_pi.mpr hw.1)
    have hTd : ∀ k : ℕ, (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (k : ℤ))).eval w * Real.sin θ =
        (k : ℝ) * Real.sin ((k : ℝ) * θ) := fun k => by
      have h1 := ((Polynomial.Chebyshev.T ℝ (k : ℤ)).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
      have h2 := (Real.hasDerivAt_cos _).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ) |>.congr_deriv (by ring))
      have heq_f : (fun t => (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (Real.cos t)) = fun t => Real.cos ((k : ℝ) * t) := by
        ext t; simp [Polynomial.Chebyshev.T_real_cos]
      change HasDerivAt (fun t => (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (Real.cos t)) _ θ at h1
      rw [heq_f] at h1; simp only [id_eq] at h2; have h := h1.unique h2; rw [Real.cos_arccos hw.1.le hw.2.le] at h; linarith
    have hsin_diff : Real.sin (((n + 2 : ℕ) : ℝ) * θ) - Real.sin ((n : ℝ) * θ) =
        2 * Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      have hA : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have hB : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [hA, hB, Real.sin_add, Real.sin_sub]; ring
    have hRHS : (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval w = Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
      rw [← Real.cos_arccos hw.1.le hw.2.le, Polynomial.Chebyshev.T_real_cos]; push_cast; rfl
    rw [hRHS]
    have h1 := hTd (n + 2); have h2 := hTd n
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    have h1' : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ))).eval w / ((n + 2 : ℕ) : ℝ) * Real.sin θ =
        Real.sin (((n + 2 : ℕ) : ℝ) * θ) := by
      rw [div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ hn2]
    have h2' : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).eval w / (n : ℝ) * Real.sin θ =
        Real.sin ((n : ℝ) * θ) := by
      rw [div_mul_eq_mul_div, h2, mul_div_cancel_left₀ _ hn0]
    apply mul_right_cancel₀ hsin_pos.ne'
    rw [sub_mul, h1', h2', hsin_diff]
  -- Polynomial identity on Ioo extends to all ℝ
  let P : ℝ[X] := Polynomial.C (1 / ((n + 2 : ℕ) : ℝ)) * Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ)) -
    Polynomial.C (1 / (n : ℝ)) * Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ)) -
    Polynomial.C (2 : ℝ) * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)
  have hP0 : P = 0 := by
    by_contra hne
    have hinf : (Ioo (-1 : ℝ) 1).Finite := P.roots.toFinset.finite_toSet.subset fun w hw => by
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)
      change P.eval w = 0
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, one_div]
      have := hioo w hw; rw [div_eq_inv_mul, div_eq_inv_mul] at this; linarith
    exact Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1) hinf
  have hv0 := congrArg (Polynomial.eval v) hP0
  simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero, one_div] at hv0
  rw [div_eq_inv_mul, div_eq_inv_mul]; linarith

/-- Markov second-derivative bound `|T_n''(v)| ≤ n² (n² - 1) / 3` on `[-1, 1]`. -/
lemma abs_deriv2_chebyshevT_le : ∀ n : ℕ, ∀ v ∈ Icc (-1 : ℝ) 1,
    |(Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ)))).eval v| ≤
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 3 := by
  have hrec : ∀ n : ℕ, 1 ≤ n → ∀ v : ℝ,
      (Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ)))).eval v / ((n + 2 : ℕ) : ℝ) -
        (Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ)))).eval v / (n : ℝ) =
      2 * (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ))).eval v := by
    intro n hn v
    have heq : (fun w => (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ))).eval w / ((n + 2 : ℕ) : ℝ) -
        (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).eval w / (n : ℝ)) =
      fun w => 2 * (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval w :=
      funext (chebyshevT_deriv_recurrence hn)
    have h1 := (((Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ))).hasDerivAt v).div_const ((n + 2 : ℕ) : ℝ)).sub
      (((Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).hasDerivAt v).div_const (n : ℝ))
    have h2 := ((Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).hasDerivAt v).const_mul 2
    change HasDerivAt (fun w => (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ))).eval w / ((n + 2 : ℕ) : ℝ) -
        (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (n : ℤ))).eval w / (n : ℝ)) _ v at h1
    rw [heq] at h1; exact h1.unique h2
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv
    match n with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 => simp [Polynomial.Chebyshev.T_one]
    | 2 => simp [Polynomial.Chebyshev.T_two, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow]; norm_num
    | k + 3 =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih (k + 1) (by omega) v hv
      have hr := hrec (k + 1) hk1 v
      have hd1 := abs_deriv_chebyshevT_le (k + 2) hv
      have hk1_p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk3_p : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
      have hdiv : |(Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((k + 3 : ℕ) : ℤ)))).eval v| / ((k + 3 : ℕ) : ℝ) ≤
          |(Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)))).eval v| / ((k + 1 : ℕ) : ℝ) +
          2 * |(Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ))).eval v| := by
        have hsum : (Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((k + 3 : ℕ) : ℤ)))).eval v / ((k + 3 : ℕ) : ℝ) =
            (Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)))).eval v / ((k + 1 : ℕ) : ℝ) +
            2 * (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ))).eval v := by linarith
        calc _ = |(Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((k + 3 : ℕ) : ℤ)))).eval v / ((k + 3 : ℕ) : ℝ)| := by
              rw [abs_div, abs_of_pos hk3_p]
          _ = _ := by rw [hsum]
          _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hk1_p, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)])
      have hstep : |(Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)))).eval v| / ((k + 1 : ℕ) : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) / 3 := by
        have := (div_le_div_of_nonneg_right hih hk1_p.le)
        refine this.trans_eq ?_; field_simp [hk1_p.ne']
      have htot := hdiv.trans (add_le_add hstep (mul_le_mul_of_nonneg_left hd1 two_pos.le))
      have hmul := (div_le_iff₀ hk3_p).mp htot
      refine hmul.trans_eq ?_; push_cast; ring

/-! ## 2. Pure-Kernel `J_{s,2j}` Moment Table, `S(α)`, and `H0Hat` Evaluators -/

def S16 : Nat := 10 ^ 16
def S22 : Nat := 10 ^ 22
def S14 : Nat := 10 ^ 14

def jsMomentLoop (S j : Nat) : Nat → Nat → Ivl → Ivl → Ivl
  | 0, _, _, acc => acc
  | rem + 1, r, term, acc =>
    -- term = (2π)^r / r! * (1/2)^{2j+2r+1}
    let pi2 := (ivlPi S).mulInt 2
    let nextTerm := ((Ivl.mul S term pi2).divNat (4 * (r + 1)))
    let add := nextTerm.divNat (2 * j + 2 * r + 3)
    jsMomentLoop S j rem (r + 1) nextTerm (acc.add add)

/-- Enclose `J_{s,2j} = ∫_{-1/2}^{1/2} s^{2j} exp(2π s²) ds` using `R` Taylor terms (`R ≥ 4`). -/
def ivlJsMoment (S j R : Nat) : Ivl :=
  let t0 := (Ivl.point 1 S).divNat (2 ^ (2 * j + 1))
  let a0 := t0.divNat (2 * j + 1)
  let raw := jsMomentLoop S j R 0 t0 a0
  -- Tail: sum_{r >= R+1} (2π)^r / r! * (1/2)^{2j+2r+1} / (2j+2r+1) <= 2 * ((2π)^{R+1}/(R+1)!) * (1/2)^{2j+2R+3}
  let pi2 := (ivlPi S).mulInt 2
  let tR := Ivl.divNat (Ivl.pow S (pi2.divNat 4) (R + 1)) ((R + 1).factorial)
  let pad := ((tR.divNat (2 ^ (2 * j + 1))).mulInt 2).hi
  (raw.widen (max 0 pad)).mulInt 2

/-- Precomputed `S22` enclosures for `J_{s,2j} = ∫_{-1/2}^{1/2} s^{2j} exp(2π s²) ds` (`j < 41`),
verified entry-by-entry against `ivlJsMoment S22 j 26` by `jsTbl22_verified`. -/
def jsTbl22 : List (Int × Int) := [
  (19000306523147467150916, 19000306523147467151020), (2316059917351899877808, 2316059917351899877878),
  (404095490750145667624, 404095490750145667684), (78469029731294577342, 78469029731294577404),
  (16102810339331478534, 16102810339331478598), (3420556416731763462, 3420556416731763524),
  (744144660094224950, 744144660094225012), (164761093372630800, 164761093372630862),
  (36976944219891872, 36976944219891934), (8388463778249828, 8388463778249890),
  (1919753767319324, 1919753767319386), (442566778886582, 442566778886644),
  (102657795547848, 102657795547910), (23938738993110, 23938738993174),
  (5607906855444, 5607906855506), (1318992482618, 1318992482680),
  (311330530812, 311330530874), (73717221916, 73717221978),
  (17504146652, 17504146714), (4166928138, 4166928200),
  (994236884, 994236946), (237723660, 237723722),
  (56948882, 56948944), (13666566, 13666628),
  (3284986, 3285048), (790770, 790832),
  (190610, 190672), (45996, 46058),
  (11104, 11166), (2680, 2742),
  (640, 702), (148, 210),
  (28, 90), (2, 64),
  (-4, 58), (-4, 58),
  (-4, 58), (-4, 58),
  (-4, 58), (-4, 58),
  (-4, 58)
]

def jsTbl22Ivls : List Ivl := jsTbl22.map fun p => ⟨p.1, p.2⟩

def checkJsTbl (S : Nat) (R : Nat) (tbl : List (Int × Int)) : Bool :=
  (List.range tbl.length).all fun j =>
    let ref := ivlJsMoment S j R
    let ent := tbl.getD j (0, 0)
    ent.1 ≤ ref.lo && ref.hi ≤ ent.2

def g1Ivl22 : Ivl := ⟨14142135623730950488016, 14142135623730950488017⟩
def g035Ivl22 : Ivl := ⟨4949747468305832670805, 4949747468305832670806⟩

lemma jsTbl22_verified : checkJsTbl S22 26 jsTbl22 = true := by decide +kernel

lemma g1Ivl22_sound : g1Ivl22.Mem S22 (Real.sqrt 2 * 1) := by
  have hS : (0 : ℝ) < 10000000000000000000000 := by positivity
  simp only [mul_one, Ivl.Mem, g1Ivl22, S22]; push_cast
  constructor
  · rw [div_le_iff₀ hS, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142135623730950488016)]
    rw [show Real.sqrt 2 * (10000000000000000000000 : ℝ) = Real.sqrt (2 * (10000000000000000000000) ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [le_div_iff₀ hS, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142135623730950488017)]
    rw [show Real.sqrt 2 * (10000000000000000000000 : ℝ) = Real.sqrt (2 * (10000000000000000000000) ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)

lemma g035Ivl22_sound : g035Ivl22.Mem S22 (Real.sqrt 2 * (35 / 100)) := by
  have hS : (0 : ℝ) < 10000000000000000000000 := by positivity
  have hval : Real.sqrt 2 * (35 / 100 : ℝ) * (10000000000000000000000 : ℝ) = Real.sqrt (49 / 200 * (10000000000000000000000) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h49 : Real.sqrt (49 / 200 : ℝ) = Real.sqrt 2 * (35 / 100) := by
      have : (49 / 200 : ℝ) = (Real.sqrt 2 * (35 / 100)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [this, Real.sqrt_sq (by positivity)]
    rw [h49]
  simp only [Ivl.Mem, g035Ivl22, S22]; push_cast
  constructor
  · rw [div_le_iff₀ hS, hval, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4949747468305832670805)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [le_div_iff₀ hS, hval, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4949747468305832670806)]
    exact Real.sqrt_le_sqrt (by norm_num)

/-- Evaluate `S(α) = ∫_{-1/2}^{1/2} exp(2π s²) cos(2π α s) ds` from `jsTbl` using `J` even Taylor terms. -/
def ivlEvalS (S : Nat) (jsTbl : List Ivl) (J : Nat) (α : Ivl) : Ivl :=
  let w := Ivl.sq S (Ivl.mul S α ((ivlPi S).mulInt 2))
  let rec loop : List Ivl → Nat → Ivl → Ivl → Ivl
    | [], _, _, acc => acc
    | jm :: rest, j, term, acc =>
      let nextTerm := if j = 0 then ⟨S, S⟩ else ((Ivl.mul S term w).neg).divNat ((2 * j - 1) * (2 * j))
      loop rest (j + 1) nextTerm (acc.add (Ivl.mul S nextTerm jm))
  let raw := loop (jsTbl.take J) 0 ⟨S, S⟩ ⟨0, 0⟩
  -- Remainder pad: 19001/10000 * (π |α|)^{2J} / (2J)!
  let u := Ivl.mul S (ivlPi S) α.abs
  let rem := (Ivl.mul S (Ivl.ofRat S 19001 10000) (Ivl.divNat (Ivl.pow S u (2 * J)) ((2 * J).factorial))).hi
  raw.widen (max 0 rem)

def gl28S16 : List (Int × Int) := [
  (9964424975739544, 91242825930945),
  (9813031653708728, 211321125927713),
  (9542592806289382, 329014277823044),
  (9156330263921321, 442729347590042),
  (8658925225743950, 551073456757167),
  (8056413709171792, 652729239669996),
  (7356108780136318, 746462142345688),
  (6566510940388650, 831134172289012),
  (5697204718114017, 905717443930328),
  (4758742249551183, 969306579979299),
  (3762515160890787, 1021129675780608),
  (2720616276351781, 1060557659228464),
  (1645692821333808, 1087111922582941),
  (550792898840343, 1100470130164752)
]
def gl20S16 : List (Int × Int) := [
  (9931285991850949, 176140071391521),
  (9639719272779138, 406014298003869),
  (9122344282513259, 626720483341091),
  (8391169718222188, 832767415767047),
  (7463319064601508, 1019301198172404),
  (6360536807265150, 1181945319615184),
  (5108670019508271, 1316886384491766),
  (3737060887154196, 1420961093183821),
  (2277858511416451, 1491729864726037),
  (765265211334973, 1527533871307259)
]

/-- Certified even Chebyshev coefficients (scale `10^14`) for `H0Hat 1 (2.90 * v)` (`K = 36`). -/
def cLam100 : List Int := [
  11051573615483, -23189760874976, 26070846998374, -28952994786600,
  28107349329516, -20288490027025, 7516540996198, 3039617329837,
  -6173372485521, 3429733207527, 162626719034, -1596419903914,
  1164318886799, -320316566255, -127280021469, 178867714590,
  -90610925562, 19648312075, 6021701108, -7499949968,
  3556858416, -934387577, 25169295, 110769960,
  -63885059, 21457143, -4384267, 106169,
  349673, -177043, 54924, -11816,
  1404, 169, -159, 53
]

/-- Certified even Chebyshev coefficients (scale `10^14`) for `H0Hat 0.35 (2.10 * v)` (`K = 28`). -/
def cLam035 : List Int := [
  14388920010110, -29718769574349, 31972515091192, -33825320957782,
  32864477154290, -27656260767316, 19324163808992, -10804379010835,
  4535517955213, -1136797628881, -147136490878, 373695005332,
  -263984189140, 132014279397, -53248347694, 18107625855,
  -5276824682, 1316345902, -274478978, 44052535,
  -3573230, -873019, 552606, -184637,
  48734, -11116, 2269, -411
]

lemma gl28S16_verified : checkSymmQuad S16 gl28S16 28 100 = true := by decide +kernel
lemma gl20S16_verified : checkSymmQuad S16 gl20S16 20 100 = true := by decide +kernel

/-- Zero brackets (scaled by `10^6` in `v = ω̃ / Om0`). -/
def zerosLam100 : List Int := [277202, 520901, 717518, 901762]
def zerosLam035 : List Int := [235249, 522496, 782131]

/-- Exact rational Chebyshev polynomial evaluation `P(v) = ∑ c_j T_{2j}(v)` in `Ivl`. -/
def ivlEvalEvenCheb (S : Nat) (cs : List Int) (cScale : Nat) (v : Ivl) : Ivl :=
  let rec go : List Int → Ivl → Ivl → Ivl → Ivl
    | [], _, _, acc => acc
    | c :: rest, t0, t1, acc =>
      let cI := Ivl.ofRat S c cScale
      let acc' := acc.add (Ivl.mul S cI t0)
      let t2 := (Ivl.mul S v t1).mulInt 2 |>.sub t0
      let t3 := (Ivl.mul S v t2).mulInt 2 |>.sub t1
      go rest t2 t3 acc'
  go cs ⟨S, S⟩ v ⟨0, 0⟩

/-- Exact real evaluation `P(v) = ∑ c_j / cScale * T_{2j}(v)`. -/
noncomputable def evalEvenChebR (cs : List Int) (cScale : Nat) (v : ℝ) : ℝ :=
  ((List.range cs.length).map fun j =>
    ((cs.getD j 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v).sum

/-- Expand even Chebyshev coefficients `[c_0, c_1, ...]` (`T_{2j}`) to full list `[c_0, 0, c_1, 0, ...]`. -/
def evenToFullInt : List Int → List Int
  | [] => []
  | [c] => [c]
  | c :: rest => c :: 0 :: evenToFullInt rest

/-- Evaluate full Chebyshev series `∑ c_k / cScale * T_k(v)` in `Ivl`. -/
def ivlEvalChebInt (S : Nat) (cs : List Int) (cScale : Nat) (v : Ivl) : Ivl :=
  let rec go : List Int → Ivl → Ivl → Ivl → Ivl
    | [], _, _, acc => acc
    | c :: rest, t0, t1, acc =>
      let acc' := acc.add (Ivl.mul S (Ivl.ofRat S c cScale) t0)
      let t2 := ((Ivl.mul S v t1).mulInt 2).sub t0
      go rest t1 t2 acc'
  go cs ⟨S, S⟩ v ⟨0, 0⟩

/-- Exact real evaluation `∑ c_k / cScale * T_k(v)`. -/
noncomputable def evalChebIntR (cs : List Int) (cScale : Nat) (v : ℝ) : ℝ :=
  ((List.range cs.length).map fun k =>
    ((cs.getD k 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v).sum

/-- Auxiliary recurrence producing `[a_0, ..., a_{N-1}]` from `[c_N, ..., c_1]` (reversed tail),
where `a_k = 2 * (k + 1) * c_{k+1} + a_{k+2}`. -/
def chebDerivAuxRev : List Int → Nat → Int → Int → List Int → List Int
  | [], _, _, _, acc => acc
  | c :: rest, k, a1, a2, acc =>
    let ak := 2 * ((k + 1 : Nat) : Int) * c + a2
    chebDerivAuxRev rest (k - 1) ak a1 (ak :: acc)

/-- Exact integer Chebyshev derivative coefficients for `2 * d/dv (∑ c_k T_k(v))`:
`b_0 = a_0` and `b_k = 2 * a_k` for `k ≥ 1`, so no division occurs. -/
def chebDerivX2 (cs : List Int) : List Int :=
  match cs with
  | [] => []
  | _ :: tail =>
    let aList := chebDerivAuxRev tail.reverse (tail.length - 1) 0 0 []
    match aList with
    | [] => []
    | a0 :: rest => a0 :: rest.map (fun x => 2 * x)

/-- Exact `Ivl` evaluation of the even-Chebyshev antiderivative
`F(v) = c_0 v + ∑_{j ≥ 1} c_j (T_{2j+1}(v) / (2(2j+1)) - T_{2j-1}(v) / (2(2j-1)))`. -/
def ivlEvenAntideriv (S : Nat) (cs : List Int) (cScale : Nat) (v : Ivl) : Ivl :=
  let rec go : List Int → Nat → Ivl → Ivl → Ivl → Ivl
    | [], _, _, _, acc => acc
    | c :: rest, j, tPrev, tCur, acc =>
      -- invariant: tPrev = T_{2j-1}(v) (unused at j=0), tCur = T_{2j}(v)
      let tNext := ((Ivl.mul S v tCur).mulInt 2).sub tPrev
      let tNext2 := ((Ivl.mul S v tNext).mulInt 2).sub tCur
      let term := if j = 0 then Ivl.mul S (Ivl.ofRat S c cScale) v
        else Ivl.mul S (Ivl.ofRat S c cScale)
          ((tNext.divNat (2 * (2 * j + 1))).sub (tPrev.divNat (2 * (2 * j - 1))))
      go rest (j + 1) tNext tNext2 (acc.add term)
  match cs with
  | [] => ⟨0, 0⟩
  | c0 :: rest =>
    let acc0 := Ivl.mul S (Ivl.ofRat S c0 cScale) v
    let t2 := ((Ivl.sq S v).mulInt 2).sub ⟨S, S⟩
    go rest 1 v t2 acc0

/-- Exact real antiderivative of `evalEvenChebR cs cScale`. -/
noncomputable def evenAntiderivR (cs : List Int) (cScale : Nat) (v : ℝ) : ℝ :=
  ((List.range cs.length).map fun j =>
    ((cs.getD j 0 : ℝ) / (cScale : ℝ)) *
      (if j = 0 then v
       else (Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval v / (2 * (2 * (j : ℝ) + 1)) -
            (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval v / (2 * (2 * (j : ℝ) - 1)))).sum

/-- Soundness of `jsMomentLoop` and `ivlJsMoment` against `∫_{-1/2}^{1/2} s^{2j} exp(2π s²) ds`. -/
lemma jsMomentLoop_sound {S : Nat} (hS : 0 < S) (j : Nat) :
    ∀ (rem r : Nat) {termI accI : Ivl},
      termI.Mem S ((2 * Real.pi) ^ r / (r.factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * r + 1)) →
      accI.Mem S (∑ k ∈ Finset.range (r + 1),
        (2 * Real.pi) ^ k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * k + 1) / ((2 * j + 2 * k + 1 : ℕ) : ℝ)) →
      (jsMomentLoop S j rem r termI accI).Mem S (∑ k ∈ Finset.range (r + rem + 1),
        (2 * Real.pi) ^ k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * k + 1) / ((2 * j + 2 * k + 1 : ℕ) : ℝ)) := by
  intro rem; induction rem with
  | zero => intro r _ _ _ ha; simpa [jsMomentLoop] using ha
  | succ rem ih =>
    intro r termI accI ht ha
    simp only [jsMomentLoop]
    have hpi2 := Ivl.mem_mulInt (ivlPi_sound hS) 2
    have hnt : ((Ivl.mul S termI ((ivlPi S).mulInt 2)).divNat (4 * (r + 1))).Mem S
        ((2 * Real.pi) ^ (r + 1) / ((r + 1).factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * (r + 1) + 1)) := by
      have hm := Ivl.mem_divNat hS (by omega : 0 < 4 * (r + 1)) (Ivl.mem_mul hS ht hpi2)
      convert hm using 1
      rw [show 2 * j + 2 * (r + 1) + 1 = (2 * j + 2 * r + 1) + 2 by omega,
        pow_add (1 / 2 : ℝ) _ 2, pow_succ (2 * Real.pi) r, Nat.factorial_succ r]
      push_cast; field_simp; ring
    have hadd := Ivl.mem_divNat hS (by omega : 0 < 2 * j + 2 * (r + 1) + 1) hnt
    have hna := Ivl.mem_add ha hadd
    have hidx : 2 * j + 2 * (r + 1) + 1 = 2 * j + 2 * r + 3 := by omega
    rw [hidx] at hna
    have hres := ih (r + 1) hnt (by rw [Finset.sum_range_succ]; simpa only [hidx] using hna)
    rwa [show r + 1 + rem + 1 = r + (rem + 1) + 1 by omega] at hres

lemma ivlJsMoment_sound {S : Nat} (hS : 0 < S) (j : Nat) {R : Nat} (hR : 4 ≤ R) :
    (ivlJsMoment S j R).Mem S (∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have heven : ∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2) =
      2 * ∫ s in (0 : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2) := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((by fun_prop : Continuous fun s : ℝ => s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2)).intervalIntegrable (-(1 / 2 : ℝ)) 0)
      ((by fun_prop : Continuous fun s : ℝ => s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2)).intervalIntegrable (0 : ℝ) (1 / 2))).symm
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun s : ℝ => s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2)) (a := (0 : ℝ)) (b := 1 / 2)
    simp only [neg_zero, show ∀ s : ℝ, (-s) ^ (2 * j) = s ^ (2 * j) from fun s => by rw [pow_mul, neg_sq, ← pow_mul], neg_sq] at hneg
    linarith
  have hpow_int : ∀ k : ℕ, ∫ s in (0 : ℝ)..(1 / 2), s ^ (2 * j) * ((2 * Real.pi * s ^ 2) ^ k / (k.factorial : ℝ)) =
      (2 * Real.pi) ^ k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * k + 1) / ((2 * j + 2 * k + 1 : ℕ) : ℝ) := fun k => by
    have hpt : ∀ s : ℝ, s ^ (2 * j) * ((2 * Real.pi * s ^ 2) ^ k / (k.factorial : ℝ)) =
        ((2 * Real.pi) ^ k / (k.factorial : ℝ)) * s ^ (2 * j + 2 * k) := fun s => by
      rw [mul_pow, ← pow_mul, pow_add]; ring
    simp_rw [hpt]; rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]; push_cast; ring
  have hsum_int : ∫ s in (0 : ℝ)..(1 / 2), s ^ (2 * j) * (∑ k ∈ Finset.range (R + 1), (2 * Real.pi * s ^ 2) ^ k / (k.factorial : ℝ)) =
      ∑ k ∈ Finset.range (R + 1), (2 * Real.pi) ^ k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * k + 1) / ((2 * j + 2 * k + 1 : ℕ) : ℝ) := by
    have h1 : ∀ s : ℝ, s ^ (2 * j) * (∑ k ∈ Finset.range (R + 1), (2 * Real.pi * s ^ 2) ^ k / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range (R + 1), s ^ (2 * j) * ((2 * Real.pi * s ^ 2) ^ k / (k.factorial : ℝ)) := fun s => Finset.mul_sum _ _ _
    simp_rw [h1]
    have hlin : ∀ (s : Finset ℕ), ∫ x in (0 : ℝ)..(1 / 2), ∑ k ∈ s, x ^ (2 * j) * ((2 * Real.pi * x ^ 2) ^ k / (k.factorial : ℝ)) =
        ∑ k ∈ s, ∫ x in (0 : ℝ)..(1 / 2), x ^ (2 * j) * ((2 * Real.pi * x ^ 2) ^ k / (k.factorial : ℝ)) := fun s => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        simp_rw [Finset.sum_cons]
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), ih]
    rw [hlin]; exact Finset.sum_congr rfl fun k _ => hpow_int k
  have hlo : ∑ k ∈ Finset.range (R + 1), (2 * Real.pi) ^ k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * k + 1) / ((2 * j + 2 * k + 1 : ℕ) : ℝ) ≤
      ∫ s in (0 : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2) := by
    rw [← hsum_int]; exact intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun s hs => mul_le_mul_of_nonneg_left (taylor_sum_le_exp (by positivity) (R + 1)) (pow_nonneg hs.1 _)
  have hsmall : 2 * (Real.pi / 2) ≤ ((R + 1 : ℕ) : ℝ) := by
    have := Real.pi_lt_d6; have hR4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    push_cast; linarith
  have hhi : ∫ s in (0 : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2) ≤
      (∑ k ∈ Finset.range (R + 1), (2 * Real.pi) ^ k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * k + 1) / ((2 * j + 2 * k + 1 : ℕ) : ℝ)) +
      2 * (((2 * Real.pi / 4) ^ (R + 1) / ((R + 1).factorial : ℝ)) / (2 ^ (2 * j + 1) : ℝ)) := by
    have hpt : ∀ s ∈ Icc (0 : ℝ) (1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2) ≤
        s ^ (2 * j) * (∑ k ∈ Finset.range (R + 1), (2 * Real.pi * s ^ 2) ^ k / (k.factorial : ℝ)) +
        2 * (((2 * Real.pi / 4) ^ (R + 1) / ((R + 1).factorial : ℝ)) / (2 ^ (2 * j) : ℝ)) := fun s hs => by
      have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
      have hexp := exp_le_taylor_pad (by positivity : 0 ≤ 2 * Real.pi * s ^ 2) (R + 1) (by nlinarith [Real.pi_pos])
      have hs_p : s ^ (2 * j) ≤ 1 / (2 ^ (2 * j) : ℝ) := by
        simpa [one_div, inv_pow] using pow_le_pow_left₀ hs.1 hs.2 (2 * j)
      have hterm : (2 * Real.pi * s ^ 2) ^ (R + 1) / ((R + 1).factorial : ℝ) ≤
          (2 * Real.pi / 4) ^ (R + 1) / ((R + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) (R + 1)) (by positivity)
      calc _ ≤ s ^ (2 * j) * ((∑ k ∈ Finset.range (R + 1), _) + 2 * ((2 * Real.pi * s ^ 2) ^ (R + 1) / ((R + 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (pow_nonneg hs.1 _)
        _ = s ^ (2 * j) * (∑ k ∈ Finset.range (R + 1), _) + 2 * (s ^ (2 * j) * ((2 * Real.pi * s ^ 2) ^ (R + 1) / ((R + 1).factorial : ℝ))) := by ring
        _ ≤ _ := add_le_add le_rfl (by
            have := mul_le_mul hs_p hterm (by positivity) (by positivity)
            linarith [show (1 / (2 ^ (2 * j) : ℝ)) * ((2 * Real.pi / 4) ^ (R + 1) / ((R + 1).factorial : ℝ)) =
              ((2 * Real.pi / 4) ^ (R + 1) / ((R + 1).factorial : ℝ)) / (2 ^ (2 * j) : ℝ) by ring])
    have hint := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _) hpt
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _) intervalIntegrable_const,
      hsum_int, intervalIntegral.integral_const, smul_eq_mul] at hint
    exact hint.trans_eq (by rw [pow_succ (2 : ℝ) (2 * j)]; ring)
  have ht0 := Ivl.mem_divNat hS (by positivity : 0 < 2 ^ (2 * j + 1)) (Ivl.mem_point hS 1)
  have ha0 := Ivl.mem_divNat hS (by omega : 0 < 2 * j + 1) ht0
  have hraw := jsMomentLoop_sound hS j R 0
    (by simpa [Nat.cast_pow, one_div, inv_pow] using ht0)
    (by simpa [Finset.sum_range_one, Nat.cast_pow, one_div, inv_pow] using ha0)
  let padI := (((Ivl.pow S (((ivlPi S).mulInt 2).divNat 4) (R + 1)).divNat ((R + 1).factorial)).divNat (2 ^ (2 * j + 1))).mulInt 2
  have hpadI : padI.Mem S (2 * (((2 * Real.pi / 4) ^ (R + 1) / ((R + 1).factorial : ℝ)) / (2 ^ (2 * j + 1) : ℝ))) := by
    have hm := Ivl.mem_mulInt (Ivl.mem_divNat hS (by positivity : 0 < 2 ^ (2 * j + 1))
      (Ivl.mem_divNat hS (Nat.factorial_pos (R + 1)) (Ivl.mem_pow hS
        (Ivl.mem_divNat hS (by decide : 0 < 4) (Ivl.mem_mulInt (ivlPi_sound hS) 2)) (R + 1)))) 2
    convert hm using 1; push_cast; ring
  have hlo' : (∑ k ∈ Finset.range (R + 1), (2 * Real.pi) ^ k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * k + 1) / ((2 * j + 2 * k + 1 : ℕ) : ℝ)) ≤
      ∫ s in (0 : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2) := hlo
  have hhi' : ∫ s in (0 : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2) ≤
      (∑ k ∈ Finset.range (R + 1), (2 * Real.pi) ^ k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * k + 1) / ((2 * j + 2 * k + 1 : ℕ) : ℝ)) +
      2 * (((2 * Real.pi / 4) ^ (R + 1) / ((R + 1).factorial : ℝ)) / (2 ^ (2 * j + 1) : ℝ)) := hhi
  set loopI := jsMomentLoop S j R 0 ((Ivl.point 1 S).divNat (2 ^ (2 * j + 1)))
    (((Ivl.point 1 S).divNat (2 ^ (2 * j + 1))).divNat (2 * j + 1))
  have hraw' : loopI.Mem S (∑ k ∈ Finset.range (R + 1), (2 * Real.pi) ^ k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2 * k + 1) / ((2 * j + 2 * k + 1 : ℕ) : ℝ)) := by
    simpa only [loopI, zero_add] using hraw
  unfold ivlJsMoment; rw [heven]
  refine Ivl.mem_mulInt ⟨?_, ?_⟩ 2
  · have h1 : (0 : ℝ) ≤ ((max 0 padI.hi : Int) : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast le_max_left 0 padI.hi) hSR.le
    change ((loopI.lo - max 0 padI.hi : Int) : ℝ) / (S : ℝ) ≤ _
    rw [Int.cast_sub, sub_div]; linarith [hraw'.1, hlo', h1]
  · have h2 : (padI.hi : ℝ) / (S : ℝ) ≤ ((max 0 padI.hi : Int) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 padI.hi) hSR.le
    change _ ≤ ((loopI.hi + max 0 padI.hi : Int) : ℝ) / (S : ℝ)
    rw [Int.cast_add, add_div]; linarith [hraw'.2, hhi', h2, hpadI.2]

/-- Soundness of `ivlEvalS` against `SKernel α`. -/
lemma ivlEvalS_sound {S : Nat} (hS : 0 < S) {jsTbl : List Ivl} {J : Nat}
    (hJlen : J ≤ jsTbl.length)
    (hjs : ∀ j < J, (jsTbl.getD j ⟨0, 0⟩).Mem S (∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2)))
    {αI : Ivl} {α : ℝ} (hα : αI.Mem S α) :
    (ivlEvalS S jsTbl J αI).Mem S (SKernel α) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hpi := ivlPi_sound hS
  have hw := Ivl.mem_sq hS (Ivl.mem_mul hS hα (Ivl.mem_mulInt hpi 2))
  have h1 : (⟨S, S⟩ : Ivl).Mem S (1 : ℝ) := by simp [Ivl.Mem, div_self hSR.ne']
  have h0 : (⟨0, 0⟩ : Ivl).Mem S (0 : ℝ) := by simp [Ivl.Mem]
  have hloop : ∀ (l : List Ivl) (j : Nat) (termI accI : Ivl),
      (∀ k < l.length, (l.getD k ⟨0, 0⟩).Mem S (∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * (j + k)) * Real.exp (2 * Real.pi * s ^ 2))) →
      (j = 0 ∨ termI.Mem S ((-1 : ℝ) ^ (j - 1) * (2 * Real.pi * α) ^ (2 * (j - 1)) / ((2 * (j - 1)).factorial : ℝ))) →
      accI.Mem S (∑ k ∈ Finset.range j, (-1 : ℝ) ^ k * (2 * Real.pi * α) ^ (2 * k) / ((2 * k).factorial : ℝ) *
        ∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * k) * Real.exp (2 * Real.pi * s ^ 2)) →
      (ivlEvalS.loop S (Ivl.sq S (Ivl.mul S αI ((ivlPi S).mulInt 2))) l j termI accI).Mem S
        (∑ k ∈ Finset.range (j + l.length), (-1 : ℝ) ^ k * (2 * Real.pi * α) ^ (2 * k) / ((2 * k).factorial : ℝ) *
          ∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * k) * Real.exp (2 * Real.pi * s ^ 2)) := by
    intro l; induction l with
    | nil => intro j _ _ _ _ ha; simpa [ivlEvalS.loop] using ha
    | cons jm rest ih =>
      intro j termI accI hmem htm ha
      simp only [ivlEvalS.loop, List.length_cons]
      have hjm : jm.Mem S (∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2)) := by
        simpa using hmem 0 (by simp)
      have hnt : (if j = 0 then ⟨S, S⟩ else ((Ivl.mul S termI (Ivl.sq S (Ivl.mul S αI ((ivlPi S).mulInt 2)))).neg).divNat ((2 * j - 1) * (2 * j))).Mem S
          ((-1 : ℝ) ^ j * (2 * Real.pi * α) ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
        by_cases hj0 : j = 0
        · subst hj0; simpa using h1
        · simp only [hj0, ite_false]
          have htm' := htm.resolve_left hj0
          have hm := Ivl.mem_divNat (d := (2 * j - 1) * (2 * j)) hS (Nat.mul_pos (by omega) (by omega)) (Ivl.mem_neg (Ivl.mem_mul hS htm' hw))
          convert hm using 1
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          simp only [Nat.add_sub_cancel, show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
            show 2 * (i + 1) = (2 * i + 1) + 1 by omega,
            Nat.factorial_succ (2 * i + 1), Nat.factorial_succ (2 * i),
            pow_succ (-1 : ℝ) i, pow_add (2 * Real.pi * α) (2 * i) 2]
          rw [show (2 * i + 1 + 1 : ℕ) = 2 * (i + 1) by omega]
          have hf0 : ((2 * i).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * i)
          have hf1 : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
          have hf2 : (2 * (i : ℝ) + 1 + 1) ≠ 0 := by positivity
          have hf3 : (2 * ((i : ℝ) + 1)) ≠ 0 := by positivity
          push_cast
          field_simp [hf0, hf1, hf2, hf3]
      have hacc := Ivl.mem_add ha (Ivl.mem_mul hS hnt hjm)
      rw [← Finset.sum_range_succ] at hacc
      have hrest : ∀ k < rest.length, (rest.getD k ⟨0, 0⟩).Mem S
          (∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * (j + 1 + k)) * Real.exp (2 * Real.pi * s ^ 2)) :=
        fun k hk => by simpa [show j + (k + 1) = j + 1 + k by omega] using hmem (k + 1) (by simp; omega)
      have := ih (j + 1) _ _ hrest (Or.inr (by simpa using hnt)) hacc
      rwa [show j + 1 + rest.length = j + (rest.length + 1) by omega] at this
  have hraw := hloop (jsTbl.take J) 0 ⟨S, S⟩ ⟨0, 0⟩
    (fun k hk => by
      have hkJ : k < J := by rw [List.length_take] at hk; omega
      rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take]
      have := hjs k hkJ
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      simpa only [zero_add] using this)
    (Or.inl rfl) (by simpa using h0)
  rw [List.length_take, min_eq_left hJlen, zero_add] at hraw
  have hsum_eq : ∑ k ∈ Finset.range J, (-1 : ℝ) ^ k * (2 * Real.pi * α) ^ (2 * k) / ((2 * k).factorial : ℝ) *
        (∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * k) * Real.exp (2 * Real.pi * s ^ 2)) =
      ∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2) *
        ∑ k ∈ Finset.range J, (-1 : ℝ) ^ k * (2 * Real.pi * α * s) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    have hlin : ∀ (st : Finset ℕ),
        ∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2) * ∑ k ∈ st, (-1 : ℝ) ^ k * (2 * Real.pi * α * s) ^ (2 * k) / ((2 * k).factorial : ℝ) =
        ∑ k ∈ st, (-1 : ℝ) ^ k * (2 * Real.pi * α) ^ (2 * k) / ((2 * k).factorial : ℝ) *
          ∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * k) * Real.exp (2 * Real.pi * s ^ 2) := fun st => by
      induction st using Finset.cons_induction with
      | empty => simp
      | cons a st ha ih =>
        have hpt : ∀ s : ℝ, Real.exp (2 * Real.pi * s ^ 2) *
            ∑ k ∈ Finset.cons a st ha, (-1 : ℝ) ^ k * (2 * Real.pi * α * s) ^ (2 * k) / ((2 * k).factorial : ℝ) =
            ((-1 : ℝ) ^ a * (2 * Real.pi * α) ^ (2 * a) / ((2 * a).factorial : ℝ)) * (s ^ (2 * a) * Real.exp (2 * Real.pi * s ^ 2)) +
            Real.exp (2 * Real.pi * s ^ 2) * ∑ k ∈ st, (-1 : ℝ) ^ k * (2 * Real.pi * α * s) ^ (2 * k) / ((2 * k).factorial : ℝ) := fun s => by
          rw [Finset.sum_cons, mul_add, mul_pow]; ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul, ih, Finset.sum_cons]
    exact (hlin (Finset.range J)).symm
  have hdiff : |SKernel α - ∑ k ∈ Finset.range J, (-1 : ℝ) ^ k * (2 * Real.pi * α) ^ (2 * k) / ((2 * k).factorial : ℝ) *
      (∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * k) * Real.exp (2 * Real.pi * s ^ 2))| ≤
      (19001 / 10000 : ℝ) * ((Real.pi * |α|) ^ (2 * J) / ((2 * J).factorial : ℝ)) := by
    rw [hsum_eq]; unfold SKernel
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    calc _ ≤ ∫ s in (-(1 / 2) : ℝ)..(1 / 2), |Real.exp (2 * Real.pi * s ^ 2) * (Real.cos (2 * Real.pi * α * s) - ∑ k ∈ Finset.range J, _)| := by
          refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans_eq (intervalIntegral.integral_congr fun s _ => by rw [mul_sub])
      _ ≤ ∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2) * ((Real.pi * |α|) ^ (2 * J) / ((2 * J).factorial : ℝ)) := by
          refine intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left ((abs_sin_sub_taylor_le (2 * Real.pi * α * s) J).2.trans ?_) (Real.exp_pos _).le
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * J)) (by positivity)
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr hs
          nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg α), hs_abs]
      _ = Js * ((Real.pi * |α|) ^ (2 * J) / ((2 * J).factorial : ℝ)) := by rw [intervalIntegral.integral_mul_const]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right Js_le (by positivity)
  have hremI := Ivl.mem_mul hS (Ivl.mem_ofRat hS (by decide : 0 < 10000) 19001)
    (Ivl.mem_divNat hS (Nat.factorial_pos (2 * J)) (Ivl.mem_pow hS (Ivl.mem_mul hS hpi (Ivl.mem_abs hS hα)) (2 * J)))
  have hmem := Ivl.mem_widen hraw (hdiff.trans (by
    exact hremI.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 _) hSR.le)))
  rw [add_sub_cancel] at hmem
  exact hmem

/-- Evaluate `H0Hat lam om` in `Ivl` using symmetric Gauss–Legendre `pairs` (scaled by `S_q`,
lifted by `lift` to `S = S_q * lift`) on `[-g0, g0]`, `piI`, `g0I`, and `ivlEvalS` from `jsTbl`. -/
def ivlEvalH0Hat (S lift : Nat) (pairs : List (Int × Int)) (jsTbl : List Ivl) (J : Nat)
    (piI g0I omI : Ivl) (mExp nExp : Nat) : Ivl :=
  let liftI : Int := lift
  let sumI : Ivl := pairs.foldl (fun acc p =>
    let vI : Ivl := ⟨p.1 * liftI, p.1 * liftI⟩
    let wI : Ivl := ⟨p.2 * liftI, p.2 * liftI⟩
    let etaI := Ivl.mul S g0I vI
    let uP := omI.sub etaI
    let uM := omI.add etaI
    let eP := ivlExpNeg S mExp nExp (Ivl.mul S piI (Ivl.sq S uP))
    let eM := ivlExpNeg S mExp nExp (Ivl.mul S piI (Ivl.sq S uM))
    let sP := ivlEvalS S jsTbl J (etaI.sub (omI.mulInt 2))
    let sM := ivlEvalS S jsTbl J (etaI.neg.sub (omI.mulInt 2))
    acc.add (Ivl.mul S wI ((Ivl.mul S eP sP).add (Ivl.mul S eM sM)))) ⟨0, 0⟩
  Ivl.mul S g0I sumI

/-- Soundness of `ivlEvalH0Hat` against `∫_{-g0}^{g0} exp(-π(om - eta)²) SKernel(eta - 2 om) d eta`
(missing only the outer `π * cNorm lam` factor). Accepts verified `S_q` quadrature facts directly
so `S16` checks (`gl28S16_verified`, `gl20S16_verified`) lift cleanly to `S22` without recomputation. -/
lemma ivlEvalH0Hat_sound {S S_q lift : Nat} (hS : 0 < S) (hSq : 0 < S_q) (hlift : S = S_q * lift)
    {pairs : List (Int × Int)} {K : ℕ} (hK : 1 ≤ K) {epsLow Wtot : ℝ}
    (hv_mem : ∀ p ∈ (pairs.map fun p => ((p.1 : ℝ) / (S_q : ℝ), (p.2 : ℝ) / (S_q : ℝ))), p.1 ∈ Icc (-1 : ℝ) 1)
    (hw_nn : ∀ p ∈ (pairs.map fun p => ((p.1 : ℝ) / (S_q : ℝ), (p.2 : ℝ) / (S_q : ℝ))), 0 ≤ p.2)
    (hWtot : ((pairs.map fun p => ((p.1 : ℝ) / (S_q : ℝ), (p.2 : ℝ) / (S_q : ℝ))).map fun p => 2 * p.2).sum ≤ Wtot)
    (hepsLow : 0 ≤ epsLow)
    (hexact : ∀ m : ℕ, m < K →
      |(∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval v) -
        ((pairs.map fun p => ((p.1 : ℝ) / (S_q : ℝ), (p.2 : ℝ) / (S_q : ℝ))).map fun p =>
          2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval p.1).sum| ≤ epsLow)
    {jsTbl : List Ivl} {J : Nat} (hJlen : J ≤ jsTbl.length)
    (hjs : ∀ j < J, (jsTbl.getD j ⟨0, 0⟩).Mem S (∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2)))
    {lam om : ℝ} {piI g0I omI : Ivl} {mExp nExp : Nat}
    (hlam0 : 0 < lam) (hpiI : piI.Mem S Real.pi) (hg0I : g0I.Mem S (Real.sqrt 2 * lam)) (homI : omI.Mem S om)
    {r Mstrip quadErr : ℝ} (hr : 0 < r) (hM_nn : 0 ≤ Mstrip)
    (hstrip : ∀ θ : ℝ,
      let g0 := Real.sqrt 2 * lam
      let im := g0 * Real.sinh r
      (19001 / 10000 : ℝ) * Real.exp (Real.pi * im ^ 2 + Real.pi * im) ≤ Mstrip)
    (hquad :
      (Real.sqrt 2 * lam) * (Mstrip * (2 * epsLow +
        2 * (2 + Wtot) * Real.exp (-2 * (K : ℝ) * r)) / (1 - Real.exp (-2 * r))) ≤ quadErr) :
    let qI := ivlEvalH0Hat S lift pairs jsTbl J piI g0I omI mExp nExp
    |(∫ eta in (-(Real.sqrt 2 * lam))..(Real.sqrt 2 * lam),
        Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om)) -
      ((qI.lo + qI.hi : ℝ) / (2 * (S : ℝ)))| ≤
      ((qI.hi - qI.lo : ℝ) / (2 * (S : ℝ))) + quadErr := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSqR : (0 : ℝ) < (S_q : ℝ) := by exact_mod_cast hSq
  have hlift_pos : 0 < lift := by
    by_contra h0; push Not at h0
    have : lift = 0 := by omega
    subst this; simp at hlift; omega
  have hliftR : (lift : ℝ) ≠ 0 := by exact_mod_cast hlift_pos.ne'
  set g0 := Real.sqrt 2 * lam
  have hg0_pos : 0 < g0 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hlam0
  set rp := pairs.map fun p => ((p.1 : ℝ) / (S_q : ℝ), (p.2 : ℝ) / (S_q : ℝ))
  let hfn : ℂ → ℂ := fun v =>
    Complex.exp (-(Real.pi : ℂ) * ((om : ℂ) - (g0 : ℂ) * v) ^ 2) *
      ∫ s in (-(1 / 2) : ℝ)..(1 / 2),
        Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) *
          Complex.cos (2 * (Real.pi : ℂ) * ((g0 : ℂ) * v - 2 * (om : ℂ)) * (s : ℂ))
  have hh_diff : Differentiable ℂ hfn := by
    intro z; dsimp [hfn]
    refine (DifferentiableAt.cexp (by fun_prop)).mul ?_
    have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℂ) (F := fun w (s : ℝ) => Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) *
        Complex.cos (2 * (Real.pi : ℂ) * ((g0 : ℂ) * w - 2 * (om : ℂ)) * (s : ℂ)))
      (F' := fun w (s : ℝ) => Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) *
        (-Complex.sin (2 * (Real.pi : ℂ) * ((g0 : ℂ) * w - 2 * (om : ℂ)) * (s : ℂ)) * (2 * (Real.pi : ℂ) * (g0 : ℂ) * (s : ℂ))))
      (bound := fun _ => Real.exp (Real.pi / 2) * Real.exp (Real.pi * (g0 * (‖z‖ + 1) + 2 * |om|)) * (2 * Real.pi * g0))
      (s := Metric.ball z 1) (Metric.ball_mem_nhds z one_pos)
      (Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun s hs w hw => by
        rw [uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hs
        have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨hs.1.le, hs.2⟩
        have hw_n : ‖w‖ ≤ ‖z‖ + 1 := by
          have := Metric.mem_ball.mp hw; rw [dist_eq_norm] at this
          linarith [norm_sub_norm_le w z]
        have hsin_bd : ‖Complex.sin (2 * (Real.pi : ℂ) * ((g0 : ℂ) * w - 2 * (om : ℂ)) * (s : ℂ))‖ ≤
            Real.exp (Real.pi * (g0 * (‖z‖ + 1) + 2 * |om|)) := by
          have hI : |(2 * (Real.pi : ℂ) * ((g0 : ℂ) * w - 2 * (om : ℂ)) * (s : ℂ)).im| ≤
              Real.pi * (g0 * (‖z‖ + 1) + 2 * |om|) := by
            calc _ ≤ ‖2 * (Real.pi : ℂ) * ((g0 : ℂ) * w - 2 * (om : ℂ)) * (s : ℂ)‖ := Complex.abs_im_le_norm _
              _ = 2 * Real.pi * ‖(g0 : ℂ) * w - 2 * (om : ℂ)‖ * |s| := by
                  simp [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
              _ ≤ 2 * Real.pi * (g0 * (‖z‖ + 1) + 2 * |om|) * (1 / 2) := by
                  gcongr
                  calc ‖(g0 : ℂ) * w - 2 * (om : ℂ)‖ ≤ ‖(g0 : ℂ) * w‖ + ‖2 * (om : ℂ)‖ := norm_sub_le _ _
                    _ = g0 * ‖w‖ + 2 * |om| := by simp [norm_mul, abs_of_pos hg0_pos]
                    _ ≤ g0 * (‖z‖ + 1) + 2 * |om| := by gcongr
              _ = _ := by ring
          rw [Complex.sin]
          calc ‖(Complex.exp (-(2 * (Real.pi : ℂ) * ((g0 : ℂ) * w - 2 * (om : ℂ)) * (s : ℂ)) * Complex.I) -
                  Complex.exp ((2 * (Real.pi : ℂ) * ((g0 : ℂ) * w - 2 * (om : ℂ)) * (s : ℂ)) * Complex.I)) * Complex.I / 2‖
              ≤ (‖Complex.exp _‖ + ‖Complex.exp _‖) / 2 := by
                rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
                exact div_le_div_of_nonneg_right (norm_sub_le _ _) two_pos.le
            _ ≤ (Real.exp (Real.pi * (g0 * (‖z‖ + 1) + 2 * |om|)) + Real.exp (Real.pi * (g0 * (‖z‖ + 1) + 2 * |om|))) / 2 := by
                rw [Complex.norm_exp, Complex.norm_exp]
                exact div_le_div_of_nonneg_right (add_le_add
                  (Real.exp_le_exp.mpr (by rw [Complex.mul_re]; simp only [Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, Complex.neg_im, neg_neg]; linarith [(abs_le.mp hI).2]))
                  (Real.exp_le_exp.mpr (by rw [Complex.mul_re]; simp only [Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]; linarith [(abs_le.mp hI).1]))) two_pos.le
            _ = _ := by ring
        rw [norm_mul, Complex.norm_exp, norm_mul, norm_neg]
        have he1 : Real.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2).re ≤ Real.exp (Real.pi / 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hre : (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2).re = 2 * Real.pi * s ^ 2 := by norm_cast
          have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [(abs_le.mp hs_abs).1, (abs_le.mp hs_abs).2]
          rw [hre]; nlinarith [Real.pi_pos, hs2]
        have hfac : ‖2 * (Real.pi : ℂ) * (g0 : ℂ) * (s : ℂ)‖ ≤ 2 * Real.pi * g0 := by
          simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, abs_of_pos hg0_pos]
          have hs1 : |s| ≤ 1 := by linarith [hs_abs]
          exact mul_le_of_le_one_right (by positivity) hs1
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul he1 hsin_bd (norm_nonneg _) (Real.exp_pos _).le) hfac (norm_nonneg _) (by positivity))
      intervalIntegrable_const (μ := volume)
      (Eventually.of_forall fun s _ w _ => by
        have hlin : HasDerivAt (fun u : ℂ => 2 * (Real.pi : ℂ) * ((g0 : ℂ) * u - 2 * (om : ℂ)) * (s : ℂ))
            (2 * (Real.pi : ℂ) * (g0 : ℂ) * (s : ℂ)) w :=
          (((((hasDerivAt_id w).const_mul (g0 : ℂ)).sub_const _).const_mul (2 * (Real.pi : ℂ))).mul_const (s : ℂ)).congr_deriv (by ring)
        exact ((Complex.hasDerivAt_cos _).comp w hlin).const_mul _ |>.congr_deriv (by ring))
    exact this.2.differentiableAt
  have hh_coe : ∀ v : ℝ, hfn (v : ℂ) = ((Real.exp (-Real.pi * (om - g0 * v) ^ 2) * SKernel (g0 * v - 2 * om) : ℝ) : ℂ) := fun v => by
    dsimp only [hfn]; unfold SKernel
    rw [Complex.ofReal_mul (Real.exp _)]
    have h1 : Complex.exp (-(Real.pi : ℂ) * ((om : ℂ) - (g0 : ℂ) * (v : ℂ)) ^ 2) =
        ((Real.exp (-Real.pi * (om - g0 * v) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast [g0]; ring
    have h2 : ∫ s in (-(1 / 2) : ℝ)..(1 / 2),
          Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) * Complex.cos (2 * (Real.pi : ℂ) * ((g0 : ℂ) * (v : ℂ) - 2 * (om : ℂ)) * (s : ℂ)) =
        ((∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2) * Real.cos (2 * Real.pi * (g0 * v - 2 * om) * s) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal (f := fun s : ℝ => Real.exp (2 * Real.pi * s ^ 2) * Real.cos (2 * Real.pi * (g0 * v - 2 * om) * s))]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [Complex.ofReal_mul (Real.exp _), Complex.ofReal_exp, Complex.ofReal_cos]
      have ha : 2 * (Real.pi : ℂ) * (s : ℂ) ^ 2 = ((2 * Real.pi * s ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hb : 2 * (Real.pi : ℂ) * ((g0 : ℂ) * (v : ℂ) - 2 * (om : ℂ)) * (s : ℂ) = ((2 * Real.pi * (g0 * v - 2 * om) * s : ℝ) : ℂ) := by push_cast [g0]; ring
      rw [ha, hb]
    exact congrArg₂ (· * ·) h1 h2
  have hh_real : ∀ v : ℝ, v ∈ Icc (-1 : ℝ) 1 → (hfn v).im = 0 := fun v _ => by
    rw [hh_coe v, Complex.ofReal_im]
  have hh_re : ∀ v : ℝ, (hfn v).re = Real.exp (-Real.pi * (om - g0 * v) ^ 2) * SKernel (g0 * v - 2 * om) := fun v => by
    rw [hh_coe v, Complex.ofReal_re]
  have hh_bd : ∀ θ : ℝ, ‖hfn (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I))‖ ≤ Mstrip := fun θ => by
    have hcos_im : (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)).im = Real.sin θ * Real.sinh r := by
      rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.mul_im]
    set im := g0 * Real.sinh r
    have h1 : ‖Complex.exp (-(Real.pi : ℂ) * ((om : ℂ) - (g0 : ℂ) * Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)) ^ 2)‖ ≤
        Real.exp (Real.pi * im ^ 2) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      set w := (om : ℂ) - (g0 : ℂ) * Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)
      have hre : (-(Real.pi : ℂ) * w ^ 2).re = -Real.pi * (w.re ^ 2 - w.im ^ 2) := by
        simp [pow_two, Complex.mul_re]
      have hwim : |w.im| ≤ im := by
        dsimp [w, im]; simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_mul, add_zero, zero_sub, abs_neg, hcos_im, abs_mul, abs_of_pos hg0_pos,
          abs_of_pos (Real.sinh_pos_iff.mpr hr)]
        have : |Real.sin θ| * Real.sinh r ≤ 1 * Real.sinh r :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (Real.sinh_pos_iff.mpr hr).le
        nlinarith [hg0_pos]
      have hsq_im : w.im ^ 2 ≤ im ^ 2 := by nlinarith [sq_abs w.im, abs_nonneg w.im, hwim]
      rw [hre]; nlinarith [Real.pi_pos, sq_nonneg w.re, hsq_im]
    have h2 : ‖∫ s in (-(1 / 2) : ℝ)..(1 / 2), Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) *
        Complex.cos (2 * (Real.pi : ℂ) * ((g0 : ℂ) * Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I) - 2 * (om : ℂ)) * (s : ℂ))‖ ≤
        (19001 / 10000 : ℝ) * Real.exp (Real.pi * im) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
      calc _ ≤ ∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2) * Real.exp (Real.pi * im) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
            have hre : (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2).re = 2 * Real.pi * s ^ 2 := by norm_cast
            rw [norm_mul, Complex.norm_exp, hre]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr hs
            have him_c : |(2 * (Real.pi : ℂ) * ((g0 : ℂ) * Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I) - 2 * (om : ℂ)) * (s : ℂ)).im| ≤ Real.pi * im := by
              have hval : (2 * (Real.pi : ℂ) * ((g0 : ℂ) * Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I) - 2 * (om : ℂ)) * (s : ℂ)).im =
                  2 * Real.pi * g0 * (Real.sin θ * Real.sinh r) * s := by
                simp only [Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
                  Complex.ofReal_im, Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat, hcos_im]
                ring
              rw [hval]
              simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hg0_pos, abs_of_pos (Real.sinh_pos_iff.mpr hr)]
              dsimp [im]
              have h1 : |Real.sin θ| * |s| ≤ 1 * (1 / 2) :=
                mul_le_mul (Real.abs_sin_le_one θ) hs_abs (abs_nonneg _) (by norm_num)
              have hpos : 0 ≤ 2 * Real.pi * g0 * Real.sinh r := by positivity [Real.sinh_pos_iff.mpr hr]
              calc 2 * Real.pi * g0 * (|Real.sin θ| * Real.sinh r) * |s|
                  = (2 * Real.pi * g0 * Real.sinh r) * (|Real.sin θ| * |s|) := by ring
                _ ≤ (2 * Real.pi * g0 * Real.sinh r) * (1 * (1 / 2)) := mul_le_mul_of_nonneg_left h1 hpos
                _ = Real.pi * (g0 * Real.sinh r) := by ring
            rw [Complex.cos]
            calc ‖(Complex.exp _ + Complex.exp _) / 2‖ ≤ (‖Complex.exp _‖ + ‖Complex.exp _‖) / 2 := by
                  rw [norm_div, Complex.norm_two]; exact div_le_div_of_nonneg_right (norm_add_le _ _) two_pos.le
              _ ≤ (Real.exp (Real.pi * im) + Real.exp (Real.pi * im)) / 2 := by
                  rw [Complex.norm_exp, Complex.norm_exp]; gcongr
                  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]; linarith [(abs_le.mp him_c).1]
                  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, Complex.neg_im, neg_neg]; linarith [(abs_le.mp him_c).2]
              _ = _ := by ring
        _ = Js * Real.exp (Real.pi * im) := by rw [intervalIntegral.integral_mul_const]; rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right Js_le (Real.exp_pos _).le
    calc _ ≤ Real.exp (Real.pi * im ^ 2) * ((19001 / 10000 : ℝ) * Real.exp (Real.pi * im)) := by
          dsimp [hfn]; rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = (19001 / 10000 : ℝ) * Real.exp (Real.pi * im ^ 2 + Real.pi * im) := by rw [Real.exp_add]; ring
      _ ≤ Mstrip := hstrip θ
  have hqerr := symm_quad_strip_error_le hv_mem hw_nn hWtot hepsLow hK hexact hh_diff hh_real hM_nn hr hh_bd
  have hcv : ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om) =
      g0 * ∫ v in (-1 : ℝ)..1, (hfn v).re := by
    have hch := intervalIntegral.integral_comp_mul_left (f := fun eta => Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om)) (a := (-1 : ℝ)) (b := 1) hg0_pos.ne'
    rw [show g0 * -1 = -g0 by ring, mul_one, smul_eq_mul] at hch
    have h1 := congrArg (g0 * ·) hch
    simp only [← mul_assoc, mul_inv_cancel₀ hg0_pos.ne', one_mul] at h1
    rw [← h1]; congr 1; exact intervalIntegral.integral_congr fun v _ => (hh_re v).symm
  have hmem_fold : ∀ (l : List (Int × Int)) (accI : Ivl) (acc : ℝ), accI.Mem S acc →
      (l.foldl (fun a p =>
        let vI : Ivl := ⟨p.1 * (lift : Int), p.1 * (lift : Int)⟩
        let wI : Ivl := ⟨p.2 * (lift : Int), p.2 * (lift : Int)⟩
        let etaI := Ivl.mul S g0I vI
        let uP := omI.sub etaI
        let uM := omI.add etaI
        let eP := ivlExpNeg S mExp nExp (Ivl.mul S piI (Ivl.sq S uP))
        let eM := ivlExpNeg S mExp nExp (Ivl.mul S piI (Ivl.sq S uM))
        let sP := ivlEvalS S jsTbl J (etaI.sub (omI.mulInt 2))
        let sM := ivlEvalS S jsTbl J (etaI.neg.sub (omI.mulInt 2))
        a.add (Ivl.mul S wI ((Ivl.mul S eP sP).add (Ivl.mul S eM sM)))) accI).Mem S
      (acc + ((l.map fun p => ((p.1 : ℝ) / (S_q : ℝ), (p.2 : ℝ) / (S_q : ℝ))).map fun p => p.2 * ((hfn p.1).re + (hfn (-p.1)).re)).sum) := by
    intro l; induction l with
    | nil => intro accI acc ha; simpa using ha
    | cons p rest ih =>
      intro accI acc ha; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hdiv_eq : ∀ z : Int, ((z * (lift : Int) : Int) : ℝ) / (S : ℝ) = (z : ℝ) / (S_q : ℝ) := fun z => by
        rw [hlift]; push_cast; rw [mul_div_mul_right _ _ hliftR]
      have hvI : (⟨p.1 * (lift : Int), p.1 * (lift : Int)⟩ : Ivl).Mem S ((p.1 : ℝ) / (S_q : ℝ)) := by
        simp only [Ivl.Mem, hdiv_eq]; exact ⟨le_rfl, le_rfl⟩
      have hwI : (⟨p.2 * (lift : Int), p.2 * (lift : Int)⟩ : Ivl).Mem S ((p.2 : ℝ) / (S_q : ℝ)) := by
        simp only [Ivl.Mem, hdiv_eq]; exact ⟨le_rfl, le_rfl⟩
      have hetaI := Ivl.mem_mul hS hg0I hvI
      have heP := ivlExpNeg_sound hS (m := mExp) (n := nExp) (Ivl.mem_mul hS hpiI (Ivl.mem_sq hS (Ivl.mem_sub homI hetaI))) (by positivity)
      have heM := ivlExpNeg_sound hS (m := mExp) (n := nExp) (Ivl.mem_mul hS hpiI (Ivl.mem_sq hS (Ivl.mem_add homI hetaI))) (by positivity)
      have hsP := ivlEvalS_sound hS hJlen hjs (Ivl.mem_sub hetaI (Ivl.mem_mulInt homI 2))
      have hsM := ivlEvalS_sound hS hJlen hjs (Ivl.mem_sub (Ivl.mem_neg hetaI) (Ivl.mem_mulInt homI 2))
      have hterm := Ivl.mem_mul hS hwI (Ivl.mem_add (Ivl.mem_mul hS heP hsP) (Ivl.mem_mul hS heM hsM))
      have hstep := Ivl.mem_add ha hterm
      have hmatch : ((p.2 : ℝ) / (S_q : ℝ)) *
          (Real.exp (-(Real.pi * (om - g0 * ((p.1 : ℝ) / (S_q : ℝ))) ^ 2)) * SKernel (g0 * ((p.1 : ℝ) / (S_q : ℝ)) - 2 * om) +
           Real.exp (-(Real.pi * (om + g0 * ((p.1 : ℝ) / (S_q : ℝ))) ^ 2)) * SKernel (-(g0 * ((p.1 : ℝ) / (S_q : ℝ))) - 2 * om)) =
          ((p.2 : ℝ) / (S_q : ℝ)) * ((hfn ((p.1 : ℝ) / (S_q : ℝ))).re + (hfn (-((p.1 : ℝ) / (S_q : ℝ)))).re) := by
        have h1 := hh_re ((p.1 : ℝ) / (S_q : ℝ))
        have h2 := hh_re (-((p.1 : ℝ) / (S_q : ℝ)))
        rw [Complex.ofReal_div] at h1
        rw [Complex.ofReal_neg, Complex.ofReal_div] at h2
        rw [h1, h2]
        have he1 : -(Real.pi * (om - g0 * ((p.1 : ℝ) / (S_q : ℝ))) ^ 2) = -Real.pi * (om - g0 * ((p.1 : ℝ) / (S_q : ℝ))) ^ 2 := by ring
        have he2 : -(Real.pi * (om + g0 * ((p.1 : ℝ) / (S_q : ℝ))) ^ 2) = -Real.pi * (om - g0 * (-((p.1 : ℝ) / (S_q : ℝ)))) ^ 2 := by ring
        have hs2 : -(g0 * ((p.1 : ℝ) / (S_q : ℝ))) - 2 * om = g0 * (-((p.1 : ℝ) / (S_q : ℝ))) - 2 * om := by ring
        rw [he1, he2, hs2]
      simp only [Int.cast_ofNat] at hstep
      rw [hmatch] at hstep
      simpa [add_assoc] using ih _ _ hstep
  have hsum_mem := hmem_fold pairs ⟨0, 0⟩ 0 (by simp [Ivl.Mem])
  simp only [zero_add] at hsum_mem
  have hqI_mem : (ivlEvalH0Hat S lift pairs jsTbl J piI g0I omI mExp nExp).Mem S
      (g0 * (rp.map fun p => p.2 * ((hfn p.1).re + (hfn (-p.1)).re)).sum) :=
    Ivl.mem_mul hS hg0I hsum_mem
  rw [hcv, abs_le]
  have hscaled := mul_le_mul_of_nonneg_left hqerr hg0_pos.le
  rw [← abs_of_pos hg0_pos, ← abs_mul, mul_sub] at hscaled
  rw [abs_of_pos hg0_pos] at hscaled
  have hmid := abs_le.mp (hscaled.trans hquad)
  set qI := ivlEvalH0Hat S lift pairs jsTbl J piI g0I omI mExp nExp
  have hlo_eq : (qI.lo : ℝ) / (S : ℝ) = ((qI.lo + qI.hi : ℝ) / (2 * (S : ℝ))) - ((qI.hi - qI.lo : ℝ) / (2 * (S : ℝ))) := by ring
  have hhi_eq : (qI.hi : ℝ) / (S : ℝ) = ((qI.lo + qI.hi : ℝ) / (2 * (S : ℝ))) + ((qI.hi - qI.lo : ℝ) / (2 * (S : ℝ))) := by ring
  constructor <;> linarith [hqI_mem.1, hqI_mem.2, hmid.1, hmid.2, hlo_eq, hhi_eq]

/-! ## 3. Discrete Even Chebyshev–Gauss Orthogonality and Uniform Derivative Approximation -/

/-- Exact discrete cosine sum `∑_{i=0}^{K-1} cos(r * (2i+1) π / (4K))` for even `r`. -/
lemma sum_cos_cheb_gauss_even {K : ℕ} (hK : 1 ≤ K) {r : ℤ} (hdiv : ¬ (2 * K : ℤ) ∣ r) :
    ∑ i ∈ Finset.range K, Real.cos ((r : ℝ) * ((2 * (i : ℝ) + 1) * Real.pi / (2 * (K : ℝ)))) = 0 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set θ : ℝ := (r : ℝ) * Real.pi / (2 * (K : ℝ))
  have hsin_ne : Real.sin θ ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have : (r : ℝ) = (m : ℝ) * (2 * (K : ℝ)) := by
      dsimp [θ] at hm; field_simp [Real.pi_ne_zero, hKpos.ne'] at hm; linarith
    have hint : r = m * (2 * (K : ℤ)) := by exact_mod_cast this
    exact hdiv ⟨m, by linarith⟩
  have htel : ∀ i : ℕ, 2 * Real.sin θ * Real.cos ((r : ℝ) * ((2 * (i : ℝ) + 1) * Real.pi / (2 * (K : ℝ)))) =
      Real.sin ((2 * ((i + 1 : ℕ) : ℝ)) * θ) - Real.sin ((2 * (i : ℝ)) * θ) := fun i => by
    have hA : (2 * ((i + 1 : ℕ) : ℝ)) * θ = (r : ℝ) * ((2 * (i : ℝ) + 1) * Real.pi / (2 * (K : ℝ))) + θ := by
      dsimp [θ]; push_cast; ring
    have hB : (2 * (i : ℝ)) * θ = (r : ℝ) * ((2 * (i : ℝ) + 1) * Real.pi / (2 * (K : ℝ))) - θ := by
      dsimp [θ]; push_cast; ring
    rw [hA, hB, Real.sin_add, Real.sin_sub]; ring
  have htel_sum : ∀ (M : ℕ) (φ : ℝ),
      ∑ i ∈ Finset.range M, (Real.sin ((2 * ((i + 1 : ℕ) : ℝ)) * φ) - Real.sin ((2 * (i : ℝ)) * φ)) =
      Real.sin ((2 * (M : ℝ)) * φ) - Real.sin 0 := fun M φ => by
    induction M with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum : 2 * Real.sin θ * ∑ i ∈ Finset.range K, Real.cos ((r : ℝ) * ((2 * (i : ℝ) + 1) * Real.pi / (2 * (K : ℝ)))) =
      Real.sin ((2 * (K : ℝ)) * θ) - Real.sin 0 := by
    rw [Finset.mul_sum]; simp_rw [htel]; exact htel_sum K θ
  have h2K : (2 * (K : ℝ)) * θ = (r : ℝ) * Real.pi := by dsimp [θ]; field_simp [hKpos.ne']
  rw [h2K, Real.sin_int_mul_pi, Real.sin_zero, sub_self] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

/-- Exact discrete even Chebyshev–Gauss orthogonality on `θ_i = (2i+1) π / (4K)` (`i < K`):
for `0 ≤ j, m < K`, `(1/K) ∑_{i=0}^{K-1} cos(2j θ_i) cos(2m θ_i) = δ_{jm} * (if j = 0 then 1 else 1/2)`. -/
lemma discrete_even_cheb_ortho {K j m : ℕ} (hK : 1 ≤ K) (hj : j < K) (hm : m < K) :
    ∑ i ∈ Finset.range K,
      Real.cos ((2 * (j : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) *
      Real.cos ((2 * (m : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) =
    if j = m then (if j = 0 then (K : ℝ) else (K : ℝ) / 2) else 0 := by
  have hprod : ∀ i : ℕ,
      Real.cos ((2 * (j : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) *
      Real.cos ((2 * (m : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) =
      (1 / 2 : ℝ) * (Real.cos (((j : ℤ) + (m : ℤ) : ℤ) * ((2 * (i : ℝ) + 1) * Real.pi / (2 * (K : ℝ)))) +
        Real.cos (((j : ℤ) - (m : ℤ) : ℤ) * ((2 * (i : ℝ) + 1) * Real.pi / (2 * (K : ℝ))))) := fun i => by
    have hA : (((j : ℤ) + (m : ℤ) : ℤ) : ℝ) * ((2 * (i : ℝ) + 1) * Real.pi / (2 * (K : ℝ))) =
        (2 * (j : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))) +
        (2 * (m : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))) := by push_cast; ring
    have hB : (((j : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((2 * (i : ℝ) + 1) * Real.pi / (2 * (K : ℝ))) =
        (2 * (j : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))) -
        (2 * (m : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))) := by push_cast; ring
    rw [hA, hB, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hprod]; rw [← Finset.mul_sum, Finset.sum_add_distrib]
  by_cases hjm : j = m
  · subst hjm; simp only [ite_true, sub_self, Int.cast_zero, zero_mul, Real.cos_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    by_cases hj0 : j = 0
    · subst hj0; simp; ring
    · simp only [hj0, ite_false]
      have hnd : ¬ (2 * (K : ℤ)) ∣ ((j : ℤ) + (j : ℤ)) := by
        intro ⟨q, hq⟩
        have hpos : 0 < (j : ℤ) + (j : ℤ) := by omega
        have hlt : (j : ℤ) + (j : ℤ) < 2 * (K : ℤ) := by omega
        rcases le_or_gt q 0 with hq0 | hq1 <;> nlinarith
      rw [sum_cos_cheb_gauss_even hK hnd, zero_add]; ring
  · simp only [hjm, ite_false]
    have hnd1 : ¬ (2 * (K : ℤ)) ∣ ((j : ℤ) + (m : ℤ)) := by
      intro ⟨q, hq⟩
      have hpos : 0 < (j : ℤ) + (m : ℤ) := by omega
      have hlt : (j : ℤ) + (m : ℤ) < 2 * (K : ℤ) := by omega
      rcases le_or_gt q 0 with hq0 | hq1 <;> nlinarith
    have hnd2 : ¬ (2 * (K : ℤ)) ∣ ((j : ℤ) - (m : ℤ)) := by
      intro ⟨q, hq⟩
      have hne : (j : ℤ) - (m : ℤ) ≠ 0 := by omega
      have h1 : -(2 * (K : ℤ)) < (j : ℤ) - (m : ℤ) := by omega
      have h2 : (j : ℤ) - (m : ℤ) < 2 * (K : ℤ) := by omega
      rcases lt_or_gt_of_ne hne with hn | hp
      · rcases le_or_gt 0 q with hq0 | hq1 <;> nlinarith
      · rcases le_or_gt q 0 with hq0 | hq1 <;> nlinarith
    rw [sum_cos_cheb_gauss_even hK hnd1, sum_cos_cheb_gauss_even hK hnd2]; ring

/-- Soundness of `ivlEvalEvenCheb` against `evalEvenChebR`. -/
lemma ivlEvalEvenCheb_sound {S cScale : Nat} (hS : 0 < S) (hcS : 0 < cScale)
    (cs : List Int) {vI : Ivl} {v : ℝ} (hv : vI.Mem S v) :
    (ivlEvalEvenCheb S cs cScale vI).Mem S (evalEvenChebR cs cScale v) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 : (⟨S, S⟩ : Ivl).Mem S (1 : ℝ) := by simp [Ivl.Mem, div_self hSR.ne']
  have h0 : (⟨0, 0⟩ : Ivl).Mem S (0 : ℝ) := by simp [Ivl.Mem]
  have hgo : ∀ (l : List Int) (j : Nat) (t0I t1I accI : Ivl) (acc : ℝ),
      t0I.Mem S ((Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v) →
      t1I.Mem S ((Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval v) →
      accI.Mem S acc →
      (ivlEvalEvenCheb.go S cScale vI l t0I t1I accI).Mem S
        (acc + ((List.range l.length).map fun k =>
          ((l.getD k 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * (j + k) : ℕ) : ℤ)).eval v).sum) := by
    intro l; induction l with
    | nil => intro j _ _ _ _ _ _ ha; simpa [ivlEvalEvenCheb.go] using ha
    | cons c rest ih =>
      intro j t0I t1I accI acc ht0 ht1 ha
      simp only [ivlEvalEvenCheb.go, List.length_cons]
      have hcI := Ivl.mem_ofRat hS hcS c
      have hacc' := Ivl.mem_add ha (Ivl.mem_mul hS hcI ht0)
      have ht2 : (((Ivl.mul S vI t1I).mulInt 2).sub t0I).Mem S ((Polynomial.Chebyshev.T ℝ ((2 * (j + 1) : ℕ) : ℤ)).eval v) := by
        have hrec := congrArg (Polynomial.eval v) (Polynomial.Chebyshev.T_add_two ℝ (2 * j : ℤ))
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hrec
        have h := Ivl.mem_sub (Ivl.mem_mulInt (Ivl.mem_mul hS hv ht1) 2) ht0
        convert h using 1; rw [show ((2 * (j + 1) : ℕ) : ℤ) = (2 * j : ℤ) + 2 by omega, hrec]; push_cast; ring
      have ht3 : (((Ivl.mul S vI (((Ivl.mul S vI t1I).mulInt 2).sub t0I)).mulInt 2).sub t1I).Mem S
          ((Polynomial.Chebyshev.T ℝ ((2 * (j + 1) + 1 : ℕ) : ℤ)).eval v) := by
        have hrec := congrArg (Polynomial.eval v) (Polynomial.Chebyshev.T_add_two ℝ (2 * j + 1 : ℤ))
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hrec
        have h := Ivl.mem_sub (Ivl.mem_mulInt (Ivl.mem_mul hS hv ht2) 2) ht1
        convert h using 1; rw [show ((2 * (j + 1) + 1 : ℕ) : ℤ) = (2 * j + 1 : ℤ) + 2 by omega, hrec]; push_cast; ring
      have hres := ih (j + 1) _ _ _ _ ht2 ht3 hacc'
      have hsum_eq : (acc + ((c : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v) +
          ((List.range rest.length).map fun k => ((rest.getD k 0 : ℝ) / (cScale : ℝ)) *
            (Polynomial.Chebyshev.T ℝ ((2 * (j + 1 + k) : ℕ) : ℤ)).eval v).sum =
          acc + ((List.range (rest.length + 1)).map fun k => (((c :: rest).getD k 0 : ℝ) / (cScale : ℝ)) *
            (Polynomial.Chebyshev.T ℝ ((2 * (j + k) : ℕ) : ℤ)).eval v).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]; simp only [List.getD_cons_zero, add_zero, Function.comp_def, List.getD_cons_succ, add_assoc]
        congr 2; congr 1
        refine List.map_congr_left fun k _ => ?_
        rw [show 2 * (j + (1 + k)) = 2 * (j + k.succ) by omega]
      rwa [hsum_eq] at hres
  have hres := hgo cs 0 ⟨S, S⟩ vI ⟨0, 0⟩ 0 (by simpa [Polynomial.Chebyshev.T_zero] using h1)
    (by simpa [Polynomial.Chebyshev.T_one] using hv) (by simpa using h0)
  simpa [ivlEvalEvenCheb, evalEvenChebR] using hres

/-! ## 3b. Soundness of `jsTbl22`, `ivlEvalChebInt`, `chebDerivX2`, and `ivlEvenAntideriv` -/

lemma jsTbl22_sound : ∀ j < 41,
    (jsTbl22Ivls.getD j ⟨0, 0⟩).Mem S22
      (∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2)) := by
  have hS : 0 < S22 := by decide
  have hSR : (0 : ℝ) < (S22 : ℝ) := by exact_mod_cast hS
  have hlen : jsTbl22.length = 41 := by decide
  have hv := jsTbl22_verified
  unfold checkJsTbl at hv
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hlen] at hv
  intro j hj
  have hmem := ivlJsMoment_sound hS j (R := 26) (by decide)
  have ⟨hlo, hhi⟩ := hv j hj
  have heq : jsTbl22Ivls.getD j ⟨0, 0⟩ = ⟨(jsTbl22.getD j (0, 0)).1, (jsTbl22.getD j (0, 0)).2⟩ := by
    unfold jsTbl22Ivls
    have hlt : j < jsTbl22.length := by omega
    simp [List.getD_eq_getElem?_getD, hlt]
  rw [heq]
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hlo) hSR.le).trans hmem.1,
    hmem.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) hSR.le)⟩

lemma ivlEvalChebInt_sound {S cScale : Nat} (hS : 0 < S) (hcS : 0 < cScale)
    (cs : List Int) {vI : Ivl} {v : ℝ} (hv : vI.Mem S v) :
    (ivlEvalChebInt S cs cScale vI).Mem S (evalChebIntR cs cScale v) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 : (⟨S, S⟩ : Ivl).Mem S (1 : ℝ) := by simp [Ivl.Mem, div_self hSR.ne']
  have h0 : (⟨0, 0⟩ : Ivl).Mem S (0 : ℝ) := by simp [Ivl.Mem]
  have hgo : ∀ (l : List Int) (k : Nat) (t0I t1I accI : Ivl) (acc : ℝ),
      t0I.Mem S ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v) →
      t1I.Mem S ((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v) →
      accI.Mem S acc →
      (ivlEvalChebInt.go S cScale vI l t0I t1I accI).Mem S
        (acc + ((List.range l.length).map fun i =>
          ((l.getD i 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((k + i : ℕ) : ℤ)).eval v).sum) := by
    intro l; induction l with
    | nil => intro k _ _ _ _ _ _ ha; simpa [ivlEvalChebInt.go] using ha
    | cons c rest ih =>
      intro k t0I t1I accI acc ht0 ht1 ha
      simp only [ivlEvalChebInt.go, List.length_cons]
      have hacc' := Ivl.mem_add ha (Ivl.mem_mul hS (Ivl.mem_ofRat hS hcS c) ht0)
      have ht2 : (((Ivl.mul S vI t1I).mulInt 2).sub t0I).Mem S
          ((Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ)).eval v) := by
        have hrec := congrArg (Polynomial.eval v) (Polynomial.Chebyshev.T_add_two ℝ (k : ℤ))
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hrec
        have h := Ivl.mem_sub (Ivl.mem_mulInt (Ivl.mem_mul hS hv ht1) 2) ht0
        convert h using 1
        rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, hrec]
        push_cast; ring
      have hres := ih (k + 1) t1I _ _ _ ht1 (by convert ht2 using 2) hacc'
      have hsum_eq : (acc + ((c : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v) +
          ((List.range rest.length).map fun i => ((rest.getD i 0 : ℝ) / (cScale : ℝ)) *
            (Polynomial.Chebyshev.T ℝ ((k + 1 + i : ℕ) : ℤ)).eval v).sum =
          acc + ((List.range (rest.length + 1)).map fun i => (((c :: rest).getD i 0 : ℝ) / (cScale : ℝ)) *
            (Polynomial.Chebyshev.T ℝ ((k + i : ℕ) : ℤ)).eval v).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [List.getD_cons_zero, add_zero, Function.comp_def, List.getD_cons_succ, add_assoc]
        congr 2; congr 1
        refine List.map_congr_left fun i _ => ?_
        rw [show k + (1 + i) = k + i.succ by omega]
      rwa [hsum_eq] at hres
  have hres := hgo cs 0 ⟨S, S⟩ vI ⟨0, 0⟩ 0
    (by simpa [Polynomial.Chebyshev.T_zero] using h1)
    (by simpa [Polynomial.Chebyshev.T_one] using hv) (by simpa using h0)
  simpa [ivlEvalChebInt, evalChebIntR] using hres

lemma evalChebIntR_evenToFullInt (cs : List Int) (cScale : Nat) (v : ℝ) :
    evalChebIntR (evenToFullInt cs) cScale v = evalEvenChebR cs cScale v := by
  have hsum : ∀ (l : List Int) (k : ℕ),
      ((List.range (evenToFullInt l).length).map fun i =>
        (((evenToFullInt l).getD i 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((k + i : ℕ) : ℤ)).eval v).sum =
      ((List.range l.length).map fun j =>
        ((l.getD j 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((k + 2 * j : ℕ) : ℤ)).eval v).sum := by
    intro l; induction l with
    | nil => intro k; simp [evenToFullInt]
    | cons c rest ih =>
      intro k; cases rest with
      | nil => simp [evenToFullInt]
      | cons c2 rest2 =>
        simp only [evenToFullInt, List.length_cons]
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
          List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [List.getD_cons_zero, Int.cast_zero, zero_div, zero_mul, add_zero,
          Function.comp_def, List.getD_cons_succ]
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [List.getD_cons_zero, Int.cast_zero, zero_div, zero_mul, zero_add,
          Function.comp_def, List.getD_cons_succ]
        have hih := ih (k + 2)
        simp only [List.length_cons] at hih
        have htail_eq : ((List.range (rest2.length + 1)).map fun j =>
              ↑((c2 :: rest2).getD j 0) / ↑cScale * Polynomial.eval v (Polynomial.Chebyshev.T ℝ ↑(k + 2 + 2 * j))).sum =
            ((List.range (rest2.length + 1)).map fun j =>
              ↑((c2 :: rest2).getD j 0) / ↑cScale * Polynomial.eval v (Polynomial.Chebyshev.T ℝ ↑(k + 2 * j.succ))).sum :=
          congrArg List.sum (List.map_congr_left fun j _ => by rw [show k + 2 + 2 * j = k + 2 * j.succ by omega])
        have hstep := List.map_congr_left (l := List.range (evenToFullInt (c2 :: rest2)).length)
          (f := fun x => ↑((evenToFullInt (c2 :: rest2)).getD x 0) / ↑cScale * Polynomial.eval v (Polynomial.Chebyshev.T ℝ ↑(k + x.succ.succ)))
          (g := fun i => ↑((evenToFullInt (c2 :: rest2)).getD i 0) / ↑cScale * Polynomial.eval v (Polynomial.Chebyshev.T ℝ ↑(k + 2 + i)))
          fun i _ => by rw [show k + i.succ.succ = k + 2 + i by omega]
        rw [hstep, hih, htail_eq, mul_zero, add_zero]
  simpa [evalChebIntR, evalEvenChebR] using hsum cs 0

lemma chebDerivAuxRev_spec (rev acc : List Int) (k : ℕ) (a1 a2 : Int)
    (hrev : rev.length = k + 1 ∨ rev = [])
    (ha1 : a1 = acc.getD 0 0) (ha2 : a2 = acc.getD 1 0) :
    let res := chebDerivAuxRev rev k a1 a2 acc
    res.length = rev.length + acc.length ∧
    (∀ j ≥ rev.length, res.getD j 0 = acc.getD (j - rev.length) 0) ∧
    (∀ j < rev.length, res.getD j 0 =
      2 * ((j + 1 : Nat) : Int) * rev.getD (rev.length - 1 - j) 0 + res.getD (j + 2) 0) := by
  induction rev generalizing acc k a1 a2 with
  | nil => simp [chebDerivAuxRev]
  | cons c rest ih =>
    have hlen_c : (c :: rest).length = k + 1 := by
      rcases hrev with h | h; exact h; cases h
    have hrest_h : rest.length = (k - 1) + 1 ∨ rest = [] := by
      cases rest with
      | nil => right; rfl
      | cons r rs => left; simp only [List.length_cons] at hlen_c ⊢; omega
    set ak : Int := 2 * ((k + 1 : Nat) : Int) * c + a2
    have hih := ih (ak :: acc) (k - 1) ak a1 hrest_h rfl (by simpa using ha1)
    dsimp only [chebDerivAuxRev]
    have hres_len : (chebDerivAuxRev rest (k - 1) ak a1 (ak :: acc)).length = rest.length + (ak :: acc).length := hih.1
    refine ⟨by change _ = (c :: rest).length + acc.length; rw [show (2 * ((k + 1 : Nat) : Int) * c + a2) = ak from rfl, hres_len]; simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro j hj
      have hj' : j ≥ rest.length := by simp at hj; omega
      rw [hih.2.1 j hj']
      have hsub : j - rest.length = (j - (c :: rest).length) + 1 := by simp at hj ⊢; omega
      rw [hsub]; simp
    · intro j hj
      by_cases hlast : j = rest.length
      · subst hlast
        have h1 : (chebDerivAuxRev rest (k - 1) ak a1 (ak :: acc)).getD rest.length 0 = ak := by
          rw [hih.2.1 rest.length le_rfl]; simp
        have h2 : (chebDerivAuxRev rest (k - 1) ak a1 (ak :: acc)).getD (rest.length + 2) 0 = a2 := by
          rw [hih.2.1 (rest.length + 2) (by omega)]
          rw [show rest.length + 2 - rest.length = 2 by omega]; simp [ha2]
        rw [h1, h2]
        have hidx : (c :: rest).length - 1 - rest.length = 0 := by simp
        have hkl : rest.length + 1 = k + 1 := by simp at hlen_c; omega
        rw [hidx, hkl]; simp [ak]
      · have hjlt : j < rest.length := by simp only [List.length_cons] at hj; omega
        rw [hih.2.2 j hjlt]
        have hidx : (c :: rest).length - 1 - j = (rest.length - 1 - j) + 1 := by simp only [List.length_cons]; omega
        rw [hidx]; simp only [List.getD_cons_succ]; rfl

private lemma list_range_sum_eq_finset_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

lemma hasDerivAt_evalChebIntR_chebDerivX2 (cs : List Int) (cScale : Nat) (v : ℝ) :
    HasDerivAt (evalChebIntR cs cScale) (evalChebIntR (chebDerivX2 cs) (2 * cScale) v) v := by
  have hd_raw : HasDerivAt (evalChebIntR cs cScale)
      (∑ k ∈ Finset.range cs.length,
        ((cs.getD k 0 : ℝ) / (cScale : ℝ)) * (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (k : ℤ))).eval v) v := by
    have heq : evalChebIntR cs cScale = fun w =>
        ∑ k ∈ Finset.range cs.length,
          ((cs.getD k 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval w := by
      ext w; exact list_range_sum_eq_finset_sum cs.length _
    rw [heq]
    exact HasDerivAt.fun_sum fun k _ => ((Polynomial.Chebyshev.T ℝ (k : ℤ)).hasDerivAt v).const_mul _
  refine hd_raw.congr_deriv ?_
  by_cases hc : cScale = 0
  · subst hc; simp [evalChebIntR]
  cases cs with
  | nil => simp [chebDerivX2, evalChebIntR]
  | cons c0 tail =>
    cases tail with
    | nil => simp [chebDerivX2, chebDerivAuxRev, evalChebIntR, Polynomial.Chebyshev.T_zero, Polynomial.derivative_one]
    | cons c1 tail' =>
      set t := c1 :: tail'
      have htlen : 1 ≤ t.length := by simp [t]
      have hspec := chebDerivAuxRev_spec t.reverse [] (t.length - 1) 0 0
        (Or.inl (by simp; omega)) rfl rfl
      set aL := chebDerivAuxRev t.reverse (t.length - 1) 0 0 []
      have haL_len : aL.length = t.length := by simpa [aL] using hspec.1
      have haL_rec : ∀ k : ℕ, k < t.length →
          aL.getD k 0 = 2 * ((k + 1 : ℕ) : Int) * t.getD k 0 + aL.getD (k + 2) 0 := fun k hk => by
        have h := hspec.2.2 k (by simpa using hk)
        have hrev_idx : t.reverse.getD (t.reverse.length - 1 - k) 0 = t.getD k 0 := by
          rw [List.length_reverse, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_reverse (by omega)]
          rw [show t.length - 1 - (t.length - 1 - k) = k by omega]
        rw [hrev_idx] at h; exact h
      have haL_ge : ∀ k : ℕ, t.length ≤ k → aL.getD k 0 = 0 := fun k hk => by
        have h := hspec.2.1 k (by simpa using hk)
        simpa [aL] using h
      let dT : ℕ → ℝ := fun k => (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ))).eval v / ((k + 1 : ℕ) : ℝ)
      let aR : ℕ → ℝ := fun k => (aL.getD k 0 : ℝ)
      have htel : ∑ k ∈ Finset.range t.length, (aR k - aR (k + 2)) * dT k =
          aR 0 * (Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval v +
          ∑ k ∈ Finset.Ico 1 t.length, 2 * aR k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v := by
        have h0_eq : dT 0 = (Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval v := by
          simp [dT, Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_zero]
        have h1_eq : dT 1 = 2 * (Polynomial.Chebyshev.T ℝ (1 : ℤ)).eval v := by
          simp [dT, Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one,
            Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow]; ring
        have hge2 : ∀ k : ℕ, 2 ≤ k → dT k - dT (k - 2) = 2 * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v := fun k hk => by
          have hr := chebyshevT_deriv_recurrence (by omega : 1 ≤ k - 1) v
          rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hr
          dsimp [dT]
          rw [show ((k - 2 : ℕ) : ℤ) + 1 = ((k - 1 : ℕ) : ℤ) by omega,
              show ((k - 2 + 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) by congr 1; omega]
          exact hr
        have hsplit : ∑ k ∈ Finset.range t.length, (aR k - aR (k + 2)) * dT k =
            (∑ k ∈ Finset.range t.length, aR k * dT k) -
            (∑ k ∈ Finset.range t.length, aR (k + 2) * dT k) := by
          rw [← Finset.sum_sub_distrib]; congr 1; ext k; ring
        have hvan : ∀ k ≥ t.length, aR k = 0 := fun k hk => by
          dsimp [aR]; exact_mod_cast haL_ge k hk
        have hshift : ∑ k ∈ Finset.range t.length, aR (k + 2) * dT k =
            ∑ k ∈ Finset.Ico 2 t.length, aR k * dT (k - 2) := by
          have h1 : ∑ k ∈ Finset.range t.length, aR (k + 2) * dT k =
              ∑ k ∈ Finset.Ico 2 (t.length + 2), aR k * dT (k - 2) := by
            have hemb : Finset.Ico 2 (t.length + 2) = (Finset.range t.length).map (addRightEmbedding 2) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
              exact ⟨fun ⟨h1, h2⟩ => ⟨j - 2, by omega, by omega⟩, fun ⟨i, hi, heq⟩ => ⟨by omega, by omega⟩⟩
            rw [hemb, Finset.sum_map]; simp only [addRightEmbedding_apply, Nat.add_sub_cancel]
          rw [h1]
          by_cases h2 : 2 ≤ t.length
          · have hsub2 : Finset.Ico 2 (t.length + 2) = Finset.Ico 2 t.length ∪ {t.length, t.length + 1} := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
            rw [hsub2, Finset.sum_union (by simp only [Finset.disjoint_left, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega),
              Finset.sum_pair (by omega : t.length ≠ t.length + 1), hvan t.length le_rfl,
              hvan (t.length + 1) (by omega)]; simp
          · have hlt : t.length = 1 := by omega
            simp [hlt, hvan 2 (by omega), hvan 3 (by omega)]
        rw [hsplit, hshift]
        by_cases h1 : t.length = 1
        · simp [h1, h0_eq]
        · have hge2l : 2 ≤ t.length := by omega
          have hr : Finset.range t.length = insert 0 (insert 1 (Finset.Ico 2 t.length)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have hico1 : Finset.Ico 1 t.length = insert 1 (Finset.Ico 2 t.length) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico1, Finset.sum_insert (by simp), h0_eq, h1_eq]
          have hdiff : (∑ k ∈ Finset.Ico 2 t.length, aR k * dT k) -
              (∑ k ∈ Finset.Ico 2 t.length, aR k * dT (k - 2)) =
              ∑ k ∈ Finset.Ico 2 t.length, 2 * aR k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk => ?_
            have hgk := hge2 k (Finset.mem_Ico.mp hk).1
            rw [show aR k * dT k - aR k * dT (k - 2) = aR k * (dT k - dT (k - 2)) by ring, hgk]; ring
          calc aR 0 * (Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval v +
                  (aR 1 * (2 * (Polynomial.Chebyshev.T ℝ (1 : ℤ)).eval v) +
                    ∑ k ∈ Finset.Ico 2 t.length, aR k * dT k) -
                  ∑ k ∈ Finset.Ico 2 t.length, aR k * dT (k - 2)
              = aR 0 * (Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval v +
                  (2 * aR 1 * (Polynomial.Chebyshev.T ℝ (1 : ℤ)).eval v +
                    ((∑ k ∈ Finset.Ico 2 t.length, aR k * dT k) -
                      ∑ k ∈ Finset.Ico 2 t.length, aR k * dT (k - 2))) := by ring
            _ = _ := by rw [hdiff]; ring
      have hLHS : 2 * (cScale : ℝ) * ∑ k ∈ Finset.range (c0 :: t).length,
            (((c0 :: t).getD k 0 : ℝ) / (cScale : ℝ)) * (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (k : ℤ))).eval v =
          ∑ k ∈ Finset.range t.length, (aR k - aR (k + 2)) * dT k := by
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.derivative_one,
          Polynomial.eval_zero, mul_zero, add_zero, List.getD_cons_succ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hrec_k : aR k - aR (k + 2) = 2 * ((k + 1 : ℕ) : ℝ) * (t.getD k 0 : ℝ) := by
          have := haL_rec k (Finset.mem_range.mp hk)
          have hcast : (aL.getD k 0 : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) * (t.getD k 0 : ℝ) + (aL.getD (k + 2) 0 : ℝ) := by
            exact_mod_cast this
          dsimp [aR]; linarith
        rw [hrec_k]; dsimp [dT]
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hcR : (cScale : ℝ) ≠ 0 := by exact_mod_cast hc
        field_simp [hcR, hkpos]
      have hRHS : 2 * (cScale : ℝ) * evalChebIntR (chebDerivX2 (c0 :: t)) (2 * cScale) v =
          aR 0 * (Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval v +
          ∑ k ∈ Finset.Ico 1 t.length, 2 * aR k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v := by
        have haL_ne : aL ≠ [] := fun hnil => by rw [hnil] at haL_len; simp at haL_len
        obtain ⟨a0, arest, haLeq⟩ := List.exists_cons_of_ne_nil haL_ne
        have hmatch : chebDerivX2 (c0 :: t) = a0 :: arest.map (fun x => 2 * x) := by
          change (match aL with | [] => [] | a0 :: rest => a0 :: rest.map (fun x => 2 * x)) = _
          rw [haLeq]
        rw [hmatch]
        have hlen_a : arest.length + 1 = t.length := by rw [haLeq] at haL_len; simpa using haL_len
        rw [evalChebIntR, list_range_sum_eq_finset_sum, List.length_cons, List.length_map,
          Finset.sum_range_succ', mul_add]
        simp only [List.getD_cons_zero, add_zero, Nat.cast_zero]
        have hcR : (cScale : ℝ) ≠ 0 := by exact_mod_cast hc
        rw [show aR 0 = (a0 : ℝ) by simp [aR, haLeq]]
        have h0t : 2 * (cScale : ℝ) * ((a0 : ℝ) / ((2 * cScale : ℕ) : ℝ) * (Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval v) =
            (a0 : ℝ) * (Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval v := by push_cast; field_simp [hcR]
        rw [h0t, add_comm]; congr 1
        rw [Finset.mul_sum]
        have hIco : Finset.Ico 1 (arest.length + 1) = (Finset.range arest.length).map ⟨(· + 1), Nat.succ_injective⟩ := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨h1, h2⟩ => ⟨k - 1, by omega, by omega⟩, fun ⟨i, hi, heq⟩ => ⟨by omega, by omega⟩⟩
        rw [← hlen_a, hIco, Finset.sum_map]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < arest.length := Finset.mem_range.mp hk
        have hget : (((arest.map (fun x : Int => 2 * x)).getD k 0 : Int) : ℝ) = 2 * aR (k + 1) := by
          rw [List.getD_eq_getElem _ _ (by simp [hklt]), List.getElem_map]
          simp [aR, haLeq, List.getD_eq_getElem _ _ hklt, List.getElem?_eq_getElem hklt]
        simp only [Function.Embedding.coeFn_mk, List.getD_cons_succ, hget]
        push_cast; field_simp [hcR]
      have hcR : (cScale : ℝ) ≠ 0 := by exact_mod_cast hc
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hcR) (hLHS.trans (htel.trans hRHS.symm))

lemma ivlEvenAntideriv_sound {S cScale : Nat} (hS : 0 < S) (hcS : 0 < cScale)
    (cs : List Int) {vI : Ivl} {v : ℝ} (hv : vI.Mem S v) :
    (ivlEvenAntideriv S cs cScale vI).Mem S (evenAntiderivR cs cScale v) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 : (⟨S, S⟩ : Ivl).Mem S (1 : ℝ) := by simp [Ivl.Mem, div_self hSR.ne']
  cases cs with
  | nil => simp [ivlEvenAntideriv, evenAntiderivR, Ivl.Mem]
  | cons c0 rest =>
    have hacc0 : (Ivl.mul S (Ivl.ofRat S c0 cScale) vI).Mem S (((c0 : ℝ) / (cScale : ℝ)) * v) :=
      Ivl.mem_mul hS (Ivl.mem_ofRat hS hcS c0) hv
    have ht2 : (((Ivl.sq S vI).mulInt 2).sub ⟨S, S⟩).Mem S ((Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval v) := by
      have h := Ivl.mem_sub (Ivl.mem_mulInt (Ivl.mem_sq hS hv) 2) h1
      convert h using 1; simp [Polynomial.Chebyshev.T_two]
    have hgo : ∀ (l : List Int) (j : Nat) (tPrev tCur accI : Ivl) (acc : ℝ),
        1 ≤ j →
        tPrev.Mem S ((Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval v) →
        tCur.Mem S ((Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v) →
        accI.Mem S acc →
        (ivlEvenAntideriv.go S cScale vI l j tPrev tCur accI).Mem S
          (acc + ((List.range l.length).map fun k =>
            ((l.getD k 0 : ℝ) / (cScale : ℝ)) *
              ((Polynomial.Chebyshev.T ℝ ((2 * (j + k) + 1 : ℕ) : ℤ)).eval v / (2 * (2 * ((j + k : ℕ) : ℝ) + 1)) -
               (Polynomial.Chebyshev.T ℝ ((2 * (j + k) - 1 : ℕ) : ℤ)).eval v / (2 * (2 * ((j + k : ℕ) : ℝ) - 1)))).sum) := by
      intro l; induction l with
      | nil => intro j _ _ _ _ _ _ _ ha; simpa [ivlEvenAntideriv.go] using ha
      | cons c rs ih =>
        intro j tPrev tCur accI acc hj htp htc ha
        have hjne : j ≠ 0 := by omega
        simp only [ivlEvenAntideriv.go, hjne, ite_false, List.length_cons]
        have htn : (((Ivl.mul S vI tCur).mulInt 2).sub tPrev).Mem S
            ((Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval v) := by
          have hrec := congrArg (Polynomial.eval v) (Polynomial.Chebyshev.T_add_two ℝ ((2 * j - 1 : ℕ) : ℤ))
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hrec
          have h := Ivl.mem_sub (Ivl.mem_mulInt (Ivl.mem_mul hS hv htc) 2) htp
          have hidx1 : ((2 * j + 1 : ℕ) : ℤ) = ((2 * j - 1 : ℕ) : ℤ) + 2 := by omega
          have hidx2 : ((2 * j - 1 : ℕ) : ℤ) + 1 = ((2 * j : ℕ) : ℤ) := by omega
          have heq : (Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval v =
              2 * (v * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v) - (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval v := by
            rw [hidx1, hrec, hidx2]; ring
          push_cast at h; exact heq ▸ h
        have htn2 : (((Ivl.mul S vI (((Ivl.mul S vI tCur).mulInt 2).sub tPrev)).mulInt 2).sub tCur).Mem S
            ((Polynomial.Chebyshev.T ℝ ((2 * (j + 1) : ℕ) : ℤ)).eval v) := by
          have hrec := congrArg (Polynomial.eval v) (Polynomial.Chebyshev.T_add_two ℝ ((2 * j : ℕ) : ℤ))
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hrec
          have h := Ivl.mem_sub (Ivl.mem_mulInt (Ivl.mem_mul hS hv htn) 2) htc
          have hidx1 : ((2 * (j + 1) : ℕ) : ℤ) = ((2 * j : ℕ) : ℤ) + 2 := by omega
          have hidx2 : ((2 * j : ℕ) : ℤ) + 1 = ((2 * j + 1 : ℕ) : ℤ) := by omega
          have heq : (Polynomial.Chebyshev.T ℝ ((2 * (j + 1) : ℕ) : ℤ)).eval v =
              2 * (v * (Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval v) - (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v := by
            rw [hidx1, hrec, hidx2]; ring
          push_cast at h; exact heq ▸ h
        have hd1 := Ivl.mem_divNat hS (by omega : 0 < 2 * (2 * j + 1)) htn
        have hd2 := Ivl.mem_divNat hS (by omega : 0 < 2 * (2 * j - 1)) htp
        have hterm := Ivl.mem_mul hS (Ivl.mem_ofRat hS hcS c) (Ivl.mem_sub hd1 hd2)
        have hterm_eq : ((c : ℝ) / (cScale : ℝ)) *
            ((Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval v / ((2 * (2 * j + 1) : ℕ) : ℝ) -
             (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval v / ((2 * (2 * j - 1) : ℕ) : ℝ)) =
            ((c : ℝ) / (cScale : ℝ)) *
            ((Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval v / (2 * (2 * (j : ℝ) + 1)) -
             (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval v / (2 * (2 * (j : ℝ) - 1))) := by
          congr 1; congr 1
          · congr 1; push_cast; ring
          · congr 1; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring
        have hterm' := hterm_eq ▸ hterm
        have hres := ih (j + 1) _ _ _ _ (by omega)
          (by simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using htn) htn2 (Ivl.mem_add ha hterm')
        convert hres using 1
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [List.getD_cons_zero, add_zero, Function.comp_def, List.getD_cons_succ, add_assoc]
        congr 2; congr 1
        refine List.map_congr_left fun k _ => ?_
        simp only [Nat.succ_eq_add_one, add_comm 1 k]
    have hres := hgo rest 1 vI _ _ _ le_rfl (by simpa [Polynomial.Chebyshev.T_one] using hv) ht2 hacc0
    change (ivlEvenAntideriv.go S cScale vI rest 1 vI _ _).Mem S (evenAntiderivR (c0 :: rest) cScale v)
    convert hres using 1
    unfold evenAntiderivR
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, ite_true, Function.comp_def, List.getD_cons_succ, Nat.succ_ne_zero, ite_false]
    congr 1; congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Nat.succ_eq_add_one, add_comm 1 k]

lemma hasDerivAt_evenAntiderivR (cs : List Int) (cScale : Nat) (v : ℝ) :
    HasDerivAt (evenAntiderivR cs cScale) (evalEvenChebR cs cScale v) v := by
  have heq : evenAntiderivR cs cScale = fun w =>
      ∑ j ∈ Finset.range cs.length,
        ((cs.getD j 0 : ℝ) / (cScale : ℝ)) *
          (if j = 0 then w
           else (Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval w / (2 * (2 * (j : ℝ) + 1)) -
                (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval w / (2 * (2 * (j : ℝ) - 1))) := by
    ext w; exact list_range_sum_eq_finset_sum cs.length _
  rw [heq]
  have hterm : ∀ j : ℕ, HasDerivAt (fun w : ℝ =>
      ((cs.getD j 0 : ℝ) / (cScale : ℝ)) *
        (if j = 0 then w
         else (Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval w / (2 * (2 * (j : ℝ) + 1)) -
              (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval w / (2 * (2 * (j : ℝ) - 1))))
      (((cs.getD j 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v) v := fun j => by
    by_cases hj : j = 0
    · subst hj; simpa [Polynomial.Chebyshev.T_zero] using (hasDerivAt_id v).const_mul _
    · simp only [hj, ite_false]
      have hd1 := ((Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).hasDerivAt v).div_const (2 * (2 * (j : ℝ) + 1))
      have hd2 := ((Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).hasDerivAt v).div_const (2 * (2 * (j : ℝ) - 1))
      refine ((hd1.sub hd2).const_mul _).congr_deriv ?_
      have hrec := chebyshevT_deriv_recurrence (by omega : 1 ≤ 2 * j - 1) v
      have h1 : (2 * j - 1 : ℕ) + 2 = 2 * j + 1 := by omega
      have h2 : (2 * j - 1 : ℕ) + 1 = 2 * j := by omega
      have hc1 : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring
      have hc2 : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
      rw [h1, h2, hc1, hc2] at hrec
      congr 1
      calc (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ))).eval v / (2 * (2 * (j : ℝ) + 1)) -
            (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ))).eval v / (2 * (2 * (j : ℝ) - 1))
          = ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ))).eval v / (2 * (j : ℝ) + 1) -
             (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ))).eval v / (2 * (j : ℝ) - 1)) / 2 := by
               have h1' : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
               have h2' : 2 * (j : ℝ) - 1 ≠ 0 := by
                 have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
                 linarith
               field_simp [h1', h2']
        _ = (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v := by rw [hrec]; ring
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range cs.length) => hterm j
  have hsum_eq : (fun y : ℝ => ∑ j ∈ Finset.range cs.length,
      ((cs.getD j 0 : ℝ) / (cScale : ℝ)) *
        (if j = 0 then y
         else (Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval y / (2 * (2 * (j : ℝ) + 1)) -
              (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval y / (2 * (2 * (j : ℝ) - 1)))) =
      evenAntiderivR cs cScale := funext fun w => (list_range_sum_eq_finset_sum cs.length _).symm
  exact (hsum_eq ▸ hsum).congr_deriv (list_range_sum_eq_finset_sum cs.length _).symm


/-! ## 3c. Wrapping-Free Binary-Doubling Chebyshev Evaluation (`chebPairFuel`) -/

/-- Structural-recursion binary-doubling Chebyshev evaluator returning `(T_n(v), T_{n+1}(v))`
in `O(log n)` steps with zero `WellFounded.fix` overhead (fast inside pure-kernel `decide`). -/
def chebPairFuel (S : Nat) (v : Ivl) : Nat → Nat → Ivl × Ivl
  | 0, _ => (⟨S, S⟩, v)
  | fuel + 1, n =>
    if n == 0 then (⟨S, S⟩, v)
    else
      let p := chebPairFuel S v fuel (n / 2)
      let t2 := ((Ivl.sq S p.1).mulInt 2).sub ⟨S, S⟩
      let tu := ((Ivl.mul S p.1 p.2).mulInt 2).sub v
      if n % 2 == 0 then (t2, tu)
      else (tu, ((Ivl.sq S p.2).mulInt 2).sub ⟨S, S⟩)

def chebPair (S : Nat) (v : Ivl) (n : Nat) : Ivl × Ivl :=
  chebPairFuel S v 7 n

lemma chebPairFuel_sound {S : Nat} (hS : 0 < S) {vI : Ivl} {v : ℝ} (hv : vI.Mem S v) :
    ∀ fuel n : Nat, n < 2 ^ fuel →
      (chebPairFuel S vI fuel n).1.Mem S ((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval v) ∧
      (chebPairFuel S vI fuel n).2.Mem S ((Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval v) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 : (⟨S, S⟩ : Ivl).Mem S (1 : ℝ) := by simp [Ivl.Mem, div_self hSR.ne']
  have hT2 : ∀ m : ℕ, ((Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval v) =
      2 * ((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v) ^ 2 - 1 := fun m => by
    have h := congrArg (Polynomial.eval v) (Polynomial.Chebyshev.T_mul_T (R := ℝ) (m : ℤ) (m : ℤ))
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add, sub_self,
      Polynomial.Chebyshev.T_zero, Polynomial.eval_one] at h
    rw [show ((2 * m : ℕ) : ℤ) = (m : ℤ) + (m : ℤ) by omega]
    linarith [sq ((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v)]
  have hT21 : ∀ m : ℕ, ((Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval v) =
      2 * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval v * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval v - v := fun m => by
    have h := congrArg (Polynomial.eval v) (Polynomial.Chebyshev.T_mul_T (R := ℝ) (m : ℤ) ((m + 1 : ℕ) : ℤ))
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add] at h
    have hneg : (m : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 := by omega
    rw [hneg, Polynomial.Chebyshev.T_neg_one, Polynomial.eval_X] at h
    rw [show ((2 * m + 1 : ℕ) : ℤ) = (m : ℤ) + ((m + 1 : ℕ) : ℤ) by omega]; linarith
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    simpa [chebPairFuel, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one] using ⟨h1, hv⟩
  | succ fuel ih =>
    intro n hn
    unfold chebPairFuel
    by_cases h0 : n = 0
    · subst h0
      simpa [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one] using ⟨h1, hv⟩
    · simp only [show (n == 0) = false by simp [h0], Bool.false_eq_true, ite_false]
      have hdiv : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      obtain ⟨ht, hu⟩ := ih (n / 2) hdiv
      have ht2 : (((Ivl.sq S (chebPairFuel S vI fuel (n / 2)).1).mulInt 2).sub ⟨S, S⟩).Mem S
          ((Polynomial.Chebyshev.T ℝ ((2 * (n / 2) : ℕ) : ℤ)).eval v) := by
        rw [hT2]; exact Ivl.mem_sub (Ivl.mem_mulInt (Ivl.mem_sq hS ht) 2) h1
      have htu : (((Ivl.mul S (chebPairFuel S vI fuel (n / 2)).1 (chebPairFuel S vI fuel (n / 2)).2).mulInt 2).sub vI).Mem S
          ((Polynomial.Chebyshev.T ℝ ((2 * (n / 2) + 1 : ℕ) : ℤ)).eval v) := by
        rw [hT21]; simpa [mul_assoc] using Ivl.mem_sub (Ivl.mem_mulInt (Ivl.mem_mul hS ht hu) 2) hv
      by_cases hev : n % 2 = 0
      · simp only [show (n % 2 == 0) = true by simp [hev], ite_true]
        refine ⟨?_, ?_⟩
        · simpa [show 2 * (n / 2) = n by omega] using ht2
        · simpa [show 2 * (n / 2) + 1 = n + 1 by omega] using htu
      · simp only [show (n % 2 == 0) = false by simp [hev], Bool.false_eq_true, ite_false]
        have hu2 : (((Ivl.sq S (chebPairFuel S vI fuel (n / 2)).2).mulInt 2).sub ⟨S, S⟩).Mem S
            ((Polynomial.Chebyshev.T ℝ ((2 * (n / 2 + 1) : ℕ) : ℤ)).eval v) := by
          rw [hT2]; exact Ivl.mem_sub (Ivl.mem_mulInt (Ivl.mem_sq hS hu) 2) h1
        refine ⟨?_, ?_⟩
        · simpa [show 2 * (n / 2) + 1 = n by omega] using htu
        · simpa [show 2 * (n / 2 + 1) = n + 1 by omega] using hu2

lemma chebPair_sound {S : Nat} (hS : 0 < S) {vI : Ivl} {v : ℝ} (hv : vI.Mem S v) {n : Nat} (hn : n < 128) :
    (chebPair S vI n).1.Mem S ((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval v) :=
  (chebPairFuel_sound hS hv 7 n (by omega)).1

/-- Wrapping-free evaluation of `∑ c_j T_{step * j}(v)` using `chebPair`. -/
def ivlEvalChebStep (S : Nat) (cs : List Int) (cScale step : Nat) (v : Ivl) : Ivl :=
  let rec go : List Int → Nat → Ivl → Ivl
    | [], _, acc => acc
    | c :: rest, j, acc =>
      let acc' := if c == 0 then acc
        else acc.add (Ivl.mul S (Ivl.ofRat S c cScale) (chebPair S v (step * j)).1)
      go rest (j + 1) acc'
  go cs 0 ⟨0, 0⟩

lemma ivlEvalChebStep_sound_even {S cScale : Nat} (hS : 0 < S) (hcS : 0 < cScale)
    (cs : List Int) (hlen : 2 * cs.length ≤ 128) {vI : Ivl} {v : ℝ} (hv : vI.Mem S v) :
    (ivlEvalChebStep S cs cScale 2 vI).Mem S (evalEvenChebR cs cScale v) := by
  have hgo : ∀ (l : List Int) (j : Nat) (accI : Ivl) (acc : ℝ),
      2 * (j + l.length) ≤ 128 → accI.Mem S acc →
      (ivlEvalChebStep.go S cScale 2 vI l j accI).Mem S
        (acc + ((List.range l.length).map fun k =>
          ((l.getD k 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * (j + k) : ℕ) : ℤ)).eval v).sum) := by
    intro l; induction l with
    | nil => intro j _ _ _ ha; simpa [ivlEvalChebStep.go] using ha
    | cons c rest ih =>
      intro j accI acc hbound ha
      simp only [ivlEvalChebStep.go, List.length_cons] at hbound ⊢
      have ht := chebPair_sound hS hv (n := 2 * j) (by omega)
      have hacc' : (if c == 0 then accI else accI.add (Ivl.mul S (Ivl.ofRat S c cScale) (chebPair S vI (2 * j)).1)).Mem S
          (acc + ((c : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v) := by
        by_cases hc : c = 0
        · subst hc; simpa using ha
        · simp only [show (c == 0) = false by simp [hc], Bool.false_eq_true, ite_false]
          exact Ivl.mem_add ha (Ivl.mem_mul hS (Ivl.mem_ofRat hS hcS c) ht)
      have hres := ih (j + 1) _ _ (by omega) hacc'
      convert hres using 1
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [List.getD_cons_zero, add_zero, Function.comp_def, List.getD_cons_succ, add_assoc]
      congr 2; congr 1
      refine List.map_congr_left fun k _ => ?_
      rw [show j + k.succ = j + (1 + k) by omega]
  have h := hgo cs 0 ⟨0, 0⟩ 0 (by omega) (by simp [Ivl.Mem])
  simpa [ivlEvalChebStep, evalEvenChebR] using h

lemma ivlEvalChebStep_sound_full {S cScale : Nat} (hS : 0 < S) (hcS : 0 < cScale)
    (cs : List Int) (hlen : cs.length ≤ 128) {vI : Ivl} {v : ℝ} (hv : vI.Mem S v) :
    (ivlEvalChebStep S cs cScale 1 vI).Mem S (evalChebIntR cs cScale v) := by
  have hgo : ∀ (l : List Int) (j : Nat) (accI : Ivl) (acc : ℝ),
      j + l.length ≤ 128 → accI.Mem S acc →
      (ivlEvalChebStep.go S cScale 1 vI l j accI).Mem S
        (acc + ((List.range l.length).map fun k =>
          ((l.getD k 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((j + k : ℕ) : ℤ)).eval v).sum) := by
    intro l; induction l with
    | nil => intro j _ _ _ ha; simpa [ivlEvalChebStep.go] using ha
    | cons c rest ih =>
      intro j accI acc hbound ha
      simp only [ivlEvalChebStep.go, List.length_cons] at hbound ⊢
      have ht := chebPair_sound hS hv (n := 1 * j) (by omega)
      have hacc' : (if c == 0 then accI else accI.add (Ivl.mul S (Ivl.ofRat S c cScale) (chebPair S vI (1 * j)).1)).Mem S
          (acc + ((c : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((j : ℕ) : ℤ)).eval v) := by
        by_cases hc : c = 0
        · subst hc; simpa using ha
        · simp only [show (c == 0) = false by simp [hc], Bool.false_eq_true, ite_false]
          exact Ivl.mem_add ha (Ivl.mem_mul hS (Ivl.mem_ofRat hS hcS c) (by simpa [one_mul] using ht))
      have hres := ih (j + 1) _ _ (by omega) hacc'
      convert hres using 1
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [List.getD_cons_zero, add_zero, Function.comp_def, List.getD_cons_succ, add_assoc]
      congr 2; congr 1
      refine List.map_congr_left fun k _ => ?_
      rw [show j + k.succ = j + (1 + k) by omega]
  have h := hgo cs 0 ⟨0, 0⟩ 0 (by omega) (by simp [Ivl.Mem])
  simpa [ivlEvalChebStep, evalChebIntR] using h

/-- Wrapping-free exact antiderivative evaluation for `evalEvenChebR`. -/
def ivlEvenAntiderivFast (S : Nat) (cs : List Int) (cScale : Nat) (v : Ivl) : Ivl :=
  let rec go : List Int → Nat → Ivl → Ivl
    | [], _, acc => acc
    | c :: rest, j, acc =>
      let acc' :=
        if c == 0 then acc
        else if j == 0 then acc.add (Ivl.mul S (Ivl.ofRat S c cScale) v)
        else
          let tp := (chebPair S v (2 * j - 1)).1
          let tn := (chebPair S v (2 * j + 1)).1
          let term := (tn.divNat (2 * (2 * j + 1))).sub (tp.divNat (2 * (2 * j - 1)))
          acc.add (Ivl.mul S (Ivl.ofRat S c cScale) term)
      go rest (j + 1) acc'
  go cs 0 ⟨0, 0⟩

lemma ivlEvenAntiderivFast_sound {S cScale : Nat} (hS : 0 < S) (hcS : 0 < cScale)
    (cs : List Int) (hlen : 2 * cs.length ≤ 126) {vI : Ivl} {v : ℝ} (hv : vI.Mem S v) :
    (ivlEvenAntiderivFast S cs cScale vI).Mem S (evenAntiderivR cs cScale v) := by
  have hgo : ∀ (l : List Int) (j : Nat) (accI : Ivl) (acc : ℝ),
      2 * (j + l.length) ≤ 126 → accI.Mem S acc →
      (ivlEvenAntiderivFast.go S cScale vI l j accI).Mem S
        (acc + ((List.range l.length).map fun k =>
          ((l.getD k 0 : ℝ) / (cScale : ℝ)) *
            (if j + k = 0 then v
             else (Polynomial.Chebyshev.T ℝ ((2 * (j + k) + 1 : ℕ) : ℤ)).eval v / (2 * (2 * ((j + k : ℕ) : ℝ) + 1)) -
                  (Polynomial.Chebyshev.T ℝ ((2 * (j + k) - 1 : ℕ) : ℤ)).eval v / (2 * (2 * ((j + k : ℕ) : ℝ) - 1)))).sum) := by
    intro l; induction l with
    | nil => intro j _ _ _ ha; simpa [ivlEvenAntiderivFast.go] using ha
    | cons c rest ih =>
      intro j accI acc hbound ha
      simp only [ivlEvenAntiderivFast.go, List.length_cons] at hbound ⊢
      have hacc' : (if c == 0 then accI
          else if j == 0 then accI.add (Ivl.mul S (Ivl.ofRat S c cScale) vI)
          else accI.add (Ivl.mul S (Ivl.ofRat S c cScale)
            (((chebPair S vI (2 * j + 1)).1.divNat (2 * (2 * j + 1))).sub
             ((chebPair S vI (2 * j - 1)).1.divNat (2 * (2 * j - 1)))))).Mem S
          (acc + ((c : ℝ) / (cScale : ℝ)) *
            (if j = 0 then v
             else (Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval v / (2 * (2 * (j : ℝ) + 1)) -
                  (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval v / (2 * (2 * (j : ℝ) - 1)))) := by
        by_cases hc : c = 0
        · subst hc; simpa using ha
        · simp only [show (c == 0) = false by simp [hc], Bool.false_eq_true, ite_false]
          by_cases hj0 : j = 0
          · subst hj0; simpa using Ivl.mem_add ha (Ivl.mem_mul hS (Ivl.mem_ofRat hS hcS c) hv)
          · simp only [show (j == 0) = false by simp [hj0], Bool.false_eq_true, hj0, ite_false]
            have htp := chebPair_sound hS hv (n := 2 * j - 1) (by omega)
            have htn := chebPair_sound hS hv (n := 2 * j + 1) (by omega)
            have hd1 := Ivl.mem_divNat hS (by omega : 0 < 2 * (2 * j + 1)) htn
            have hd2 := Ivl.mem_divNat hS (by omega : 0 < 2 * (2 * j - 1)) htp
            have hterm := Ivl.mem_mul hS (Ivl.mem_ofRat hS hcS c) (Ivl.mem_sub hd1 hd2)
            have hcast : ((c : ℝ) / (cScale : ℝ)) *
                ((Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval v / ((2 * (2 * j + 1) : ℕ) : ℝ) -
                 (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval v / ((2 * (2 * j - 1) : ℕ) : ℝ)) =
                ((c : ℝ) / (cScale : ℝ)) *
                ((Polynomial.Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).eval v / (2 * (2 * (j : ℝ) + 1)) -
                 (Polynomial.Chebyshev.T ℝ ((2 * j - 1 : ℕ) : ℤ)).eval v / (2 * (2 * (j : ℝ) - 1))) := by
              congr 1; congr 1
              · congr 1; push_cast; ring
              · congr 1; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring
            rw [hcast] at hterm
            exact Ivl.mem_add ha hterm
      have hres := ih (j + 1) _ _ (by omega) hacc'
      convert hres using 1
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [List.getD_cons_zero, add_zero, Function.comp_def, List.getD_cons_succ, add_assoc]
      congr 2; congr 1
      refine List.map_congr_left fun k _ => ?_
      congr 1
      have hk1 : j + 1 + k ≠ 0 := by omega
      have hk2 : j + k.succ ≠ 0 := by omega
      have hk3 : j + (1 + k) ≠ 0 := by omega
      simp only [hk1, hk2, hk3, ite_false]
      have heq : j + k.succ = j + (1 + k) := by omega
      rw [heq]
  have h := hgo cs 0 ⟨0, 0⟩ 0 (by omega) (by simp [Ivl.Mem])
  simpa [ivlEvenAntiderivFast, evenAntiderivR] using h

/-! ## 4. Entire Extension `H0HatC` and Uniform Derivative Approximation (`even_cheb_approx_bounds`) -/

/-- Entire holomorphic extension of `SKernel` to `ℂ`. -/
noncomputable def SKernelC (alpha : ℂ) : ℂ :=
  ∫ s in (-(1 / 2) : ℝ)..(1 / 2),
    Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) * Complex.cos (2 * (Real.pi : ℂ) * alpha * (s : ℂ))

/-- Entire holomorphic extension of `H0Hat lam` to `ℂ`. -/
noncomputable def H0HatC (lam : ℝ) (om : ℂ) : ℂ :=
  let g0 := Real.sqrt 2 * lam
  (Real.pi : ℂ) * (cNorm lam : ℂ) *
    ∫ eta in (-g0)..g0,
      Complex.exp (-(Real.pi : ℂ) * (om - (eta : ℂ)) ^ 2) * SKernelC ((eta : ℂ) - 2 * om)

lemma SKernelC_ofReal (alpha : ℝ) : SKernelC (alpha : ℂ) = (SKernel alpha : ℂ) := by
  unfold SKernelC SKernel
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) = ((Real.exp (2 * Real.pi * s ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have h2 : Complex.cos (2 * (Real.pi : ℂ) * (alpha : ℂ) * (s : ℂ)) = ((Real.cos (2 * Real.pi * alpha * s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos]; congr 1; push_cast; ring
  rw [Complex.ofReal_mul, h1, h2]

lemma H0HatC_ofReal (lam om : ℝ) : H0HatC lam (om : ℂ) = (H0Hat lam om : ℂ) := by
  unfold H0HatC H0Hat
  dsimp only
  rw [Complex.ofReal_mul (Real.pi * cNorm lam), Complex.ofReal_mul Real.pi]
  congr 1
  rw [← intervalIntegral.integral_ofReal (μ := volume) (f := fun eta : ℝ => Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om))]
  refine intervalIntegral.integral_congr (μ := volume) fun eta _ => ?_
  have h1 : Complex.exp (-(Real.pi : ℂ) * ((om : ℂ) - (eta : ℂ)) ^ 2) = ((Real.exp (-Real.pi * (om - eta) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have h2 : SKernelC ((eta : ℂ) - 2 * (om : ℂ)) = (SKernel (eta - 2 * om) : ℂ) := by
    rw [← SKernelC_ofReal]; congr 1; push_cast; ring
  rw [Complex.ofReal_mul, h1, h2]

lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
        rw [norm_div, Complex.norm_two]; exact div_le_div_of_nonneg_right (norm_add_le _ _) two_pos.le
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp]
        exact div_le_div_of_nonneg_right (add_le_add
          (Real.exp_le_exp.mpr (by simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]; exact neg_le_abs z.im))
          (Real.exp_le_exp.mpr (by simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, Complex.neg_im, neg_neg]; exact le_abs_self z.im))) two_pos.le
    _ = Real.exp |z.im| := by ring

lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
        exact div_le_div_of_nonneg_right (norm_sub_le _ _) two_pos.le
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp]
        exact div_le_div_of_nonneg_right (add_le_add
          (Real.exp_le_exp.mpr (by simp [Complex.mul_re]; exact le_abs_self z.im))
          (Real.exp_le_exp.mpr (by simp [Complex.mul_re]; exact neg_le_abs z.im))) two_pos.le
    _ = Real.exp |z.im| := by ring

lemma norm_SKernelC_le (alpha : ℂ) : ‖SKernelC alpha‖ ≤ Js * Real.exp (Real.pi * |alpha.im|) := by
  unfold SKernelC Js
  calc ‖∫ s in (-(1 / 2) : ℝ)..(1 / 2), _‖
      ≤ ∫ s in (-(1 / 2) : ℝ)..(1 / 2), ‖Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) *
          Complex.cos (2 * (Real.pi : ℂ) * alpha * (s : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ s in (-(1 / 2) : ℝ)..(1 / 2), Real.exp (2 * Real.pi * s ^ 2) * Real.exp (Real.pi * |alpha.im|) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
          fun s hs => ?_
        have hre : (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2).re = 2 * Real.pi * s ^ 2 := by norm_cast
        rw [norm_mul, Complex.norm_exp, hre]
        refine mul_le_mul_of_nonneg_left ((norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)) (Real.exp_pos _).le
        have him : (2 * (Real.pi : ℂ) * alpha * (s : ℂ)).im = 2 * Real.pi * alpha.im * s := by
          simp [Complex.mul_im]
        rw [him, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr hs
        have hmul := mul_le_mul_of_nonneg_left hs_abs (by positivity : 0 ≤ 2 * Real.pi * |alpha.im|)
        linarith
    _ = _ := by rw [intervalIntegral.integral_mul_const]

lemma SKernelC_differentiable : Differentiable ℂ SKernelC := fun z => by
  unfold SKernelC
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ)
    (F := fun w (s : ℝ) => Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) *
      Complex.cos (2 * (Real.pi : ℂ) * w * (s : ℂ)))
    (F' := fun w (s : ℝ) => Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) *
      (-Complex.sin (2 * (Real.pi : ℂ) * w * (s : ℂ)) * (2 * (Real.pi : ℂ) * (s : ℂ))))
    (bound := fun _ => Real.exp (Real.pi / 2) * Real.exp (Real.pi * (‖z‖ + 1)) * Real.pi)
    (s := Metric.ball z 1) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun s hs w hw => by
      rw [uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hs
      have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨hs.1.le, hs.2⟩
      have hw_n : ‖w‖ ≤ ‖z‖ + 1 := by
        have := Metric.mem_ball.mp hw; rw [dist_eq_norm] at this
        linarith [norm_sub_norm_le w z]
      rw [norm_mul, Complex.norm_exp, norm_mul, norm_neg]
      have he1 : Real.exp (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2).re ≤ Real.exp (Real.pi / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have : (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2).re = 2 * Real.pi * s ^ 2 := by norm_cast
        have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [(abs_le.mp hs_abs).1, (abs_le.mp hs_abs).2]
        rw [this]; nlinarith [Real.pi_pos, hs2]
      have hsin : ‖Complex.sin (2 * (Real.pi : ℂ) * w * (s : ℂ))‖ ≤ Real.exp (Real.pi * (‖z‖ + 1)) := by
        refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
        have him : (2 * (Real.pi : ℂ) * w * (s : ℂ)).im = 2 * Real.pi * w.im * s := by
          simp [Complex.mul_im]
        rw [him, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have h1 : 2 * Real.pi * |w.im| * |s| ≤ 2 * Real.pi * |w.im| * (1 / 2) :=
          mul_le_mul_of_nonneg_left hs_abs (by positivity)
        have h2 : |w.im| ≤ ‖z‖ + 1 := (Complex.abs_im_le_norm w).trans hw_n
        nlinarith [Real.pi_pos]
      have hfac : ‖2 * (Real.pi : ℂ) * (s : ℂ)‖ ≤ Real.pi := by
        simp [abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos, hs_abs, abs_nonneg s]
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul he1 hsin (norm_nonneg _) (Real.exp_pos _).le) hfac (norm_nonneg _) (by positivity))
    intervalIntegrable_const (μ := volume)
    (Eventually.of_forall fun s _ w _ => by
      have hlin : HasDerivAt (fun u : ℂ => 2 * (Real.pi : ℂ) * u * (s : ℂ)) (2 * (Real.pi : ℂ) * (s : ℂ)) w :=
        (((hasDerivAt_id w).const_mul (2 * (Real.pi : ℂ))).mul_const (s : ℂ)).congr_deriv (by ring)
      exact ((Complex.hasDerivAt_cos _).comp w hlin).const_mul _ |>.congr_deriv (by ring))
  exact this.2.differentiableAt

private lemma H0HatC_integrand_deriv_cont :
    Continuous (fun p : ℂ × ℝ =>
      Complex.exp (-(Real.pi : ℂ) * (p.1 - (p.2 : ℂ)) ^ 2) *
        (-2 * (Real.pi : ℂ) * (p.1 - (p.2 : ℂ)) * SKernelC ((p.2 : ℂ) - 2 * p.1) - 2 * deriv SKernelC ((p.2 : ℂ) - 2 * p.1))) := by
  have hS_cont : Continuous SKernelC := SKernelC_differentiable.continuous
  have hSd_cont : Continuous (deriv SKernelC) := (SKernelC_differentiable.contDiff (n := ⊤)).continuous_deriv (by exact le_top)
  have hc_sub : Continuous (fun p : ℂ × ℝ => p.1 - (p.2 : ℂ)) :=
    continuous_fst.sub (Complex.continuous_ofReal.comp continuous_snd)
  have hc_arg : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) - 2 * p.1) :=
    (Complex.continuous_ofReal.comp continuous_snd).sub (continuous_const.mul continuous_fst)
  have hc1 : Continuous (fun p : ℂ × ℝ => Complex.exp (-(Real.pi : ℂ) * (p.1 - (p.2 : ℂ)) ^ 2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (hc_sub.pow 2))
  have hc2 : Continuous (fun p : ℂ × ℝ => (-2 * (Real.pi : ℂ) * (p.1 - (p.2 : ℂ))) * SKernelC ((p.2 : ℂ) - 2 * p.1)) :=
    (continuous_const.mul hc_sub).mul (hS_cont.comp hc_arg)
  have hc3 : Continuous (fun p : ℂ × ℝ => (2 : ℂ) * deriv SKernelC ((p.2 : ℂ) - 2 * p.1)) :=
    continuous_const.mul (hSd_cont.comp hc_arg)
  exact hc1.mul (hc2.sub hc3)

private lemma H0HatC_deriv_bound (z : ℂ) (g0 : ℝ) :
    ∃ B : ℝ, ∀ w ∈ Metric.closedBall z 1, ∀ eta ∈ Icc (-g0) g0,
      ‖Complex.exp (-(Real.pi : ℂ) * (w - (eta : ℂ)) ^ 2) *
        (-2 * (Real.pi : ℂ) * (w - (eta : ℂ)) * SKernelC ((eta : ℂ) - 2 * w) - 2 * deriv SKernelC ((eta : ℂ) - 2 * w))‖ ≤ B := by
  have hcp : IsCompact (Metric.closedBall z 1 ×ˢ Icc (-g0) g0) := (isCompact_closedBall z 1).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcp.exists_bound_of_continuousOn H0HatC_integrand_deriv_cont.continuousOn
  exact ⟨B, fun w hw eta heta => hB (w, eta) ⟨hw, heta⟩⟩

private lemma hasDerivAt_gaussC (w : ℂ) (eta : ℝ) :
    HasDerivAt (fun u : ℂ => Complex.exp (-(Real.pi : ℂ) * (u - (eta : ℂ)) ^ 2))
      (Complex.exp (-(Real.pi : ℂ) * (w - (eta : ℂ)) ^ 2) * (-2 * (Real.pi : ℂ) * (w - (eta : ℂ)))) w := by
  have hsub : HasDerivAt (fun u : ℂ => u - (eta : ℂ)) 1 w := (hasDerivAt_id w).sub_const _
  have hsq : HasDerivAt (fun u : ℂ => (u - (eta : ℂ)) ^ 2) (2 * (w - (eta : ℂ))) w :=
    (hsub.pow 2).congr_deriv (by simp)
  have h1 : HasDerivAt (fun u : ℂ => -(Real.pi : ℂ) * (u - (eta : ℂ)) ^ 2)
      (-2 * (Real.pi : ℂ) * (w - (eta : ℂ))) w :=
    (hsq.const_mul (-(Real.pi : ℂ))).congr_deriv (by ring)
  exact HasDerivAt.cexp h1

private lemma hasDerivAt_Scomp (w : ℂ) (eta : ℝ) (S : ℂ → ℂ) (hSd : Differentiable ℂ S) :
    HasDerivAt (fun u : ℂ => S ((eta : ℂ) - 2 * u)) (-2 * deriv S ((eta : ℂ) - 2 * w)) w := by
  have h2 : HasDerivAt (fun u : ℂ => (eta : ℂ) - 2 * u) (-2) w := by
    have ha : HasDerivAt (fun u : ℂ => (2 : ℂ) * u) 2 w := by
      simpa using (hasDerivAt_id w).const_mul (2 : ℂ)
    exact (ha.const_sub (eta : ℂ))
  have hs : HasDerivAt S (deriv S ((eta : ℂ) - 2 * w)) ((eta : ℂ) - 2 * w) := (hSd _).hasDerivAt
  have hc : HasDerivAt (S ∘ fun u : ℂ => (eta : ℂ) - 2 * u) (deriv S ((eta : ℂ) - 2 * w) * (-2)) w :=
    hs.comp w h2
  exact hc.congr_deriv (mul_comm _ _)

private lemma H0HatC_integrand_hasDerivAt (w : ℂ) (eta : ℝ) :
    HasDerivAt (fun u : ℂ => Complex.exp (-(Real.pi : ℂ) * (u - (eta : ℂ)) ^ 2) * SKernelC ((eta : ℂ) - 2 * u))
      (Complex.exp (-(Real.pi : ℂ) * (w - (eta : ℂ)) ^ 2) *
        (-2 * (Real.pi : ℂ) * (w - (eta : ℂ)) * SKernelC ((eta : ℂ) - 2 * w) - 2 * deriv SKernelC ((eta : ℂ) - 2 * w))) w :=
  ((hasDerivAt_gaussC w eta).mul (hasDerivAt_Scomp w eta SKernelC SKernelC_differentiable)).congr_deriv (by ring)

lemma H0HatC_differentiable {lam : ℝ} (_hlam : 0 < lam) : Differentiable ℂ (H0HatC lam) := fun z => by
  unfold H0HatC
  set g0 := Real.sqrt 2 * lam
  have hS_cont : Continuous SKernelC := SKernelC_differentiable.continuous
  have hF_cont : ∀ w : ℂ, Continuous (fun eta : ℝ =>
      Complex.exp (-(Real.pi : ℂ) * (w - (eta : ℂ)) ^ 2) * SKernelC ((eta : ℂ) - 2 * w)) := fun w =>
    (Complex.continuous_exp.comp (continuous_const.mul ((continuous_const.sub Complex.continuous_ofReal).pow 2))).mul
      (hS_cont.comp (Complex.continuous_ofReal.sub continuous_const))
  obtain ⟨B, hB⟩ := H0HatC_deriv_bound z g0
  have hg0_nn : 0 ≤ g0 := mul_nonneg (Real.sqrt_nonneg 2) _hlam.le
  have hhas := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (bound := fun _ => B) (x₀ := z) (a := -g0) (b := g0)
    (s := Metric.ball z 1) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w => (hF_cont w).aestronglyMeasurable)
    ((hF_cont z).intervalIntegrable _ _)
    ((H0HatC_integrand_deriv_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun eta heta w hw => by
      rw [uIoc_of_le (by linarith : -g0 ≤ g0)] at heta
      exact hB w (Metric.ball_subset_closedBall hw) eta ⟨heta.1.le, heta.2⟩)
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun eta _ w _ => H0HatC_integrand_hasDerivAt w eta)
  exact (hhas.2.const_mul _).differentiableAt

/-- Sharp strip bound on `H0HatC lam (Om0 * cos(θ - i r))`: uses `∫_{-g0}^{g0} exp(-π(a-eta)²) dη ≤ 1`. -/
lemma norm_H0HatC_strip_le {lam Om0 r : ℝ} (hlam : 0 < lam) (hOm0 : 0 < Om0) (hr : 0 ≤ r) (θ : ℝ) :
    let b := Om0 * Real.sinh r
    ‖H0HatC lam ((Om0 : ℂ) * Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I))‖ ≤
      Real.pi * cNorm lam * (19001 / 10000 : ℝ) * Real.exp (Real.pi * b ^ 2 + 2 * Real.pi * b) := by
  intro b
  set g0 := Real.sqrt 2 * lam
  have hg0_pos : 0 < g0 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hlam
  set om : ℂ := (Om0 : ℂ) * Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)
  have hcos_im : (Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I)).im = Real.sin θ * Real.sinh r := by
    rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.mul_im]
  have hom_im : |om.im| ≤ b := by
    dsimp [om, b]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hcos_im, abs_mul, abs_of_pos hOm0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hr)]
    have hsb : |Real.sin θ| * Real.sinh r ≤ 1 * Real.sinh r :=
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (Real.sinh_nonneg_iff.mpr hr)
    nlinarith [hOm0]
  have hgauss_le1 : ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om.re - eta) ^ 2) ≤ 1 := by
    rw [intervalIntegral.integral_of_le (by linarith : -g0 ≤ g0)]
    calc ∫ eta in Ioc (-g0) g0, Real.exp (-Real.pi * (om.re - eta) ^ 2)
        ≤ ∫ eta : ℝ, Real.exp (-Real.pi * (om.re - eta) ^ 2) :=
          MeasureTheory.setIntegral_le_integral ((integrable_exp_neg_mul_sq Real.pi_pos).comp_sub_left om.re)
            (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ = ∫ t : ℝ, Real.exp (-Real.pi * t ^ 2) :=
          MeasureTheory.integral_sub_left_eq_self (fun t : ℝ => Real.exp (-Real.pi * t ^ 2)) volume om.re
      _ = 1 := by rw [integral_gaussian Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one]
  unfold H0HatC
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos (cNorm_pos hlam)]
  have hint_bd : ‖∫ eta in (-g0)..g0, Complex.exp (-(Real.pi : ℂ) * (om - (eta : ℂ)) ^ 2) *
      SKernelC ((eta : ℂ) - 2 * om)‖ ≤
      (19001 / 10000 : ℝ) * Real.exp (Real.pi * b ^ 2 + 2 * Real.pi * b) := by
    calc _ ≤ ∫ eta in (-g0)..g0, ‖Complex.exp (-(Real.pi : ℂ) * (om - (eta : ℂ)) ^ 2) *
              SKernelC ((eta : ℂ) - 2 * om)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om.re - eta) ^ 2) *
            ((19001 / 10000 : ℝ) * Real.exp (Real.pi * b ^ 2 + 2 * Real.pi * b)) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (Continuous.intervalIntegrable ((Complex.continuous_exp.comp (by fun_prop)).mul
                (SKernelC_differentiable.continuous.comp (by fun_prop))).norm _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _) fun eta _ => ?_
            rw [norm_mul, Complex.norm_exp]
            have hre : (-(Real.pi : ℂ) * (om - (eta : ℂ)) ^ 2).re = -Real.pi * (om.re - eta) ^ 2 + Real.pi * om.im ^ 2 := by
              simp [pow_two, Complex.mul_re]; ring
            have him_s : |((eta : ℂ) - 2 * om).im| ≤ 2 * b := by
              have : ((eta : ℂ) - 2 * om).im = -2 * om.im := by simp
              rw [this, abs_mul, abs_neg, abs_of_pos two_pos]; linarith
            rw [hre, Real.exp_add]
            calc Real.exp (-Real.pi * (om.re - eta) ^ 2) * Real.exp (Real.pi * om.im ^ 2) * ‖SKernelC ((eta : ℂ) - 2 * om)‖
                ≤ Real.exp (-Real.pi * (om.re - eta) ^ 2) * Real.exp (Real.pi * b ^ 2) *
                    (Js * Real.exp (Real.pi * (2 * b))) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
                    ((norm_SKernelC_le _).trans (mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
                      (by unfold Js; exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (Real.exp_pos _).le)))
                    (norm_nonneg _) (by positivity)
                  have : om.im ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs om.im, abs_nonneg om.im]
                  nlinarith [Real.pi_pos]
              _ ≤ Real.exp (-Real.pi * (om.re - eta) ^ 2) * ((19001 / 10000 : ℝ) * Real.exp (Real.pi * b ^ 2 + 2 * Real.pi * b)) := by
                  rw [Real.exp_add]; have h := Js_le
                  have : Real.exp (Real.pi * (2 * b)) = Real.exp (2 * Real.pi * b) := by congr 1; ring
                  rw [this]
                  nlinarith [mul_pos (Real.exp_pos (-Real.pi * (om.re - eta) ^ 2)) (mul_pos (Real.exp_pos (Real.pi * b ^ 2)) (Real.exp_pos (2 * Real.pi * b)))]
      _ = (∫ eta in (-g0)..g0, Real.exp (-Real.pi * (om.re - eta) ^ 2)) *
            ((19001 / 10000 : ℝ) * Real.exp (Real.pi * b ^ 2 + 2 * Real.pi * b)) :=
            intervalIntegral.integral_mul_const _ _
      _ ≤ 1 * ((19001 / 10000 : ℝ) * Real.exp (Real.pi * b ^ 2 + 2 * Real.pi * b)) :=
            mul_le_mul_of_nonneg_right hgauss_le1 (by positivity)
      _ = _ := one_mul _
  exact (mul_le_mul_of_nonneg_left hint_bd (mul_pos Real.pi_pos (cNorm_pos hlam)).le).trans_eq (by ring)

/-- Elementary 3-line polynomial-growth bound `(K + j) ^ p ≤ K ^ p * ((1 + 1 / K) ^ p) ^ j`. -/
lemma nat_add_pow_le_geom {K p : ℕ} (hK : 1 ≤ K) (j : ℕ) :
    ((K + j : ℕ) : ℝ) ^ p ≤ (K : ℝ) ^ p * (((1 + 1 / (K : ℝ)) ^ p) ^ j) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hbase : ((K + j : ℕ) : ℝ) ≤ (K : ℝ) * (1 + 1 / (K : ℝ)) ^ j := by
    induction j with
    | zero => simp
    | succ m ih =>
      have hstep : (K : ℝ) * (1 + 1 / (K : ℝ)) ^ m + 1 ≤ (K : ℝ) * (1 + 1 / (K : ℝ)) ^ (m + 1) := by
        rw [pow_succ]
        have hge1 : (1 : ℝ) ≤ (1 + 1 / (K : ℝ)) ^ m := one_le_pow₀ (by linarith [div_pos one_pos hKpos])
        have : (K : ℝ) * ((1 + 1 / (K : ℝ)) ^ m * (1 + 1 / (K : ℝ))) =
            (K : ℝ) * (1 + 1 / (K : ℝ)) ^ m + (1 + 1 / (K : ℝ)) ^ m := by field_simp [hKpos.ne']
        linarith
      push_cast at ih ⊢; linarith
  have hp := pow_le_pow_left₀ (by positivity) hbase p
  rw [mul_pow, ← pow_mul, mul_comm j p, pow_mul] at hp
  exact hp

private lemma H0HatC_odd_fourier_zero [Fact (0 < 2 * Real.pi)] {lam Om0 : ℝ} (_hlam : 0 < lam)
    (fC : C(AddCircle (2 * Real.pi), ℂ))
    (hfC_apply : ∀ θ : ℝ, fC (θ : AddCircle (2 * Real.pi)) = H0HatC lam ((Om0 : ℂ) * Complex.cos θ))
    {k : ℕ} (hodd : Odd k) :
    (fourierCoeff fC (k : ℤ)).re = 0 := by
  have hneg : fourierCoeff fC (k : ℤ) = -fourierCoeff fC (k : ℤ) := by
    rw [fourierCoeff_eq_intervalIntegral fC (k : ℤ) 0]
    simp only [zero_add, one_div, smul_eq_mul]
    have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) * fC (θ : AddCircle (2 * Real.pi)) =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi),
          fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) * fC (θ : AddCircle (2 * Real.pi))) := by
      simpa only [smul_eq_mul] using (show ∫ θ in (0 : ℝ)..(2 * Real.pi),
          fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi)) =
          -(∫ θ in (0 : ℝ)..(2 * Real.pi),
            fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi))) by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun θ : ℝ => fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi)))
        Real.pi (a := (0 : ℝ)) (b := 2 * Real.pi)
      have hper_int : ∫ θ in Real.pi..(3 * Real.pi),
          fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi)) := by
        have hp : Function.Periodic (fun θ : ℝ =>
            fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi))) (2 * Real.pi) := fun θ => by
          simp [AddCircle.coe_add_period]
        simpa [show (0 : ℝ) + Real.pi = Real.pi by ring, show Real.pi + 2 * Real.pi = 3 * Real.pi by ring]
          using hp.intervalIntegral_add_eq Real.pi 0
      have hSc : ∀ w : ℂ, SKernelC (-w) = SKernelC w := fun w => by
        unfold SKernelC; refine intervalIntegral.integral_congr fun s _ => by simp [mul_neg, Complex.cos_neg]
      have hflip : ∀ θ : ℝ,
          fourier (-(k : ℤ)) ((θ + Real.pi : ℝ) : AddCircle (2 * Real.pi)) • fC ((θ + Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          -(fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi))) := fun θ => by
        rw [hfC_apply, hfC_apply, show ((θ + Real.pi : ℝ) : ℂ) = (θ : ℂ) + Real.pi by push_cast; ring, Complex.cos_add_pi]
        have hg_ev : H0HatC lam ((Om0 : ℂ) * (-Complex.cos (θ : ℂ))) = H0HatC lam ((Om0 : ℂ) * Complex.cos (θ : ℂ)) := by
          rw [mul_neg]; unfold H0HatC
          refine congrArg ((Real.pi : ℂ) * (cNorm lam : ℂ) * ·) ?_
          have hn := intervalIntegral.integral_comp_neg
            (f := fun eta : ℝ => Complex.exp (-(Real.pi : ℂ) * ((Om0 : ℂ) * Complex.cos (θ : ℂ) - (eta : ℂ)) ^ 2) *
              SKernelC ((eta : ℂ) - 2 * ((Om0 : ℂ) * Complex.cos (θ : ℂ))))
            (a := -(Real.sqrt 2 * lam)) (b := Real.sqrt 2 * lam)
          simp only [neg_neg] at hn
          rw [← hn]; refine intervalIntegral.integral_congr fun eta _ => ?_
          rw [show -((Om0 : ℂ) * Complex.cos (θ : ℂ)) - (eta : ℂ) = -((Om0 : ℂ) * Complex.cos (θ : ℂ) - ((-eta : ℝ) : ℂ)) by push_cast; ring,
            neg_sq,
            show (eta : ℂ) - 2 * -((Om0 : ℂ) * Complex.cos (θ : ℂ)) = -(((-eta : ℝ) : ℂ) - 2 * ((Om0 : ℂ) * Complex.cos (θ : ℂ))) by push_cast; ring,
            hSc]
        rw [hg_ev, fourier_coe_apply, fourier_coe_apply, smul_eq_mul, smul_eq_mul]
        have hfe : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (((θ + Real.pi : ℝ) : ℂ) / (2 * (Real.pi : ℂ)))) =
            -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * ((θ : ℂ) / (2 * (Real.pi : ℂ)))) := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (((θ + Real.pi : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) =
              (-(k : ℤ) : ℂ) * (Real.pi * Complex.I) +
                2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * ((θ : ℂ) / (2 * (Real.pi : ℂ))) by
                  push_cast; field_simp [Real.pi_ne_zero]; ring,
            Complex.exp_add]
          have hpow : Complex.exp ((-(k : ℤ) : ℂ) * (Real.pi * Complex.I)) = -1 := by
            rw [show (-(k : ℤ) : ℂ) * (Real.pi * Complex.I) = (-(k : ℤ) : ℤ) * (Real.pi * Complex.I) by push_cast; ring,
              Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, zpow_natCast, hodd.neg_one_pow]; norm_num
          rw [hpow]; ring
        have hfe' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * ((θ + Real.pi : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
            -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) := by
          simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_div_assoc] using hfe
        rw [hfe']; ring
      have h0p : (0 : ℝ) + Real.pi = Real.pi := zero_add Real.pi
      have h2p : 2 * Real.pi + Real.pi = 3 * Real.pi := by ring
      rw [h0p, h2p] at hcomp
      have h3 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          -(fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi))) =
          -(∫ θ in (0 : ℝ)..(2 * Real.pi),
            fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • fC (θ : AddCircle (2 * Real.pi))) :=
        intervalIntegral.integral_neg
      have h4 := (intervalIntegral.integral_congr fun θ _ => hflip θ).symm.trans (hcomp.trans hper_int)
      rw [h3] at h4
      exact neg_eq_iff_eq_neg.mp h4)
    exact (congrArg ((2 * Real.pi)⁻¹ • ·) h1).trans (smul_neg _ _)
  have hre := congrArg Complex.re hneg; simp at hre; linarith

private lemma contDiff_eval_poly (p : ℝ[X]) {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => p.eval x) := by
  simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) p n

private lemma contDiff_infty_deriv {f : ℝ → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  (show ContDiff ℝ ((⊤ : ℕ∞) + 1) f by rwa [ENat.coe_top_add_one]).deriv'

/-- Uniform `C⁰, C¹, C²` approximation bounds on `[-1, 1]` from Chebyshev–Gauss node errors
and a Bernstein-ellipse bound `M` on `{cos(θ - i r)}`. -/
theorem even_cheb_approx_bounds {lam Om0 : ℝ} (hlam : 0 < lam) (hOm0 : 0 < Om0)
    {cs : List Int} {cScale K : ℕ} (hK : 1 ≤ K) (hlen : cs.length = K)
    {r M eta_node e0 e1 e2 : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (heta_nn : 0 ≤ eta_node)
    (hstrip : ∀ θ : ℝ,
      ‖H0HatC lam ((Om0 : ℂ) * Complex.cos ((θ : ℂ) - (r : ℂ) * Complex.I))‖ ≤ M)
    (hnodes : ∀ i : ℕ, i < K →
      |H0Hat lam (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) -
       evalEvenChebR cs cScale (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))))| ≤ eta_node)
    (hu2_lt1 : Real.exp (-2 * r) * (1 + 1 / (K : ℝ)) ^ 4 < 1)
    (he0 : let u := Real.exp (-2 * r)
      let tail0 := 2 * M * u ^ K / (1 - u)
      let eta := eta_node + tail0
      tail0 + (2 * (K : ℝ) - 1) * eta ≤ e0)
    (he1 : let u := Real.exp (-2 * r)
      let tail0 := 2 * M * u ^ K / (1 - u)
      let tail1 := 2 * M * (2 * (K : ℝ)) ^ 2 * u ^ K / (1 - u * (1 + 1 / (K : ℝ)) ^ 2)
      let eta := eta_node + tail0
      tail1 + (∑ j ∈ Finset.Ico 1 K, 2 * (2 * (j : ℝ)) ^ 2) * eta ≤ e1)
    (he2 : let u := Real.exp (-2 * r)
      let tail0 := 2 * M * u ^ K / (1 - u)
      let tail2 := (2 / 3 : ℝ) * M * (2 * (K : ℝ)) ^ 4 * u ^ K / (1 - u * (1 + 1 / (K : ℝ)) ^ 4)
      let eta := eta_node + tail0
      tail2 + (∑ j ∈ Finset.Ico 1 K, 2 * (2 * (j : ℝ)) ^ 2 * ((2 * (j : ℝ)) ^ 2 - 1) / 3) * eta ≤ e2) :
    ∀ v ∈ Icc (-1 : ℝ) 1,
      |H0Hat lam (Om0 * v) - evalEvenChebR cs cScale v| ≤ e0 ∧
      |deriv (fun u => H0Hat lam (Om0 * u)) v - deriv (evalEvenChebR cs cScale) v| ≤ e1 ∧
      |deriv (deriv (fun u => H0Hat lam (Om0 * u))) v - deriv (deriv (evalEvenChebR cs cScale)) v| ≤ e2 := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set u := Real.exp (-2 * r)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfac_ge1 : (1 : ℝ) ≤ 1 + 1 / (K : ℝ) := by linarith [div_pos one_pos hKpos]
  have hu1_lt1 : u * (1 + 1 / (K : ℝ)) ^ 2 < 1 := by
    have : (1 + 1 / (K : ℝ)) ^ 2 ≤ (1 + 1 / (K : ℝ)) ^ 4 := by
      exact pow_le_pow_right₀ hfac_ge1 (by decide)
    nlinarith
  let g : ℂ → ℂ := fun z => H0HatC lam ((Om0 : ℂ) * z)
  have hg_diff : Differentiable ℂ g := (H0HatC_differentiable hlam).comp (differentiable_id.const_mul _)
  have hg_real : ∀ v : ℝ, v ∈ Icc (-1 : ℝ) 1 → (g v).im = 0 := fun v _ => by
    dsimp [g]; rw [show (Om0 : ℂ) * (v : ℂ) = ((Om0 * v : ℝ) : ℂ) by push_cast; ring, H0HatC_ofReal, Complex.ofReal_im]
  have hg_re : ∀ v : ℝ, (g v).re = H0Hat lam (Om0 * v) := fun v => by
    dsimp [g]; rw [show (Om0 : ℂ) * (v : ℂ) = ((Om0 * v : ℝ) : ℂ) by push_cast; ring, H0HatC_ofReal, Complex.ofReal_re]
  let fC : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIoc (2 * Real.pi) 0 (fun θ => g (Complex.cos θ)),
      AddCircle.liftIoc_zero_continuous (by simp [Complex.cos_two_pi])
        (hg_diff.continuous.comp (Complex.continuous_cos.comp Complex.continuous_ofReal)).continuousOn⟩
  have hfC_apply : ∀ θ : ℝ, fC (θ : AddCircle (2 * Real.pi)) = g (Complex.cos θ) := by
    intro θ
    have hper : Function.Periodic (fun t : ℝ => g (Complex.cos t)) (2 * Real.pi) := fun t => by simp [Complex.cos_add_two_pi]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ - (k : ℝ) * (2 * Real.pi) ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨Int.ceil (θ / (2 * Real.pi)) - 1, ?_, ?_⟩
      · have := Int.ceil_lt_add_one (θ / (2 * Real.pi)); push_cast
        have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith [div_mul_cancel₀ θ h2p.ne']
      · have := Int.le_ceil (θ / (2 * Real.pi)); push_cast
        have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith [div_mul_cancel₀ θ h2p.ne']
    have hcoe : (θ : AddCircle (2 * Real.pi)) = ((θ - (k : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) := by
      have heq_r : θ = (θ - (k : ℝ) * (2 * Real.pi)) + (k : ℤ) • (2 * Real.pi) := by rw [zsmul_eq_mul]; ring
      conv_lhs => rw [heq_r]
      rw [QuotientAddGroup.mk_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    change AddCircle.liftIoc (2 * Real.pi) 0 (fun t => g (Complex.cos t)) (θ : AddCircle (2 * Real.pi)) = _
    rw [hcoe, AddCircle.liftIoc_zero_coe_apply hk]
    simpa [sub_add_cancel] using (hper.int_mul k (θ - (k : ℝ) * (2 * Real.pi))).symm
  have hcoeff_bd : ∀ m : ℤ, ‖fourierCoeff fC m‖ ≤ M * Real.exp (-(|m| : ℝ) * r) :=
    fourierCoeff_cos_norm_le fC hg_diff hfC_apply hstrip
  let c : ℕ → ℝ := fun k => (fourierCoeff fC (k : ℤ)).re
  have hc_bd : ∀ k : ℕ, |c k| ≤ M * Real.exp (-(k : ℝ) * r) := fun k =>
    (Complex.abs_re_le_norm _).trans (by simpa using hcoeff_bd (k : ℤ))
  have hc_even_bd : ∀ m : ℕ, |2 * c (2 * m)| ≤ 2 * M * u ^ m := fun m => by
    rw [abs_mul, abs_of_pos two_pos]
    have h := hc_bd (2 * m)
    have he : Real.exp (-((2 * m : ℕ) : ℝ) * r) = u ^ m := by
      dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [he] at h; linarith
  have hc_odd_zero : ∀ k : ℕ, Odd k → c k = 0 := fun k hodd => by
    letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    exact H0HatC_odd_fourier_zero hlam fC hfC_apply hodd
  have hsum_coeff : Summable (fourierCoeff fC) := by
    set q : ℝ := Real.exp (-r)
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt1
    have hdom : Summable (fun m : ℤ => M * q ^ m.natAbs) :=
      (Summable.of_nat_of_neg_add_one (hgeom.congr fun _ => by simp)
        ((hgeom.comp_injective Nat.succ_injective).congr fun k => by
          change q ^ (k + 1) = q ^ (-(↑(k + 1) : ℤ)).natAbs; rw [Int.natAbs_neg, Int.natAbs_natCast])).mul_left M
    refine hdom.of_norm_bounded fun m => (hcoeff_bd m).trans_eq ?_
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 2
    have : (m.natAbs : ℝ) = (|m| : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    rw [this]; ring
  let H : ℝ → ℝ := fun v => H0Hat lam (Om0 * v)
  let P : ℝ → ℝ := evalEvenChebR cs cScale
  let tTerm : ℕ → ℝ → ℝ := fun j v => (2 * c (2 * (K + j))) * (Polynomial.Chebyshev.T ℝ ((2 * (K + j) : ℕ) : ℤ)).eval v
  let tTerm1 : ℕ → ℝ → ℝ := fun j v => (2 * c (2 * (K + j))) * (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * (K + j) : ℕ) : ℤ))).eval v
  let tTerm2 : ℕ → ℝ → ℝ := fun j v => (2 * c (2 * (K + j))) * (Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * (K + j) : ℕ) : ℤ)))).eval v
  let S_K : ℝ → ℝ := fun v => c 0 + ∑ j ∈ Finset.Ico 1 K, (2 * c (2 * j)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v
  let E_K : ℝ → ℝ := fun v => ∑' j : ℕ, tTerm j v
  -- Majorants for tail terms (C^0, C^1, C^2) on [-1, 1]
  have hdom0 : Summable (fun j : ℕ => 2 * M * u ^ K * u ^ j) :=
    (summable_geometric_of_lt_one hu_pos.le hu_lt1).mul_left _
  have hdom1 : Summable (fun j : ℕ => 2 * M * (2 * (K : ℝ)) ^ 2 * u ^ K * (u * (1 + 1 / (K : ℝ)) ^ 2) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hu1_lt1).mul_left _
  have hdom2 : Summable (fun j : ℕ => (2 / 3 : ℝ) * M * (2 * (K : ℝ)) ^ 4 * u ^ K * (u * (1 + 1 / (K : ℝ)) ^ 4) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hu2_lt1).mul_left _
  have ht0_bd : ∀ j v, v ∈ Icc (-1 : ℝ) 1 → ‖tTerm j v‖ ≤ 2 * M * u ^ K * u ^ j := fun j v hv => by
    rw [Real.norm_eq_abs]; dsimp [tTerm]; rw [abs_mul]
    calc |2 * c (2 * (K + j))| * |(Polynomial.Chebyshev.T ℝ ((2 * (K + j) : ℕ) : ℤ)).eval v|
        ≤ (2 * M * u ^ (K + j)) * 1 := mul_le_mul (hc_even_bd _) (abs_chebyshevT_le_one _ hv) (abs_nonneg _) (by positivity)
      _ = 2 * M * u ^ K * u ^ j := by rw [pow_add]; ring
  have ht1_bd : ∀ j v, v ∈ Icc (-1 : ℝ) 1 → ‖tTerm1 j v‖ ≤ 2 * M * (2 * (K : ℝ)) ^ 2 * u ^ K * (u * (1 + 1 / (K : ℝ)) ^ 2) ^ j := fun j v hv => by
    rw [Real.norm_eq_abs]; dsimp [tTerm1]; rw [abs_mul]
    have hD := abs_deriv_chebyshevT_le (2 * (K + j)) hv
    have hg := nat_add_pow_le_geom hK (p := 2) j
    have hD2 : ((2 * (K + j) : ℕ) : ℝ) ^ 2 ≤ (2 * (K : ℝ)) ^ 2 * ((1 + 1 / (K : ℝ)) ^ 2) ^ j := by
      push_cast at hg ⊢; nlinarith
    calc |2 * c (2 * (K + j))| * |(Polynomial.derivative _).eval v|
        ≤ (2 * M * u ^ (K + j)) * ((2 * (K : ℝ)) ^ 2 * ((1 + 1 / (K : ℝ)) ^ 2) ^ j) :=
          mul_le_mul (hc_even_bd _) (hD.trans hD2) (abs_nonneg _) (by positivity)
      _ = 2 * M * (2 * (K : ℝ)) ^ 2 * u ^ K * (u * (1 + 1 / (K : ℝ)) ^ 2) ^ j := by rw [pow_add u K j, mul_pow u _ j]; ring
  have ht2_bd : ∀ j v, v ∈ Icc (-1 : ℝ) 1 → ‖tTerm2 j v‖ ≤ (2 / 3 : ℝ) * M * (2 * (K : ℝ)) ^ 4 * u ^ K * (u * (1 + 1 / (K : ℝ)) ^ 4) ^ j := fun j v hv => by
    rw [Real.norm_eq_abs]; dsimp [tTerm2]; rw [abs_mul]
    have hD := abs_deriv2_chebyshevT_le (2 * (K + j)) v hv
    have hD' : ((2 * (K + j) : ℕ) : ℝ) ^ 2 * (((2 * (K + j) : ℕ) : ℝ) ^ 2 - 1) / 3 ≤
        (1 / 3 : ℝ) * ((2 * (K : ℝ)) ^ 4 * ((1 + 1 / (K : ℝ)) ^ 4) ^ j) := by
      have hg := nat_add_pow_le_geom hK (p := 4) j
      have h1 : ((2 * (K + j) : ℕ) : ℝ) ^ 2 * (((2 * (K + j) : ℕ) : ℝ) ^ 2 - 1) ≤ ((2 * (K + j) : ℕ) : ℝ) ^ 4 := by
        nlinarith [sq_nonneg ((2 * (K + j) : ℕ) : ℝ)]
      have h2 : ((2 * (K + j) : ℕ) : ℝ) ^ 4 ≤ (2 * (K : ℝ)) ^ 4 * ((1 + 1 / (K : ℝ)) ^ 4) ^ j := by
        push_cast at hg ⊢; linarith [mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 16)]
      linarith
    calc |2 * c (2 * (K + j))| * |(Polynomial.derivative (Polynomial.derivative _)).eval v|
        ≤ (2 * M * u ^ (K + j)) * ((1 / 3 : ℝ) * ((2 * (K : ℝ)) ^ 4 * ((1 + 1 / (K : ℝ)) ^ 4) ^ j)) :=
          mul_le_mul (hc_even_bd _) (hD.trans hD') (abs_nonneg _) (by positivity)
      _ = (2 / 3 : ℝ) * M * (2 * (K : ℝ)) ^ 4 * u ^ K * (u * (1 + 1 / (K : ℝ)) ^ 4) ^ j := by rw [pow_add u K j, mul_pow u _ j]; ring
  -- Pointwise decomposition `H v = S_K v + E_K v` on `[-1, 1]`
  have hdecomp : ∀ v ∈ Icc (-1 : ℝ) 1, H v = S_K v + E_K v := fun v hv => by
    have hp := cheb_series_pointwise fC hg_real hfC_apply hsum_coeff hv
    rw [hg_re v] at hp
    have hsum_all : Summable (fun k : ℕ => (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v) := by
      have hdom : Summable (fun k : ℕ => 2 * M * (Real.exp (-r)) ^ (k + 1)) :=
        ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective Nat.succ_injective).mul_left (2 * M)
      refine hdom.of_norm_bounded fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
      calc 2 * |c (k + 1)| * |(Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v|
          ≤ 2 * (M * Real.exp (-((k + 1 : ℕ) : ℝ) * r)) * 1 := by
            gcongr; exact hc_bd _; exact abs_chebyshevT_le_one _ hv
        _ = 2 * M * (Real.exp (-r)) ^ (k + 1) := by
          rw [mul_one, ← Real.exp_nat_mul, ← mul_assoc]; congr 2; push_cast; ring
    have hodd_hs : HasSum (fun m : ℕ => (2 * c (2 * m + 1)) * (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval v) 0 := by
      simpa [fun m => hc_odd_zero (2 * m + 1) ⟨m, rfl⟩] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
    have hev_s : Summable (fun m : ℕ => (2 * c (2 * (m + 1))) * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval v) :=
      (hsum_all.comp_injective (show Function.Injective (fun m : ℕ => 2 * m + 1) from fun _ _ h => by dsimp only at h; omega)).congr fun m => by
        change (2 * c ((2 * m + 1) + 1)) * (Polynomial.Chebyshev.T ℝ (((2 * m + 1) + 1 : ℕ) : ℤ)).eval v = _
        have hidx : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
        rw [hidx]
    have hfull_hs : HasSum (fun k : ℕ => (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v)
        (0 + ∑' m : ℕ, (2 * c (2 * (m + 1))) * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval v) := by
      refine HasSum.even_add_odd hodd_hs (hev_s.hasSum.congr_fun fun m => ?_)
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    have hev_eq : ∑' k : ℕ, (2 * c (k + 1)) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval v =
        ∑' m : ℕ, (2 * c (2 * (m + 1))) * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval v := by
      simpa using hfull_hs.tsum_eq
    have hsum_ev := hev_s
    have hsp := hsum_ev.sum_add_tsum_nat_add (K - 1)
    have hhead : ∑ m ∈ Finset.range (K - 1), (2 * c (2 * (m + 1))) * (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval v =
        ∑ j ∈ Finset.Ico 1 K, (2 * c (2 * j)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v := by
      have he : Finset.Ico 1 K = (Finset.range (K - 1)).map ⟨(· + 1), Nat.succ_injective⟩ := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ => ⟨j - 1, by omega, by dsimp; omega⟩, fun ⟨i, hi, heq⟩ => by dsimp at heq; exact ⟨by omega, by omega⟩⟩
      rw [he, Finset.sum_map]; exact Finset.sum_congr rfl fun m _ => rfl
    have htail : ∑' j : ℕ, (2 * c (2 * (j + (K - 1) + 1))) * (Polynomial.Chebyshev.T ℝ ((2 * (j + (K - 1) + 1) : ℕ) : ℤ)).eval v =
        E_K v := tsum_congr fun j => by
      change _ = (2 * c (2 * (K + j))) * (Polynomial.Chebyshev.T ℝ ((2 * (K + j) : ℕ) : ℤ)).eval v
      have hidx : j + (K - 1) + 1 = K + j := by omega
      rw [hidx]
    dsimp [H, S_K]; rw [hp, hev_eq, ← hsp, hhead, htail]
    have hc0 : (fourierCoeff (⇑fC) 0).re = c 0 := rfl
    have hsum_eq : ∑ j ∈ Finset.Ico 1 K, 2 * c (2 * j) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v =
        ∑ j ∈ Finset.Ico 1 K, 2 * c (2 * j) * (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ))).eval v :=
      Finset.sum_congr rfl fun j _ => by push_cast; rfl
    rw [hc0, hsum_eq]; ring
  -- Tail bounds on `E_K`, `deriv E_K`, `deriv (deriv E_K)` on `Ioo (-1) 1`
  set tail0 := 2 * M * u ^ K / (1 - u)
  set tail1 := 2 * M * (2 * (K : ℝ)) ^ 2 * u ^ K / (1 - u * (1 + 1 / (K : ℝ)) ^ 2)
  set tail2 := (2 / 3 : ℝ) * M * (2 * (K : ℝ)) ^ 4 * u ^ K / (1 - u * (1 + 1 / (K : ℝ)) ^ 4)
  have hE0_bd : ∀ v ∈ Icc (-1 : ℝ) 1, |E_K v| ≤ tail0 := fun v hv => by
    have hs : Summable (fun j => ‖tTerm j v‖) := hdom0.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ht0_bd j v hv
    calc |∑' j : ℕ, tTerm j v| ≤ ∑' j : ℕ, ‖tTerm j v‖ := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
      _ ≤ ∑' j : ℕ, 2 * M * u ^ K * u ^ j := hs.tsum_le_tsum (fun j => ht0_bd j v hv) hdom0
      _ = tail0 := by rw [tsum_mul_left, tsum_geometric_of_lt_one hu_pos.le hu_lt1]; dsimp [tail0]; ring
  have hEK_d1 : ∀ v ∈ Ioo (-1 : ℝ) 1, HasDerivAt E_K (∑' j : ℕ, tTerm1 j v) v := fun v hv =>
    hasDerivAt_tsum_of_isPreconnected hdom1 isOpen_Ioo isPreconnected_Ioo
      (fun j x _ => ((Polynomial.Chebyshev.T ℝ ((2 * (K + j) : ℕ) : ℤ)).hasDerivAt x).const_mul _)
      (fun j x hx => ht1_bd j x (Ioo_subset_Icc_self hx))
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)
      (hdom0.of_norm_bounded fun j => ht0_bd j 0 ⟨by norm_num, by norm_num⟩) hv
  have hEK_d2 : ∀ v ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x => ∑' j : ℕ, tTerm1 j x) (∑' j : ℕ, tTerm2 j v) v := fun v hv =>
    hasDerivAt_tsum_of_isPreconnected hdom2 isOpen_Ioo isPreconnected_Ioo
      (fun j x _ => ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * (K + j) : ℕ) : ℤ))).hasDerivAt x).const_mul _)
      (fun j x hx => ht2_bd j x (Ioo_subset_Icc_self hx))
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)
      (hdom1.of_norm_bounded fun j => ht1_bd j 0 ⟨by norm_num, by norm_num⟩) hv
  have hE1_bd : ∀ v ∈ Ioo (-1 : ℝ) 1, |deriv E_K v| ≤ tail1 := fun v hv => by
    rw [(hEK_d1 v hv).deriv]
    have hs : Summable (fun j => ‖tTerm1 j v‖) := hdom1.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ht1_bd j v (Ioo_subset_Icc_self hv)
    calc |∑' j : ℕ, tTerm1 j v| ≤ ∑' j : ℕ, ‖tTerm1 j v‖ := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
      _ ≤ ∑' j : ℕ, _ := hs.tsum_le_tsum (fun j => ht1_bd j v (Ioo_subset_Icc_self hv)) hdom1
      _ = tail1 := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hu1_lt1]; dsimp [tail1]; ring
  have hE2_bd : ∀ v ∈ Ioo (-1 : ℝ) 1, |deriv (deriv E_K) v| ≤ tail2 := fun v hv => by
    have hd_eq : deriv (deriv E_K) v = ∑' j : ℕ, tTerm2 j v := by
      have hev : deriv E_K =ᶠ[𝓝 v] fun x => ∑' j : ℕ, tTerm1 j x :=
        Filter.eventually_of_mem (Ioo_mem_nhds hv.1 hv.2) fun x hx => (hEK_d1 x hx).deriv
      rw [hev.deriv_eq, (hEK_d2 v hv).deriv]
    rw [hd_eq]
    have hs : Summable (fun j => ‖tTerm2 j v‖) := hdom2.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ht2_bd j v (Ioo_subset_Icc_self hv)
    calc |∑' j : ℕ, tTerm2 j v| ≤ ∑' j : ℕ, ‖tTerm2 j v‖ := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
      _ ≤ ∑' j : ℕ, _ := hs.tsum_le_tsum (fun j => ht2_bd j v (Ioo_subset_Icc_self hv)) hdom2
      _ = tail2 := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hu2_lt1]; dsimp [tail2]; ring
  -- Express `D v := S_K v - P v = ∑_{j<K} b_j T_{2j}(v)` and bound `|b_0| ≤ eta`, `|b_j| ≤ 2 eta`
  set eta := eta_node + tail0
  let pCoeff : ℕ → ℝ := fun j => if j = 0 then (cs.getD 0 0 : ℝ) / (cScale : ℝ) else (cs.getD j 0 : ℝ) / (cScale : ℝ)
  let sCoeff : ℕ → ℝ := fun j => if j = 0 then c 0 else 2 * c (2 * j)
  let b : ℕ → ℝ := fun j => sCoeff j - pCoeff j
  let D : ℝ → ℝ := fun v => S_K v - P v
  have hD_eq : ∀ v : ℝ, D v = ∑ j ∈ Finset.range K, b j * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v := fun v => by
    have hSK : S_K v = ∑ j ∈ Finset.range K, sCoeff j * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v := by
      have hsp : Finset.range K = insert 0 (Finset.Ico 1 K) := by ext j; simp; omega
      rw [hsp, Finset.sum_insert (by simp)]; dsimp [S_K, sCoeff]
      simp only [ite_true, mul_zero, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one]
      congr 1; refine Finset.sum_congr rfl fun j hj => by
        rw [ite_eq_right (by have := (Finset.mem_Ico.mp hj).1; omega)]
    have hP : P v = ∑ j ∈ Finset.range K, pCoeff j * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v := by
      dsimp [P, evalEvenChebR, pCoeff]; rw [← hlen, list_range_sum_eq_finset_sum]
      exact Finset.sum_congr rfl fun j _ => by split_ifs with hj <;> simp [hj]
    rw [show D v = S_K v - P v from rfl, hSK, hP, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by dsimp [b]; ring
  have hD_node : ∀ i : ℕ, i < K → |D (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))))| ≤ eta := fun i hi => by
    set vi := Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))
    have hvi_mem : vi ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hD_val : D vi = (H vi - P vi) - E_K vi := by have := hdecomp vi hvi_mem; dsimp [D]; linarith
    rw [hD_val]
    exact (abs_sub _ _).trans (add_le_add (hnodes i hi) (hE0_bd vi hvi_mem))
  have hb_bd : ∀ j : ℕ, j < K → |b j| ≤ (if j = 0 then eta else 2 * eta) := fun j hj => by
    have hproj : ∑ i ∈ Finset.range K,
        D (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) *
          Real.cos ((2 * (j : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) =
        b j * (if j = 0 then (K : ℝ) else (K : ℝ) / 2) := by
      simp_rw [hD_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ m ∈ Finset.range K,
          ∑ i ∈ Finset.range K, b m * (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval
              (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) *
            Real.cos ((2 * (j : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) =
          if m = j then b j * (if j = 0 then (K : ℝ) else (K : ℝ) / 2) else 0 := fun m hm => by
        rw [show (∑ i ∈ Finset.range K, b m * (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval
                (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) *
              Real.cos ((2 * (j : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))))) =
            b m * ∑ i ∈ Finset.range K,
              Real.cos ((2 * (m : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) *
              Real.cos ((2 * (j : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.Chebyshev.T_real_cos]; push_cast; ring]
        rw [discrete_even_cheb_ortho hK (Finset.mem_range.mp hm) hj]
        by_cases h1 : m = j
        · subst h1; simp
        · simp [h1]
      rw [Finset.sum_congr rfl hterm]; simp [Finset.mem_range.mpr hj]
    have hlhs_le : |∑ i ∈ Finset.range K,
        D (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) *
          Real.cos ((2 * (j : ℝ)) * ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))))| ≤ (K : ℝ) * eta := by
      calc _ ≤ ∑ i ∈ Finset.range K, |D _ * Real.cos _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range K, eta := Finset.sum_le_sum fun i hi => by
            rw [abs_mul]; exact (mul_le_mul (hD_node i (Finset.mem_range.mp hi)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        _ = (K : ℝ) * eta := by simp
    rw [hproj, abs_mul] at hlhs_le
    by_cases hj0 : j = 0
    · simp only [hj0, ite_true, abs_of_pos hKpos] at hlhs_le ⊢; nlinarith
    · simp only [hj0, ite_false, abs_of_pos (div_pos hKpos two_pos)] at hlhs_le ⊢; nlinarith
  -- Bounds on `D`, `D'`, `D''` on `[-1, 1]`
  have hD_bd : ∀ v ∈ Icc (-1 : ℝ) 1, |D v| ≤ (2 * (K : ℝ) - 1) * eta := fun v hv => by
    rw [hD_eq]
    calc _ ≤ ∑ j ∈ Finset.range K, |b j * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range K, (if j = 0 then eta else 2 * eta) := Finset.sum_le_sum fun j hj => by
          rw [abs_mul]; exact (mul_le_mul (hb_bd j (Finset.mem_range.mp hj)) (abs_chebyshevT_le_one _ hv) (abs_nonneg _) (by split_ifs <;> positivity)).trans_eq (mul_one _)
      _ = (2 * (K : ℝ) - 1) * eta := by
          have hsp : Finset.range K = insert 0 (Finset.Ico 1 K) := by ext j; simp; omega
          rw [hsp, Finset.sum_insert (by simp), ite_eq_left rfl]
          have hrest : ∑ j ∈ Finset.Ico 1 K, (if j = 0 then eta else 2 * eta) = ((K - 1 : ℕ) : ℝ) * (2 * eta) := by
            rw [Finset.sum_congr rfl fun j hj => ite_eq_right (by have := (Finset.mem_Ico.mp hj).1; omega),
              Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          rw [hrest, Nat.cast_sub hK]; push_cast; ring
  have hD_d1 : ∀ v : ℝ, deriv D v = ∑ j ∈ Finset.Ico 1 K, b j * (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ))).eval v := fun v => by
    have heq : D = fun w => ∑ j ∈ Finset.range K, b j * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w := funext hD_eq
    rw [heq, (HasDerivAt.fun_sum fun j _ => ((Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).hasDerivAt v).const_mul (b j)).deriv]
    have hsp : Finset.range K = insert 0 (Finset.Ico 1 K) := by ext j; simp; omega
    rw [hsp, Finset.sum_insert (by simp)]; simp [Polynomial.Chebyshev.T_zero]
  have hD_d2 : ∀ v : ℝ, deriv (deriv D) v = ∑ j ∈ Finset.Ico 1 K, b j * (Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)))).eval v := fun v => by
    have heq : deriv D = fun w => ∑ j ∈ Finset.Ico 1 K, b j * (Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ))).eval w := funext hD_d1
    rw [heq, (HasDerivAt.fun_sum fun j _ => ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ))).hasDerivAt v).const_mul (b j)).deriv]
  have hD1_bd : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv D v| ≤ (∑ j ∈ Finset.Ico 1 K, 2 * (2 * (j : ℝ)) ^ 2) * eta := fun v hv => by
    rw [hD_d1, Finset.sum_mul]
    calc _ ≤ ∑ j ∈ Finset.Ico 1 K, |b j * (Polynomial.derivative _).eval v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico 1 K, 2 * (2 * (j : ℝ)) ^ 2 * eta := Finset.sum_le_sum fun j hj => by
          have hj1 := (Finset.mem_Ico.mp hj).1; have hjK := (Finset.mem_Ico.mp hj).2
          rw [abs_mul]; have hb := hb_bd j hjK; rw [ite_eq_right (by omega)] at hb
          have hd := abs_deriv_chebyshevT_le (2 * j) hv; push_cast at hd
          exact (mul_le_mul hb hd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hD2_bd : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv (deriv D) v| ≤ (∑ j ∈ Finset.Ico 1 K, 2 * (2 * (j : ℝ)) ^ 2 * ((2 * (j : ℝ)) ^ 2 - 1) / 3) * eta := fun v hv => by
    rw [hD_d2, Finset.sum_mul]
    calc _ ≤ ∑ j ∈ Finset.Ico 1 K, |b j * (Polynomial.derivative (Polynomial.derivative _)).eval v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico 1 K, 2 * (2 * (j : ℝ)) ^ 2 * ((2 * (j : ℝ)) ^ 2 - 1) / 3 * eta := Finset.sum_le_sum fun j hj => by
          have hj1 := (Finset.mem_Ico.mp hj).1; have hjK := (Finset.mem_Ico.mp hj).2
          rw [abs_mul]; have hb := hb_bd j hjK; rw [ite_eq_right (by omega)] at hb
          have hd := abs_deriv2_chebyshevT_le (2 * j) v hv; push_cast at hd
          exact (mul_le_mul hb hd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  -- Smoothness of `H - P` on `ℝ` to extend derivative bounds from `Ioo (-1) 1` to `Icc (-1) 1`
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H := by
    have he : H = fun t : ℝ => (H0HatC lam ((Om0 : ℂ) * (t : ℂ))).re := by
      ext t; dsimp [H]; rw [show (Om0 : ℂ) * (t : ℂ) = ((Om0 * t : ℝ) : ℂ) by push_cast; ring, H0HatC_ofReal, Complex.ofReal_re]
    rw [he]
    have hc : ContDiff ℂ (⊤ : ℕ∞) (fun z : ℂ => H0HatC lam ((Om0 : ℂ) * z)) :=
      ((H0HatC_differentiable hlam).comp (differentiable_id.const_mul (Om0 : ℂ))).contDiff
    have hr' : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => H0HatC lam ((Om0 : ℂ) * (t : ℂ))) :=
      (hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
    exact Complex.reCLM.contDiff.comp hr'
  have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P := by
    have he : P = fun w => ∑ j ∈ Finset.range cs.length, ((cs.getD j 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w := by
      ext w; exact list_range_sum_eq_finset_sum cs.length _
    rw [he]; exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_eval_poly _)
  have hD_smooth : ContDiff ℝ (⊤ : ℕ∞) D := by
    have he : D = fun w => (c 0 + ∑ j ∈ Finset.Ico 1 K, (2 * c (2 * j)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w) - P w := rfl
    rw [he]; exact (contDiff_const.add (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_eval_poly _))).sub hP_smooth
  have hHP_eq_on : ∀ v ∈ Ioo (-1 : ℝ) 1, H v - P v = E_K v + D v := fun v hv => by
    have := hdecomp v (Ioo_subset_Icc_self hv); dsimp [D]; linarith
  have h1_ioo : ∀ v ∈ Ioo (-1 : ℝ) 1, |deriv H v - deriv P v| ≤ e1 := fun v hv => by
    have hev : (fun x => H x - P x) =ᶠ[𝓝 v] (fun x => E_K x + D x) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hv.1 hv.2) hHP_eq_on
    have hdH := (hH_smooth.differentiable (by simp) v).hasDerivAt
    have hdP := (hP_smooth.differentiable (by simp) v).hasDerivAt
    have hdD := (hD_smooth.differentiable (by simp) v).hasDerivAt
    have hdE := (hEK_d1 v hv).differentiableAt.hasDerivAt
    have heq := (hdH.sub hdP).deriv.symm.trans (hev.deriv_eq.trans (hdE.add hdD).deriv)
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add (hE1_bd v hv) (hD1_bd v (Ioo_subset_Icc_self hv))).trans he1)
  have h2_ioo : ∀ v ∈ Ioo (-1 : ℝ) 1, |deriv (deriv H) v - deriv (deriv P) v| ≤ e2 := fun v hv => by
    have hev1 : (fun x => deriv H x - deriv P x) =ᶠ[𝓝 v] (fun x => deriv E_K x + deriv D x) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hv.1 hv.2) fun x hx => by
        have hev0 : (fun y => H y - P y) =ᶠ[𝓝 x] (fun y => E_K y + D y) :=
          Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hHP_eq_on
        exact ((hH_smooth.differentiable (by simp) x).hasDerivAt.sub (hP_smooth.differentiable (by simp) x).hasDerivAt).deriv.symm.trans
          (hev0.deriv_eq.trans ((hEK_d1 x hx).differentiableAt.hasDerivAt.add (hD_smooth.differentiable (by simp) x).hasDerivAt).deriv)
    have hd1H := ((contDiff_infty_deriv hH_smooth).differentiable (by simp) v).hasDerivAt
    have hd1P := ((contDiff_infty_deriv hP_smooth).differentiable (by simp) v).hasDerivAt
    have hd1D := ((contDiff_infty_deriv hD_smooth).differentiable (by simp) v).hasDerivAt
    have hd1E : HasDerivAt (deriv E_K) (deriv (deriv E_K) v) v := by
      have hevE : deriv E_K =ᶠ[𝓝 v] fun x => ∑' j : ℕ, tTerm1 j x :=
        Filter.eventually_of_mem (Ioo_mem_nhds hv.1 hv.2) fun x hx => (hEK_d1 x hx).deriv
      have := (hEK_d2 v hv).congr_of_eventuallyEq hevE
      exact this.differentiableAt.hasDerivAt
    have heq := (hd1H.sub hd1P).deriv.symm.trans (hev1.deriv_eq.trans (hd1E.add hd1D).deriv)
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add (hE2_bd v hv) (hD2_bd v (Ioo_subset_Icc_self hv))).trans he2)
  have h1_icc : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv H v - deriv P v| ≤ e1 := fun v hv =>
    closure_minimal (s := Ioo (-1 : ℝ) 1) (fun x hx => h1_ioo x hx)
      (isClosed_le ((hH_smooth.continuous_deriv (by simp)).sub (hP_smooth.continuous_deriv (by simp))).abs continuous_const)
      (by rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])
  have h2_icc : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv (deriv H) v - deriv (deriv P) v| ≤ e2 := fun v hv =>
    closure_minimal (s := Ioo (-1 : ℝ) 1) (fun x hx => h2_ioo x hx)
      (isClosed_le (((contDiff_infty_deriv hH_smooth).continuous_deriv (by simp)).sub
        ((contDiff_infty_deriv hP_smooth).continuous_deriv (by simp))).abs continuous_const)
      (by rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])
  intro v hv
  refine ⟨?_, h1_icc v hv, h2_icc v hv⟩
  have heq : H v - P v = E_K v + D v := by have := hdecomp v hv; dsimp [D]; linarith
  dsimp [H, P] at heq ⊢; rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add (hE0_bd v hv) (hD_bd v hv)).trans he0)


/-! ## 5. Reduction from Global Even-Chebyshev Certificate to `WcExact lam ht ≤ κ_c + C_c2 * ht²` -/

/-- Elementary improper integral bound on the `H0Hat` tail envelope for `u ≥ u0 > √2 λ`:
`∫_{u0}^∞ (Js * cNorm lam / (2 * (u - g0))) * exp(-π (u - g0)²) du ≤ tail(u0) / (2 π (u0 - g0))`. -/
lemma integral_Ioi_H0Hat_tail_le {lam u0 : ℝ} (hlam : 0 < lam) (hu0 : Real.sqrt 2 * lam < u0) :
    let g0 := Real.sqrt 2 * lam
    let a0 := u0 - g0
    let t0 := Js * cNorm lam / (2 * a0) * Real.exp (-Real.pi * a0 ^ 2)
    IntegrableOn (fun u : ℝ => Js * cNorm lam / (2 * (u - g0)) * Real.exp (-Real.pi * (u - g0) ^ 2)) (Ioi u0) ∧
    ∫ u in Ioi u0, Js * cNorm lam / (2 * (u - g0)) * Real.exp (-Real.pi * (u - g0) ^ 2) ≤
      t0 / (2 * Real.pi * a0) := by
  intro g0 a0 t0
  have ha0 : 0 < a0 := sub_pos.mpr hu0
  have hc_pos : 0 < Js * cNorm lam := mul_pos (by
    unfold Js
    have hc_exp : Continuous (fun s : ℝ => Real.exp (2 * Real.pi * s ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
    exact intervalIntegral.integral_pos (by norm_num) hc_exp.continuousOn (fun _ _ => (Real.exp_pos _).le)
      ⟨0, by norm_num, Real.exp_pos _⟩) (cNorm_pos hlam)
  let F : ℝ → ℝ := fun u => -(Js * cNorm lam / (4 * Real.pi * a0 ^ 2)) * Real.exp (-Real.pi * (u - g0) ^ 2)
  let F' : ℝ → ℝ := fun u => (Js * cNorm lam / (2 * Real.pi * a0 ^ 2)) * (Real.pi * (u - g0)) * Real.exp (-Real.pi * (u - g0) ^ 2)
  have hderiv : ∀ u ∈ Ici u0, HasDerivAt F (F' u) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => -Real.pi * (x - g0) ^ 2) (-2 * Real.pi * (u - g0)) u :=
      ((((hasDerivAt_id u).sub_const g0).pow 2).const_mul (-Real.pi)).congr_deriv (by dsimp only [id]; ring)
    exact ((Real.hasDerivAt_exp _).comp u h1).const_mul _ |>.congr_deriv (by dsimp [F']; field_simp [Real.pi_ne_zero, ha0.ne']; ring)
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ => -Real.pi * (u - g0) ^ 2) atTop atBot := by
      have h1 : Tendsto (fun u : ℝ => u - g0) atTop atTop := tendsto_atTop_add_const_right atTop (-g0) tendsto_id
      have h2 : Tendsto (fun u : ℝ => (u - g0) ^ 2) atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h1
      exact h2.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
    simpa [F] using (Real.tendsto_exp_atBot.comp hlin).const_mul (-(Js * cNorm lam / (4 * Real.pi * a0 ^ 2)))
  have hF'_nn : ∀ u ∈ Ioi u0, 0 ≤ F' u := fun u hu => by
    have : 0 < u - g0 := by linarith [hu.out]
    dsimp [F']; positivity
  have hF'_int : IntegrableOn F' (Ioi u0) := by
    have h := (integrable_exp_neg_mul_sq Real.pi_pos).comp_sub_right g0
    have hlin := (integrable_mul_exp_neg_mul_sq Real.pi_pos).comp_sub_right g0
    have h1 : Integrable (fun u : ℝ => (Js * cNorm lam / (2 * a0 ^ 2)) * ((u - g0) * Real.exp (-Real.pi * (u - g0) ^ 2))) :=
      hlin.const_mul _
    exact (h1.congr (Eventually.of_forall fun u => by dsimp [F']; field_simp [Real.pi_ne_zero, ha0.ne'])).integrableOn
  have hF'_eval : ∫ u in Ioi u0, F' u = t0 / (2 * Real.pi * a0) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int hF_tend, zero_sub]
    dsimp [F, t0, a0]; field_simp [Real.pi_ne_zero, ha0.ne']; ring
  have hle : ∀ u ∈ Ioi u0, Js * cNorm lam / (2 * (u - g0)) * Real.exp (-Real.pi * (u - g0) ^ 2) ≤ F' u := fun u hu => by
    have h1 : a0 ≤ u - g0 := by linarith [hu.out]
    have h2 : 0 < u - g0 := lt_of_lt_of_le ha0 h1
    have hfac : 1 / (2 * (u - g0)) ≤ (u - g0) / (2 * a0 ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hc_pos.le) (Real.exp_pos (-Real.pi * (u - g0) ^ 2)).le
    refine he.trans_eq' (by ring) |>.trans_eq ?_
    dsimp [F']; field_simp [Real.pi_ne_zero, ha0.ne']
  have htail_int : IntegrableOn (fun u : ℝ => Js * cNorm lam / (2 * (u - g0)) * Real.exp (-Real.pi * (u - g0) ^ 2)) (Ioi u0) := by
    refine hF'_int.mono' ?_ (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun u hu => by
      have : 0 < u - g0 := by linarith [Set.mem_Ioi.mp hu]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle u hu)
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      fun u hu => ne_of_gt (mul_pos two_pos (by change 0 < u - g0; linarith [hu0, Set.mem_Ioi.mp hu]))).mul
      (Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
  refine ⟨htail_int, ?_⟩
  exact (MeasureTheory.setIntegral_mono_on (μ := volume) htail_int hF'_int measurableSet_Ioi hle).trans_eq hF'_eval

private lemma H0Hat_tail_sum_le {lam u0 ht : ℝ} (hlam : 0 < lam) (hu0_gt : Real.sqrt 2 * lam < u0)
    (hht0 : 0 < ht) (hht1 : ht ≤ 1 / 4) {mLast : ℕ} (hmLast_gt : u0 ≤ ((mLast + 1 : ℕ) : ℝ) * ht) :
    let tailEnv : ℝ → ℝ := fun u =>
      Js * cNorm lam / (2 * (u - Real.sqrt 2 * lam)) * Real.exp (-Real.pi * (u - Real.sqrt 2 * lam) ^ 2)
    Summable (fun k : ℕ => ht * |H0Hat lam (((mLast + 1 + k : ℕ) : ℝ) * ht)|) ∧
    ∑' k : ℕ, ht * |H0Hat lam (((mLast + 1 + k : ℕ) : ℝ) * ht)| ≤
      (1 / 4 : ℝ) * tailEnv u0 + tailEnv u0 / (2 * Real.pi * (u0 - Real.sqrt 2 * lam)) := by
  intro tailEnv
  have hJs_nn : 0 ≤ Js := by
    unfold Js; exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (Real.exp_pos _).le
  have hc_nn : 0 ≤ Js * cNorm lam := mul_nonneg hJs_nn (cNorm_pos hlam).le
  have htail_nn : ∀ u : ℝ, u0 ≤ u → 0 ≤ tailEnv u := fun u hu => by
    have : 0 < u - Real.sqrt 2 * lam := by linarith
    dsimp [tailEnv]; positivity
  have htail_anti : AntitoneOn tailEnv (Ici u0) := fun x hx y hy hxy => by
    have hx' : 0 < x - Real.sqrt 2 * lam := by linarith [Set.mem_Ici.mp hx]
    have hy' : 0 < y - Real.sqrt 2 * lam := by linarith [Set.mem_Ici.mp hy]
    have h1 : Js * cNorm lam / (2 * (y - Real.sqrt 2 * lam)) ≤ Js * cNorm lam / (2 * (x - Real.sqrt 2 * lam)) :=
      div_le_div_of_nonneg_left hc_nn (by positivity) (by linarith)
    have h2 : Real.exp (-Real.pi * (y - Real.sqrt 2 * lam) ^ 2) ≤ Real.exp (-Real.pi * (x - Real.sqrt 2 * lam) ^ 2) :=
      Real.exp_le_exp.mpr (by
        have hsq : (x - Real.sqrt 2 * lam) ^ 2 ≤ (y - Real.sqrt 2 * lam) ^ 2 := by nlinarith
        nlinarith [Real.pi_pos])
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg hc_nn (by positivity))
  have hcont_seg : ∀ a b : ℝ, u0 ≤ a → a ≤ b → IntervalIntegrable tailEnv volume a b := fun a b ha hab =>
    ContinuousOn.intervalIntegrable_of_Icc hab <|
      (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        fun u hu => ne_of_gt (mul_pos two_pos (by change 0 < u - Real.sqrt 2 * lam; linarith [hu.1, ha, hu0_gt]))).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
  have ⟨htail_int, htail_int_le⟩ := integral_Ioi_H0Hat_tail_le hlam hu0_gt
  have hpt_bd : ∀ k : ℕ, ht * |H0Hat lam (((mLast + 1 + k : ℕ) : ℝ) * ht)| ≤
      ht * tailEnv (((mLast + 1 + k : ℕ) : ℝ) * ht) := fun k => by
    have h1 : ((mLast + 1 : ℕ) : ℝ) * ht ≤ ((mLast + 1 + k : ℕ) : ℝ) * ht :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (mLast + 1) k) hht0.le
    have harg : u0 ≤ ((mLast + 1 + k : ℕ) : ℝ) * ht := hmLast_gt.trans h1
    have harg_pos : 0 < ((mLast + 1 + k : ℕ) : ℝ) * ht :=
      lt_of_lt_of_le (lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg 2) hlam.le) hu0_gt) harg
    have hgt : Real.sqrt 2 * lam < |((mLast + 1 + k : ℕ) : ℝ) * ht| := by
      rw [abs_of_pos harg_pos]; exact lt_of_lt_of_le hu0_gt harg
    refine mul_le_mul_of_nonneg_left ?_ hht0.le
    have := abs_H0Hat_tail_le hlam hgt
    rwa [abs_of_pos harg_pos] at this
  have hstep_int : ∀ k : ℕ, ht * tailEnv (((mLast + 1 + (k + 1) : ℕ) : ℝ) * ht) ≤
      ∫ u in (((mLast + 1 + k : ℕ) : ℝ) * ht)..(((mLast + 1 + (k + 1) : ℕ) : ℝ) * ht), tailEnv u := fun k => by
    set a := ((mLast + 1 + k : ℕ) : ℝ) * ht
    set b := ((mLast + 1 + (k + 1) : ℕ) : ℝ) * ht
    have hba : b - a = ht := by dsimp [a, b]; push_cast; ring
    have ha_ge : u0 ≤ a := hmLast_gt.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (mLast + 1) k) hht0.le)
    calc ht * tailEnv b = ∫ _u in a..b, tailEnv b := by rw [intervalIntegral.integral_const, smul_eq_mul, hba]
      _ ≤ ∫ u in a..b, tailEnv u := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hcont_seg a b ha_ge (by linarith)) fun u hu => htail_anti (Set.mem_Ici.mpr (ha_ge.trans hu.1)) (Set.mem_Ici.mpr (by linarith [ha_ge, hba, hht0])) hu.2
  have htail_tail_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, ht * tailEnv (((mLast + 1 + (k + 1) : ℕ) : ℝ) * ht) ≤
      ∫ u in Ioi u0, tailEnv u := fun N => by
    calc _ ≤ ∑ k ∈ Finset.range N, ∫ u in (((mLast + 1 + k : ℕ) : ℝ) * ht)..(((mLast + 1 + (k + 1) : ℕ) : ℝ) * ht), tailEnv u :=
          Finset.sum_le_sum fun k _ => hstep_int k
      _ = ∫ u in (((mLast + 1 : ℕ) : ℝ) * ht)..(((mLast + 1 + N : ℕ) : ℝ) * ht), tailEnv u := by
          induction N with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
              (hcont_seg _ _ hmLast_gt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (mLast + 1) m) hht0.le))
              (hcont_seg _ _ (hmLast_gt.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (mLast + 1) m) hht0.le))
                (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (mLast + 1 + m)) hht0.le))]
      _ ≤ ∫ u in Ioi u0, tailEnv u := by
          rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (mLast + 1) N) hht0.le)]
          exact MeasureTheory.setIntegral_mono_set htail_int
            (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun u hu => htail_nn u (Set.mem_Ioi.mp hu).le)
            (Eventually.of_forall fun u hu => Set.mem_Ioi.mpr (lt_of_le_of_lt hmLast_gt hu.1))
  have hsm_env : Summable fun k : ℕ => ht * tailEnv (((mLast + 1 + (k + 1) : ℕ) : ℝ) * ht) :=
    summable_of_sum_range_le (fun k => mul_nonneg hht0.le (htail_nn _
      (hmLast_gt.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (mLast + 1) (k + 1)) hht0.le)))) htail_tail_le
  have hsm_env0 : Summable fun k : ℕ => ht * tailEnv (((mLast + 1 + k : ℕ) : ℝ) * ht) :=
    (summable_nat_add_iff 1).mp (hsm_env.congr fun _ => rfl)
  have hsm_f : Summable fun k : ℕ => ht * |H0Hat lam (((mLast + 1 + k : ℕ) : ℝ) * ht)| :=
    hsm_env0.of_nonneg_of_le (fun _ => by positivity) hpt_bd
  have h0_le : ht * tailEnv (((mLast + 1 : ℕ) : ℝ) * ht) ≤ (1 / 4 : ℝ) * tailEnv u0 :=
    mul_le_mul hht1 (htail_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hmLast_gt) hmLast_gt)
      (htail_nn _ hmLast_gt) (by norm_num)
  have hsum_tail : ∑' k : ℕ, ht * tailEnv (((mLast + 1 + (k + 1) : ℕ) : ℝ) * ht) ≤ tailEnv u0 / (2 * Real.pi * (u0 - Real.sqrt 2 * lam)) :=
    (hsm_env.tsum_le_of_sum_range_le htail_tail_le).trans htail_int_le
  refine ⟨hsm_f, ?_⟩
  calc _ ≤ ∑' k : ℕ, ht * tailEnv (((mLast + 1 + k : ℕ) : ℝ) * ht) := hsm_f.tsum_le_tsum hpt_bd hsm_env0
    _ = ht * tailEnv (((mLast + 1 : ℕ) : ℝ) * ht) + ∑' k : ℕ, ht * tailEnv (((mLast + 1 + (k + 1) : ℕ) : ℝ) * ht) :=
        (hsm_env0.sum_add_tsum_nat_add 1).symm.trans (by simp [Finset.sum_range_one])
    _ ≤ _ := add_le_add h0_le hsum_tail

private lemma Js_nonneg : 0 ≤ Js := by
  unfold Js
  exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (Real.exp_pos _).le

private lemma H0Hat_even (lam om : ℝ) : H0Hat lam (-om) = H0Hat lam om := by
  unfold H0Hat
  refine congrArg (Real.pi * cNorm lam * ·) ?_
  have hn := intervalIntegral.integral_comp_neg
    (f := fun eta : ℝ => Real.exp (-Real.pi * (om - eta) ^ 2) * SKernel (eta - 2 * om))
    (a := -(Real.sqrt 2 * lam)) (b := Real.sqrt 2 * lam)
  simp only [neg_neg] at hn
  rw [← hn]
  refine intervalIntegral.integral_congr fun eta _ => ?_
  have hSc : ∀ α : ℝ, SKernel (-α) = SKernel α := fun α => by
    unfold SKernel
    refine intervalIntegral.integral_congr fun s _ => by rw [mul_neg, neg_mul, Real.cos_neg]
  rw [show -om - eta = -(om - -eta) by ring, neg_sq,
    show eta - 2 * -om = -(-eta - 2 * om) by ring, hSc]

private lemma sum_Icc_midpoint_integrals {g : ℝ → ℝ} (hg : Continuous g) (ht : ℝ) (N : ℕ) :
    (∫ t in (0 : ℝ)..(ht / 2), g t) +
      ∑ m ∈ Finset.Icc 1 N, ∫ t in ((m : ℝ) * ht - ht / 2)..((m : ℝ) * ht + ht / 2), g t =
    ∫ t in (0 : ℝ)..(((N : ℝ) + 1 / 2) * ht), g t := by
  induction N with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, add_zero,
      Nat.cast_zero, zero_add, show (1 / 2 : ℝ) * ht = ht / 2 by ring]
  | succ k ih =>
    have hico : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by ext m; simp; omega
    rw [hico, Finset.sum_insert (by simp), add_left_comm, ih, add_comm]
    rw [show ((k + 1 : ℕ) : ℝ) * ht - ht / 2 = ((k : ℝ) + 1 / 2) * ht by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) * ht + ht / 2 = (((k + 1 : ℕ) : ℝ) + 1 / 2) * ht by push_cast; ring]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma cheb_sum_Iabs_le {lam Om0 ht e0 I0_ub : ℝ} {mLast : ℕ} {P : ℝ → ℝ}
    (hOm0_pos : 0 < Om0) (hht0 : 0 < ht) (hmLast_le : ((mLast : ℝ) + 1 / 2) * ht ≤ Om0)
    (hf_cont : Continuous (fun t => H0Hat lam t)) (hP_cont : Continuous P)
    (happrox0 : ∀ v ∈ Icc (-1 : ℝ) 1, |H0Hat lam (Om0 * v) - P v| ≤ e0)
    (hI0 : ∫ v in (0 : ℝ)..1, |P v| ≤ I0_ub) :
    (∫ t in (-ht / 2)..(ht / 2), |H0Hat lam t|) +
      2 * ∑ m ∈ Finset.Icc 1 mLast, ∫ t in ((m : ℝ) * ht - ht / 2)..((m : ℝ) * ht + ht / 2), |H0Hat lam t| ≤
    2 * Om0 * (I0_ub + e0) := by
  let f : ℝ → ℝ := fun t => H0Hat lam t
  let H : ℝ → ℝ := fun v => H0Hat lam (Om0 * v)
  have hev_0 : ∫ t in (-ht / 2)..(ht / 2), |f t| = 2 * ∫ t in (0 : ℝ)..(ht / 2), |f t| := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hf_cont.abs).intervalIntegrable (-ht / 2) 0)
      ((hf_cont.abs).intervalIntegrable 0 (ht / 2))).symm
    have hneg := intervalIntegral.integral_comp_neg (f := fun t => |f t|) (a := (0 : ℝ)) (b := ht / 2)
    simp only [neg_zero, f, H0Hat_even] at hneg
    rw [show -(ht / 2) = -ht / 2 by ring] at hneg; linarith only [hsp, hneg]
  rw [hev_0, ← mul_add, sum_Icc_midpoint_integrals hf_cont.abs ht mLast]
  have hm_nn : 0 ≤ ((mLast : ℝ) + 1 / 2) * ht :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg mLast) (by norm_num)) hht0.le
  have hle_Om0 : ∫ t in (0 : ℝ)..(((mLast : ℝ) + 1 / 2) * ht), |f t| ≤ ∫ t in (0 : ℝ)..Om0, |f t| :=
    intervalIntegral.integral_mono_interval le_rfl hm_nn hmLast_le
      (Eventually.of_forall fun _ => abs_nonneg _) ((hf_cont.abs).intervalIntegrable _ _)
  have hcv : ∫ t in (0 : ℝ)..Om0, |f t| = Om0 * ∫ v in (0 : ℝ)..1, |H v| := by
    have hch := intervalIntegral.integral_comp_mul_left (fun t => |f t|) hOm0_pos.ne' (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hch
    have h1 := congrArg (Om0 * ·) hch
    simp only [← mul_assoc, mul_inv_cancel₀ hOm0_pos.ne', one_mul] at h1
    exact h1.symm
  have hH_I0 : ∫ v in (0 : ℝ)..1, |H v| ≤ I0_ub + e0 := by
    have hH_cont : Continuous H := hf_cont.comp (continuous_const.mul continuous_id)
    calc _ ≤ ∫ v in (0 : ℝ)..1, (|P v| + e0) := intervalIntegral.integral_mono_on zero_le_one
          (hH_cont.abs.intervalIntegrable 0 1) ((hP_cont.abs.add continuous_const).intervalIntegrable 0 1)
          fun v hv => by
            have h := happrox0 v ⟨by linarith only [hv.1], hv.2⟩
            have htri := abs_add_le (H v - P v) (P v)
            rw [sub_add_cancel] at htri
            linarith only [htri, h]
      _ = (∫ v in (0 : ℝ)..1, |P v|) + e0 := by
            rw [intervalIntegral.integral_add (hP_cont.abs.intervalIntegrable 0 1) intervalIntegrable_const]
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      _ ≤ I0_ub + e0 := add_le_add hI0 le_rfl
  linarith only [mul_le_mul_of_nonneg_left hH_I0 hOm0_pos.le, hle_Om0, hcv]

private lemma cheb_sum_I2_le {lam Om0 ht e2 I2_ub : ℝ} {mLast : ℕ} {P : ℝ → ℝ}
    (hOm0_pos : 0 < Om0) (hht0 : 0 < ht) (hmLast_le : ((mLast : ℝ) + 1 / 2) * ht ≤ Om0)
    (hf_d1 : ∀ t : ℝ, HasDerivAt (fun x => H0Hat lam x) (deriv (fun x => H0Hat lam x) t) t)
    (hf_d2 : ∀ t : ℝ, HasDerivAt (deriv (fun x => H0Hat lam x)) (deriv (deriv (fun x => H0Hat lam x)) t) t)
    (hf_cont2 : Continuous (deriv (deriv (fun t => H0Hat lam t))))
    (hH_d2 : ∀ v : ℝ, deriv (deriv (fun u => H0Hat lam (Om0 * u))) v = Om0 ^ 2 * deriv (deriv (fun t => H0Hat lam t)) (Om0 * v))
    (hP_cont2 : Continuous (deriv (deriv P)))
    (happrox2 : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv (deriv (fun u => H0Hat lam (Om0 * u))) v - deriv (deriv P) v| ≤ e2)
    (hI2 : ∫ v in (0 : ℝ)..1, |deriv (deriv P) v| ≤ I2_ub) :
    (∫ t in (-ht / 2)..(ht / 2), |deriv (deriv (fun t => H0Hat lam t)) t|) +
      2 * ∑ m ∈ Finset.Icc 1 mLast, ∫ t in ((m : ℝ) * ht - ht / 2)..((m : ℝ) * ht + ht / 2), |deriv (deriv (fun t => H0Hat lam t)) t| ≤
    (2 / Om0) * (I2_ub + e2) := by
  let f : ℝ → ℝ := fun t => H0Hat lam t
  let H : ℝ → ℝ := fun v => H0Hat lam (Om0 * v)
  have hf2_even : ∀ t : ℝ, deriv (deriv f) (-t) = deriv (deriv f) t := fun t => by
    have hd1_odd : ∀ u : ℝ, deriv f (-u) = -deriv f u := fun u => by
      have h1 := (hf_d1 (-u)).comp u (hasDerivAt_id u).neg
      change HasDerivAt (fun x => f (-x)) (deriv f (-u) * -1) u at h1
      have heq : (fun x => f (-x)) = f := funext fun x => H0Hat_even lam x
      rw [heq] at h1; linarith only [h1.unique (hf_d1 u)]
    have h2 := (hf_d2 (-t)).comp t (hasDerivAt_id t).neg
    change HasDerivAt (fun x => deriv f (-x)) (deriv (deriv f) (-t) * -1) t at h2
    have heq2 : (fun x => deriv f (-x)) = fun x => -deriv f x := funext hd1_odd
    rw [heq2] at h2; linarith only [h2.unique (hf_d2 t).neg]
  have hev_0 : ∫ t in (-ht / 2)..(ht / 2), |deriv (deriv f) t| = 2 * ∫ t in (0 : ℝ)..(ht / 2), |deriv (deriv f) t| := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hf_cont2.abs).intervalIntegrable (-ht / 2) 0)
      ((hf_cont2.abs).intervalIntegrable 0 (ht / 2))).symm
    have hneg := intervalIntegral.integral_comp_neg (f := fun t => |deriv (deriv f) t|) (a := (0 : ℝ)) (b := ht / 2)
    simp only [neg_zero, hf2_even] at hneg
    rw [show -(ht / 2) = -ht / 2 by ring] at hneg; linarith only [hsp, hneg]
  rw [hev_0, ← mul_add, sum_Icc_midpoint_integrals hf_cont2.abs ht mLast]
  have hm_nn : 0 ≤ ((mLast : ℝ) + 1 / 2) * ht :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg mLast) (by norm_num)) hht0.le
  have hle_Om0 : ∫ t in (0 : ℝ)..(((mLast : ℝ) + 1 / 2) * ht), |deriv (deriv f) t| ≤ ∫ t in (0 : ℝ)..Om0, |deriv (deriv f) t| :=
    intervalIntegral.integral_mono_interval le_rfl hm_nn hmLast_le
      (Eventually.of_forall fun _ => abs_nonneg _) ((hf_cont2.abs).intervalIntegrable _ _)
  have hcv : ∫ t in (0 : ℝ)..Om0, |deriv (deriv f) t| = (1 / Om0) * ∫ v in (0 : ℝ)..1, |deriv (deriv H) v| := by
    have hch := intervalIntegral.integral_comp_mul_left (fun t => |deriv (deriv f) t|) hOm0_pos.ne' (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hch
    have h1 := congrArg (Om0 * ·) hch
    simp only [← mul_assoc, mul_inv_cancel₀ hOm0_pos.ne', one_mul] at h1
    rw [← h1]
    have hpt : ∀ v : ℝ, |deriv (deriv H) v| = Om0 ^ 2 * |deriv (deriv f) (Om0 * v)| := fun v => by
      rw [hH_d2, abs_mul, abs_of_pos (sq_pos_of_pos hOm0_pos)]
    simp_rw [hpt]; rw [intervalIntegral.integral_const_mul]; field_simp [hOm0_pos.ne']
  have hH2_I : ∫ v in (0 : ℝ)..1, |deriv (deriv H) v| ≤ I2_ub + e2 := by
    have hH2_cont : Continuous (deriv (deriv H)) := by
      have heq : deriv (deriv H) = fun v => Om0 ^ 2 * deriv (deriv f) (Om0 * v) := funext hH_d2
      rw [heq]; exact continuous_const.mul (hf_cont2.comp (continuous_const.mul continuous_id))
    calc _ ≤ ∫ v in (0 : ℝ)..1, (|deriv (deriv P) v| + e2) := intervalIntegral.integral_mono_on zero_le_one
          (hH2_cont.abs.intervalIntegrable 0 1) ((hP_cont2.abs.add continuous_const).intervalIntegrable 0 1)
          fun v hv => by
            have h := happrox2 v ⟨by linarith only [hv.1], hv.2⟩
            have htri := abs_add_le (deriv (deriv H) v - deriv (deriv P) v) (deriv (deriv P) v)
            rw [sub_add_cancel] at htri
            linarith only [htri, h]
      _ = (∫ v in (0 : ℝ)..1, |deriv (deriv P) v|) + e2 := by
            rw [intervalIntegral.integral_add (hP_cont2.abs.intervalIntegrable 0 1) intervalIntegrable_const]
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      _ ≤ I2_ub + e2 := add_le_add hI2 le_rfl
  have hmul2 := mul_le_mul_of_nonneg_left hH2_I (by positivity : 0 ≤ 2 / Om0)
  linarith only [hmul2, hle_Om0, hcv, show 2 * ((1 / Om0) * ∫ v in (0 : ℝ)..1, |deriv (deriv H) v|) = (2 / Om0) * ∫ v in (0 : ℝ)..1, |deriv (deriv H) v| by ring]

private lemma cheb_sum_zbins_le {Om0 ht e2 M2_sum delta : ℝ} {mLast : ℕ}
    {P : ℝ → ℝ} {zs m2s : List ℝ}
    {isZeroBin : ℕ → Prop} [DecidablePred isZeroBin] {binZeroIdx : ℕ → ℕ}
    (hOm0_pos : 0 < Om0) (he2_nn : 0 ≤ e2) (hdelta_pos : 0 < delta)
    (hzs_lo : ∀ z ∈ zs, 1 / (8 * Om0) + delta < z)
    (hzs_hi : ∀ z ∈ zs, z + delta < 1)
    (hm2_len : m2s.length = zs.length)
    (hm2_le : ∀ i < zs.length, ∀ v ∈ Icc (max 0 (zs.getD i 0 - delta - 1 / (4 * Om0))) (min 1 (zs.getD i 0 + delta + 1 / (4 * Om0))),
      |deriv (deriv P) v| ≤ m2s.getD i 0)
    (hm2_sum : m2s.sum ≤ M2_sum)
    (hbin_inj : ∀ m1 m2 : ℕ, isZeroBin m1 → isZeroBin m2 → binZeroIdx m1 = binZeroIdx m2 → m1 = m2)
    (hbin_lt : ∀ m : ℕ, isZeroBin m → binZeroIdx m < zs.length) :
    ∑ m ∈ Finset.Icc 1 mLast,
      (if isZeroBin m then (7 / 96 : ℝ) * ((m2s.getD (binZeroIdx m) 0 + e2) / Om0 ^ 2) * ht ^ 2 else 0) ≤
    (7 / 96 : ℝ) * (M2_sum / Om0 ^ 2 + (zs.length : ℝ) * e2 / Om0 ^ 2) * ht ^ 2 := by
  have hm2_nn : ∀ i : ℕ, i < zs.length → 0 ≤ m2s.getD i 0 := fun i hi => by
    set hz := zs.getD i 0
    have hzmem : hz ∈ zs := by
      rw [show hz = zs[i] by exact List.getD_eq_getElem zs 0 hi]
      exact List.getElem_mem hi
    have hsub : hz ∈ Icc (max 0 (hz - delta - 1 / (4 * Om0))) (min 1 (hz + delta + 1 / (4 * Om0))) :=
      ⟨max_le (by linarith only [hzs_lo hz hzmem, show (0 : ℝ) < 1 / (8 * Om0) by positivity, hdelta_pos])
         (by linarith only [show (0 : ℝ) < 1 / (4 * Om0) by positivity, hdelta_pos]),
       le_min (by linarith only [hzs_hi hz hzmem, hdelta_pos])
         (by linarith only [show (0 : ℝ) < 1 / (4 * Om0) by positivity, hdelta_pos])⟩
    exact (abs_nonneg _).trans (hm2_le i hi hz hsub)
  let Zset := (Finset.Icc 1 mLast).filter isZeroBin
  have hfilt : ∑ m ∈ Finset.Icc 1 mLast,
      (if isZeroBin m then (7 / 96 : ℝ) * ((m2s.getD (binZeroIdx m) 0 + e2) / Om0 ^ 2) * ht ^ 2 else 0) =
      ((7 / 96 : ℝ) * ht ^ 2 / Om0 ^ 2) * ∑ m ∈ Zset, (m2s.getD (binZeroIdx m) 0 + e2) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [hfilt]
  have hmap_le : ∑ m ∈ Zset, (m2s.getD (binZeroIdx m) 0 + e2) ≤
      ∑ i ∈ Finset.range zs.length, (m2s.getD i 0 + e2) := by
    rw [← Finset.sum_image (f := fun i => m2s.getD i 0 + e2) (g := binZeroIdx) (fun m1 hm1 m2 hm2 heq =>
      hbin_inj m1 m2 (Finset.mem_filter.mp hm1).2 (Finset.mem_filter.mp hm2).2 heq)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i hi _ => add_nonneg (hm2_nn i (Finset.mem_range.mp hi)) he2_nn)
    rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
    exact Finset.mem_range.mpr (hbin_lt m (Finset.mem_filter.mp hm).2)
  have hsum_m2 : ∑ i ∈ Finset.range zs.length, (m2s.getD i 0 + e2) = m2s.sum + (zs.length : ℝ) * e2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; congr 1
    rw [← hm2_len]
    have : ∀ l : List ℝ, ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := fun l => by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]
        exact congrArg (x + ·) ih
    exact this m2s
  have htot : ∑ m ∈ Zset, (m2s.getD (binZeroIdx m) 0 + e2) ≤ M2_sum + (zs.length : ℝ) * e2 :=
    hmap_le.trans (hsum_m2.le.trans (add_le_add hm2_sum le_rfl))
  calc _ ≤ ((7 / 96 : ℝ) * ht ^ 2 / Om0 ^ 2) * (M2_sum + (zs.length : ℝ) * e2) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by ring

private lemma cheb_unique_zeros {lam Om0 delta e0 e1 : ℝ} {P : ℝ → ℝ} {zs : List ℝ}
    (hOm0_pos : 0 < Om0) (hOm0 : 2 ≤ Om0) (hdelta_pos : 0 < delta)
    (hf_d1 : ∀ t : ℝ, HasDerivAt (fun x => H0Hat lam x) (deriv (fun x => H0Hat lam x) t) t)
    (hH_d1 : ∀ v : ℝ, deriv (fun u => H0Hat lam (Om0 * u)) v = Om0 * deriv (fun t => H0Hat lam t) (Om0 * v))
    (happrox : ∀ v ∈ Icc (-1 : ℝ) 1,
      |H0Hat lam (Om0 * v) - P v| ≤ e0 ∧
      |deriv (fun u => H0Hat lam (Om0 * u)) v - deriv P v| ≤ e1)
    (hzs_lo : ∀ z ∈ zs, 1 / (8 * Om0) + delta < z)
    (hzs_hi : ∀ z ∈ zs, z + delta < 1)
    (hzero_mono : ∀ z ∈ zs,
      (P (z - delta) < -e0 ∧ e0 < P (z + delta) ∧ ∀ v ∈ Icc (z - delta) (z + delta), e1 < deriv P v) ∨
      (e0 < P (z - delta) ∧ P (z + delta) < -e0 ∧ ∀ v ∈ Icc (z - delta) (z + delta), deriv P v < -e1))
    (hgap_sign : ∀ v ∈ Icc (0 : ℝ) 1, (∀ z ∈ zs, v ∉ Ioo (z - delta) (z + delta)) → e0 < |P v|) :
    ∃ zstar : ℕ → ℝ,
      (∀ i, i < zs.length → zstar i ∈ Icc (zs.getD i 0 - delta) (zs.getD i 0 + delta) ∧ H0Hat lam (Om0 * zstar i) = 0) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, H0Hat lam (Om0 * v) = 0 → ∃ i, i < zs.length ∧ v = zstar i) := by
  let H : ℝ → ℝ := fun v => H0Hat lam (Om0 * v)
  have hex_unique : ∀ i : ℕ, i < zs.length →
      ∃! zstar : ℝ, zstar ∈ Icc (zs.getD i 0 - delta) (zs.getD i 0 + delta) ∧ H zstar = 0 := fun i hi => by
    set z := zs.getD i 0
    have hzmem : z ∈ zs := by
      rw [show z = zs[i] by exact List.getD_eq_getElem zs 0 hi]
      exact List.getElem_mem hi
    have hsub : Icc (z - delta) (z + delta) ⊆ Icc (-1 : ℝ) 1 := fun v hv =>
      ⟨by linarith only [hzs_lo z hzmem, hv.1, show (0 : ℝ) < 1 / (8 * Om0) by positivity],
       by linarith only [hzs_hi z hzmem, hv.2]⟩
    have hH_d1_pos : ∀ v : ℝ, HasDerivAt H (deriv H v) v := fun v =>
      ((hf_d1 (Om0 * v)).comp v ((hasDerivAt_id v).const_mul Om0)).congr_deriv (by rw [hH_d1]; ring)
    rcases hzero_mono z hzmem with ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩
    · have hHa : H (z - delta) < 0 := by linarith only [ha, (abs_le.mp (happrox _ (hsub ⟨le_rfl, by linarith only [hdelta_pos]⟩)).1).2]
      have hHb : 0 < H (z + delta) := by linarith only [hb, (abs_le.mp (happrox _ (hsub ⟨by linarith only [hdelta_pos], le_rfl⟩)).1).1]
      have hmono : StrictMonoOn H (Icc (z - delta) (z + delta)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun v _ => (hH_d1_pos v).continuousAt.continuousWithinAt)
          fun v hv => by
            have hvI : v ∈ Icc (z - delta) (z + delta) := interior_subset hv
            linarith only [hd v hvI, (abs_le.mp (happrox v (hsub hvI)).2).1]
      obtain ⟨zstar, hzI, hHz⟩ := intermediate_value_Icc (by linarith only [hdelta_pos] : z - delta ≤ z + delta)
        (fun v _ => (hH_d1_pos v).continuousAt.continuousWithinAt) ⟨hHa.le, hHb.le⟩
      exact ⟨zstar, ⟨hzI, hHz⟩, fun w ⟨hwI, hHw⟩ => hmono.injOn hwI hzI (by rw [hHw, hHz])⟩
    · have hHa : 0 < H (z - delta) := by linarith only [ha, (abs_le.mp (happrox _ (hsub ⟨le_rfl, by linarith only [hdelta_pos]⟩)).1).1]
      have hHb : H (z + delta) < 0 := by linarith only [hb, (abs_le.mp (happrox _ (hsub ⟨by linarith only [hdelta_pos], le_rfl⟩)).1).2]
      have hanti : StrictAntiOn H (Icc (z - delta) (z + delta)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun v _ => (hH_d1_pos v).continuousAt.continuousWithinAt)
          fun v hv => by
            have hvI : v ∈ Icc (z - delta) (z + delta) := interior_subset hv
            linarith only [hd v hvI, (abs_le.mp (happrox v (hsub hvI)).2).2]
      obtain ⟨zstar, hzI, hHz⟩ := intermediate_value_Icc' (by linarith only [hdelta_pos] : z - delta ≤ z + delta)
        (fun v _ => (hH_d1_pos v).continuousAt.continuousWithinAt) ⟨hHb.le, hHa.le⟩
      exact ⟨zstar, ⟨hzI, hHz⟩, fun w ⟨hwI, hHw⟩ => hanti.injOn hwI hzI (by rw [hHw, hHz])⟩
  let zstar : ℕ → ℝ := fun i => if h : i < zs.length then (hex_unique i h).choose else 0
  refine ⟨zstar, fun i hi => by simp only [zstar, hi, dite_true]; exact (hex_unique i hi).choose_spec.1,
    fun v hv hHv => ?_⟩
  by_cases hgap : ∀ z ∈ zs, v ∉ Ioo (z - delta) (z + delta)
  · have h1 := hgap_sign v hv hgap
    have h2 := (happrox v ⟨by linarith only [hv.1], hv.2⟩).1
    rw [hHv, zero_sub, abs_neg] at h2; linarith only [h1, h2]
  · push Not at hgap
    obtain ⟨z, hz, hv_ioo⟩ := hgap
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    refine ⟨i, hi, ?_⟩
    have heq := (hex_unique i hi).choose_spec.2 v ⟨by
      have : zs.getD i 0 = zs[i] := List.getD_eq_getElem zs 0 hi
      rw [this]; exact ⟨hv_ioo.1.le, hv_ioo.2.le⟩, hHv⟩
    have hchoose : zstar i = (hex_unique i hi).choose := by simp only [zstar, hi, dite_true]
    exact heq.trans hchoose.symm

/-- Abstract `WcExact` bound from a global even-Chebyshev certificate on `[-Om0, Om0]`
plus strict monotonicity around each bracketed zero and constant sign on each gap interval. -/
theorem WcExact_le_of_cheb {lam Om0 : ℝ} (hlam : 0 < lam) (hOm0 : 2 ≤ Om0)
    (hOm0_gt : Real.sqrt 2 * lam + 1 / 4 < Om0)
    {cs : List Int} {cScale : ℕ} {e0 e1 e2 M3 delta : ℝ}
    (he0_nn : 0 ≤ e0) (he1_nn : 0 ≤ e1) (he2_nn : 0 ≤ e2) (hM3_nn : 0 ≤ M3) (hdelta_pos : 0 < delta)
    (happrox : ∀ v ∈ Icc (-1 : ℝ) 1,
      |H0Hat lam (Om0 * v) - evalEvenChebR cs cScale v| ≤ e0 ∧
      |deriv (fun u => H0Hat lam (Om0 * u)) v - deriv (evalEvenChebR cs cScale) v| ≤ e1 ∧
      |deriv (deriv (fun u => H0Hat lam (Om0 * u))) v - deriv (deriv (evalEvenChebR cs cScale)) v| ≤ e2)
    {zs : List ℝ} (hzs_sorted : zs.Pairwise (fun a b => a + 2 * delta + 1 / (4 * Om0) < b))
    (hzs_lo : ∀ z ∈ zs, 1 / (8 * Om0) + delta < z)
    (hzs_hi : ∀ z ∈ zs, z + delta < 1)
    (hzero_mono : ∀ z ∈ zs,
      (evalEvenChebR cs cScale (z - delta) < -e0 ∧ e0 < evalEvenChebR cs cScale (z + delta) ∧
        ∀ v ∈ Icc (z - delta) (z + delta), e1 < deriv (evalEvenChebR cs cScale) v) ∨
      (e0 < evalEvenChebR cs cScale (z - delta) ∧ evalEvenChebR cs cScale (z + delta) < -e0 ∧
        ∀ v ∈ Icc (z - delta) (z + delta), deriv (evalEvenChebR cs cScale) v < -e1))
    (hgap_sign : ∀ v ∈ Icc (0 : ℝ) 1, (∀ z ∈ zs, v ∉ Ioo (z - delta) (z + delta)) →
      e0 < |evalEvenChebR cs cScale v|)
    (h0_pos : e0 < evalEvenChebR cs cScale 0)
    {I0_ub I2_ub M2_sum kappa_c C_c2 : ℝ}
    (hI0 : ∫ v in (0 : ℝ)..1, |evalEvenChebR cs cScale v| ≤ I0_ub)
    (hI2 : ∫ v in (0 : ℝ)..1, |deriv (deriv (evalEvenChebR cs cScale)) v| ≤ I2_ub)
    {m2s : List ℝ} (hm2_len : m2s.length = zs.length)
    (hm2_le : ∀ i : ℕ, i < zs.length →
      let z := zs.getD i 0
      ∀ v ∈ Icc (max 0 (z - delta - 1 / (4 * Om0))) (min 1 (z + delta + 1 / (4 * Om0))),
        |deriv (deriv (evalEvenChebR cs cScale)) v| ≤ m2s.getD i 0)
    (hm2_sum : m2s.sum ≤ M2_sum)
    (hkappa : let u0 := Om0 - 1 / 8
      let t0 := Js * cNorm lam / (2 * (u0 - Real.sqrt 2 * lam)) * Real.exp (-Real.pi * (u0 - Real.sqrt 2 * lam) ^ 2)
      2 * Om0 * (I0_ub + e0) + 2 * ((1 / 4 : ℝ) * t0 + t0 / (2 * Real.pi * (u0 - Real.sqrt 2 * lam))) ≤ kappa_c)
    (hCc2 : (1 / (4 * Om0)) * I2_ub + e2 / (2 * Om0) +
      2 * (7 / 96 : ℝ) * (M2_sum / Om0 ^ 2 + (zs.length : ℝ) * e2 / Om0 ^ 2) ≤ C_c2) :
    ∀ ht : ℝ, 0 < ht → ht ≤ 1 / 4 → WcExact lam ht ≤ kappa_c + C_c2 * ht ^ 2 := by
  have hOm0_pos : 0 < Om0 := by linarith
  let H : ℝ → ℝ := fun v => H0Hat lam (Om0 * v)
  let f : ℝ → ℝ := fun t => H0Hat lam t
  let P : ℝ → ℝ := evalEvenChebR cs cScale
  -- Smoothness of `f` and chain-rule derivative relations with `H`.
  have hfC_diff : Differentiable ℂ (H0HatC lam) := H0HatC_differentiable hlam
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    have heq : f = fun t : ℝ => (H0HatC lam (t : ℂ)).re := by
      ext t; simp [f, H0HatC_ofReal]
    rw [heq]; exact Complex.reCLM.contDiff.comp ((hfC_diff.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff)
  have hf_d1 : ∀ t : ℝ, HasDerivAt f (deriv f t) t := fun t =>
    (hf_smooth.differentiable (by simp) t).hasDerivAt
  have hf_d2 : ∀ t : ℝ, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t =>
    ((contDiff_infty_deriv hf_smooth).differentiable (by simp) t).hasDerivAt
  have hf_cont2 : Continuous (deriv (deriv f)) :=
    (contDiff_infty_deriv hf_smooth).continuous_deriv (by simp)
  have hH_d1 : ∀ v : ℝ, deriv H v = Om0 * deriv f (Om0 * v) := fun v =>
    (((hf_d1 (Om0 * v)).comp v ((hasDerivAt_id v).const_mul Om0)).congr_deriv (by ring)).deriv
  have hH_d2 : ∀ v : ℝ, deriv (deriv H) v = Om0 ^ 2 * deriv (deriv f) (Om0 * v) := fun v => by
    have heq : deriv H = fun u => Om0 * deriv f (Om0 * u) := funext hH_d1
    rw [heq]
    exact ((((hf_d2 (Om0 * v)).comp v ((hasDerivAt_id v).const_mul Om0)).const_mul Om0).congr_deriv (by ring)).deriv
  have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P := by
    have heq : P = fun w => ∑ j ∈ Finset.range cs.length,
        ((cs.getD j 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w := by
      ext w; exact list_range_sum_eq_finset_sum cs.length _
    rw [heq]; exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_eval_poly _)
  have hP_cont2 : Continuous (deriv (deriv P)) :=
    (contDiff_infty_deriv hP_smooth).continuous_deriv (by simp)
  -- Each zero bracket `[z_i - delta, z_i + delta]` contains a UNIQUE zero `z*_i` of `H`.
  obtain ⟨zstar, hzstar_mem, hH_zero_iff⟩ := cheb_unique_zeros hOm0_pos hOm0 hdelta_pos hf_d1 hH_d1
    (fun v hv => ⟨(happrox v hv).1, (happrox v hv).2.1⟩) hzs_lo hzs_hi hzero_mono hgap_sign
  -- Tail envelope definition for `u ≥ u0 = Om0 - 1/8`.
  set u0 : ℝ := Om0 - 1 / 8
  have hu0_gt : Real.sqrt 2 * lam < u0 := by dsimp [u0]; linarith only [hOm0_gt]
  let tailEnv : ℝ → ℝ := fun u =>
    Js * cNorm lam / (2 * (u - Real.sqrt 2 * lam)) * Real.exp (-Real.pi * (u - Real.sqrt 2 * lam) ^ 2)
  intro ht hht0 hht1
  -- Split `ℤ` at `mLast = ⌊(Om0 - ht/2) / ht⌋`.
  set mLast : ℕ := Nat.floor ((Om0 - ht / 2) / ht)
  have hOm0_m_nn : 0 ≤ (Om0 - ht / 2) / ht := div_nonneg (by linarith) hht0.le
  have hmLast_le : ((mLast : ℝ) + 1 / 2) * ht ≤ Om0 := by
    have := Nat.floor_le hOm0_m_nn
    have hmul := (le_div_iff₀ hht0).mp this
    linarith
  have hmLast_gt : Om0 - ht / 2 < ((mLast + 1 : ℕ) : ℝ) * ht := by
    have := Nat.lt_floor_add_one ((Om0 - ht / 2) / ht)
    have hmul := (div_lt_iff₀ hht0).mp this
    push_cast; linarith
  have ⟨hsm_f, htail_sum_le⟩ :
      Summable (fun k : ℕ => ht * |f (((mLast + 1 + k : ℕ) : ℝ) * ht)|) ∧
      ∑' k : ℕ, ht * |f (((mLast + 1 + k : ℕ) : ℝ) * ht)| ≤
        (1 / 4 : ℝ) * tailEnv u0 + tailEnv u0 / (2 * Real.pi * (u0 - Real.sqrt 2 * lam)) :=
    H0Hat_tail_sum_le hlam hu0_gt hht0 hht1 (by dsimp [u0]; linarith [hmLast_gt, hht1])
  -- Summability of `ht * |f (m * ht)|` over `ℤ` and even split into core + tail.
  have hsum_pos_all : Summable fun k : ℕ => ht * |f ((k : ℝ) * ht)| := by
    have hcongr : (fun k : ℕ => ht * |f (((mLast + 1 + k : ℕ) : ℝ) * ht)|) =
        (fun k : ℕ => ht * |f (((k + (mLast + 1) : ℕ) : ℝ) * ht)|) :=
      funext fun k => by rw [Nat.add_comm]
    exact (summable_nat_add_iff (mLast + 1)).mp (hcongr ▸ hsm_f)
  have hsum_Z : Summable fun m : ℤ => ht * |f ((m : ℝ) * ht)| :=
    Summable.of_nat_of_neg
      (hsum_pos_all.congr fun k => by simp only [Int.cast_natCast])
      (hsum_pos_all.congr fun k => by simp only [Int.cast_neg, Int.cast_natCast, neg_mul, f, H0Hat_even])
  have hWc_eq : WcExact lam ht = ht * |f 0| + 2 * ∑ m ∈ Finset.Icc 1 mLast, ht * |f ((m : ℝ) * ht)| +
      2 * ∑' k : ℕ, ht * |f (((mLast + 1 + k : ℕ) : ℝ) * ht)| := by
    unfold WcExact
    rw [tsum_int_eq_zero_add_tsum_pnat hsum_Z]
    have hpos_eq : (∑' n : ℕ+, ht * |f ((((n : ℕ) : ℤ) : ℝ) * ht)|) = ∑' n : ℕ+, ht * |f (((n : ℕ) : ℝ) * ht)| :=
      tsum_congr fun n => by simp only [Int.cast_natCast]
    have hneg_eq : (∑' n : ℕ+, ht * |f (((-(n : ℕ) : ℤ) : ℝ) * ht)|) = ∑' n : ℕ+, ht * |f (((n : ℕ) : ℝ) * ht)| :=
      tsum_congr fun n => by simp only [Int.cast_neg, Int.cast_natCast, neg_mul, f, H0Hat_even]
    have h0_eq : ht * |f (((0 : ℤ) : ℝ) * ht)| = ht * |f 0| := by simp only [Int.cast_zero, zero_mul]
    rw [h0_eq, hpos_eq, hneg_eq, add_assoc, ← two_mul, show (∑' n : ℕ+, ht * |f (((n : ℕ) : ℝ) * ht)|) = ∑' k : ℕ, ht * |f (((k + 1 : ℕ) : ℝ) * ht)| from
      (Equiv.pnatEquivNat.symm.tsum_eq fun n : ℕ+ => ht * |f (((n : ℕ) : ℝ) * ht)|).symm]
    have hsplit_nat : (∑' k : ℕ, ht * |f (((k + 1 : ℕ) : ℝ) * ht)|) =
        (∑ k ∈ Finset.range mLast, ht * |f (((k + 1 : ℕ) : ℝ) * ht)|) +
        ∑' k : ℕ, ht * |f (((k + mLast + 1 : ℕ) : ℝ) * ht)| :=
      (((summable_nat_add_iff 1).mpr hsum_pos_all).sum_add_tsum_nat_add mLast).symm
    have hico : ∑ k ∈ Finset.range mLast, ht * |f (((k + 1 : ℕ) : ℝ) * ht)| = ∑ m ∈ Finset.Icc 1 mLast, ht * |f ((m : ℝ) * ht)| := by
      have he : Finset.Icc 1 mLast = (Finset.range mLast).map ⟨(· + 1), Nat.succ_injective⟩ := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ => ⟨m - 1, by omega, by omega⟩, fun ⟨a, ha, hEq⟩ => by omega⟩
      rw [he, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
    have htail_shift : ∑' k : ℕ, ht * |f (((k + mLast + 1 : ℕ) : ℝ) * ht)| = ∑' k : ℕ, ht * |f (((mLast + 1 + k : ℕ) : ℝ) * ht)| :=
      tsum_congr fun k => by rw [show k + mLast + 1 = mLast + 1 + k by omega]
    rw [hsplit_nat, hico, htail_shift]; ring
  -- Bin-by-bin IBP bound on `m = 0` and `1 ≤ m ≤ mLast`.
  have hm0_le : ht * |f 0| - ∫ t in (-ht / 2)..(ht / 2), |f t| ≤
      (ht ^ 2 / 8) * ∫ t in (-ht / 2)..(ht / 2), |deriv (deriv f) t| := by
    have hpos_m0 : ∀ t ∈ Icc (-ht / 2) (ht / 2), 0 ≤ f t := fun t htI => by
      have ht_abs : |t| ≤ ht / 2 := abs_le.mpr ⟨by linarith [htI.1], htI.2⟩
      have hv_mem : |t| / Om0 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hOm0_pos).mpr (by linarith)⟩
      have hno_z : ∀ z ∈ zs, |t| / Om0 ∉ Ioo (z - delta) (z + delta) := fun z hz hmem => by
        have hlo := hzs_lo z hz
        have hle : |t| / Om0 ≤ 1 / (8 * Om0) :=
          (div_le_div_of_nonneg_right (by linarith : |t| ≤ 1 / 8) hOm0_pos.le).trans_eq (by field_simp [hOm0_pos.ne'])
        linarith [hmem.1]
      have hHpos : 0 < H (|t| / Om0) := by
        have hmid_mem : ∀ v ∈ Icc (0 : ℝ) (1 / (8 * Om0)), 0 < H v := fun v hv => by
          have hno : ∀ w ∈ Icc (0 : ℝ) (1 / (8 * Om0)), ∀ z ∈ zs, w ∉ Ioo (z - delta) (z + delta) := fun w hw z hz hmem => by
            linarith [hzs_lo z hz, hw.2, hmem.1]
          have hne : ∀ w ∈ Icc (0 : ℝ) (1 / (8 * Om0)), H w ≠ 0 := fun w hw h0 => by
            have := hgap_sign w ⟨hw.1, by linarith [hw.2, show (1 : ℝ) / (8 * Om0) ≤ 1 by rw [div_le_one (by positivity)]; linarith]⟩ (hno w hw)
            have := (happrox w ⟨by linarith [hw.1], by linarith [hw.2, show (1 : ℝ) / (8 * Om0) ≤ 1 by rw [div_le_one (by positivity)]; linarith]⟩).1
            dsimp only [H] at h0; rw [h0, zero_sub, abs_neg] at this; linarith
          by_contra hnp; push Not at hnp
          have hH0 : 0 < H 0 := by
            have := (abs_le.mp (happrox 0 (by norm_num)).1).1; linarith [h0_pos]
          obtain ⟨w, hwI, hHw⟩ := intermediate_value_Icc' hv.1
            (fun u _ => ((hf_d1 (Om0 * u)).comp u ((hasDerivAt_id u).const_mul Om0)).continuousAt.continuousWithinAt)
            ⟨hnp, hH0.le⟩
          exact hne w ⟨hwI.1, hwI.2.trans hv.2⟩ hHw
        exact hmid_mem _ ⟨hv_mem.1, (div_le_div_of_nonneg_right (by linarith : |t| ≤ 1 / 8) hOm0_pos.le).trans_eq (by field_simp [hOm0_pos.ne'])⟩
      have heq_f : f t = H (|t| / Om0) := by
        dsimp [H, f]; rw [mul_div_cancel₀ _ hOm0_pos.ne']
        rcases le_or_gt 0 t with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, H0Hat_even]
      rw [heq_f]; exact hHpos.le
    have h := midpoint_no_zero_ibp_le (c := 0) hht0 (Or.inl (by simpa only [zero_sub, zero_add, neg_div] using hpos_m0)) (fun t _ => hf_d1 t) (fun t _ => hf_d2 t) hf_cont2.continuousOn
    simpa [show (0 : ℝ) - ht / 2 = -ht / 2 by ring, zero_add] using h
  -- Define `zeroBin i` as the unique `m ∈ [1, mLast]` with `Om0 * zstar i ∈ [m*ht - ht/2, m*ht + ht/2)`.
  let isZeroBin : ℕ → Prop := fun m => ∃ i : ℕ, i < zs.length ∧
    ((m : ℝ) - 1 / 2) * ht ≤ Om0 * zstar i ∧ Om0 * zstar i < ((m : ℝ) + 1 / 2) * ht
  let binZeroIdx : ℕ → ℕ := fun m => if h : isZeroBin m then h.choose else 0
  have hbin_inj : ∀ m1 m2 : ℕ, isZeroBin m1 → isZeroBin m2 → binZeroIdx m1 = binZeroIdx m2 → m1 = m2 := by
    intro m1 m2 h1 h2 heq
    have hs1 : ((m1 : ℝ) - 1 / 2) * ht ≤ Om0 * zstar (binZeroIdx m1) ∧ Om0 * zstar (binZeroIdx m1) < ((m1 : ℝ) + 1 / 2) * ht := by
      simp only [binZeroIdx, h1, dite_true]; exact h1.choose_spec.2
    have hs2 : ((m2 : ℝ) - 1 / 2) * ht ≤ Om0 * zstar (binZeroIdx m2) ∧ Om0 * zstar (binZeroIdx m2) < ((m2 : ℝ) + 1 / 2) * ht := by
      simp only [binZeroIdx, h2, dite_true]; exact h2.choose_spec.2
    rw [heq] at hs1
    have hlt1 : (m1 : ℝ) - 1 / 2 < (m2 : ℝ) + 1 / 2 :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hs1.1 hs2.2) hht0.le
    have hlt2 : (m2 : ℝ) - 1 / 2 < (m1 : ℝ) + 1 / 2 :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hs2.1 hs1.2) hht0.le
    have h1' : (m1 : ℝ) < (m2 : ℝ) + 1 := by linarith
    have h2' : (m2 : ℝ) < (m1 : ℝ) + 1 := by linarith
    have : m1 < m2 + 1 := by exact_mod_cast h1'
    have : m2 < m1 + 1 := by exact_mod_cast h2'
    omega
  have hbin_le : ∀ m ∈ Finset.Icc 1 mLast,
      ht * |f ((m : ℝ) * ht)| - ∫ t in ((m : ℝ) * ht - ht / 2)..((m : ℝ) * ht + ht / 2), |f t| ≤
        (ht ^ 2 / 8) * (∫ t in ((m : ℝ) * ht - ht / 2)..((m : ℝ) * ht + ht / 2), |deriv (deriv f) t|) +
        (if isZeroBin m then (7 / 96 : ℝ) * ((m2s.getD (binZeroIdx m) 0 + e2) / Om0 ^ 2) * ht ^ 2 else 0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmL : m ≤ mLast := (Finset.mem_Icc.mp hm).2
    have ha_nn : 0 ≤ (m : ℝ) * ht - ht / 2 := by
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have := mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) - 1 / 2 by linarith) hht0.le
      linarith
    have hb_le : (m : ℝ) * ht + ht / 2 ≤ Om0 := by
      have hmLR : (m : ℝ) ≤ (mLast : ℝ) := by exact_mod_cast hmL
      have := mul_le_mul_of_nonneg_right (show (m : ℝ) + 1 / 2 ≤ (mLast : ℝ) + 1 / 2 by linarith) hht0.le
      linarith [hmLast_le]
    have hI2_nn : 0 ≤ (ht ^ 2 / 8) * ∫ t in ((m : ℝ) * ht - ht / 2)..((m : ℝ) * ht + ht / 2), |deriv (deriv f) t| :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _)
    by_cases hz : isZeroBin m
    · simp only [hz, ite_true]
      set i := binZeroIdx m
      have hi : i < zs.length := by simp only [i, binZeroIdx, hz, dite_true]; exact hz.choose_spec.1
      have hzi_in : Om0 * zstar i ∈ Icc ((m : ℝ) * ht - ht / 2) ((m : ℝ) * ht + ht / 2) := by
        have hs : ((m : ℝ) - 1 / 2) * ht ≤ Om0 * zstar i ∧ Om0 * zstar i < ((m : ℝ) + 1 / 2) * ht := by
          simp only [i, binZeroIdx, hz, dite_true]; exact hz.choose_spec.2
        exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have hM2_bin : ∀ t ∈ Icc ((m : ℝ) * ht - ht / 2) ((m : ℝ) * ht + ht / 2),
          |deriv (deriv f) t| ≤ (m2s.getD i 0 + e2) / Om0 ^ 2 := fun t htI => by
        have hvI : t / Om0 ∈ Icc (max 0 (zs.getD i 0 - delta - 1 / (4 * Om0))) (min 1 (zs.getD i 0 + delta + 1 / (4 * Om0))) := by
          have hz_b := (hzstar_mem i hi).1
          have hdist : |t - Om0 * zstar i| ≤ ht := abs_le.mpr ⟨by linarith only [htI.1, hzi_in.2], by linarith only [htI.2, hzi_in.1]⟩
          have hd_v : |t / Om0 - zstar i| ≤ 1 / (4 * Om0) := by
            have : t / Om0 - zstar i = (t - Om0 * zstar i) / Om0 := by field_simp [hOm0_pos.ne']
            rw [this, abs_div, abs_of_pos hOm0_pos]
            calc |t - Om0 * zstar i| / Om0 ≤ ht / Om0 := div_le_div_of_nonneg_right hdist hOm0_pos.le
              _ ≤ (1 / 4) / Om0 := div_le_div_of_nonneg_right hht1 hOm0_pos.le
              _ = 1 / (4 * Om0) := by ring
          exact ⟨max_le (div_nonneg (ha_nn.trans htI.1) hOm0_pos.le) (by linarith only [(abs_le.mp hd_v).1, hz_b.1]),
            le_min ((div_le_one hOm0_pos).mpr (htI.2.trans hb_le)) (by linarith only [(abs_le.mp hd_v).2, hz_b.2])⟩
        have hv1 : t / Om0 ∈ Icc (-1 : ℝ) 1 := ⟨le_trans (by norm_num) (div_nonneg (ha_nn.trans htI.1) hOm0_pos.le),
          (div_le_one hOm0_pos).mpr (htI.2.trans hb_le)⟩
        have hP2 := hm2_le i hi (t / Om0) hvI
        have hH2_err := (happrox (t / Om0) hv1).2.2
        have hH2_eq := hH_d2 (t / Om0)
        rw [mul_div_cancel₀ _ hOm0_pos.ne'] at hH2_eq
        have hH2_le : |deriv (deriv H) (t / Om0)| ≤ m2s.getD i 0 + e2 := by
          have htri := abs_add_le (deriv (deriv H) (t / Om0) - deriv (deriv P) (t / Om0)) (deriv (deriv P) (t / Om0))
          rw [sub_add_cancel] at htri
          linarith only [htri, hH2_err, hP2]
        rw [hH2_eq, abs_mul, abs_of_pos (sq_pos_of_pos hOm0_pos)] at hH2_le
        exact (le_div_iff₀ (sq_pos_of_pos hOm0_pos)).mpr (by linarith only [hH2_le])
      have hz0 := zero_bin_ibp_le hht0 hht1 hzi_in (hzstar_mem i hi).2
        (fun t _ => hf_d1 t) (fun t _ => hf_d2 t) hf_cont2.continuousOn hM2_bin
      linarith only [hz0, hI2_nn]
    · simp only [hz, ite_false, add_zero]
      have hno_ioo : ∀ t ∈ Ioo ((m : ℝ) * ht - ht / 2) ((m : ℝ) * ht + ht / 2), f t ≠ 0 := fun t htI hft => by
        have hv1 : t / Om0 ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (ha_nn.trans htI.1.le) hOm0_pos.le, (div_le_one hOm0_pos).mpr (htI.2.le.trans hb_le)⟩
        obtain ⟨i, hi, hveq⟩ := hH_zero_iff (t / Om0) hv1 (by simpa [H, mul_div_cancel₀ _ hOm0_pos.ne'] using hft)
        have hteq : t = Om0 * zstar i := by rw [← mul_div_cancel₀ t hOm0_pos.ne', hveq]
        exact hz ⟨i, hi, by linarith only [htI.1, hteq], by linarith only [htI.2, hteq]⟩
      have hsign : (∀ t ∈ Icc ((m : ℝ) * ht - ht / 2) ((m : ℝ) * ht + ht / 2), 0 ≤ f t) ∨
          (∀ t ∈ Icc ((m : ℝ) * ht - ht / 2) ((m : ℝ) * ht + ht / 2), f t ≤ 0) := by
        have hmid_ne : f ((m : ℝ) * ht) ≠ 0 := hno_ioo _ ⟨by linarith only [hht0], by linarith only [hht0]⟩
        rcases lt_or_gt_of_ne hmid_ne with hneg | hpos
        · right; intro t htI
          have hcl : Ioo ((m : ℝ) * ht - ht / 2) ((m : ℝ) * ht + ht / 2) ⊆ {s | f s ≤ 0} := fun s hs => by
            by_contra hsp; change ¬(f s ≤ 0) at hsp; push Not at hsp
            rcases le_total s ((m : ℝ) * ht) with hle | hle
            · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hle (fun x _ => (hf_d1 x).continuousAt.continuousWithinAt) ⟨hneg.le, hsp.le⟩
              exact hno_ioo u ⟨lt_of_lt_of_le hs.1 hu.1, lt_of_le_of_lt hu.2 (by linarith only [hht0])⟩ hu0
            · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hle (fun x _ => (hf_d1 x).continuousAt.continuousWithinAt) ⟨hneg.le, hsp.le⟩
              exact hno_ioo u ⟨lt_of_lt_of_le (by linarith only [hht0]) hu.1, lt_of_le_of_lt hu.2 hs.2⟩ hu0
          have hmem : t ∈ closure (Ioo ((m : ℝ) * ht - ht / 2) ((m : ℝ) * ht + ht / 2)) := by
            rw [closure_Ioo (by linarith only [hht0])]; exact htI
          exact closure_minimal hcl (isClosed_le (hf_smooth.continuous) continuous_const) hmem
        · left; intro t htI
          have hcl : Ioo ((m : ℝ) * ht - ht / 2) ((m : ℝ) * ht + ht / 2) ⊆ {s | 0 ≤ f s} := fun s hs => by
            by_contra hsn; change ¬(0 ≤ f s) at hsn; push Not at hsn
            rcases le_total s ((m : ℝ) * ht) with hle | hle
            · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hle (fun x _ => (hf_d1 x).continuousAt.continuousWithinAt) ⟨hsn.le, hpos.le⟩
              exact hno_ioo u ⟨lt_of_lt_of_le hs.1 hu.1, lt_of_le_of_lt hu.2 (by linarith only [hht0])⟩ hu0
            · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hle (fun x _ => (hf_d1 x).continuousAt.continuousWithinAt) ⟨hsn.le, hpos.le⟩
              exact hno_ioo u ⟨lt_of_lt_of_le (by linarith only [hht0]) hu.1, lt_of_le_of_lt hu.2 hs.2⟩ hu0
          have hmem : t ∈ closure (Ioo ((m : ℝ) * ht - ht / 2) ((m : ℝ) * ht + ht / 2)) := by
            rw [closure_Ioo (by linarith only [hht0])]; exact htI
          exact closure_minimal hcl (isClosed_le continuous_const (hf_smooth.continuous)) hmem
      exact midpoint_no_zero_ibp_le hht0 hsign (fun t _ => hf_d1 t) (fun t _ => hf_d2 t) hf_cont2.continuousOn
  -- Combine `m = 0`, `1 ≤ m ≤ mLast`, and `m ≥ mLast + 1`.
  have hsum_Iabs := cheb_sum_Iabs_le hOm0_pos hht0 hmLast_le hf_smooth.continuous hP_smooth.continuous
    (fun v hv => (happrox v hv).1) hI0
  have hsum_I2 := cheb_sum_I2_le hOm0_pos hht0 hmLast_le hf_d1 hf_d2 hf_cont2 hH_d2 hP_cont2
    (fun v hv => (happrox v hv).2.2) hI2
  have hsum_zbins := cheb_sum_zbins_le (ht := ht) (mLast := mLast) (isZeroBin := isZeroBin) (binZeroIdx := binZeroIdx)
    hOm0_pos he2_nn hdelta_pos hzs_lo hzs_hi hm2_len hm2_le hm2_sum hbin_inj
    (fun m hz => by simp only [binZeroIdx, hz, dite_true]; exact hz.choose_spec.1)
  have hcore_sum := Finset.sum_le_sum hbin_le
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (s := Finset.Icc 1 mLast) (a := ht ^ 2 / 8)] at hcore_sum
  rw [hWc_eq]
  have h2tail := mul_le_mul_of_nonneg_left htail_sum_le two_pos.le
  have hI2_part : (ht ^ 2 / 8) * ((2 / Om0) * (I2_ub + e2)) ≤ ((1 / (4 * Om0)) * I2_ub + e2 / (2 * Om0)) * ht ^ 2 := by
    have he_nn : 0 ≤ ht ^ 2 * e2 / (4 * Om0) := by positivity
    linarith only [he_nn,
      show (ht ^ 2 / 8) * ((2 / Om0) * (I2_ub + e2)) = ((1 / (4 * Om0)) * I2_ub + e2 / (4 * Om0)) * ht ^ 2 by ring,
      show ((1 / (4 * Om0)) * I2_ub + e2 / (2 * Om0)) * ht ^ 2 - ((1 / (4 * Om0)) * I2_ub + e2 / (4 * Om0)) * ht ^ 2 = ht ^ 2 * e2 / (4 * Om0) by ring]
  have hI2_mul := mul_le_mul_of_nonneg_left hsum_I2 (by positivity : 0 ≤ ht ^ 2 / 8)
  have hCc2_mul := mul_le_mul_of_nonneg_left hCc2 (sq_nonneg ht)
  dsimp only [tailEnv] at h2tail
  dsimp only at hkappa
  linarith only [hkappa, hsum_Iabs, hI2_mul, hsum_zbins, hm0_le, hcore_sum, h2tail, hI2_part, hCc2_mul]


/-! ## 6. Wrapping-Free Pure-Kernel `decide` Checkers & Certificates (`λ = 1.00`, `λ = 0.35`) -/

def checkH0NodeFast (S lift : Nat) (pairs : List (Int × Int)) (J mExp nExp K : Nat)
    (Om0I g0I cN_I : Ivl) (cs : List Int) (cScale : Nat) (tolS : Int) (i : Nat) : Bool :=
  let piI := ivlPi S
  let θI := (piI.mulInt (2 * i + 1)).divNat (4 * K)
  let vI := (ivlSinCos S 4 10 θI).2
  let omI := Ivl.mul S Om0I vI
  let qI := ivlEvalH0Hat S lift pairs jsTbl22Ivls J piI g0I omI mExp nExp
  let hI := Ivl.mul S (Ivl.mul S piI cN_I) qI
  let pI := ivlEvalChebStep S cs cScale 2 vI
  (hI.sub pI).abs.hi ≤ tolS

def checkSignLeavesFast (S : Nat) (cs d1 d2 : List Int) (cScale : Nat) (M3 e0S : Int)
    (leaves : List (Int × Int × Int)) : Bool :=
  leaves.all fun (a8, b8, sgn) =>
    let mid8 := (a8 + b8) / 2
    let h8 := if (a8 + b8) % 2 == 0 then b8 - a8 else b8 - a8 + 2
    let vI := Ivl.ofRat S mid8 (10 ^ 8)
    let hI := Ivl.ofRat S h8 (2 * 10 ^ 8)
    let p0 := ivlEvalChebStep S cs cScale 2 vI
    let p1 := ivlEvalChebStep S d1 (2 * cScale) 1 vI
    let p2 := ivlEvalChebStep S d2 (4 * cScale) 1 vI
    let m2loc := p2.abs.add (hI.mulInt M3)
    let lb := (p0.mulInt sgn).sub (Ivl.mul S p1.abs hI) |>.sub ((Ivl.mul S m2loc (Ivl.sq S hI)).divNat 2)
    e0S < lb.lo

def checkSignCover (gaps : List (Int × Int × Int)) (leaves : List (Int × Int × Int)) : Bool :=
  let rec go : Int → Int → Int → List (Int × Int × Int) → Bool × List (Int × Int × Int)
    | cur, hi, sgn, ls =>
      if cur == hi then (true, ls)
      else match ls with
        | [] => (false, [])
        | (a, b, s) :: rest =>
          if a == cur && a < b && b ≤ hi && s == sgn then go b hi sgn rest
          else (false, [])
  let (ok, rem) := gaps.foldl (fun (acc : Bool × List (Int × Int × Int)) g =>
    if !acc.1 then (false, [])
    else go g.1 g.2.1 g.2.2 acc.2) (true, leaves)
  ok && rem.isEmpty

def checkZeroBracketFast (S : Nat) (cs d1 d2 : List Int) (cScale : Nat) (M3 e0S e1S : Int)
    (z6 delta6 sgnD : Int) : Bool :=
  let aI := Ivl.ofRat S (z6 - delta6) (10 ^ 6)
  let bI := Ivl.ofRat S (z6 + delta6) (10 ^ 6)
  let zI := Ivl.ofRat S z6 (10 ^ 6)
  let dI := Ivl.ofRat S delta6 (10 ^ 6)
  let pa := ivlEvalChebStep S cs cScale 2 aI
  let pb := ivlEvalChebStep S cs cScale 2 bI
  let p1z := ivlEvalChebStep S d1 (2 * cScale) 1 zI
  let p2z := ivlEvalChebStep S d2 (4 * cScale) 1 zI
  let m2loc := p2z.abs.add (dI.mulInt M3)
  let d1_lb := (p1z.mulInt sgnD).sub (Ivl.mul S m2loc dI)
  e0S < (pa.mulInt (-sgnD)).lo && e0S < (pb.mulInt sgnD).lo && e1S < d1_lb.lo

def checkI0BoundFast (S : Nat) (cs d1 d2 : List Int) (cScale : Nat) (M3 : Int)
    (zs6 : List Int) (delta6 : Int) (I0_ubS : Int) : Bool :=
  let pts := [0] ++ zs6.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]
  let rec gapSum : List Int → Ivl → Ivl
    | a :: b :: rest, acc =>
      let Fa := ivlEvenAntiderivFast S cs cScale (Ivl.ofRat S a (10 ^ 6))
      let Fb := ivlEvenAntiderivFast S cs cScale (Ivl.ofRat S b (10 ^ 6))
      gapSum rest (acc.add (Fb.sub Fa).abs)
    | _, acc => acc
  let dI := Ivl.ofRat S delta6 (10 ^ 6)
  let zboxSum := zs6.foldl (fun acc z6 =>
    let zI := Ivl.ofRat S z6 (10 ^ 6)
    let p0 := (ivlEvalChebStep S cs cScale 2 zI).abs
    let p1 := (ivlEvalChebStep S d1 (2 * cScale) 1 zI).abs
    let p2 := (ivlEvalChebStep S d2 (4 * cScale) 1 zI).abs
    let m2loc := p2.add (dI.mulInt M3)
    let mx := p0.add (Ivl.mul S p1 dI) |>.add ((Ivl.mul S m2loc (Ivl.sq S dI)).divNat 2)
    acc.add (Ivl.mul S (dI.mulInt 2) mx)) ⟨0, 0⟩
  (gapSum pts ⟨0, 0⟩ |>.add zboxSum).hi ≤ I0_ubS

def checkI2RangeSum (S : Nat) (d2 : List Int) (cScale : Nat) (N2 loIdx hiIdx : Nat) : Int :=
  ((List.range (hiIdx - loIdx)).foldl (fun (acc : Ivl) k =>
    let idx := loIdx + k
    let vI := Ivl.ofRat S (2 * idx + 1) (2 * N2)
    acc.add (ivlEvalChebStep S d2 (4 * cScale) 1 vI).abs) ⟨0, 0⟩).hi

def checkZeroBinM2Fast (S : Nat) (d2 : List Int) (cScale : Nat) (M3 : Int)
    (loNum hiNum den sub : Nat) (m2UbS : Int) : Bool :=
  (List.range sub).all fun k =>
    let wNum := hiNum - loNum
    let midNum := 2 * sub * loNum + (2 * k + 1) * wNum
    let vI := Ivl.ofRat S midNum (2 * sub * den)
    let hwI := Ivl.ofRat S wNum (2 * sub * den)
    let p2 := (ivlEvalChebStep S d2 (4 * cScale) 1 vI).abs
    (p2.add (Ivl.mul S hwI (Ivl.point M3 S))).hi ≤ m2UbS

def sumAbsList (l : List Int) : Nat := l.foldl (fun acc x => acc + x.natAbs) 0

lemma sumAbsList_spec (l : List Int) :
    (l.map fun x : Int => (x.natAbs : ℝ)).sum = (sumAbsList l : ℝ) := by
  have h : ∀ (xs : List Int) (acc : Nat), xs.foldl (fun a x => a + x.natAbs) acc = acc + (xs.map Int.natAbs).sum := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x rest ih => intro acc; simp [List.foldl_cons, ih, add_assoc]
  unfold sumAbsList; rw [h]; push_cast
  rw [zero_add, List.map_map]
  rfl

/-- Soundness of the global `C³` bound `|deriv^[3] P v| ≤ M3` on `[-1, 1]` from `sumAbsList d3 ≤ M3 * 8 * cScale`. -/
lemma abs_deriv3_evalEvenChebR_le {cs d1 d2 d3 : List Int} {cScale M3 : Nat}
    (hcS : 0 < cScale)
    (hd1 : d1 = chebDerivX2 (evenToFullInt cs))
    (hd2 : d2 = chebDerivX2 d1)
    (hd3 : d3 = chebDerivX2 d2)
    (hsum : sumAbsList d3 ≤ M3 * (8 * cScale)) :
    (∀ v : ℝ, deriv (evalEvenChebR cs cScale) v = evalChebIntR d1 (2 * cScale) v) ∧
    (∀ v : ℝ, deriv (deriv (evalEvenChebR cs cScale)) v = evalChebIntR d2 (4 * cScale) v) ∧
    (∀ v : ℝ, deriv (deriv (deriv (evalEvenChebR cs cScale))) v = evalChebIntR d3 (8 * cScale) v) ∧
    (∀ v ∈ Icc (-1 : ℝ) 1, |evalChebIntR d3 (8 * cScale) v| ≤ (M3 : ℝ)) := by
  have h1 : ∀ v : ℝ, deriv (evalEvenChebR cs cScale) v = evalChebIntR d1 (2 * cScale) v := fun v => by
    rw [hd1]
    have he : evalEvenChebR cs cScale = evalChebIntR (evenToFullInt cs) cScale :=
      funext fun w => (evalChebIntR_evenToFullInt cs cScale w).symm
    rw [he]; exact hasDerivAt_evalChebIntR_chebDerivX2 (evenToFullInt cs) cScale v |>.deriv
  have h2 : ∀ v : ℝ, deriv (deriv (evalEvenChebR cs cScale)) v = evalChebIntR d2 (4 * cScale) v := fun v => by
    rw [funext h1, hd2]
    simpa [mul_assoc, show 2 * (2 * cScale) = 4 * cScale by omega] using
      (hasDerivAt_evalChebIntR_chebDerivX2 d1 (2 * cScale) v).deriv
  have h3 : ∀ v : ℝ, deriv (deriv (deriv (evalEvenChebR cs cScale))) v = evalChebIntR d3 (8 * cScale) v := fun v => by
    rw [funext h2, hd3]
    simpa [mul_assoc, show 2 * (4 * cScale) = 8 * cScale by omega] using
      (hasDerivAt_evalChebIntR_chebDerivX2 d2 (4 * cScale) v).deriv
  have hbd : ∀ v ∈ Icc (-1 : ℝ) 1, |evalChebIntR d3 (8 * cScale) v| ≤ (M3 : ℝ) := fun v hv => by
    unfold evalChebIntR
    have haux : ∀ (l : List Int),
        |((List.range l.length).map fun k => ((l.getD k 0 : ℝ) / ((8 * cScale : ℕ) : ℝ)) *
          (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v).sum| ≤ (l.map fun x : Int => |(x : ℝ)|).sum / ((8 * cScale : ℕ) : ℝ) := by
      intro l
      have hterm : ∀ k : ℕ, |((l.getD k 0 : ℝ) / ((8 * cScale : ℕ) : ℝ)) * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v| ≤
          (|(l.getD k 0 : ℝ)|) / ((8 * cScale : ℕ) : ℝ) := fun k => by
        rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((8 * cScale : ℕ) : ℝ))]
        exact (mul_le_mul_of_nonneg_left (abs_chebyshevT_le_one k hv) (by positivity)).trans_eq (mul_one _)
      have hlist : ∀ (xs : List ℝ), |xs.sum| ≤ (xs.map abs).sum := fun xs => by
        induction xs with | nil => simp | cons a t ih => exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
      refine (hlist _).trans ?_
      rw [List.map_map, show (l.map fun x : Int => |(x : ℝ)|).sum / ((8 * cScale : ℕ) : ℝ) =
          ((List.range l.length).map fun k => |(l.getD k 0 : ℝ)| / ((8 * cScale : ℕ) : ℝ)).sum by
        rw [list_range_sum_eq_finset_sum, ← Finset.sum_div]; congr 1
        have hsum_idx : ∀ (xs : List Int), (xs.map fun x : Int => |(x : ℝ)|).sum =
            ∑ i ∈ Finset.range xs.length, |(xs.getD i 0 : ℝ)| := fun xs => by
          induction xs with
          | nil => simp
          | cons x xs ih =>
            rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
            simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [ih]
        exact hsum_idx l]
      have hmono : ∀ (idxs : List ℕ), (idxs.map fun k => |((l.getD k 0 : ℝ) / ((8 * cScale : ℕ) : ℝ)) * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v|).sum ≤
          (idxs.map fun k => |(l.getD k 0 : ℝ)| / ((8 * cScale : ℕ) : ℝ)).sum := fun idxs => by
        induction idxs with | nil => simp | cons a t ih => exact add_le_add (hterm a) ih
      exact hmono _
    have hsum_eq : (d3.map fun x : Int => |(x : ℝ)|).sum = (sumAbsList d3 : ℝ) := by
      have : ∀ xs : List Int, (xs.map fun x : Int => |(x : ℝ)|).sum = ((xs.foldl (fun a x => a + x.natAbs) 0 : ℕ) : ℝ) := fun xs => by
        have hgo : ∀ (ys : List Int) (acc : Nat), ((ys.foldl (fun a x => a + x.natAbs) acc : ℕ) : ℝ) = (acc : ℝ) + (ys.map fun x : Int => |(x : ℝ)|).sum := fun ys => by
          induction ys with
          | nil => intro acc; simp
          | cons y yt ih =>
            intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ih, Nat.cast_add]
            have habs : (y.natAbs : ℝ) = |(y : ℝ)| := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
            rw [habs]; ring
        simpa using (hgo xs 0).symm
      exact this d3
    refine (haux d3).trans ?_
    rw [hsum_eq, div_le_iff₀ (by positivity : (0 : ℝ) < ((8 * cScale : ℕ) : ℝ))]
    exact_mod_cast hsum
  exact ⟨h1, h2, h3, hbd⟩

/-- Soundness of `checkH0NodeFast` using `ivlEvalH0Hat_sound`. -/
lemma checkH0NodeFast_sound {S S_q lift J mExp nExp K : Nat}
    (hS : 0 < S) (hSq : 0 < S_q) (hcS : 0 < S14) (hlift : S = S_q * lift)
    (hJ : J ≤ 41) (hK : 1 ≤ K) (hKq : 1 ≤ Kq)
    {pairs : List (Int × Int)} {epsLow Wtot : ℝ}
    (hv_mem : ∀ p ∈ (pairs.map fun p => ((p.1 : ℝ) / (S_q : ℝ), (p.2 : ℝ) / (S_q : ℝ))), p.1 ∈ Icc (-1 : ℝ) 1)
    (hw_nn : ∀ p ∈ (pairs.map fun p => ((p.1 : ℝ) / (S_q : ℝ), (p.2 : ℝ) / (S_q : ℝ))), 0 ≤ p.2)
    (hWtot : ((pairs.map fun p => ((p.1 : ℝ) / (S_q : ℝ), (p.2 : ℝ) / (S_q : ℝ))).map fun p => 2 * p.2).sum ≤ Wtot)
    (hepsLow : 0 ≤ epsLow)
    (hexact : ∀ m : ℕ, m < Kq →
      |(∫ v in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval v) -
        ((pairs.map fun p => ((p.1 : ℝ) / (S_q : ℝ), (p.2 : ℝ) / (S_q : ℝ))).map fun p =>
          2 * p.2 * (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval p.1).sum| ≤ epsLow)
    {lam Om0 : ℝ} {Om0I g0I cN_I : Ivl} {cs : List Int} {tolS : Int} {i : Nat}
    (hlam0 : 0 < lam) (hlen : 2 * cs.length ≤ 128)
    (hOm0I : Om0I.Mem S Om0) (hg0I : g0I.Mem S (Real.sqrt 2 * lam)) (hcNI : cN_I.Mem S (cNorm lam))
    (hS_eq : S = S22)
    {r Mstrip quadErr : ℝ} (hr : 0 < r) (hM_nn : 0 ≤ Mstrip)
    (hstrip : ∀ θ : ℝ,
      let g0 := Real.sqrt 2 * lam
      let im := g0 * Real.sinh r
      (19001 / 10000 : ℝ) * Real.exp (Real.pi * im ^ 2 + Real.pi * im) ≤ Mstrip)
    (hquad :
      (Real.sqrt 2 * lam) * (Mstrip * (2 * epsLow +
        2 * (2 + Wtot) * Real.exp (-2 * (Kq : ℝ) * r)) / (1 - Real.exp (-2 * r))) ≤ quadErr)
    (hchk : checkH0NodeFast S lift pairs J mExp nExp K Om0I g0I cN_I cs S14 tolS i = true) :
    let v := Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))
    |H0Hat lam (Om0 * v) - evalEvenChebR cs S14 v| ≤
      (tolS : ℝ) / (S : ℝ) + Real.pi * cNorm lam * quadErr := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hpi := ivlPi_sound hS
  have hθ : (((ivlPi S).mulInt (2 * i + 1)).divNat (4 * K)).Mem S
      ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))) := by
    have h1 := Ivl.mem_divNat hS (by omega : 0 < 4 * K) (Ivl.mem_mulInt hpi (2 * i + 1))
    convert h1 using 1; push_cast; ring
  have hvI := (ivlSinCos_sound hS 4 10 hθ).2
  have homI := Ivl.mem_mul hS hOm0I hvI
  have hjs : ∀ j < J, (jsTbl22Ivls.getD j ⟨0, 0⟩).Mem S
      (∫ s in (-(1 / 2) : ℝ)..(1 / 2), s ^ (2 * j) * Real.exp (2 * Real.pi * s ^ 2)) := fun j hj => by
    subst hS_eq; exact jsTbl22_sound j (by omega)
  have hq_err := ivlEvalH0Hat_sound (mExp := mExp) (nExp := nExp) hS hSq hlift hKq hv_mem hw_nn hWtot hepsLow hexact
    (show J ≤ jsTbl22Ivls.length by rw [show jsTbl22Ivls.length = 41 by decide]; exact hJ)
    hjs hlam0 hpi hg0I homI hr hM_nn hstrip hquad
  set qI := ivlEvalH0Hat S lift pairs jsTbl22Ivls J (ivlPi S) g0I (Ivl.mul S Om0I (ivlSinCos S 4 10 (((ivlPi S).mulInt (2 * i + 1)).divNat (4 * K))).2) mExp nExp
  have hq_mem : (qI.widen (0)).Mem S (∫ eta in (-(Real.sqrt 2 * lam))..(Real.sqrt 2 * lam),
      Real.exp (-Real.pi * (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))) - eta) ^ 2) *
        SKernel (eta - 2 * (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))))) ∨ True := Or.inr trivial
  -- Directly relate `|H0Hat - P|` via `qI` midpoint and half-width:
  have hq_box : (qI.lo : ℝ) / (S : ℝ) - quadErr ≤
      ∫ eta in (-(Real.sqrt 2 * lam))..(Real.sqrt 2 * lam),
        Real.exp (-Real.pi * (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))) - eta) ^ 2) *
          SKernel (eta - 2 * (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))))) ∧
      ∫ eta in (-(Real.sqrt 2 * lam))..(Real.sqrt 2 * lam),
        Real.exp (-Real.pi * (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))) - eta) ^ 2) *
          SKernel (eta - 2 * (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))))) ≤
      (qI.hi : ℝ) / (S : ℝ) + quadErr := by
    have hb := abs_le.mp hq_err
    have hlo_eq : ((qI.lo + qI.hi : ℝ) / (2 * (S : ℝ))) - ((qI.hi - qI.lo : ℝ) / (2 * (S : ℝ))) = (qI.lo : ℝ) / (S : ℝ) := by ring
    have hhi_eq : ((qI.lo + qI.hi : ℝ) / (2 * (S : ℝ))) + ((qI.hi - qI.lo : ℝ) / (2 * (S : ℝ))) = (qI.hi : ℝ) / (S : ℝ) := by ring
    constructor <;> linarith [hb.1, hb.2, hlo_eq, hhi_eq]
  have hpc_mem := Ivl.mem_mul hS hpi hcNI
  have hpc_pos : 0 < Real.pi * cNorm lam := mul_pos Real.pi_pos (cNorm_pos hlam0)
  have hW_nn : 0 ≤ Wtot := (List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    linarith [hw_nn p hp]).trans hWtot
  have hqe_nn : 0 ≤ quadErr := le_trans (by
    have hg0_pos : 0 < Real.sqrt 2 * lam := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hlam0
    have hden : 0 < 1 - Real.exp (-2 * r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    exact mul_nonneg hg0_pos.le (div_nonneg (mul_nonneg hM_nn (by positivity)) hden.le)) hquad
  have hq_lo_le_hi : (qI.lo : ℝ) / (S : ℝ) ≤ (qI.hi : ℝ) / (S : ℝ) := by
    have h_valid_ivl : ∀ (I : Ivl), (∃ x : ℝ, I.Mem S x) → I.lo ≤ I.hi := fun I ⟨x, hx⟩ => by
      have : (I.lo : ℝ) / (S : ℝ) ≤ (I.hi : ℝ) / (S : ℝ) := hx.1.trans hx.2
      have : (I.lo : ℝ) ≤ (I.hi : ℝ) := (div_le_div_iff_of_pos_right hSR).mp this
      exact_mod_cast this
    have h_eval_mem : ∃ x : ℝ, qI.Mem S x := by
      have hSqR : (0 : ℝ) < (S_q : ℝ) := by exact_mod_cast hSq
      have hlift_pos : 0 < lift := by
        by_contra h0; push Not at h0
        have : lift = 0 := by omega
        subst this; simp at hlift; omega
      have hliftR : (lift : ℝ) ≠ 0 := by exact_mod_cast hlift_pos.ne'
      have hfold_mem : ∀ (ps : List (Int × Int)) (accI : Ivl) (acc : ℝ), accI.Mem S acc →
          ∃ y : ℝ, (ps.foldl (fun acc p =>
            let vI : Ivl := ⟨p.1 * (lift : Int), p.1 * (lift : Int)⟩
            let wI : Ivl := ⟨p.2 * (lift : Int), p.2 * (lift : Int)⟩
            let etaI := Ivl.mul S g0I vI
            let uP := (Ivl.mul S Om0I (ivlSinCos S 4 10 (((ivlPi S).mulInt (2 * i + 1)).divNat (4 * K))).2).sub etaI
            let uM := (Ivl.mul S Om0I (ivlSinCos S 4 10 (((ivlPi S).mulInt (2 * i + 1)).divNat (4 * K))).2).add etaI
            let eP := ivlExpNeg S mExp nExp (Ivl.mul S (ivlPi S) (Ivl.sq S uP))
            let eM := ivlExpNeg S mExp nExp (Ivl.mul S (ivlPi S) (Ivl.sq S uM))
            let sP := ivlEvalS S jsTbl22Ivls J (etaI.sub ((Ivl.mul S Om0I (ivlSinCos S 4 10 (((ivlPi S).mulInt (2 * i + 1)).divNat (4 * K))).2).mulInt 2))
            let sM := ivlEvalS S jsTbl22Ivls J (etaI.neg.sub ((Ivl.mul S Om0I (ivlSinCos S 4 10 (((ivlPi S).mulInt (2 * i + 1)).divNat (4 * K))).2).mulInt 2))
            acc.add (Ivl.mul S wI ((Ivl.mul S eP sP).add (Ivl.mul S eM sM)))) accI).Mem S y := by
        intro ps; induction ps with
        | nil => intro accI acc ha; exact ⟨acc, ha⟩
        | cons p rest ih =>
          intro accI acc ha
          have hvP : (⟨p.1 * (lift : Int), p.1 * (lift : Int)⟩ : Ivl).Mem S ((p.1 : ℝ) / (S_q : ℝ)) := by
            have heq : ((p.1 * (lift : Int) : Int) : ℝ) / (S : ℝ) = (p.1 : ℝ) / (S_q : ℝ) := by
              rw [hlift]; push_cast; exact mul_div_mul_right _ _ hliftR
            simp only [Ivl.Mem, heq]; exact ⟨le_rfl, le_rfl⟩
          have hwP : (⟨p.2 * (lift : Int), p.2 * (lift : Int)⟩ : Ivl).Mem S ((p.2 : ℝ) / (S_q : ℝ)) := by
            have heq : ((p.2 * (lift : Int) : Int) : ℝ) / (S : ℝ) = (p.2 : ℝ) / (S_q : ℝ) := by
              rw [hlift]; push_cast; exact mul_div_mul_right _ _ hliftR
            simp only [Ivl.Mem, heq]; exact ⟨le_rfl, le_rfl⟩
          have heta := Ivl.mem_mul hS hg0I hvP
          have huP := Ivl.mem_sub homI heta
          have huM := Ivl.mem_add homI heta
          have heP := ivlExpNeg_sound hS (m := mExp) (n := nExp) (Ivl.mem_mul hS hpi (Ivl.mem_sq hS huP)) (mul_nonneg Real.pi_pos.le (sq_nonneg _))
          have heM := ivlExpNeg_sound hS (m := mExp) (n := nExp) (Ivl.mem_mul hS hpi (Ivl.mem_sq hS huM)) (mul_nonneg Real.pi_pos.le (sq_nonneg _))
          have hJlen' : J ≤ jsTbl22Ivls.length := by rw [show jsTbl22Ivls.length = 41 by decide]; exact hJ
          have hsP := ivlEvalS_sound hS hJlen' hjs (Ivl.mem_sub heta (Ivl.mem_mulInt homI 2))
          have hsM := ivlEvalS_sound hS hJlen' hjs (Ivl.mem_sub (Ivl.mem_neg heta) (Ivl.mem_mulInt homI 2))
          have hstep := Ivl.mem_add ha (Ivl.mem_mul hS hwP (Ivl.mem_add (Ivl.mem_mul hS heP hsP) (Ivl.mem_mul hS heM hsM)))
          exact ih _ _ hstep
      obtain ⟨y, hy⟩ := hfold_mem pairs ⟨0, 0⟩ 0 (by simp [Ivl.Mem])
      exact ⟨_, Ivl.mem_mul hS hg0I hy⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast h_valid_ivl qI h_eval_mem) hSR.le
  have hH_mem : ∃ q0 : ℝ, qI.Mem S q0 ∧
      |(∫ eta in (-(Real.sqrt 2 * lam))..(Real.sqrt 2 * lam),
        Real.exp (-Real.pi * (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))) - eta) ^ 2) *
          SKernel (eta - 2 * (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))))) - q0| ≤ quadErr := by
    set trueQ := ∫ eta in (-(Real.sqrt 2 * lam))..(Real.sqrt 2 * lam),
      Real.exp (-Real.pi * (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))) - eta) ^ 2) *
        SKernel (eta - 2 * (Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))))
    by_cases h1 : trueQ < (qI.lo : ℝ) / (S : ℝ)
    · exact ⟨(qI.lo : ℝ) / (S : ℝ), ⟨le_rfl, hq_lo_le_hi⟩, abs_le.mpr ⟨by linarith [hq_box.1], by linarith [hqe_nn]⟩⟩
    · by_cases h2 : (qI.hi : ℝ) / (S : ℝ) < trueQ
      · exact ⟨(qI.hi : ℝ) / (S : ℝ), ⟨hq_lo_le_hi, le_rfl⟩, abs_le.mpr ⟨by linarith [hqe_nn], by linarith [hq_box.2]⟩⟩
      · exact ⟨trueQ, ⟨le_of_not_gt h1, le_of_not_gt h2⟩, by simp; exact hqe_nn⟩
  obtain ⟨q0, hq0_mem, hq0_err⟩ := hH_mem
  have hhI_mem := Ivl.mem_mul hS hpc_mem hq0_mem
  have hpI_mem := ivlEvalChebStep_sound_even hS hcS cs hlen hvI
  have hsub_mem := Ivl.mem_sub hhI_mem hpI_mem
  have habs_mem := Ivl.mem_abs hS hsub_mem
  unfold checkH0NodeFast at hchk
  have hle_tol : (Ivl.mul S (Ivl.mul S (ivlPi S) cN_I) qI |>.sub (ivlEvalChebStep S cs S14 2 (ivlSinCos S 4 10 (((ivlPi S).mulInt (2 * i + 1)).divNat (4 * K))).2)).abs.hi ≤ tolS := by
    simpa [qI] using of_decide_eq_true hchk
  have hdiff0 : |Real.pi * cNorm lam * q0 - evalEvenChebR cs S14 (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))))| ≤ (tolS : ℝ) / (S : ℝ) :=
    habs_mem.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle_tol) hSR.le)
  unfold H0Hat
  set arg := Om0 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))
  set trueQ := ∫ eta in (-(Real.sqrt 2 * lam))..(Real.sqrt 2 * lam),
    Real.exp (-Real.pi * (arg - eta) ^ 2) * SKernel (eta - 2 * arg)
  have htri := abs_add_le
    (Real.pi * cNorm lam * q0 - evalEvenChebR cs S14 (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))))
    (Real.pi * cNorm lam * (trueQ - q0))
  have heq : (Real.pi * cNorm lam * q0 - evalEvenChebR cs S14 (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ))))) +
      (Real.pi * cNorm lam * (trueQ - q0)) =
      Real.pi * cNorm lam * trueQ - evalEvenChebR cs S14 (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (K : ℝ)))) := by ring
  rw [heq, abs_mul, abs_of_pos hpc_pos] at htri
  exact htri.trans (add_le_add hdiff0 (mul_le_mul_of_nonneg_left hq0_err hpc_pos.le))

/-- Soundness of Taylor-centered sign leaves: for every leaf `(a8, b8, sgn)` passing
`checkSignLeavesFast`, `sgn * P(v) > e0S / S` on ALL `v ∈ [a8 / 10^8, b8 / 10^8]`. -/
lemma checkSignLeavesFast_sound {S cScale : Nat} (hS : 0 < S) (hcS : 0 < cScale)
    {cs d1 d2 : List Int} {M3 : Nat} {e0S : Int} {leaves : List (Int × Int × Int)}
    (hlen : 2 * cs.length ≤ 128) (hd1_len : d1.length ≤ 128) (hd2_len : d2.length ≤ 128)
    (hD1 : ∀ v : ℝ, deriv (evalEvenChebR cs cScale) v = evalChebIntR d1 (2 * cScale) v)
    (hD2 : ∀ v : ℝ, deriv (deriv (evalEvenChebR cs cScale)) v = evalChebIntR d2 (4 * cScale) v)
    (hD3 : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv (deriv (deriv (evalEvenChebR cs cScale))) v| ≤ (M3 : ℝ))
    (hbounds : ∀ l ∈ leaves, 0 ≤ l.1 ∧ l.1 < l.2.1 ∧ l.2.1 ≤ 10 ^ 8 ∧ (l.2.2 = 1 ∨ l.2.2 = -1))
    (hchk : checkSignLeavesFast S cs d1 d2 cScale (M3 : Int) e0S leaves = true) :
    ∀ l ∈ leaves, ∀ v ∈ Icc ((l.1 : ℝ) / 10 ^ 8) ((l.2.1 : ℝ) / 10 ^ 8),
      (e0S : ℝ) / (S : ℝ) < |evalEvenChebR cs cScale v| := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  let P := evalEvenChebR cs cScale
  have hP_sm : ContDiff ℝ ⊤ P := by
    have he : P = fun w => ∑ j ∈ Finset.range cs.length, ((cs.getD j 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w := by
      ext w; exact list_range_sum_eq_finset_sum cs.length _
    rw [he]; exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_eval_poly _)
  intro l hl v hv
  obtain ⟨ha0, hab, hb1, hsgn⟩ := hbounds l hl
  have hleaf := of_decide_eq_true (List.all_eq_true.mp hchk l hl)
  set a8 := l.1; set b8 := l.2.1; set sgn := l.2.2
  set mid8 := (a8 + b8) / 2
  set h8 := if (a8 + b8) % 2 == 0 then b8 - a8 else b8 - a8 + 2
  set mid : ℝ := (mid8 : ℝ) / 10 ^ 8
  set h : ℝ := (h8 : ℝ) / (2 * 10 ^ 8)
  have hdist : |v - mid| ≤ h := by
    have hm_bounds : 2 * mid8 ≤ a8 + b8 ∧ a8 + b8 ≤ 2 * mid8 + 1 := by omega
    rw [abs_le]; dsimp [mid, h, h8]
    split_ifs with hev
    · have : 2 * mid8 = a8 + b8 := by
        have : (a8 + b8) % 2 = 0 := by simpa using hev
        omega
      have hcast : (2 : ℝ) * (mid8 : ℝ) = (a8 : ℝ) + (b8 : ℝ) := by exact_mod_cast this
      have h1 : (a8 : ℝ) / 10 ^ 8 ≤ v := hv.1
      have h2 : v ≤ (b8 : ℝ) / 10 ^ 8 := hv.2
      push_cast; constructor <;> linarith
    · have : 2 * mid8 + 1 = a8 + b8 := by
        have : (a8 + b8) % 2 ≠ 0 := by simpa using hev
        omega
      have hcast : (2 : ℝ) * (mid8 : ℝ) + 1 = (a8 : ℝ) + (b8 : ℝ) := by exact_mod_cast this
      have h1 : (a8 : ℝ) / 10 ^ 8 ≤ v := hv.1
      have h2 : v ≤ (b8 : ℝ) / 10 ^ 8 := hv.2
      push_cast; constructor <;> linarith
  have hmid_mem : mid ∈ Icc (-1 : ℝ) 1 := by
    have : 0 ≤ mid8 ∧ mid8 ≤ 10 ^ 8 := by omega
    have hmid_nn : 0 ≤ mid := div_nonneg (by exact_mod_cast this.1 : (0 : ℝ) ≤ mid8) (by positivity)
    exact ⟨by linarith, (div_le_one (by positivity)).mpr (by exact_mod_cast this.2)⟩
  have hv_mem : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1, div_nonneg (by exact_mod_cast ha0 : (0 : ℝ) ≤ a8) (by positivity : (0 : ℝ) ≤ 10 ^ 8)],
    hv.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hb1))⟩
  -- Prove Taylor bound directly on the segment between `mid` and `v`:
  have hP2_seg : ∀ w, (min mid v ≤ w ∧ w ≤ max mid v) → |deriv (deriv P) w| ≤ |deriv (deriv P) mid| + (M3 : ℝ) * h := fun w hw => by
    have hw_mem : w ∈ Icc (-1 : ℝ) 1 := ⟨le_trans (le_min hmid_mem.1 hv_mem.1) hw.1, le_trans hw.2 (max_le hmid_mem.2 hv_mem.2)⟩
    have hw_dist : |w - mid| ≤ h := abs_le.mpr (by
      cases le_total mid v with
      | inl hmv => rw [min_eq_left hmv, max_eq_right hmv] at hw; constructor <;> linarith [(abs_le.mp hdist).1, (abs_le.mp hdist).2, hw.1, hw.2]
      | inr hmv => rw [min_eq_right hmv, max_eq_left hmv] at hw; constructor <;> linarith [(abs_le.mp hdist).1, (abs_le.mp hdist).2, hw.1, hw.2])
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv (deriv P)) (f' := deriv (deriv (deriv P))) (s := Icc (-1 : ℝ) 1)
      (fun x _ => (((hP_sm.deriv' (n := ⊤)).deriv' (n := ⊤)).differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
      (fun x hx => by simpa [Real.norm_eq_abs] using hD3 x hx)
      (convex_Icc _ _) hmid_mem hw_mem
    simp only [Real.norm_eq_abs] at hmv
    have htri := abs_add_le (deriv (deriv P) w - deriv (deriv P) mid) (deriv (deriv P) mid)
    rw [sub_add_cancel] at htri
    linarith [mul_le_mul_of_nonneg_left hw_dist (Nat.cast_nonneg M3)]
  set m2loc := |deriv (deriv P) mid| + (M3 : ℝ) * h
  have htay : |P v - P mid - deriv P mid * (v - mid)| ≤ m2loc * h ^ 2 / 2 := by
    have h1 : ∀ s, (min mid v ≤ s ∧ s ≤ max mid v) → |deriv P s - deriv P mid| ≤ m2loc * |s - mid| := fun s hs => by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv P) (f' := deriv (deriv P)) (s := Icc (min mid v) (max mid v))
        (fun x _ => ((hP_sm.deriv' (n := ⊤)).differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
        (fun x hx => by simpa [Real.norm_eq_abs] using hP2_seg x hx)
        (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ hs
      simpa [Real.norm_eq_abs] using hmv
    have hftc : P v - P mid - deriv P mid * (v - mid) = ∫ s in mid..v, (deriv P s - deriv P mid) := by
      have hd : ∀ s ∈ uIcc mid v, HasDerivAt (fun x => P x - deriv P mid * x) (deriv P s - deriv P mid) s := fun s _ =>
        ((hP_sm.differentiable (by simp) s).hasDerivAt.sub ((hasDerivAt_id s).const_mul _ |>.congr_deriv (by ring)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
        ((hP_sm.continuous_deriv (by simp)).sub continuous_const) _ _)]; ring
    rw [hftc]
    rcases le_or_gt mid v with hle | hlt
    · calc |∫ s in mid..v, _| ≤ ∫ s in mid..v, |deriv P s - deriv P mid| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ s in mid..v, m2loc * (s - mid) := intervalIntegral.integral_mono_on hle
            (Continuous.intervalIntegrable ((hP_sm.continuous_deriv (by simp)).sub continuous_const).abs _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            fun s hs => by simpa [abs_of_nonneg (sub_nonneg.mpr hs.1)] using h1 s ⟨by rw [min_eq_left hle]; exact hs.1, by rw [max_eq_right hle]; exact hs.2⟩
        _ = m2loc * (v - mid) ^ 2 / 2 := by
            have hd : ∀ s ∈ uIcc mid v, HasDerivAt (fun x => m2loc * (x - mid) ^ 2 / 2) (m2loc * (s - mid)) s := fun s _ =>
              ((((hasDerivAt_id s).sub_const mid).pow 2).const_mul m2loc |>.div_const 2).congr_deriv (by dsimp only [id]; ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
        _ ≤ m2loc * h ^ 2 / 2 := by
            have : (v - mid) ^ 2 ≤ h ^ 2 := by nlinarith [sq_abs (v - mid), abs_nonneg (v - mid)]
            have hm2_nn : 0 ≤ m2loc := by dsimp [m2loc]; have : 0 ≤ h := le_trans (abs_nonneg _) hdist; positivity
            nlinarith
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ s in v..mid, _| ≤ ∫ s in v..mid, |deriv P s - deriv P mid| := intervalIntegral.abs_integral_le_integral_abs hlt.le
        _ ≤ ∫ s in v..mid, m2loc * (mid - s) := intervalIntegral.integral_mono_on hlt.le
            (Continuous.intervalIntegrable ((hP_sm.continuous_deriv (by simp)).sub continuous_const).abs _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            fun s hs => by
              have := h1 s ⟨by rw [min_eq_right hlt.le]; exact hs.1, by rw [max_eq_left hlt.le]; exact hs.2⟩
              rwa [abs_sub_comm s mid, abs_of_nonneg (sub_nonneg.mpr hs.2)] at this
        _ = m2loc * (mid - v) ^ 2 / 2 := by
            have hd : ∀ s ∈ uIcc v mid, HasDerivAt (fun x => -m2loc * (mid - x) ^ 2 / 2) (m2loc * (mid - s)) s := fun s _ =>
              ((((hasDerivAt_id s).const_sub mid).pow 2).const_mul (-m2loc) |>.div_const 2).congr_deriv (by dsimp only [id]; ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
        _ ≤ m2loc * h ^ 2 / 2 := by
            have : (mid - v) ^ 2 ≤ h ^ 2 := by rw [abs_sub_comm] at hdist; nlinarith [sq_abs (mid - v), abs_nonneg (mid - v)]
            have hm2_nn : 0 ≤ m2loc := by dsimp [m2loc]; have : 0 ≤ h := le_trans (abs_nonneg _) hdist; positivity
            nlinarith
  have hvI : (Ivl.ofRat S mid8 (10 ^ 8)).Mem S mid := by
    convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 8) mid8 using 1; dsimp [mid]; push_cast; ring
  have hhI : (Ivl.ofRat S h8 (2 * 10 ^ 8)).Mem S h := by
    convert Ivl.mem_ofRat hS (by positivity : 0 < 2 * 10 ^ 8) h8 using 1; dsimp [h]; push_cast; ring
  have hp0 := ivlEvalChebStep_sound_even hS hcS cs hlen hvI
  have hp1 : (ivlEvalChebStep S d1 (2 * cScale) 1 (Ivl.ofRat S mid8 (10 ^ 8))).Mem S (deriv P mid) := by
    rw [hD1]; exact ivlEvalChebStep_sound_full hS (by omega) d1 hd1_len hvI
  have hp2 : (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S mid8 (10 ^ 8))).Mem S (deriv (deriv P) mid) := by
    rw [hD2]; exact ivlEvalChebStep_sound_full hS (by omega) d2 hd2_len hvI
  have hlb_mem := Ivl.mem_sub
    (Ivl.mem_sub (Ivl.mem_mulInt hp0 sgn) (Ivl.mem_mul hS (Ivl.mem_abs hS hp1) hhI))
    (Ivl.mem_divNat hS two_pos (Ivl.mem_mul hS (Ivl.mem_add (Ivl.mem_abs hS hp2) (Ivl.mem_mulInt hhI M3)) (Ivl.mem_sq hS hhI)))
  have hlb_gt : (e0S : ℝ) / (S : ℝ) < (sgn : ℝ) * P mid - |deriv P mid| * h - m2loc * h ^ 2 / 2 := by
    have hlt_R : (e0S : ℝ) / (S : ℝ) < _ := div_lt_div_of_pos_right (Int.cast_lt.mpr hleaf) hSR
    exact hlt_R.trans_le (by simpa [m2loc, P, mul_comm (M3 : ℝ) h] using hlb_mem.1)
  have hlin_bd : |deriv P mid * (v - mid)| ≤ |deriv P mid| * h := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
  have hsgnP_ge : (sgn : ℝ) * P mid - |deriv P mid| * h - m2loc * h ^ 2 / 2 ≤ (sgn : ℝ) * P v := by
    have hsabs : |(sgn : ℝ)| = 1 := by rcases hsgn with hs1 | hs1 <;> rw [hs1] <;> norm_num
    have h1 := abs_le.mp htay
    have h2 := abs_le.mp hlin_bd
    rcases hsgn with hs1 | hs1 <;> rw [hs1] at * <;> simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at * <;> linarith
  have hle_abs : (sgn : ℝ) * P v ≤ |P v| := by
    rcases hsgn with hs1 | hs1 <;> rw [hs1] <;> simp [neg_le_abs, le_abs_self]
  linarith

/-- Soundness of `checkSignCover`. -/
lemma checkSignCover_sound {gaps leaves : List (Int × Int × Int)}
    (hchk : checkSignCover gaps leaves = true) :
    ∀ g ∈ gaps, g.1 < g.2.1 → ∀ v ∈ Icc ((g.1 : ℝ) / 10 ^ 8) ((g.2.1 : ℝ) / 10 ^ 8),
      ∃ l ∈ leaves, v ∈ Icc ((l.1 : ℝ) / 10 ^ 8) ((l.2.1 : ℝ) / 10 ^ 8) := by
  have hfold : ∀ (gs : List (Int × Int × Int)) (ls rem : List (Int × Int × Int)),
      gs.foldl (fun (acc : Bool × List (Int × Int × Int)) g =>
        if !acc.1 then (false, []) else checkSignCover.go g.1 g.2.1 g.2.2 acc.2) (true, ls) = (true, rem) →
      ∀ g ∈ gs, g.1 < g.2.1 → ∀ v ∈ Icc ((g.1 : ℝ) / 10 ^ 8) ((g.2.1 : ℝ) / 10 ^ 8),
        ∃ l ∈ ls, v ∈ Icc ((l.1 : ℝ) / 10 ^ 8) ((l.2.1 : ℝ) / 10 ^ 8) := by
    intro gs
    induction gs with
    | nil => intro _ _ _ _ hg; simp at hg
    | cons g0 gt ih =>
      intro ls rem hf g hg hlt v hv
      simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ite_false] at hf
      cases hgo_res : checkSignCover.go g0.1 g0.2.1 g0.2.2 ls with
      | mk ok rest =>
        rw [hgo_res] at hf
        cases ok
        · exfalso
          have hfalse : ∀ (ys : List (Int × Int × Int)) (r : List (Int × Int × Int)),
              (ys.foldl (fun (acc : Bool × List (Int × Int × Int)) g =>
                if !acc.1 then (false, []) else checkSignCover.go g.1 g.2.1 g.2.2 acc.2) (false, r)).1 = false := by
            intro ys; induction ys with | nil => intro _; rfl | cons _ yt iht => intro _; simpa [List.foldl_cons] using iht []
          have := hfalse gt rest; rw [hf] at this; cases this
        · have hsub : ∀ l ∈ rest, l ∈ ls := by
            have hgo_sub : ∀ (cur hi sgn : Int) (xs r : List (Int × Int × Int)),
                checkSignCover.go cur hi sgn xs = (true, r) → ∀ l ∈ r, l ∈ xs := by
              intro cur hi sgn xs
              induction xs generalizing cur with
              | nil => intro r hx l hl; unfold checkSignCover.go at hx; split_ifs at hx <;> simp_all
              | cons a as iha =>
                obtain ⟨a1, a2, a3⟩ := a
                intro r hx l hl; unfold checkSignCover.go at hx
                by_cases h1 : (cur == hi) = true
                · simp only [h1, ite_true, Prod.mk.injEq] at hx; rw [← hx.2] at hl; exact hl
                · simp only [h1, Bool.false_eq_true, ite_false] at hx
                  by_cases h2 : (a1 == cur && decide (a1 < a2) && decide (a2 ≤ hi) && a3 == sgn) = true
                  · simp only [h2, ite_true] at hx; exact List.mem_cons_of_mem _ (iha a2 r hx l hl)
                  · simp only [h2, Bool.false_eq_true, ite_false] at hx; cases hx
            exact hgo_sub g0.1 g0.2.1 g0.2.2 ls rest hgo_res
          rcases List.mem_cons.mp hg with rfl | hgt
          · have hgo_strict : ∀ (cur hi sgn : Int) (xs r : List (Int × Int × Int)),
                cur < hi → checkSignCover.go cur hi sgn xs = (true, r) →
                ∀ w : ℝ, (cur : ℝ) / 10 ^ 8 ≤ w → w ≤ (hi : ℝ) / 10 ^ 8 →
                  ∃ l ∈ xs, w ∈ Icc ((l.1 : ℝ) / 10 ^ 8) ((l.2.1 : ℝ) / 10 ^ 8) := by
              intro cur hi sgn xs
              induction xs generalizing cur with
              | nil => intro r hlt' hx; unfold checkSignCover.go at hx; rw [show (cur == hi) = false by simp [ne_of_lt hlt']] at hx; cases hx
              | cons hd tl iht =>
                intro r hlt' hx w hw1 hw2
                unfold checkSignCover.go at hx
                rw [show (cur == hi) = false by simp [ne_of_lt hlt']] at hx
                simp only [Bool.false_eq_true, ite_false] at hx
                split_ifs at hx with hc
                · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                  obtain ⟨⟨⟨ha, hab⟩, hbh⟩, _⟩ := hc
                  by_cases hle : w ≤ (hd.2.1 : ℝ) / 10 ^ 8
                  · exact ⟨hd, List.mem_cons_self, ⟨by rwa [ha], hle⟩⟩
                  · by_cases heq : hd.2.1 = hi
                    · exfalso; rw [heq] at hle; linarith
                    · obtain ⟨l, hl, hlv⟩ := iht hd.2.1 r (lt_of_le_of_ne hbh heq) hx w (le_of_not_ge hle) hw2
                      exact ⟨l, List.mem_cons_of_mem _ hl, hlv⟩
                · cases hx
            exact hgo_strict g.1 g.2.1 g.2.2 ls rest hlt hgo_res v hv.1 hv.2
          · obtain ⟨l, hl, hlv⟩ := ih rest rem hf g hgt hlt v hv
            exact ⟨l, hsub l hl, hlv⟩
  unfold checkSignCover at hchk
  cases hf : gaps.foldl (fun (acc : Bool × List (Int × Int × Int)) g =>
      if !acc.1 then (false, []) else checkSignCover.go g.1 g.2.1 g.2.2 acc.2) (true, leaves) with
  | mk ok rem =>
    rw [hf] at hchk; simp only [Bool.and_eq_true, List.isEmpty_iff] at hchk
    obtain ⟨rfl, _⟩ := hchk
    exact fun g hg => hfold gaps leaves rem hf g hg

/-- Soundness of `checkZeroBracketFast`. -/
lemma checkZeroBracketFast_sound {S cScale : Nat} (hS : 0 < S) (hcS : 0 < cScale)
    {cs d1 d2 : List Int} {M3 : Nat} {e0S e1S z6 delta6 sgnD : Int}
    (hlen : 2 * cs.length ≤ 128) (hd1_len : d1.length ≤ 128) (hd2_len : d2.length ≤ 128)
    (hD1 : ∀ v : ℝ, deriv (evalEvenChebR cs cScale) v = evalChebIntR d1 (2 * cScale) v)
    (hD2 : ∀ v : ℝ, deriv (deriv (evalEvenChebR cs cScale)) v = evalChebIntR d2 (4 * cScale) v)
    (hD3 : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv (deriv (deriv (evalEvenChebR cs cScale))) v| ≤ (M3 : ℝ))
    (hzd : 0 ≤ z6 - delta6 ∧ 0 < delta6 ∧ z6 + delta6 ≤ 10 ^ 6 ∧ (sgnD = 1 ∨ sgnD = -1))
    (hchk : checkZeroBracketFast S cs d1 d2 cScale (M3 : Int) e0S e1S z6 delta6 sgnD = true) :
    let P := evalEvenChebR cs cScale
    let z := (z6 : ℝ) / 10 ^ 6
    let d := (delta6 : ℝ) / 10 ^ 6
    let e0 := (e0S : ℝ) / (S : ℝ)
    let e1 := (e1S : ℝ) / (S : ℝ)
    (P (z - d) < -e0 ∧ e0 < P (z + d) ∧ ∀ v ∈ Icc (z - d) (z + d), e1 < deriv P v) ∨
    (e0 < P (z - d) ∧ P (z + d) < -e0 ∧ ∀ v ∈ Icc (z - d) (z + d), deriv P v < -e1) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  let P := evalEvenChebR cs cScale
  have hP_sm : ContDiff ℝ ⊤ P := by
    have he : P = fun w => ∑ j ∈ Finset.range cs.length, ((cs.getD j 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w := by
      ext w; exact list_range_sum_eq_finset_sum cs.length _
    rw [he]; exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_eval_poly _)
  obtain ⟨hlo, hdpos, hhi, hsgn⟩ := hzd
  unfold checkZeroBracketFast at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hpa_c, hpb_c⟩, hd1_c⟩ := hchk
  set z : ℝ := (z6 : ℝ) / 10 ^ 6
  set d : ℝ := (delta6 : ℝ) / 10 ^ 6
  have haI : (Ivl.ofRat S (z6 - delta6) (10 ^ 6)).Mem S (z - d) := by
    convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 6) (z6 - delta6) using 1; dsimp [z, d]; push_cast; ring
  have hbI : (Ivl.ofRat S (z6 + delta6) (10 ^ 6)).Mem S (z + d) := by
    convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 6) (z6 + delta6) using 1; dsimp [z, d]; push_cast; ring
  have hzI : (Ivl.ofRat S z6 (10 ^ 6)).Mem S z := by
    convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 6) z6 using 1; dsimp [z]; push_cast; ring
  have hdI : (Ivl.ofRat S delta6 (10 ^ 6)).Mem S d := by
    convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 6) delta6 using 1; dsimp [d]; push_cast; ring
  have hpa := Ivl.mem_mulInt (ivlEvalChebStep_sound_even hS hcS cs hlen haI) (-sgnD)
  have hpb := Ivl.mem_mulInt (ivlEvalChebStep_sound_even hS hcS cs hlen hbI) sgnD
  have hp1z : (ivlEvalChebStep S d1 (2 * cScale) 1 (Ivl.ofRat S z6 (10 ^ 6))).Mem S (deriv P z) := by
    rw [hD1]; exact ivlEvalChebStep_sound_full hS (by omega) d1 hd1_len hzI
  have hp2z : (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S z6 (10 ^ 6))).Mem S (deriv (deriv P) z) := by
    rw [hD2]; exact ivlEvalChebStep_sound_full hS (by omega) d2 hd2_len hzI
  have hdlb := Ivl.mem_sub (Ivl.mem_mulInt hp1z sgnD)
    (Ivl.mem_mul hS (Ivl.mem_add (Ivl.mem_abs hS hp2z) (Ivl.mem_mulInt hdI M3)) hdI)
  have hpa_lt : (e0S : ℝ) / (S : ℝ) < (-sgnD : ℝ) * P (z - d) :=
    (div_lt_div_of_pos_right (Int.cast_lt.mpr hpa_c) hSR).trans_le (by simpa [P] using hpa.1)
  have hpb_lt : (e0S : ℝ) / (S : ℝ) < (sgnD : ℝ) * P (z + d) :=
    (div_lt_div_of_pos_right (Int.cast_lt.mpr hpb_c) hSR).trans_le (by simpa [P] using hpb.1)
  have hd1_lt : (e1S : ℝ) / (S : ℝ) < (sgnD : ℝ) * deriv P z - (|deriv (deriv P) z| + (M3 : ℝ) * d) * d :=
    (div_lt_div_of_pos_right (Int.cast_lt.mpr hd1_c) hSR).trans_le (by simpa [P] using hdlb.1)
  have hz_nn : 0 ≤ z := div_nonneg (by exact_mod_cast (by omega : 0 ≤ z6)) (by positivity)
  have hd_posR : 0 < d := div_pos (by exact_mod_cast hdpos) (by positivity)
  have hz_mem : z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : z6 ≤ 10 ^ 6))⟩
  have hslope : ∀ v ∈ Icc (z - d) (z + d), |deriv P v - deriv P z| ≤ (|deriv (deriv P) z| + (M3 : ℝ) * d) * d := fun v hv => by
    have hP2_s : ∀ w ∈ Icc (z - d) (z + d), |deriv (deriv P) w| ≤ |deriv (deriv P) z| + (M3 : ℝ) * d := fun w hw => by
      have hw1 : w ∈ Icc (-1 : ℝ) 1 := ⟨by
        have hloR : (0 : ℝ) ≤ ((z6 - delta6 : Int) : ℝ) / 10 ^ 6 :=
          div_nonneg (by exact_mod_cast (by omega : 0 ≤ z6 - delta6)) (by positivity)
        have hloEq : ((z6 - delta6 : Int) : ℝ) / 10 ^ 6 = z - d := by dsimp [z, d]; push_cast; ring
        linarith [hw.1, hloR, hloEq], by
        have hhiR : ((z6 + delta6 : Int) : ℝ) / 10 ^ 6 ≤ 1 :=
          (div_le_one (by positivity : (0 : ℝ) < 10 ^ 6)).mpr (by exact_mod_cast hhi)
        have hhiEq : ((z6 + delta6 : Int) : ℝ) / 10 ^ 6 = z + d := by dsimp [z, d]; push_cast; ring
        linarith [hw.2, hhiR, hhiEq]⟩
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv (deriv P)) (f' := deriv (deriv (deriv P))) (s := Icc (-1 : ℝ) 1)
        (fun x _ => (((hP_sm.deriv' (n := ⊤)).deriv' (n := ⊤)).differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
        (fun x hx => by simpa [Real.norm_eq_abs] using hD3 x hx)
        (convex_Icc _ _) hz_mem hw1
      simp only [Real.norm_eq_abs] at hmv
      have hw_d : |w - z| ≤ d := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have htri := abs_add_le (deriv (deriv P) w - deriv (deriv P) z) (deriv (deriv P) z)
      rw [sub_add_cancel] at htri
      linarith [mul_le_mul_of_nonneg_left hw_d (Nat.cast_nonneg M3)]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv P) (f' := deriv (deriv P)) (s := Icc (z - d) (z + d)) (x := z) (y := v)
      (fun x _ => ((hP_sm.deriv' (n := ⊤)).differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
      (fun x hx => by simpa [Real.norm_eq_abs] using hP2_s x hx)
      (convex_Icc _ _) ⟨sub_le_self z hd_posR.le, le_add_of_nonneg_right hd_posR.le⟩ hv
    simp only [Real.norm_eq_abs] at hmv
    have hv_d : |v - z| ≤ d := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact hmv.trans (mul_le_mul_of_nonneg_left hv_d (by positivity))
  rcases hsgn with hs1 | hs1
  · left; rw [hs1] at hpa_lt hpb_lt hd1_lt; simp at hpa_lt hpb_lt hd1_lt
    exact ⟨by linarith, hpb_lt, fun v hv => by linarith [(abs_le.mp (hslope v hv)).1]⟩
  · right; rw [hs1] at hpa_lt hpb_lt hd1_lt; simp at hpa_lt hpb_lt hd1_lt
    exact ⟨hpa_lt, by linarith, fun v hv => by linarith [(abs_le.mp (hslope v hv)).2]⟩

/-- Soundness of `checkI0BoundFast`: bounds `∫_0^1 |P(v)| dv ≤ I0_ubS / S`. -/
lemma checkI0BoundFast_sound {S cScale : Nat} (hS : 0 < S) (hcS : 0 < cScale)
    {cs d1 d2 : List Int} {M3 : Nat} {zs6 : List Int} {delta6 I0_ubS : Int}
    (hlen : 2 * cs.length ≤ 126) (hd1_len : d1.length ≤ 128) (hd2_len : d2.length ≤ 128)
    (hD1 : ∀ v : ℝ, deriv (evalEvenChebR cs cScale) v = evalChebIntR d1 (2 * cScale) v)
    (hD2 : ∀ v : ℝ, deriv (deriv (evalEvenChebR cs cScale)) v = evalChebIntR d2 (4 * cScale) v)
    (hD3 : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv (deriv (deriv (evalEvenChebR cs cScale))) v| ≤ (M3 : ℝ))
    (hsign_gaps : ∀ (a b : Int), a ∈ [0] ++ zs6.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6] → True)
    (hgap_const : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      (a, b) ∈ (let pts := [0] ++ zs6.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]
        (List.range (pts.length / 2)).map fun k => ((pts.getD (2 * k) 0 : ℝ) / 10 ^ 6, (pts.getD (2 * k + 1) 0 : ℝ) / 10 ^ 6)) →
      (∀ v ∈ Icc a b, 0 ≤ evalEvenChebR cs cScale v) ∨ (∀ v ∈ Icc a b, evalEvenChebR cs cScale v ≤ 0))
    (hz_sorted : zs6.Pairwise (fun a b => a + 2 * delta6 ≤ b))
    (hz_bounds : ∀ z ∈ zs6, delta6 ≤ z ∧ z + delta6 ≤ 10 ^ 6) (hd_pos : 0 < delta6)
    (hchk : checkI0BoundFast S cs d1 d2 cScale (M3 : Int) zs6 delta6 I0_ubS = true) :
    ∫ v in (0 : ℝ)..1, |evalEvenChebR cs cScale v| ≤ (I0_ubS : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  let P := evalEvenChebR cs cScale
  have hP_sm : ContDiff ℝ ⊤ P := by
    have he : P = fun w => ∑ j ∈ Finset.range cs.length, ((cs.getD j 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w := by
      ext w; exact list_range_sum_eq_finset_sum cs.length _
    rw [he]; exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_eval_poly _)
  -- Bound each gap `[a, b]` by `|F(b) - F(a)|` and each zero box `[z-d, z+d]` by `2 d * mx`.
  have hgap_int : ∀ (a b : Int), 0 ≤ a → a ≤ b → b ≤ 10 ^ 6 →
      ((∀ v ∈ Icc ((a : ℝ) / 10 ^ 6) ((b : ℝ) / 10 ^ 6), 0 ≤ P v) ∨
       (∀ v ∈ Icc ((a : ℝ) / 10 ^ 6) ((b : ℝ) / 10 ^ 6), P v ≤ 0)) →
      ∫ v in ((a : ℝ) / 10 ^ 6)..((b : ℝ) / 10 ^ 6), |P v| =
        |evenAntiderivR cs cScale ((b : ℝ) / 10 ^ 6) - evenAntiderivR cs cScale ((a : ℝ) / 10 ^ 6)| := fun a b ha hab hb hsgn => by
    have hftc : ∫ v in ((a : ℝ) / 10 ^ 6)..((b : ℝ) / 10 ^ 6), P v =
        evenAntiderivR cs cScale ((b : ℝ) / 10 ^ 6) - evenAntiderivR cs cScale ((a : ℝ) / 10 ^ 6) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hasDerivAt_evenAntiderivR cs cScale v)
        (hP_sm.continuous.intervalIntegrable _ _)
    have habR : (a : ℝ) / 10 ^ 6 ≤ (b : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
    rcases hsgn with hpos | hneg
    · rw [intervalIntegral.integral_congr (g := fun v => P v) fun v hv => by rw [uIcc_of_le habR] at hv; exact abs_of_nonneg (hpos v hv),
        hftc, abs_of_nonneg (hftc ▸ intervalIntegral.integral_nonneg habR hpos)]
    · rw [intervalIntegral.integral_congr (g := fun v => -P v) fun v hv => by rw [uIcc_of_le habR] at hv; exact abs_of_nonpos (hneg v hv),
        intervalIntegral.integral_neg, hftc,
        abs_of_nonpos (by have hn := intervalIntegral.integral_nonneg (μ := volume) habR (fun v hv => neg_nonneg.mpr (hneg v hv))
                          rw [intervalIntegral.integral_neg, hftc] at hn; linarith)]
  -- Fold soundness for `gapSum` and `zboxSum`
  have hgs_sound : ∀ (cur : Int) (zs : List Int) (accI : Ivl) (acc : ℝ),
      0 ≤ cur → cur ≤ 10 ^ 6 →
      zs.Pairwise (fun a b => a + 2 * delta6 ≤ b) →
      (∀ z ∈ zs, cur + delta6 ≤ z ∧ z + delta6 ≤ 10 ^ 6) →
      (∀ (a b : Int), (a, b) ∈ (let pts := cur :: zs.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]
        (List.range (pts.length / 2)).map fun k => (pts.getD (2 * k) 0, pts.getD (2 * k + 1) 0)) →
        (∀ v ∈ Icc ((a : ℝ) / 10 ^ 6) ((b : ℝ) / 10 ^ 6), 0 ≤ P v) ∨
        (∀ v ∈ Icc ((a : ℝ) / 10 ^ 6) ((b : ℝ) / 10 ^ 6), P v ≤ 0)) →
      accI.Mem S acc →
      ∃ tot : ℝ,
        (checkI0BoundFast.gapSum S cs cScale (cur :: zs.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]) accI).Mem S tot ∧
        acc + (∫ v in ((cur : ℝ) / 10 ^ 6)..1, |P v|) -
          zs.foldl (fun s z6 => s + ∫ v in (((z6 - delta6 : Int) : ℝ) / 10 ^ 6)..(((z6 + delta6 : Int) : ℝ) / 10 ^ 6), |P v|) 0 ≤ tot := by
    intro cur zs
    induction zs generalizing cur with
    | nil =>
      intro accI acc hcur0 hcur1 _ _ hgc ha
      simp only [List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, checkI0BoundFast.gapSum]
      have hFa := ivlEvenAntiderivFast_sound hS hcS cs hlen
        (show (Ivl.ofRat S cur (10 ^ 6)).Mem S ((cur : ℝ) / 10 ^ 6) by convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 6) cur using 1; push_cast; ring)
      have hFb := ivlEvenAntiderivFast_sound hS hcS cs hlen
        (show (Ivl.ofRat S (10 ^ 6) (10 ^ 6)).Mem S (((10 ^ 6 : Int) : ℝ) / 10 ^ 6) by convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 6) (10 ^ 6) using 1; push_cast; ring)
      have hres := Ivl.mem_add ha (Ivl.mem_abs hS (Ivl.mem_sub hFb hFa))
      have hlen0 : (cur :: List.flatMap (fun z => [z - delta6, z + delta6]) ([] : List Int) ++ [10 ^ 6]).length / 2 = 1 := by simp
      have hsgn0 := hgc cur (10 ^ 6) (List.mem_map.mpr ⟨0, by rw [List.mem_range, hlen0]; omega, by simp⟩)
      have heq := hgap_int cur (10 ^ 6) hcur0 hcur1 le_rfl hsgn0
      have h1 : ((10 ^ 6 : Int) : ℝ) / 10 ^ 6 = 1 := by norm_num
      rw [h1] at heq hres
      exact ⟨_, hres, by simp [heq]⟩
    | cons z rest ih =>
      intro accI acc hcur0 hcur1 hpw hzb hgc ha
      have hz0 := hzb z List.mem_cons_self
      have hpw_tl := (List.pairwise_cons.mp hpw).2
      have hpw_hd := (List.pairwise_cons.mp hpw).1
      simp only [List.flatMap_cons, List.cons_append, checkI0BoundFast.gapSum]
      have hFa := ivlEvenAntiderivFast_sound hS hcS cs hlen
        (show (Ivl.ofRat S cur (10 ^ 6)).Mem S ((cur : ℝ) / 10 ^ 6) by convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 6) cur using 1; push_cast; ring)
      have hFb := ivlEvenAntiderivFast_sound hS hcS cs hlen
        (show (Ivl.ofRat S (z - delta6) (10 ^ 6)).Mem S (((z - delta6 : Int) : ℝ) / 10 ^ 6) by convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 6) (z - delta6) using 1; push_cast; ring)
      have ha' := Ivl.mem_add ha (Ivl.mem_abs hS (Ivl.mem_sub hFb hFa))
      have hfl : (rest.flatMap (fun z => [z - delta6, z + delta6])).length = 2 * rest.length := by
        induction rest with | nil => simp | cons _ _ ihr => simp [ihr]; omega
      have hsgn0 := hgc cur (z - delta6) (List.mem_map.mpr ⟨0, by simp [List.mem_range, hfl], by simp⟩)
      have heq0 := hgap_int cur (z - delta6) hcur0 (by omega) (by omega) (by simpa only [Int.cast_sub] using hsgn0)
      have hzb_rest : ∀ z' ∈ rest, (z + delta6) + delta6 ≤ z' ∧ z' + delta6 ≤ 10 ^ 6 := fun z' hz' =>
        ⟨by have := hpw_hd z' hz'; omega, (hzb z' (List.mem_cons_of_mem _ hz')).2⟩
      have hgc_rest : ∀ (a b : Int), (a, b) ∈ (let pts := (z + delta6) :: rest.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]
          (List.range (pts.length / 2)).map fun k => (pts.getD (2 * k) 0, pts.getD (2 * k + 1) 0)) →
          (∀ v ∈ Icc ((a : ℝ) / 10 ^ 6) ((b : ℝ) / 10 ^ 6), 0 ≤ P v) ∨
          (∀ v ∈ Icc ((a : ℝ) / 10 ^ 6) ((b : ℝ) / 10 ^ 6), P v ≤ 0) := fun a b hab => by
        rcases List.mem_map.mp hab with ⟨k, hk, he⟩
        refine hgc a b (List.mem_map.mpr ⟨k + 1, ?_, ?_⟩)
        · simp only [List.mem_range, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, hfl] at hk ⊢; omega
        · simpa [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using he
      obtain ⟨tot, htot_m, htot_le⟩ := ih (z + delta6) _ _ (by omega) (by omega) hpw_tl hzb_rest hgc_rest ha'
      refine ⟨tot, htot_m, ?_⟩
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hP_sm.continuous.abs).intervalIntegrable ((cur : ℝ) / 10 ^ 6) (((z - delta6 : Int) : ℝ) / 10 ^ 6))
        ((hP_sm.continuous.abs).intervalIntegrable (((z - delta6 : Int) : ℝ) / 10 ^ 6) 1)
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hP_sm.continuous.abs).intervalIntegrable (((z - delta6 : Int) : ℝ) / 10 ^ 6) (((z + delta6 : Int) : ℝ) / 10 ^ 6))
        ((hP_sm.continuous.abs).intervalIntegrable (((z + delta6 : Int) : ℝ) / 10 ^ 6) 1)
      have hfold_shift : ∀ (xs : List Int) (s0 : ℝ),
          xs.foldl (fun s z6 => s + ∫ v in (((z6 - delta6 : Int) : ℝ) / 10 ^ 6)..(((z6 + delta6 : Int) : ℝ) / 10 ^ 6), |P v|) s0 =
          s0 + xs.foldl (fun s z6 => s + ∫ v in (((z6 - delta6 : Int) : ℝ) / 10 ^ 6)..(((z6 + delta6 : Int) : ℝ) / 10 ^ 6), |P v|) 0 := fun xs => by
        induction xs with
        | nil => intro s0; simp
        | cons x xt ihx => intro s0; simp only [List.foldl_cons]; rw [ihx (s0 + _), ihx (0 + _)]; ring
      simp only [List.foldl_cons, zero_add]; rw [hfold_shift]
      linarith
  have hzb_sound : ∀ (zs : List Int) (accI : Ivl) (acc : ℝ),
      (∀ z ∈ zs, delta6 ≤ z ∧ z + delta6 ≤ 10 ^ 6) →
      accI.Mem S acc →
      ∃ tot : ℝ,
        (zs.foldl (fun acc z6 =>
          let zI := Ivl.ofRat S z6 (10 ^ 6)
          let dI := Ivl.ofRat S delta6 (10 ^ 6)
          let p0 := (ivlEvalChebStep S cs cScale 2 zI).abs
          let p1 := (ivlEvalChebStep S d1 (2 * cScale) 1 zI).abs
          let p2 := (ivlEvalChebStep S d2 (4 * cScale) 1 zI).abs
          let m2loc := p2.add (dI.mulInt M3)
          let mx := p0.add (Ivl.mul S p1 dI) |>.add ((Ivl.mul S m2loc (Ivl.sq S dI)).divNat 2)
          acc.add (Ivl.mul S (dI.mulInt 2) mx)) accI).Mem S tot ∧
        acc + zs.foldl (fun s z6 => s + ∫ v in (((z6 - delta6 : Int) : ℝ) / 10 ^ 6)..(((z6 + delta6 : Int) : ℝ) / 10 ^ 6), |P v|) 0 ≤ tot := by
    intro zs
    induction zs with
    | nil => intro accI acc _ ha; exact ⟨acc, ha, by simp⟩
    | cons z rest ih =>
      intro accI acc hz ha
      simp only [List.foldl_cons, zero_add]
      have hz0 := hz z List.mem_cons_self
      set zR : ℝ := (z : ℝ) / 10 ^ 6; set dR : ℝ := (delta6 : ℝ) / 10 ^ 6
      have hdR_nn : 0 ≤ dR := div_nonneg (by exact_mod_cast hd_pos.le) (by positivity)
      have hzR_nn : 0 ≤ zR := div_nonneg (by exact_mod_cast (by omega : 0 ≤ z)) (by positivity)
      have hz_mem : zR ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : z ≤ 10 ^ 6))⟩
      have hbox : ∫ v in (((z - delta6 : Int) : ℝ) / 10 ^ 6)..(((z + delta6 : Int) : ℝ) / 10 ^ 6), |P v| ≤
          (2 * dR) * (|P zR| + |deriv P zR| * dR + (|deriv (deriv P) zR| + (M3 : ℝ) * dR) * dR ^ 2 / 2) := by
        have ha_eq : ((z - delta6 : Int) : ℝ) / 10 ^ 6 = zR - dR := by dsimp [zR, dR]; push_cast; ring
        have hb_eq : ((z + delta6 : Int) : ℝ) / 10 ^ 6 = zR + dR := by dsimp [zR, dR]; push_cast; ring
        have hzm_nn : 0 ≤ zR - dR := by rw [← ha_eq]; exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ z - delta6)) (by positivity)
        have hzp_le : zR + dR ≤ 1 := by rw [← hb_eq]; exact (div_le_one (by positivity)).mpr (by exact_mod_cast hz0.2)
        rw [ha_eq, hb_eq]
        calc _ ≤ ∫ _v in (zR - dR)..(zR + dR), (|P zR| + |deriv P zR| * dR + (|deriv (deriv P) zR| + (M3 : ℝ) * dR) * dR ^ 2 / 2) := by
              refine intervalIntegral.integral_mono_on (by linarith) (hP_sm.continuous.abs.intervalIntegrable _ _) intervalIntegrable_const fun v hv => ?_
              have hv_d : |v - zR| ≤ dR := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
              have hP2_s : ∀ w ∈ Icc (zR - dR) (zR + dR), |deriv (deriv P) w| ≤ |deriv (deriv P) zR| + (M3 : ℝ) * dR := fun w hw => by
                have hw1 : w ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
                have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                  (f := deriv (deriv P)) (f' := deriv (deriv (deriv P))) (s := Icc (-1 : ℝ) 1)
                  (fun x _ => (((hP_sm.deriv' (n := ⊤)).deriv' (n := ⊤)).differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
                  (fun x hx => by simpa [Real.norm_eq_abs] using hD3 x hx)
                  (convex_Icc _ _) hz_mem hw1
                simp only [Real.norm_eq_abs] at hmv
                have hw_d : |w - zR| ≤ dR := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
                have htri := abs_add_le (deriv (deriv P) w - deriv (deriv P) zR) (deriv (deriv P) zR)
                rw [sub_add_cancel] at htri
                have hmul : (M3 : ℝ) * |w - zR| ≤ (M3 : ℝ) * dR := mul_le_mul_of_nonneg_left hw_d (Nat.cast_nonneg M3)
                linarith
              set m2l := |deriv (deriv P) zR| + (M3 : ℝ) * dR
              have h1 : ∀ s ∈ Icc (zR - dR) (zR + dR), |deriv P s - deriv P zR| ≤ m2l * |s - zR| := fun s hs => by
                have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                  (f := deriv P) (f' := deriv (deriv P)) (s := Icc (zR - dR) (zR + dR)) (x := zR) (y := s)
                  (fun x _ => ((hP_sm.deriv' (n := ⊤)).differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
                  (fun x hx => by simpa [Real.norm_eq_abs] using hP2_s x hx)
                  (convex_Icc _ _) ⟨by linarith, by linarith⟩ hs
                simpa [Real.norm_eq_abs] using hmv
              have hrem : |P v - P zR - deriv P zR * (v - zR)| ≤ m2l * dR ^ 2 / 2 := by
                have hftc : P v - P zR - deriv P zR * (v - zR) = ∫ s in zR..v, (deriv P s - deriv P zR) := by
                  have hd : ∀ s ∈ uIcc zR v, HasDerivAt (fun x => P x - deriv P zR * x) (deriv P s - deriv P zR) s := fun s _ =>
                    ((hP_sm.differentiable (by simp) s).hasDerivAt.sub ((hasDerivAt_id s).const_mul _ |>.congr_deriv (by ring)))
                  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
                    ((hP_sm.continuous_deriv (by simp)).sub continuous_const) _ _)]; ring
                rw [hftc]
                rcases le_or_gt zR v with hle | hlt
                · calc _ ≤ ∫ s in zR..v, |deriv P s - deriv P zR| := intervalIntegral.abs_integral_le_integral_abs hle
                    _ ≤ ∫ s in zR..v, m2l * (s - zR) := intervalIntegral.integral_mono_on hle
                        (Continuous.intervalIntegrable ((hP_sm.continuous_deriv (by simp)).sub continuous_const).abs _ _)
                        (Continuous.intervalIntegrable (continuous_const.mul (continuous_id.sub continuous_const)) _ _)
                        fun s hs => by simpa [abs_of_nonneg (sub_nonneg.mpr hs.1)] using h1 s ⟨by linarith [hs.1], hs.2.trans hv.2⟩
                    _ = m2l * (v - zR) ^ 2 / 2 := by
                        have hd : ∀ s ∈ uIcc zR v, HasDerivAt (fun x => m2l * (x - zR) ^ 2 / 2) (m2l * (s - zR)) s := fun s _ =>
                          ((((hasDerivAt_id s).sub_const zR).pow 2).const_mul m2l |>.div_const 2).congr_deriv (by simp; ring)
                        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (continuous_const.mul (continuous_id.sub continuous_const)) _ _)]; ring
                    _ ≤ m2l * dR ^ 2 / 2 := by
                        have hsq : (v - zR) ^ 2 ≤ dR ^ 2 := by nlinarith [sq_abs (v - zR), abs_nonneg (v - zR)]
                        nlinarith [show 0 ≤ m2l by positivity]
                · rw [intervalIntegral.integral_symm, abs_neg]
                  calc _ ≤ ∫ s in v..zR, |deriv P s - deriv P zR| := intervalIntegral.abs_integral_le_integral_abs hlt.le
                    _ ≤ ∫ s in v..zR, m2l * (zR - s) := intervalIntegral.integral_mono_on hlt.le
                        (Continuous.intervalIntegrable ((hP_sm.continuous_deriv (by simp)).sub continuous_const).abs _ _)
                        (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.sub continuous_id)) _ _)
                        fun s hs => by
                          have := h1 s ⟨hv.1.trans hs.1, by linarith [hs.2]⟩
                          rwa [abs_sub_comm s zR, abs_of_nonneg (sub_nonneg.mpr hs.2)] at this
                    _ = m2l * (zR - v) ^ 2 / 2 := by
                        have hd : ∀ s ∈ uIcc v zR, HasDerivAt (fun x => -m2l * (zR - x) ^ 2 / 2) (m2l * (zR - s)) s := fun s _ =>
                          ((((hasDerivAt_id s).const_sub zR).pow 2).const_mul (-m2l) |>.div_const 2).congr_deriv (by simp; ring)
                        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.sub continuous_id)) _ _)]; ring
                    _ ≤ m2l * dR ^ 2 / 2 := by
                        rw [abs_sub_comm] at hv_d
                        have : (zR - v) ^ 2 ≤ dR ^ 2 := by nlinarith [sq_abs (zR - v), abs_nonneg (zR - v)]
                        nlinarith [show 0 ≤ m2l by positivity]
              have hP_split : P v = P zR + deriv P zR * (v - zR) + (P v - P zR - deriv P zR * (v - zR)) := by ring
              rw [hP_split]
              calc |P zR + deriv P zR * (v - zR) + _|
                  ≤ |P zR| + |deriv P zR * (v - zR)| + |P v - P zR - deriv P zR * (v - zR)| :=
                    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
                _ ≤ |P zR| + |deriv P zR| * dR + m2l * dR ^ 2 / 2 := by
                    rw [abs_mul]; gcongr
          _ = (2 * dR) * _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hzI : (Ivl.ofRat S z (10 ^ 6)).Mem S zR := by
        convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 6) z using 1; dsimp [zR]; push_cast; ring
      have hdI : (Ivl.ofRat S delta6 (10 ^ 6)).Mem S dR := by
        convert Ivl.mem_ofRat hS (by positivity : 0 < 10 ^ 6) delta6 using 1; dsimp [dR]; push_cast; ring
      have hp0 := Ivl.mem_abs hS (ivlEvalChebStep_sound_even hS hcS cs (by omega) hzI)
      have hp1 : (ivlEvalChebStep S d1 (2 * cScale) 1 (Ivl.ofRat S z (10 ^ 6))).abs.Mem S |deriv P zR| := by
        rw [hD1]; exact Ivl.mem_abs hS (ivlEvalChebStep_sound_full hS (by omega) d1 hd1_len hzI)
      have hp2 : (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S z (10 ^ 6))).abs.Mem S |deriv (deriv P) zR| := by
        rw [hD2]; exact Ivl.mem_abs hS (ivlEvalChebStep_sound_full hS (by omega) d2 hd2_len hzI)
      have hmx := Ivl.mem_add (Ivl.mem_add hp0 (Ivl.mem_mul hS hp1 hdI))
        (Ivl.mem_divNat hS two_pos (Ivl.mem_mul hS (Ivl.mem_add hp2 (Ivl.mem_mulInt hdI M3)) (Ivl.mem_sq hS hdI)))
      have ha' := Ivl.mem_add ha (Ivl.mem_mul hS (Ivl.mem_mulInt hdI 2) hmx)
      obtain ⟨tot, htot_m, htot_le⟩ := ih _ _ (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz')) ha'
      have hfold_shift : ∀ (xs : List Int) (s0 : ℝ),
          xs.foldl (fun s z6 => s + ∫ v in (((z6 - delta6 : Int) : ℝ) / 10 ^ 6)..(((z6 + delta6 : Int) : ℝ) / 10 ^ 6), |P v|) s0 =
          s0 + xs.foldl (fun s z6 => s + ∫ v in (((z6 - delta6 : Int) : ℝ) / 10 ^ 6)..(((z6 + delta6 : Int) : ℝ) / 10 ^ 6), |P v|) 0 := fun xs => by
        induction xs with
        | nil => intro s0; simp
        | cons x xt ihx => intro s0; simp only [List.foldl_cons]; rw [ihx (s0 + _), ihx (0 + _)]; ring
      rw [hfold_shift]
      simp only [Int.cast_ofNat, Int.cast_natCast, Nat.cast_ofNat] at htot_le
      exact ⟨tot, htot_m, by linarith⟩
  have hgc' : ∀ (a b : Int), (a, b) ∈ (let pts := (0 : Int) :: zs6.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]
      (List.range (pts.length / 2)).map fun k => (pts.getD (2 * k) 0, pts.getD (2 * k + 1) 0)) →
      (∀ v ∈ Icc ((a : ℝ) / 10 ^ 6) ((b : ℝ) / 10 ^ 6), 0 ≤ P v) ∨
      (∀ v ∈ Icc ((a : ℝ) / 10 ^ 6) ((b : ℝ) / 10 ^ 6), P v ≤ 0) := fun a b hab => by
    rcases List.mem_map.mp hab with ⟨k, hk, he⟩
    have ha0 : 0 ≤ a ∧ a ≤ b ∧ b ≤ 10 ^ 6 := by
      have hfl_len : ∀ xs : List Int, (xs.flatMap (fun z => [z - delta6, z + delta6])).length = 2 * xs.length := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
      have hpts_bd : ∀ (zs : List Int) (c : Int), 0 ≤ c → c ≤ 10 ^ 6 →
          zs.Pairwise (fun x y => x + 2 * delta6 ≤ y) →
          (∀ z ∈ zs, c + delta6 ≤ z ∧ z + delta6 ≤ 10 ^ 6) →
          ∀ j : ℕ, j < (c :: zs.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]).length / 2 →
            0 ≤ (c :: zs.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]).getD (2 * j) 0 ∧
            (c :: zs.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]).getD (2 * j) 0 ≤
              (c :: zs.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]).getD (2 * j + 1) 0 ∧
            (c :: zs.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]).getD (2 * j + 1) 0 ≤ 10 ^ 6 := by
        intro zs; induction zs with
        | nil =>
          intro c hc0 hc1 _ _ j hj
          simp only [List.flatMap_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hj
          have hj0 : j = 0 := by omega
          subst hj0; simp only [mul_zero, zero_add, List.getD_cons_zero, List.getD_cons_succ]
          exact ⟨hc0, hc1, le_rfl⟩
        | cons z rest ih =>
          intro c hc0 hc1 hpw hz j hj
          have hz0 := hz z List.mem_cons_self
          have hfl := hfl_len rest
          cases j with
          | zero =>
            simp only [List.flatMap_cons, List.cons_append, mul_zero, zero_add,
              List.getD_cons_zero, List.getD_cons_succ]
            omega
          | succ m =>
            have h := ih (z + delta6) (by omega) (by omega) (List.pairwise_cons.mp hpw).2
              (fun z' hz' => ⟨by have := (List.pairwise_cons.mp hpw).1 z' hz'; omega, (hz z' (List.mem_cons_of_mem _ hz')).2⟩)
              m (by simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, hfl] at hj ⊢; omega)
            simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
              show 2 * (m + 1) = (2 * m).succ.succ by omega,
              show 2 * (m + 1) + 1 = (2 * m + 1).succ.succ by omega,
              List.getD_cons_succ] using h
      have hres := hpts_bd zs6 0 le_rfl (by omega) hz_sorted (fun z hz => by simpa using hz_bounds z hz) k (List.mem_range.mp hk)
      have hp := Prod.mk.inj he
      rw [← hp.1, ← hp.2]; exact hres
    exact hgap_const ((a : ℝ) / 10 ^ 6) ((b : ℝ) / 10 ^ 6)
      (div_nonneg (Int.cast_nonneg ha0.1) (by positivity))
      (div_le_div_of_nonneg_right (Int.cast_le.mpr ha0.2.1) (by positivity))
      ((div_le_one (by positivity)).mpr (by exact_mod_cast ha0.2.2))
      (List.mem_map.mpr ⟨k, hk, by
        have hp := Prod.mk.inj he
        exact Prod.ext (congrArg (fun x : ℤ => (x : ℝ) / 10 ^ 6) hp.1) (congrArg (fun x : ℤ => (x : ℝ) / 10 ^ 6) hp.2)⟩)
  obtain ⟨gTot, hg_m, hg_le⟩ := hgs_sound 0 zs6 ⟨0, 0⟩ 0 le_rfl (by omega) hz_sorted
    (fun z hz => by simpa using hz_bounds z hz) hgc' (by simp [Ivl.Mem])
  obtain ⟨zTot, hz_m, hz_le⟩ := hzb_sound zs6 ⟨0, 0⟩ 0 hz_bounds (by simp [Ivl.Mem])
  have hsum_m := Ivl.mem_add hg_m hz_m
  unfold checkI0BoundFast at hchk
  have hhi : (checkI0BoundFast.gapSum S cs cScale ([0] ++ zs6.flatMap (fun z => [z - delta6, z + delta6]) ++ [10 ^ 6]) ⟨0, 0⟩ |>.add
      (zs6.foldl _ ⟨0, 0⟩)).hi ≤ I0_ubS := of_decide_eq_true hchk
  have htot_le : gTot + zTot ≤ (I0_ubS : ℝ) / (S : ℝ) :=
    hsum_m.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) hSR.le)
  have h0 : ((0 : Int) : ℝ) / 10 ^ 6 = 0 := by norm_num
  rw [h0] at hg_le
  linarith

/-- Additivity of `checkI2RangeSum` so `N2 = 200` splits into 8 fast `decide` chunks of 25. -/
lemma checkI2RangeSum_split (S : Nat) (d2 : List Int) (cScale N2 lo mid hi : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    checkI2RangeSum S d2 cScale N2 lo hi ≤
      checkI2RangeSum S d2 cScale N2 lo mid + checkI2RangeSum S d2 cScale N2 mid hi := by
  have hfold_hi : ∀ (l : List Nat) (acc : Ivl),
      (l.foldl (fun (a : Ivl) (k : Nat) => a.add (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs) acc).hi =
      acc.hi + (l.map fun (k : Nat) => (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.hi).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; unfold Ivl.add; dsimp only; omega
  have heq : ∀ a b : Nat, a ≤ b →
      checkI2RangeSum S d2 cScale N2 a b =
      (((List.range (b - a)).map (· + a)).map fun (k : Nat) =>
        (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.hi).sum := by
    intro a b _
    unfold checkI2RangeSum
    have hmap : ∀ (xs : List Nat) (acc : Ivl),
        xs.foldl (fun (acc : Ivl) (k : Nat) =>
          let idx := a + k
          let vI := Ivl.ofRat S (2 * idx + 1) (2 * N2)
          acc.add (ivlEvalChebStep S d2 (4 * cScale) 1 vI).abs) acc =
        (xs.map (· + a)).foldl (fun (acc : Ivl) (k : Nat) => acc.add (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs) acc := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons x xt ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons]
        have hidx : (2 * ((a + x : Nat) : Int) + 1 : Int) = ((2 * (x + a) + 1 : Nat) : Int) := by push_cast; ring
        rw [hidx, ih]
    rw [hmap, hfold_hi]; simp
  rw [heq lo hi (h1.trans h2), heq lo mid h1, heq mid hi h2]
  have hr : (List.range (hi - lo)).map (· + lo) =
      (List.range (mid - lo)).map (· + lo) ++ (List.range (hi - mid)).map (· + mid) := by
    have hsub : hi - lo = (mid - lo) + (hi - mid) := by omega
    rw [hsub, List.range_add, List.map_append, List.map_map]; congr 1
    simp only [List.map_map, Function.comp_def]; congr 1; funext k; omega
  rw [hr, List.map_append, List.sum_append]

/-- Soundness of `checkI2RangeSum`: composite midpoint rule on `[0, 1]` with `M3 / (4 * N2)` error. -/
lemma checkI2RangeSum_sound {S cScale N2 : Nat} (hS : 0 < S) (hcS : 0 < cScale) (hN2 : 0 < N2)
    {cs d2 : List Int} {M3 : Nat} {sumUb : Int}
    (hd2_len : d2.length ≤ 128)
    (hD2 : ∀ v : ℝ, deriv (deriv (evalEvenChebR cs cScale)) v = evalChebIntR d2 (4 * cScale) v)
    (hD3 : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv (deriv (deriv (evalEvenChebR cs cScale))) v| ≤ (M3 : ℝ))
    (hsum : checkI2RangeSum S d2 cScale N2 0 N2 ≤ sumUb) :
    ∫ v in (0 : ℝ)..1, |deriv (deriv (evalEvenChebR cs cScale)) v| ≤
      (sumUb : ℝ) / ((N2 : ℝ) * (S : ℝ)) + (M3 : ℝ) / (4 * (N2 : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hNR : (0 : ℝ) < (N2 : ℝ) := by exact_mod_cast hN2
  let P := evalEvenChebR cs cScale
  have hP_sm : ContDiff ℝ ⊤ P := by
    have he : P = fun w => ∑ j ∈ Finset.range cs.length, ((cs.getD j 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w := by
      ext w; exact list_range_sum_eq_finset_sum cs.length _
    rw [he]; exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_eval_poly _)
  have hcont2 : Continuous (deriv (deriv P)) :=
    (hP_sm.deriv' (n := ⊤)).continuous_deriv (by simp)
  have hfold_hi : ∀ (l : List Nat) (acc : Ivl),
      (l.foldl (fun (a : Ivl) (k : Nat) => a.add (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs) acc).hi =
      acc.hi + (l.map fun (k : Nat) => (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.hi).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; simp only [Ivl.add]; omega
  have hstep' : ∀ k : ℕ, k < N2 →
      ∫ v in ((k : ℝ) / (N2 : ℝ))..(((k + 1 : ℕ) : ℝ) / (N2 : ℝ)), |deriv (deriv P) v| ≤
        ((ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.hi : ℝ) / ((N2 : ℝ) * (S : ℝ)) +
          (M3 : ℝ) / (4 * (N2 : ℝ) ^ 2) := fun k hk => by
    set mid : ℝ := ((2 * k + 1 : ℕ) : ℝ) / (2 * (N2 : ℝ))
    have hmid_mem : mid ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [mid]; exact le_trans (by norm_num) (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))),
      (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * N2))⟩
    have hvI : (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2)).Mem S mid := by
      simpa [mid, Nat.cast_mul, Nat.cast_ofNat] using Ivl.mem_ofRat hS (by omega : 0 < 2 * N2) ((2 * k + 1 : Nat) : Int)
    have hp2 : (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.Mem S |deriv (deriv P) mid| := by
      rw [hD2]; exact Ivl.mem_abs hS (ivlEvalChebStep_sound_full hS (by omega) d2 hd2_len hvI)
    have ha_le : (k : ℝ) / (N2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N2 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNR.le
    have hlin_int : ∫ v in ((k : ℝ) / (N2 : ℝ))..(((k + 1 : ℕ) : ℝ) / (N2 : ℝ)), |v - mid| = 1 / (4 * (N2 : ℝ) ^ 2) := by
      have ha_m : (k : ℝ) / (N2 : ℝ) ≤ mid := by dsimp [mid]; push_cast; field_simp [hNR.ne']; linarith
      have hm_b : mid ≤ ((k + 1 : ℕ) : ℝ) / (N2 : ℝ) := by dsimp [mid]; push_cast; field_simp [hNR.ne']; linarith
      have hcont_abs : Continuous (fun v : ℝ => |v - mid|) := (continuous_id.sub continuous_const).abs
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_abs.intervalIntegrable (μ := volume) ((k : ℝ) / (N2 : ℝ)) mid)
        (hcont_abs.intervalIntegrable (μ := volume) mid (((k + 1 : ℕ) : ℝ) / (N2 : ℝ)))]
      have hl : ∫ v in ((k : ℝ) / (N2 : ℝ))..mid, |v - mid| = ∫ v in ((k : ℝ) / (N2 : ℝ))..mid, (mid - v) :=
        intervalIntegral.integral_congr fun v hv => by rw [uIcc_of_le ha_m] at hv; rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]; ring
      have hr : ∫ v in mid..(((k + 1 : ℕ) : ℝ) / (N2 : ℝ)), |v - mid| = ∫ v in mid..(((k + 1 : ℕ) : ℝ) / (N2 : ℝ)), (v - mid) :=
        intervalIntegral.integral_congr fun v hv => by rw [uIcc_of_le hm_b] at hv; exact abs_of_nonneg (sub_nonneg.mpr hv.1)
      have h1 : ∫ v in ((k : ℝ) / (N2 : ℝ))..mid, (mid - v) = -((mid - mid) ^ 2) / 2 - -((mid - (k : ℝ) / (N2 : ℝ)) ^ 2) / 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -((mid - x) ^ 2) / 2)
          (fun v _ => ((((hasDerivAt_id v).const_sub mid).pow 2).neg.div_const 2).congr_deriv (by simp))
          ((continuous_const.sub continuous_id).intervalIntegrable (μ := volume) _ _)
      have h2 : ∫ v in mid..(((k + 1 : ℕ) : ℝ) / (N2 : ℝ)), (v - mid) = ((((k + 1 : ℕ) : ℝ) / (N2 : ℝ) - mid) ^ 2) / 2 - ((mid - mid) ^ 2) / 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => ((x - mid) ^ 2) / 2)
          (fun v _ => ((((hasDerivAt_id v).sub_const mid).pow 2).div_const 2).congr_deriv (by simp))
          ((continuous_id.sub continuous_const).intervalIntegrable (μ := volume) _ _)
      rw [hl, hr, h1, h2]; dsimp [mid]; push_cast; field_simp [hNR.ne']; ring
    calc _ ≤ ∫ v in ((k : ℝ) / (N2 : ℝ))..(((k + 1 : ℕ) : ℝ) / (N2 : ℝ)), (|deriv (deriv P) mid| + (M3 : ℝ) * |v - mid|) := by
          refine intervalIntegral.integral_mono_on ha_le (hcont2.abs.intervalIntegrable (μ := volume) _ _)
            (Continuous.intervalIntegrable (μ := volume) (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs)) _ _) fun v hv => ?_
          have hv1 : v ∈ Icc (-1 : ℝ) 1 := ⟨le_trans (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) hNR.le]) hv.1,
            le_trans hv.2 ((div_le_one hNR).mpr (by exact_mod_cast (by omega : k + 1 ≤ N2)))⟩
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := deriv (deriv P)) (f' := deriv (deriv (deriv P))) (s := Icc (-1 : ℝ) 1) (x := mid) (y := v)
            (fun x _ => (((hP_sm.deriv' (n := ⊤)).deriv' (n := ⊤)).differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
            (fun x hx => by simpa [Real.norm_eq_abs] using hD3 x hx)
            (convex_Icc _ _) hmid_mem hv1
          simp only [Real.norm_eq_abs] at hmv
          have htri := abs_add_le (deriv (deriv P) v - deriv (deriv P) mid) (deriv (deriv P) mid)
          rw [sub_add_cancel] at htri; linarith
      _ = (1 / (N2 : ℝ)) * |deriv (deriv P) mid| + (M3 : ℝ) / (4 * (N2 : ℝ) ^ 2) := by
          rw [intervalIntegral.integral_add (f := fun _ => |deriv (deriv P) mid|) (g := fun v => (M3 : ℝ) * |v - mid|)
            (intervalIntegrable_const (μ := volume))
            (Continuous.intervalIntegrable (μ := volume) (continuous_const.mul (continuous_id.sub continuous_const).abs) _ _),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hlin_int]
          push_cast; field_simp [hNR.ne']; ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hp2.2 (by positivity : 0 ≤ 1 / (N2 : ℝ))
          linarith [show (1 / (N2 : ℝ)) * (((ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.hi : ℝ) / (S : ℝ)) =
            ((ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.hi : ℝ) / ((N2 : ℝ) * (S : ℝ)) by ring]
  have htel : ∀ m : ℕ, ∫ v in (0 : ℝ)..((m : ℝ) / (N2 : ℝ)), |deriv (deriv P) v| =
      ∑ k ∈ Finset.range m, ∫ v in ((k : ℝ) / (N2 : ℝ))..(((k + 1 : ℕ) : ℝ) / (N2 : ℝ)), |deriv (deriv P) v| := fun m => by
    induction m with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals (hcont2.abs.intervalIntegrable _ _) (hcont2.abs.intervalIntegrable _ _)]
  have hfull : ∫ v in (0 : ℝ)..1, |deriv (deriv P) v| =
      ∑ k ∈ Finset.range N2, ∫ v in ((k : ℝ) / (N2 : ℝ))..(((k + 1 : ℕ) : ℝ) / (N2 : ℝ)), |deriv (deriv P) v| := by
    have := htel N2; rwa [div_self hNR.ne'] at this
  rw [hfull]
  calc _ ≤ ∑ k ∈ Finset.range N2, (((ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.hi : ℝ) / ((N2 : ℝ) * (S : ℝ)) + (M3 : ℝ) / (4 * (N2 : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k hk => hstep' k (Finset.mem_range.mp hk)
    _ = ((∑ k ∈ Finset.range N2, ((ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.hi : ℝ)) / ((N2 : ℝ) * (S : ℝ))) + (M3 : ℝ) / (4 * (N2 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; congr 1; field_simp [hNR.ne']
    _ ≤ (sumUb : ℝ) / ((N2 : ℝ) * (S : ℝ)) + (M3 : ℝ) / (4 * (N2 : ℝ)) := by
        refine add_le_add ?_ le_rfl
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        unfold checkI2RangeSum at hsum
        rw [Nat.sub_zero] at hsum
        simp only [Nat.zero_add] at hsum
        have hsum_cast : ((List.range N2).foldl (fun (a : Ivl) (k : Nat) => a.add (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs) ⟨0, 0⟩).hi ≤ sumUb := by
          have heq_f : (fun (a : Ivl) (k : Nat) => a.add (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs) =
              (fun (acc : Ivl) (k : Nat) => acc.add (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S (2 * (k : Int) + 1) (2 * N2))).abs) := by
            funext a k; congr 3
          rw [heq_f]; exact hsum
        rw [hfold_hi, zero_add] at hsum_cast
        have heq_s : (∑ k ∈ Finset.range N2, ((ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.hi : ℝ)) =
            (((List.range N2).map fun (k : Nat) => (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S ((2 * k + 1 : Nat) : Int) (2 * N2))).abs.hi).sum : ℝ) := by
          have hcl : ∀ (n : ℕ) (g : ℕ → Int),
              (∑ k ∈ Finset.range n, (g k : ℝ)) = (((List.range n).map g).sum : ℝ) := fun n g => by
            induction n with
            | zero => simp
            | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
          exact hcl N2 _
        rw [heq_s]; exact_mod_cast hsum_cast

/-- Soundness of `checkZeroBinM2Fast`. -/
lemma checkZeroBinM2Fast_sound {S cScale : Nat} (hS : 0 < S) (hcS : 0 < cScale)
    {cs d2 : List Int} {M3 loNum hiNum den sub : Nat} {m2UbS : Int}
    (hd2_len : d2.length ≤ 128) (hden : 0 < den) (hsub : 0 < sub) (hlh : loNum ≤ hiNum) (hhi : hiNum ≤ den)
    (hD2 : ∀ v : ℝ, deriv (deriv (evalEvenChebR cs cScale)) v = evalChebIntR d2 (4 * cScale) v)
    (hD3 : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv (deriv (deriv (evalEvenChebR cs cScale))) v| ≤ (M3 : ℝ))
    (hchk : checkZeroBinM2Fast S d2 cScale (M3 : Int) loNum hiNum den sub m2UbS = true) :
    ∀ v ∈ Icc ((loNum : ℝ) / (den : ℝ)) ((hiNum : ℝ) / (den : ℝ)),
      |deriv (deriv (evalEvenChebR cs cScale)) v| ≤ (m2UbS : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hsubR : (0 : ℝ) < (sub : ℝ) := by exact_mod_cast hsub
  let P := evalEvenChebR cs cScale
  have hP_sm : ContDiff ℝ ⊤ P := by
    have he : P = fun w => ∑ j ∈ Finset.range cs.length, ((cs.getD j 0 : ℝ) / (cScale : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w := by
      ext w; exact list_range_sum_eq_finset_sum cs.length _
    rw [he]; exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_eval_poly _)
  intro v hv
  set w : ℝ := ((hiNum : ℝ) - (loNum : ℝ)) / (den : ℝ)
  have hw_nn : 0 ≤ w := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlh)) hdenR.le
  -- Locate subinterval index `k < sub`
  obtain ⟨k, hk_lt, hk_mem⟩ : ∃ k : ℕ, k < sub ∧
      |v - (((2 * sub * loNum + (2 * k + 1) * (hiNum - loNum) : Nat) : ℝ) / ((2 * sub * den : Nat) : ℝ))| ≤
        (((hiNum - loNum : Nat) : ℝ) / ((2 * sub * den : Nat) : ℝ)) := by
    by_cases heq : loNum = hiNum
    · refine ⟨0, hsub, ?_⟩
      subst heq
      have hveq : v = (loNum : ℝ) / (den : ℝ) := le_antisymm hv.2 hv.1
      rw [hveq]; simp only [Nat.sub_self, mul_zero, add_zero, zero_div]
      rw [show ((2 * sub * loNum : Nat) : ℝ) / ((2 * sub * den : Nat) : ℝ) = (loNum : ℝ) / (den : ℝ) by
        push_cast; exact mul_div_mul_left _ _ (by positivity : (2 * (sub : ℝ)) ≠ 0)]
      simp
    · have hw_pos : 0 < w := div_pos (sub_pos.mpr (by exact_mod_cast lt_of_le_of_ne hlh heq)) hdenR
      set t := (v - (loNum : ℝ) / (den : ℝ)) / (w / (sub : ℝ))
      have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hv.1) (div_pos hw_pos hsubR).le
      have ht_le : t ≤ (sub : ℝ) := (div_le_iff₀ (div_pos hw_pos hsubR)).mpr (by
        have : (sub : ℝ) * (w / (sub : ℝ)) = w := by field_simp [hsubR.ne']
        rw [this]; dsimp [w]; rw [sub_div]; linarith [hv.2])
      let k : ℕ := min (sub - 1) (Nat.floor t)
      have hk : k < sub := lt_of_le_of_lt (min_le_left _ _) (by omega)
      refine ⟨k, hk, ?_⟩
      have hk_lo : (k : ℝ) ≤ t := by
        by_cases hfl : Nat.floor t ≤ sub - 1
        · have : k = Nat.floor t := min_eq_right hfl; rw [this]; exact Nat.floor_le ht_nn
        · have : k = sub - 1 := min_eq_left (by omega)
          have hfl_ge : (sub : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast (by omega : sub ≤ Nat.floor t)
          rw [this, Nat.cast_sub (by omega : 1 ≤ sub)]; push_cast; linarith [Nat.floor_le ht_nn, hfl_ge]
      have hk_hi : t ≤ (k : ℝ) + 1 := by
        by_cases hfl : Nat.floor t ≤ sub - 1
        · have : k = Nat.floor t := min_eq_right hfl; rw [this]; exact (Nat.lt_floor_add_one t).le
        · have : k = sub - 1 := min_eq_left (by omega)
          rw [this, Nat.cast_sub (by omega : 1 ≤ sub)]; push_cast; linarith
      have hv_lo : (loNum : ℝ) / (den : ℝ) + (k : ℝ) * (w / (sub : ℝ)) ≤ v := by
        have := (le_div_iff₀ (div_pos hw_pos hsubR)).mp hk_lo; linarith
      have hv_hi : v ≤ (loNum : ℝ) / (den : ℝ) + ((k : ℝ) + 1) * (w / (sub : ℝ)) := by
        have := (div_le_iff₀ (div_pos hw_pos hsubR)).mp hk_hi; linarith
      have hcast_mid : (((2 * sub * loNum + (2 * k + 1) * (hiNum - loNum) : Nat) : ℝ) / ((2 * sub * den : Nat) : ℝ)) =
          (loNum : ℝ) / (den : ℝ) + ((k : ℝ) + 1 / 2) * (w / (sub : ℝ)) := by
        have hsub : ((hiNum - loNum : Nat) : ℝ) = (hiNum : ℝ) - (loNum : ℝ) := Nat.cast_sub hlh
        push_cast; rw [hsub]; dsimp [w]; field_simp [hdenR.ne', hsubR.ne']
      have hcast_hw : (((hiNum - loNum : Nat) : ℝ) / ((2 * sub * den : Nat) : ℝ)) = w / (2 * (sub : ℝ)) := by
        have hsub : ((hiNum - loNum : Nat) : ℝ) = (hiNum : ℝ) - (loNum : ℝ) := Nat.cast_sub hlh
        push_cast; rw [hsub]; dsimp [w]; field_simp [hdenR.ne', hsubR.ne']
      have hh : (1 / 2 : ℝ) * (w / (sub : ℝ)) = w / (2 * (sub : ℝ)) := by ring
      rw [hcast_mid, hcast_hw, abs_le]; constructor <;> linarith [hv_lo, hv_hi, hh]
  set midNum := 2 * sub * loNum + (2 * k + 1) * (hiNum - loNum)
  set wNum := hiNum - loNum
  set mid : ℝ := (midNum : ℝ) / ((2 * sub * den : Nat) : ℝ)
  set hw : ℝ := (wNum : ℝ) / ((2 * sub * den : Nat) : ℝ)
  have hmid_mem : mid ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [mid]; exact le_trans (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    (div_le_one (by positivity)).mpr (by
      have h1 : (2 * k + 1) * (hiNum - loNum) ≤ 2 * sub * (hiNum - loNum) := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * sub * loNum + 2 * sub * (hiNum - loNum) = 2 * sub * hiNum := by rw [← Nat.mul_add, Nat.add_sub_of_le hlh]
      exact_mod_cast (le_trans (Nat.add_le_add_left h1 _) (h2.le.trans (Nat.mul_le_mul_left _ hhi))) : (midNum : ℝ) ≤ ((2 * sub * den : Nat) : ℝ))⟩
  have hv_mem : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1, div_nonneg (Nat.cast_nonneg (α := ℝ) loNum) hdenR.le],
    hv.2.trans ((div_le_one hdenR).mpr (by exact_mod_cast hhi))⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := deriv (deriv P)) (f' := deriv (deriv (deriv P))) (s := Icc (-1 : ℝ) 1)
    (fun x _ => (((hP_sm.deriv' (n := ⊤)).deriv' (n := ⊤)) |>.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
    (fun x hx => by simpa [Real.norm_eq_abs] using hD3 x hx)
    (convex_Icc _ _) hmid_mem hv_mem
  simp only [Real.norm_eq_abs] at hmv
  have htri := abs_add_le (deriv (deriv P) v - deriv (deriv P) mid) (deriv (deriv P) mid)
  rw [sub_add_cancel] at htri
  have hsub_bd : |deriv (deriv P) v| ≤ |deriv (deriv P) mid| + hw * (M3 : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hk_mem (Nat.cast_nonneg M3)]
  have hvI := Ivl.mem_ofRat hS (by positivity : 0 < 2 * sub * den) midNum
  have hhwI := Ivl.mem_ofRat hS (by positivity : 0 < 2 * sub * den) wNum
  have hp2 : (ivlEvalChebStep S d2 (4 * cScale) 1 (Ivl.ofRat S midNum (2 * sub * den))).abs.Mem S |deriv (deriv P) mid| := by
    rw [hD2]; exact Ivl.mem_abs hS (ivlEvalChebStep_sound_full hS (by omega) d2 hd2_len hvI)
  have htot := Ivl.mem_add hp2 (Ivl.mem_mul hS hhwI (Ivl.mem_point hS M3))
  have hk_ok := of_decide_eq_true (List.all_eq_true.mp hchk k (List.mem_range.mpr hk_lt))
  exact hsub_bd.trans (htot.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hk_ok) hSR.le))



/-! ### Certificate Data & Pure-Kernel `decide` Lemmas -/

def d1Lam100 : List Int := [
  0, -43078482098088, 0, 142439604901720, 0, -274693947072264,
  0, 420177927806136, 0, -479257250738376, 0, 332282350342624,
  0, -28511617474880, 0, -198730187945752, 0, 196365651127592,
  0, -50575139814352, 0, -63585277337072, 0, 76899674207360,
  0, -34874938925344, 0, -1562016034824, 0, 12693346369704,
  0, -8770779381096, 0, 2827419090840, 0, 155248648640,
  0, -711876310912, 0, 428116084224, 0, -140981262336,
  0, 15995850600, 0, 11566054680, 0, -8815617960,
  0, 3450313368, 0, -841115232, 0, 70812304,
  0, 47879800, 0, -30446952, 0, 10627024,
  0, -2554736, 0, 375632, 0, 16208,
  0, -28408, 0, 14840
]
def d2Lam100 : List Int := [
  38597190056688, 0, 249508308505728, 0, -1459766950314912, 0,
  4034111991130368, 0, -7730869987441440, 0, 9522391039140096, 0,
  -5098032375935360, 0, -3615428267241600, 0, 8308383009503520, 0,
  -5044481267172736, 0, -1200770641281984, 0, 4140392655032064, 0,
  -2934377372045056, 0, 553116520489344, 0, 721814252250336, 0,
  -750613926635328, 0, 336962716620576, 0, -36256603370304, 0,
  -57991414179904, 0, 47366279835072, 0, -19419829303872, 0,
  3701097719232, 0, 949811416032, 0, -1132078426368, 0,
  525257750112, 0, -151003670016, 0, 20583837312, 0,
  5571628864, 0, -4961927136, 0, 1979977920, 0,
  -527999744, 0, 95355840, 0, 696576, 0,
  -3517504, 0, 4095840
]
def d3Lam100 : List Int := [
  0, -184977302025216, 0, -2181043770071040, 0, 21175227434967552,
  0, -75643460352161280, 0, 171744379245964800, 0, -209151262319639040,
  0, 35554291725258240, 0, 238018274690787840, 0, -293718237917437440,
  0, 69484413318999552, 0, 165546064621558272, 0, -198808489021263360,
  0, 82891738695062016, 0, 25367620564170240, 0, -55475575687867392,
  0, 34598095508371968, 0, -8533132219061760, 0, -3602234160700416,
  0, 4748529481205760, 0, -2451145053725184, 0, 656027634894336,
  0, 34243218063360, 0, -132923591158272, 0, 75378839293440,
  0, -25470648728064, 0, 4730085275136, 0, 448647114240,
  0, -754824720384, 0, 356646958080, 0, -102707919360,
  0, 24012019200, 0, 363770880, 0, 185447424,
  0, 1114068480
]

def d1Lam035 : List Int := [
  0, -56465964624872, 0, 181284191969920, 0, -330276049489152,
  0, 481531653497616, 0, -570131615439664, 0, 536118815252976,
  0, -391441047578640, 0, 213604177028120, 0, -76668972105512,
  0, 5180457173920, 0, 16951376444160, 0, -15933784025056,
  0, 9408698132384, 0, -4320786924904, 0, 1643028016824,
  0, -529887085776, 0, 145546473520, 0, -33476569152,
  0, 6048403680, 0, -647581640, 0, -75864840,
  0, 70802352, 0, -26456304, 0, 7516904,
  0, -1840024, 0, 383176, 0, -88776
]
def d2Lam035 : List Int := [
  52687733825552, 0, 331239326150592, 0, -1844170977488448, 0,
  4761350012294592, 0, -8721536285638656, 0, 11803201870189248, 0,
  -11786026000941696, 0, 8568908473147584, 0, -4247342148539616, 0,
  966147954635200, 0, 572433209417280, 0, -851482411892160, 0,
  614425718412992, 0, -326444094825408, 0, 140200893064224, 0,
  -50390356887360, 0, 15315641748864, 0, -3896492755776, 0,
  790226925504, 0, -104936819136, 0, -3914083296, 0,
  8527750464, 0, -3650254080, 0, 1111880640, 0,
  -301297312, 0, 59347392, 0, -18820512
]
def d3Lam035 : List Int := [
  0, -599940515126784, 0, -3249855124331520, 0, 26256880515483648,
  0, -88015519779586560, 0, 191073641360850432, 0, -281054433446719488,
  0, 284674814598481920, 0, -195184059897782784, 0, 76645837608752640,
  0, 7083184875018240, 0, -38711471878364160, 0, 36218980368145920,
  0, -22765888599501312, 0, 11184297262341120, 0, -4518202760851968,
  0, 1528640065631232, 0, -431762078223360, 0, 98160936562176,
  0, -15631740710400, 0, 318655798272, 0, 944909125632,
  0, -487752952320, 0, 154691765760, 0, -49894272000,
  0, 7954811904, 0, -3914666496
]

def lam100Leaves : List (Int × Int × Int) := [
  (0, 13810100, 1), (13810100, 20715150, 1), (20715150, 24167675, 1), (24167675, 25893937, 1),
  (25893937, 27620200, 1), (27820200, 30841437, -1), (30841437, 33862675, -1), (33862675, 39905150, -1),
  (39905150, 45947625, -1), (45947625, 48968862, -1), (48968862, 50479481, -1), (50479481, 51990100, -1),
  (52190100, 54622812, 1), (54622812, 57055525, 1), (57055525, 61920950, 1), (61920950, 66786375, 1),
  (66786375, 69219087, 1), (69219087, 70435443, 1), (70435443, 71043621, 1), (71043621, 71651800, 1),
  (71851800, 72990825, -1), (72990825, 74129850, -1), (74129850, 76407900, -1), (76407900, 78685950, -1),
  (78685950, 80964000, -1), (80964000, 83242050, -1), (83242050, 84381075, -1), (84381075, 85520100, -1),
  (85520100, 86659125, -1), (86659125, 87798150, -1), (87798150, 88367662, -1), (88367662, 88937175, -1),
  (88937175, 89506687, -1), (89506687, 89791443, -1), (89791443, 90076200, -1), (90276200, 90580068, 1),
  (90580068, 90883937, 1), (90883937, 91491675, 1), (91491675, 92099412, 1), (92099412, 92707150, 1),
  (92707150, 93314887, 1), (93314887, 93922625, 1), (93922625, 94530362, 1), (94530362, 95138100, 1),
  (95138100, 95745837, 1), (95745837, 96353575, 1), (96353575, 96961312, 1), (96961312, 97569050, 1),
  (97569050, 98176787, 1), (98176787, 98784525, 1), (98784525, 99392262, 1), (99392262, 100000000, 1)
]
def lam035Leaves : List (Int × Int × Int) := [
  (0, 11712450, 1), (11712450, 17568675, 1), (17568675, 20496787, 1), (20496787, 21960843, 1),
  (21960843, 23424900, 1), (23624900, 27190487, -1), (27190487, 30756075, -1), (30756075, 37887250, -1),
  (37887250, 45018425, -1), (45018425, 48584012, -1), (48584012, 50366806, -1), (50366806, 51258203, -1),
  (51258203, 52149600, -1), (52349600, 53959818, 1), (53959818, 55570037, 1), (55570037, 58790475, 1),
  (58790475, 62010912, 1), (62010912, 65231350, 1), (65231350, 68451787, 1), (68451787, 70062006, 1),
  (70062006, 71672225, 1), (71672225, 73282443, 1), (73282443, 74892662, 1), (74892662, 75697771, 1),
  (75697771, 76502881, 1), (76502881, 77307990, 1), (77307990, 77710545, 1), (77710545, 78113100, 1),
  (78313100, 78651957, -1), (78651957, 78990815, -1), (78990815, 79668531, -1), (79668531, 80346246, -1),
  (80346246, 81023962, -1), (81023962, 82379393, -1), (82379393, 83734825, -1), (83734825, 85090256, -1),
  (85090256, 86445687, -1), (86445687, 87123402, -1), (87123402, 87801118, -1), (87801118, 88478834, -1),
  (88478834, 89156550, -1), (89156550, 89834265, -1), (89834265, 90511981, -1), (90511981, 91189696, -1),
  (91189696, 91867412, -1), (91867412, 92545127, -1), (92545127, 93222843, -1), (93222843, 93900559, -1),
  (93900559, 94578275, -1), (94578275, 95255990, -1), (95255990, 95933706, -1), (95933706, 96272563, -1),
  (96272563, 96611421, -1), (96611421, 96950279, -1), (96950279, 97289137, -1), (97289137, 97627994, -1),
  (97627994, 97966852, -1), (97966852, 98305710, -1), (98305710, 98644568, -1), (98644568, 98983426, -1),
  (98983426, 99322284, -1), (99322284, 99661142, -1), (99661142, 100000000, -1)
]

def lam100Gaps : List (Int × Int × Int) := [(0, 27620200, 1), (27820200, 51990100, -1), (52190100, 71651800, 1), (71851800, 90076200, -1), (90276200, 100000000, 1)]
def lam035Gaps : List (Int × Int × Int) := [(0, 23424900, 1), (23624900, 52149600, -1), (52349600, 78113100, 1), (78313100, 100000000, -1)]

def cN1Ivl22 : Ivl := ⟨322237602354 * 10 ^ 10, 322237602355 * 10 ^ 10⟩
def cN035Ivl22 : Ivl := ⟨513662282990 * 10 ^ 10, 513662282992 * 10 ^ 10⟩

lemma lam100_deriv_eqs :
    d1Lam100 = chebDerivX2 (evenToFullInt cLam100) ∧
    d2Lam100 = chebDerivX2 d1Lam100 ∧
    d3Lam100 = chebDerivX2 d2Lam100 ∧
    sumAbsList d3Lam100 ≤ 2125 * (8 * S14) := by decide +kernel

lemma lam035_deriv_eqs :
    d1Lam035 = chebDerivX2 (evenToFullInt cLam035) ∧
    d2Lam035 = chebDerivX2 d1Lam035 ∧
    d3Lam035 = chebDerivX2 d2Lam035 ∧
    sumAbsList d3Lam035 ≤ 1587 * (8 * S14) := by decide +kernel

lemma lam100_cover_ok : checkSignCover lam100Gaps lam100Leaves = true := by decide +kernel
lemma lam035_cover_ok : checkSignCover lam035Gaps lam035Leaves = true := by decide +kernel

lemma lam100_zero_0 : checkZeroBracketFast S22 cLam100 d1Lam100 d2Lam100 S14 2125 (25 * 10 ^ 14) (4 * 10 ^ 18) 277202 1000 (-1) = true := by decide +kernel
lemma lam100_zero_1 : checkZeroBracketFast S22 cLam100 d1Lam100 d2Lam100 S14 2125 (25 * 10 ^ 14) (4 * 10 ^ 18) 520901 1000 1 = true := by decide +kernel
lemma lam100_zero_2 : checkZeroBracketFast S22 cLam100 d1Lam100 d2Lam100 S14 2125 (25 * 10 ^ 14) (4 * 10 ^ 18) 717518 1000 (-1) = true := by decide +kernel
lemma lam100_zero_3 : checkZeroBracketFast S22 cLam100 d1Lam100 d2Lam100 S14 2125 (25 * 10 ^ 14) (4 * 10 ^ 18) 901762 1000 1 = true := by decide +kernel

lemma lam035_zero_0 : checkZeroBracketFast S22 cLam035 d1Lam035 d2Lam035 S14 1587 (10 * 10 ^ 14) (1 * 10 ^ 18) 235249 1000 (-1) = true := by decide +kernel
lemma lam035_zero_1 : checkZeroBracketFast S22 cLam035 d1Lam035 d2Lam035 S14 1587 (10 * 10 ^ 14) (1 * 10 ^ 18) 522496 1000 1 = true := by decide +kernel
lemma lam035_zero_2 : checkZeroBracketFast S22 cLam035 d1Lam035 d2Lam035 S14 1587 (10 * 10 ^ 14) (1 * 10 ^ 18) 782131 1000 (-1) = true := by decide +kernel

lemma lam100_p0_ok : 25 * 10 ^ 14 < (ivlEvalChebStep S22 cLam100 S14 2 ⟨0, 0⟩).lo := by decide +kernel
lemma lam035_p0_ok : 10 * 10 ^ 14 < (ivlEvalChebStep S22 cLam035 S14 2 ⟨0, 0⟩).lo := by decide +kernel

lemma lam100_I0_ok : checkI0BoundFast S22 cLam100 d1Lam100 d2Lam100 S14 2125 zerosLam100 1000 (322636 * 10 ^ 16) = true := by decide +kernel
lemma lam035_I0_ok : checkI0BoundFast S22 cLam035 d1Lam035 d2Lam035 S14 1587 zerosLam035 1000 (339037 * 10 ^ 16) = true := by decide +kernel

lemma lam100_m2_0 : checkZeroBinM2Fast S22 d2Lam100 S14 2125 22039432 42271432 116000000 16 (103 * S22) = true := by decide +kernel
lemma lam100_m2_1 : checkZeroBinM2Fast S22 d2Lam100 S14 2125 50308516 70540516 116000000 16 (72 * S22) = true := by decide +kernel
lemma lam100_m2_2 : checkZeroBinM2Fast S22 d2Lam100 S14 2125 73116088 93348088 116000000 16 (25 * S22) = true := by decide +kernel
lemma lam100_m2_3 : checkZeroBinM2Fast S22 d2Lam100 S14 2125 94488392 114720392 116000000 16 (13 * S22) = true := by decide +kernel
lemma lam035_m2_0 : checkZeroBinM2Fast S22 d2Lam035 S14 1587 9676916 29844916 84000000 16 (104 * S22) = true := by decide +kernel
lemma lam035_m2_1 : checkZeroBinM2Fast S22 d2Lam035 S14 1587 33805664 53973664 84000000 16 (33 * S22) = true := by decide +kernel
lemma lam035_m2_2 : checkZeroBinM2Fast S22 d2Lam035 S14 1587 55615004 75783004 84000000 16 (14 * S22) = true := by decide +kernel

lemma lam100_leaves_0_12 :
    checkSignLeavesFast S22 cLam100 d1Lam100 d2Lam100 S14 2125 (25 * 10 ^ 14) ((lam100Leaves.drop 0).take 13) = true := by decide +kernel
lemma lam100_leaves_13_25 :
    checkSignLeavesFast S22 cLam100 d1Lam100 d2Lam100 S14 2125 (25 * 10 ^ 14) ((lam100Leaves.drop 13).take 13) = true := by decide +kernel
lemma lam100_leaves_26_38 :
    checkSignLeavesFast S22 cLam100 d1Lam100 d2Lam100 S14 2125 (25 * 10 ^ 14) ((lam100Leaves.drop 26).take 13) = true := by decide +kernel
lemma lam100_leaves_39_51 :
    checkSignLeavesFast S22 cLam100 d1Lam100 d2Lam100 S14 2125 (25 * 10 ^ 14) ((lam100Leaves.drop 39).take 13) = true := by decide +kernel
lemma lam035_leaves_0_15 :
    checkSignLeavesFast S22 cLam035 d1Lam035 d2Lam035 S14 1587 (10 * 10 ^ 14) ((lam035Leaves.drop 0).take 16) = true := by decide +kernel
lemma lam035_leaves_16_31 :
    checkSignLeavesFast S22 cLam035 d1Lam035 d2Lam035 S14 1587 (10 * 10 ^ 14) ((lam035Leaves.drop 16).take 16) = true := by decide +kernel
lemma lam035_leaves_32_47 :
    checkSignLeavesFast S22 cLam035 d1Lam035 d2Lam035 S14 1587 (10 * 10 ^ 14) ((lam035Leaves.drop 32).take 16) = true := by decide +kernel
lemma lam035_leaves_48_62 :
    checkSignLeavesFast S22 cLam035 d1Lam035 d2Lam035 S14 1587 (10 * 10 ^ 14) ((lam035Leaves.drop 48).take 15) = true := by decide +kernel

lemma lam100_i2_0_24 :
    checkI2RangeSum S22 d2Lam100 S14 200 0 25 ≤ 10033186286165007840374980 := by decide +kernel
lemma lam100_i2_25_49 :
    checkI2RangeSum S22 d2Lam100 S14 200 25 50 ≤ 4987796079326293744204555 := by decide +kernel
lemma lam100_i2_50_74 :
    checkI2RangeSum S22 d2Lam100 S14 200 50 75 ≤ 12618056459376258150430993 := by decide +kernel
lemma lam100_i2_75_99 :
    checkI2RangeSum S22 d2Lam100 S14 200 75 100 ≤ 13463917695318732345778525 := by decide +kernel
lemma lam100_i2_100_124 :
    checkI2RangeSum S22 d2Lam100 S14 200 100 125 ≤ 11088592481541337384472067 := by decide +kernel
lemma lam100_i2_125_149 :
    checkI2RangeSum S22 d2Lam100 S14 200 125 150 ≤ 2316206810031892433521075 := by decide +kernel
lemma lam100_i2_150_174 :
    checkI2RangeSum S22 d2Lam100 S14 200 150 175 ≤ 395636946436918392806654 := by decide +kernel
lemma lam100_i2_175_199 :
    checkI2RangeSum S22 d2Lam100 S14 200 175 200 ≤ 50860355026765618958567 := by decide +kernel
lemma lam035_i2_0_24 :
    checkI2RangeSum S22 d2Lam035 S14 200 0 25 ≤ 23319539567304274332308916 := by decide +kernel
lemma lam035_i2_25_49 :
    checkI2RangeSum S22 d2Lam035 S14 200 25 50 ≤ 11834182830269524034839636 := by decide +kernel
lemma lam035_i2_50_74 :
    checkI2RangeSum S22 d2Lam035 S14 200 50 75 ≤ 17290700694558938486668451 := by decide +kernel
lemma lam035_i2_75_99 :
    checkI2RangeSum S22 d2Lam035 S14 200 75 100 ≤ 3561987323035108976369858 := by decide +kernel
lemma lam035_i2_100_124 :
    checkI2RangeSum S22 d2Lam035 S14 200 100 125 ≤ 2761291195680475503992136 := by decide +kernel
lemma lam035_i2_125_149 :
    checkI2RangeSum S22 d2Lam035 S14 200 125 150 ≤ 291116080722202407603599 := by decide +kernel
lemma lam035_i2_150_174 :
    checkI2RangeSum S22 d2Lam035 S14 200 150 175 ≤ 100919315912069323850271 := by decide +kernel
lemma lam035_i2_175_199 :
    checkI2RangeSum S22 d2Lam035 S14 200 175 200 ≤ 6203269705012076319403 := by decide +kernel

lemma lam100_nodes_0_1 :
    ([0, 1] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_2_3 :
    ([2, 3] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_4_5 :
    ([4, 5] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_6_7 :
    ([6, 7] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_8_9 :
    ([8, 9] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_10_11 :
    ([10, 11] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_12_13 :
    ([12, 13] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_14_15 :
    ([14, 15] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_16_17 :
    ([16, 17] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_18_19 :
    ([18, 19] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_20_21 :
    ([20, 21] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_22_23 :
    ([22, 23] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_24_25 :
    ([24, 25] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_26_27 :
    ([26, 27] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_28_29 :
    ([28, 29] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_30_31 :
    ([30, 31] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_32_33 :
    ([32, 33] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam100_nodes_34_35 :
    ([34, 35] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_0_1 :
    ([0, 1] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_2_3 :
    ([2, 3] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_4_5 :
    ([4, 5] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_6_7 :
    ([6, 7] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_8_9 :
    ([8, 9] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_10_11 :
    ([10, 11] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_12_13 :
    ([12, 13] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_14_15 :
    ([14, 15] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_16_17 :
    ([16, 17] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_18_19 :
    ([18, 19] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_20_21 :
    ([20, 21] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_22_23 :
    ([22, 23] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_24_25 :
    ([24, 25] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel
lemma lam035_nodes_26_27 :
    ([26, 27] : List Nat).all (checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12)) = true := by decide +kernel


/-! ### Unconditional `WcExact` Certificates & `CertifiedLamWeightsExact` Witnesses -/

private lemma cN1Ivl22_sound : cN1Ivl22.Mem S22 (cNorm 1) := by
  have hc := cNorm_one_tight
  unfold cN1Ivl22 Ivl.Mem S22
  constructor <;> (push_cast; norm_num at hc ⊢; linarith)

private lemma cN035Ivl22_sound : cN035Ivl22.Mem S22 (cNorm (35 / 100)) := by
  have hc := cNorm_035_tight
  unfold cN035Ivl22 Ivl.Mem S22
  constructor <;> (push_cast; norm_num at hc ⊢; linarith)

private lemma lam100_i2_total : checkI2RangeSum S22 d2Lam100 S14 200 0 200 ≤ 200 * 28 * S22 := by
  have s0 := checkI2RangeSum_split S22 d2Lam100 S14 200 0 25 200 (by omega) (by omega)
  have s1 := checkI2RangeSum_split S22 d2Lam100 S14 200 25 50 200 (by omega) (by omega)
  have s2 := checkI2RangeSum_split S22 d2Lam100 S14 200 50 75 200 (by omega) (by omega)
  have s3 := checkI2RangeSum_split S22 d2Lam100 S14 200 75 100 200 (by omega) (by omega)
  have s4 := checkI2RangeSum_split S22 d2Lam100 S14 200 100 125 200 (by omega) (by omega)
  have s5 := checkI2RangeSum_split S22 d2Lam100 S14 200 125 150 200 (by omega) (by omega)
  have s6 := checkI2RangeSum_split S22 d2Lam100 S14 200 150 175 200 (by omega) (by omega)
  have h0 := lam100_i2_0_24; have h1 := lam100_i2_25_49; have h2 := lam100_i2_50_74; have h3 := lam100_i2_75_99
  have h4 := lam100_i2_100_124; have h5 := lam100_i2_125_149; have h6 := lam100_i2_150_174; have h7 := lam100_i2_175_199
  unfold S22 at *
  calc checkI2RangeSum (10 ^ 22) d2Lam100 S14 200 0 200
      ≤ _ := s0
    _ ≤ _ + (_ + (_ + (_ + (_ + (_ + (_ + _)))))) :=
        add_le_add le_rfl (s1.trans (add_le_add le_rfl (s2.trans (add_le_add le_rfl
          (s3.trans (add_le_add le_rfl (s4.trans (add_le_add le_rfl
            (s5.trans (add_le_add le_rfl s6))))))))))
    _ ≤ 200 * 28 * 10 ^ 22 := by linarith [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma lam035_i2_total : checkI2RangeSum S22 d2Lam035 S14 200 0 200 ≤ 200 * 30 * S22 := by
  have s0 := checkI2RangeSum_split S22 d2Lam035 S14 200 0 25 200 (by omega) (by omega)
  have s1 := checkI2RangeSum_split S22 d2Lam035 S14 200 25 50 200 (by omega) (by omega)
  have s2 := checkI2RangeSum_split S22 d2Lam035 S14 200 50 75 200 (by omega) (by omega)
  have s3 := checkI2RangeSum_split S22 d2Lam035 S14 200 75 100 200 (by omega) (by omega)
  have s4 := checkI2RangeSum_split S22 d2Lam035 S14 200 100 125 200 (by omega) (by omega)
  have s5 := checkI2RangeSum_split S22 d2Lam035 S14 200 125 150 200 (by omega) (by omega)
  have s6 := checkI2RangeSum_split S22 d2Lam035 S14 200 150 175 200 (by omega) (by omega)
  have h0 := lam035_i2_0_24; have h1 := lam035_i2_25_49; have h2 := lam035_i2_50_74; have h3 := lam035_i2_75_99
  have h4 := lam035_i2_100_124; have h5 := lam035_i2_125_149; have h6 := lam035_i2_150_174; have h7 := lam035_i2_175_199
  unfold S22 at *
  calc checkI2RangeSum (10 ^ 22) d2Lam035 S14 200 0 200
      ≤ _ := s0
    _ ≤ _ + (_ + (_ + (_ + (_ + (_ + (_ + _)))))) :=
        add_le_add le_rfl (s1.trans (add_le_add le_rfl (s2.trans (add_le_add le_rfl
          (s3.trans (add_le_add le_rfl (s4.trans (add_le_add le_rfl
            (s5.trans (add_le_add le_rfl s6))))))))))
    _ ≤ 200 * 30 * 10 ^ 22 := by linarith [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma sinh_070_le : Real.sinh (7 / 10 : ℝ) ≤ 7586 / 10000 := by
  rw [Real.sinh_eq]
  have hhi := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 7 / 10) 9 (by norm_num)
  have hlo := exp_neg_ge_odd_taylor (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hhi hlo
  norm_num [Nat.factorial] at hhi hlo; linarith

private lemma sinh_087_le : Real.sinh (87 / 100 : ℝ) ≤ 9840 / 10000 := by
  rw [Real.sinh_eq]
  have hhi := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 87 / 100) 10 (by norm_num)
  have hlo := exp_neg_ge_odd_taylor (by norm_num : (0 : ℝ) ≤ 87 / 100) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hhi hlo
  norm_num [Nat.factorial] at hhi hlo; linarith

private lemma exp_neg_070_bounds :
    (2465 / 10000 : ℝ) ≤ Real.exp (-2 * (7 / 10 : ℝ)) ∧ Real.exp (-2 * (7 / 10 : ℝ)) ≤ (2467 / 10000 : ℝ) := by
  have hhi := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 14 / 10) 12 (by norm_num)
  have hlo := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 14 / 10) 12
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hhi hlo
  norm_num [Nat.factorial] at hhi hlo
  rw [show -2 * (7 / 10 : ℝ) = -(14 / 10) by norm_num, Real.exp_neg, inv_eq_one_div]
  constructor
  · rw [le_div_iff₀ (Real.exp_pos _)]; nlinarith
  · rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith

private lemma exp_neg_087_bounds :
    (1754 / 10000 : ℝ) ≤ Real.exp (-2 * (87 / 100 : ℝ)) ∧ Real.exp (-2 * (87 / 100 : ℝ)) ≤ (1756 / 10000 : ℝ) := by
  have hhi := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 174 / 100) 14 (by norm_num)
  have hlo := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 174 / 100) 14
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hhi hlo
  norm_num [Nat.factorial] at hhi hlo
  rw [show -2 * (87 / 100 : ℝ) = -(174 / 100) by norm_num, Real.exp_neg, inv_eq_one_div]
  constructor
  · rw [le_div_iff₀ (Real.exp_pos _)]; nlinarith
  · rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith

/-- Helper: `exp x ≤ ub` via interval arithmetic check at `S22`. -/
private lemma exp_pos_le_of_ivl {x : ℝ} {xI : Ivl} {m n : Nat} {ub : ℝ}
    (hx : xI.Mem S22 x) (hx0 : 0 ≤ x) (hsm : 2 * (x / (2 ^ m : ℝ)) ≤ (n + 1 : ℝ))
    (hub : ((ivlExpPos S22 m n xI).hi : ℝ) / (S22 : ℝ) ≤ ub) :
    Real.exp x ≤ ub :=
  (ivlExpPos_sound (by decide : 0 < S22) hx hx0 hsm).2.trans hub

private lemma exp_neg_le_of_ivl {x : ℝ} {xI : Ivl} {m n : Nat} {ub : ℝ}
    (hx : xI.Mem S22 x) (hx0 : 0 ≤ x)
    (hub : ((ivlExpNeg S22 m n xI).hi : ℝ) / (S22 : ℝ) ≤ ub) :
    Real.exp (-x) ≤ ub :=
  (ivlExpNeg_sound (by decide : 0 < S22) hx hx0).2.trans hub

/-- Helper: upper bound on `Mstrip` for `lam = 1` (`r = 0.62`) and `lam = 0.35` (`r = 0.90`). -/
private lemma gl_quad_lam100_le :
    (Real.sqrt 2 * 1) * ((560 : ℝ) * (2 * ((100 : ℝ) / (S16 : ℝ)) +
      2 * (2 + (2 + (100 : ℝ) / (S16 : ℝ))) * Real.exp (-2 * (28 : ℝ) * (62 / 100))) /
      (1 - Real.exp (-2 * (62 / 100)))) ≤ 35 / 10 ^ 12 := by
  have he : Real.exp (-2 * (62 / 100 : ℝ)) ≤ 2894 / 10000 := by
    have hlo := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 124 / 100) 10
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hlo
    norm_num [Nat.factorial] at hlo
    rw [show -2 * (62 / 100 : ℝ) = -(124 / 100) by norm_num, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have hpow : Real.exp (-2 * (28 : ℝ) * (62 / 100)) = (Real.exp (-2 * (62 / 100 : ℝ))) ^ 28 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hsq2 : Real.sqrt 2 ≤ 1415 / 1000 := by rw [Real.sqrt_le_iff]; norm_num
  rw [hpow]
  have h28 := pow_le_pow_left₀ (Real.exp_pos _).le he 28
  have hden : 1 - 2894 / 10000 ≤ 1 - Real.exp (-2 * (62 / 100 : ℝ)) := by linarith
  have h1 := div_le_div_of_nonneg_left (show 0 ≤ (560 : ℝ) * (2 * ((100 : ℝ) / (S16 : ℝ)) + 2 * (2 + (2 + (100 : ℝ) / (S16 : ℝ))) * (2894 / 10000 : ℝ) ^ 28) by positivity)
    (by norm_num : (0 : ℝ) < 1 - 2894 / 10000) hden
  calc _ ≤ (1415 / 1000 : ℝ) * ((560 : ℝ) * (2 * ((100 : ℝ) / (S16 : ℝ)) + 2 * (2 + (2 + (100 : ℝ) / (S16 : ℝ))) * (2894 / 10000 : ℝ) ^ 28) / (1 - 2894 / 10000)) := by
        rw [mul_one]; refine mul_le_mul hsq2 ?_ (by positivity) (by norm_num)
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h28 (by positivity))) (by norm_num)) (by linarith [he])).trans h1
    _ ≤ 35 / 10 ^ 12 := by unfold S16; norm_num

private lemma gl_quad_lam035_le :
    (Real.sqrt 2 * (35 / 100)) * ((22 : ℝ) * (2 * ((100 : ℝ) / (S16 : ℝ)) +
      2 * (2 + (2 + (100 : ℝ) / (S16 : ℝ))) * Real.exp (-2 * (20 : ℝ) * (90 / 100))) /
      (1 - Real.exp (-2 * (90 / 100)))) ≤ 35 / 10 ^ 14 := by
  have he : Real.exp (-2 * (90 / 100 : ℝ)) ≤ 1653 / 10000 := by
    have hlo := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 18 / 10) 12
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hlo
    norm_num [Nat.factorial] at hlo
    rw [show -2 * (90 / 100 : ℝ) = -(18 / 10) by norm_num, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have hpow : Real.exp (-2 * (20 : ℝ) * (90 / 100)) = (Real.exp (-2 * (90 / 100 : ℝ))) ^ 20 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hsq2 : Real.sqrt 2 ≤ 1415 / 1000 := by rw [Real.sqrt_le_iff]; norm_num
  rw [hpow]
  have h20 := pow_le_pow_left₀ (Real.exp_pos _).le he 20
  have hden : 1 - 1653 / 10000 ≤ 1 - Real.exp (-2 * (90 / 100 : ℝ)) := by linarith
  calc _ ≤ (1415 / 1000 * (35 / 100) : ℝ) * ((22 : ℝ) * (2 * ((100 : ℝ) / (S16 : ℝ)) + 2 * (2 + (2 + (100 : ℝ) / (S16 : ℝ))) * (1653 / 10000 : ℝ) ^ 20) / (1 - 1653 / 10000)) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by norm_num)
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h20 (by positivity))) (by norm_num)) (by linarith [he])).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden)
    _ ≤ 35 / 10 ^ 14 := by unfold S16; norm_num

private lemma Mstrip_lam100_le :
    let im := (Real.sqrt 2 * 1) * Real.sinh (62 / 100)
    (19001 / 10000 : ℝ) * Real.exp (Real.pi * im ^ 2 + Real.pi * im) ≤ 560 := by
  intro im
  have hs : Real.sinh (62 / 100 : ℝ) ≤ 6605 / 10000 := by
    rw [Real.sinh_eq]
    have hhi := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 62 / 100) 8 (by norm_num)
    have hlo := exp_neg_ge_odd_taylor (by norm_num : (0 : ℝ) ≤ 62 / 100) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hhi hlo
    norm_num [Nat.factorial] at hhi hlo; linarith
  have hsq2 : Real.sqrt 2 ≤ 14143 / 10000 := by rw [Real.sqrt_le_iff]; norm_num
  have him : im ≤ 9342 / 10000 := by
    dsimp [im]; rw [mul_one]
    exact (mul_le_mul hsq2 hs (Real.sinh_nonneg_iff.mpr (by norm_num)) (by norm_num)).trans (by norm_num)
  have him_nn : 0 ≤ im := mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by norm_num))
  have harg : Real.pi * im ^ 2 + Real.pi * im ≤ 568 / 100 := by
    have hpi := Real.pi_lt_d6; nlinarith [sq_nonneg im]
  have he : Real.exp (568 / 100 : ℝ) ≤ 293 := by
    have hsp : (568 / 100 : ℝ) = 5 * 1 + 68 / 100 := by norm_num
    rw [hsp, Real.exp_add, show (5 : ℝ) * 1 = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he1 : (Real.exp 1) ^ 5 ≤ 148414 / 1000 :=
      (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5).trans (by norm_num)
    have h0 := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 68 / 100) 9 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h0
    norm_num [Nat.factorial] at h0
    have h0' : Real.exp (68 / 100 : ℝ) ≤ 19739 / 10000 :=
      (show Real.exp (68 / 100 : ℝ) = Real.exp (17 / 25 : ℝ) by congr 1; norm_num).le.trans
        (h0.trans (by norm_num : (2732394334054837219 / 1384277343750000000 : ℝ) ≤ 19739 / 10000))
    exact (mul_le_mul he1 h0' (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  nlinarith [Real.exp_le_exp.mpr harg]

private lemma Mstrip_lam035_le :
    let im := (Real.sqrt 2 * (35 / 100)) * Real.sinh (90 / 100)
    (19001 / 10000 : ℝ) * Real.exp (Real.pi * im ^ 2 + Real.pi * im) ≤ 22 := by
  intro im
  have hs : Real.sinh (90 / 100 : ℝ) ≤ 10266 / 10000 := by
    rw [Real.sinh_eq]
    have hhi := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 90 / 100) 10 (by norm_num)
    have hlo := exp_neg_ge_odd_taylor (by norm_num : (0 : ℝ) ≤ 90 / 100) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hhi hlo
    norm_num [Nat.factorial] at hhi hlo; linarith
  have hsq2 : Real.sqrt 2 ≤ 14143 / 10000 := by rw [Real.sqrt_le_iff]; norm_num
  have him : im ≤ 5082 / 10000 := by
    dsimp [im]; nlinarith [Real.sinh_nonneg_iff.mpr (by norm_num : (0 : ℝ) ≤ 90 / 100)]
  have him_nn : 0 ≤ im := mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by norm_num))
  have harg : Real.pi * im ^ 2 + Real.pi * im ≤ 241 / 100 := by
    have hpi := Real.pi_lt_d6; nlinarith [sq_nonneg im]
  have he : Real.exp (241 / 100 : ℝ) ≤ 112 / 10 := by
    have hsp : (241 / 100 : ℝ) = 2 * 1 + 41 / 100 := by norm_num
    rw [hsp, Real.exp_add, show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he1 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2
    have h0 := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 41 / 100) 7 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h0
    norm_num [Nat.factorial] at h0; nlinarith
  nlinarith [Real.exp_le_exp.mpr harg]

private lemma lam100_hnodes : ∀ i : ℕ, i < 36 →
    |H0Hat 1 ((29 / 10 : ℝ) * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (36 : ℝ)))) -
     evalEvenChebR cLam100 S14 (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (36 : ℝ))))| ≤
      (14 / 10 ^ 11 : ℝ) := fun i hi => by
  have hS : 0 < S22 := by decide
  have hSq : 0 < S16 := by decide
  have hcS : 0 < S14 := by decide
  have hgl := checkSymmQuad_sound hSq (by decide : (0 : Int) ≤ 100) gl28S16_verified
  have hlen36 : cLam100.length = 36 := by decide
  have hchk : checkH0NodeFast S22 (10 ^ 6) gl28S16 41 6 8 36 (Ivl.ofRat S22 29 10) g1Ivl22 cN1Ivl22 cLam100 S14 (10 ^ 12) i = true := by
    interval_cases i
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_0_1 0 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_0_1 1 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_2_3 2 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_2_3 3 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_4_5 4 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_4_5 5 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_6_7 6 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_6_7 7 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_8_9 8 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_8_9 9 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_10_11 10 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_10_11 11 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_12_13 12 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_12_13 13 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_14_15 14 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_14_15 15 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_16_17 16 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_16_17 17 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_18_19 18 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_18_19 19 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_20_21 20 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_20_21 21 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_22_23 22 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_22_23 23 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_24_25 24 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_24_25 25 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_26_27 26 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_26_27 27 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_28_29 28 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_28_29 29 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_30_31 30 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_30_31 31 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_32_33 32 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_32_33 33 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_34_35 34 (by decide))
    · simpa [List.all_eq_true] using (List.all_eq_true.mp lam100_nodes_34_35 35 (by decide))
  have h1 := checkH0NodeFast_sound (Kq := 28) hS hSq hcS (by decide : S22 = S16 * 10 ^ 6) (by omega) (by omega) (by omega)
    hgl.1 hgl.2.1 hgl.2.2.1 (by positivity) hgl.2.2.2 one_pos (by omega)
    (Ivl.mem_ofRat hS (by decide) 29) g1Ivl22_sound cN1Ivl22_sound rfl
    (r := 62 / 100) (Mstrip := 560) (quadErr := 35 / 10 ^ 12) (by norm_num) (by norm_num)
    (fun _ => Mstrip_lam100_le) gl_quad_lam100_le hchk
  refine h1.trans ?_
  have hc_ub : cNorm 1 ≤ 323 / 1000 := cNorm_one_tight.2.trans (by norm_num)
  have hpi_ub : Real.pi ≤ 315 / 100 := Real.pi_lt_d6.le.trans (by norm_num)
  have : ((10 ^ 12 : Int) : ℝ) / (S22 : ℝ) = 1 / 10 ^ 10 := by unfold S22; norm_num
  rw [this]
  have hmul : Real.pi * cNorm 1 * (35 / 10 ^ 12) ≤ (315 / 100) * (323 / 1000) * (35 / 10 ^ 12) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hpi_ub hc_ub (cNorm_pos one_pos).le (by norm_num)) (by norm_num)
  linarith [hmul.trans (by norm_num : (315 / 100 : ℝ) * (323 / 1000) * (35 / 10 ^ 12) ≤ 4 / 10 ^ 11)]

/-- **Unconditional `WcExact` Certificate at `λ = 1.00`:**
for ALL `0 < ht ≤ 1 / 4`, `WcExact 1 ht ≤ 192868417 / 100000000 + (86796 / 10000) * ht ^ 2`. -/
theorem WcExact_lam100_le :
    ∀ ht : ℝ, 0 < ht → ht ≤ 1 / 4 →
      WcExact 1 ht ≤ 192868417 / 100000000 + (86796 / 10000) * ht ^ 2 := by
  have hS : 0 < S22 := by decide
  have hcS : 0 < S14 := by decide
  obtain ⟨hd1_eq, hd2_eq, hd3_eq, hM3_raw⟩ := lam100_deriv_eqs
  obtain ⟨hD1, hD2, hD3eq, hD3_raw⟩ := abs_deriv3_evalEvenChebR_le hcS hd1_eq hd2_eq hd3_eq hM3_raw
  have hD3 : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv (deriv (deriv (evalEvenChebR cLam100 S14))) v| ≤ (2125 : ℕ) :=
    fun v hv => by rw [hD3eq]; exact hD3_raw v hv
  have hlen36 : cLam100.length = 36 := by decide
  have hd1_len : d1Lam100.length ≤ 128 := by decide
  have hd2_len : d2Lam100.length ≤ 128 := by decide
  have hnodes := lam100_hnodes
  have hM_bd : ∃ M : ℝ, 0 ≤ M ∧ M ≤ 8 * 10 ^ 12 ∧
      ∀ θ : ℝ, ‖H0HatC 1 (((29 / 10 : ℝ) : ℂ) * Complex.cos ((θ : ℂ) - ((7 / 10 : ℝ) : ℂ) * Complex.I))‖ ≤ M := by
    refine ⟨Real.pi * cNorm 1 * (19001 / 10000) * Real.exp (Real.pi * ((29 / 10 : ℝ) * Real.sinh (7 / 10)) ^ 2 + 2 * Real.pi * ((29 / 10 : ℝ) * Real.sinh (7 / 10))),
      mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (cNorm_pos one_pos).le) (by norm_num)) (Real.exp_pos _).le,
      ?_, fun θ => norm_H0HatC_strip_le one_pos (by norm_num) (by norm_num) θ⟩
    have hb : (29 / 10 : ℝ) * Real.sinh (7 / 10) ≤ 22 / 10 := by linarith [sinh_070_le]
    have harg : Real.pi * ((29 / 10 : ℝ) * Real.sinh (7 / 10)) ^ 2 + 2 * Real.pi * ((29 / 10 : ℝ) * Real.sinh (7 / 10)) ≤ 2903 / 100 := by
      have hpi := Real.pi_lt_d6; have hbn : 0 ≤ (29 / 10 : ℝ) * Real.sinh (7 / 10) := by positivity
      nlinarith
    have he : Real.exp (2903 / 100 : ℝ) ≤ 41 / 10 * 10 ^ 12 := by
      have hsp : (2903 / 100 : ℝ) = 29 * 1 + 3 / 100 := by norm_num
      rw [hsp, Real.exp_add, show (29 : ℝ) * 1 = ((29 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have he1 : (Real.exp 1) ^ 29 ≤ 394 / 100 * 10 ^ 12 :=
        (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 29).trans (by norm_num)
      have h0 := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 3 / 100) 4 (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h0
      norm_num [Nat.factorial] at h0
      exact (mul_le_mul he1 (h0.trans (by norm_num : _ ≤ (10305 / 10000 : ℝ))) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    have hc_ub : cNorm 1 ≤ 323 / 1000 := cNorm_one_tight.2.trans (by norm_num)
    have hpi_ub : Real.pi ≤ 315 / 100 := Real.pi_lt_d6.le.trans (by norm_num)
    have hprod1 : Real.pi * cNorm 1 ≤ (315 / 100) * (323 / 1000) :=
      mul_le_mul hpi_ub hc_ub (cNorm_pos one_pos).le (by norm_num)
    have hprod2 : Real.pi * cNorm 1 * (19001 / 10000) ≤ (315 / 100) * (323 / 1000) * (19001 / 10000) :=
      mul_le_mul_of_nonneg_right hprod1 (by norm_num)
    exact (mul_le_mul hprod2 ((Real.exp_le_exp.mpr harg).trans he) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  obtain ⟨M, hM_nn, hM_ub, hstrip⟩ := hM_bd
  have heu := exp_neg_070_bounds
  have happrox := even_cheb_approx_bounds (lam := 1) (Om0 := 29 / 10) (cs := cLam100) (cScale := S14) (K := 36)
    (r := 7 / 10) (M := M) (eta_node := 14 / 10 ^ 11) (e0 := 25 / 10 ^ 8) (e1 := 4 / 10 ^ 4) (e2 := 4 / 10)
    one_pos (by norm_num) (by omega) hlen36 (by norm_num) hM_nn (by norm_num) hstrip hnodes
    (by nlinarith)
    (by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le heu.2 36
      have hd : (1 - 2467 / 10000 : ℝ) ≤ 1 - Real.exp (-2 * (7 / 10 : ℝ)) := by linarith
      have ht0 : 2 * M * (Real.exp (-2 * (7 / 10 : ℝ))) ^ 36 / (1 - Real.exp (-2 * (7 / 10 : ℝ))) ≤ 28 / 10 ^ 10 := by
        refine (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hM_ub (by norm_num)) hpow (by positivity) (by norm_num)) (by norm_num) hd).trans (by norm_num)
      dsimp only; linarith)
    (by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le heu.2 36
      have hd0 : (1 - 2467 / 10000 : ℝ) ≤ 1 - Real.exp (-2 * (7 / 10 : ℝ)) := by linarith
      have hd1 : (1 - 2467 / 10000 * (1 + 1 / 36) ^ 2 : ℝ) ≤ 1 - Real.exp (-2 * (7 / 10 : ℝ)) * (1 + 1 / 36) ^ 2 := by nlinarith
      have ht0 : 2 * M * (Real.exp (-2 * (7 / 10 : ℝ))) ^ 36 / (1 - Real.exp (-2 * (7 / 10 : ℝ))) ≤ 28 / 10 ^ 10 := by
        refine (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hM_ub (by norm_num)) hpow (by positivity) (by norm_num)) (by norm_num) hd0).trans (by norm_num)
      have ht1 : 2 * M * (2 * (36 : ℝ)) ^ 2 * (Real.exp (-2 * (7 / 10 : ℝ))) ^ 36 / (1 - Real.exp (-2 * (7 / 10 : ℝ)) * (1 + 1 / 36) ^ 2) ≤ 15 / 10 ^ 6 := by
        refine (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ub (by norm_num)) (by norm_num)) hpow (by positivity) (by norm_num)) (by norm_num) hd1).trans (by norm_num)
      have hsum_d1 : (∑ j ∈ Finset.Ico (1 : ℕ) 36, 2 * (2 * (j : ℝ)) ^ 2) = 119280 := by
        have : ∀ n : ℕ, ∑ j ∈ Finset.Ico (1 : ℕ) n, (2 * (2 * (j : ℝ)) ^ 2) = ((∑ j ∈ Finset.Ico (1 : ℕ) n, 8 * j ^ 2 : ℕ) : ℝ) := by
          intro n; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [this]; exact_mod_cast (by decide : ∑ j ∈ Finset.Ico 1 36, 8 * j ^ 2 = 119280)
      dsimp only; rw [hsum_d1]; linarith)
    (by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le heu.2 36
      have hd0 : (1 - 2467 / 10000 : ℝ) ≤ 1 - Real.exp (-2 * (7 / 10 : ℝ)) := by linarith
      have hd2 : (1 - 2467 / 10000 * (1 + 1 / 36) ^ 4 : ℝ) ≤ 1 - Real.exp (-2 * (7 / 10 : ℝ)) * (1 + 1 / 36) ^ 4 := by nlinarith
      have ht0 : 2 * M * (Real.exp (-2 * (7 / 10 : ℝ))) ^ 36 / (1 - Real.exp (-2 * (7 / 10 : ℝ))) ≤ 28 / 10 ^ 10 := by
        refine (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hM_ub (by norm_num)) hpow (by positivity) (by norm_num)) (by norm_num) hd0).trans (by norm_num)
      have ht2 : (2 / 3 : ℝ) * M * (2 * (36 : ℝ)) ^ 4 * (Real.exp (-2 * (7 / 10 : ℝ))) ^ 36 / (1 - Real.exp (-2 * (7 / 10 : ℝ)) * (1 + 1 / 36) ^ 4) ≤ 27 / 10 ^ 3 := by
        refine (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ub (by norm_num)) (by norm_num)) hpow (by positivity) (by norm_num)) (by norm_num) hd2).trans (by norm_num)
      have hsum_d2 : (∑ j ∈ Finset.Ico (1 : ℕ) 36, 2 * (2 * (j : ℝ)) ^ 2 * ((2 * (j : ℝ)) ^ 2 - 1) / 3) = 120162672 := by
        have hnat : ∀ j : ℕ, 1 ≤ j → (2 * (2 * (j : ℝ)) ^ 2 * ((2 * (j : ℝ)) ^ 2 - 1) / 3) = ((8 * j ^ 2 * (4 * j ^ 2 - 1) : ℕ) : ℝ) / 3 := fun j hj => by
          rw [Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ 4 * j ^ 2)]; push_cast; ring
        rw [Finset.sum_congr rfl fun j hj => hnat j (Finset.mem_Ico.mp hj).1, ← Finset.sum_div]
        have : ∑ j ∈ Finset.Ico 1 36, 8 * j ^ 2 * (4 * j ^ 2 - 1) = 360488016 := by decide
        have hr : (∑ j ∈ Finset.Ico (1 : ℕ) 36, ((8 * j ^ 2 * (4 * j ^ 2 - 1) : ℕ) : ℝ)) = 360488016 := by exact_mod_cast this
        rw [hr]; norm_num
      dsimp only; rw [hsum_d2]; linarith)
  -- Assemble all `WcExact_le_of_cheb` hypotheses!
  let zs : List ℝ := zerosLam100.map fun z => (z : ℝ) / 10 ^ 6
  have hleaves_all : checkSignLeavesFast S22 cLam100 d1Lam100 d2Lam100 S14 2125 (25 * 10 ^ 14) lam100Leaves = true := by
    have hsplit : lam100Leaves = ((lam100Leaves.drop 0).take 13) ++ ((lam100Leaves.drop 13).take 13) ++
        ((lam100Leaves.drop 26).take 13) ++ ((lam100Leaves.drop 39).take 13) := by decide
    rw [hsplit]; simp only [checkSignLeavesFast, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨lam100_leaves_0_12, lam100_leaves_13_25⟩, lam100_leaves_26_38⟩, lam100_leaves_39_51⟩
  have hleaf_sound := checkSignLeavesFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (by decide) hleaves_all
  have hcov := checkSignCover_sound lam100_cover_ok
  have hz0 := checkZeroBracketFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (by decide) lam100_zero_0
  have hz1 := checkZeroBracketFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (by decide) lam100_zero_1
  have hz2 := checkZeroBracketFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (by decide) lam100_zero_2
  have hz3 := checkZeroBracketFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (by decide) lam100_zero_3
  have he0_eq : ((25 * 10 ^ 14 : Int) : ℝ) / (S22 : ℝ) = 25 / 10 ^ 8 := by unfold S22; norm_num
  have he1_eq : ((4 * 10 ^ 18 : Int) : ℝ) / (S22 : ℝ) = 4 / 10 ^ 4 := by unfold S22; norm_num
  rw [he0_eq] at hleaf_sound hz0 hz1 hz2 hz3
  rw [he1_eq] at hz0 hz1 hz2 hz3
  have hgap_sign : ∀ v ∈ Icc (0 : ℝ) 1, (∀ z ∈ zs, v ∉ Ioo (z - 1 / 1000) (z + 1 / 1000)) →
      (25 / 10 ^ 8 : ℝ) < |evalEvenChebR cLam100 S14 v| := fun v hv hno => by
    have hz_all : v ≤ 276202 / 10 ^ 6 ∨ (278202 / 10 ^ 6 ≤ v ∧ v ≤ 519901 / 10 ^ 6) ∨
        (521901 / 10 ^ 6 ≤ v ∧ v ≤ 716518 / 10 ^ 6) ∨ (718518 / 10 ^ 6 ≤ v ∧ v ≤ 900762 / 10 ^ 6) ∨
        902762 / 10 ^ 6 ≤ v := by
      have h0 := hno (277202 / 10 ^ 6) (by simp [zs, zerosLam100])
      have h1 := hno (520901 / 10 ^ 6) (by simp [zs, zerosLam100])
      have h2 := hno (717518 / 10 ^ 6) (by simp [zs, zerosLam100])
      have h3 := hno (901762 / 10 ^ 6) (by simp [zs, zerosLam100])
      norm_num at h0 h1 h2 h3
      by_cases c0 : v ≤ 276202 / 10 ^ 6
      · exact Or.inl c0
      · by_cases c1 : v ≤ 519901 / 10 ^ 6
        · exact Or.inr (Or.inl ⟨by linarith [h0 (by linarith)], c1⟩)
        · by_cases c2 : v ≤ 716518 / 10 ^ 6
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith [h1 (by linarith)], c2⟩))
          · by_cases c3 : v ≤ 900762 / 10 ^ 6
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith [h2 (by linarith)], c3⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith [h3 (by linarith)]))))
    rcases hz_all with h | h | h | h | h
    · obtain ⟨l, hl, hlv⟩ := hcov (0, 27620200, 1) (by simp [lam100Gaps]) (by decide) v ⟨by norm_num; exact hv.1, by norm_num; linarith⟩; exact hleaf_sound l hl v hlv
    · obtain ⟨l, hl, hlv⟩ := hcov (27820200, 51990100, -1) (by simp [lam100Gaps]) (by decide) v ⟨by norm_num; linarith, by norm_num; linarith⟩; exact hleaf_sound l hl v hlv
    · obtain ⟨l, hl, hlv⟩ := hcov (52190100, 71651800, 1) (by simp [lam100Gaps]) (by decide) v ⟨by norm_num; linarith, by norm_num; linarith⟩; exact hleaf_sound l hl v hlv
    · obtain ⟨l, hl, hlv⟩ := hcov (71851800, 90076200, -1) (by simp [lam100Gaps]) (by decide) v ⟨by norm_num; linarith, by norm_num; linarith⟩; exact hleaf_sound l hl v hlv
    · obtain ⟨l, hl, hlv⟩ := hcov (90276200, 100000000, 1) (by simp [lam100Gaps]) (by decide) v ⟨by norm_num; linarith, by norm_num; exact hv.2⟩; exact hleaf_sound l hl v hlv
  have hgap_const : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      (a, b) ∈ (let pts := [0] ++ zerosLam100.flatMap (fun z => [z - 1000, z + 1000]) ++ [10 ^ 6]
        (List.range (pts.length / 2)).map fun k => ((pts.getD (2 * k) 0 : ℝ) / 10 ^ 6, (pts.getD (2 * k + 1) 0 : ℝ) / 10 ^ 6)) →
      (∀ v ∈ Icc a b, 0 ≤ evalEvenChebR cLam100 S14 v) ∨ (∀ v ∈ Icc a b, evalEvenChebR cLam100 S14 v ≤ 0) := by
    have hP_cont : Continuous (evalEvenChebR cLam100 S14) := by
      have he : evalEvenChebR cLam100 S14 = fun w => ∑ j ∈ Finset.range cLam100.length, ((cLam100.getD j 0 : ℝ) / (S14 : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w := by
        ext w; exact list_range_sum_eq_finset_sum cLam100.length _
      rw [he]; fun_prop
    have hno_z : ∀ (a b : ℝ), 0 ≤ a → b ≤ 1 → (∀ v ∈ Icc a b, evalEvenChebR cLam100 S14 v ≠ 0) →
        (∀ v ∈ Icc a b, 0 ≤ evalEvenChebR cLam100 S14 v) ∨ (∀ v ∈ Icc a b, evalEvenChebR cLam100 S14 v ≤ 0) := fun a b _ _ hne => by
      by_cases hab : b < a
      · left; intro v hv; linarith [hv.1, hv.2]
      · push Not at hab
        rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with hn | hp
        · right; intro v hv; by_contra hvp; push Not at hvp
          obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hv.1 hP_cont.continuousOn ⟨hn.le, hvp.le⟩
          exact hne w ⟨hw.1, hw.2.trans hv.2⟩ hw0
        · left; intro v hv; by_contra hvn; push Not at hvn
          obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hv.1 hP_cont.continuousOn ⟨hvn.le, hp.le⟩
          exact hne w ⟨hw.1, hw.2.trans hv.2⟩ hw0
    intro a b ha hab hb hmem
    refine hno_z a b ha hb fun v hv h0 => ?_
    have : (25 / 10 ^ 8 : ℝ) < |evalEvenChebR cLam100 S14 v| := by
      simp only [zerosLam100, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hmem
      norm_num [List.range_succ] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨l, hl, hlv⟩ := hcov (0, 27620200, 1) (by simp [lam100Gaps]) (by decide) v ⟨by norm_num; linarith [hv.1], by norm_num; linarith [hv.2]⟩; exact hleaf_sound l hl v hlv
      · obtain ⟨l, hl, hlv⟩ := hcov (27820200, 51990100, -1) (by simp [lam100Gaps]) (by decide) v ⟨by norm_num; linarith [hv.1], by norm_num; linarith [hv.2]⟩; exact hleaf_sound l hl v hlv
      · obtain ⟨l, hl, hlv⟩ := hcov (52190100, 71651800, 1) (by simp [lam100Gaps]) (by decide) v ⟨by norm_num; linarith [hv.1], by norm_num; linarith [hv.2]⟩; exact hleaf_sound l hl v hlv
      · obtain ⟨l, hl, hlv⟩ := hcov (71851800, 90076200, -1) (by simp [lam100Gaps]) (by decide) v ⟨by norm_num; linarith [hv.1], by norm_num; linarith [hv.2]⟩; exact hleaf_sound l hl v hlv
      · obtain ⟨l, hl, hlv⟩ := hcov (90276200, 100000000, 1) (by simp [lam100Gaps]) (by decide) v ⟨by norm_num; linarith [hv.1], by norm_num; linarith [hv.2]⟩; exact hleaf_sound l hl v hlv
    rw [h0, abs_zero] at this; linarith
  have hI0 : ∫ v in (0 : ℝ)..1, |evalEvenChebR cLam100 S14 v| ≤ 322636 / 10 ^ 6 := by
    have h := checkI0BoundFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (fun _ _ _ => trivial)
      hgap_const (by decide) (by decide) (by decide) lam100_I0_ok
    exact h.trans (by unfold S22; norm_num)
  have hI2 : ∫ v in (0 : ℝ)..1, |deriv (deriv (evalEvenChebR cLam100 S14)) v| ≤ 307 / 10 := by
    have h := checkI2RangeSum_sound hS hcS (by decide : 0 < 200) hd2_len hD2 hD3 lam100_i2_total
    exact h.trans (by unfold S22; norm_num)
  have hm2_le : ∀ i : ℕ, i < zs.length →
      let z := zs.getD i 0
      ∀ v ∈ Icc (max 0 (z - 1 / 1000 - 1 / (4 * (29 / 10 : ℝ)))) (min 1 (z + 1 / 1000 + 1 / (4 * (29 / 10 : ℝ)))),
        |deriv (deriv (evalEvenChebR cLam100 S14)) v| ≤ ([103, 72, 25, 13] : List ℝ).getD i 0 := fun i hi v hv => by
    have hlen_z : zs.length = 4 := by decide
    rw [hlen_z] at hi
    interval_cases i
    · have := checkZeroBinM2Fast_sound hS hcS hd2_len (by decide) (by decide) (by decide) (by decide) hD2 hD3 lam100_m2_0 v
        ⟨by dsimp only [zs, zerosLam100] at hv; norm_num at hv ⊢; linarith [hv.1],
         by dsimp only [zs, zerosLam100] at hv; norm_num at hv ⊢; linarith [hv.2]⟩
      refine this.trans_eq (by unfold S22; norm_num)
    · have := checkZeroBinM2Fast_sound hS hcS hd2_len (by decide) (by decide) (by decide) (by decide) hD2 hD3 lam100_m2_1 v
        ⟨by dsimp only [zs, zerosLam100] at hv; norm_num at hv ⊢; linarith [hv.1],
         by dsimp only [zs, zerosLam100] at hv; norm_num at hv ⊢; linarith [hv.2]⟩
      refine this.trans_eq (by unfold S22; norm_num)
    · have := checkZeroBinM2Fast_sound hS hcS hd2_len (by decide) (by decide) (by decide) (by decide) hD2 hD3 lam100_m2_2 v
        ⟨by dsimp only [zs, zerosLam100] at hv; norm_num at hv ⊢; linarith [hv.1],
         by dsimp only [zs, zerosLam100] at hv; norm_num at hv ⊢; linarith [hv.2]⟩
      refine this.trans_eq (by unfold S22; norm_num)
    · have := checkZeroBinM2Fast_sound hS hcS hd2_len (by decide) (by decide) (by decide) (by decide) hD2 hD3 lam100_m2_3 v
        ⟨by dsimp only [zs, zerosLam100] at hv; norm_num at hv ⊢; linarith [hv.1],
         by dsimp only [zs, zerosLam100] at hv; norm_num at hv ⊢; linarith [hv.2]⟩
      refine this.trans_eq (by unfold S22; norm_num)
  have h0_pos : (25 / 10 ^ 8 : ℝ) < evalEvenChebR cLam100 S14 0 := by
    have hm := ivlEvalChebStep_sound_even hS hcS cLam100 (by omega) (by simp [Ivl.Mem] : (⟨0, 0⟩ : Ivl).Mem S22 0)
    exact ((by unfold S22; norm_num : (25 / 10 ^ 8 : ℝ) = ((25 * 10 ^ 14 : Int) : ℝ) / (S22 : ℝ)).trans_lt
      (div_lt_div_of_pos_right (by exact_mod_cast lam100_p0_ok) (by positivity))).trans_le hm.1
  have hkappa : let u0 : ℝ := 29 / 10 - 1 / 8
      let t0 := Js * cNorm 1 / (2 * (u0 - Real.sqrt 2 * 1)) * Real.exp (-Real.pi * (u0 - Real.sqrt 2 * 1) ^ 2)
      2 * (29 / 10 : ℝ) * (322636 / 10 ^ 6 + 25 / 10 ^ 8) +
        2 * ((1 / 4 : ℝ) * t0 + t0 / (2 * Real.pi * (u0 - Real.sqrt 2 * 1))) ≤ 192868417 / 100000000 := by
    dsimp only
    have hsq2 : Real.sqrt 2 ≤ 14143 / 10000 := by rw [Real.sqrt_le_iff]; norm_num
    have ha0 : (136 : ℝ) / 100 ≤ (29 / 10 - 1 / 8 : ℝ) - Real.sqrt 2 * 1 := by linarith
    have hc1 := cNorm_one_tight.2; have hpi := Real.pi_gt_d6; have hJ := Js_le
    have hexp : Real.exp (-Real.pi * ((29 / 10 - 1 / 8 : ℝ) - Real.sqrt 2 * 1) ^ 2) ≤ 31 / 10000 := by
      have ha2 : (136 / 100 : ℝ) ^ 2 ≤ ((29 / 10 - 1 / 8 : ℝ) - Real.sqrt 2 * 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) ha0 2
      have harg : (58 / 10 : ℝ) ≤ Real.pi * ((29 / 10 - 1 / 8 : ℝ) - Real.sqrt 2 * 1) ^ 2 :=
        (by norm_num : (58 / 10 : ℝ) ≤ (314 / 100) * (136 / 100) ^ 2).trans
          (mul_le_mul (Real.pi_gt_d6.le.trans' (by norm_num)) ha2 (by norm_num) Real.pi_pos.le)
      have hlo' : (323 : ℝ) ≤ Real.exp (58 / 10 : ℝ) := by
        have hsp : (58 / 10 : ℝ) = 5 * 1 + 8 / 10 := by norm_num
        rw [hsp, Real.exp_add, show (5 : ℝ) * 1 = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have he1 : (148 : ℝ) ≤ (Real.exp 1) ^ 5 :=
          (by norm_num : (148 : ℝ) ≤ (2.7182818283 : ℝ) ^ 5).trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5)
        have h0 := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 8 / 10) 7
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h0
        norm_num [Nat.factorial] at h0
        have h0' : (222 : ℝ) / 100 ≤ Real.exp (8 / 10 : ℝ) := by
          have h0_eq : Real.exp (8 / 10 : ℝ) = Real.exp (4 / 5 : ℝ) := congrArg Real.exp (by norm_num)
          rw [h0_eq]; exact h0.trans' (by norm_num)
        exact (by norm_num : (323 : ℝ) ≤ 148 * (222 / 100)).trans (mul_le_mul he1 h0' (by norm_num) (by positivity))
      have hneg := Real.exp_le_exp.mpr (by linarith : -Real.pi * ((29 / 10 - 1 / 8 : ℝ) - Real.sqrt 2 * 1) ^ 2 ≤ -(58 / 10))
      refine hneg.trans ?_; rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      exact (by norm_num : (1 : ℝ) ≤ (31 / 10000) * 323).trans (mul_le_mul_of_nonneg_left hlo' (by norm_num))
    set a := (29 / 10 - 1 / 8 : ℝ) - Real.sqrt 2 * 1
    set t0 := Js * cNorm 1 / (2 * a) * Real.exp (-Real.pi * a ^ 2)
    have ht0 : t0 ≤ 7 / 1000 := by
      have hc_ub : cNorm 1 ≤ 323 / 1000 := hc1.trans (by norm_num)
      have h1 : Js * cNorm 1 / (2 * a) ≤ (19001 / 10000) * (323 / 1000) / (2 * (136 / 100)) :=
        div_le_div₀ (by positivity) (mul_le_mul hJ hc_ub (cNorm_pos one_pos).le (by norm_num)) (by norm_num) (by linarith only [ha0])
      exact (mul_le_mul h1 hexp (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    have hdiv : 1 / (2 * Real.pi * a) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
      have hpi_lo : (314 / 100 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d6]
      exact (by norm_num : (8 : ℝ) ≤ 2 * (314 / 100) * (136 / 100)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hpi_lo (by norm_num)) ha0 (by norm_num) (by positivity))
    have ht0_nn : 0 ≤ t0 :=
      mul_nonneg (div_nonneg (mul_nonneg Js_nonneg (cNorm_pos one_pos).le) (by linarith only [ha0] : 0 ≤ 2 * a)) (Real.exp_pos _).le
    have hdiv_t : t0 / (2 * Real.pi * a) ≤ t0 * (1 / 8) := by
      rw [div_eq_mul_inv, show (2 * Real.pi * a)⁻¹ = 1 / (2 * Real.pi * a) by rw [one_div]]
      exact mul_le_mul_of_nonneg_left hdiv ht0_nn
    linarith only [ht0, hdiv_t]
  have hd_eq : ((1000 : Int) : ℝ) / 10 ^ 6 = 1 / 1000 := by norm_num
  rw [hd_eq] at hz0 hz1 hz2 hz3
  exact WcExact_le_of_cheb (lam := 1) (Om0 := 29 / 10) (cs := cLam100) (cScale := S14)
    (e0 := 25 / 10 ^ 8) (e1 := 4 / 10 ^ 4) (e2 := 4 / 10) (M3 := 2125) (delta := 1 / 1000)
    (zs := zs) (m2s := [103, 72, 25, 13]) (I0_ub := 322636 / 10 ^ 6) (I2_ub := 307 / 10) (M2_sum := 213)
    one_pos (by norm_num) (by have hsq : Real.sqrt 2 ≤ 1415 / 1000 := by rw [Real.sqrt_le_iff]; norm_num
                              linarith only [hsq])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    happrox
    (by simp [zs, zerosLam100]; norm_num)
    (by simp [zs, zerosLam100]; norm_num)
    (by simp [zs, zerosLam100]; norm_num)
    (by intro z hz; simp [zs, zerosLam100] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · simpa only [neg_div, Int.cast_ofNat] using hz0
        · simpa only [neg_div, Int.cast_ofNat] using hz1
        · simpa only [neg_div, Int.cast_ofNat] using hz2
        · simpa only [neg_div, Int.cast_ofNat] using hz3)
    hgap_sign h0_pos hI0 hI2 (by decide) hm2_le (by norm_num) hkappa
    (by simp only [zs, zerosLam100, List.length_cons, List.length_nil]; norm_num)

/-- **Unconditional `WcExact` Certificate at `λ = 0.35`:**
for ALL `0 < ht ≤ 1 / 4`, `WcExact (35 / 100) ht ≤ 144333165 / 100000000 + (93266 / 10000) * ht ^ 2`. -/
theorem WcExact_lam035_le :
    ∀ ht : ℝ, 0 < ht → ht ≤ 1 / 4 →
      WcExact (35 / 100) ht ≤ 144333165 / 100000000 + (93266 / 10000) * ht ^ 2 := by
  have hS : 0 < S22 := by decide
  have hSq : 0 < S16 := by decide
  have hcS : 0 < S14 := by decide
  have hgl := checkSymmQuad_sound hSq (by decide : (0 : Int) ≤ 100) gl20S16_verified
  obtain ⟨hd1_eq, hd2_eq, hd3_eq, hM3_raw⟩ := lam035_deriv_eqs
  obtain ⟨hD1, hD2, hD3eq, hD3_raw⟩ := abs_deriv3_evalEvenChebR_le hcS hd1_eq hd2_eq hd3_eq hM3_raw
  have hD3 : ∀ v ∈ Icc (-1 : ℝ) 1, |deriv (deriv (deriv (evalEvenChebR cLam035 S14))) v| ≤ (1587 : ℕ) :=
    fun v hv => by rw [hD3eq]; exact hD3_raw v hv
  have hlen28 : cLam035.length = 28 := by decide
  have hd1_len : d1Lam035.length ≤ 128 := by decide
  have hd2_len : d2Lam035.length ≤ 128 := by decide
  have hnodes : ∀ i : ℕ, i < 28 →
      |H0Hat (35 / 100) ((21 / 10 : ℝ) * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (28 : ℝ)))) -
       evalEvenChebR cLam035 S14 (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (4 * (28 : ℝ))))| ≤
        (101 / 10 ^ 12 : ℝ) := fun i hi => by
    have hchk : checkH0NodeFast S22 (10 ^ 6) gl20S16 30 5 8 28 (Ivl.ofRat S22 21 10) g035Ivl22 cN035Ivl22 cLam035 S14 (10 ^ 12) i = true := by
      interval_cases i
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_0_1 0 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_0_1 1 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_2_3 2 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_2_3 3 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_4_5 4 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_4_5 5 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_6_7 6 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_6_7 7 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_8_9 8 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_8_9 9 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_10_11 10 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_10_11 11 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_12_13 12 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_12_13 13 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_14_15 14 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_14_15 15 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_16_17 16 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_16_17 17 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_18_19 18 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_18_19 19 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_20_21 20 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_20_21 21 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_22_23 22 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_22_23 23 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_24_25 24 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_24_25 25 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_26_27 26 (by decide))
      · simpa [List.all_eq_true] using (List.all_eq_true.mp lam035_nodes_26_27 27 (by decide))
    have h1 := checkH0NodeFast_sound (Kq := 20) hS hSq hcS (by decide : S22 = S16 * 10 ^ 6) (by omega) (by omega) (by omega)
      hgl.1 hgl.2.1 hgl.2.2.1 (by positivity) hgl.2.2.2 (by norm_num) (by omega)
      (Ivl.mem_ofRat hS (by decide) 21) g035Ivl22_sound cN035Ivl22_sound rfl
      (r := 90 / 100) (Mstrip := 22) (quadErr := 35 / 10 ^ 14) (by norm_num) (by norm_num)
      (fun _ => Mstrip_lam035_le) gl_quad_lam035_le hchk
    refine h1.trans ?_
    have hc_ub : cNorm (35 / 100) ≤ 514 / 1000 := cNorm_035_tight.2.trans (by norm_num)
    have hpi_ub : Real.pi ≤ 315 / 100 := Real.pi_lt_d6.le.trans (by norm_num)
    have : ((10 ^ 12 : Int) : ℝ) / (S22 : ℝ) = 1 / 10 ^ 10 := by unfold S22; norm_num
    rw [this]
    have hmul : Real.pi * cNorm (35 / 100) * (35 / 10 ^ 14) ≤ (315 / 100) * (514 / 1000) * (35 / 10 ^ 14) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hpi_ub hc_ub (cNorm_pos (by norm_num)).le (by norm_num)) (by norm_num)
    linarith [hmul.trans (by norm_num : (315 / 100 : ℝ) * (514 / 1000) * (35 / 10 ^ 14) ≤ 1 / 10 ^ 12)]
  have hM_bd : ∃ M : ℝ, 0 ≤ M ∧ M ≤ 93 / 100 * 10 ^ 12 ∧
      ∀ θ : ℝ, ‖H0HatC (35 / 100) (((21 / 10 : ℝ) : ℂ) * Complex.cos ((θ : ℂ) - ((87 / 100 : ℝ) : ℂ) * Complex.I))‖ ≤ M := by
    refine ⟨Real.pi * cNorm (35 / 100) * (19001 / 10000) * Real.exp (Real.pi * ((21 / 10 : ℝ) * Real.sinh (87 / 100)) ^ 2 + 2 * Real.pi * ((21 / 10 : ℝ) * Real.sinh (87 / 100))),
      mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (cNorm_pos (by norm_num)).le) (by norm_num)) (Real.exp_pos _).le,
      ?_, fun θ => norm_H0HatC_strip_le (by norm_num) (by norm_num) (by norm_num) θ⟩
    have hb : (21 / 10 : ℝ) * Real.sinh (87 / 100) ≤ 2067 / 1000 := by linarith [sinh_087_le]
    have harg : Real.pi * ((21 / 10 : ℝ) * Real.sinh (87 / 100)) ^ 2 + 2 * Real.pi * ((21 / 10 : ℝ) * Real.sinh (87 / 100)) ≤ 2642 / 100 := by
      have hpi := Real.pi_lt_d6; have hbn : 0 ≤ (21 / 10 : ℝ) * Real.sinh (87 / 100) := by positivity
      nlinarith
    have he : Real.exp (2642 / 100 : ℝ) ≤ 3 * 10 ^ 11 := by
      have hsp : (2642 / 100 : ℝ) = 26 * 1 + 42 / 100 := by norm_num
      rw [hsp, Real.exp_add, show (26 : ℝ) * 1 = ((26 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have he1 : (Real.exp 1) ^ 26 ≤ 196 / 100 * 10 ^ 11 :=
        (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 26).trans (by norm_num)
      have h0 := exp_le_taylor_pad (by norm_num : (0 : ℝ) ≤ 42 / 100) 7 (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h0
      norm_num [Nat.factorial] at h0
      have h0' : Real.exp (42 / 100 : ℝ) ≤ 1522 / 1000 := by
        rw [show (42 / 100 : ℝ) = 21 / 50 by norm_num]; exact h0.trans (by norm_num)
      exact (mul_le_mul he1 h0' (Real.exp_pos _).le (by norm_num)).trans
        (by norm_num : (196 / 100 * 10 ^ 11 : ℝ) * (1522 / 1000) ≤ 3 * 10 ^ 11)
    have hc_ub : cNorm (35 / 100) ≤ 514 / 1000 := cNorm_035_tight.2.trans (by norm_num)
    have hpi_ub : Real.pi ≤ 315 / 100 := Real.pi_lt_d6.le.trans (by norm_num)
    have hprod1 : Real.pi * cNorm (35 / 100) ≤ (315 / 100) * (514 / 1000) :=
      mul_le_mul hpi_ub hc_ub (cNorm_pos (by norm_num)).le (by norm_num)
    have hprod2 : Real.pi * cNorm (35 / 100) * (19001 / 10000) ≤ (315 / 100) * (514 / 1000) * (19001 / 10000) :=
      mul_le_mul_of_nonneg_right hprod1 (by norm_num)
    exact (mul_le_mul hprod2 ((Real.exp_le_exp.mpr harg).trans he) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  obtain ⟨M, hM_nn, hM_ub, hstrip⟩ := hM_bd
  have heu := exp_neg_087_bounds
  have happrox := even_cheb_approx_bounds (lam := 35 / 100) (Om0 := 21 / 10) (cs := cLam035) (cScale := S14) (K := 28)
    (r := 87 / 100) (M := M) (eta_node := 101 / 10 ^ 12) (e0 := 10 / 10 ^ 8) (e1 := 1 / 10 ^ 4) (e2 := 7 / 100)
    (by norm_num) (by norm_num) (by omega) hlen28 (by norm_num) hM_nn (by norm_num) hstrip hnodes
    (by nlinarith)
    (by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le heu.2 28
      have hd : (1 - 1756 / 10000 : ℝ) ≤ 1 - Real.exp (-2 * (87 / 100 : ℝ)) := by linarith
      have ht0 : 2 * M * (Real.exp (-2 * (87 / 100 : ℝ))) ^ 28 / (1 - Real.exp (-2 * (87 / 100 : ℝ))) ≤ 16 / 10 ^ 10 := by
        refine (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hM_ub (by norm_num)) hpow (by positivity) (by norm_num)) (by norm_num) hd).trans (by norm_num)
      dsimp only; linarith)
    (by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le heu.2 28
      have hd0 : (1 - 1756 / 10000 : ℝ) ≤ 1 - Real.exp (-2 * (87 / 100 : ℝ)) := by linarith
      have hd1 : (1 - 1756 / 10000 * (1 + 1 / 28) ^ 2 : ℝ) ≤ 1 - Real.exp (-2 * (87 / 100 : ℝ)) * (1 + 1 / 28) ^ 2 := by nlinarith
      have ht0 : 2 * M * (Real.exp (-2 * (87 / 100 : ℝ))) ^ 28 / (1 - Real.exp (-2 * (87 / 100 : ℝ))) ≤ 16 / 10 ^ 10 := by
        refine (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hM_ub (by norm_num)) hpow (by positivity) (by norm_num)) (by norm_num) hd0).trans (by norm_num)
      have ht1 : 2 * M * (2 * (28 : ℝ)) ^ 2 * (Real.exp (-2 * (87 / 100 : ℝ))) ^ 28 / (1 - Real.exp (-2 * (87 / 100 : ℝ)) * (1 + 1 / 28) ^ 2) ≤ 51 / 10 ^ 7 := by
        refine (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ub (by norm_num)) (by norm_num)) hpow (by positivity) (by norm_num)) (by norm_num) hd1).trans (by norm_num)
      have hsum_d1 : (∑ j ∈ Finset.Ico (1 : ℕ) 28, 2 * (2 * (j : ℝ)) ^ 2) = 55440 := by
        have : ∀ n : ℕ, ∑ j ∈ Finset.Ico (1 : ℕ) n, (2 * (2 * (j : ℝ)) ^ 2) = ((∑ j ∈ Finset.Ico (1 : ℕ) n, 8 * j ^ 2 : ℕ) : ℝ) := by
          intro n; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [this]; exact_mod_cast (by decide : ∑ j ∈ Finset.Ico 1 28, 8 * j ^ 2 = 55440)
      dsimp only; rw [hsum_d1]; linarith)
    (by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le heu.2 28
      have hd0 : (1 - 1756 / 10000 : ℝ) ≤ 1 - Real.exp (-2 * (87 / 100 : ℝ)) := by linarith
      have hd2 : (1 - 1756 / 10000 * (1 + 1 / 28) ^ 4 : ℝ) ≤ 1 - Real.exp (-2 * (87 / 100 : ℝ)) * (1 + 1 / 28) ^ 4 := by nlinarith
      have ht0 : 2 * M * (Real.exp (-2 * (87 / 100 : ℝ))) ^ 28 / (1 - Real.exp (-2 * (87 / 100 : ℝ))) ≤ 16 / 10 ^ 10 := by
        refine (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hM_ub (by norm_num)) hpow (by positivity) (by norm_num)) (by norm_num) hd0).trans (by norm_num)
      have ht2 : (2 / 3 : ℝ) * M * (2 * (28 : ℝ)) ^ 4 * (Real.exp (-2 * (87 / 100 : ℝ))) ^ 28 / (1 - Real.exp (-2 * (87 / 100 : ℝ)) * (1 + 1 / 28) ^ 4) ≤ 6 / 10 ^ 3 := by
        refine (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ub (by norm_num)) (by norm_num)) hpow (by positivity) (by norm_num)) (by norm_num) hd2).trans (by norm_num)
      have hsum_d2 : (∑ j ∈ Finset.Ico (1 : ℕ) 28, 2 * (2 * (j : ℝ)) ^ 2 * ((2 * (j : ℝ)) ^ 2 - 1) / 3) = 33496848 := by
        have hnat : ∀ j : ℕ, 1 ≤ j → (2 * (2 * (j : ℝ)) ^ 2 * ((2 * (j : ℝ)) ^ 2 - 1) / 3) = ((8 * j ^ 2 * (4 * j ^ 2 - 1) : ℕ) : ℝ) / 3 := fun j hj => by
          rw [Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ 4 * j ^ 2)]; push_cast; ring
        rw [Finset.sum_congr rfl fun j hj => hnat j (Finset.mem_Ico.mp hj).1, ← Finset.sum_div]
        have : ∑ j ∈ Finset.Ico 1 28, 8 * j ^ 2 * (4 * j ^ 2 - 1) = 100490544 := by decide
        have hr : (∑ j ∈ Finset.Ico 1 28, ((8 * j ^ 2 * (4 * j ^ 2 - 1) : ℕ) : ℝ)) = 100490544 := by exact_mod_cast this
        rw [hr]; norm_num
      dsimp only; rw [hsum_d2]; linarith)
  let zs : List ℝ := zerosLam035.map fun z => (z : ℝ) / 10 ^ 6
  have hleaves_all : checkSignLeavesFast S22 cLam035 d1Lam035 d2Lam035 S14 1587 (10 * 10 ^ 14) lam035Leaves = true := by
    have hsplit : lam035Leaves = ((lam035Leaves.drop 0).take 16) ++ ((lam035Leaves.drop 16).take 16) ++
        ((lam035Leaves.drop 32).take 16) ++ ((lam035Leaves.drop 48).take 15) := by decide
    rw [hsplit]; simp only [checkSignLeavesFast, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨lam035_leaves_0_15, lam035_leaves_16_31⟩, lam035_leaves_32_47⟩, lam035_leaves_48_62⟩
  have hleaf_sound := checkSignLeavesFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (by decide) hleaves_all
  have hcov := checkSignCover_sound lam035_cover_ok
  have hz0 := checkZeroBracketFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (by decide) lam035_zero_0
  have hz1 := checkZeroBracketFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (by decide) lam035_zero_1
  have hz2 := checkZeroBracketFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (by decide) lam035_zero_2
  have he0_eq : ((10 * 10 ^ 14 : Int) : ℝ) / (S22 : ℝ) = 10 / 10 ^ 8 := by unfold S22; norm_num
  have he1_eq : ((1 * 10 ^ 18 : Int) : ℝ) / (S22 : ℝ) = 1 / 10 ^ 4 := by unfold S22; norm_num
  rw [he0_eq] at hleaf_sound hz0 hz1 hz2
  rw [he1_eq] at hz0 hz1 hz2
  have hgap_sign : ∀ v ∈ Icc (0 : ℝ) 1, (∀ z ∈ zs, v ∉ Ioo (z - 1 / 1000) (z + 1 / 1000)) →
      (10 / 10 ^ 8 : ℝ) < |evalEvenChebR cLam035 S14 v| := fun v hv hno => by
    have hz_all : v ≤ 234249 / 10 ^ 6 ∨ (236249 / 10 ^ 6 ≤ v ∧ v ≤ 521496 / 10 ^ 6) ∨
        (523496 / 10 ^ 6 ≤ v ∧ v ≤ 781131 / 10 ^ 6) ∨ 783131 / 10 ^ 6 ≤ v := by
      have h0 := hno (235249 / 10 ^ 6) (by simp [zs, zerosLam035])
      have h1 := hno (522496 / 10 ^ 6) (by simp [zs, zerosLam035])
      have h2 := hno (782131 / 10 ^ 6) (by simp [zs, zerosLam035])
      norm_num at h0 h1 h2
      by_cases c0 : v ≤ 234249 / 10 ^ 6
      · exact Or.inl c0
      · by_cases c1 : v ≤ 521496 / 10 ^ 6
        · exact Or.inr (Or.inl ⟨by linarith [h0 (by linarith)], c1⟩)
        · by_cases c2 : v ≤ 781131 / 10 ^ 6
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith [h1 (by linarith)], c2⟩))
          · exact Or.inr (Or.inr (Or.inr (by linarith [h2 (by linarith)])))
    rcases hz_all with h | h | h | h
    · obtain ⟨l, hl, hlv⟩ := hcov (0, 23424900, 1) (by simp [lam035Gaps]) (by decide) v ⟨by norm_num; exact hv.1, by norm_num; linarith⟩; exact hleaf_sound l hl v hlv
    · obtain ⟨l, hl, hlv⟩ := hcov (23624900, 52149600, -1) (by simp [lam035Gaps]) (by decide) v ⟨by norm_num; linarith, by norm_num; linarith⟩; exact hleaf_sound l hl v hlv
    · obtain ⟨l, hl, hlv⟩ := hcov (52349600, 78113100, 1) (by simp [lam035Gaps]) (by decide) v ⟨by norm_num; linarith, by norm_num; linarith⟩; exact hleaf_sound l hl v hlv
    · obtain ⟨l, hl, hlv⟩ := hcov (78313100, 100000000, -1) (by simp [lam035Gaps]) (by decide) v ⟨by norm_num; linarith, by norm_num; exact hv.2⟩; exact hleaf_sound l hl v hlv
  have hgap_const : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      (a, b) ∈ (let pts := [0] ++ zerosLam035.flatMap (fun z => [z - 1000, z + 1000]) ++ [10 ^ 6]
        (List.range (pts.length / 2)).map fun k => ((pts.getD (2 * k) 0 : ℝ) / 10 ^ 6, (pts.getD (2 * k + 1) 0 : ℝ) / 10 ^ 6)) →
      (∀ v ∈ Icc a b, 0 ≤ evalEvenChebR cLam035 S14 v) ∨ (∀ v ∈ Icc a b, evalEvenChebR cLam035 S14 v ≤ 0) := by
    have hP_cont : Continuous (evalEvenChebR cLam035 S14) := by
      have he : evalEvenChebR cLam035 S14 = fun w => ∑ j ∈ Finset.range cLam035.length, ((cLam035.getD j 0 : ℝ) / (S14 : ℝ)) * (Polynomial.Chebyshev.T ℝ ((2 * j : ℕ) : ℤ)).eval w := by
        ext w; exact list_range_sum_eq_finset_sum cLam035.length _
      rw [he]; fun_prop
    have hno_z : ∀ (a b : ℝ), 0 ≤ a → b ≤ 1 → (∀ v ∈ Icc a b, evalEvenChebR cLam035 S14 v ≠ 0) →
        (∀ v ∈ Icc a b, 0 ≤ evalEvenChebR cLam035 S14 v) ∨ (∀ v ∈ Icc a b, evalEvenChebR cLam035 S14 v ≤ 0) := fun a b _ _ hne => by
      by_cases hab : b < a
      · left; intro v hv; linarith [hv.1, hv.2]
      · push Not at hab
        rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with hn | hp
        · right; intro v hv; by_contra hvp; push Not at hvp
          obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hv.1 hP_cont.continuousOn ⟨hn.le, hvp.le⟩
          exact hne w ⟨hw.1, hw.2.trans hv.2⟩ hw0
        · left; intro v hv; by_contra hvn; push Not at hvn
          obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hv.1 hP_cont.continuousOn ⟨hvn.le, hp.le⟩
          exact hne w ⟨hw.1, hw.2.trans hv.2⟩ hw0
    intro a b ha hab hb hmem
    refine hno_z a b ha hb fun v hv h0 => ?_
    have : (10 / 10 ^ 8 : ℝ) < |evalEvenChebR cLam035 S14 v| := by
      simp only [zerosLam035, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hmem
      norm_num [List.range_succ] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨l, hl, hlv⟩ := hcov (0, 23424900, 1) (by simp [lam035Gaps]) (by decide) v ⟨by norm_num; linarith [hv.1], by norm_num; linarith [hv.2]⟩; exact hleaf_sound l hl v hlv
      · obtain ⟨l, hl, hlv⟩ := hcov (23624900, 52149600, -1) (by simp [lam035Gaps]) (by decide) v ⟨by norm_num; linarith [hv.1], by norm_num; linarith [hv.2]⟩; exact hleaf_sound l hl v hlv
      · obtain ⟨l, hl, hlv⟩ := hcov (52349600, 78113100, 1) (by simp [lam035Gaps]) (by decide) v ⟨by norm_num; linarith [hv.1], by norm_num; linarith [hv.2]⟩; exact hleaf_sound l hl v hlv
      · obtain ⟨l, hl, hlv⟩ := hcov (78313100, 100000000, -1) (by simp [lam035Gaps]) (by decide) v ⟨by norm_num; linarith [hv.1], by norm_num; linarith [hv.2]⟩; exact hleaf_sound l hl v hlv
    rw [h0, abs_zero] at this; linarith
  have hI0 : ∫ v in (0 : ℝ)..1, |evalEvenChebR cLam035 S14 v| ≤ 339037 / 10 ^ 6 := by
    have h := checkI0BoundFast_sound hS hcS (by omega) hd1_len hd2_len hD1 hD2 hD3 (fun _ _ _ => trivial)
      hgap_const (by decide) (by decide) (by decide) lam035_I0_ok
    exact h.trans (by unfold S22; norm_num)
  have hI2 : ∫ v in (0 : ℝ)..1, |deriv (deriv (evalEvenChebR cLam035 S14)) v| ≤ 32 / 1 := by
    have h := checkI2RangeSum_sound hS hcS (by decide : 0 < 200) hd2_len hD2 hD3 lam035_i2_total
    exact h.trans (by unfold S22; norm_num)
  have hm2_le : ∀ i : ℕ, i < zs.length →
      let z := zs.getD i 0
      ∀ v ∈ Icc (max 0 (z - 1 / 1000 - 1 / (4 * (21 / 10 : ℝ)))) (min 1 (z + 1 / 1000 + 1 / (4 * (21 / 10 : ℝ)))),
        |deriv (deriv (evalEvenChebR cLam035 S14)) v| ≤ ([104, 33, 14] : List ℝ).getD i 0 := fun i hi v hv => by
    have hlen_z : zs.length = 3 := by decide
    rw [hlen_z] at hi
    interval_cases i
    · have := checkZeroBinM2Fast_sound hS hcS hd2_len (by decide) (by decide) (by decide) (by decide) hD2 hD3 lam035_m2_0 v
        ⟨by dsimp only [zs, zerosLam035] at hv; norm_num at hv ⊢; linarith [hv.1],
         by dsimp only [zs, zerosLam035] at hv; norm_num at hv ⊢; linarith [hv.2]⟩
      refine this.trans_eq (by unfold S22; norm_num)
    · have := checkZeroBinM2Fast_sound hS hcS hd2_len (by decide) (by decide) (by decide) (by decide) hD2 hD3 lam035_m2_1 v
        ⟨by dsimp only [zs, zerosLam035] at hv; norm_num at hv ⊢; linarith [hv.1],
         by dsimp only [zs, zerosLam035] at hv; norm_num at hv ⊢; linarith [hv.2]⟩
      refine this.trans_eq (by unfold S22; norm_num)
    · have := checkZeroBinM2Fast_sound hS hcS hd2_len (by decide) (by decide) (by decide) (by decide) hD2 hD3 lam035_m2_2 v
        ⟨by dsimp only [zs, zerosLam035] at hv; norm_num at hv ⊢; linarith [hv.1],
         by dsimp only [zs, zerosLam035] at hv; norm_num at hv ⊢; linarith [hv.2]⟩
      refine this.trans_eq (by unfold S22; norm_num)
  have h0_pos : (10 / 10 ^ 8 : ℝ) < evalEvenChebR cLam035 S14 0 := by
    have hm := ivlEvalChebStep_sound_even hS hcS cLam035 (by omega) (by simp [Ivl.Mem] : (⟨0, 0⟩ : Ivl).Mem S22 0)
    exact ((by unfold S22; norm_num : (10 / 10 ^ 8 : ℝ) = ((10 * 10 ^ 14 : Int) : ℝ) / (S22 : ℝ)).trans_lt
      (div_lt_div_of_pos_right (by exact_mod_cast lam035_p0_ok) (by positivity))).trans_le hm.1
  have hkappa : let u0 : ℝ := 21 / 10 - 1 / 8
      let t0 := Js * cNorm (35 / 100) / (2 * (u0 - Real.sqrt 2 * (35 / 100))) * Real.exp (-Real.pi * (u0 - Real.sqrt 2 * (35 / 100)) ^ 2)
      2 * (21 / 10 : ℝ) * (339037 / 10 ^ 6 + 10 / 10 ^ 8) +
        2 * ((1 / 4 : ℝ) * t0 + t0 / (2 * Real.pi * (u0 - Real.sqrt 2 * (35 / 100)))) ≤ 144333165 / 100000000 := by
    dsimp only
    have hsq2 : Real.sqrt 2 ≤ 14143 / 10000 := by rw [Real.sqrt_le_iff]; norm_num
    set a := (21 / 10 - 1 / 8 : ℝ) - Real.sqrt 2 * (35 / 100)
    have ha0 : (1479 : ℝ) / 1000 ≤ a := by dsimp [a]; linarith
    have hc1 := cNorm_035_tight.2; have hpi := Real.pi_gt_d6; have hJ := Js_le
    have hexp : Real.exp (-Real.pi * a ^ 2) ≤ 11 / 10000 := by
      have ha2 : (1479 / 1000 : ℝ) ^ 2 ≤ a ^ 2 :=
        pow_le_pow_left₀ (by norm_num) ha0 2
      have harg : (687 / 100 : ℝ) ≤ Real.pi * a ^ 2 :=
        (by norm_num : (687 / 100 : ℝ) ≤ (31415 / 10000) * (1479 / 1000) ^ 2).trans
          (mul_le_mul (by linarith [Real.pi_gt_d6] : (31415 / 10000 : ℝ) ≤ Real.pi) ha2 (by norm_num) Real.pi_pos.le)
      have hlo' : (910 : ℝ) ≤ Real.exp (687 / 100 : ℝ) := by
        have hsp : (687 / 100 : ℝ) = 6 * 1 + 87 / 100 := by norm_num
        rw [hsp, Real.exp_add, show (6 : ℝ) * 1 = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have he1 : (403 : ℝ) ≤ (Real.exp 1) ^ 6 :=
          (by norm_num : (403 : ℝ) ≤ (2.7182818283 : ℝ) ^ 6).trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6)
        have h0 := taylor_sum_le_exp (by norm_num : (0 : ℝ) ≤ 87 / 100) 7
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h0
        norm_num [Nat.factorial] at h0
        have h0' : (238 : ℝ) / 100 ≤ Real.exp (87 / 100 : ℝ) := h0.trans' (by norm_num)
        exact (by norm_num : (910 : ℝ) ≤ 403 * (238 / 100)).trans (mul_le_mul he1 h0' (by norm_num) (by positivity))
      have hneg := Real.exp_le_exp.mpr (by linarith : -Real.pi * a ^ 2 ≤ -(687 / 100))
      refine hneg.trans ?_; rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      exact (by norm_num : (1 : ℝ) ≤ (11 / 10000) * 910).trans (mul_le_mul_of_nonneg_left hlo' (by norm_num))
    set t0 := Js * cNorm (35 / 100) / (2 * a) * Real.exp (-Real.pi * a ^ 2)
    have ht0 : t0 ≤ 4 / 1000 := by
      have hc_ub : cNorm (35 / 100) ≤ 514 / 1000 := hc1.trans (by norm_num)
      have h1 : Js * cNorm (35 / 100) / (2 * a) ≤ (19001 / 10000) * (514 / 1000) / (2 * (1479 / 1000)) :=
        div_le_div₀ (by positivity) (mul_le_mul hJ hc_ub (cNorm_pos (by norm_num)).le (by norm_num)) (by norm_num) (by linarith)
      exact (mul_le_mul h1 hexp (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    have hdiv : 1 / (2 * Real.pi * a) ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
      have hpi_lo : (314 / 100 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
      exact (by norm_num : (9 : ℝ) ≤ 2 * (314 / 100) * (1479 / 1000)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hpi_lo (by norm_num)) ha0 (by norm_num) (by positivity))
    have ht0_nn : 0 ≤ t0 :=
      mul_nonneg (div_nonneg (mul_nonneg Js_nonneg (cNorm_pos (by norm_num)).le) (by linarith : 0 ≤ 2 * a)) (Real.exp_pos _).le
    have hdiv_t : t0 / (2 * Real.pi * a) ≤ t0 * (1 / 9) := by
      rw [div_eq_mul_inv, show (2 * Real.pi * a)⁻¹ = 1 / (2 * Real.pi * a) by rw [one_div]]
      exact mul_le_mul_of_nonneg_left hdiv ht0_nn
    linarith [ht0, hdiv_t]
  have hd_eq : ((1000 : Int) : ℝ) / 10 ^ 6 = 1 / 1000 := by norm_num
  rw [hd_eq] at hz0 hz1 hz2
  exact WcExact_le_of_cheb (lam := 35 / 100) (Om0 := 21 / 10) (cs := cLam035) (cScale := S14)
    (e0 := 10 / 10 ^ 8) (e1 := 1 / 10 ^ 4) (e2 := 7 / 100) (M3 := 1587) (delta := 1 / 1000)
    (zs := zs) (m2s := [104, 33, 14]) (I0_ub := 339037 / 10 ^ 6) (I2_ub := 32) (M2_sum := 151)
    (by norm_num) (by norm_num) (by have hsq : Real.sqrt 2 ≤ 1415 / 1000 := by rw [Real.sqrt_le_iff]; norm_num
                                    linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    happrox
    (by simp [zs, zerosLam035]; norm_num)
    (by simp [zs, zerosLam035]; norm_num)
    (by simp [zs, zerosLam035]; norm_num)
    (by intro z hz; simp [zs, zerosLam035] at hz
        rcases hz with rfl | rfl | rfl
        · simpa only [neg_div, Int.cast_ofNat] using hz0
        · simpa only [neg_div, Int.cast_ofNat] using hz1
        · simpa only [neg_div, Int.cast_ofNat] using hz2)
    hgap_sign h0_pos hI0 (by simpa only [div_one] using hI2) (by decide) hm2_le (by norm_num) hkappa
    (by simp only [zs, zerosLam035, List.length_cons, List.length_nil]; norm_num)

/-- **Unconditional Closure of `CertifiedLamWeightsExact` at `λ = 1.00`.** -/
def certifiedLamWeightsExact_lam100 :
    CertifiedLamWeightsExact 1 (6444753 / 10000000) (192868417 / 100000000) (86796 / 10000) (10238398 / 100000000) where
  hcW_le := cW_one_bounds.2
  hC_c2_nn := by norm_num
  hkappa_c_nn := by norm_num
  hkappa_f_nn := by norm_num
  hWc_le := WcExact_lam100_le
  hWf_le := WfExact_lam100_le

/-- **Unconditional Closure of `CertifiedLamWeightsExact` at `λ = 0.35`.** -/
def certifiedLamWeightsExact_lam035 :
    CertifiedLamWeightsExact (35 / 100) (1027325 / 1000000) (144333165 / 100000000) (93266 / 10000) (29115202 / 100000000) where
  hcW_le := cW_035_bounds.2
  hC_c2_nn := by norm_num
  hkappa_c_nn := by norm_num
  hkappa_f_nn := by norm_num
  hWc_le := WcExact_lam035_le
  hWf_le := WfExact_lam035_le

end WinRigorousLean.CertifiedWcClosure
