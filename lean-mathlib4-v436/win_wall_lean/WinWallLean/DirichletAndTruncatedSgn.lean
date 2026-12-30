import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-!
# Dirichlet `L¹` Barrier and Lower-Truncated Sign Integral Refutation

This module proves:

1. **Continuous Dirichlet kernel `L¹` norm & harmonic lower bound:**
   For `A_B = ∫_{-1/2}^{1/2} |sin(π B θ) / sin(π θ)| dθ`,
   `A_B ≥ (4 / π²) H_{⌊B/2⌋} ≥ (4 / π²)(ln ⌊B/2⌋ + γ)` for all `B ≥ 2`
   (and `A_B ≥ (4 / π²) ln(⌊B/2⌋ + 1)` for all `B : ℕ`).
2. **Unconditional Gaussian periodized `L¹` norm & `W ≥ A_B^D - ε` barrier:**
   - Exact continuous Fourier `L¹` norm `1` for any 1D Gaussian with real center/frequency and
     width parameter `y > 0` (`fourier_gaussian_1D_L1_eq_one`).
   - Exact periodized `L¹` bound `∫_{-1/2}^{1/2} ‖Ĝ(θ)‖ dθ ≤ 1` for 1D Gaussians via Jacobi
     theta / Poisson summation (`gaussian_1D_periodized_L1_le_one`), and hence unconditionally for
     all finite superpositions of diagonal-covariance real-center/frequency Gaussians in `ℤ^D`
     (`weight_ge_dirichletL1_pow_sub_eps_gaussian_diag`).
   - General-atom version taking only `Summable` and `∫_{[-1/2,1/2]^D} ‖Ĝ_k‖ ≤ 1`
     (`weight_ge_dirichletL1_pow_sub_eps_of_atom_L1_le_one`).
3. **Refutation of lower-truncated `sgn` indicator approximation:**
   For `B ≥ 2` and any `0 < v₀ < v₁` (or `v₁ = ∞`), the weighted `ℓ¹(ℤ)` error
   `E = ∑' z : ℤ, (1 + |z|/B)⁴ |A(z) - 1_{[0,B)}(z)|` satisfies `E ≥ 1/4`; moreover, when
   `B v₀ ≤ 1` and `E < 1/4`, `E ≥ max {c₀ B² v₀, c₁ / (B³ v₀⁴)} ≥ C B > 1/4` with
   `c₀ = 1/(e √π)`, `c₁ = 1/50`, `C = c₀^{4/5} c₁^{1/5}`.
-/

namespace WinWallLean.DirichletAndTruncatedSgn

open scoped BigOperators Real Topology FourierTransform
open MeasureTheory Set Filter

/-! ## 0. Small Shared Helpers -/

private def intSplitEquiv : (Unit ⊕ ℕ ⊕ ℕ) ≃ ℤ where
  toFun
    | .inl () => 0
    | .inr (.inl n) => Int.ofNat (n + 1)
    | .inr (.inr n) => Int.negSucc n
  invFun
    | Int.ofNat 0 => .inl ()
    | Int.ofNat (n + 1) => .inr (.inl n)
    | Int.negSucc n => .inr (.inr n)
  left_inv x := by rcases x with ⟨⟩ | n | n <;> rfl
  right_inv z := by
    cases z with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl

private lemma summable_int_of_tails {f : ℤ → ℝ}
    (hpos : Summable (fun n : ℕ => f ((n : ℤ) + 1)))
    (hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1)))) :
    Summable f := by
  refine intSplitEquiv.summable_iff.mp ?_
  have hs0 : Summable ((f ∘ intSplitEquiv) ∘ Sum.inl) := (hasSum_fintype _).summable
  have hs1 : Summable (((f ∘ intSplitEquiv) ∘ Sum.inr) ∘ Sum.inl) :=
    hpos.congr fun n => by simp [intSplitEquiv, Function.comp]
  have hs2 : Summable (((f ∘ intSplitEquiv) ∘ Sum.inr) ∘ Sum.inr) :=
    hneg.congr fun n => by simp [intSplitEquiv, Function.comp, Int.negSucc_eq]
  have hs12 : Summable ((f ∘ intSplitEquiv) ∘ Sum.inr) :=
    Summable.sum (f := (f ∘ intSplitEquiv) ∘ Sum.inr) hs1 hs2
  exact Summable.sum (f := f ∘ intSplitEquiv) hs0 hs12

private lemma ofReal_tsum_le_tsum_ofReal {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∑' a, f a) ≤ ∑' a, ENNReal.ofReal (f a) := by
  by_cases hs : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf hs).le
  · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]; exact bot_le

private lemma measurable_ennreal_tsum_int {f : ℤ → ℝ → ENNReal} (hf : ∀ m, Measurable (f m)) :
    Measurable (fun θ => ∑' m : ℤ, f m θ) := by
  have heq : (fun θ => ∑' m : ℤ, f m θ) = fun θ => ⨆ s : Finset ℤ, ∑ m ∈ s, f m θ := by
    funext θ; exact tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun m _ => hf m

private lemma integrableOn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x => ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_on {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, ∑ i ∈ t, f i x ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ## 1. Dirichlet Kernel `L¹` Norm and Harmonic / Euler–Mascheroni Lower Bounds -/

/-- The 1D Dirichlet kernel `sin(π B θ) / sin(π θ)`, extended continuously by `B` at `θ = 0`. -/
noncomputable def dirichletKernel1D (B : ℕ) (θ : ℝ) : ℝ :=
  if θ = 0 then (B : ℝ) else Real.sin (Real.pi * B * θ) / Real.sin (Real.pi * θ)

/-- Exact finite geometric sum identity:
    `‖∑_{u < B} exp(-2πi u θ)‖ = |dirichletKernel1D B θ|` for `θ ∈ [-1/2, 1/2]`. -/
theorem norm_geom_sum_eq_abs_dirichletKernel1D (B : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    ‖∑ u ∈ Finset.range B,
      Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (θ : ℂ)))‖ =
      |dirichletKernel1D B θ| := by
  by_cases h0 : θ = 0
  · subst h0
    simp [dirichletKernel1D]
  · have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := by
      intro hsin
      have hpos_or_neg : (0 < θ ∧ θ ≤ 1 / 2) ∨ (-1 / 2 ≤ θ ∧ θ < 0) := by
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact Or.inr ⟨hθ.1, hlt⟩
        · exact Or.inl ⟨hgt, hθ.2⟩
      rcases hpos_or_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hpi1 : 0 < Real.pi * θ := mul_pos Real.pi_pos h1
        have hpi2 : Real.pi * θ < Real.pi := by nlinarith [Real.pi_pos]
        exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpi1 hpi2)) hsin
      · have hpi1 : 0 < Real.pi * (-θ) := mul_pos Real.pi_pos (neg_pos.mpr h2)
        have hpi2 : Real.pi * (-θ) < Real.pi := by nlinarith [Real.pi_pos]
        have hs : 0 < Real.sin (Real.pi * (-θ)) := Real.sin_pos_of_pos_of_lt_pi hpi1 hpi2
        rw [mul_neg, Real.sin_neg] at hs
        linarith
    let r : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ)))
    have hterm : ∀ u : ℕ,
        Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (θ : ℂ))) = r ^ u := by
      intro u
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hdiff : ∀ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) - 1 =
        Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) *
          (-2 * Complex.I * (Real.sin (Real.pi * x) : ℂ)) := by
      intro x
      have hsin_c : (Real.sin (Real.pi * x) : ℂ) =
          (Complex.exp ((Real.pi * x : ℝ) * Complex.I) -
            Complex.exp (-(Real.pi * x : ℝ) * Complex.I)) / (2 * Complex.I) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp
        field_simp [h2i]
        rw [Complex.I_sq]; ring
      rw [hsin_c]
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp
      have hlhs : Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) *
          (-2 * Complex.I * ((Complex.exp ((Real.pi * x : ℝ) * Complex.I) -
            Complex.exp (-(Real.pi * x : ℝ) * Complex.I)) / (2 * Complex.I))) =
          Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) *
            (Complex.exp (-(Real.pi * x : ℝ) * Complex.I) -
              Complex.exp ((Real.pi * x : ℝ) * Complex.I)) := by
        field_simp [h2i]; ring
      rw [hlhs, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : -(Real.pi * Complex.I * (x : ℂ)) + -(Real.pi * x : ℝ) * Complex.I =
          -(2 * Real.pi * Complex.I * (x : ℂ)) := by push_cast; ring
      have h2 : -(Real.pi * Complex.I * (x : ℂ)) + (Real.pi * x : ℝ) * Complex.I = 0 := by
        push_cast; ring
      rw [h1, h2, Complex.exp_zero]
    have hr_ne : r ≠ 1 := by
      intro hr1
      have h0' : r - 1 = 0 := sub_eq_zero.mpr hr1
      rw [show r = Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) from rfl, hdiff θ] at h0'
      have h1 : Complex.exp (-(Real.pi * Complex.I * (θ : ℂ))) ≠ 0 := Complex.exp_ne_zero _
      have h2 : (-2 : ℂ) * Complex.I ≠ 0 := by simp
      have hs0 : (Real.sin (Real.pi * θ) : ℂ) = 0 := by
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left h1)).resolve_left h2
      exact hsin_ne (Complex.ofReal_eq_zero.mp hs0)
    have hr_pow : r ^ B = Complex.exp (-(2 * Real.pi * Complex.I * ((B * θ : ℝ) : ℂ))) := by
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hsum : ∑ u ∈ Finset.range B,
        Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (θ : ℂ))) =
        (r ^ B - 1) / (r - 1) := by
      simp_rw [hterm]
      exact geom_sum_eq hr_ne B
    rw [hsum, hr_pow, show r = Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) from rfl,
      hdiff (B * θ), hdiff θ, norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
    have hunit : ∀ y : ℝ, ‖Complex.exp (-(Real.pi * Complex.I * (y : ℂ)))‖ = 1 := fun y => by
      rw [show -(Real.pi * Complex.I * (y : ℂ)) = ((-(Real.pi * y) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hunit (B * θ), one_mul, hunit θ, one_mul]
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, mul_one]
    have hcancel : 2 * |Real.sin (Real.pi * (B * θ))| / (2 * |Real.sin (Real.pi * θ)|) =
        |Real.sin (Real.pi * B * θ) / Real.sin (Real.pi * θ)| := by
      rw [abs_div, show Real.pi * B * θ = Real.pi * (B * θ) by ring]
      field_simp
    rw [hcancel, dirichletKernel1D, ite_eq_right h0]

/-- Continuity of `θ ↦ |dirichletKernel1D B θ|` on `[-1/2, 1/2]`. -/
theorem continuousOn_abs_dirichletKernel1D (B : ℕ) :
    ContinuousOn (fun θ : ℝ => |dirichletKernel1D B θ|) (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
  have hcont : Continuous (fun θ : ℝ =>
      ‖∑ u ∈ Finset.range B,
        Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (θ : ℂ)))‖) := by
    fun_prop
  exact hcont.continuousOn.congr fun θ hθ =>
    (norm_geom_sum_eq_abs_dirichletKernel1D B hθ).symm

/-- The continuous Dirichlet `L¹` constant `A_B = ∫_{-1/2}^{1/2} |sin(π B θ) / sin(π θ)| dθ`. -/
noncomputable def dirichletL1 (B : ℕ) : ℝ :=
  ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |dirichletKernel1D B θ|

theorem dirichletL1_nonneg (B : ℕ) : 0 ≤ dirichletL1 B :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _

theorem abs_dirichletKernel1D_neg (B : ℕ) (θ : ℝ) :
    |dirichletKernel1D B (-θ)| = |dirichletKernel1D B θ| := by
  unfold dirichletKernel1D
  by_cases h0 : θ = 0
  · subst h0; simp
  · have hn0 : -θ ≠ 0 := neg_ne_zero.mpr h0
    simp [h0, hn0, mul_neg, Real.sin_neg]

theorem dirichletL1_eq_two_mul_half (B : ℕ) :
    dirichletL1 B = 2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), |dirichletKernel1D B θ| := by
  unfold dirichletL1
  have hint : IntervalIntegrable (fun θ => |dirichletKernel1D B θ|) volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    (continuousOn_abs_dirichletKernel1D B).intervalIntegrable_of_Icc (by norm_num)
  have h1 : IntervalIntegrable (fun θ => |dirichletKernel1D B θ|) volume (-1 / 2 : ℝ) 0 :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
  have h2 : IntervalIntegrable (fun θ => |dirichletKernel1D B θ|) volume 0 (1 / 2 : ℝ) :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ θ in (-1 / 2 : ℝ)..0, |dirichletKernel1D B θ| =
      ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), |dirichletKernel1D B θ| := by
    have := intervalIntegral.integral_comp_neg (fun θ => |dirichletKernel1D B θ|)
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    simp only [neg_zero] at this
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, ← this]
    refine intervalIntegral.integral_congr fun θ _ => abs_dirichletKernel1D_neg B θ
  linarith

/-- Elementary integral `∫_{jπ}^{(j+1)π} |sin u| du = 2`. -/
private lemma integral_abs_sin_period (j : ℕ) :
    ∫ u in ((j : ℝ) * Real.pi)..(((j + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| = 2 := by
  have hshift := intervalIntegral.integral_comp_add_right (fun u : ℝ => |Real.sin u|)
    ((j : ℝ) * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
  have hbound : ((j + 1 : ℕ) : ℝ) * Real.pi = Real.pi + (j : ℝ) * Real.pi := by push_cast; ring
  rw [zero_add, ← hbound] at hshift
  rw [← hshift]
  have hper : ∀ u : ℝ, |Real.sin (u + (j : ℝ) * Real.pi)| = |Real.sin u| := fun u => by
    rw [Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc ∫ u in (0 : ℝ)..Real.pi, |Real.sin (u + (j : ℝ) * Real.pi)|
      = ∫ u in (0 : ℝ)..Real.pi, |Real.sin u| :=
        intervalIntegral.integral_congr fun u _ => hper u
    _ = ∫ u in (0 : ℝ)..Real.pi, Real.sin u := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hu
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hu)
    _ = 2 := by
        rw [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num

/-- **Elementary harmonic lower bound on `A_B`:**
    `A_B ≥ (4 / π²) H_{⌊B/2⌋}` for all `B : ℕ`. -/
theorem dirichletL1_ge_harmonic (B : ℕ) :
    (4 / Real.pi ^ 2) * (harmonic (B / 2) : ℝ) ≤ dirichletL1 B := by
  by_cases hB : B < 2
  · have hd : B / 2 = 0 := Nat.div_eq_of_lt hB
    rw [hd, harmonic_zero]
    simpa using dirichletL1_nonneg B
  have hB2 : 2 ≤ B := Nat.le_of_not_lt hB
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  set n : ℕ := B / 2
  have hn_le : (n : ℝ) * Real.pi ≤ Real.pi * (B : ℝ) / 2 := by
    have hnat : 2 * n ≤ B := Nat.mul_div_le B 2
    have hr : (2 : ℝ) * (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
    nlinarith [Real.pi_pos]
  have hpiB_pos : 0 < Real.pi * (B : ℝ) := mul_pos Real.pi_pos hBpos
  have hint_kern : IntervalIntegrable (fun θ => |dirichletKernel1D B θ|)
      volume (0 : ℝ) (1 / 2 : ℝ) :=
    ((continuousOn_abs_dirichletKernel1D B).mono
      (fun (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ)) =>
        ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hstep1 : ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), |Real.sin (Real.pi * B * θ)| / (Real.pi * θ) ≤
      ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), |dirichletKernel1D B θ| := by
    have hint_lhs : IntervalIntegrable (fun θ => |Real.sin (Real.pi * B * θ)| / (Real.pi * θ))
        volume (0 : ℝ) (1 / 2 : ℝ) := by
      have hcont : ContinuousOn (fun θ : ℝ => |Real.sin (Real.pi * B * θ)| / (Real.pi * θ))
          (Set.Ioc (0 : ℝ) (1 / 2 : ℝ)) := by
        refine (continuous_abs.comp (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).continuousOn.div
          (continuous_const.mul continuous_id).continuousOn ?_
        intro θ hθ
        exact ne_of_gt (mul_pos Real.pi_pos hθ.1)
      have hmeas : AEStronglyMeasurable
          (fun θ : ℝ => |Real.sin (Real.pi * B * θ)| / (Real.pi * θ))
          (volume.restrict (Set.Ioc (0 : ℝ) (1 / 2 : ℝ))) :=
        hcont.aestronglyMeasurable measurableSet_Ioc
      have hbd : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2 : ℝ))),
          ‖|Real.sin (Real.pi * B * θ)| / (Real.pi * θ)‖ ≤ (B : ℝ) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => ?_
        have hpos : 0 < Real.pi * θ := mul_pos Real.pi_pos hθ.1
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) hpos.le)]
        rw [div_le_iff₀ hpos]
        have hsin : |Real.sin (Real.pi * B * θ)| ≤ |Real.pi * B * θ| := Real.abs_sin_le_abs
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hBpos.le) hθ.1.le)] at hsin
        linarith
      exact intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num) |>.mpr
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono' hmeas hbd)
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_lhs)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_kern)
      measurableSet_Ioc fun θ hθ => ?_
    have hθne : θ ≠ 0 := ne_of_gt hθ.1
    have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1) (by nlinarith [Real.pi_pos, hθ.2])
    have hsin_le : Real.sin (Real.pi * θ) ≤ Real.pi * θ := Real.sin_le (mul_pos Real.pi_pos hθ.1).le
    rw [dirichletKernel1D, ite_eq_right hθne, abs_div, abs_of_pos hsin_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hsin_pos hsin_le
  have hsub : 2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), |Real.sin (Real.pi * B * θ)| / (Real.pi * θ) =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi * B / 2), |Real.sin u| / u := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => |Real.sin u| / u) (ne_of_gt hpiB_pos) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hrhs_eq : ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), |Real.sin (Real.pi * B * θ)| / (Real.pi * θ) =
        (B : ℝ) * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ),
          |Real.sin (Real.pi * B * θ)| / (Real.pi * B * θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      by_cases h0 : θ = 0
      · simp [h0]
      · field_simp [ne_of_gt hBpos, Real.pi_ne_zero, h0]
    rw [hrhs_eq, hcomp]
    have harg : Real.pi * (B : ℝ) * (1 / 2 : ℝ) = Real.pi * (B : ℝ) / 2 := by ring
    rw [harg]
    field_simp [ne_of_gt hBpos, Real.pi_ne_zero]
  have hint_sinc : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun u : ℝ => |Real.sin u| / u) volume a b := by
    intro a b ha hab
    have hcont : ContinuousOn (fun u : ℝ => |Real.sin u| / u) (Set.Ioc a b) := by
      refine (continuous_abs.comp Real.continuous_sin).continuousOn.div
        continuous_id.continuousOn ?_
      intro u hu; exact ne_of_gt (lt_of_le_of_lt ha hu.1)
    have hmeas : AEStronglyMeasurable (fun u : ℝ => |Real.sin u| / u)
        (volume.restrict (Set.Ioc a b)) := hcont.aestronglyMeasurable measurableSet_Ioc
    have hbd : ∀ᵐ u ∂(volume.restrict (Set.Ioc a b)), ‖|Real.sin u| / u‖ ≤ 1 := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
      have hpos : 0 < u := lt_of_le_of_lt ha hu.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) hpos.le),
        div_le_one hpos]
      simpa [abs_of_pos hpos] using Real.abs_sin_le_abs (x := u)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono' hmeas hbd)
  have htrim : ∫ u in (0 : ℝ)..((n : ℝ) * Real.pi), |Real.sin u| / u ≤
      ∫ u in (0 : ℝ)..(Real.pi * B / 2), |Real.sin u| / u :=
    intervalIntegral.integral_mono_interval (le_refl 0) (by positivity) hn_le
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        div_nonneg (abs_nonneg _) (le_of_lt hu.1))
      (hint_sinc 0 (Real.pi * B / 2) (le_refl 0) (by positivity))
  have hsum_ge : ∑ j ∈ Finset.range n, (2 / (((j + 1 : ℕ) : ℝ) * Real.pi)) ≤
      ∫ u in (0 : ℝ)..((n : ℝ) * Real.pi), |Real.sin u| / u := by
    have hsplit : ∫ u in (0 : ℝ)..((n : ℝ) * Real.pi), |Real.sin u| / u =
        ∑ j ∈ Finset.range n,
          ∫ u in ((j : ℝ) * Real.pi)..(((j + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| / u := by
      have := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u : ℝ => |Real.sin u| / u)
        (a := fun j : ℕ => (j : ℝ) * Real.pi)
        (n := n)
        (fun j _ => hint_sinc _ _ (by positivity) (by push_cast; nlinarith [Real.pi_pos]))
      simpa using this.symm
    rw [hsplit]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpos_r : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * Real.pi := by positivity
    have hle_ab : (j : ℝ) * Real.pi ≤ ((j + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; nlinarith [Real.pi_pos]
    have hlow : ∫ u in ((j : ℝ) * Real.pi)..(((j + 1 : ℕ) : ℝ) * Real.pi),
        |Real.sin u| / (((j + 1 : ℕ) : ℝ) * Real.pi) ≤
      ∫ u in ((j : ℝ) * Real.pi)..(((j + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| / u := by
      rw [intervalIntegral.integral_of_le hle_ab, intervalIntegral.integral_of_le hle_ab]
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_ab).mp
          ((continuous_abs.comp Real.continuous_sin).div_const _ |>.continuousOn.intervalIntegrable_of_Icc hle_ab))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_ab).mp
          (hint_sinc _ _ (by positivity) hle_ab))
        measurableSet_Ioc fun u hu => ?_
      have hupos : 0 < u := lt_of_le_of_lt (by positivity) hu.1
      exact div_le_div_of_nonneg_left (abs_nonneg _) hupos hu.2
    rw [intervalIntegral.integral_div, integral_abs_sin_period j] at hlow
    exact hlow
  have hharm : (4 / Real.pi ^ 2) * (harmonic n : ℝ) =
      (2 / Real.pi) * ∑ j ∈ Finset.range n, (2 / (((j + 1 : ℕ) : ℝ) * Real.pi)) := by
    rw [harmonic, Rat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  rw [dirichletL1_eq_two_mul_half]
  calc (4 / Real.pi ^ 2) * (harmonic n : ℝ)
      = (2 / Real.pi) * ∑ j ∈ Finset.range n, (2 / (((j + 1 : ℕ) : ℝ) * Real.pi)) := hharm
    _ ≤ (2 / Real.pi) * ∫ u in (0 : ℝ)..((n : ℝ) * Real.pi), |Real.sin u| / u :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    _ ≤ (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi * B / 2), |Real.sin u| / u :=
        mul_le_mul_of_nonneg_left htrim (by positivity)
    _ = 2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), |Real.sin (Real.pi * B * θ)| / (Real.pi * θ) := hsub.symm
    _ ≤ 2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), |dirichletKernel1D B θ| :=
        mul_le_mul_of_nonneg_left hstep1 (by norm_num)

/-- Full Euler–Mascheroni lower bound:
    `A_B ≥ (4 / π²)(ln ⌊B/2⌋ + γ)` for all `B ≥ 2`. -/
theorem dirichletL1_ge_log_add_gamma {B : ℕ} (hB : 2 ≤ B) :
    (4 / Real.pi ^ 2) * (Real.log ((B / 2 : ℕ) : ℝ) + Real.eulerMascheroniConstant) ≤
      dirichletL1 B := by
  have hn : B / 2 ≠ 0 := by omega
  have hlt : Real.eulerMascheroniConstant < Real.eulerMascheroniSeq' (B / 2) :=
    Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (B / 2)
  have hseq : Real.eulerMascheroniSeq' (B / 2) =
      (harmonic (B / 2) : ℝ) - Real.log ((B / 2 : ℕ) : ℝ) := by
    simp [Real.eulerMascheroniSeq', hn]
  rw [hseq] at hlt
  have hle : Real.log ((B / 2 : ℕ) : ℝ) + Real.eulerMascheroniConstant ≤ (harmonic (B / 2) : ℝ) := by
    linarith
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (dirichletL1_ge_harmonic B)

/-- Elementary logarithmic lower bound:
    `A_B ≥ (4 / π²) ln(⌊B/2⌋ + 1)` for all `B : ℕ`. -/
theorem dirichletL1_ge_log_add_one (B : ℕ) :
    (4 / Real.pi ^ 2) * Real.log (((B / 2 : ℕ) : ℝ) + 1) ≤ dirichletL1 B := by
  have hlog : Real.log (((B / 2 : ℕ) : ℝ) + 1) ≤ (harmonic (B / 2) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic (B / 2)
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans (dirichletL1_ge_harmonic B)

/-! ## 2. Gaussian Fourier `L¹` Norm and `W ≥ A_B^D - ε` Barrier -/

/-- Exact continuous Fourier `L¹` norm of a 1D real-center/frequency Gaussian (`y > 0`). -/
theorem fourier_gaussian_1D_L1_eq_one {y : ℝ} (hy : 0 < y) (c ξ : ℝ) :
    ∫ t : ℝ, ‖𝓕 (fun x : ℝ =>
      Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((x : ℂ) - (c : ℂ)) ^ 2 +
        2 * Real.pi * Complex.I * ((x : ℂ) - (c : ℂ)) * (ξ : ℂ))) t‖ = 1 := by
  have hf_shift : ∀ t : ℝ,
      𝓕 (fun x : ℝ =>
        Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((x : ℂ) - (c : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((x : ℂ) - (c : ℂ)) * (ξ : ℂ))) t =
      Complex.exp (-(2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ))) *
        (1 / (y : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((t : ℂ) - (ξ : ℂ)) ^ 2)) := by
    intro t
    have hft := congr_fun (fourier_gaussian_pi' (b := (y : ℂ)) (by simpa using hy)
      (Complex.I * (ξ : ℂ))) (t : ℝ)
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul] at hft ⊢
    have hch := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ => Complex.exp (↑(-2 * Real.pi * (u + c) * t) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (u : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))) (-c)
    have heq_int : ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((x : ℂ) - (c : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((x : ℂ) - (c : ℂ)) * (ξ : ℂ)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ))) *
        ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * t) * Complex.I) *
          Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (u : ℂ) ^ 2 +
            2 * Real.pi * (Complex.I * (ξ : ℂ)) * (u : ℂ)) := by
      have hch' : ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) *
          Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((x : ℂ) - (c : ℂ)) ^ 2 +
            2 * Real.pi * Complex.I * ((x : ℂ) - (c : ℂ)) * (ξ : ℂ)) =
        ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * (u + c) * t) * Complex.I) *
          Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (u : ℂ) ^ 2 +
            2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) := by
        have hsub := MeasureTheory.integral_add_right_eq_self (μ := volume)
          (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) *
            Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((x : ℂ) - (c : ℂ)) ^ 2 +
              2 * Real.pi * Complex.I * ((x : ℂ) - (c : ℂ)) * (ξ : ℂ))) c
        rw [← hsub]
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun u => ?_)
        push_cast; ring_nf
      rw [hch', ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [heq_int, hft]
    congr 3
    ring_nf; simp [Complex.I_sq]
  have hnorm : ∀ t : ℝ,
      ‖𝓕 (fun x : ℝ =>
        Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((x : ℂ) - (c : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((x : ℂ) - (c : ℂ)) * (ξ : ℂ))) t‖ =
      (Real.sqrt y)⁻¹ * Real.exp (-(Real.pi / y) * (t - ξ) ^ 2) := by
    intro t
    rw [hf_shift t, norm_mul, norm_mul]
    have h1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ)))‖ = 1 := by
      rw [show -(2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ)) =
        ((-(2 * Real.pi * c * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have h2 : ‖(1 : ℂ) / (y : ℂ) ^ (1 / 2 : ℂ)‖ = (Real.sqrt y)⁻¹ := by
      rw [one_div, norm_inv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hy.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hy.le _), ← Real.sqrt_eq_rpow]
    have h3 : ‖Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((t : ℂ) - (ξ : ℂ)) ^ 2)‖ =
        Real.exp (-(Real.pi / y) * (t - ξ) ^ 2) := by
      rw [show -(Real.pi : ℂ) / (y : ℂ) * ((t : ℂ) - (ξ : ℂ)) ^ 2 =
        ((-(Real.pi / y) * (t - ξ) ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.norm_exp_ofReal _
    rw [h1, h2, h3, one_mul]
  simp_rw [hnorm]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self
      (fun u : ℝ => Real.exp (-(Real.pi / y) * u ^ 2)) ξ]
  have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℝ) (b := Real.pi / y)
    (by positivity)
  simp only [Real.norm_eq_abs, sq_abs, Module.finrank_self, Nat.cast_one] at hgauss
  rw [hgauss]
  have hsimp : Real.pi / (Real.pi / y) = y := by field_simp [Real.pi_ne_zero, ne_of_gt hy]
  rw [hsimp, ← Real.sqrt_eq_rpow]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hy))

/-- Exact periodized `L¹` bound for a 1D real-center/frequency Gaussian via Poisson summation:
    `∫_{-1/2}^{1/2} ‖∑' n : ℤ, exp(-π y (n-c)² + 2πi (n-c)(ξ-θ))‖ dθ ≤ 1`. -/
theorem gaussian_1D_periodized_L1_le_one {y : ℝ} (hy : 0 < y) (c ξ : ℝ) :
    ∫ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
        2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * ((ξ : ℂ) - (θ : ℂ)))‖ ≤ 1 := by
  let H : ℝ → ℝ := fun t => (Real.sqrt y)⁻¹ * Real.exp (-(Real.pi / y) * (t - ξ) ^ 2)
  have hH_nn : ∀ t, 0 ≤ H t := fun t => by positivity
  have hH_int : Integrable H volume := by
    refine (integrable_exp_neg_mul_sq (show 0 < Real.pi / y by positivity)).comp_sub_right ξ
      |>.const_mul (Real.sqrt y)⁻¹
  have hH_integral : ∫ t : ℝ, H t = 1 := by
    dsimp only [H]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ => Real.exp (-(Real.pi / y) * u ^ 2)) ξ]
    have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℝ) (b := Real.pi / y)
      (by positivity)
    simp only [Real.norm_eq_abs, sq_abs, Module.finrank_self, Nat.cast_one] at hgauss
    rw [hgauss]
    have hsimp : Real.pi / (Real.pi / y) = y := by field_simp [Real.pi_ne_zero, ne_of_gt hy]
    rw [hsimp, show y ^ ((1 : ℝ) / 2) = Real.sqrt y by rw [Real.sqrt_eq_rpow]]
    exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hy))
  have hpoisson : ∀ θ : ℝ,
      ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
        2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * ((ξ : ℂ) - (θ : ℂ)))‖ ≤
      ∑' m : ℤ, H (θ + m) := by
    intro θ
    let b : ℂ := (y * c : ℝ) + Complex.I * ((ξ - θ : ℝ) : ℂ)
    have hfac : ∀ n : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * ((ξ : ℂ) - (θ : ℂ))) =
        Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (c : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (c : ℂ) * ((ξ : ℂ) - (θ : ℂ))) *
        Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ)) := by
      intro n
      rw [← Complex.exp_add]
      congr 1; dsimp only [b]; push_cast; ring
    simp_rw [hfac, tsum_mul_left]
    rw [Complex.tsum_exp_neg_quadratic (a := (y : ℂ)) (by simpa using hy) b]
    rw [← mul_assoc, ← tsum_mul_left]
    have hterm_norm : ∀ m : ℤ,
        ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (c : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (c : ℂ) * ((ξ : ℂ) - (θ : ℂ))) *
          (1 / (y : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2)‖ =
        H (θ + m) := by
      intro m
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, one_div, norm_inv]
      have hsqrt : ‖(y : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt y := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hy.le,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.le _),
          ← Real.sqrt_eq_rpow]
      rw [hsqrt, mul_right_comm, mul_comm _ (Real.sqrt y)⁻¹, ← Real.exp_add]
      congr 2
      have hre1 : (-(Real.pi : ℂ) * (y : ℂ) * (c : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (c : ℂ) * ((ξ : ℂ) - (θ : ℂ))).re = -Real.pi * y * c ^ 2 := by
        simp [Complex.mul_re, Complex.sub_re, sq]
      have hre2 : (-(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2).re =
          -(Real.pi / y) * ((m + θ - ξ) ^ 2 - (y * c) ^ 2) := by
        have hmb : (m : ℂ) + Complex.I * b =
            (((m : ℝ) + θ - ξ : ℝ) : ℂ) + ((y * c : ℝ) : ℂ) * Complex.I := by
          dsimp only [b]; push_cast; ring_nf; simp [Complex.I_sq]; ring
        rw [hmb, show -(Real.pi : ℂ) / (y : ℂ) = ((-(Real.pi / y) : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.re_ofReal_mul]
        simp [sq, Complex.mul_re, Complex.mul_im]
      rw [hre1, hre2]
      have hne : y ≠ 0 := ne_of_gt hy
      field_simp [hne]; ring
    have hsum_H : Summable (fun m : ℤ => H (θ + m)) := by
      have hsq : ∀ m : ℤ, H (θ + m) ≤
          (Real.sqrt y)⁻¹ * Real.exp (-(Real.pi / y) * ((m : ℝ) ^ 2 / 2 - (θ - ξ) ^ 2)) := by
        intro m
        dsimp only [H]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have h1 : (m : ℝ) ^ 2 / 2 - (θ - ξ) ^ 2 ≤ ((θ + m) - ξ) ^ 2 := by
          nlinarith [sq_nonneg ((m : ℝ) + 2 * (θ - ξ))]
        have hpos : 0 < Real.pi / y := div_pos Real.pi_pos hy
        have := mul_le_mul_of_nonneg_left h1 hpos.le
        rw [neg_mul, neg_mul]; linarith
      have hnat : Summable (fun n : ℕ => Real.exp (-(Real.pi / (2 * y)) * (n : ℝ) ^ 2)) := by
        have hr : Real.exp (-(Real.pi / (2 * y))) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith [div_pos Real.pi_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hy)])
        refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
          (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          simpa [sq] using (Nat.cast_le (α := ℝ).mpr (Nat.le_mul_self n))
        have hpos : 0 < Real.pi / (2 * y) := div_pos Real.pi_pos (mul_pos (by norm_num) hy)
        nlinarith
      let gdom : ℤ → ℝ := fun m =>
        (Real.sqrt y)⁻¹ * Real.exp ((Real.pi / y) * (θ - ξ) ^ 2) *
          Real.exp (-(Real.pi / (2 * y)) * (m : ℝ) ^ 2)
      have hpos_t : Summable (fun n : ℕ => gdom ((n : ℤ) + 1)) :=
        (((summable_nat_add_iff 1).mpr hnat).congr fun n => by push_cast; rfl).mul_left _
      have hneg_t : Summable (fun n : ℕ => gdom (-((n : ℤ) + 1))) :=
        hpos_t.congr fun n => by dsimp only [gdom]; push_cast; ring_nf
      have hgeom : Summable gdom := summable_int_of_tails (f := gdom) hpos_t hneg_t
      refine Summable.of_nonneg_of_le (fun _ => hH_nn _) (fun m => ?_) hgeom
      refine (hsq m).trans_eq ?_
      dsimp only [gdom]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hsum_norm : Summable (fun m : ℤ =>
        ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (c : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (c : ℂ) * ((ξ : ℂ) - (θ : ℂ))) *
          (1 / (y : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2)‖) := by
      simpa only [hterm_norm] using hsum_H
    calc ‖∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (c : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (c : ℂ) * ((ξ : ℂ) - (θ : ℂ))) *
          (1 / (y : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2)‖
        ≤ ∑' m : ℤ, ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (c : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (c : ℂ) * ((ξ : ℂ) - (θ : ℂ))) *
          (1 / (y : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' m : ℤ, H (θ + m) := by simp_rw [hterm_norm]
  have hshift_sum : IntegrableOn (fun θ => ∑' m : ℤ, H (θ + m))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) volume ∧
      ∫ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), ∑' m : ℤ, H (θ + m) =
      ∫ t : ℝ, H t := by
    have htsum_eq : ∀ m : ℤ,
        ∫⁻ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (H (θ + m)) =
        ∫⁻ t in Set.Ioc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2), ENNReal.ofReal (H t) := by
      intro m
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioc,
        ← MeasureTheory.lintegral_indicator measurableSet_Ioc]
      rw [← MeasureTheory.lintegral_add_right_eq_self
        (fun t : ℝ => (Set.Ioc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).indicator
          (fun t => ENNReal.ofReal (H t)) t) (m : ℝ)]
      congr 1; funext θ
      by_cases hθ : θ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)
      · have hθm : θ + m ∈ Set.Ioc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) :=
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθm]
      · have hθm : θ + m ∉ Set.Ioc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) :=
          fun h => hθ ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθm]
    have hdisj : Pairwise fun m₁ m₂ : ℤ =>
        Disjoint (Set.Ioc ((m₁ : ℝ) - 1 / 2) ((m₁ : ℝ) + 1 / 2))
          (Set.Ioc ((m₂ : ℝ) - 1 / 2) ((m₂ : ℝ) + 1 / 2)) := by
      intro m₁ m₂ hne
      rw [Set.disjoint_left]; intro t h1 h2
      have hlt : (m₁ : ℝ) < (m₂ : ℝ) + 1 ∧ (m₂ : ℝ) < (m₁ : ℝ) + 1 :=
        ⟨by linarith [h1.1, h2.2], by linarith [h2.1, h1.2]⟩
      have : m₁ < m₂ + 1 ∧ m₂ < m₁ + 1 := by exact_mod_cast hlt
      omega
    have hunion : (⋃ m : ℤ, Set.Ioc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)) = Set.univ := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
      refine ⟨⌈t + 1 / 2⌉ - 1, ?_, ?_⟩
      · have := Int.ceil_lt_add_one (t + 1 / 2); push_cast; linarith
      · have := Int.le_ceil (t + 1 / 2); push_cast; linarith
    have hlint : ∫⁻ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        ∑' m : ℤ, ENNReal.ofReal (H (θ + m)) =
        ∫⁻ t : ℝ, ENNReal.ofReal (H t) := by
      rw [MeasureTheory.lintegral_tsum
        (f := fun (m : ℤ) (θ : ℝ) => ENNReal.ofReal (H (θ + m)))
        (fun m => (ENNReal.continuous_ofReal.comp
          (by fun_prop : Continuous fun θ => H (θ + m))).measurable.aemeasurable)]
      simp_rw [htsum_eq]
      rw [← MeasureTheory.lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj, hunion,
        Measure.restrict_univ]
    have hfin : ∫⁻ t : ℝ, ENNReal.ofReal (H t) < ⊤ := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ hH_nn)]
      exact ENNReal.ofReal_lt_top
    have hH_sum_meas : AEStronglyMeasurable (fun θ => ∑' m : ℤ, H (θ + m))
        (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))) := by
      have hne_top : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))),
          (∑' m : ℤ, ENNReal.ofReal (H (θ + m))) ≠ ⊤ :=
        (ae_lt_top (measurable_ennreal_tsum_int fun m =>
          (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun θ => H (θ + m))).measurable)
          (by dsimp only [Function.comp_def]; rw [hlint]; exact hfin.ne)).mono fun _ h => h.ne
      have hlim : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))),
          Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), H (θ + m)) atTop
            (𝓝 (∑' m : ℤ, H (θ + m))) := by
        filter_upwards [hne_top] with θ hθ
        have hsumm : Summable (fun m : ℤ => H (θ + m)) :=
          (ENNReal.summable_toReal hθ).congr fun m => ENNReal.toReal_ofReal (hH_nn _)
        have htend_s : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro s
          refine ⟨s.sup Int.natAbs, fun N hN z hz => ?_⟩
          have hle : z.natAbs ≤ N := le_trans (Finset.le_sup (f := Int.natAbs) hz) hN
          rw [Finset.mem_Icc]; omega
        exact hsumm.hasSum.comp htend_s
      exact aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ)
        (fun N => (by fun_prop : Continuous fun θ : ℝ =>
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), H (θ + m)).aestronglyMeasurable) hlim
    have h_int_sum : IntegrableOn (fun θ => ∑' m : ℤ, H (θ + m))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) volume := by
      refine ⟨hH_sum_meas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun θ => tsum_nonneg fun _ => hH_nn _)]
      have h_eq : ∫⁻ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (∑' m : ℤ, H (θ + m)) ≤
          ∫⁻ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), ∑' m : ℤ, ENNReal.ofReal (H (θ + m)) :=
        MeasureTheory.lintegral_mono fun _ => ofReal_tsum_le_tsum_ofReal (fun _ => hH_nn _)
      exact lt_of_le_of_lt h_eq (by rwa [hlint])
    have hlhs_ofReal : ENNReal.ofReal (∫ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        ∑' m : ℤ, H (θ + m)) =
        ∫⁻ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
          ENNReal.ofReal (∑' m : ℤ, H (θ + m)) :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int_sum
        (ae_of_all _ fun _ => tsum_nonneg fun _ => hH_nn _)
    have hrhs_ofReal : ENNReal.ofReal (∫ t : ℝ, H t) = ∫⁻ t : ℝ, ENNReal.ofReal (H t) :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ hH_nn)
    have h_ae_eq : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))),
        ENNReal.ofReal (∑' m : ℤ, H (θ + m)) = ∑' m : ℤ, ENNReal.ofReal (H (θ + m)) := by
      have hne_top : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))),
          (∑' m : ℤ, ENNReal.ofReal (H (θ + m))) ≠ ⊤ :=
        (ae_lt_top (measurable_ennreal_tsum_int fun m =>
          (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun θ => H (θ + m))).measurable)
          (by dsimp only [Function.comp_def]; rw [hlint]; exact hfin.ne)).mono fun _ h => h.ne
      filter_upwards [hne_top] with θ hθ
      have hsumm : Summable (fun m : ℤ => H (θ + m)) :=
        (ENNReal.summable_toReal hθ).congr fun m => ENNReal.toReal_ofReal (hH_nn _)
      exact ENNReal.ofReal_tsum_of_nonneg (fun _ => hH_nn _) hsumm
    have h_eq_enn : ENNReal.ofReal (∫ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        ∑' m : ℤ, H (θ + m)) = ENNReal.ofReal (∫ t : ℝ, H t) := by
      rw [hlhs_ofReal, hrhs_ofReal, MeasureTheory.lintegral_congr_ae h_ae_eq, hlint]
    exact ⟨h_int_sum, (ENNReal.ofReal_eq_ofReal_iff
      (MeasureTheory.integral_nonneg fun _ => tsum_nonneg fun _ => hH_nn _)
      (MeasureTheory.integral_nonneg hH_nn)).mp h_eq_enn⟩
  have hmeas_lhs : AEStronglyMeasurable (fun θ : ℝ =>
      ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
        2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * ((ξ : ℂ) - (θ : ℂ)))‖)
      (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))) := by
    have hlim : ∀ θ : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * ((ξ : ℂ) - (θ : ℂ)))) atTop
        (𝓝 (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * ((ξ : ℂ) - (θ : ℂ))))) := by
      intro θ
      have hns : Summable (fun n : ℤ => ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * ((ξ : ℂ) - (θ : ℂ)))‖) := by
        let gd : ℤ → ℝ := fun n => Real.exp (-Real.pi * y * ((n : ℝ) - c) ^ 2)
        have hpos_t : Summable (fun n : ℕ => gd ((n : ℤ) + 1)) := by
          have hr : Real.exp (-(Real.pi * y / 2)) < 1 :=
            Real.exp_lt_one_iff.mpr (by linarith [div_pos (mul_pos Real.pi_pos hy) (by norm_num : (0 : ℝ) < 2)])
          refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
            ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
              (Real.exp (Real.pi * y * c ^ 2)))
          dsimp only [gd]; rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hsq : (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 / 2 - c ^ 2 ≤ ((((n : ℤ) + 1 : ℤ) : ℝ) - c) ^ 2 := by
            nlinarith [sq_nonneg ((((n : ℤ) + 1 : ℤ) : ℝ) - 2 * c)]
          have hle : (n : ℝ) ≤ (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by
            have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by simpa [sq] using (Nat.cast_le (α := ℝ).mpr (Nat.le_mul_self n))
            push_cast; linarith
          nlinarith [mul_pos Real.pi_pos hy]
        have hneg_t : Summable (fun n : ℕ => gd (-((n : ℤ) + 1))) := by
          have hr : Real.exp (-(Real.pi * y / 2)) < 1 :=
            Real.exp_lt_one_iff.mpr (by linarith [div_pos (mul_pos Real.pi_pos hy) (by norm_num : (0 : ℝ) < 2)])
          refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
            ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
              (Real.exp (Real.pi * y * c ^ 2)))
          dsimp only [gd]; rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hsq : (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 / 2 - (-c) ^ 2 ≤ ((((n : ℤ) + 1 : ℤ) : ℝ) - (-c)) ^ 2 := by
            nlinarith [sq_nonneg ((((n : ℤ) + 1 : ℤ) : ℝ) - 2 * (-c))]
          have hle : (n : ℝ) ≤ (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by
            have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by simpa [sq] using (Nat.cast_le (α := ℝ).mpr (Nat.le_mul_self n))
            push_cast; linarith
          have heq : (((-((n : ℤ) + 1) : ℤ) : ℝ) - c) ^ 2 = ((((n : ℤ) + 1 : ℤ) : ℝ) - (-c)) ^ 2 := by
            push_cast; ring
          rw [heq]; nlinarith [mul_pos Real.pi_pos hy]
        refine (summable_int_of_tails (f := gd) hpos_t hneg_t).congr fun n => ?_
        dsimp only [gd]; rw [Complex.norm_exp]; congr 1
        simp [sq, Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im]
      have htend_s : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]; intro s
        refine ⟨s.sup Int.natAbs, fun N hN z hz => ?_⟩
        have := le_trans (Finset.le_sup (f := Int.natAbs) hz) hN
        rw [Finset.mem_Icc]; omega
      exact hns.of_norm.hasSum.comp htend_s
    exact (aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ)
      (fun N => (by fun_prop : Continuous fun θ : ℝ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * ((ξ : ℂ) - (θ : ℂ)))).aestronglyMeasurable)
      (ae_of_all _ hlim)).norm
  have hint_sum := hshift_sum.1
  have hint_lhs : IntegrableOn (fun θ : ℝ =>
      ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
        2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * ((ξ : ℂ) - (θ : ℂ)))‖)
      (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) volume :=
    hint_sum.mono' hmeas_lhs (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hpoisson θ)
  calc ∫ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * ((ξ : ℂ) - (θ : ℂ)))‖
      ≤ ∫ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), ∑' m : ℤ, H (θ + m) :=
        MeasureTheory.integral_mono hint_lhs hint_sum hpoisson
    _ = ∫ t : ℝ, H t := hshift_sum.2
    _ = 1 := hH_integral

/-- The fundamental torus cube `(-1/2, 1/2]^D ⊂ ℝ^D`. -/
noncomputable def torusCube (D : ℕ) : Set (Fin D → ℝ) :=
  Set.pi Set.univ fun _ : Fin D => Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)

theorem measurableSet_torusCube (D : ℕ) : MeasurableSet (torusCube D) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem volume_torusCube (D : ℕ) : volume (torusCube D) = 1 := by
  simp [torusCube, Real.volume_pi_Ioc]
  norm_num

/-- Fourier series of a function `f : ℤ^D → ℂ`. -/
noncomputable def fourierSeriesZ {D : ℕ} (f : (Fin D → ℤ) → ℂ) (θ : Fin D → ℝ) : ℂ :=
  ∑' z : Fin D → ℤ, f z *
    Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))

/-- Box indicator on `ℤ^D`. -/
def boxIndZ (D B : ℕ) (z : Fin D → ℤ) : ℂ :=
  if ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) then 1 else 0

/-- Exact `L¹` norm of `fourierSeriesZ (boxIndZ D B)` over `torusCube D` equals `A_B^D`. -/
theorem fourierSeriesZ_boxIndZ_L1 (D B : ℕ) :
    ∫ θ in torusCube D, ‖fourierSeriesZ (boxIndZ D B) θ‖ = (dirichletL1 B) ^ D := by
  let box : Finset (Fin D → ℤ) := Fintype.piFinset fun _ : Fin D => Finset.Ico (0 : ℤ) (B : ℤ)
  have h_eq : ∫ θ in torusCube D, ‖fourierSeriesZ (boxIndZ D B) θ‖ =
      ∫ θ in torusCube D, ∏ j : Fin D, |dirichletKernel1D B (θ j)| := by
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusCube D) fun θ hθ => ?_
    have hfin : fourierSeriesZ (boxIndZ D B) θ =
        ∑ z ∈ box, Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ))) := by
      unfold fourierSeriesZ
      rw [tsum_eq_sum (s := box)]
      · refine Finset.sum_congr rfl fun z hz => ?_
        have hmem : ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) := fun j =>
          Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz j)
        simp [boxIndZ, hmem]
      · intro z hz
        have hnot : ¬(∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ)) := fun h =>
          hz (Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr (h j))
        simp [boxIndZ, hnot]
    rw [hfin]
    have hprod : ∑ z ∈ box,
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ))) =
      ∏ j : Fin D, ∑ u ∈ Finset.range B,
        Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (θ j : ℂ))) := by
      have hexp : ∏ j : Fin D, ∑ u ∈ Finset.range B,
          Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (θ j : ℂ))) =
        ∑ u : Fin D → Fin B,
          ∏ j : Fin D, Complex.exp (-(2 * Real.pi * Complex.I * ((u j : ℕ) : ℂ) * (θ j : ℂ))) := by
        simp_rw [← Fin.sum_univ_eq_sum_range]
        exact Fintype.prod_sum fun j (u : Fin B) =>
          Complex.exp (-(2 * Real.pi * Complex.I * ((u : ℕ) : ℂ) * (θ j : ℂ)))
      rw [hexp]
      refine Finset.sum_bij (fun z hz => fun j => ⟨(z j).toNat, by
        have hm := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz j)
        omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro z₁ hz₁ z₂ hz₂ h
        funext j
        have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz₁ j)
        have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz₂ j)
        have hj : (z₁ j).toNat = (z₂ j).toNat := congrArg Fin.val (congr_fun h j)
        omega
      · intro u _
        refine ⟨fun j => ((u j : ℕ) : ℤ), Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast (u j).isLt⟩, ?_⟩
        funext j; apply Fin.ext; simp
      · intro z hz
        rw [← Complex.exp_sum]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz j)
        have hz_eq : ((z j).toNat : ℂ) = (z j : ℂ) := by
          exact_mod_cast Int.toNat_of_nonneg hm.1
        rw [hz_eq]; ring
    rw [hprod, Complex.norm_prod]
    refine Finset.prod_congr rfl fun j _ =>
      norm_geom_sum_eq_abs_dirichletKernel1D B (Set.Ioc_subset_Icc_self (hθ j (Set.mem_univ j)))
  rw [h_eq]
  have hfub : ∫ θ in torusCube D, ∏ j : Fin D, |dirichletKernel1D B (θ j)| =
      ∏ _j : Fin D, ∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), |dirichletKernel1D B t| := by
    have hres : (volume : Measure (Fin D → ℝ)).restrict (torusCube D) =
        Measure.pi fun _ : Fin D => (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
      unfold torusCube
      exact (Measure.restrict_pi_pi (fun _ : Fin D => (volume : Measure ℝ))
        (fun _ : Fin D => Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)))
    rw [hres]
    exact MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin D => (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)))
      (f := fun (_ : Fin D) (t : ℝ) => |dirichletKernel1D B t|)
  rw [hfub]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact (intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)).symm

/-- **General `L¹` weight barrier (`W ≥ A_B^D - ε`):**
    If each atom `G k : ℤ^D → ℂ` is absolutely summable and has `∫_{[-1/2,1/2]^D} ‖Ĝ_k‖ ≤ 1`,
    and `∑' z, ‖∑ k, w k * G k z - 1_{[0,B)^D}(z)‖ ≤ ε`, then `∑ k, ‖w k‖ ≥ A_B^D - ε`. -/
theorem weight_ge_dirichletL1_pow_sub_eps_of_atom_L1_le_one {ι : Type*} [Fintype ι]
    {D B : ℕ} {ε : ℝ} (w : ι → ℂ) (G : ι → (Fin D → ℤ) → ℂ)
    (hsumG : ∀ k : ι, Summable (fun z : Fin D → ℤ => ‖G k z‖))
    (hL1G : ∀ k : ι, ∫ θ in torusCube D, ‖fourierSeriesZ (G k) θ‖ ≤ 1)
    (herr_sum : Summable (fun z : Fin D → ℤ => ‖(∑ k : ι, w k * G k z) - boxIndZ D B z‖))
    (herr : ∑' z : Fin D → ℤ, ‖(∑ k : ι, w k * G k z) - boxIndZ D B z‖ ≤ ε) :
    (dirichletL1 B) ^ D - ε ≤ ∑ k : ι, ‖w k‖ := by
  let g : (Fin D → ℤ) → ℂ := fun z => ∑ k : ι, w k * G k z
  let f : (Fin D → ℤ) → ℂ := boxIndZ D B
  have hpoint : ∀ θ : Fin D → ℝ,
      ‖fourierSeriesZ f θ‖ ≤ (∑ k : ι, ‖w k‖ * ‖fourierSeriesZ (G k) θ‖) + ε := by
    intro θ
    have hchr : ∀ z : Fin D → ℤ,
        ‖Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))‖ = 1 := by
      intro z
      rw [show -(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)) =
        ((-(2 * Real.pi * ∑ j : Fin D, (z j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsumm_g_k : ∀ k : ι, Summable (fun z : Fin D → ℤ =>
        w k * G k z *
          Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))) := by
      intro k
      refine Summable.of_norm ?_
      simpa only [norm_mul, hchr, mul_one] using (hsumG k).mul_left ‖w k‖
    have hfg : fourierSeriesZ g θ = ∑ k : ι, w k * fourierSeriesZ (G k) θ := by
      unfold fourierSeriesZ
      simp_rw [g, Finset.sum_mul]
      rw [Summable.tsum_finsetSum (fun k _ => hsumm_g_k k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← tsum_mul_left]
      congr 1; funext z; ring
    have hsumm_g : Summable (fun z : Fin D → ℤ =>
        g z * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))) := by
      simpa only [g, Finset.sum_mul] using summable_sum (fun k (_ : k ∈ Finset.univ) => hsumm_g_k k)
    have hsumm_f : Summable (fun z : Fin D → ℤ =>
        f z * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))) := by
      let box : Finset (Fin D → ℤ) := Fintype.piFinset fun _ : Fin D => Finset.Ico (0 : ℤ) (B : ℤ)
      refine summable_of_ne_finset_zero (s := box) fun z hz => ?_
      have hnot : ¬(∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ)) := fun h =>
        hz (Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr (h j))
      simp [f, boxIndZ, hnot]
    have hdiff_le : ‖fourierSeriesZ f θ - fourierSeriesZ g θ‖ ≤ ε := by
      unfold fourierSeriesZ
      rw [← hsumm_f.tsum_sub hsumm_g]
      have hterm_norm : ∀ z : Fin D → ℤ,
          ‖f z * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ))) -
            g z * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))‖ =
          ‖g z - f z‖ := fun z => by
        rw [← sub_mul, norm_mul, hchr z, mul_one, norm_sub_rev]
      calc ‖∑' z : Fin D → ℤ,
              (f z * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ))) -
               g z * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ))))‖
          ≤ ∑' z : Fin D → ℤ, ‖g z - f z‖ := by
            refine (norm_tsum_le_tsum_norm (by simpa only [hterm_norm] using herr_sum)).trans_eq ?_
            simp_rw [hterm_norm]
        _ ≤ ε := herr
    have htri1 : ‖fourierSeriesZ f θ‖ ≤ ‖fourierSeriesZ g θ‖ + ‖fourierSeriesZ f θ - fourierSeriesZ g θ‖ := by
      calc ‖fourierSeriesZ f θ‖
          = ‖fourierSeriesZ g θ + (fourierSeriesZ f θ - fourierSeriesZ g θ)‖ := by ring_nf
        _ ≤ ‖fourierSeriesZ g θ‖ + ‖fourierSeriesZ f θ - fourierSeriesZ g θ‖ := norm_add_le _ _
    have htri2 : ‖fourierSeriesZ g θ‖ ≤ ∑ k : ι, ‖w k‖ * ‖fourierSeriesZ (G k) θ‖ := by
      rw [hfg]
      exact (norm_sum_le _ _).trans (by simp_rw [norm_mul]; exact le_rfl)
    linarith
  have hint_f : IntegrableOn (fun θ => ‖fourierSeriesZ f θ‖) (torusCube D) volume := by
    have hcont : ContinuousOn (fun θ : Fin D → ℝ => ‖fourierSeriesZ f θ‖) (torusCube D) := by
      let box : Finset (Fin D → ℤ) := Fintype.piFinset fun _ : Fin D => Finset.Ico (0 : ℤ) (B : ℤ)
      have heq : Set.EqOn (fun θ => ‖fourierSeriesZ f θ‖)
          (fun θ => ‖∑ z ∈ box, f z *
            Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))‖)
          (torusCube D) := by
        intro θ _
        dsimp only; congr 1; unfold fourierSeriesZ
        rw [tsum_eq_sum (s := box)]
        intro z hz
        have hnot : ¬(∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ)) := fun h =>
          hz (Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr (h j))
        simp [f, boxIndZ, hnot]
      exact (Continuous.continuousOn (by fun_prop)).congr heq
    have hbd : ∀ᵐ θ ∂(volume.restrict (torusCube D)),
        ‖‖fourierSeriesZ f θ‖‖ ≤ (B : ℝ) ^ D := by
      refine ae_restrict_of_forall_mem (measurableSet_torusCube D) fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      let box : Finset (Fin D → ℤ) := Fintype.piFinset fun _ : Fin D => Finset.Ico (0 : ℤ) (B : ℤ)
      have hfin : fourierSeriesZ f θ = ∑ z ∈ box,
          f z * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ))) := by
        unfold fourierSeriesZ
        rw [tsum_eq_sum (s := box)]
        intro z hz
        have hnot : ¬(∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ)) := fun h =>
          hz (Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr (h j))
        simp [f, boxIndZ, hnot]
      rw [hfin]
      calc ‖∑ z ∈ box, f z *
              Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))‖
          ≤ ∑ z ∈ box, ‖f z *
              Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _z ∈ box, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z hz => ?_
            rw [norm_mul]
            have hmem : ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) := fun j =>
              Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz j)
            have hc : ‖Complex.exp (-(2 * Real.pi * Complex.I *
                ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))‖ = 1 := by
              rw [show -(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)) =
                ((-(2 * Real.pi * ∑ j : Fin D, (z j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I by
                  push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            simp [f, boxIndZ, hmem, hc]
        _ = (B : ℝ) ^ D := by simp [box, Fintype.card_piFinset]
    exact (integrableOn_const (hs := by rw [volume_torusCube]; simp)).mono'
      (hcont.aestronglyMeasurable (measurableSet_torusCube D)) hbd
  have hint_G : ∀ k : ι, IntegrableOn (fun θ => ‖fourierSeriesZ (G k) θ‖) (torusCube D) volume := by
    intro k
    have hbd_val : ∀ θ : Fin D → ℝ, ‖fourierSeriesZ (G k) θ‖ ≤ ∑' z : Fin D → ℤ, ‖G k z‖ := by
      intro θ
      have hc : ∀ z : Fin D → ℤ,
          ‖Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))‖ = 1 := by
        intro z
        rw [show -(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)) =
          ((-(2 * Real.pi * ∑ j : Fin D, (z j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hs : Summable (fun z : Fin D → ℤ =>
          ‖G k z * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ)))‖) := by
        simpa only [norm_mul, hc, mul_one] using hsumG k
      exact (norm_tsum_le_tsum_norm hs).trans_eq (by simp_rw [norm_mul, hc, mul_one])
    have hmeas : AEStronglyMeasurable (fun θ => ‖fourierSeriesZ (G k) θ‖)
        (volume.restrict (torusCube D)) := by
      have : AEStronglyMeasurable (fun θ : Fin D → ℝ => ∑' z : Fin D → ℤ,
          G k z * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ))))
          (volume.restrict (torusCube D)) :=
        AEStronglyMeasurable.tsum fun z => (by fun_prop : Continuous fun θ : Fin D → ℝ =>
          G k z * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ))))
          |>.aestronglyMeasurable
      exact this.norm
    exact (integrableOn_const (C := ∑' z : Fin D → ℤ, ‖G k z‖) (hs := by rw [volume_torusCube]; simp)).mono' hmeas
      (ae_of_all _ fun θ => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hbd_val θ)
  have hint_rhs : IntegrableOn
      (fun θ => (∑ k : ι, ‖w k‖ * ‖fourierSeriesZ (G k) θ‖) + ε) (torusCube D) volume :=
    (integrableOn_finset_sum Finset.univ fun k _ => (hint_G k).const_mul ‖w k‖).add
      (integrableOn_const (C := ε) (hs := by rw [volume_torusCube]; simp))
  have hint_le := MeasureTheory.integral_mono hint_f hint_rhs hpoint
  rw [fourierSeriesZ_boxIndZ_L1 D B] at hint_le
  have hrhs_eval : ∫ θ in torusCube D,
      ((∑ k : ι, ‖w k‖ * ‖fourierSeriesZ (G k) θ‖) + ε) =
      (∑ k : ι, ‖w k‖ * ∫ θ in torusCube D, ‖fourierSeriesZ (G k) θ‖) + ε := by
    rw [MeasureTheory.integral_add
      (integrableOn_finset_sum Finset.univ fun k _ => (hint_G k).const_mul ‖w k‖)
      (integrableOn_const (C := ε) (hs := by rw [volume_torusCube]; simp))]
    rw [integral_finset_sum_on Finset.univ fun k _ => (hint_G k).const_mul ‖w k‖]
    simp_rw [MeasureTheory.integral_const_mul]
    rw [MeasureTheory.setIntegral_const, Measure.real, volume_torusCube]
    simp
  rw [hrhs_eval] at hint_le
  have hsum_le : ∑ k : ι, ‖w k‖ * ∫ θ in torusCube D, ‖fourierSeriesZ (G k) θ‖ ≤ ∑ k : ι, ‖w k‖ :=
    Finset.sum_le_sum fun k _ => by
      simpa using mul_le_mul_of_nonneg_left (hL1G k) (norm_nonneg (w k))
  linarith

/-- A `D`-dimensional diagonal-covariance real-center/frequency Gaussian atom on `ℤ^D`. -/
noncomputable def diagGaussAtom {D : ℕ} (y c ξ : Fin D → ℝ) (z : Fin D → ℤ) : ℂ :=
  ∏ j : Fin D, Complex.exp (-(Real.pi : ℂ) * (y j : ℂ) * ((z j : ℂ) - (c j : ℂ)) ^ 2 +
    2 * Real.pi * Complex.I * ((z j : ℂ) - (c j : ℂ)) * (ξ j : ℂ))

/-- Absolute summability of a 1D Gaussian over `ℤ`. -/
private lemma summable_norm_gauss1D {y : ℝ} (hy : 0 < y) (c ξ : ℝ) :
    Summable (fun n : ℤ => ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
      2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * (ξ : ℂ))‖) := by
  have hnorm : ∀ n : ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) - (c : ℂ)) ^ 2 +
        2 * Real.pi * Complex.I * ((n : ℂ) - (c : ℂ)) * (ξ : ℂ))‖ =
      Real.exp (-Real.pi * y * ((n : ℝ) - c) ^ 2) := fun n => by
    rw [Complex.norm_exp]; congr 1
    simp [sq, Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im]
  simp_rw [hnorm]
  have hpos_int : Summable (fun n : ℕ => Real.exp (-Real.pi * y * ((((n : ℤ) + 1 : ℤ) : ℝ) - c) ^ 2)) := by
    have hr : Real.exp (-(Real.pi * y / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [div_pos (mul_pos Real.pi_pos hy) (by norm_num : (0 : ℝ) < 2)])
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
        (Real.exp (Real.pi * y * c ^ 2)))
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 / 2 - c ^ 2 ≤ ((((n : ℤ) + 1 : ℤ) : ℝ) - c) ^ 2 := by
      nlinarith [sq_nonneg ((((n : ℤ) + 1 : ℤ) : ℝ) - 2 * c)]
    have hle : (n : ℝ) ≤ (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        simpa [sq] using (Nat.cast_le (α := ℝ).mpr (Nat.le_mul_self n))
      push_cast; linarith
    nlinarith [mul_pos Real.pi_pos hy]
  have hneg_int : Summable (fun n : ℕ => Real.exp (-Real.pi * y * (((-((n : ℤ) + 1) : ℤ) : ℝ) - c) ^ 2)) := by
    have hr : Real.exp (-(Real.pi * y / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [div_pos (mul_pos Real.pi_pos hy) (by norm_num : (0 : ℝ) < 2)])
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
        (Real.exp (Real.pi * y * c ^ 2)))
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 / 2 - (-c) ^ 2 ≤ ((((n : ℤ) + 1 : ℤ) : ℝ) - (-c)) ^ 2 := by
      nlinarith [sq_nonneg ((((n : ℤ) + 1 : ℤ) : ℝ) - 2 * (-c))]
    have hle : (n : ℝ) ≤ (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        simpa [sq] using (Nat.cast_le (α := ℝ).mpr (Nat.le_mul_self n))
      push_cast; linarith
    have heq : (((-((n : ℤ) + 1) : ℤ) : ℝ) - c) ^ 2 = ((((n : ℤ) + 1 : ℤ) : ℝ) - (-c)) ^ 2 := by
      push_cast; ring
    rw [heq]; nlinarith [mul_pos Real.pi_pos hy]
  exact summable_int_of_tails hpos_int hneg_int

/-- **Unconditional `W ≥ A_B^D - ε` barrier for diagonal real-center/frequency Gaussians:**
    Uses Jacobi theta / Poisson summation from Mathlib directly with zero external hypotheses. -/
theorem weight_ge_dirichletL1_pow_sub_eps_gaussian_diag {ι : Type*} [Fintype ι]
    {D B : ℕ} {ε : ℝ} (w : ι → ℂ) (y c ξ : ι → Fin D → ℝ)
    (hy : ∀ k j, 0 < y k j)
    (herr_sum : Summable (fun z : Fin D → ℤ =>
      ‖(∑ k : ι, w k * diagGaussAtom (y k) (c k) (ξ k) z) - boxIndZ D B z‖))
    (herr : ∑' z : Fin D → ℤ,
      ‖(∑ k : ι, w k * diagGaussAtom (y k) (c k) (ξ k) z) - boxIndZ D B z‖ ≤ ε) :
    (dirichletL1 B) ^ D - ε ≤ ∑ k : ι, ‖w k‖ := by
  have hprod_norm_summ : ∀ {n : ℕ} (f : Fin n → ℤ → ℝ),
      (∀ j m, 0 ≤ f j m) → (∀ j, Summable (f j)) →
      Summable (fun z : Fin n → ℤ => ∏ j : Fin n, f j (z j)) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact (hasSum_fintype _).summable
    | succ n ih =>
      intro f hfnn hfs
      have htail := ih (fun j => f j.succ) (fun j => hfnn j.succ) (fun j => hfs j.succ)
      have hprod_nn : ∀ p : ℤ × (Fin n → ℤ), 0 ≤ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) :=
        fun p => mul_nonneg (hfnn 0 p.1) (Finset.prod_nonneg fun j _ => hfnn j.succ _)
      have hprod : Summable (fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) :=
        (summable_prod_of_nonneg hprod_nn).2
          ⟨fun m => htail.mul_left (f 0 m),
           ((hfs 0).mul_right (∑' z' : Fin n → ℤ, ∏ j : Fin n, f j.succ (z' j))).congr fun m =>
             (tsum_mul_left).symm⟩
      let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
      have hcongr : (fun p : ℤ × (Fin n → ℤ) => ∏ j : Fin (n + 1), f j (e p j)) =
          (fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) := by
        funext ⟨z₀, z'⟩; simp [e, Fin.prod_univ_succ]
      exact e.summable_iff.mp (hprod.congr fun ⟨z₀, z'⟩ => by simp [e, Fin.prod_univ_succ])
  refine weight_ge_dirichletL1_pow_sub_eps_of_atom_L1_le_one w
    (fun k => diagGaussAtom (y k) (c k) (ξ k)) ?_ ?_ herr_sum herr
  · intro k
    refine (hprod_norm_summ (fun j n =>
      ‖Complex.exp (-(Real.pi : ℂ) * (y k j : ℂ) * ((n : ℂ) - (c k j : ℂ)) ^ 2 +
        2 * Real.pi * Complex.I * ((n : ℂ) - (c k j : ℂ)) * (ξ k j : ℂ))‖)
      (fun _ _ => norm_nonneg _) (fun j => summable_norm_gauss1D (hy k j) (c k j) (ξ k j))).congr ?_
    intro z
    simp [diagGaussAtom]
  · intro k
    have htsum_prod : ∀ {n : ℕ} (g : Fin n → ℤ → ℂ),
        (∀ j, Summable (fun m => ‖g j m‖)) →
        ∑' z : Fin n → ℤ, ∏ j : Fin n, g j (z j) = ∏ j : Fin n, ∑' m : ℤ, g j m := by
      intro n
      induction n with
      | zero =>
        intro g _
        rw [tsum_eq_single Fin.elim0 (fun z hz => (hz (Subsingleton.elim z _)).elim)]
        simp
      | succ n ih =>
        intro g hgs
        let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
          Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
        rw [← e.tsum_eq]
        have hstep : ∑' p : ℤ × (Fin n → ℤ), ∏ j : Fin (n + 1), g j (e p j) =
            ∑' p : ℤ × (Fin n → ℤ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) := by
          congr 1; funext ⟨z₀, z'⟩; simp [e, Fin.prod_univ_succ]
        rw [hstep]
        have htail_norm : Summable (fun z' : Fin n → ℤ => ‖∏ j : Fin n, g j.succ (z' j)‖) :=
          (hprod_norm_summ (fun j m => ‖g j.succ m‖) (fun _ _ => norm_nonneg _)
            (fun j => hgs j.succ)).congr fun z' => by simp [Complex.norm_prod]
        rw [← tsum_mul_tsum_of_summable_norm (hgs 0) htail_norm,
          ih (fun j => g j.succ) (fun j => hgs j.succ), Fin.prod_univ_succ]
    have hfac : ∀ θ : Fin D → ℝ,
        ‖fourierSeriesZ (diagGaussAtom (y k) (c k) (ξ k)) θ‖ =
        ∏ j : Fin D, ‖∑' m : ℤ,
          Complex.exp (-(Real.pi : ℂ) * (y k j : ℂ) * ((m : ℂ) - (c k j : ℂ)) ^ 2 +
            2 * Real.pi * Complex.I * ((m : ℂ) - (c k j : ℂ)) * ((ξ k j : ℂ) - (θ j : ℂ)))‖ := by
      intro θ
      unfold fourierSeriesZ diagGaussAtom
      have hterm : ∀ z : Fin D → ℤ,
          (∏ j : Fin D, Complex.exp (-(Real.pi : ℂ) * (y k j : ℂ) * ((z j : ℂ) - (c k j : ℂ)) ^ 2 +
            2 * Real.pi * Complex.I * ((z j : ℂ) - (c k j : ℂ)) * (ξ k j : ℂ))) *
            Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (z j : ℂ) * (θ j : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin D, (c k j : ℂ) * (θ j : ℂ))) *
          ∏ j : Fin D, Complex.exp (-(Real.pi : ℂ) * (y k j : ℂ) * ((z j : ℂ) - (c k j : ℂ)) ^ 2 +
            2 * Real.pi * Complex.I * ((z j : ℂ) - (c k j : ℂ)) * ((ξ k j : ℂ) - (θ j : ℂ))) := by
        intro z
        rw [← Complex.exp_sum, ← Complex.exp_add]
        simp_rw [← Complex.exp_sum, ← Complex.exp_add]
        congr 1
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm, tsum_mul_left, norm_mul]
      have hunit : ‖Complex.exp (-(2 * Real.pi * Complex.I *
          ∑ j : Fin D, (c k j : ℂ) * (θ j : ℂ)))‖ = 1 := by
        rw [show -(2 * Real.pi * Complex.I * ∑ j : Fin D, (c k j : ℂ) * (θ j : ℂ)) =
          ((-(2 * Real.pi * ∑ j : Fin D, c k j * θ j) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hunit, one_mul]
      have ht := htsum_prod (n := D) (fun j m =>
        Complex.exp (-(Real.pi : ℂ) * (y k j : ℂ) * ((m : ℂ) - (c k j : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((m : ℂ) - (c k j : ℂ)) * ((ξ k j : ℂ) - (θ j : ℂ))))
        (fun j => by
          refine (summable_norm_gauss1D (hy k j) (c k j) (ξ k j - θ j)).congr fun m => ?_
          push_cast; rfl)
      rw [ht, Complex.norm_prod]
    simp_rw [hfac]
    have hres : (volume : Measure (Fin D → ℝ)).restrict (torusCube D) =
        Measure.pi fun _ : Fin D => (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
      unfold torusCube
      exact (Measure.restrict_pi_pi (fun _ : Fin D => (volume : Measure ℝ))
        (fun _ : Fin D => Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)))
    rw [hres]
    have hfub := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin D => (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)))
      (f := fun j (t : ℝ) => ‖∑' m : ℤ,
        Complex.exp (-(Real.pi : ℂ) * (y k j : ℂ) * ((m : ℂ) - (c k j : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((m : ℂ) - (c k j : ℂ)) * ((ξ k j : ℂ) - (t : ℂ)))‖)
    rw [hfub]
    calc ∏ j : Fin D, ∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
            ‖∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (y k j : ℂ) * ((m : ℂ) - (c k j : ℂ)) ^ 2 +
              2 * Real.pi * Complex.I * ((m : ℂ) - (c k j : ℂ)) * ((ξ k j : ℂ) - (t : ℂ)))‖
        ≤ ∏ _j : Fin D, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
            (fun j _ => gaussian_1D_periodized_L1_le_one (hy k j) (c k j) (ξ k j))
      _ = 1 := by simp

/-! ## 3. Refutation of Lower-Truncated Sign Integral Approximation -/

/-- The error function `erf(x) = (2 / √π) ∫_0^x exp(-t²) dt`. -/
noncomputable def erf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

/-- The complementary error function `erfc(x) = 1 - erf(x)`. -/
noncomputable def erfc (x : ℝ) : ℝ := 1 - erf x

/-- Real sign function with `sgn(0) = 0`. -/
noncomputable def sgnR (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Lower-and-upper-truncated sign kernel `S_{v₀,v₁}(x) = sgn(x) (erf(v₁ |x|) - erf(v₀ |x|))`. -/
noncomputable def S_trunc (v₀ v₁ x : ℝ) : ℝ :=
  sgnR x * (erf (v₁ * |x|) - erf (v₀ * |x|))

/-- Lower-truncated sign kernel (`v₁ = ∞`): `S_{v₀,∞}(x) = sgn(x) erfc(v₀ |x|)`. -/
noncomputable def S_trunc_inf (v₀ x : ℝ) : ℝ :=
  sgnR x * erfc (v₀ * |x|)

/-- 1D indicator approximation from `S_trunc`. -/
noncomputable def A_trunc (B : ℕ) (v₀ v₁ : ℝ) (z : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (S_trunc v₀ v₁ ((z : ℝ) + 1 / 2) - S_trunc v₀ v₁ ((z : ℝ) - (B : ℝ) + 1 / 2))

/-- 1D indicator approximation from `S_trunc_inf`. -/
noncomputable def A_trunc_inf (B : ℕ) (v₀ : ℝ) (z : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (S_trunc_inf v₀ ((z : ℝ) + 1 / 2) - S_trunc_inf v₀ ((z : ℝ) - (B : ℝ) + 1 / 2))

/-- Polynomial weight `(1 + |z| / B)⁴`. -/
noncomputable def polyWeight (B : ℕ) (z : ℤ) : ℝ :=
  (1 + |(z : ℝ)| / (B : ℝ)) ^ 4

/-- Indicator of `[0, B) ∩ ℤ`. -/
def intBoxInd (B : ℕ) (z : ℤ) : ℝ :=
  if (0 : ℤ) ≤ z ∧ z < (B : ℤ) then 1 else 0

/-- Constant `c₀ = 1 / (e √π)`. -/
noncomputable def c0_const : ℝ := 1 / (Real.exp 1 * Real.sqrt Real.pi)

/-- Constant `c₁ = 0.02 = 1 / 50`. -/
noncomputable def c1_const : ℝ := 1 / 50

/-- Combined constant `C = c₀^{4/5} c₁^{1/5}`. -/
noncomputable def C_const : ℝ := c0_const ^ (4 / 5 : ℝ) * c1_const ^ (1 / 5 : ℝ)

/-- Weighted balance inequality: `max {c₀ B² v₀, c₁ / (B³ v₀⁴)} ≥ C B`. -/
theorem max_c0_c1_ge_C_mul_B {B : ℕ} (hB : 2 ≤ B) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    C_const * (B : ℝ) ≤ max (c0_const * (B : ℝ) ^ 2 * v₀) (c1_const / ((B : ℝ) ^ 3 * v₀ ^ 4)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  set x : ℝ := c0_const * (B : ℝ) ^ 2 * v₀
  set y : ℝ := c1_const / ((B : ℝ) ^ 3 * v₀ ^ 4)
  set m : ℝ := max x y
  have hxpos : 0 < x := by dsimp [x, c0_const]; positivity
  have hypos : 0 < y := by dsimp [y, c1_const]; positivity
  have hmpos : 0 < m := lt_of_lt_of_le hxpos (le_max_left x y)
  have hprod : x ^ (4 / 5 : ℝ) * y ^ (1 / 5 : ℝ) = C_const * (B : ℝ) := by
    have hpow5 : (x ^ (4 / 5 : ℝ) * y ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = (C_const * (B : ℝ)) ^ (5 : ℕ) := by
      have hx5 : (x ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = x ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have hy5 : (y ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hypos.le]; norm_num
      have hc5 : C_const ^ (5 : ℕ) = c0_const ^ (4 : ℕ) * c1_const := by
        dsimp [C_const]
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by dsimp [c0_const]; positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by dsimp [c1_const]; positivity)]
        norm_num
      conv_lhs => rw [mul_pow, hx5, hy5]
      conv_rhs => rw [mul_pow, hc5]
      dsimp only [x, y]
      field_simp [ne_of_gt hBpos, ne_of_gt hv₀]
    have hnn1 : 0 ≤ x ^ (4 / 5 : ℝ) * y ^ (1 / 5 : ℝ) := by positivity
    have hnn2 : 0 ≤ C_const * (B : ℝ) := by dsimp [C_const, c0_const, c1_const]; positivity
    exact (pow_left_inj₀ hnn1 hnn2 (by norm_num : 5 ≠ 0)).mp hpow5
  rw [← hprod]
  calc x ^ (4 / 5 : ℝ) * y ^ (1 / 5 : ℝ)
      ≤ m ^ (4 / 5 : ℝ) * m ^ (1 / 5 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hxpos.le (le_max_left x y) (by norm_num))
          (Real.rpow_le_rpow hypos.le (le_max_right x y) (by norm_num))
          (by positivity) (by positivity)
    _ = m ^ ((4 / 5 : ℝ) + (1 / 5 : ℝ)) := (Real.rpow_add hmpos _ _).symm
    _ = m := by norm_num

/-- Strict numerical threshold `2 C > 1/4` (since `e⁴ π² < 655.36`). -/
theorem two_mul_C_const_gt_quarter : (1 / 4 : ℝ) < 2 * C_const := by
  have hCpos : 0 < C_const := by dsimp [C_const, c0_const, c1_const]; positivity
  suffices h5 : ((1 / 4 : ℝ)) ^ (5 : ℕ) < (2 * C_const) ^ (5 : ℕ) by
    by_contra h
    push_neg at h
    exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) h 5)) h5
  have hc5 : C_const ^ (5 : ℕ) = c0_const ^ (4 : ℕ) * c1_const := by
    dsimp [C_const]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by dsimp [c0_const]; positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by dsimp [c1_const]; positivity)]
    norm_num
  rw [mul_pow, hc5]
  dsimp [c0_const, c1_const]
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have he4 : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
  have hsqrt4 : (Real.sqrt Real.pi) ^ 4 = Real.pi ^ 2 := by
    calc (Real.sqrt Real.pi) ^ 4 = ((Real.sqrt Real.pi) ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_lt Real.pi_pos.le (by norm_num)
  have hdenom : (Real.exp 1) ^ 4 * Real.pi ^ 2 < 655.36 := by nlinarith [Real.exp_pos 1, Real.pi_pos]
  rw [show (1 / (Real.exp 1 * Real.sqrt Real.pi)) ^ 4 = 1 / ((Real.exp 1) ^ 4 * Real.pi ^ 2) by
    rw [one_div, inv_pow, mul_pow, hsqrt4, one_div]]
  have hdpos : 0 < (Real.exp 1) ^ 4 * Real.pi ^ 2 := by positivity
  rw [show (2 : ℝ) ^ 5 * (1 / (Real.exp 1 ^ 4 * Real.pi ^ 2) * (1 / 50 : ℝ)) =
      32 / (50 * (Real.exp 1 ^ 4 * Real.pi ^ 2)) by ring]
  rw [lt_div_iff₀ (by positivity)]
  norm_num at *
  linarith

/-! ### Elementary `erf` / `erfc` and Gaussian Tail Lemmas -/

private lemma erf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erf x := by
  unfold erf
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hx fun _ _ => (Real.exp_pos _).le

private lemma erf_strictMono : StrictMono erf := by
  intro a b hab
  unfold erf
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have h1 : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume 0 a :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume a b :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hpos : 0 < ∫ t in a..b, Real.exp (-t ^ 2) :=
    intervalIntegral.integral_pos hab (by fun_prop) (fun _ _ => (Real.exp_pos _).le)
      ⟨a, Set.left_mem_Icc.mpr hab.le, Real.exp_pos _⟩
  linarith

private lemma erf_le_one {x : ℝ} (hx : 0 ≤ x) : erf x ≤ 1 := by
  unfold erf
  have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℝ) (b := 1) one_pos
  simp only [Real.norm_eq_abs, sq_abs, neg_one_mul, div_one, Module.finrank_self,
    Nat.cast_one, ← Real.sqrt_eq_rpow] at hgauss
  have hhalf : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    have heven : ∫ t in Set.Iic (0 : ℝ), Real.exp (-t ^ 2) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
      have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ => Real.exp (-t ^ 2))
      simpa [neg_zero, neg_sq] using hneg.symm
    have hsplit : ∫ t : ℝ, Real.exp (-t ^ 2) =
        (∫ t in Set.Iic (0 : ℝ), Real.exp (-t ^ 2)) +
          (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2)) := by
      have hi : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
        simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hi.integrableOn hi.integrableOn]
      rw [Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
    linarith
  have hle : ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
    have hi : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
      simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
    rw [intervalIntegral.integral_of_le hx]
    exact MeasureTheory.setIntegral_mono_set hi.integrableOn
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (ae_of_all _ fun _ ht => ht.1)
  calc (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)
      ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (hle.trans_eq hhalf) (by positivity)
    _ = 1 := by field_simp [ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)]

private lemma erfc_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erfc x := by
  unfold erfc; linarith [erf_le_one hx]

private lemma erf_ge_linear {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 / (Real.exp 1 * Real.sqrt Real.pi)) * t ≤ erf t := by
  unfold erf
  have hlow : ∫ _s in (0 : ℝ)..t, Real.exp (-1) ≤ ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2) := by
    refine intervalIntegral.integral_mono_on ht0 (intervalIntegrable_const)
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-s ^ 2)).intervalIntegrable _ _) ?_
    intro s hs
    exact Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow
  calc (2 / (Real.exp 1 * Real.sqrt Real.pi)) * t
      = (2 / Real.sqrt Real.pi) * (t * Real.exp (-1)) := by
        rw [Real.exp_neg]; field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)]
    _ ≤ (2 / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

/-- Elementary bound `(1/2) erf(1/2) > 1/4` via `exp(-t²) ≥ 1 - t²`. -/
private lemma half_erf_half_gt_quarter : (1 / 4 : ℝ) < (1 / 2 : ℝ) * erf (1 / 2) := by
  have hlow : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t ^ 2) ≤
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-t ^ 2) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable _ _) ?_
    intro t _
    linarith [Real.add_one_le_exp (-t ^ 2)]
  have heval : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t ^ 2) = 11 / 24 := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s - s ^ 3 / 3) (1 - t ^ 2) t := fun t => by
      have hd := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)
      have heq_d : 1 - (3 : ℕ) * t ^ (3 - 1) / 3 = 1 - t ^ 2 := by push_cast; ring
      exact heq_d ▸ hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).intervalIntegrable _ _)]
    norm_num
  rw [heval] at hlow
  have h1 : (11 / 24 : ℝ) / Real.sqrt Real.pi ≤ (1 / 2 : ℝ) * erf (1 / 2) := by
    unfold erf
    have := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 1 / Real.sqrt Real.pi)
    calc (11 / 24 : ℝ) / Real.sqrt Real.pi
        = (1 / Real.sqrt Real.pi) * (11 / 24) := by ring
      _ ≤ (1 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-t ^ 2) := this
      _ = (1 / 2 : ℝ) * ((2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-t ^ 2)) := by
          ring
  have h2 : (1 / 4 : ℝ) < (11 / 24 : ℝ) / Real.sqrt Real.pi := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    have hpi : Real.pi < (11 / 6 : ℝ) ^ 2 := lt_trans Real.pi_lt_d2 (by norm_num)
    have hsq : Real.sqrt Real.pi < 11 / 6 :=
      (Real.sqrt_lt' (by norm_num)).mpr hpi
    linarith
  linarith

/-- Lower bound on the incomplete fourth Gaussian moment:
    `∫_2^∞ t⁴ exp(-t²) dt ≥ (11/2) exp(-4)`. -/
private lemma integral_t4_exp_Ici_two_ge :
    (11 / 2 : ℝ) * Real.exp (-4) ≤ ∫ t in Set.Ioi (2 : ℝ), t ^ 4 * Real.exp (-t ^ 2) := by
  let F : ℝ → ℝ := fun t => -((t ^ 3 / 2 + 3 * t / 4) * Real.exp (-t ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt F ((t ^ 4 - 3 / 4) * Real.exp (-t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 2 + 3 * s / 4) (3 * t ^ 2 / 2 + 3 / 4) t := by
      have hd := ((hasDerivAt_pow 3 t).div_const 2).add (((hasDerivAt_id t).const_mul 3).div_const 4)
      have heq_d : (3 : ℕ) * t ^ (3 - 1) / 2 + 3 * 1 / 4 = 3 * t ^ 2 / 2 + 3 / 4 := by push_cast; ring
      exact heq_d ▸ hd
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s ^ 2)) (Real.exp (-t ^ 2) * (-2 * t)) t := by
      have hp : HasDerivAt (fun s : ℝ => -s ^ 2) (-2 * t) t := by
        have hd := (hasDerivAt_pow 2 t).neg
        have heq_d : -((2 : ℕ) * t ^ (2 - 1)) = -2 * t := by push_cast; ring
        exact heq_d ▸ hd
      exact hp.exp
    have heq_d : -((3 * t ^ 2 / 2 + 3 / 4) * Real.exp (-t ^ 2) +
        (t ^ 3 / 2 + 3 * t / 4) * (Real.exp (-t ^ 2) * (-2 * t))) =
        (t ^ 4 - 3 / 4) * Real.exp (-t ^ 2) := by ring
    exact heq_d ▸ (h1.mul h2).neg
  have hlim : Tendsto F atTop (𝓝 0) := by
    dsimp only [F]
    have hbound : Tendsto (fun t : ℝ => t ^ 3 * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      have := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg one_pos 3).tendsto_zero_of_tendsto
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      rw [neg_one_mul]; norm_cast
    refine squeeze_zero_norm' ?_ (by simpa using hbound.const_mul 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have : t ^ 3 / 2 + 3 * t / 4 ≤ 2 * t ^ 3 := by
      have ht3 : t ≤ t ^ 3 := by nlinarith [sq_nonneg t]
      linarith
    have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-t ^ 2)).le
    linarith
  have hfin : ∀ R : ℝ, 2 ≤ R →
      (11 / 2 : ℝ) * Real.exp (-4) - (R ^ 3 / 2 + 3 * R / 4) * Real.exp (-R ^ 2) ≤
      ∫ t in (2 : ℝ)..R, t ^ 4 * Real.exp (-t ^ 2) := by
    intro R hR
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 2) (b := R)
      (fun t _ => hderiv t)
      ((by fun_prop : Continuous fun t : ℝ => (t ^ 4 - 3 / 4) * Real.exp (-t ^ 2)).intervalIntegrable 2 R)
    have hle : ∫ t in (2 : ℝ)..R, (t ^ 4 - 3 / 4) * Real.exp (-t ^ 2) ≤
        ∫ t in (2 : ℝ)..R, t ^ 4 * Real.exp (-t ^ 2) :=
      intervalIntegral.integral_mono_on hR
        ((by fun_prop : Continuous fun t : ℝ => (t ^ 4 - 3 / 4) * Real.exp (-t ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => t ^ 4 * Real.exp (-t ^ 2)).intervalIntegrable _ _)
        (fun t _ => mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    rw [heq] at hle
    dsimp [F] at hle
    linarith
  have hint_t4 : IntegrableOn (fun t : ℝ => t ^ 4 * Real.exp (-t ^ 2)) (Set.Ioi 2) volume := by
    have hbd : ∀ t : ℝ, 0 ≤ t → t ^ 4 * Real.exp (-t ^ 2) ≤ 16 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      intro t _
      have h1 : t ^ 2 / 4 ≤ Real.exp (t ^ 2 / 4) := by linarith [Real.add_one_le_exp (t ^ 2 / 4)]
      have h2 : (t ^ 2 / 4) ^ 2 ≤ Real.exp (t ^ 2 / 2) := by
        calc (t ^ 2 / 4) ^ 2 ≤ (Real.exp (t ^ 2 / 4)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = Real.exp (t ^ 2 / 2) := by rw [sq, ← Real.exp_add]; ring_nf
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-t ^ 2)).le
      rw [← Real.exp_add] at hmul
      have : t ^ 2 / 2 + -t ^ 2 = -(1 / 2 : ℝ) * t ^ 2 := by ring
      rw [this] at hmul; linarith
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 16).integrableOn.mono'
      ((by fun_prop : Continuous fun t : ℝ => t ^ 4 * Real.exp (-t ^ 2)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hbd t (by have : (2 : ℝ) < t := ht; linarith)
  have hlim_int : Tendsto (fun R : ℝ => ∫ t in (2 : ℝ)..R, t ^ 4 * Real.exp (-t ^ 2)) atTop
      (𝓝 (∫ t in Set.Ioi (2 : ℝ), t ^ 4 * Real.exp (-t ^ 2))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 2 hint_t4 tendsto_id
  have hlim_lhs : Tendsto (fun R : ℝ =>
      (11 / 2 : ℝ) * Real.exp (-4) - (R ^ 3 / 2 + 3 * R / 4) * Real.exp (-R ^ 2)) atTop
      (𝓝 ((11 / 2 : ℝ) * Real.exp (-4))) := by
    have : Tendsto (fun R : ℝ => (11 / 2 : ℝ) * Real.exp (-4) + F R) atTop
        (𝓝 ((11 / 2 : ℝ) * Real.exp (-4) + 0)) := tendsto_const_nhds.add hlim
    simpa [F, sub_eq_add_neg] using this
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_int (eventually_ge_atTop 2 |>.mono hfin)

/-- Upper bound on the incomplete fourth Gaussian moment for any `a ≥ 3`:
    `∫_a^∞ t⁴ exp(-t²) dt ≤ (127/8) exp(-9)`. -/
private lemma integral_t4_exp_Ioi_three_le {a : ℝ} (ha : 3 ≤ a) :
    ∫ t in Set.Ioi a, t ^ 4 * Real.exp (-t ^ 2) ≤ (127 / 8 : ℝ) * Real.exp (-9) := by
  let F : ℝ → ℝ := fun t => -((t ^ 3 / 2 + 3 * t / 4 + 1 / 8) * Real.exp (-t ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt F ((t ^ 4 + (t / 4 - 3 / 4)) * Real.exp (-t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 2 + 3 * s / 4 + 1 / 8)
        (3 * t ^ 2 / 2 + 3 / 4) t := by
      have hd := (((hasDerivAt_pow 3 t).div_const 2).add
        (((hasDerivAt_id t).const_mul 3).div_const 4)).add_const (1 / 8)
      have heq_d : (3 : ℕ) * t ^ (3 - 1) / 2 + 3 * 1 / 4 = 3 * t ^ 2 / 2 + 3 / 4 := by push_cast; ring
      exact heq_d ▸ hd
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s ^ 2)) (Real.exp (-t ^ 2) * (-2 * t)) t := by
      have hp : HasDerivAt (fun s : ℝ => -s ^ 2) (-2 * t) t := by
        have hd := (hasDerivAt_pow 2 t).neg
        have heq_d : -((2 : ℕ) * t ^ (2 - 1)) = -2 * t := by push_cast; ring
        exact heq_d ▸ hd
      exact hp.exp
    have heq_d : -((3 * t ^ 2 / 2 + 3 / 4) * Real.exp (-t ^ 2) +
        (t ^ 3 / 2 + 3 * t / 4 + 1 / 8) * (Real.exp (-t ^ 2) * (-2 * t))) =
        (t ^ 4 + (t / 4 - 3 / 4)) * Real.exp (-t ^ 2) := by ring
    exact heq_d ▸ (h1.mul h2).neg
  have hmono_int : ∫ t in Set.Ioi a, t ^ 4 * Real.exp (-t ^ 2) ≤
      ∫ t in Set.Ioi (3 : ℝ), t ^ 4 * Real.exp (-t ^ 2) := by
    have hint3 : IntegrableOn (fun t : ℝ => t ^ 4 * Real.exp (-t ^ 2)) (Set.Ioi 3) volume := by
      have hbd : ∀ t : ℝ, 0 ≤ t → t ^ 4 * Real.exp (-t ^ 2) ≤ 16 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        intro t _
        have h1 : t ^ 2 / 4 ≤ Real.exp (t ^ 2 / 4) := by linarith [Real.add_one_le_exp (t ^ 2 / 4)]
        have h2 : (t ^ 2 / 4) ^ 2 ≤ Real.exp (t ^ 2 / 2) := by
          calc (t ^ 2 / 4) ^ 2 ≤ (Real.exp (t ^ 2 / 4)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h1 2
            _ = Real.exp (t ^ 2 / 2) := by rw [sq, ← Real.exp_add]; ring_nf
        have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-t ^ 2)).le
        rw [← Real.exp_add] at hmul
        have : t ^ 2 / 2 + -t ^ 2 = -(1 / 2 : ℝ) * t ^ 2 := by ring
        rw [this] at hmul; linarith
      refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 16).integrableOn.mono'
        ((by fun_prop : Continuous fun t : ℝ => t ^ 4 * Real.exp (-t ^ 2)).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hbd t (by have : (3 : ℝ) < t := ht; linarith)
    exact MeasureTheory.setIntegral_mono_set hint3 (ae_of_all _ fun _ => by positivity)
      (ae_of_all _ fun _ ht => lt_of_le_of_lt ha ht)
  have hfin : ∀ R : ℝ, 3 ≤ R →
      ∫ t in (3 : ℝ)..R, t ^ 4 * Real.exp (-t ^ 2) ≤ (127 / 8 : ℝ) * Real.exp (-9) := by
    intro R hR
    have hle : ∫ t in (3 : ℝ)..R, t ^ 4 * Real.exp (-t ^ 2) ≤
        ∫ t in (3 : ℝ)..R, (t ^ 4 + (t / 4 - 3 / 4)) * Real.exp (-t ^ 2) :=
      intervalIntegral.integral_mono_on hR
        ((by fun_prop : Continuous fun t : ℝ => t ^ 4 * Real.exp (-t ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ =>
          (t ^ 4 + (t / 4 - 3 / 4)) * Real.exp (-t ^ 2)).intervalIntegrable _ _)
        (fun t ht => mul_le_mul_of_nonneg_right (by linarith [ht.1]) (Real.exp_pos _).le)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((by fun_prop : Continuous fun t : ℝ =>
        (t ^ 4 + (t / 4 - 3 / 4)) * Real.exp (-t ^ 2)).intervalIntegrable _ _)] at hle
    have hFpos : F R ≤ 0 := by
      dsimp [F]; exact neg_nonpos.mpr (by positivity)
    have hF3 : -F 3 = (127 / 8 : ℝ) * Real.exp (-9) := by
      dsimp [F]; norm_num
    linarith
  have hint3 : IntegrableOn (fun t : ℝ => t ^ 4 * Real.exp (-t ^ 2)) (Set.Ioi 3) volume := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 16).integrableOn.mono'
      ((by fun_prop : Continuous fun t : ℝ => t ^ 4 * Real.exp (-t ^ 2)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : t ^ 2 / 4 ≤ Real.exp (t ^ 2 / 4) := by linarith [Real.add_one_le_exp (t ^ 2 / 4)]
    have h2 : (t ^ 2 / 4) ^ 2 ≤ Real.exp (t ^ 2 / 2) := by
      calc (t ^ 2 / 4) ^ 2 ≤ (Real.exp (t ^ 2 / 4)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (t ^ 2 / 2) := by rw [sq, ← Real.exp_add]; ring_nf
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-t ^ 2)).le
    rw [← Real.exp_add] at hmul
    have : t ^ 2 / 2 + -t ^ 2 = -(1 / 2 : ℝ) * t ^ 2 := by ring
    rw [this] at hmul; linarith
  have hlim_int : Tendsto (fun R : ℝ => ∫ t in (3 : ℝ)..R, t ^ 4 * Real.exp (-t ^ 2)) atTop
      (𝓝 (∫ t in Set.Ioi (3 : ℝ), t ^ 4 * Real.exp (-t ^ 2))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 3 hint3 tendsto_id
  have h3_le : ∫ t in Set.Ioi (3 : ℝ), t ^ 4 * Real.exp (-t ^ 2) ≤ (127 / 8 : ℝ) * Real.exp (-9) :=
    le_of_tendsto hlim_int (eventually_ge_atTop 3 |>.mono hfin)
  exact hmono_int.trans h3_le

/-- Key numerical separation: `((11/2) e⁻⁴ / 2 - (127/8) e⁻⁹) / √π > 1/50`. -/
private lemma tail_constant_gt_c1 :
    c1_const < ((11 / 2 : ℝ) * Real.exp (-4) / 2 - (127 / 8 : ℝ) * Real.exp (-9)) / Real.sqrt Real.pi := by
  dsimp [c1_const]
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
  have hsqrt : Real.sqrt Real.pi < 2 := (Real.sqrt_lt' (by norm_num)).mpr (lt_trans Real.pi_lt_d2 (by norm_num))
  have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he5 : (32 : ℝ) < Real.exp 5 := by
    have : (2 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
  have he4 : Real.exp 4 < 55 := by
    have : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
  have hfac : (11 / 2 : ℝ) * Real.exp (-4) / 2 - (127 / 8 : ℝ) * Real.exp (-9) =
      Real.exp (-4) * (11 / 4 - (127 / 8) * Real.exp (-5)) := by
    have h9 : Real.exp (-4) * Real.exp (-5) = Real.exp (-9) := by
      rw [← Real.exp_add]; norm_num
    rw [mul_sub, show Real.exp (-4) * ((127 / 8 : ℝ) * Real.exp (-5)) =
      (127 / 8 : ℝ) * (Real.exp (-4) * Real.exp (-5)) by ring, h9]
    ring
  rw [hfac]
  have he_neg5 : Real.exp (-5) < 1 / 32 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he5
  have he_neg4 : (1 / 55 : ℝ) < Real.exp (-4) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 4) he4
  have hinner : (11 / 4 : ℝ) - (127 / 8) * (1 / 32) < 11 / 4 - (127 / 8) * Real.exp (-5) := by
    linarith
  have hprod : (1 / 55 : ℝ) * (11 / 4 - 127 / 256) <
      Real.exp (-4) * (11 / 4 - (127 / 8) * Real.exp (-5)) :=
    mul_lt_mul he_neg4 (by linarith) (by norm_num) (Real.exp_pos (-4)).le
  linarith

/-- Integral representation of `erf(v b) - erf(v a)`. -/
private lemma erf_sub_erf_eq_integral {v a b : ℝ} (hv : 0 < v) :
    (1 / 2 : ℝ) * (erf (v * b) - erf (v * a)) =
      (v / Real.sqrt Real.pi) * ∫ u in a..b, Real.exp (-(v * u) ^ 2) := by
  unfold erf
  have h1 : (∫ t in (0 : ℝ)..(v * b), Real.exp (-t ^ 2)) -
      (∫ t in (0 : ℝ)..(v * a), Real.exp (-t ^ 2)) =
      ∫ t in (v * a)..(v * b), Real.exp (-t ^ 2) := by
    have ha : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume 0 (v * a) :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable _ _
    have hab : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume (v * a) (v * b) :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable _ _
    have hadd := intervalIntegral.integral_add_adjacent_intervals ha hab
    linarith
  have hcomp := intervalIntegral.integral_comp_mul_left (fun t : ℝ => Real.exp (-t ^ 2))
    (ne_of_gt hv) (a := a) (b := b)
  simp only [smul_eq_mul] at hcomp
  have hr : ∫ t in (v * a)..(v * b), Real.exp (-t ^ 2) =
      v * ∫ u in a..b, Real.exp (-(v * u) ^ 2) := by
    have := congr_arg (v * ·) hcomp
    simpa [mul_inv_cancel_left₀ (ne_of_gt hv)] using this.symm
  rw [← mul_sub, h1, hr]; ring

/-- Lower bound on the far-tail weighted `L`-sum `∑_{z ≥ z₀} (1 + z/B)⁴ L(z)` for `B ≥ 2, B v₀ ≤ 1`. -/
private lemma L_tail_sum_ge {B : ℕ} (hB : 2 ≤ B) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hBv₀ : (B : ℝ) * v₀ ≤ 1) :
    let z₀ : ℤ := ⌈(2 : ℝ) / v₀⌉
    ((11 / 2 : ℝ) * Real.exp (-4) / (2 * Real.sqrt Real.pi)) / ((B : ℝ) ^ 3 * v₀ ^ 4) ≤
      ∑' k : ℕ, polyWeight B (z₀ + k) *
        ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
          erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) := by
  intro z₀
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  let f : ℝ → ℝ := fun u => u ^ 4 * Real.exp (-(v₀ * u) ^ 2)
  have hf_nn : ∀ u : ℝ, 0 ≤ f u := fun u => by positivity
  have hterm_ge : ∀ k : ℕ,
      (v₀ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
        (∑ j ∈ Finset.range (B - 1),
          ∫ u in (((z₀ + k : ℤ) : ℝ) - ((j + 1 : ℕ) : ℝ) - 1 / 2)..
                 (((z₀ + k : ℤ) : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 / 2), f u) ≤
      polyWeight B (z₀ + k) *
        ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
          erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) := by
    intro k
    rw [erf_sub_erf_eq_integral hv₀]
    set zk : ℝ := ((z₀ + k : ℤ) : ℝ)
    have hzk_pos : (2 : ℝ) / v₀ ≤ zk := by
      have hc : (2 : ℝ) / v₀ ≤ (z₀ : ℝ) := Int.le_ceil _
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast [zk]; linarith
    have hzk_nn : 0 ≤ zk := le_trans (by positivity) hzk_pos
    have hstep1 : ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), f u ≤
        ((B : ℝ) ^ 4 * polyWeight B (z₀ + k)) *
          ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), Real.exp (-(v₀ * u) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous f).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ =>
          ((B : ℝ) ^ 4 * polyWeight B (z₀ + k)) * Real.exp (-(v₀ * u) ^ 2)).intervalIntegrable _ _) ?_
      intro u hu
      dsimp only [f]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hu_nn : 0 ≤ u := by
        have h2 : (B : ℝ) ≤ (1 : ℝ) / v₀ := by
          rw [le_div_iff₀ hv₀]; exact hBv₀
        have h1pos : 0 ≤ (1 : ℝ) / v₀ := by positivity
        have hzk2 : 2 * ((1 : ℝ) / v₀) ≤ zk := by
          rwa [show 2 * ((1 : ℝ) / v₀) = (2 : ℝ) / v₀ by ring]
        linarith [hu.1, hzk2]
      have hu_le : u ≤ (B : ℝ) + zk := by
        have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
        linarith [hu.2]
      have hpw : (B : ℝ) ^ 4 * polyWeight B (z₀ + k) = ((B : ℝ) + zk) ^ 4 := by
        unfold polyWeight
        rw [abs_of_nonneg hzk_nn, show (B : ℝ) ^ 4 * (1 + zk / B) ^ 4 = (B * (1 + zk / B)) ^ 4 by ring]
        congr 1; field_simp [ne_of_gt hBpos]
      rw [hpw]
      exact pow_le_pow_left₀ hu_nn hu_le 4
    have hsplit : ∑ j ∈ Finset.range (B - 1),
        ∫ u in (zk - ((j + 1 : ℕ) : ℝ) - 1 / 2)..(zk - ((j + 1 : ℕ) : ℝ) + 1 / 2), f u ≤
        ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), f u := by
      have hsum_eq : ∑ j ∈ Finset.range (B - 1),
          ∫ u in (zk - ((j + 1 : ℕ) : ℝ) - 1 / 2)..(zk - ((j + 1 : ℕ) : ℝ) + 1 / 2), f u =
          ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk - 1 / 2), f u := by
        have hrev : ∀ j ∈ Finset.range (B - 1),
            ∫ u in (zk - ((j + 1 : ℕ) : ℝ) - 1 / 2)..(zk - ((j + 1 : ℕ) : ℝ) + 1 / 2), f u =
            ∫ u in (zk - (B : ℝ) + 1 / 2 + ((B - 1 - 1 - j : ℕ) : ℝ))..
                   (zk - (B : ℝ) + 1 / 2 + ((B - 1 - j : ℕ) : ℝ)), f u := by
          intro j hj
          have hjlt : j < B - 1 := Finset.mem_range.mp hj
          have hB1 : 1 ≤ B := by omega
          congr 1
          · have h1 : ((B - 1 - 1 - j : ℕ) : ℝ) = (B : ℝ) - 2 - (j : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hB1]
              push_cast; ring
            rw [h1]; push_cast; ring
          · have h2 : ((B - 1 - j : ℕ) : ℝ) = (B : ℝ) - 1 - (j : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub hB1]
              push_cast; ring
            rw [h2]; push_cast; ring
        rw [Finset.sum_congr rfl hrev]
        have hflip := Finset.sum_range_reflect (fun i : ℕ =>
          ∫ u in (zk - (B : ℝ) + 1 / 2 + (i : ℝ))..(zk - (B : ℝ) + 1 / 2 + ((i + 1 : ℕ) : ℝ)), f u) (B - 1)
        have heq_sum : ∑ j ∈ Finset.range (B - 1),
            ∫ u in (zk - (B : ℝ) + 1 / 2 + ((B - 1 - 1 - j : ℕ) : ℝ))..
                   (zk - (B : ℝ) + 1 / 2 + ((B - 1 - j : ℕ) : ℝ)), f u =
            ∑ j ∈ Finset.range (B - 1),
            ∫ u in (zk - (B : ℝ) + 1 / 2 + ((B - 1 - 1 - j : ℕ) : ℝ))..
                   (zk - (B : ℝ) + 1 / 2 + (((B - 1 - 1 - j) + 1 : ℕ) : ℝ)), f u := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have : B - 1 - 1 - j + 1 = B - 1 - j := by
            have := Finset.mem_range.mp hj; omega
          rw [this]
        rw [heq_sum, hflip]
        have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (f := f) (a := fun i : ℕ => zk - (B : ℝ) + 1 / 2 + (i : ℝ)) (n := B - 1)
          (fun _ _ => (by fun_prop : Continuous f).intervalIntegrable _ _)
        rw [hadj]
        congr 1
        · simp
        · have hB1 : 1 ≤ B := by omega
          rw [Nat.cast_sub hB1]; push_cast; ring
      rw [hsum_eq]
      have ha1 : IntervalIntegrable f volume (zk - (B : ℝ) + 1 / 2) (zk - 1 / 2) :=
        (by fun_prop : Continuous f).intervalIntegrable _ _
      have ha2 : IntervalIntegrable f volume (zk - 1 / 2) (zk + 1 / 2) :=
        (by fun_prop : Continuous f).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
      have hnn : 0 ≤ ∫ u in (zk - 1 / 2)..(zk + 1 / 2), f u :=
        intervalIntegral.integral_nonneg (by linarith) fun u _ => hf_nn u
      linarith
    have hmul := mul_le_mul_of_nonneg_left (hsplit.trans hstep1)
      (by positivity : 0 ≤ v₀ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi))
    refine hmul.trans_eq ?_
    field_simp [ne_of_gt hBpos, ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)]
  have hsum_f_int : ∀ j ∈ Finset.range (B - 1),
      ∫ u in Set.Ioi ((2 : ℝ) / v₀), f u ≤
      ∑' k : ℕ, ∫ u in ((z₀ : ℝ) + k - ((j + 1 : ℕ) : ℝ) - 1 / 2)..
                       ((z₀ : ℝ) + k - ((j + 1 : ℕ) : ℝ) + 1 / 2), f u := by
    intro j _
    set a : ℝ := (z₀ : ℝ) - ((j + 1 : ℕ) : ℝ) - 1 / 2
    have ha_le : a ≤ (2 : ℝ) / v₀ := by
      have hc : (z₀ : ℝ) < (2 : ℝ) / v₀ + 1 := Int.ceil_lt_add_one _
      have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      dsimp [a]; linarith
    have hint_f : IntegrableOn f (Set.Ioi a) volume := by
      have hbd : ∀ u : ℝ, 0 ≤ u → f u ≤ (16 / v₀ ^ 4) * Real.exp (-(v₀ ^ 2 / 2) * u ^ 2) := by
        intro u _
        dsimp [f]
        have h1 : (v₀ * u) ^ 2 / 4 ≤ Real.exp ((v₀ * u) ^ 2 / 4) := by
          linarith [Real.add_one_le_exp ((v₀ * u) ^ 2 / 4)]
        have h2 : ((v₀ * u) ^ 2 / 4) ^ 2 ≤ Real.exp ((v₀ * u) ^ 2 / 2) := by
          calc ((v₀ * u) ^ 2 / 4) ^ 2 ≤ (Real.exp ((v₀ * u) ^ 2 / 4)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h1 2
            _ = Real.exp ((v₀ * u) ^ 2 / 2) := by rw [sq, ← Real.exp_add]; ring_nf
        have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(v₀ * u) ^ 2)).le
        rw [← Real.exp_add] at hmul
        have : (v₀ * u) ^ 2 / 2 + -(v₀ * u) ^ 2 = -(v₀ ^ 2 / 2) * u ^ 2 := by ring
        rw [this] at hmul
        have hv4 : 0 < v₀ ^ 4 := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hv4]
        linarith
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < v₀ ^ 2 / 2)).const_mul (16 / v₀ ^ 4))
        |>.integrableOn.mono' ((by fun_prop : Continuous f).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn u)]
      by_cases h0 : 0 ≤ u
      · exact hbd u h0
      · have hpos : f u = (-u) ^ 4 * Real.exp (-(v₀ * (-u)) ^ 2) := by dsimp [f]; ring
        rw [hpos]
        have h := hbd (-u) (by linarith)
        dsimp only [f] at h
        simpa only [neg_sq] using h
    have hdisj : Pairwise fun k₁ k₂ : ℕ =>
        Disjoint (Set.Ioc (a + k₁) (a + (k₁ + 1 : ℕ))) (Set.Ioc (a + k₂) (a + (k₂ + 1 : ℕ))) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]; intro u h1 h2
      push_cast at h1 h2
      have : k₁ < k₂ + 1 ∧ k₂ < k₁ + 1 := by
        exact_mod_cast (⟨by linarith [h1.1, h2.2], by linarith [h2.1, h1.2]⟩ :
          (k₁ : ℝ) < (k₂ : ℝ) + 1 ∧ (k₂ : ℝ) < (k₁ : ℝ) + 1)
      omega
    have hunion : (⋃ k : ℕ, Set.Ioc (a + k) (a + (k + 1 : ℕ))) = Set.Ioi a := by
      ext u; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro ⟨k, h1, _⟩; linarith [Nat.cast_nonneg (α := ℝ) k]
      · intro hu
        have hcpos : 0 < ⌈u - a⌉₊ := Nat.ceil_pos.mpr (by linarith)
        refine ⟨⌈u - a⌉₊ - 1, ?_, ?_⟩
        · have hlt : ((⌈u - a⌉₊ - 1 : ℕ) : ℝ) < u - a :=
            Nat.lt_ceil.mp (Nat.sub_lt hcpos Nat.one_pos)
          linarith
        · have hle : u - a ≤ (⌈u - a⌉₊ : ℝ) := Nat.le_ceil (u - a)
          have heq : ⌈u - a⌉₊ - 1 + 1 = ⌈u - a⌉₊ := Nat.sub_add_cancel hcpos
          rw [heq]; linarith
    have hsub_le : ∫ u in Set.Ioi ((2 : ℝ) / v₀), f u ≤ ∫ u in Set.Ioi a, f u :=
      MeasureTheory.setIntegral_mono_set hint_f (ae_of_all _ hf_nn)
        (ae_of_all _ fun _ hu => lt_of_le_of_lt ha_le hu)
    have htsum_eq : ∫ u in Set.Ioi a, f u =
        ∑' k : ℕ, ∫ u in Set.Ioc (a + k) (a + (k + 1 : ℕ)), f u := by
      rw [← hunion]
      exact MeasureTheory.integral_iUnion (fun _ => measurableSet_Ioc) hdisj
        (hint_f.mono_set (by rw [hunion]))
    refine hsub_le.trans_eq (htsum_eq.trans ?_)
    congr 1; funext k
    have hlo : a + (k : ℝ) = (z₀ : ℝ) + k - ((j + 1 : ℕ) : ℝ) - 1 / 2 := by dsimp [a]; ring
    have hhi : a + ((k + 1 : ℕ) : ℝ) = (z₀ : ℝ) + k - ((j + 1 : ℕ) : ℝ) + 1 / 2 := by
      dsimp [a]; push_cast; ring
    rw [hlo, hhi]
    exact (intervalIntegral.integral_of_le (by linarith)).symm
  have hchange : ((11 / 2 : ℝ) * Real.exp (-4)) / v₀ ^ 5 ≤
      ∫ u in Set.Ioi ((2 : ℝ) / v₀), f u := by
    have hcv := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ => t ^ 4 * Real.exp (-t ^ 2)) ((2 : ℝ) / v₀) hv₀
    have hmul : v₀ * ((2 : ℝ) / v₀) = 2 := mul_div_cancel₀ 2 (ne_of_gt hv₀)
    rw [hmul] at hcv
    have hfeq : ∀ u : ℝ, (v₀ * u) ^ 4 * Real.exp (-(v₀ * u) ^ 2) = v₀ ^ 4 * f u := fun u => by
      dsimp [f]; ring
    simp_rw [hfeq, MeasureTheory.integral_const_mul, smul_eq_mul] at hcv
    have heq : ∫ u in Set.Ioi ((2 : ℝ) / v₀), f u =
        (1 / v₀ ^ 5) * ∫ t in Set.Ioi (2 : ℝ), t ^ 4 * Real.exp (-t ^ 2) := by
      have hne : v₀ ≠ 0 := ne_of_gt hv₀
      have := congr_arg ((v₀ ^ 4)⁻¹ * ·) hcv
      field_simp [hne] at this ⊢
      linarith
    rw [heq, div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left integral_t4_exp_Ici_two_ge (by positivity)
  have hL_summ : Summable (fun k : ℕ => polyWeight B (z₀ + k) *
      ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
        erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))))) := by
    have hint_g : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < v₀ ^ 2 / 2)).const_mul (16 / v₀ ^ 4))
        |>.integrableOn.mono' ((by fun_prop : Continuous f).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn u)]
      dsimp [f]
      have h1 : (v₀ * u) ^ 2 / 4 ≤ Real.exp ((v₀ * u) ^ 2 / 4) := by
        linarith [Real.add_one_le_exp ((v₀ * u) ^ 2 / 4)]
      have h2 : ((v₀ * u) ^ 2 / 4) ^ 2 ≤ Real.exp ((v₀ * u) ^ 2 / 2) := by
        calc ((v₀ * u) ^ 2 / 4) ^ 2 ≤ (Real.exp ((v₀ * u) ^ 2 / 4)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = Real.exp ((v₀ * u) ^ 2 / 2) := by rw [sq, ← Real.exp_add]; ring_nf
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(v₀ * u) ^ 2)).le
      rw [← Real.exp_add] at hmul
      have : (v₀ * u) ^ 2 / 2 + -(v₀ * u) ^ 2 = -(v₀ ^ 2 / 2) * u ^ 2 := by ring
      rw [this] at hmul
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < v₀ ^ 4)]; linarith
    refine summable_of_sum_range_le (c := (81 * v₀ / ((B : ℝ) ^ 3 * Real.sqrt Real.pi)) *
      ∫ u in Set.Ioi (0 : ℝ), f u) ?_ ?_
    · intro k
      refine mul_nonneg (by unfold polyWeight; positivity) ?_
      have hle : v₀ * (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2) ≤ v₀ * (((z₀ + k : ℤ) : ℝ) + 1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hv₀.le
      linarith [erf_strictMono.monotone hle]
    · intro N
      have hbound_k : ∀ k : ℕ,
          polyWeight B (z₀ + k) * ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
            erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) ≤
          (81 * v₀ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
            ∑ j ∈ Finset.range B,
              ∫ u in (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2 + j)..
                     (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2 + (j + 1 : ℕ)), f u := by
        intro k
        rw [erf_sub_erf_eq_integral hv₀]
        set zk : ℝ := ((z₀ + k : ℤ) : ℝ)
        have hzk_ge : (2 : ℝ) / v₀ ≤ zk := by
          push_cast [zk]; linarith [Int.le_ceil ((2 : ℝ) / v₀), Nat.cast_nonneg (α := ℝ) k]
        have hB_le : (B : ℝ) ≤ 1 / v₀ := by rw [le_div_iff₀ hv₀]; exact hBv₀
        have hu_int : polyWeight B (z₀ + k) *
            ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), Real.exp (-(v₀ * u) ^ 2) ≤
            (81 / (B : ℝ) ^ 4) * ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), f u := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by linarith)
            ((by fun_prop : Continuous fun u => polyWeight B (z₀ + k) * Real.exp (-(v₀ * u) ^ 2)).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun u => (81 / (B : ℝ) ^ 4) * f u).intervalIntegrable _ _) ?_
          intro u hu
          dsimp [f]
          have h1 : polyWeight B (z₀ + k) * Real.exp (-(v₀ * u) ^ 2) ≤
              (81 / (B : ℝ) ^ 4 * u ^ 4) * Real.exp (-(v₀ * u) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            unfold polyWeight
            rw [abs_of_nonneg (by linarith [hzk_ge, div_pos (by norm_num : (0 : ℝ) < 2) hv₀])]
            have hle_u : 1 + zk / (B : ℝ) ≤ 3 * u / (B : ℝ) := by
              rw [show 1 + zk / (B : ℝ) = ((B : ℝ) + zk) / (B : ℝ) by field_simp [ne_of_gt hBpos]]
              have hzk2 : 2 * (1 / v₀) ≤ zk := by rwa [show 2 * (1 / v₀) = (2 : ℝ) / v₀ by ring]
              exact div_le_div_of_nonneg_right (by linarith [hu.1, hzk2, hB_le]) hBpos.le
            calc (1 + zk / (B : ℝ)) ^ 4 ≤ (3 * u / (B : ℝ)) ^ 4 :=
                  pow_le_pow_left₀ (by positivity) hle_u 4
              _ = 81 / (B : ℝ) ^ 4 * u ^ 4 := by ring
          linarith
        have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
          (a := fun j : ℕ => zk - (B : ℝ) + 1 / 2 + (j : ℝ)) (n := B)
          (fun _ _ => (by fun_prop : Continuous f).intervalIntegrable _ _)
        simp only [Nat.cast_zero, add_zero] at hsplit
        have hhi : zk - (B : ℝ) + 1 / 2 + (B : ℝ) = zk + 1 / 2 := by ring
        rw [hhi] at hsplit
        rw [hsplit]
        have := mul_le_mul_of_nonneg_left hu_int (by positivity : 0 ≤ v₀ / Real.sqrt Real.pi)
        calc polyWeight B (z₀ + k) * ((v₀ / Real.sqrt Real.pi) *
                ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), Real.exp (-(v₀ * u) ^ 2))
            = (v₀ / Real.sqrt Real.pi) * (polyWeight B (z₀ + k) *
                ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), Real.exp (-(v₀ * u) ^ 2)) := by ring
          _ ≤ (v₀ / Real.sqrt Real.pi) * ((81 / (B : ℝ) ^ 4) *
                ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), f u) := this
          _ = (81 * v₀ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
                ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), f u := by ring
      calc ∑ k ∈ Finset.range N, polyWeight B (z₀ + k) * ((1 / 2 : ℝ) *
              (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) - erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))))
          ≤ (81 * v₀ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
              ∑ j ∈ Finset.range B, ∑ k ∈ Finset.range N,
                ∫ u in (((z₀ : ℝ) - (B : ℝ) + 1 / 2 + j) + k)..
                       (((z₀ : ℝ) - (B : ℝ) + 1 / 2 + j) + (k + 1 : ℕ)), f u := by
            refine (Finset.sum_le_sum fun k _ => hbound_k k).trans_eq ?_
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            push_cast; ring_nf
        _ ≤ (81 * v₀ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
              ∑ _j ∈ Finset.range B, ∫ u in Set.Ioi (0 : ℝ), f u := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
            set a : ℝ := (z₀ : ℝ) - (B : ℝ) + 1 / 2 + j
            have ha_nn : 0 ≤ a := by
              have h1 : 2 * (1 / v₀) ≤ (z₀ : ℝ) := by
                rw [show 2 * (1 / v₀) = (2 : ℝ) / v₀ by ring]; exact Int.le_ceil _
              have h2 : (B : ℝ) ≤ 1 / v₀ := by rw [le_div_iff₀ hv₀]; exact hBv₀
              dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j, div_nonneg zero_le_one hv₀.le]
            rw [intervalIntegral.sum_integral_adjacent_intervals
              (f := f) (a := fun k : ℕ => a + k) (n := N)
              (fun _ _ => (by fun_prop : Continuous f).intervalIntegrable _ _)]
            simp only [Nat.cast_zero, add_zero]
            rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]
            exact MeasureTheory.setIntegral_mono_set hint_g (ae_of_all _ hf_nn)
              (ae_of_all _ fun _ hu => lt_of_le_of_lt ha_nn hu.1)
        _ = (81 * v₀ / ((B : ℝ) ^ 3 * Real.sqrt Real.pi)) * ∫ u in Set.Ioi (0 : ℝ), f u := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [ne_of_gt hBpos]
  have hlow_summ : ∀ j ∈ Finset.range (B - 1),
      Summable (fun k : ℕ => ∫ u in (((z₀ + k : ℤ) : ℝ) - ((j + 1 : ℕ) : ℝ) - 1 / 2)..
                                    (((z₀ + k : ℤ) : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 / 2), f u) := by
    intro j _
    set a : ℝ := (z₀ : ℝ) - ((j + 1 : ℕ) : ℝ) - 1 / 2
    have hnn_int : ∀ k : ℕ, 0 ≤ ∫ u in (((z₀ + k : ℤ) : ℝ) - ((j + 1 : ℕ) : ℝ) - 1 / 2)..
        (((z₀ + k : ℤ) : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 / 2), f u :=
      fun _ => intervalIntegral.integral_nonneg (by linarith) fun _ _ => hf_nn _
    have hint_f : IntegrableOn f (Set.Ioi a) volume := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < v₀ ^ 2 / 2)).const_mul (16 / v₀ ^ 4))
        |>.integrableOn.mono' ((by fun_prop : Continuous f).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn u)]
      have h1 : (v₀ * u) ^ 2 / 4 ≤ Real.exp ((v₀ * u) ^ 2 / 4) := by
        linarith [Real.add_one_le_exp ((v₀ * u) ^ 2 / 4)]
      have h2 : ((v₀ * u) ^ 2 / 4) ^ 2 ≤ Real.exp ((v₀ * u) ^ 2 / 2) := by
        calc ((v₀ * u) ^ 2 / 4) ^ 2 ≤ (Real.exp ((v₀ * u) ^ 2 / 4)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = Real.exp ((v₀ * u) ^ 2 / 2) := by rw [sq, ← Real.exp_add]; ring_nf
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(v₀ * u) ^ 2)).le
      rw [← Real.exp_add] at hmul
      have : (v₀ * u) ^ 2 / 2 + -(v₀ * u) ^ 2 = -(v₀ ^ 2 / 2) * u ^ 2 := by ring
      rw [this] at hmul
      dsimp [f]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < v₀ ^ 4)]; linarith
    refine summable_of_sum_range_le (c := ∫ u in Set.Ioi a, f u) hnn_int fun N => ?_
    have heq_s : ∑ k ∈ Finset.range N,
        ∫ u in (((z₀ + k : ℤ) : ℝ) - ((j + 1 : ℕ) : ℝ) - 1 / 2)..
               (((z₀ + k : ℤ) : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 / 2), f u =
        ∑ k ∈ Finset.range N, ∫ u in (a + k)..(a + (k + 1 : ℕ)), f u :=
      Finset.sum_congr rfl fun k _ => by dsimp [a]; push_cast; ring_nf
    rw [heq_s, intervalIntegral.sum_integral_adjacent_intervals (f := f)
      (a := fun k : ℕ => a + k) (n := N)
      (fun _ _ => (by fun_prop : Continuous f).intervalIntegrable _ _)]
    simp only [Nat.cast_zero, add_zero]
    rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]
    exact MeasureTheory.setIntegral_mono_set hint_f (ae_of_all _ hf_nn)
      (ae_of_all _ fun _ hu => hu.1)
  have hBm1 : (B : ℝ) / 2 ≤ ((B - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ B)]
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    push_cast; linarith
  calc ((11 / 2 : ℝ) * Real.exp (-4) / (2 * Real.sqrt Real.pi)) / ((B : ℝ) ^ 3 * v₀ ^ 4)
      = (v₀ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
          (((B : ℝ) / 2) * (((11 / 2 : ℝ) * Real.exp (-4)) / v₀ ^ 5)) := by
        field_simp [ne_of_gt hBpos, ne_of_gt hv₀, ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)]
    _ ≤ (v₀ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
          (((B - 1 : ℕ) : ℝ) * ∫ u in Set.Ioi ((2 : ℝ) / v₀), f u) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hBm1 hchange (by positivity) (by positivity)) (by positivity)
    _ ≤ (v₀ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
          ∑ j ∈ Finset.range (B - 1),
            ∑' k : ℕ, ∫ u in ((z₀ : ℝ) + k - ((j + 1 : ℕ) : ℝ) - 1 / 2)..
                             ((z₀ : ℝ) + k - ((j + 1 : ℕ) : ℝ) + 1 / 2), f u := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ((B - 1 : ℕ) : ℝ) * ∫ u in Set.Ioi ((2 : ℝ) / v₀), f u
            = ∑ _j ∈ Finset.range (B - 1), ∫ u in Set.Ioi ((2 : ℝ) / v₀), f u := by simp
          _ ≤ _ := Finset.sum_le_sum hsum_f_int
    _ = ∑' k : ℕ, (v₀ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
          ∑ j ∈ Finset.range (B - 1),
            ∫ u in (((z₀ + k : ℤ) : ℝ) - ((j + 1 : ℕ) : ℝ) - 1 / 2)..
                   (((z₀ + k : ℤ) : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 / 2), f u := by
        rw [← Summable.tsum_finsetSum (by
          intro j hj; exact (hlow_summ j hj).congr fun k => by push_cast; ring_nf)]
        rw [← tsum_mul_left]
        congr 1; funext k; congr 1
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring_nf
    _ ≤ _ := Summable.tsum_le_tsum hterm_ge
        ((summable_sum fun j hj => hlow_summ j hj).mul_left _) hL_summ

/-- Summability and upper bound on the far-tail weighted `H`-sum
    `∑_{z ≥ z₀} (1 + z/B)⁴ H(z)` for `B v₀ ≤ 1, v₁ ≥ 3 v₀`. -/
private lemma H_tail_summable_and_le {B : ℕ} (hB : 2 ≤ B) {v₀ v₁ : ℝ} (hv₀ : 0 < v₀)
    (hBv₀ : (B : ℝ) * v₀ ≤ 1) (hv₁ : 3 * v₀ ≤ v₁) :
    let z₀ : ℤ := ⌈(2 : ℝ) / v₀⌉
    Summable (fun k : ℕ => polyWeight B (z₀ + k) *
        ((1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
          erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))))) ∧
    (∑' k : ℕ, polyWeight B (z₀ + k) *
        ((1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
          erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))))) ≤
      ((127 / 8 : ℝ) * Real.exp (-9) / Real.sqrt Real.pi) / ((B : ℝ) ^ 3 * v₀ ^ 4) := by
  intro z₀
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hv₁pos : 0 < v₁ := by linarith
  let f : ℝ → ℝ := fun u => u ^ 4 * Real.exp (-(v₁ * u) ^ 2)
  have hf_nn : ∀ u : ℝ, 0 ≤ f u := fun u => by positivity
  have hint_f : IntegrableOn f (Set.Ioi ((1 : ℝ) / v₀)) volume := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < v₁ ^ 2 / 2)).const_mul (16 / v₁ ^ 4))
      |>.integrableOn.mono' ((by fun_prop : Continuous f).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn u)]
    have h1 : (v₁ * u) ^ 2 / 4 ≤ Real.exp ((v₁ * u) ^ 2 / 4) := by
      linarith [Real.add_one_le_exp ((v₁ * u) ^ 2 / 4)]
    have h2 : ((v₁ * u) ^ 2 / 4) ^ 2 ≤ Real.exp ((v₁ * u) ^ 2 / 2) := by
      calc ((v₁ * u) ^ 2 / 4) ^ 2 ≤ (Real.exp ((v₁ * u) ^ 2 / 4)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp ((v₁ * u) ^ 2 / 2) := by rw [sq, ← Real.exp_add]; ring_nf
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(v₁ * u) ^ 2)).le
    rw [← Real.exp_add] at hmul
    have : (v₁ * u) ^ 2 / 2 + -(v₁ * u) ^ 2 = -(v₁ ^ 2 / 2) * u ^ 2 := by ring
    rw [this] at hmul
    dsimp [f]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < v₁ ^ 4)]; linarith
  have hchange : ∫ u in Set.Ioi ((1 : ℝ) / v₀), f u ≤
      ((127 / 8 : ℝ) * Real.exp (-9)) / v₁ ^ 5 := by
    have hcv := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ => t ^ 4 * Real.exp (-t ^ 2)) ((1 : ℝ) / v₀) hv₁pos
    have hfeq : ∀ u : ℝ, (v₁ * u) ^ 4 * Real.exp (-(v₁ * u) ^ 2) = v₁ ^ 4 * f u := fun u => by
      dsimp [f]; ring
    simp_rw [hfeq, MeasureTheory.integral_const_mul, smul_eq_mul] at hcv
    have heq : ∫ u in Set.Ioi ((1 : ℝ) / v₀), f u =
        (1 / v₁ ^ 5) * ∫ t in Set.Ioi (v₁ * (1 / v₀)), t ^ 4 * Real.exp (-t ^ 2) := by
      have := congr_arg ((v₁ ^ 4)⁻¹ * ·) hcv
      field_simp [ne_of_gt hv₁pos] at this ⊢; linarith
    have h3 : 3 ≤ v₁ * (1 / v₀) := by rw [mul_one_div, le_div_iff₀ hv₀]; exact hv₁
    rw [heq, show (1 : ℝ) / v₁ ^ 5 = (v₁ ^ 5)⁻¹ by rw [one_div],
      show ((127 / 8 : ℝ) * Real.exp (-9)) / v₁ ^ 5 =
        (v₁ ^ 5)⁻¹ * ((127 / 8 : ℝ) * Real.exp (-9)) by ring]
    exact mul_le_mul_of_nonneg_left (integral_t4_exp_Ioi_three_le h3) (by positivity)
  have hterm_le : ∀ k : ℕ,
      polyWeight B (z₀ + k) * ((1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
        erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) ≤
      (81 * v₁ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
        ∑ j ∈ Finset.range B,
          ∫ u in (((z₀ : ℝ) - (B : ℝ) + 1 / 2 + j) + k)..
                 (((z₀ : ℝ) - (B : ℝ) + 1 / 2 + j) + (k + 1 : ℕ)), f u := by
    intro k
    rw [erf_sub_erf_eq_integral hv₁pos]
    set zk : ℝ := ((z₀ + k : ℤ) : ℝ)
    have hzk_ge : (2 : ℝ) / v₀ ≤ zk := by
      push_cast [zk]; linarith [Int.le_ceil ((2 : ℝ) / v₀), Nat.cast_nonneg (α := ℝ) k]
    have hB_le : (B : ℝ) ≤ 1 / v₀ := by rw [le_div_iff₀ hv₀]; exact hBv₀
    have hu_int : polyWeight B (z₀ + k) *
        ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), Real.exp (-(v₁ * u) ^ 2) ≤
        (81 / (B : ℝ) ^ 4) * ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), f u := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous fun u => polyWeight B (z₀ + k) * Real.exp (-(v₁ * u) ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u => (81 / (B : ℝ) ^ 4) * f u).intervalIntegrable _ _) ?_
      intro u hu
      dsimp [f]
      have h1 : polyWeight B (z₀ + k) * Real.exp (-(v₁ * u) ^ 2) ≤
          (81 / (B : ℝ) ^ 4 * u ^ 4) * Real.exp (-(v₁ * u) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        unfold polyWeight
        rw [abs_of_nonneg (by linarith [hzk_ge, div_pos (by norm_num : (0 : ℝ) < 2) hv₀])]
        have hle_u : 1 + zk / (B : ℝ) ≤ 3 * u / (B : ℝ) := by
          rw [show 1 + zk / (B : ℝ) = ((B : ℝ) + zk) / (B : ℝ) by field_simp [ne_of_gt hBpos]]
          have hzk2 : 2 * (1 / v₀) ≤ zk := by rwa [show 2 * (1 / v₀) = (2 : ℝ) / v₀ by ring]
          exact div_le_div_of_nonneg_right (by linarith [hu.1, hzk2, hB_le]) hBpos.le
        calc (1 + zk / (B : ℝ)) ^ 4 ≤ (3 * u / (B : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hle_u 4
          _ = 81 / (B : ℝ) ^ 4 * u ^ 4 := by ring
      linarith
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
      (a := fun j : ℕ => zk - (B : ℝ) + 1 / 2 + (j : ℝ)) (n := B)
      (fun _ _ => (by fun_prop : Continuous f).intervalIntegrable _ _)
    simp only [Nat.cast_zero, add_zero] at hsplit
    rw [show zk - (B : ℝ) + 1 / 2 + (B : ℝ) = zk + 1 / 2 by ring] at hsplit
    have hmul := mul_le_mul_of_nonneg_left hu_int (by positivity : 0 ≤ v₁ / Real.sqrt Real.pi)
    refine (show polyWeight B (z₀ + k) * ((v₁ / Real.sqrt Real.pi) *
        ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), Real.exp (-(v₁ * u) ^ 2)) ≤
      (81 * v₁ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
        ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), f u by
      rw [show polyWeight B (z₀ + k) * ((v₁ / Real.sqrt Real.pi) *
            ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), Real.exp (-(v₁ * u) ^ 2)) =
          (v₁ / Real.sqrt Real.pi) * (polyWeight B (z₀ + k) *
            ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), Real.exp (-(v₁ * u) ^ 2)) by ring,
        show (81 * v₁ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
            ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), f u =
          (v₁ / Real.sqrt Real.pi) * ((81 / (B : ℝ) ^ 4) *
            ∫ u in (zk - (B : ℝ) + 1 / 2)..(zk + 1 / 2), f u) by ring]
      exact hmul).trans_eq ?_
    rw [← hsplit]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast [zk]; ring_nf
  have hbound_fin : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, polyWeight B (z₀ + k) *
        ((1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
          erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) ≤
      (81 * v₁ / ((B : ℝ) ^ 3 * Real.sqrt Real.pi)) *
        ∫ u in Set.Ioi ((1 : ℝ) / v₀), f u := by
    intro N
    calc ∑ k ∈ Finset.range N, polyWeight B (z₀ + k) *
            ((1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
              erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))))
        ≤ (81 * v₁ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
            ∑ j ∈ Finset.range B, ∑ k ∈ Finset.range N,
              ∫ u in (((z₀ : ℝ) - (B : ℝ) + 1 / 2 + j) + k)..
                     (((z₀ : ℝ) - (B : ℝ) + 1 / 2 + j) + (k + 1 : ℕ)), f u := by
          refine (Finset.sum_le_sum fun k _ => hterm_le k).trans_eq ?_
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_comm
      _ ≤ (81 * v₁ / ((B : ℝ) ^ 4 * Real.sqrt Real.pi)) *
            ∑ _j ∈ Finset.range B, ∫ u in Set.Ioi ((1 : ℝ) / v₀), f u := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
          set a : ℝ := (z₀ : ℝ) - (B : ℝ) + 1 / 2 + j
          have ha_ge : (1 : ℝ) / v₀ ≤ a := by
            have h1 : 2 * (1 / v₀) ≤ (z₀ : ℝ) := by
              rw [show 2 * (1 / v₀) = (2 : ℝ) / v₀ by ring]; exact Int.le_ceil _
            have h2 : (B : ℝ) ≤ 1 / v₀ := by rw [le_div_iff₀ hv₀]; exact hBv₀
            dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
          rw [intervalIntegral.sum_integral_adjacent_intervals (f := f)
            (a := fun k : ℕ => a + k) (n := N)
            (fun _ _ => (by fun_prop : Continuous f).intervalIntegrable _ _)]
          simp only [Nat.cast_zero, add_zero]
          rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]
          exact MeasureTheory.setIntegral_mono_set hint_f (ae_of_all _ hf_nn)
            (ae_of_all _ fun _ hu => lt_of_le_of_lt ha_ge hu.1)
      _ = (81 * v₁ / ((B : ℝ) ^ 3 * Real.sqrt Real.pi)) *
            ∫ u in Set.Ioi ((1 : ℝ) / v₀), f u := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [ne_of_gt hBpos]
  have hH_nn : ∀ k : ℕ, 0 ≤ polyWeight B (z₀ + k) *
      ((1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
        erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) := fun k =>
    mul_nonneg (by unfold polyWeight; positivity) (by
      have hle : v₁ * (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2) ≤ v₁ * (((z₀ + k : ℤ) : ℝ) + 1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hv₁pos.le
      linarith [erf_strictMono.monotone hle])
  refine ⟨summable_of_sum_range_le hH_nn hbound_fin, ?_⟩
  have htsum_le : (∑' k : ℕ, polyWeight B (z₀ + k) *
      ((1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
        erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))))) ≤
      (81 * v₁ / ((B : ℝ) ^ 3 * Real.sqrt Real.pi)) *
        ∫ u in Set.Ioi ((1 : ℝ) / v₀), f u :=
    Real.tsum_le_of_sum_range_le hH_nn hbound_fin
  have hv1_pow : 81 * v₀ ^ 4 ≤ v₁ ^ 4 := by
    calc 81 * v₀ ^ 4 = (3 * v₀) ^ 4 := by ring
      _ ≤ v₁ ^ 4 := pow_le_pow_left₀ (by positivity) hv₁ 4
  calc _ ≤ (81 * v₁ / ((B : ℝ) ^ 3 * Real.sqrt Real.pi)) *
            (((127 / 8 : ℝ) * Real.exp (-9)) / v₁ ^ 5) :=
          htsum_le.trans (mul_le_mul_of_nonneg_left hchange (by positivity))
    _ = ((127 / 8 : ℝ) * Real.exp (-9) / Real.sqrt Real.pi) * (81 / ((B : ℝ) ^ 3 * v₁ ^ 4)) := by
          field_simp [ne_of_gt hBpos, ne_of_gt hv₁pos, ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)]
    _ ≤ ((127 / 8 : ℝ) * Real.exp (-9) / Real.sqrt Real.pi) * (1 / ((B : ℝ) ^ 3 * v₀ ^ 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hBpos 3]
    _ = ((127 / 8 : ℝ) * Real.exp (-9) / Real.sqrt Real.pi) / ((B : ℝ) ^ 3 * v₀ ^ 4) := by ring

/-- **Refutation of lower-truncated `sgn` approximation (finite `v₁`):**
    For all `B ≥ 2` and `0 < v₀ < v₁`, assuming summability of the weighted `ℓ¹(ℤ)` error,
    the weighted error is at least `max{c₀ B² v₀, c₁ / (B³ v₀⁴)} ≥ C B > 1/4`. -/
theorem truncated_sgn_finite_not_lt_quarter {B : ℕ} (hB : 2 ≤ B) {v₀ v₁ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : v₀ < v₁)
    (hsum : Summable (fun z : ℤ => polyWeight B z * |A_trunc B v₀ v₁ z - intBoxInd B z|)) :
    (1 / 4 : ℝ) ≤ ∑' z : ℤ, polyWeight B z * |A_trunc B v₀ v₁ z - intBoxInd B z| := by
  by_contra hlt
  push_neg at hlt
  set E : ℝ := ∑' z : ℤ, polyWeight B z * |A_trunc B v₀ v₁ z - intBoxInd B z|
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hv₁pos : 0 < v₁ := lt_trans hv₀ hv₁
  have hterm_le_E : ∀ z : ℤ, polyWeight B z * |A_trunc B v₀ v₁ z - intBoxInd B z| ≤ E :=
    fun z => hsum.le_tsum z fun w _ => mul_nonneg (by unfold polyWeight; positivity) (abs_nonneg _)
  have hcent_expr : ∀ z : ℤ, 0 ≤ z → z < (B : ℤ) →
      1 - A_trunc B v₀ v₁ z =
        (1 / 2 : ℝ) * (erf (v₀ * ((z : ℝ) + 1 / 2)) + erfc (v₁ * ((z : ℝ) + 1 / 2)) +
          erf (v₀ * ((B : ℝ) - (z : ℝ) - 1 / 2)) + erfc (v₁ * ((B : ℝ) - (z : ℝ) - 1 / 2))) := by
    intro z hz0 hzB
    have h1 : 0 < (z : ℝ) + 1 / 2 := by
      have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
      linarith
    have h2 : (z : ℝ) - (B : ℝ) + 1 / 2 < 0 := by
      have : (z : ℝ) ≤ (B : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hzB
      linarith
    unfold A_trunc S_trunc sgnR erfc
    rw [if_pos h1, if_neg (not_lt.mpr h2.le), if_pos h2, abs_of_pos h1, abs_of_neg h2]
    ring
  have hcent_nn : ∀ z : ℤ, 0 ≤ z → z < (B : ℤ) → 0 ≤ 1 - A_trunc B v₀ v₁ z := by
    intro z hz0 hzB
    rw [hcent_expr z hz0 hzB]
    have ha : 0 ≤ (z : ℝ) + 1 / 2 := by
      have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
      linarith
    have hb : 0 ≤ (B : ℝ) - (z : ℝ) - 1 / 2 := by
      have : (z : ℝ) ≤ (B : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hzB
      linarith
    linarith [erf_nonneg (mul_nonneg hv₀.le ha), erfc_nonneg (mul_nonneg hv₁pos.le ha),
      erf_nonneg (mul_nonneg hv₀.le hb), erfc_nonneg (mul_nonneg hv₁pos.le hb)]
  have hBv₀_le : (B : ℝ) * v₀ ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have hz0 := hterm_le_E 0
    have hbox0 : intBoxInd B 0 = 1 := by simp [intBoxInd]; omega
    have hpw0 : polyWeight B 0 = 1 := by simp [polyWeight]
    rw [hbox0, hpw0, one_mul, abs_sub_comm, abs_of_nonneg (hcent_nn 0 le_rfl (by omega))] at hz0
    rw [hcent_expr 0 le_rfl (by omega)] at hz0
    have hb_ge : (1 / 2 : ℝ) ≤ v₀ * ((B : ℝ) - 0 - 1 / 2) := by
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith
    have herf_ge : (1 / 2 : ℝ) * erf (1 / 2) ≤ (1 / 2 : ℝ) * erf (v₀ * ((B : ℝ) - 0 - 1 / 2)) :=
      mul_le_mul_of_nonneg_left (erf_strictMono.monotone hb_ge) (by norm_num)
    have h1 : 0 ≤ erf (v₀ * (0 + 1 / 2)) := erf_nonneg (by positivity)
    have h2 : 0 ≤ erfc (v₁ * (0 + 1 / 2)) := erfc_nonneg (by positivity)
    have h3 : 0 ≤ erfc (v₁ * ((B : ℝ) - 0 - 1 / 2)) := erfc_nonneg (by nlinarith)
    linarith [half_erf_half_gt_quarter]
  have hv₁_ge_3 : 3 * v₀ ≤ v₁ := by
    have hz0 := hterm_le_E 0
    have hbox0 : intBoxInd B 0 = 1 := by simp [intBoxInd]; omega
    have hpw0 : polyWeight B 0 = 1 := by simp [polyWeight]
    rw [hbox0, hpw0, one_mul, abs_sub_comm, abs_of_nonneg (hcent_nn 0 le_rfl (by omega))] at hz0
    rw [hcent_expr 0 le_rfl (by omega)] at hz0
    have h1 : 0 ≤ erf (v₀ * (0 + 1 / 2)) := erf_nonneg (by positivity)
    have h3 : 0 ≤ erfc (v₁ * ((B : ℝ) - 0 - 1 / 2)) := erfc_nonneg (by
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith)
    have herf_lt : erf (v₀ * ((B : ℝ) - 1 / 2)) < erf (v₁ * (1 / 2)) := by
      unfold erfc at hz0 h3
      push_cast at hz0 h3
      rw [show v₀ * ((B : ℝ) - 0 - 1 / 2) = v₀ * ((B : ℝ) - 1 / 2) by ring,
          show v₁ * (0 + 1 / 2) = v₁ * (1 / 2) by ring] at hz0
      linarith
    have harg_lt : v₀ * ((B : ℝ) - 1 / 2) < v₁ * (1 / 2) := erf_strictMono.lt_iff_lt.mp herf_lt
    have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    nlinarith
  have hE_central : c0_const * (B : ℝ) ^ 2 * v₀ ≤ E := by
    have hsum_box : ∑ k ∈ Finset.range B, polyWeight B k * |A_trunc B v₀ v₁ k - intBoxInd B k| ≤ E := by
      have himg : ∑ k ∈ Finset.range B, polyWeight B k * |A_trunc B v₀ v₁ k - intBoxInd B k| =
          ∑ z ∈ (Finset.range B).image (fun k : ℕ => (k : ℤ)),
            polyWeight B z * |A_trunc B v₀ v₁ z - intBoxInd B z| :=
        (Finset.sum_image (f := fun z : ℤ => polyWeight B z * |A_trunc B v₀ v₁ z - intBoxInd B z|)
          fun _ _ _ _ h => Int.ofNat_inj.mp h).symm
      rw [himg]
      exact hsum.sum_le_tsum _ fun z _ => mul_nonneg (by unfold polyWeight; positivity) (abs_nonneg _)
    refine (le_trans ?_ hsum_box)
    calc c0_const * (B : ℝ) ^ 2 * v₀
        = ∑ _k ∈ Finset.range B, c0_const * (B : ℝ) * v₀ := by simp; ring
      _ ≤ ∑ k ∈ Finset.range B, polyWeight B k * |A_trunc B v₀ v₁ k - intBoxInd B k| := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkB : k < B := Finset.mem_range.mp hk
          have hbox : intBoxInd B k = 1 := by simp [intBoxInd]; omega
          rw [hbox, abs_sub_comm, abs_of_nonneg (hcent_nn k (Int.natCast_nonneg k) (by exact_mod_cast hkB))]
          have hpw_ge : 1 ≤ polyWeight B k := by
            unfold polyWeight
            have : (1 : ℝ) ≤ 1 + |(k : ℝ)| / (B : ℝ) := by
              linarith [div_nonneg (abs_nonneg (k : ℝ)) hBpos.le]
            exact one_le_pow₀ this
          refine le_trans ?_ (mul_le_mul_of_nonneg_right hpw_ge (hcent_nn k (Int.natCast_nonneg k) (by exact_mod_cast hkB)))
          rw [one_mul, hcent_expr k (Int.natCast_nonneg k) (by exact_mod_cast hkB)]
          have ha_nn : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
          have hb_nn : 0 ≤ (B : ℝ) - (k : ℝ) - 1 / 2 := by
            have : (k : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hkB
            linarith
          have ha_le : v₀ * ((k : ℝ) + 1 / 2) ≤ 1 := by nlinarith
          have hb_le : v₀ * ((B : ℝ) - (k : ℝ) - 1 / 2) ≤ 1 := by nlinarith
          have he1 := erf_ge_linear (mul_nonneg hv₀.le ha_nn) ha_le
          have he2 := erf_ge_linear (mul_nonneg hv₀.le hb_nn) hb_le
          have hc1 := erfc_nonneg (mul_nonneg hv₁pos.le ha_nn)
          have hc2 := erfc_nonneg (mul_nonneg hv₁pos.le hb_nn)
          have hlin : (2 / (Real.exp 1 * Real.sqrt Real.pi)) * (v₀ * ((k : ℝ) + 1 / 2)) +
              (2 / (Real.exp 1 * Real.sqrt Real.pi)) * (v₀ * ((B : ℝ) - (k : ℝ) - 1 / 2)) =
              2 * (c0_const * (B : ℝ) * v₀) := by dsimp [c0_const]; ring
          push_cast; linarith
  have hE_tail : c1_const / ((B : ℝ) ^ 3 * v₀ ^ 4) ≤ E := by
    let z₀ : ℤ := ⌈(2 : ℝ) / v₀⌉
    have hz0_ge_B : (B : ℤ) ≤ z₀ := by
      have h1 : (B : ℝ) ≤ (2 : ℝ) / v₀ := by
        have hB1 : (B : ℝ) ≤ 1 / v₀ := by rw [le_div_iff₀ hv₀]; exact hBv₀_le
        rw [show (2 : ℝ) / v₀ = 2 * (1 / v₀) by ring]
        linarith [div_pos (by norm_num : (0 : ℝ) < 1) hv₀]
      exact_mod_cast h1.trans (Int.le_ceil _)
    have hL_ge := L_tail_sum_ge hB hv₀ hBv₀_le
    have ⟨hH_summ, hH_le⟩ := H_tail_summable_and_le hB hv₀ hBv₀_le hv₁_ge_3
    have hE_ge_diff : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, polyWeight B (z₀ + k) *
          ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
            erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))) -
           (1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
            erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) ≤ E := by
      intro N
      have hstep : ∑ k ∈ Finset.range N, polyWeight B (z₀ + k) *
          ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
            erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))) -
           (1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
            erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) ≤
          ∑ k ∈ Finset.range N, polyWeight B (z₀ + k) *
            |A_trunc B v₀ v₁ (z₀ + k) - intBoxInd B (z₀ + k)| := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by unfold polyWeight; positivity)
        have hgeB : (B : ℤ) ≤ z₀ + k := by omega
        have hbox : intBoxInd B (z₀ + k) = 0 := by simp [intBoxInd]; omega
        have h1 : 0 < ((z₀ + k : ℤ) : ℝ) + 1 / 2 := by
          have : (B : ℝ) ≤ ((z₀ + k : ℤ) : ℝ) := by exact_mod_cast hgeB
          linarith
        have h2 : 0 < ((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2 := by
          have : (B : ℝ) ≤ ((z₀ + k : ℤ) : ℝ) := by exact_mod_cast hgeB
          linarith
        rw [hbox, sub_zero]
        unfold A_trunc S_trunc sgnR
        rw [if_pos h1, if_pos h2, abs_of_pos h1, abs_of_pos h2]
        have heq := neg_le_abs ((1 / 2 : ℝ) *
          (1 * (erf (v₁ * (((z₀ + k : ℤ) : ℝ) + 1 / 2)) - erf (v₀ * (((z₀ + k : ℤ) : ℝ) + 1 / 2))) -
           1 * (erf (v₁ * (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2)) -
             erf (v₀ * (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2)))))
        linarith
      refine hstep.trans ?_
      have himg : ∑ k ∈ Finset.range N, polyWeight B (z₀ + k) *
            |A_trunc B v₀ v₁ (z₀ + k) - intBoxInd B (z₀ + k)| =
          ∑ z ∈ (Finset.range N).image (fun k : ℕ => z₀ + (k : ℤ)),
            polyWeight B z * |A_trunc B v₀ v₁ z - intBoxInd B z| :=
        (Finset.sum_image (f := fun z : ℤ => polyWeight B z * |A_trunc B v₀ v₁ z - intBoxInd B z|)
          fun a _ b _ h => by omega).symm
      rw [himg]
      exact hsum.sum_le_tsum _ fun z _ => mul_nonneg (by unfold polyWeight; positivity) (abs_nonneg _)
    have hL_summ : Summable (fun k : ℕ => polyWeight B (z₀ + k) *
        ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
          erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))))) := by
      have hterm_le : ∀ k : ℕ, polyWeight B (z₀ + k) *
          ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
            erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) ≤
          polyWeight B (z₀ + k) * |A_trunc B v₀ v₁ (z₀ + k) - intBoxInd B (z₀ + k)| +
          polyWeight B (z₀ + k) * ((1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
            erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) := by
        intro k
        have hgeB : (B : ℤ) ≤ z₀ + k := by omega
        have hbox : intBoxInd B (z₀ + k) = 0 := by simp [intBoxInd]; omega
        have h1 : 0 < ((z₀ + k : ℤ) : ℝ) + 1 / 2 := by
          have : (B : ℝ) ≤ ((z₀ + k : ℤ) : ℝ) := by exact_mod_cast hgeB
          linarith
        have h2 : 0 < ((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2 := by
          have : (B : ℝ) ≤ ((z₀ + k : ℤ) : ℝ) := by exact_mod_cast hgeB
          linarith
        rw [hbox, sub_zero]
        unfold A_trunc S_trunc sgnR
        rw [if_pos h1, if_pos h2, abs_of_pos h1, abs_of_pos h2]
        have heq := neg_le_abs ((1 / 2 : ℝ) *
          (1 * (erf (v₁ * (((z₀ + k : ℤ) : ℝ) + 1 / 2)) - erf (v₀ * (((z₀ + k : ℤ) : ℝ) + 1 / 2))) -
           1 * (erf (v₁ * (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2)) -
             erf (v₀ * (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2)))))
        nlinarith [show 0 ≤ polyWeight B (z₀ + k) by unfold polyWeight; positivity]
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by unfold polyWeight; positivity) (by
        have hle : v₀ * (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2) ≤ v₀ * (((z₀ + k : ℤ) : ℝ) + 1 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hv₀.le
        linarith [erf_strictMono.monotone hle])) hterm_le
        ((hsum.comp_injective (fun a b h => by omega)).add hH_summ)
    have hdiff_le : (∑' k : ℕ, polyWeight B (z₀ + k) *
        ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
          erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))))) -
        (∑' k : ℕ, polyWeight B (z₀ + k) *
        ((1 / 2 : ℝ) * (erf (v₁ * ((z₀ + k : ℤ) + 1 / 2)) -
          erf (v₁ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2))))) ≤ E := by
      rw [← hL_summ.tsum_sub hH_summ]
      refine le_of_tendsto (hL_summ.sub hH_summ).hasSum.tendsto_sum_nat
        (Eventually.of_forall fun N => ?_)
      simpa only [mul_sub] using hE_ge_diff N
    have hconst := tail_constant_gt_c1
    have hdiv_le := div_le_div_of_nonneg_right hconst.le (by positivity : 0 ≤ (B : ℝ) ^ 3 * v₀ ^ 4)
    have hsplit_c : (((11 / 2 : ℝ) * Real.exp (-4) / 2 - (127 / 8 : ℝ) * Real.exp (-9)) /
        Real.sqrt Real.pi) / ((B : ℝ) ^ 3 * v₀ ^ 4) =
      ((11 / 2 : ℝ) * Real.exp (-4) / (2 * Real.sqrt Real.pi)) / ((B : ℝ) ^ 3 * v₀ ^ 4) -
      ((127 / 8 : ℝ) * Real.exp (-9) / Real.sqrt Real.pi) / ((B : ℝ) ^ 3 * v₀ ^ 4) := by ring
    linarith
  have hmax : max (c0_const * (B : ℝ) ^ 2 * v₀) (c1_const / ((B : ℝ) ^ 3 * v₀ ^ 4)) ≤ E :=
    max_le hE_central hE_tail
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hCB : (1 / 4 : ℝ) < C_const * (B : ℝ) := by
    have hCpos : 0 < C_const := by dsimp [C_const, c0_const, c1_const]; positivity
    linarith [two_mul_C_const_gt_quarter, mul_le_mul_of_nonneg_left hB2 hCpos.le]
  linarith [max_c0_c1_ge_C_mul_B hB hv₀]

/-- **Refutation of lower-truncated `sgn` approximation (`v₁ = ∞`):**
    For all `B ≥ 2` and `v₀ > 0`, the weighted `ℓ¹(ℤ)` error is at least `1/4`. -/
theorem truncated_sgn_inf_not_lt_quarter {B : ℕ} (hB : 2 ≤ B) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hsum : Summable (fun z : ℤ => polyWeight B z * |A_trunc_inf B v₀ z - intBoxInd B z|)) :
    (1 / 4 : ℝ) ≤ ∑' z : ℤ, polyWeight B z * |A_trunc_inf B v₀ z - intBoxInd B z| := by
  by_contra hlt
  push_neg at hlt
  set E : ℝ := ∑' z : ℤ, polyWeight B z * |A_trunc_inf B v₀ z - intBoxInd B z|
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hterm_le_E : ∀ z : ℤ, polyWeight B z * |A_trunc_inf B v₀ z - intBoxInd B z| ≤ E :=
    fun z => hsum.le_tsum z fun _ _ => mul_nonneg (by unfold polyWeight; positivity) (abs_nonneg _)
  have hcent_expr : ∀ z : ℤ, 0 ≤ z → z < (B : ℤ) →
      1 - A_trunc_inf B v₀ z =
        (1 / 2 : ℝ) * (erf (v₀ * ((z : ℝ) + 1 / 2)) + erf (v₀ * ((B : ℝ) - (z : ℝ) - 1 / 2))) := by
    intro z hz0 hzB
    have h1 : 0 < (z : ℝ) + 1 / 2 := by
      have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
      linarith
    have h2 : (z : ℝ) - (B : ℝ) + 1 / 2 < 0 := by
      have : (z : ℝ) ≤ (B : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hzB
      linarith
    unfold A_trunc_inf S_trunc_inf sgnR erfc
    rw [if_pos h1, if_neg (not_lt.mpr h2.le), if_pos h2, abs_of_pos h1, abs_of_neg h2]
    ring
  have hcent_nn : ∀ z : ℤ, 0 ≤ z → z < (B : ℤ) → 0 ≤ 1 - A_trunc_inf B v₀ z := by
    intro z hz0 hzB
    rw [hcent_expr z hz0 hzB]
    have ha : 0 ≤ (z : ℝ) + 1 / 2 := by
      have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
      linarith
    have hb : 0 ≤ (B : ℝ) - (z : ℝ) - 1 / 2 := by
      have : (z : ℝ) ≤ (B : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hzB
      linarith
    linarith [erf_nonneg (mul_nonneg hv₀.le ha), erf_nonneg (mul_nonneg hv₀.le hb)]
  have hBv₀_le : (B : ℝ) * v₀ ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have hz0 := hterm_le_E 0
    have hbox0 : intBoxInd B 0 = 1 := by simp [intBoxInd]; omega
    have hpw0 : polyWeight B 0 = 1 := by simp [polyWeight]
    rw [hbox0, hpw0, one_mul, abs_sub_comm, abs_of_nonneg (hcent_nn 0 le_rfl (by omega))] at hz0
    rw [hcent_expr 0 le_rfl (by omega)] at hz0
    have hb_ge : (1 / 2 : ℝ) ≤ v₀ * ((B : ℝ) - 0 - 1 / 2) := by
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith
    have herf_ge : (1 / 2 : ℝ) * erf (1 / 2) ≤ (1 / 2 : ℝ) * erf (v₀ * ((B : ℝ) - 0 - 1 / 2)) :=
      mul_le_mul_of_nonneg_left (erf_strictMono.monotone hb_ge) (by norm_num)
    linarith [erf_nonneg (by positivity : 0 ≤ v₀ * (0 + 1 / 2)), half_erf_half_gt_quarter]
  have hE_central : c0_const * (B : ℝ) ^ 2 * v₀ ≤ E := by
    have hsum_box : ∑ k ∈ Finset.range B, polyWeight B k * |A_trunc_inf B v₀ k - intBoxInd B k| ≤ E := by
      have himg : ∑ k ∈ Finset.range B, polyWeight B k * |A_trunc_inf B v₀ k - intBoxInd B k| =
          ∑ z ∈ (Finset.range B).image (fun k : ℕ => (k : ℤ)),
            polyWeight B z * |A_trunc_inf B v₀ z - intBoxInd B z| :=
        (Finset.sum_image (f := fun z : ℤ => polyWeight B z * |A_trunc_inf B v₀ z - intBoxInd B z|)
          fun _ _ _ _ h => Int.ofNat_inj.mp h).symm
      rw [himg]
      exact hsum.sum_le_tsum _ fun z _ => mul_nonneg (by unfold polyWeight; positivity) (abs_nonneg _)
    refine le_trans ?_ hsum_box
    calc c0_const * (B : ℝ) ^ 2 * v₀
        = ∑ _k ∈ Finset.range B, c0_const * (B : ℝ) * v₀ := by simp; ring
      _ ≤ ∑ k ∈ Finset.range B, polyWeight B k * |A_trunc_inf B v₀ k - intBoxInd B k| := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkB : k < B := Finset.mem_range.mp hk
          have hbox : intBoxInd B k = 1 := by simp [intBoxInd]; omega
          rw [hbox, abs_sub_comm, abs_of_nonneg (hcent_nn k (Int.natCast_nonneg k) (by exact_mod_cast hkB))]
          have hpw_ge : 1 ≤ polyWeight B k := by
            unfold polyWeight
            exact one_le_pow₀ (by linarith [div_nonneg (abs_nonneg ((k : ℤ) : ℝ)) hBpos.le])
          refine le_trans ?_ (mul_le_mul_of_nonneg_right hpw_ge (hcent_nn k (Int.natCast_nonneg k) (by exact_mod_cast hkB)))
          rw [one_mul, hcent_expr k (Int.natCast_nonneg k) (by exact_mod_cast hkB)]
          have ha_nn : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
          have hb_nn : 0 ≤ (B : ℝ) - (k : ℝ) - 1 / 2 := by
            have : (k : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hkB
            linarith
          have he1 := erf_ge_linear (mul_nonneg hv₀.le ha_nn) (by nlinarith)
          have he2 := erf_ge_linear (mul_nonneg hv₀.le hb_nn) (by nlinarith)
          have hlin : (2 / (Real.exp 1 * Real.sqrt Real.pi)) * (v₀ * ((k : ℝ) + 1 / 2)) +
              (2 / (Real.exp 1 * Real.sqrt Real.pi)) * (v₀ * ((B : ℝ) - (k : ℝ) - 1 / 2)) =
              2 * (c0_const * (B : ℝ) * v₀) := by dsimp [c0_const]; ring
          push_cast; linarith
  have hE_tail : c1_const / ((B : ℝ) ^ 3 * v₀ ^ 4) ≤ E := by
    let z₀ : ℤ := ⌈(2 : ℝ) / v₀⌉
    have hz0_ge_B : (B : ℤ) ≤ z₀ := by
      have h1 : (B : ℝ) ≤ (2 : ℝ) / v₀ := by
        have hB1 : (B : ℝ) ≤ 1 / v₀ := by rw [le_div_iff₀ hv₀]; exact hBv₀_le
        rw [show (2 : ℝ) / v₀ = 2 * (1 / v₀) by ring]
        linarith [div_pos (by norm_num : (0 : ℝ) < 1) hv₀]
      exact_mod_cast h1.trans (Int.le_ceil _)
    have hL_ge := L_tail_sum_ge hB hv₀ hBv₀_le
    have hL_eq : ∀ k : ℕ,
        polyWeight B (z₀ + k) * ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
          erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) =
        polyWeight B (z₀ + k) * |A_trunc_inf B v₀ (z₀ + k) - intBoxInd B (z₀ + k)| := by
      intro k
      have hgeB : (B : ℤ) ≤ z₀ + k := by omega
      have hbox : intBoxInd B (z₀ + k) = 0 := by simp [intBoxInd]; omega
      have h1 : 0 < ((z₀ + k : ℤ) : ℝ) + 1 / 2 := by
        have : (B : ℝ) ≤ ((z₀ + k : ℤ) : ℝ) := by exact_mod_cast hgeB
        linarith
      have h2 : 0 < ((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2 := by
        have : (B : ℝ) ≤ ((z₀ + k : ℤ) : ℝ) := by exact_mod_cast hgeB
        linarith
      rw [hbox, sub_zero]
      unfold A_trunc_inf S_trunc_inf sgnR erfc
      rw [if_pos h1, if_pos h2, abs_of_pos h1, abs_of_pos h2]
      have hnn : 0 ≤ (1 / 2 : ℝ) * (erf (v₀ * (((z₀ + k : ℤ) : ℝ) + 1 / 2)) -
          erf (v₀ * (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2))) := by
        have := erf_strictMono.monotone (mul_le_mul_of_nonneg_left (by linarith : ((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2 ≤ ((z₀ + k : ℤ) : ℝ) + 1 / 2) hv₀.le)
        linarith
      congr 1
      rw [show (1 / 2 : ℝ) * (1 * (1 - erf (v₀ * (((z₀ + k : ℤ) : ℝ) + 1 / 2))) -
            1 * (1 - erf (v₀ * (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2)))) =
          -((1 / 2 : ℝ) * (erf (v₀ * (((z₀ + k : ℤ) : ℝ) + 1 / 2)) -
            erf (v₀ * (((z₀ + k : ℤ) : ℝ) - (B : ℝ) + 1 / 2)))) by ring]
      rw [abs_neg, abs_of_nonneg hnn]
    have hL_le_E : ∑' k : ℕ, polyWeight B (z₀ + k) *
        ((1 / 2 : ℝ) * (erf (v₀ * ((z₀ + k : ℤ) + 1 / 2)) -
          erf (v₀ * ((z₀ + k : ℤ) - (B : ℝ) + 1 / 2)))) ≤ E := by
      simp_rw [hL_eq]
      refine Real.tsum_le_of_sum_range_le
        (fun _ => mul_nonneg (by unfold polyWeight; positivity) (abs_nonneg _)) fun N => ?_
      have himg : ∑ k ∈ Finset.range N, polyWeight B (z₀ + k) *
            |A_trunc_inf B v₀ (z₀ + k) - intBoxInd B (z₀ + k)| =
          ∑ z ∈ (Finset.range N).image (fun k : ℕ => z₀ + (k : ℤ)),
            polyWeight B z * |A_trunc_inf B v₀ z - intBoxInd B z| :=
        (Finset.sum_image (f := fun z : ℤ => polyWeight B z * |A_trunc_inf B v₀ z - intBoxInd B z|)
          fun _ _ _ _ h => by omega).symm
      rw [himg]
      exact hsum.sum_le_tsum _ fun _ _ => mul_nonneg (by unfold polyWeight; positivity) (abs_nonneg _)
    have hconst : c1_const ≤ (11 / 2 : ℝ) * Real.exp (-4) / (2 * Real.sqrt Real.pi) := by
      have h1 := tail_constant_gt_c1
      have hpos : 0 ≤ ((127 / 8 : ℝ) * Real.exp (-9)) / Real.sqrt Real.pi := by positivity
      linarith [show ((11 / 2 : ℝ) * Real.exp (-4) / 2 - (127 / 8 : ℝ) * Real.exp (-9)) /
          Real.sqrt Real.pi =
        (11 / 2 : ℝ) * Real.exp (-4) / (2 * Real.sqrt Real.pi) -
          (127 / 8 : ℝ) * Real.exp (-9) / Real.sqrt Real.pi by ring]
    have hdiv := div_le_div_of_nonneg_right hconst (by positivity : 0 ≤ (B : ℝ) ^ 3 * v₀ ^ 4)
    linarith
  have hmax : max (c0_const * (B : ℝ) ^ 2 * v₀) (c1_const / ((B : ℝ) ^ 3 * v₀ ^ 4)) ≤ E :=
    max_le hE_central hE_tail
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hCB : (1 / 4 : ℝ) < C_const * (B : ℝ) := by
    have hCpos : 0 < C_const := by dsimp [C_const, c0_const, c1_const]; positivity
    linarith [two_mul_C_const_gt_quarter, mul_le_mul_of_nonneg_left hB2 hCpos.le]
  linarith [max_c0_c1_ge_C_mul_B hB hv₀]

end WinWallLean.DirichletAndTruncatedSgn
