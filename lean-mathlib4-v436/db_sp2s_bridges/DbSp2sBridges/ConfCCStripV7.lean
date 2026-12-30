import Mathlib

/-!
# Paper 25 Conf-CC*: Bernstein-ellipse strip holomorphy (`v7`)

Standalone (no imports from other `DbSp2sBridges` modules) formalization of the
analytic strip/ellipse core of **Paper 25 Conf-CC***:

1. The exact Paper 25 strip parameters
   `l_coord W Λ₀ = log₂(4 · W · √(Λ₀ + 4))` and
   `b_L W Λ₀ = 0.95 π / (2 · l_coord · log 2)` (positive for `W ≥ 1/2, Λ₀ ≥ 0`,
   with scalar-axis `W = B` and theta-axis `W = 2 L_tate + 1` specializations).
2. The fixed Bernstein ellipse (`ρ > 1`) and the `2π`-periodic `z = cos w` bridge:
   `cos` maps the horizontal strip `|Im w| < u` into the open Bernstein interior
   `E_{e^u}` and the boundary `|Im w| = u` onto the Bernstein ellipse `∂E_{e^u}`.
3. The Hale–Trefethen conformal-strip modulus inequality
   `haleTrefethenLB b = (π/2) b / (1 + (2 log 2 / π) b)`, its positivity,
   monotonicity, limit `π²/(4 log 2)`, and the exact reduction of
   `(π/2) / r` for any positive ratio `r ≤ (2/π)(π/(4b) + log 2)`.
   Mathlib4 has no complete elliptic integrals `K`; the classical integral
   comparison `K(tanh u)/K'(tanh u) ≤ (2/π)(u + log 2)` is therefore isolated as
   the hypothesis of `hale_trefethen_of_ellipK_ratio_le` (exact reduction lemma).
   The inscribed-ellipse (`arsinh`) bound `arsinh b < haleTrefethenLB b` is proved
   for `0 < b ≤ 6/5` (in particular for every Paper 25 `b_L`), and a concrete
   counterexample at `b = 100` proves that it is **not** a global inequality
   (`arsinh` is unbounded while `haleTrefethenLB` tends to `π²/(4 log 2)`).
4. The Paper 25 rescaled 1D Gaussian window `exp(-z²/(2σ²))`, its closed-form
   Fourier transform `√(2π) σ exp(-σ² ξ²/2)`, the shifted/modulated Gaussian
   family `exp(-a (z - t)²)` and `exp(-a (z - t)² + i k z)`, with uniform
   strip bounds independent of `Re z` and of the shift `t`, and the sharp
   contrast: uniformly bounded on every `horizontalStrip b` but unbounded on the
   full plane `ℂ`.

Notes on scope: `Complex.erf` / `erfc` do not exist in Mathlib4 `v4.36.0`; we
formalize the explicit entire kernel `1 - exp(-a z²)` (`paper25GaussErfcKernel`)
and prove its strip bound. The identity identifying `paper25GaussFourier` with the
actual oscillatory integral `∫ x, e^{i ξ x} e^{-x²/(2σ²)} dx` is not formalized
here (Mathlib provides `fourierIntegral_gaussian` for that step; it is left as a
separate link). Mathlib calls `arcsinh` `Real.arsinh`.
-/

namespace DbSp2sBridges.ConfCCStripV7

open Complex

noncomputable section

/-! ## 1. Exact Paper 25 strip parameters -/

/-- Paper 25 coordinate span `L_coord = log₂(4 · W_axis · √(Λ₀ + 4))`. -/
def l_coord (W_axis Λ0 : ℝ) : ℝ :=
  Real.logb 2 (4 * W_axis * Real.sqrt (Λ0 + 4))

/-- Paper 25 strip half-width `b_L = 0.95 π / (2 L_coord log 2)`. -/
def b_L (W_axis Λ0 : ℝ) : ℝ :=
  0.95 * Real.pi / (2 * l_coord W_axis Λ0 * Real.log 2)

lemma l_coord_pos {W_axis Λ0 : ℝ} (hW : (1 / 2 : ℝ) ≤ W_axis) (hΛ : 0 ≤ Λ0) :
    0 < l_coord W_axis Λ0 := by
  unfold l_coord
  have hWpos : 0 < W_axis := by linarith
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (Λ0 + 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h4W : (2 : ℝ) ≤ 4 * W_axis := by linarith
  have hprod : (4 : ℝ) ≤ 4 * W_axis * Real.sqrt (Λ0 + 4) := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ (4 * W_axis) * Real.sqrt (Λ0 + 4) :=
        mul_le_mul h4W hsqrt (by norm_num) (by linarith)
  exact Real.logb_pos (b := 2) (by norm_num) (by linarith)

lemma b_L_pos {W_axis Λ0 : ℝ} (hW : (1 / 2 : ℝ) ≤ W_axis) (hΛ : 0 ≤ Λ0) :
    0 < b_L W_axis Λ0 := by
  unfold b_L
  have hl := l_coord_pos hW hΛ
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : 0 < 0.95 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hden : 0 < 2 * l_coord W_axis Λ0 * Real.log 2 :=
    mul_pos (mul_pos (by norm_num) hl) hlog
  exact div_pos hnum hden

/-- Scalar axes specialization: `W_axis = B`. -/
lemma l_coord_pos_scalar {B Λ0 : ℝ} (hB : (1 / 2 : ℝ) ≤ B) (hΛ : 0 ≤ Λ0) :
    0 < l_coord B Λ0 :=
  l_coord_pos hB hΛ

lemma b_L_pos_scalar {B Λ0 : ℝ} (hB : (1 / 2 : ℝ) ≤ B) (hΛ : 0 ≤ Λ0) :
    0 < b_L B Λ0 :=
  b_L_pos hB hΛ

/-- Theta axes specialization: `W_axis = 2 * L_tate + 1` (for `L_tate ≥ 0`). -/
lemma l_coord_pos_theta {L_tate Λ0 : ℝ} (hL : 0 ≤ L_tate) (hΛ : 0 ≤ Λ0) :
    0 < l_coord (2 * L_tate + 1) Λ0 :=
  l_coord_pos (by linarith) hΛ

lemma b_L_pos_theta {L_tate Λ0 : ℝ} (hL : 0 ≤ L_tate) (hΛ : 0 ≤ Λ0) :
    0 < b_L (2 * L_tate + 1) Λ0 :=
  b_L_pos (by linarith) hΛ

/-- `l_coord ≥ 2` in the Paper 25 regime (`W_axis ≥ 1/2`, `Λ₀ ≥ 0`). -/
lemma l_coord_ge_two {W_axis Λ0 : ℝ} (hW : (1 / 2 : ℝ) ≤ W_axis) (hΛ : 0 ≤ Λ0) :
    (2 : ℝ) ≤ l_coord W_axis Λ0 := by
  unfold l_coord
  have hWpos : 0 < W_axis := by linarith
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (Λ0 + 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h4W : (2 : ℝ) ≤ 4 * W_axis := by linarith
  have harg : (4 : ℝ) ≤ 4 * W_axis * Real.sqrt (Λ0 + 4) := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ (4 * W_axis) * Real.sqrt (Λ0 + 4) :=
        mul_le_mul h4W hsqrt (by norm_num) (by linarith)
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    have h22 : Real.logb 2 (2 : ℝ) = 1 := by
      rw [Real.logb, div_self (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
    rw [h22]
    norm_num
  calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := hlog4.symm
    _ ≤ Real.logb 2 (4 * W_axis * Real.sqrt (Λ0 + 4)) :=
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) harg

/-- In the Paper 25 regime the strip half-width satisfies `b_L ≤ 6/5`. -/
lemma b_L_le_six_fifths {W_axis Λ0 : ℝ} (hW : (1 / 2 : ℝ) ≤ W_axis) (hΛ : 0 ≤ Λ0) :
    b_L W_axis Λ0 ≤ 6 / 5 := by
  unfold b_L
  have hl : (2 : ℝ) ≤ l_coord W_axis Λ0 := l_coord_ge_two hW hΛ
  have hlpos : 0 < l_coord W_axis Λ0 := l_coord_pos hW hΛ
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenpos : 0 < 2 * l_coord W_axis Λ0 * Real.log 2 :=
    mul_pos (mul_pos (by norm_num) hlpos) hlog
  rw [div_le_iff₀ hdenpos]
  have hlog_gt : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have hprod0 : (2 : ℝ) * 0.6931471803 ≤ l_coord W_axis Λ0 * Real.log 2 :=
    mul_le_mul hl hlog_gt (by norm_num) (by linarith)
  have hprod : (2 : ℝ) * (2 * 0.6931471803) ≤ 2 * l_coord W_axis Λ0 * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_left hprod0 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 6 / 5)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [hmul, hpi_lt]

lemma b_L_le_six_fifths_scalar {B Λ0 : ℝ} (hB : (1 / 2 : ℝ) ≤ B) (hΛ : 0 ≤ Λ0) :
    b_L B Λ0 ≤ 6 / 5 :=
  b_L_le_six_fifths hB hΛ

lemma b_L_le_six_fifths_theta {L_tate Λ0 : ℝ} (hL : 0 ≤ L_tate) (hΛ : 0 ≤ Λ0) :
    b_L (2 * L_tate + 1) Λ0 ≤ 6 / 5 :=
  b_L_le_six_fifths (by linarith) hΛ

/-! ## 2. Bernstein ellipse, horizontal strip, and the `z = cos w` bridge -/

/-- Major semi-axis `(ρ + ρ⁻¹)/2` of the Bernstein ellipse with parameter `ρ`. -/
def ellipseA (ρ : ℝ) : ℝ := (ρ + ρ⁻¹) / 2

/-- Minor semi-axis `(ρ - ρ⁻¹)/2` of the Bernstein ellipse with parameter `ρ`. -/
def ellipseB (ρ : ℝ) : ℝ := (ρ - ρ⁻¹) / 2

lemma ellipseA_one : ellipseA 1 = 1 := by
  unfold ellipseA
  norm_num

lemma ellipseB_one : ellipseB 1 = 0 := by
  unfold ellipseB
  norm_num

lemma ellipseA_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < ellipseA ρ := by
  unfold ellipseA
  have hρpos : 0 < ρ := by linarith
  have hinvpos : 0 < ρ⁻¹ := inv_pos.mpr hρpos
  exact div_pos (add_pos hρpos hinvpos) two_pos

lemma ellipseB_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < ellipseB ρ := by
  unfold ellipseB
  have hρpos : 0 < ρ := by linarith
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  linarith

/-- For `ρ > 1`: `ellipseA ρ > ellipseB ρ > 0`. -/
theorem ellipseA_gt_ellipseB_pos {ρ : ℝ} (hρ : 1 < ρ) :
    0 < ellipseB ρ ∧ ellipseB ρ < ellipseA ρ := by
  refine ⟨ellipseB_pos hρ, ?_⟩
  unfold ellipseA ellipseB
  have hρpos : 0 < ρ := by linarith
  have hinvpos : 0 < ρ⁻¹ := inv_pos.mpr hρpos
  linarith

lemma ellipseA_ne_zero {ρ : ℝ} (hρ : 1 < ρ) : ellipseA ρ ≠ 0 :=
  ne_of_gt (ellipseA_pos hρ)

lemma ellipseB_ne_zero {ρ : ℝ} (hρ : 1 < ρ) : ellipseB ρ ≠ 0 :=
  ne_of_gt (ellipseB_pos hρ)

lemma ellipseA_exp (u : ℝ) : ellipseA (Real.exp u) = Real.cosh u := by
  unfold ellipseA
  rw [Real.cosh_eq, Real.exp_neg]

lemma ellipseB_exp (u : ℝ) : ellipseB (Real.exp u) = Real.sinh u := by
  unfold ellipseB
  rw [Real.sinh_eq, Real.exp_neg]

/-- Parametrization of the Bernstein ellipse `E_ρ`. -/
def bernsteinParam (ρ θ : ℝ) : ℂ :=
  ((ellipseA ρ * Real.cos θ : ℝ) : ℂ) + ((ellipseB ρ * Real.sin θ : ℝ) : ℂ) * Complex.I

/-- The Bernstein ellipse `E_ρ` as the image of the circle of radius `ρ`
under the Joukowsky map (equivalently, the range of `bernsteinParam`). -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ :=
  Set.range (bernsteinParam ρ)

/-- The positive-parameter (`ρ > 1`) Bernstein ellipse in quadratic-form
coordinates `(x / a)² + (y / b)² = 1`, where `a = ellipseA ρ > b = ellipseB ρ > 0`. -/
def bernsteinEllipsePos (ρ : ℝ) (_hρ : 1 < ρ) : Set ℂ :=
  {z : ℂ | (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 = 1}

/-- Open Bernstein-ellipse interior. The `0 < ellipseB ρ` guard makes the
degenerate case `ρ = 1` (where `ellipseB 1 = 0`) genuinely empty instead of
relying on Lean's `x / 0 = 0` convention. -/
def bernsteinInterior (ρ : ℝ) : Set ℂ :=
  {z : ℂ | 0 < ellipseB ρ ∧ (z.re / ellipseA ρ) ^ 2 + (z.im / ellipseB ρ) ^ 2 < 1}

/-- Horizontal strip `S_u = {w ∈ ℂ : |Im w| < u}`. -/
def horizontalStrip (u : ℝ) : Set ℂ :=
  {w : ℂ | |w.im| < u}

lemma ellipseA_mem_bernsteinEllipsePos (ρ : ℝ) (hρ : 1 < ρ) :
    ((ellipseA ρ : ℝ) : ℂ) ∈ bernsteinEllipsePos ρ hρ := by
  unfold bernsteinEllipsePos
  simp only [Set.mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im]
  have hA : ellipseA ρ ≠ 0 := ellipseA_ne_zero hρ
  simp [hA]

lemma bernsteinEllipsePos_nonempty (ρ : ℝ) (hρ : 1 < ρ) :
    (bernsteinEllipsePos ρ hρ).Nonempty :=
  ⟨((ellipseA ρ : ℝ) : ℂ), ellipseA_mem_bernsteinEllipsePos ρ hρ⟩

lemma bernsteinInterior_one_eq_empty : bernsteinInterior 1 = ∅ := by
  ext z
  simp [bernsteinInterior, ellipseB_one]

lemma bernsteinParam_one (θ : ℝ) : bernsteinParam 1 θ = (Real.cos θ : ℂ) := by
  simp [bernsteinParam, ellipseA, ellipseB]

/-- At `ρ = 1`, `ellipseB 1 = 0` and the parametrization collapses onto the
real interval `[-1, 1]`; the open interior is empty. -/
theorem bernsteinEllipse_one_is_interval :
    ellipseB 1 = 0 ∧ (∀ θ : ℝ, bernsteinParam 1 θ = (Real.cos θ : ℂ)) ∧
      bernsteinEllipse 1 = {z : ℂ | z.im = 0 ∧ -1 ≤ z.re ∧ z.re ≤ 1} ∧
      bernsteinInterior 1 = ∅ := by
  refine ⟨ellipseB_one, bernsteinParam_one, ?_, bernsteinInterior_one_eq_empty⟩
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    rw [bernsteinParam_one]
    refine ⟨by simp, ?_, ?_⟩
    · simpa [Complex.cos_ofReal_re] using Real.neg_one_le_cos θ
    · simpa [Complex.cos_ofReal_re] using Real.cos_le_one θ
  · rintro ⟨him, h1, h2⟩
    refine ⟨Real.arccos z.re, ?_⟩
    rw [bernsteinParam_one, Real.cos_arccos h1 h2]
    apply Complex.ext
    · simp
    · simp [him]

/-- `2π`-periodicity of the complex cosine. -/
lemma cos_add_two_pi (w : ℂ) :
    Complex.cos (w + ((2 * Real.pi : ℝ) : ℂ)) = Complex.cos w := by
  rw [Complex.cos_add]
  have hcos : Complex.cos ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_cos, Real.cos_two_pi, Complex.ofReal_one]
  have hsin : Complex.sin ((2 * Real.pi : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sin, Real.sin_two_pi, Complex.ofReal_zero]
  rw [hcos, hsin]
  ring

/-- Real part of `cos w` in Cartesian coordinates. -/
lemma cos_re_eq (w : ℂ) :
    (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
  rw [Complex.cos_eq]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.sinh_ofReal_re,
    Complex.sinh_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Imaginary part of `cos w` in Cartesian coordinates. -/
lemma cos_im_eq (w : ℂ) :
    (Complex.cos w).im = -(Real.sin w.re * Real.sinh w.im) := by
  rw [Complex.cos_eq]
  simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.sinh_ofReal_re,
    Complex.sinh_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The parametrized ellipse `E_{e^u}` has semi-axes `cosh u` and `sinh u`. -/
lemma bernsteinParam_exp (u x : ℝ) :
    bernsteinParam (Real.exp u) x =
      ((Real.cos x * Real.cosh u : ℝ) : ℂ) + ((Real.sin x * Real.sinh u : ℝ) : ℂ) * Complex.I := by
  unfold bernsteinParam
  rw [ellipseA_exp, ellipseB_exp, mul_comm (Real.cosh u) (Real.cos x),
    mul_comm (Real.sinh u) (Real.sin x)]

/-- **`z = cos w` maps the open strip `|Im w| < u` into the open Bernstein
ellipse interior** `E_{e^u}`:
`(cos x cosh y / cosh u)² + (sin x sinh y / sinh u)² < cos² x + sin² x = 1`. -/
theorem cos_maps_strip_into_bernsteinInterior {u : ℝ} (hu : 0 < u) {w : ℂ}
    (hw : w ∈ horizontalStrip u) :
    Complex.cos w ∈ bernsteinInterior (Real.exp u) := by
  simp only [horizontalStrip, Set.mem_setOf_eq] at hw
  have hBu : ellipseB (Real.exp u) = Real.sinh u := ellipseB_exp u
  have hAu : ellipseA (Real.exp u) = Real.cosh u := ellipseA_exp u
  have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hcu : 0 < Real.cosh u := Real.cosh_pos u
  simp only [bernsteinInterior, Set.mem_setOf_eq]
  refine ⟨?_, ?_⟩
  · rw [hBu]
    exact hsu
  · rw [cos_re_eq, cos_im_eq, hAu, hBu]
    have hy := abs_lt.mp hw
    have hch_lt : Real.cosh w.im < Real.cosh u := by
      rw [Real.cosh_lt_cosh, abs_of_pos hu]
      exact hw
    have hsh_lt : |Real.sinh w.im| < Real.sinh u := by
      rw [abs_lt]
      constructor
      · have h := Real.sinh_lt_sinh.mpr hy.1
        simpa [Real.sinh_neg] using h
      · exact Real.sinh_lt_sinh.mpr hy.2
    have hcu_ne : Real.cosh u ≠ 0 := ne_of_gt hcu
    have hsu_ne : Real.sinh u ≠ 0 := ne_of_gt hsu
    have hch_pos : 0 < Real.cosh w.im := Real.cosh_pos w.im
    have hA : (Real.cosh w.im / Real.cosh u) ^ 2 < 1 := by
      have h1 : Real.cosh w.im / Real.cosh u < 1 := (div_lt_one hcu).mpr hch_lt
      have h0 : 0 ≤ Real.cosh w.im / Real.cosh u := le_of_lt (div_pos hch_pos hcu)
      exact pow_lt_one₀ h0 h1 (by norm_num : (2 : ℕ) ≠ 0)
    have hB : (Real.sinh w.im / Real.sinh u) ^ 2 < 1 := by
      have h1 : |Real.sinh w.im / Real.sinh u| < 1 := by
        rw [abs_div, abs_of_pos hsu]
        exact (div_lt_one hsu).mpr hsh_lt
      exact (sq_lt_one_iff_abs_lt_one _).mpr h1
    have hEQ :
        (Real.cos w.re * Real.cosh w.im / Real.cosh u) ^ 2 +
          (-(Real.sin w.re * Real.sinh w.im) / Real.sinh u) ^ 2
        = Real.cos w.re ^ 2 * (Real.cosh w.im / Real.cosh u) ^ 2
          + Real.sin w.re ^ 2 * (Real.sinh w.im / Real.sinh u) ^ 2 := by
      field_simp [hcu_ne, hsu_ne]
    rw [hEQ]
    have hsc := Real.sin_sq_add_cos_sq w.re
    by_cases hc : Real.cos w.re = 0
    · have hsx : Real.sin w.re ^ 2 = 1 := by
        simpa [hc] using hsc
      rw [hc, hsx]
      simpa using hB
    · have hcpos : 0 < Real.cos w.re ^ 2 := sq_pos_of_ne_zero hc
      have hA' : Real.cos w.re ^ 2 * (Real.cosh w.im / Real.cosh u) ^ 2
          < Real.cos w.re ^ 2 := by
        simpa using mul_lt_mul_of_pos_left hA hcpos
      have hB' : Real.sin w.re ^ 2 * (Real.sinh w.im / Real.sinh u) ^ 2
          ≤ Real.sin w.re ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left (le_of_lt hB) (sq_nonneg (Real.sin w.re))
      nlinarith [hsc, hA', hB']

/-- **`z = cos w` maps the strip boundary `|Im w| = u` onto the Bernstein ellipse
`E_{e^u}`.** -/
theorem cos_maps_strip_boundary_to_ellipse {u : ℝ} {w : ℂ}
    (h : w.im = u ∨ w.im = -u) :
    Complex.cos w ∈ bernsteinEllipse (Real.exp u) := by
  rcases h with h | h
  · refine ⟨-w.re, ?_⟩
    rw [bernsteinParam_exp, Real.cos_neg, Real.sin_neg]
    apply Complex.ext
    · rw [cos_re_eq, h]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    · rw [cos_im_eq, h]
      simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
  · refine ⟨w.re, ?_⟩
    apply Complex.ext
    · rw [bernsteinParam_exp, cos_re_eq, h, Real.cosh_neg]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    · rw [bernsteinParam_exp, cos_im_eq, h, Real.sinh_neg]
      simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im]
      ring

/-- The same boundary image, stated in the quadratic-form ellipse
`bernsteinEllipsePos (exp u)` for `u > 0`. -/
theorem cos_maps_strip_boundary_to_ellipsePos {u : ℝ} (hu : 0 < u) {w : ℂ}
    (h : w.im = u ∨ w.im = -u) :
    Complex.cos w ∈ bernsteinEllipsePos (Real.exp u) (Real.one_lt_exp_iff.mpr hu) := by
  unfold bernsteinEllipsePos
  simp only [Set.mem_setOf_eq]
  rw [cos_re_eq, cos_im_eq, ellipseA_exp, ellipseB_exp]
  have hcu : Real.cosh u ≠ 0 := ne_of_gt (Real.cosh_pos u)
  have hsu : Real.sinh u ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hu)
  rcases h with h | h
  · rw [h]
    have e1 : Real.cos w.re * Real.cosh u / Real.cosh u = Real.cos w.re := by
      field_simp [hcu]
    have e2 : -(Real.sin w.re * Real.sinh u) / Real.sinh u = -Real.sin w.re := by
      field_simp [hsu]
    rw [e1, e2, neg_sq, add_comm]
    exact Real.sin_sq_add_cos_sq w.re
  · rw [h, Real.cosh_neg, Real.sinh_neg]
    have e1 : Real.cos w.re * Real.cosh u / Real.cosh u = Real.cos w.re := by
      field_simp [hcu]
    have e2 : -(Real.sin w.re * -Real.sinh u) / Real.sinh u = Real.sin w.re := by
      field_simp [hsu]
    rw [e1, e2, add_comm]
    exact Real.sin_sq_add_cos_sq w.re

/-! ## 3. Hale–Trefethen conformal-strip modulus inequality -/

/-- Hale–Trefethen lower bound for the conformal modulus
`ln ρ_conf = (π/2) K'(k)/K(k)` of a strip of half-width `b`. -/
def haleTrefethenLB (b : ℝ) : ℝ :=
  (Real.pi / 2) * b / (1 + (2 * Real.log 2 / Real.pi) * b)

lemma haleTrefethenLB_pos {b : ℝ} (hb : 0 < b) : 0 < haleTrefethenLB b := by
  unfold haleTrefethenLB
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < 2 * Real.log 2 / Real.pi := div_pos (mul_pos two_pos hlog) hpi
  have hnum : 0 < (Real.pi / 2) * b := mul_pos (div_pos hpi two_pos) hb
  have hden : 0 < 1 + (2 * Real.log 2 / Real.pi) * b := by
    have := mul_pos hc hb
    linarith
  exact div_pos hnum hden

/-- `haleTrefethenLB` is strictly below its `b → ∞` limit `π² / (4 log 2)`. -/
lemma haleTrefethenLB_lt_limit {b : ℝ} (hb : 0 < b) :
    haleTrefethenLB b < Real.pi ^ 2 / (4 * Real.log 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < Real.pi / 2 := div_pos hpi two_pos
  have hk : 0 < 2 * Real.log 2 / Real.pi := div_pos (mul_pos two_pos hlog) hpi
  have hkb : 0 < (2 * Real.log 2 / Real.pi) * b := mul_pos hk hb
  have hdenpos : 0 < 1 + (2 * Real.log 2 / Real.pi) * b := by linarith
  have hnum : 0 < (Real.pi / 2) * b := mul_pos hC hb
  have hlt : (Real.pi / 2) * b / (1 + (2 * Real.log 2 / Real.pi) * b) <
      (Real.pi / 2) * b / ((2 * Real.log 2 / Real.pi) * b) := by
    rw [div_lt_div_iff_of_pos_left hnum hdenpos hkb]
    linarith
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt hlog
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have heq : (Real.pi / 2) * b / ((2 * Real.log 2 / Real.pi) * b) =
      Real.pi ^ 2 / (4 * Real.log 2) := by
    field_simp [hpi_ne, hlog_ne, hb_ne]
    ring
  unfold haleTrefethenLB
  rw [heq] at hlt
  exact hlt

lemma haleTrefethenLB_lt_of_lt {b1 b2 : ℝ} (hb1 : 0 < b1) (h : b1 < b2) :
    haleTrefethenLB b1 < haleTrefethenLB b2 := by
  have hb2 : 0 < b2 := lt_trans hb1 h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < 2 * Real.log 2 / Real.pi := div_pos (mul_pos two_pos hlog) hpi
  have hC : 0 < Real.pi / 2 := div_pos hpi two_pos
  have hd1 : 0 < 1 + (2 * Real.log 2 / Real.pi) * b1 := by
    have := mul_pos hk hb1
    linarith
  have hd2 : 0 < 1 + (2 * Real.log 2 / Real.pi) * b2 := by
    have := mul_pos hk hb2
    linarith
  unfold haleTrefethenLB
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff : (Real.pi / 2) * b2 * (1 + (2 * Real.log 2 / Real.pi) * b1) -
      (Real.pi / 2) * b1 * (1 + (2 * Real.log 2 / Real.pi) * b2)
      = (Real.pi / 2) * (b2 - b1) := by ring
  have hpos : 0 < (Real.pi / 2) * (b2 - b1) := mul_pos hC (by linarith)
  linarith

lemma haleTrefethenLB_strictMonoOn :
    StrictMonoOn haleTrefethenLB (Set.Ioi 0) := by
  intro b1 hb1 b2 _ hlt
  exact haleTrefethenLB_lt_of_lt hb1 hlt

/-- Positivity, upper limit bound and monotonicity of `haleTrefethenLB`. -/
theorem hale_trefethen_pos_and_monotone {b : ℝ} (hb : 0 < b) :
    0 < haleTrefethenLB b ∧ haleTrefethenLB b < Real.pi ^ 2 / (4 * Real.log 2) ∧
      ∀ b' : ℝ, b < b' → haleTrefethenLB b < haleTrefethenLB b' :=
  ⟨haleTrefethenLB_pos hb, haleTrefethenLB_lt_limit hb,
    fun _ hb' => haleTrefethenLB_lt_of_lt hb hb'⟩

/-- Exact algebraic identity for the conformal-modulus chain:
`π² / (4 (π/(4b) + log 2)) = π b / (1 + (4 log 2 / π) b)`. -/
lemma hale_trefethen_ratio_eq {b : ℝ} (hb : b ≠ 0) :
    Real.pi ^ 2 / (4 * (Real.pi / (4 * b) + Real.log 2)) =
      Real.pi * b / (1 + (4 * Real.log 2 / Real.pi) * b) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlog_ne : Real.log 2 ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  field_simp [hb, hpi_ne, hlog_ne]

/-- Strict algebraic improvement: for all `b > 0`,
`haleTrefethenLB b < π b / (1 + (4 log 2 / π) b)`. -/
lemma hale_trefethen_algebra_strict {b : ℝ} (hb : 0 < b) :
    haleTrefethenLB b < Real.pi * b / (1 + (4 * Real.log 2 / Real.pi) * b) := by
  unfold haleTrefethenLB
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc2 : 0 < 2 * Real.log 2 / Real.pi := div_pos (mul_pos two_pos hlog) hpi
  have hc4 : 0 < 4 * Real.log 2 / Real.pi := div_pos (mul_pos (by norm_num) hlog) hpi
  have hden1 : 0 < 1 + (2 * Real.log 2 / Real.pi) * b := by
    have := mul_pos hc2 hb
    linarith
  have hden2 : 0 < 1 + (4 * Real.log 2 / Real.pi) * b := by
    have := mul_pos hc4 hb
    linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  have hkey : (Real.pi / 2) * b * (1 + (4 * Real.log 2 / Real.pi) * b) +
      (Real.pi / 2) * b
      = Real.pi * b * (1 + (2 * Real.log 2 / Real.pi) * b) := by
    field_simp [Real.pi_ne_zero]
    ring
  have hpos : 0 < (Real.pi / 2) * b := mul_pos (div_pos hpi two_pos) hb
  linarith

/-- **Hale–Trefethen modulus lower bound (exact algebra):** if the conformal
modulus ratio `r > 0` satisfies `r ≤ (2/π)(π/(4b) + log 2)`, then
`(π/2)/r > haleTrefethenLB b`. -/
theorem hale_trefethen_modulus_lower_bound {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (h : r ≤ (2 / Real.pi) * (Real.pi / (4 * b) + Real.log 2)) :
    haleTrefethenLB b < (Real.pi / 2) / r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : 0 < Real.pi / (4 * b) + Real.log 2 := by
    have h1 : 0 < Real.pi / (4 * b) := div_pos hpi (mul_pos (by norm_num) hb)
    linarith
  have hX : 0 < (2 / Real.pi) * (Real.pi / (4 * b) + Real.log 2) :=
    mul_pos (div_pos two_pos hpi) hS
  have hinv : (1 : ℝ) / ((2 / Real.pi) * (Real.pi / (4 * b) + Real.log 2)) ≤ 1 / r :=
    one_div_le_one_div_of_le hr h
  have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt (div_pos hpi two_pos))
  have hEq1 : (Real.pi / 2) *
        (1 / ((2 / Real.pi) * (Real.pi / (4 * b) + Real.log 2)))
      = Real.pi ^ 2 / (4 * (Real.pi / (4 * b) + Real.log 2)) := by
    field_simp [Real.pi_ne_zero]
    ring
  have hEq2 : (Real.pi / 2) * (1 / r) = (Real.pi / 2) / r := by ring
  have h1 : Real.pi ^ 2 / (4 * (Real.pi / (4 * b) + Real.log 2)) ≤ (Real.pi / 2) / r := by
    rw [← hEq1, ← hEq2]
    exact hmul
  have h2 : haleTrefethenLB b <
      Real.pi ^ 2 / (4 * (Real.pi / (4 * b) + Real.log 2)) := by
    rw [hale_trefethen_ratio_eq (ne_of_gt hb)]
    exact hale_trefethen_algebra_strict hb
  linarith

/-- **Hale–Trefethen reduction lemma.** If the strip-modulus ratio
`r = K(tanh u) / K'(tanh u)` obeys the classical integral-comparison bound
`r ≤ (2/π)(u + log 2)`, then `(π/2)/r > haleTrefethenLB (π/(4u))`.
(The integral comparison itself requires complete elliptic integrals `K`, which
Mathlib4 `v4.36.0` does not provide; this lemma is the exact algebraic
reduction.) -/
theorem hale_trefethen_of_ellipK_ratio_le {u r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (h : r ≤ (2 / Real.pi) * (u + Real.log 2)) :
    haleTrefethenLB (Real.pi / (4 * u)) < (Real.pi / 2) / r := by
  have hb : 0 < Real.pi / (4 * u) :=
    div_pos Real.pi_pos (mul_pos (by norm_num) hu)
  refine hale_trefethen_modulus_lower_bound hb hr ?_
  have hS : Real.pi / (4 * (Real.pi / (4 * u))) = u := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hu_ne : u ≠ 0 := ne_of_gt hu
    field_simp [hpi_ne, hu_ne]
  rwa [hS]

/-- `arsinh b < b` for `b > 0`. -/
lemma arsinh_lt_self {b : ℝ} (hb : 0 < b) : Real.arsinh b < b := by
  have h : b < Real.sinh b := Real.self_lt_sinh_iff.mpr hb
  have h' := (Real.arsinh_lt_arsinh (x := b) (y := Real.sinh b)).mpr h
  rwa [Real.arsinh_sinh] at h'

/-- `b < haleTrefethenLB b` for `0 < b ≤ 6/5` (using
`1 + (12/5) log 2 / π < π/2`). -/
lemma self_lt_haleTrefethenLB {b : ℝ} (hb0 : 0 < b) (hb : b ≤ 6 / 5) :
    b < haleTrefethenLB b := by
  unfold haleTrefethenLB
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < 2 * Real.log 2 / Real.pi := div_pos (mul_pos two_pos hlog) hpi
  have hden : 0 < 1 + (2 * Real.log 2 / Real.pi) * b := by
    have := mul_pos hk hb0
    linarith
  rw [lt_div_iff₀ hden]
  rw [mul_comm b (1 + (2 * Real.log 2 / Real.pi) * b)]
  refine (mul_lt_mul_iff_left₀ hb0).mpr ?_
  have hkb : (2 * Real.log 2 / Real.pi) * b ≤ (2 * Real.log 2 / Real.pi) * (6 / 5) :=
    mul_le_mul_of_nonneg_left hb (le_of_lt hk)
  have hbound : (2 * Real.log 2 / Real.pi) * (6 / 5) < Real.pi / 2 - 1 := by
    have hlog_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq : (3.14 : ℝ) * 3.14 < Real.pi * Real.pi :=
      mul_lt_mul hpi_gt (le_of_lt hpi_gt) (by norm_num) (by linarith)
    have h12 : (2 * Real.log 2 / Real.pi) * (6 / 5) = (12 * Real.log 2) / (5 * Real.pi) := by
      field_simp [hpi_ne]
      ring
    rw [h12, div_lt_iff₀ (mul_pos (by norm_num) hpi)]
    nlinarith [hlog_lt, hpi_gt, hpi_lt, hsq]
  linarith

/-- **Conformal modulus beats the naive inscribed-ellipse (`arsinh`) bound**
for `0 < b ≤ 6/5`, in particular for every Paper 25 `b_L`. -/
theorem arsinh_lt_haleTrefethenLB_of_le {b : ℝ} (hb0 : 0 < b) (hb : b ≤ 6 / 5) :
    Real.arsinh b < haleTrefethenLB b :=
  lt_trans (arsinh_lt_self hb0) (self_lt_haleTrefethenLB hb0 hb)

theorem arsinh_lt_haleTrefethenLB_bL {W_axis Λ0 : ℝ}
    (hW : (1 / 2 : ℝ) ≤ W_axis) (hΛ : 0 ≤ Λ0) :
    Real.arsinh (b_L W_axis Λ0) < haleTrefethenLB (b_L W_axis Λ0) :=
  arsinh_lt_haleTrefethenLB_of_le (b_L_pos hW hΛ) (b_L_le_six_fifths hW hΛ)

theorem arsinh_lt_haleTrefethenLB_bL_scalar {B Λ0 : ℝ}
    (hB : (1 / 2 : ℝ) ≤ B) (hΛ : 0 ≤ Λ0) :
    Real.arsinh (b_L B Λ0) < haleTrefethenLB (b_L B Λ0) :=
  arsinh_lt_haleTrefethenLB_bL hB hΛ

theorem arsinh_lt_haleTrefethenLB_bL_theta {L_tate Λ0 : ℝ}
    (hL : 0 ≤ L_tate) (hΛ : 0 ≤ Λ0) :
    Real.arsinh (b_L (2 * L_tate + 1) Λ0) < haleTrefethenLB (b_L (2 * L_tate + 1) Λ0) :=
  arsinh_lt_haleTrefethenLB_bL (by linarith) hΛ

/-- The inequality `arsinh b < haleTrefethenLB b` is **not global**: at `b = 100`
we have `haleTrefethenLB 100 < 4 < arsinh 100`. -/
theorem not_arsinh_lt_haleTrefethenLB_at_hundred :
    ¬ (Real.arsinh 100 < haleTrefethenLB 100) := by
  have hexp4 : Real.exp 4 < 100 := by
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [h1]
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h0 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have h4 : Real.exp 1 ^ 4 < (3 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h3 h0 (by norm_num : (4 : ℕ) ≠ 0)
    norm_num at h4
    linarith
  have hsinh4 : Real.sinh 4 < 100 := by
    rw [Real.sinh_eq]
    have hpos : 0 < Real.exp (-4) := Real.exp_pos (-4)
    linarith
  have harsinh : (4 : ℝ) < Real.arsinh 100 := by
    have h := (Real.arsinh_lt_arsinh (x := Real.sinh 4) (y := 100)).mpr hsinh4
    rwa [Real.arsinh_sinh] at h
  have hhale : haleTrefethenLB 100 < 4 := by
    have hlim := haleTrefethenLB_lt_limit (by norm_num : (0 : ℝ) < 100)
    have hπ2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by
      have hpos : 0 < Real.pi := Real.pi_pos
      have hlt : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith
    have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hpos2 : 0 < 4 * Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hratio : Real.pi ^ 2 / (4 * Real.log 2) < 4 := by
      rw [div_lt_iff₀ hpos2]
      nlinarith [hπ2, hlog]
    linarith
  linarith

/-! ## 4. Paper 25 Gaussian window, Fourier integrand, and strip bounds -/

/-- Paper 25 rescaled 1D Gaussian-envelope window `exp(-z² / (2σ²))`. -/
def paper25GaussWindow (σ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z ^ 2) / (2 * (σ : ℂ) ^ 2))

/-- Closed-form Fourier transform of `paper25GaussWindow σ`:
`√(2π) σ exp(-σ² ξ² / 2)`. -/
def paper25GaussFourier (σ : ℝ) (ξ : ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) * Complex.exp (-((σ : ℂ) ^ 2) * ξ ^ 2 / 2)

/-- Shifted Gaussian window `exp(-a (z - t)²)` (`a > 0`, `t ∈ ℝ`). -/
def paper25GaussShifted (a t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * (z - (t : ℂ)) ^ 2)

/-- Modulated Gaussian window `exp(-a (z - t)² + i k z)`. -/
def paper25GaussModulated (a t k : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * (z - (t : ℂ)) ^ 2 + (k : ℂ) * Complex.I * z)

/-- Explicit entire surrogate for the `erfc`/error-function kernel
`1 - exp(-a z²)` (Mathlib4 `v4.36.0` has no `Complex.erf`/`erfc`). -/
def paper25GaussErfcKernel (a : ℝ) (z : ℂ) : ℂ :=
  1 - Complex.exp (-(a : ℂ) * z ^ 2)

lemma norm_paper25GaussWindow (σ : ℝ) (z : ℂ) :
    ‖paper25GaussWindow σ z‖ = Real.exp ((z.im ^ 2 - z.re ^ 2) / (2 * σ ^ 2)) := by
  unfold paper25GaussWindow
  rw [Complex.norm_exp]
  congr 1
  have hrew : -(z ^ 2) / (2 * (σ : ℂ) ^ 2) =
      (((-(1 / (2 * σ ^ 2)) : ℝ)) : ℂ) * z ^ 2 := by
    push_cast
    ring
  rw [hrew, Complex.re_ofReal_mul, sq (z : ℂ), Complex.mul_re]
  ring

lemma norm_paper25GaussShifted (a t : ℝ) (z : ℂ) :
    ‖paper25GaussShifted a t z‖ =
      Real.exp (a * (z.im ^ 2 - (z.re - t) ^ 2)) := by
  unfold paper25GaussShifted
  rw [Complex.norm_exp]
  congr 1
  have hneg : -(a : ℂ) = ((-a : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg]
  rw [hneg, Complex.re_ofReal_mul]
  have hsq : ((z - (t : ℂ)) ^ 2).re = (z.re - t) ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    simp
    ring
  rw [hsq]
  ring

lemma norm_paper25GaussModulated (a t k : ℝ) (z : ℂ) :
    ‖paper25GaussModulated a t k z‖ =
      Real.exp (a * (z.im ^ 2 - (z.re - t) ^ 2) - k * z.im) := by
  unfold paper25GaussModulated
  rw [Complex.norm_exp]
  congr 1
  have hneg : -(a : ℂ) = ((-a : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg]
  have hsplit : -(a : ℂ) * (z - (t : ℂ)) ^ 2 + (k : ℂ) * Complex.I * z =
      ((-a : ℝ) : ℂ) * (z - (t : ℂ)) ^ 2 + ((k : ℝ) : ℂ) * (Complex.I * z) := by
    rw [hneg]
    ring
  rw [hsplit, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hsq : ((z - (t : ℂ)) ^ 2).re = (z.re - t) ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    simp
    ring
  have hIz : (Complex.I * z).re = -z.im := by
    rw [Complex.mul_re]
    simp
  rw [hsq, hIz]
  ring

lemma norm_paper25GaussFourier {σ : ℝ} (hσ : 0 < σ) (ξ : ℂ) :
    ‖paper25GaussFourier σ ξ‖ =
      (Real.sqrt (2 * Real.pi) * σ) * Real.exp ((σ ^ 2) * (ξ.im ^ 2 - ξ.re ^ 2) / 2) := by
  unfold paper25GaussFourier
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hspos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hcoef : |Real.sqrt (2 * Real.pi) * σ| = Real.sqrt (2 * Real.pi) * σ :=
    abs_of_pos (mul_pos hspos hσ)
  rw [hcoef, Complex.norm_exp]
  congr 1
  have hrew : -((σ : ℂ) ^ 2) * ξ ^ 2 / 2 =
      (((-(σ ^ 2 / 2)) : ℝ)) * ξ ^ 2 := by
    push_cast
    ring
  rw [hrew, Complex.re_ofReal_mul, sq (ξ : ℂ), Complex.mul_re]
  ring

lemma paper25GaussWindow_eq_shifted (σ : ℝ) (z : ℂ) :
    paper25GaussWindow σ z = paper25GaussShifted (1 / (2 * σ ^ 2)) 0 z := by
  unfold paper25GaussWindow paper25GaussShifted
  congr 1
  push_cast
  ring

lemma paper25GaussShifted_differentiable (a t : ℝ) :
    Differentiable ℂ (paper25GaussShifted a t) := by
  unfold paper25GaussShifted
  fun_prop

lemma paper25GaussWindow_differentiable (σ : ℝ) :
    Differentiable ℂ (paper25GaussWindow σ) := by
  have hfun : paper25GaussWindow σ = paper25GaussShifted (1 / (2 * σ ^ 2)) 0 := by
    funext z
    exact paper25GaussWindow_eq_shifted σ z
  rw [hfun]
  exact paper25GaussShifted_differentiable _ _

lemma paper25GaussWindow_differentiableOn (σ b : ℝ) :
    DifferentiableOn ℂ (paper25GaussWindow σ) (horizontalStrip b) :=
  (paper25GaussWindow_differentiable σ).differentiableOn

lemma paper25GaussFourier_differentiable (σ : ℝ) :
    Differentiable ℂ (paper25GaussFourier σ) := by
  unfold paper25GaussFourier
  fun_prop

lemma paper25GaussErfcKernel_differentiable (a : ℝ) :
    Differentiable ℂ (paper25GaussErfcKernel a) := by
  unfold paper25GaussErfcKernel
  fun_prop

/-- Uniform strip bound for the shifted Gaussian: independent of the shift `t`
and of `Re z`. -/
theorem paper25GaussShifted_strip_bound {a b : ℝ} (ha : 0 < a) {t : ℝ} {z : ℂ}
    (hz : z ∈ horizontalStrip b) :
    ‖paper25GaussShifted a t z‖ ≤ Real.exp (a * b ^ 2) := by
  rw [norm_paper25GaussShifted]
  apply Real.exp_le_exp.mpr
  have hz' : |z.im| < b := hz
  have hy2 : z.im ^ 2 ≤ b ^ 2 := by
    have hb : 0 < b := lt_of_le_of_lt (abs_nonneg z.im) hz'
    have hy : |z.im| ≤ |b| := by
      rw [abs_of_pos hb]
      exact le_of_lt hz'
    exact sq_le_sq.mpr hy
  have h1 : a * (z.im ^ 2 - (z.re - t) ^ 2) ≤ a * z.im ^ 2 := by
    have hx : 0 ≤ (z.re - t) ^ 2 := sq_nonneg _
    have hxa : 0 ≤ a * (z.re - t) ^ 2 := mul_nonneg (le_of_lt ha) hx
    nlinarith [hxa]
  have h2 : a * z.im ^ 2 ≤ a * b ^ 2 := mul_le_mul_of_nonneg_left hy2 (le_of_lt ha)
  linarith

/-- Uniform strip bound for the modulated Gaussian:
`‖exp(-a (z-t)² + i k z)‖ ≤ exp(a b² + |k| b)`, independent of `t` and `Re z`. -/
theorem paper25GaussModulated_strip_bound {a b : ℝ} (ha : 0 < a) {t k : ℝ} {z : ℂ}
    (hz : z ∈ horizontalStrip b) :
    ‖paper25GaussModulated a t k z‖ ≤ Real.exp (a * b ^ 2 + |k| * b) := by
  rw [norm_paper25GaussModulated]
  apply Real.exp_le_exp.mpr
  have hz' : |z.im| < b := hz
  have hb : 0 < b := lt_of_le_of_lt (abs_nonneg z.im) hz'
  have hy2 : z.im ^ 2 ≤ b ^ 2 := by
    have hy : |z.im| ≤ |b| := by
      rw [abs_of_pos hb]
      exact le_of_lt hz'
    exact sq_le_sq.mpr hy
  have hterm : a * (z.im ^ 2 - (z.re - t) ^ 2) ≤ a * b ^ 2 := by
    have hx : 0 ≤ (z.re - t) ^ 2 := sq_nonneg _
    have hle : z.im ^ 2 - (z.re - t) ^ 2 ≤ b ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_left hle (le_of_lt ha)
  have hmod : -k * z.im ≤ |k| * b := by
    have h1 : -(k * z.im) ≤ |k * z.im| := neg_le_abs _
    have h2 : |k * z.im| = |k| * |z.im| := abs_mul k z.im
    have h3 : |k| * |z.im| ≤ |k| * b :=
      mul_le_mul_of_nonneg_left (le_of_lt hz') (abs_nonneg k)
    have h4 : -k * z.im = -(k * z.im) := by ring
    rw [h4]
    linarith
  linarith

/-- Uniform `k`-independent sup bound for the Paper 25 Gaussian window on
`horizontalStrip b`: `‖exp(-z²/(2σ²))‖ ≤ exp(b²/(2σ²))`. -/
theorem paper25GaussWindow_strip_bound {σ b : ℝ} (hσ : 0 < σ) {z : ℂ}
    (hz : z ∈ horizontalStrip b) :
    ‖paper25GaussWindow σ z‖ ≤ Real.exp (b ^ 2 / (2 * σ ^ 2)) := by
  rw [norm_paper25GaussWindow]
  apply Real.exp_le_exp.mpr
  have hz' : |z.im| < b := hz
  have hb : 0 < b := lt_of_le_of_lt (abs_nonneg z.im) hz'
  have hy2 : z.im ^ 2 ≤ b ^ 2 := by
    have hy : |z.im| ≤ |b| := by
      rw [abs_of_pos hb]
      exact le_of_lt hz'
    exact sq_le_sq.mpr hy
  have hnum : z.im ^ 2 - z.re ^ 2 ≤ b ^ 2 := by
    have hx : 0 ≤ z.re ^ 2 := sq_nonneg _
    linarith
  have hden : 0 < 2 * σ ^ 2 := mul_pos two_pos (pow_pos hσ 2)
  rw [div_le_div_iff_of_pos_right hden]
  exact hnum

/-- Paper 25 instantiation: holomorphy of the Gaussian window on the actual
strip `horizontalStrip (b_L W Λ₀)`. -/
theorem paper25GaussWindow_differentiableOn_bL (σ W_axis Λ0 : ℝ) :
    DifferentiableOn ℂ (paper25GaussWindow σ) (horizontalStrip (b_L W_axis Λ0)) :=
  paper25GaussWindow_differentiableOn σ (b_L W_axis Λ0)

/-- Paper 25 instantiation of the uniform strip bound on `horizontalStrip (b_L W Λ₀)`. -/
theorem paper25GaussWindow_strip_bound_bL {σ W_axis Λ0 : ℝ} (hW : (1 / 2 : ℝ) ≤ W_axis)
    (hΛ : 0 ≤ Λ0) (hσ : 0 < σ) {z : ℂ} (hz : z ∈ horizontalStrip (b_L W_axis Λ0)) :
    ‖paper25GaussWindow σ z‖ ≤ Real.exp ((b_L W_axis Λ0) ^ 2 / (2 * σ ^ 2)) :=
  paper25GaussWindow_strip_bound hσ hz

/-- Uniform strip bound for the Fourier integrand `√(2π) σ exp(-σ² ξ²/2)`. -/
theorem paper25GaussFourier_strip_bound {σ b : ℝ} (hσ : 0 < σ) {z : ℂ}
    (hz : z ∈ horizontalStrip b) :
    ‖paper25GaussFourier σ z‖ ≤
      (Real.sqrt (2 * Real.pi) * σ) * Real.exp ((σ ^ 2) * b ^ 2 / 2) := by
  rw [norm_paper25GaussFourier hσ]
  have hspos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hcoef : 0 ≤ Real.sqrt (2 * Real.pi) * σ := le_of_lt (mul_pos hspos hσ)
  apply mul_le_mul_of_nonneg_left _ hcoef
  apply Real.exp_le_exp.mpr
  have hz' : |z.im| < b := hz
  have hb : 0 < b := lt_of_le_of_lt (abs_nonneg z.im) hz'
  have hy2 : z.im ^ 2 ≤ b ^ 2 := by
    have hy : |z.im| ≤ |b| := by
      rw [abs_of_pos hb]
      exact le_of_lt hz'
    exact sq_le_sq.mpr hy
  have hnum : σ ^ 2 * (z.im ^ 2 - z.re ^ 2) ≤ σ ^ 2 * b ^ 2 := by
    have hx : 0 ≤ z.re ^ 2 := sq_nonneg _
    have hle : z.im ^ 2 - z.re ^ 2 ≤ b ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg σ)
  have hdiv := div_le_div_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ 2)
  linarith

/-- Uniform strip bound for the explicit `erfc`-surrogate kernel
`1 - exp(-a z²)`: `‖1 - exp(-a z²)‖ ≤ 1 + exp(a b²)`. -/
theorem paper25GaussErfcKernel_strip_bound {a b : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ horizontalStrip b) :
    ‖paper25GaussErfcKernel a z‖ ≤ 1 + Real.exp (a * b ^ 2) := by
  unfold paper25GaussErfcKernel
  have hsub : ‖(1 : ℂ) - Complex.exp (-(a : ℂ) * z ^ 2)‖ ≤
      1 + ‖Complex.exp (-(a : ℂ) * z ^ 2)‖ := by
    have h := norm_sub_le (1 : ℂ) (Complex.exp (-(a : ℂ) * z ^ 2))
    simpa using h
  have hshift : Complex.exp (-(a : ℂ) * z ^ 2) = paper25GaussShifted a 0 z := by
    unfold paper25GaussShifted
    congr 1; push_cast
    ring
  rw [hshift] at hsub ⊢
  have hb := paper25GaussShifted_strip_bound (a := a) (b := b) ha (t := 0) (z := z) hz
  linarith

/-- Exact growth of the Gaussian window on the imaginary axis:
`‖exp(-(i y)²/(2σ²))‖ = exp(y²/(2σ²))`. -/
theorem paper25GaussWindow_growth_on_imaginary_axis {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    ‖paper25GaussWindow σ ((y : ℂ) * Complex.I)‖ =
      Real.exp (y ^ 2 / (2 * σ ^ 2)) := by
  rw [norm_paper25GaussWindow]
  have hre : ((y : ℂ) * Complex.I).re = 0 := by simp
  have him : ((y : ℂ) * Complex.I).im = y := by simp
  rw [hre, him]
  simp

/-- **The Gaussian window is unbounded on the whole plane `ℂ`** (for every `a > 0`):
along `z = t + i y`, `‖exp(-a (z - t)²)‖ = exp(a y²) → ∞`. -/
theorem paper25GaussShifted_unbounded {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∀ M : ℝ, ∃ z : ℂ, M < ‖paper25GaussShifted a t z‖ := by
  intro M
  have hmax : (0 : ℝ) < max M 1 := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (max M 1) := Real.log_nonneg (le_max_right M 1)
  have hnum : 0 < Real.log (max M 1) + 1 := by linarith
  set y : ℝ := Real.sqrt ((Real.log (max M 1) + 1) / a) with hy
  have hy2 : y ^ 2 = (Real.log (max M 1) + 1) / a := by
    rw [hy, Real.sq_sqrt (le_of_lt (div_pos hnum ha))]
  refine ⟨(t : ℂ) + (y : ℂ) * Complex.I, ?_⟩
  rw [norm_paper25GaussShifted]
  have hre : ((t : ℂ) + (y : ℂ) * Complex.I).re = t := by simp
  have him : ((t : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  have hexp : a * ((((t : ℂ) + (y : ℂ) * Complex.I).im) ^ 2 -
      ((((t : ℂ) + (y : ℂ) * Complex.I).re) - t) ^ 2) =
      Real.log (max M 1) + 1 := by
    rw [hre, him, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, hy2]
    field_simp [ne_of_gt ha]
  have hrew : Real.exp (a * ((((t : ℂ) + (y : ℂ) * Complex.I).im) ^ 2 -
      ((((t : ℂ) + (y : ℂ) * Complex.I).re) - t) ^ 2)) =
      Real.exp (Real.log (max M 1) + 1) := by rw [hexp]
  rw [hrew, Real.exp_add, Real.exp_log hmax]
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hprod : max M 1 < max M 1 * Real.exp 1 := by
    have hpos := Real.exp_pos 1
    nlinarith [he1, hmax]
  linarith [le_max_left M 1]

/-- **Uniform strip boundedness vs. plane unboundedness**: the same window is
uniformly bounded on `horizontalStrip b` and unbounded on `ℂ`. -/
theorem paper25GaussWindow_unbounded {σ : ℝ} (hσ : 0 < σ) :
    ∀ M : ℝ, ∃ z : ℂ, M < ‖paper25GaussWindow σ z‖ := by
  have ha : 0 < 1 / (2 * σ ^ 2) :=
    one_div_pos.mpr (mul_pos two_pos (pow_pos hσ 2))
  intro M
  obtain ⟨z, hz⟩ := paper25GaussShifted_unbounded ha 0 M
  refine ⟨z, ?_⟩
  have hEq : paper25GaussWindow σ z = paper25GaussShifted (1 / (2 * σ ^ 2)) 0 z :=
    paper25GaussWindow_eq_shifted σ z
  rwa [hEq]

/-! ## 5. Exact Complex Error Function (`exp(-w²)` & `exp(-π w²)`) and Oscillatory Fourier Link (`v8`) -/

/-- General complex Gaussian antiderivative `F_a(z) = ∫_0^1 z * exp(-a * (z * t)²) dt = ∫_0^z exp(-a w²) dw`. -/
def complexErfGen (a : ℝ) (z : ℂ) : ℂ :=
  z * ∫ t in (0 : ℝ)..1, Complex.exp (-(a : ℂ) * (z * (t : ℂ)) ^ 2)

/-- Standard complex error function `erf(z) = (2 / √π) ∫_0^z exp(-w²) dw`. -/
def complexErf (z : ℂ) : ℂ :=
  ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * complexErfGen 1 z

/-- Standard complementary complex error function `erfc(z) = 1 - erf(z)`. -/
def complexErfc (z : ℂ) : ℂ :=
  1 - complexErf z

/-- Normalized Paper 25 complex error function `erf_π(z) = 2 ∫_0^z exp(-π w²) dw`. -/
def complexErfPi (z : ℂ) : ℂ :=
  2 * complexErfGen Real.pi z

/-- Normalized Paper 25 complementary error function `erfc_π(z) = 1 - erf_π(z)`. -/
def complexErfcPi (z : ℂ) : ℂ :=
  1 - complexErfPi z

lemma complexErfGen_zero (a : ℝ) : complexErfGen a 0 = 0 := by
  simp [complexErfGen]

lemma complexErf_zero : complexErf 0 = 0 := by
  simp [complexErf, complexErfGen_zero]

lemma complexErfc_zero : complexErfc 0 = 1 := by
  simp [complexErfc, complexErf_zero]

lemma complexErfPi_zero : complexErfPi 0 = 0 := by
  simp [complexErfPi, complexErfGen_zero]

lemma complexErfcPi_zero : complexErfcPi 0 = 1 := by
  simp [complexErfcPi, complexErfPi_zero]

lemma complexErfGen_neg (a : ℝ) (z : ℂ) : complexErfGen a (-z) = -complexErfGen a z := by
  unfold complexErfGen
  have h : (fun t : ℝ => Complex.exp (-(a : ℂ) * (-z * (t : ℂ)) ^ 2)) =
      fun t : ℝ => Complex.exp (-(a : ℂ) * (z * (t : ℂ)) ^ 2) := by
    funext t; congr 1; ring
  rw [h]; ring

lemma complexErf_neg (z : ℂ) : complexErf (-z) = -complexErf z := by
  simp [complexErf, complexErfGen_neg]

lemma complexErfPi_neg (z : ℂ) : complexErfPi (-z) = -complexErfPi z := by
  simp [complexErfPi, complexErfGen_neg]

/-- Exact scaling link `erf_π(z) = erf(√π · z)`. -/
lemma complexErfPi_eq_complexErf (z : ℂ) :
    complexErfPi z = complexErf ((Real.sqrt Real.pi : ℂ) * z) := by
  unfold complexErfPi complexErf complexErfGen
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfun : (fun t : ℝ => Complex.exp (-((1 : ℝ) : ℂ) * (((Real.sqrt Real.pi : ℂ) * z) * (t : ℂ)) ^ 2)) =
      fun t : ℝ => Complex.exp (-(Real.pi : ℂ) * (z * (t : ℂ)) ^ 2) := by
    funext t; congr 1
    have : (((Real.sqrt Real.pi : ℂ) * z) * (t : ℂ)) ^ 2 =
        (Real.pi : ℂ) * (z * (t : ℂ)) ^ 2 := by
      rw [mul_assoc, mul_pow, hsq]
    rw [this]; norm_num
  rw [hfun]
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [hne]

/-- **Exact defining ODE of `complexErfGen`**:
    `d/dz [∫_0^z exp(-a w²) dw] = exp(-a z²)` everywhere on `ℂ`!
    Proved via differentiation under the integral sign + FTC on `t ↦ t * exp(-a z² t²)`. -/
theorem complexErfGen_hasDerivAt (a : ℝ) (z₀ : ℂ) :
    HasDerivAt (complexErfGen a) (Complex.exp (-(a : ℂ) * z₀ ^ 2)) z₀ := by
  let F : ℂ → ℝ → ℂ := fun z t => z * Complex.exp (-(a : ℂ) * (z * (t : ℂ)) ^ 2)
  let F' : ℂ → ℝ → ℂ := fun z t =>
    (1 - 2 * (a : ℂ) * z ^ 2 * (t : ℂ) ^ 2) * Complex.exp (-(a : ℂ) * (z * (t : ℂ)) ^ 2)
  have heq : complexErfGen a = fun z => ∫ t in (0 : ℝ)..1, F z t := by
    funext z
    unfold complexErfGen
    rw [← intervalIntegral.integral_const_mul]
  rw [heq]
  let R : ℝ := ‖z₀‖ + 1
  let B : ℝ := (1 + 2 * |a| * R ^ 2) * Real.exp (|a| * R ^ 2)
  have hF_deriv : ∀ z ∈ Metric.ball z₀ 1, ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    intro z _ t _
    have harg : HasDerivAt (fun w : ℂ => -(a : ℂ) * (w * (t : ℂ)) ^ 2)
        (-(a : ℂ) * (2 * z * (t : ℂ) ^ 2)) z := by
      have h1 : HasDerivAt (fun w : ℂ => w * (t : ℂ)) (t : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (t : ℂ)
      have h2 := h1.pow 2
      have h3 := h2.const_mul (-(a : ℂ))
      exact h3.congr_deriv (by ring)
    have hexp := harg.cexp
    have hmul := (hasDerivAt_id z).mul hexp
    exact hmul.congr_deriv (by dsimp only [F', id_eq]; ring)
  have hbound : ∀ z ∈ Metric.ball z₀ 1, ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖F' z t‖ ≤ B := by
    intro z hz t ht
    have hzR : ‖z‖ ≤ R := by
      have h := Metric.mem_ball.mp hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ := by
            have hlt : ‖z - z₀‖ < 1 := by rwa [← dist_eq_norm]
            linarith
        _ = R := by ring
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨ht.1.le, ht.2⟩
    have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht_mem.1]; exact ht_mem.2
    have h1 : ‖(1 : ℂ) - 2 * (a : ℂ) * z ^ 2 * (t : ℂ) ^ 2‖ ≤ 1 + 2 * |a| * R ^ 2 := by
      calc ‖(1 : ℂ) - 2 * (a : ℂ) * z ^ 2 * (t : ℂ) ^ 2‖
          ≤ ‖(1 : ℂ)‖ + ‖2 * (a : ℂ) * z ^ 2 * (t : ℂ) ^ 2‖ := norm_sub_le _ _
        _ = 1 + 2 * |a| * ‖z‖ ^ 2 * ‖(t : ℂ)‖ ^ 2 := by
            simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 + 2 * |a| * R ^ 2 * 1 ^ 2 := by
            gcongr
        _ = 1 + 2 * |a| * R ^ 2 := by ring
    have h2 : ‖Complex.exp (-(a : ℂ) * (z * (t : ℂ)) ^ 2)‖ ≤ Real.exp (|a| * R ^ 2) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-(a : ℂ) * (z * (t : ℂ)) ^ 2).re ≤ ‖-(a : ℂ) * (z * (t : ℂ)) ^ 2‖ :=
        Complex.re_le_norm _
      refine le_trans hre ?_
      calc ‖-(a : ℂ) * (z * (t : ℂ)) ^ 2‖
          = |a| * (‖z‖ * ‖(t : ℂ)‖) ^ 2 := by
              simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |a| * (R * 1) ^ 2 := by gcongr
        _ = |a| * R ^ 2 := by ring
    simp only [F', norm_mul, B]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hmeas_F : ∀ᶠ z in nhds z₀, MeasureTheory.AEStronglyMeasurable (F z)
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    Filter.Eventually.of_forall fun z => (by fun_prop : Continuous (F z)).aestronglyMeasurable
  have hint_F : IntervalIntegrable (F z₀) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (F z₀)).intervalIntegrable 0 1
  have hmeas_F' : MeasureTheory.AEStronglyMeasurable (F' z₀)
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous (F' z₀)).aestronglyMeasurable
  have hball : Metric.ball z₀ 1 ∈ nhds z₀ := Metric.ball_mem_nhds z₀ one_pos
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := z₀) (a := (0 : ℝ)) (b := 1) (s := Metric.ball z₀ 1)
    (bound := fun _ => B) hball hmeas_F hint_F hmeas_F'
    (Filter.Eventually.of_forall fun t ht z hz => hbound z hz t ht)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht z hz => hF_deriv z hz t ht)
  have hftc : (∫ t in (0 : ℝ)..1, F' z₀ t) = Complex.exp (-(a : ℂ) * z₀ ^ 2) := by
    let G : ℝ → ℂ := fun t => (t : ℂ) * Complex.exp (-(a : ℂ) * (z₀ * (t : ℂ)) ^ 2)
    have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (F' z₀ t) t := by
      intro t _
      have hcast : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have harg : HasDerivAt (fun s : ℝ => -(a : ℂ) * (z₀ * (s : ℂ)) ^ 2)
          (-(a : ℂ) * (2 * z₀ ^ 2 * (t : ℂ))) t := by
        have h1 := hcast.const_mul z₀
        have h2 := h1.pow 2
        have h3 := h2.const_mul (-(a : ℂ))
        convert h3 using 1; ring
      have hmul := hcast.mul harg.cexp
      convert hmul using 1
      simp only [F']; ring
    have hint_F' : IntervalIntegrable (F' z₀) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous (F' z₀)).intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_F'
    simpa [G] using h
  rw [hftc] at hres
  exact hres.2

theorem complexErfGen_differentiable (a : ℝ) : Differentiable ℂ (complexErfGen a) :=
  fun z => (complexErfGen_hasDerivAt a z).differentiableAt

theorem complexErf_hasDerivAt (z : ℂ) :
    HasDerivAt complexErf (((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-(z ^ 2))) z := by
  have h : HasDerivAt (fun w => ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * complexErfGen 1 w)
      (((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-((1 : ℝ) : ℂ) * z ^ 2)) z :=
    (complexErfGen_hasDerivAt 1 z).const_mul ((2 / Real.sqrt Real.pi : ℝ) : ℂ)
  have heq : (fun w => ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * complexErfGen 1 w) = complexErf := rfl
  have hval : ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-((1 : ℝ) : ℂ) * z ^ 2) =
      ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-(z ^ 2)) := by
    congr 2; norm_num
  rwa [heq, hval] at h

theorem complexErfPi_hasDerivAt (z : ℂ) :
    HasDerivAt complexErfPi (2 * Complex.exp (-(Real.pi : ℂ) * z ^ 2)) z := by
  exact (complexErfGen_hasDerivAt Real.pi z).const_mul (2 : ℂ)

theorem complexErf_differentiable : Differentiable ℂ complexErf :=
  fun z => (complexErf_hasDerivAt z).differentiableAt

theorem complexErfc_differentiable : Differentiable ℂ complexErfc :=
  (differentiable_const 1).sub complexErf_differentiable

theorem complexErfPi_differentiable : Differentiable ℂ complexErfPi :=
  fun z => (complexErfPi_hasDerivAt z).differentiableAt

theorem complexErfcPi_differentiable : Differentiable ℂ complexErfcPi :=
  (differentiable_const 1).sub complexErfPi_differentiable

/-- Real-axis bound `‖∫_0^x exp(-a u²) du‖ ≤ √(π / a) / 2` for all `x ∈ ℝ`, `a > 0`. -/
private lemma complexErfGen_real_bound {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ‖complexErfGen a (x : ℂ)‖ ≤ Real.sqrt (Real.pi / a) / 2 := by
  have hreal_eq : complexErfGen a (x : ℂ) =
      ((∫ u in (0 : ℝ)..x, Real.exp (-a * u ^ 2) : ℝ) : ℂ) := by
    let G : ℝ → ℂ := fun u => complexErfGen a (u : ℂ)
    have hG : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt G (((Real.exp (-a * u ^ 2) : ℝ) : ℂ)) u := by
      intro u _
      have hc := (complexErfGen_hasDerivAt a (u : ℂ)).comp u Complex.ofRealCLM.hasDerivAt
      have heq_val : Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2) * (1 : ℂ) =
          ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) := by
        rw [mul_one, Complex.ofReal_exp]
        congr 1; push_cast; rfl
      exact heq_val ▸ hc
    have hint : IntervalIntegrable (fun u : ℝ => ((Real.exp (-a * u ^ 2) : ℝ) : ℂ))
        MeasureTheory.volume 0 x := (by fun_prop : Continuous _).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
    rw [show G 0 = 0 from complexErfGen_zero a, sub_zero] at hftc
    rw [show complexErfGen a (x : ℂ) = G x from rfl, ← hftc]
    exact intervalIntegral.integral_ofReal
  rw [hreal_eq, Complex.norm_real, Real.norm_eq_abs]
  have hint_pos : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-a * u ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  have hhalf : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u ^ 2) = Real.sqrt (Real.pi / a) / 2 := by
    have hfull := integral_gaussian a
    have heven : ∫ u in Set.Iio (0 : ℝ), Real.exp (-a * u ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u ^ 2) := by
      let g : ℝ → ℝ := fun u => if 0 < u then Real.exp (-a * u ^ 2) else 0
      have h := MeasureTheory.Measure.integral_comp_mul_left g (-1 : ℝ)
      have hneg : (∫ u : ℝ, g (-u)) = ∫ u : ℝ, g u := by
        simpa [neg_one_mul] using h
      have h1 : (∫ u : ℝ, g (-u)) =
          ∫ u in Set.Iio (0 : ℝ), Real.exp (-a * u ^ 2) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Iio]
        congr 1; funext u
        by_cases hu : u < 0
        · simp [g, hu, Set.indicator_of_mem]
        · simp [g, hu, Set.indicator_of_notMem]
      have h2 : (∫ u : ℝ, g u) =
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u ^ 2) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
        rfl
      rw [← h1, ← h2]; exact hneg
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun u (h1 : u < 0) (h2 : 0 < u) => not_lt.mpr h1.le h2
    have hsplit : (∫ u : ℝ, Real.exp (-a * u ^ 2)) =
        (∫ u in Set.Iio (0 : ℝ), Real.exp (-a * u ^ 2)) +
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u ^ 2)) := by
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
            hint_pos.integrableOn hint_pos.integrableOn]
      have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) =ᵐ[MeasureTheory.volume] Set.univ := by
        have hne : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
          ext u
          exact ⟨fun h => h.elim (fun h1 => ne_of_lt h1) (fun h2 => (ne_of_gt h2).symm ∘ Eq.symm),
            fun h => lt_or_gt_of_ne h⟩
        rw [hne, MeasureTheory.ae_eq_univ]; simp
      rw [MeasureTheory.setIntegral_congr_set hae, MeasureTheory.setIntegral_univ]
    rw [heven] at hsplit
    linarith
  have hIoc : ∀ r : ℝ, 0 ≤ r → ∫ u in (0 : ℝ)..r, Real.exp (-a * u ^ 2) ≤
      Real.sqrt (Real.pi / a) / 2 := by
    intro r hr
    rw [intervalIntegral.integral_of_le hr, ← hhalf]
    exact MeasureTheory.setIntegral_mono_set hint_pos.integrableOn
      (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun u hu => hu.1)
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hx (fun _ _ => (Real.exp_pos _).le))]
    exact hIoc x hx
  · push Not at hx
    have hneg : (∫ u in (0 : ℝ)..x, Real.exp (-a * u ^ 2)) =
        -(∫ u in (0 : ℝ)..(-x), Real.exp (-a * u ^ 2)) := by
      rw [intervalIntegral.integral_symm]
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -x)
        (f := fun u : ℝ => Real.exp (-a * u ^ 2))
      simpa [neg_zero, neg_neg, neg_sq] using congrArg Neg.neg h.symm
    rw [hneg, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => (Real.exp_pos _).le))]
    exact hIoc (-x) (by linarith)

/-- Vertical-segment bound `‖F_a(x + iy) - F_a(x)‖ ≤ b * exp(a * b²)` for `a > 0, |y| < b`. -/
private lemma complexErfGen_vert_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : ℝ) (hy : |y| < b) :
    ‖complexErfGen a ((x : ℂ) + (y : ℂ) * Complex.I) - complexErfGen a (x : ℂ)‖ ≤
      b * Real.exp (a * b ^ 2) := by
  let zOf : ℝ → ℂ := fun s => (x : ℂ) + (s : ℂ) * Complex.I
  let H : ℝ → ℂ := fun s => complexErfGen a (zOf s)
  let dH : ℝ → ℂ := fun s => Complex.I * Complex.exp (-(a : ℂ) * (zOf s) ^ 2)
  have hH : ∀ s ∈ Set.uIcc (0 : ℝ) y, HasDerivAt H (dH s) s := by
    intro s _
    have hlin : HasDerivAt zOf Complex.I s := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) ((1 : ℂ) * Complex.I) s :=
        h1.mul_const Complex.I
      simpa [zOf] using h2.const_add (x : ℂ)
    have hf : HasDerivAt (complexErfGen a) (Complex.exp (-(a : ℂ) * (zOf s) ^ 2)) (zOf s) :=
      complexErfGen_hasDerivAt a (zOf s)
    exact (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
  have hnorm_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) y, ‖dH s‖ ≤ Real.exp (a * b ^ 2) := by
    intro s hs
    dsimp only [dH]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hs_abs : |s| ≤ b := by
      rcases le_total 0 y with h0y | hy0
      · rw [Set.uIcc_of_le h0y] at hs
        rw [abs_of_nonneg hs.1]
        exact le_trans hs.2 (by rw [← abs_of_nonneg h0y]; exact hy.le)
      · rw [Set.uIcc_of_ge hy0] at hs
        rw [abs_of_nonpos hs.2]
        have : -y ≤ b := by rw [← abs_of_nonpos hy0]; exact hy.le
        linarith [hs.1]
    have hs2 : s ^ 2 ≤ b ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hb]; exact hs_abs)
    have hre : (-(a : ℂ) * ((x : ℂ) + (s : ℂ) * Complex.I) ^ 2).re = a * (s ^ 2 - x ^ 2) := by
      rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) from (Complex.ofReal_neg a).symm,
          Complex.re_ofReal_mul, sq, Complex.mul_re]
      simp; ring
    rw [hre]
    nlinarith [sq_nonneg x]
  have hcont_dH : Continuous dH := by dsimp only [dH]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH (hcont_dH.intervalIntegrable 0 y)
  have hsub : H y - H 0 = complexErfGen a ((x : ℂ) + (y : ℂ) * Complex.I) - complexErfGen a (x : ℂ) := by
    simp [H, zOf]
  rw [← hsub, ← hftc]
  calc ‖∫ s in (0 : ℝ)..y, dH s‖
      ≤ Real.exp (a * b ^ 2) * |y - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
          hnorm_deriv s (Set.uIoc_subset_uIcc hs)
    _ = |y| * Real.exp (a * b ^ 2) := by rw [sub_zero, mul_comm]
    _ ≤ b * Real.exp (a * b ^ 2) := mul_le_mul_of_nonneg_right hy.le (Real.exp_pos _).le

/-- **Uniform `k`-independent strip bound on `complexErfGen a`** (`a > 0`, `|Im z| < b`):
    `‖∫_0^z exp(-a w²) dw‖ ≤ √(π / a) / 2 + b * exp(a * b²)`. -/
theorem complexErfGen_strip_bound {a b : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ horizontalStrip b) :
    ‖complexErfGen a z‖ ≤ Real.sqrt (Real.pi / a) / 2 + b * Real.exp (a * b ^ 2) := by
  have hz' : |z.im| < b := hz
  have hb : 0 < b := lt_of_le_of_lt (abs_nonneg z.im) hz'
  have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hreal_bd := complexErfGen_real_bound ha z.re
  have hvert_bd := complexErfGen_vert_bound ha hb z.re z.im hz'
  rw [← hz_eq] at hvert_bd
  calc ‖complexErfGen a z‖
      = ‖complexErfGen a (z.re : ℂ) + (complexErfGen a z - complexErfGen a (z.re : ℂ))‖ := by ring_nf
    _ ≤ ‖complexErfGen a (z.re : ℂ)‖ + ‖complexErfGen a z - complexErfGen a (z.re : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ Real.sqrt (Real.pi / a) / 2 + b * Real.exp (a * b ^ 2) := add_le_add hreal_bd hvert_bd

/-- Uniform `k`-independent strip bound on the true `complexErf` (`|Im z| < b`). -/
theorem complexErf_strip_bound {b : ℝ} {z : ℂ} (hz : z ∈ horizontalStrip b) :
    ‖complexErf z‖ ≤ 1 + (2 / Real.sqrt Real.pi) * b * Real.exp (b ^ 2) := by
  unfold complexErf
  have hpos : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
  have h := complexErfGen_strip_bound (a := 1) one_pos hz
  have hcancel : (2 / Real.sqrt Real.pi) * (Real.sqrt (Real.pi / 1) / 2) = 1 := by
    rw [div_one]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  calc (2 / Real.sqrt Real.pi) * ‖complexErfGen 1 z‖
      ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt (Real.pi / 1) / 2 + b * Real.exp (1 * b ^ 2)) :=
        mul_le_mul_of_nonneg_left h hpos
    _ = 1 + (2 / Real.sqrt Real.pi) * b * Real.exp (b ^ 2) := by
        rw [mul_add, hcancel, one_mul, mul_assoc]

/-- Uniform `k`-independent strip bound on the true `complexErfc` (`|Im z| < b`). -/
theorem complexErfc_strip_bound {b : ℝ} {z : ℂ} (hz : z ∈ horizontalStrip b) :
    ‖complexErfc z‖ ≤ 2 + (2 / Real.sqrt Real.pi) * b * Real.exp (b ^ 2) := by
  unfold complexErfc
  calc ‖(1 : ℂ) - complexErf z‖ ≤ ‖(1 : ℂ)‖ + ‖complexErf z‖ := norm_sub_le _ _
    _ ≤ 1 + (1 + (2 / Real.sqrt Real.pi) * b * Real.exp (b ^ 2)) := by
        simpa using add_le_add_left (complexErf_strip_bound hz) 1
    _ = 2 + (2 / Real.sqrt Real.pi) * b * Real.exp (b ^ 2) := by ring

/-- Uniform `k`-independent strip bound on the true `complexErfPi` (`2 ∫_0^z exp(-π w²) dw`). -/
theorem complexErfPi_strip_bound {b : ℝ} {z : ℂ} (hz : z ∈ horizontalStrip b) :
    ‖complexErfPi z‖ ≤ 1 + 2 * b * Real.exp (Real.pi * b ^ 2) := by
  unfold complexErfPi
  rw [norm_mul, Complex.norm_ofNat]
  have h := complexErfGen_strip_bound Real.pi_pos hz
  have hpi : Real.sqrt (Real.pi / Real.pi) = 1 := by
    rw [div_self Real.pi_ne_zero, Real.sqrt_one]
  rw [hpi] at h
  linarith

/-- Uniform `k`-independent strip bound on the true `complexErfcPi` (`1 - 2 ∫_0^z exp(-π w²) dw`). -/
theorem complexErfcPi_strip_bound {b : ℝ} {z : ℂ} (hz : z ∈ horizontalStrip b) :
    ‖complexErfcPi z‖ ≤ 2 + 2 * b * Real.exp (Real.pi * b ^ 2) := by
  unfold complexErfcPi
  calc ‖(1 : ℂ) - complexErfPi z‖ ≤ ‖(1 : ℂ)‖ + ‖complexErfPi z‖ := norm_sub_le _ _
    _ ≤ 1 + (1 + 2 * b * Real.exp (Real.pi * b ^ 2)) := by
        simpa using add_le_add_left (complexErfPi_strip_bound hz) 1
    _ = 2 + 2 * b * Real.exp (Real.pi * b ^ 2) := by ring

/-- Paper 25 `b_L` specialization for the true `complexErfcPi` kernel. -/
theorem complexErfcPi_strip_bound_bL {W_axis Λ0 : ℝ} {z : ℂ}
    (hz : z ∈ horizontalStrip (b_L W_axis Λ0)) :
    ‖complexErfcPi z‖ ≤
      2 + 2 * b_L W_axis Λ0 * Real.exp (Real.pi * (b_L W_axis Λ0) ^ 2) :=
  complexErfcPi_strip_bound hz

/-- **Exact oscillatory Fourier integral link** (from Mathlib's `fourierIntegral_gaussian`):
    `∫ x : ℝ, exp(i ξ x) * exp(-x²/(2σ²)) = √(2π) σ exp(-σ² ξ²/2) = paper25GaussFourier σ ξ`. -/
theorem paper25GaussFourier_eq_integral {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * paper25GaussWindow σ (x : ℂ)) =
      paper25GaussFourier σ (ξ : ℂ) := by
  unfold paper25GaussWindow paper25GaussFourier
  let b : ℂ := ((1 / (2 * σ ^ 2) : ℝ) : ℂ)
  have hb : 0 < b.re := by show 0 < 1 / (2 * σ ^ 2); positivity
  have hfun : (fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        Complex.exp (-((x : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2))) =
      fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        Complex.exp (-b * (x : ℂ) ^ 2) := by
    funext x; congr 2; dsimp [b]; push_cast; ring
  rw [hfun, fourierIntegral_gaussian hb (ξ : ℂ)]
  have hdiv : ((Real.pi : ℂ) / b) = ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) := by
    dsimp [b]; push_cast; field_simp [(show (σ : ℂ) ≠ 0 by exact_mod_cast hσ.ne')]
  have hpow : (((2 * Real.pi * σ ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ)) =
      ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) := by
    have hnn : 0 ≤ 2 * Real.pi * σ ^ 2 := by positivity
    rw [show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hnn, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hσ.le]
  have hexp : -(ξ : ℂ) ^ 2 / (4 * b) = -((σ : ℂ) ^ 2) * (ξ : ℂ) ^ 2 / 2 := by
    dsimp [b]; push_cast; field_simp [(show (σ : ℂ) ≠ 0 by exact_mod_cast hσ.ne')]; ring
  rw [hdiv, hpow, hexp]

/-- Uniform `k`-independent strip bound on the modulated transition kernel
    `z ↦ complexErfcPi (α * z) * paper25GaussWindow σ z` over `horizontalStrip (b_L W Λ₀)`. -/
theorem complexErfcPi_window_strip_bound_bL {α σ W_axis Λ0 : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    {z : ℂ} (hz : z ∈ horizontalStrip (b_L W_axis Λ0)) :
    ‖complexErfcPi ((α : ℂ) * z) * paper25GaussWindow σ z‖ ≤
      (2 + 2 * (α * b_L W_axis Λ0) * Real.exp (Real.pi * (α * b_L W_axis Λ0) ^ 2)) *
        Real.exp ((b_L W_axis Λ0) ^ 2 / (2 * σ ^ 2)) := by
  have hbpos : 0 < b_L W_axis Λ0 := lt_of_le_of_lt (abs_nonneg z.im) hz
  have hzα : (α : ℂ) * z ∈ horizontalStrip (α * b_L W_axis Λ0) := by
    simp only [horizontalStrip, Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos hα]
    exact mul_lt_mul_of_pos_left hz hα
  rw [norm_mul]
  exact mul_le_mul (complexErfcPi_strip_bound hzα) (paper25GaussWindow_strip_bound hσ hz)
    (norm_nonneg _) (by
      have h1 : 0 ≤ 2 * (α * b_L W_axis Λ0) * Real.exp (Real.pi * (α * b_L W_axis Λ0) ^ 2) := by
        positivity
      linarith)

/-! ## 6. Complete Elliptic Integral `K(k)`, Gauss AGM & Unconditional Hale–Trefethen (`v8`) -/

/-- Complete elliptic integral of the first kind `K(k) = ∫_0^{π/2} (1 - k² sin² θ)^{-1/2} dθ`. -/
def ellipK (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹

/-- Complementary complete elliptic integral `K'(k) = K(√(1 - k²))`. -/
def ellipK' (k : ℝ) : ℝ :=
  ellipK (Real.sqrt (1 - k ^ 2))

/-- Symmetric Gauss AGM elliptic integral `I(a, b) = ∫_0^{π/2} (a² cos² θ + b² sin² θ)^{-1/2} dθ`. -/
def agmInt (a b : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹

/-- Algebraic form `J(a, b) = ∫_0^∞ ((t² + a²)(t² + b²))^{-1/2} dt`. -/
def agmJ (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹

private lemma agmInt_one_ge_pi_div_two {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.pi / 2 ≤ agmInt 1 k := by
  unfold agmInt
  have hrad_pos : ∀ θ : ℝ, 0 < 1 ^ 2 * Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2 := by
    intro θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk0
    have hk2_le : k ^ 2 ≤ 1 := by nlinarith
    calc (0 : ℝ) < k ^ 2 := hk2
      _ = k ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [hsc, mul_one]
      _ ≤ 1 ^ 2 * Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2 := by
          nlinarith [sq_nonneg (Real.cos θ)]
  have hrad_le1 : ∀ θ : ℝ, 1 ^ 2 * Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2 ≤ 1 := by
    intro θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hk2_le : k ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Real.sin θ)]
  have hcont : Continuous (fun θ : ℝ =>
      (Real.sqrt (1 ^ 2 * Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2))⁻¹) :=
    Continuous.inv₀ (Continuous.sqrt (by fun_prop))
      fun θ => (Real.sqrt_pos.mpr (hrad_pos θ)).ne'
  calc Real.pi / 2 = ∫ _θ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by simp
    _ ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.sqrt (1 ^ 2 * Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2))⁻¹ :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          intervalIntegrable_const (hcont.intervalIntegrable 0 (Real.pi / 2)) fun θ _ =>
          (one_le_inv₀ (Real.sqrt_pos.mpr (hrad_pos θ))).mpr (Real.sqrt_le_one.mpr (hrad_le1 θ))

lemma agmInt_symm (a b : ℝ) : agmInt a b = agmInt b a := by
  unfold agmInt
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun θ : ℝ => (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹)
    (a := (0 : ℝ)) (b := Real.pi / 2) (Real.pi / 2)
  have hsimp : (∫ x in (0 : ℝ)..(Real.pi / 2),
      (Real.sqrt (a ^ 2 * Real.cos (Real.pi / 2 - x) ^ 2 + b ^ 2 * Real.sin (Real.pi / 2 - x) ^ 2))⁻¹) =
      ∫ x in (0 : ℝ)..(Real.pi / 2),
        (Real.sqrt (b ^ 2 * Real.cos x ^ 2 + a ^ 2 * Real.sin x ^ 2))⁻¹ := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]
  rw [sub_self, sub_zero] at h
  exact h.symm.trans hsimp

lemma agmInt_scale {c a b : ℝ} (hc : 0 < c) :
    agmInt (c * a) (c * b) = c⁻¹ * agmInt a b := by
  unfold agmInt
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext θ
  have hsq : (c * a) ^ 2 * Real.cos θ ^ 2 + (c * b) ^ 2 * Real.sin θ ^ 2 =
      c ^ 2 * (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv]

lemma ellipK_eq_agmInt {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ellipK k = agmInt 1 (Real.sqrt (1 - k ^ 2)) := by
  unfold ellipK agmInt
  congr 1; funext θ
  have h1k : 0 ≤ 1 - k ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1k
  congr 2; rw [hsq, one_pow, one_mul]
  have hsc := Real.sin_sq_add_cos_sq θ
  linarith

lemma ellipK'_eq_agmInt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ellipK' k = agmInt 1 k := by
  unfold ellipK'
  have h1k : 0 ≤ 1 - k ^ 2 := by nlinarith
  have hlt : Real.sqrt (1 - k ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith
  rw [ellipK_eq_agmInt (Real.sqrt_nonneg _) hlt, Real.sq_sqrt h1k]
  have hsub : 1 - (1 - k ^ 2) = k ^ 2 := by ring
  rw [hsub, Real.sqrt_sq hk0.le]

/-- `agmJ a b = agmInt a b` for `a > 0, b > 0` via `t = a * tan θ`. -/
lemma agmJ_eq_agmInt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agmJ a b = agmInt a b := by
  rw [agmInt_symm a b]
  unfold agmJ agmInt
  let f : ℝ → ℝ := fun θ => a * Real.tan θ
  let f' : ℝ → ℝ := fun θ => a / Real.cos θ ^ 2
  have hmem_cos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos θ :=
    fun θ hθ => Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (f' θ) (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ hθ
    have hne : Real.cos θ ≠ 0 := (hmem_cos θ hθ).ne'
    exact ((Real.hasDerivAt_tan hne).const_mul a).hasDerivWithinAt.congr_deriv (by
      dsimp only [f']; ring)
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro x hx y hy hxy
    have htan : Real.tan x = Real.tan y := mul_left_cancel₀ ha.ne' hxy
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
      ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩ htan
  have himg : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioi (0 : ℝ) := by
    ext t; constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact mul_pos ha (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2)
    · intro ht
      refine ⟨Real.arctan (t / a), ⟨Real.arctan_pos.mpr (div_pos ht ha),
        Real.arctan_lt_pi_div_two _⟩, ?_⟩
      dsimp only [f]; rw [Real.tan_arctan]; field_simp [ha.ne']
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj
    (fun t : ℝ => (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹)
  rw [himg] at hchg
  rw [hchg]
  have hioo : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.sqrt (b ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2))⁻¹) =
      ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (Real.sqrt (b ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2))⁻¹ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
  rw [hioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc : 0 < Real.cos θ := hmem_cos θ hθ
  have hcne : Real.cos θ ≠ 0 := hc.ne'
  have hf'_pos : 0 < f' θ := div_pos ha (sq_pos_of_pos hc)
  rw [smul_eq_mul, abs_of_pos hf'_pos]
  have htan : f θ = a * (Real.sin θ / Real.cos θ) := by dsimp [f]; rw [Real.tan_eq_sin_div_cos]
  have hfac : ((f θ) ^ 2 + a ^ 2) * ((f θ) ^ 2 + b ^ 2) =
      (a / Real.cos θ ^ 2) ^ 2 * (b ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2) := by
    rw [htan]; field_simp [hcne]
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [hsc, one_mul]; ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hf'_pos.le, mul_inv]
  dsimp only [f']
  field_simp [hf'_pos.ne']

/-- **Gauss's AGM invariance**: `I((a + b) / 2, √(a * b)) = I(a, b)` for all `a, b > 0`!
    Proved via `J(a, b)` and the exact 2-to-1 substitution `s = (t - a b / t) / 2`. -/
theorem agmInt_gauss_invariance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agmInt ((a + b) / 2) (Real.sqrt (a * b)) = agmInt a b := by
  set c : ℝ := (a + b) / 2
  set d : ℝ := Real.sqrt (a * b)
  have hc : 0 < c := by dsimp [c]; linarith
  have hd : 0 < d := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hd2 : d ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  rw [← agmJ_eq_agmInt hc hd, ← agmJ_eq_agmInt ha hb]
  let φ : ℝ → ℝ := fun t => (t - a * b / t) / 2
  let φ' : ℝ → ℝ := fun t => (1 + a * b / t ^ 2) / 2
  let g : ℝ → ℝ := fun s => (Real.sqrt ((s ^ 2 + c ^ 2) * (s ^ 2 + d ^ 2)))⁻¹
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi (0 : ℝ)) t := by
    intro t (ht : 0 < t)
    have hdiv : HasDerivAt (fun u : ℝ => a * b / u) (-(a * b) / t ^ 2) t := by
      have h := (hasDerivAt_inv ht.ne').const_mul (a * b)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by ring)).congr_deriv
        (by ring)
    have hsub := ((hasDerivAt_id t).sub hdiv).div_const 2
    exact hsub.hasDerivWithinAt.congr_deriv (by dsimp only [φ', id_eq]; ring)
  have hφ'_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < φ' t := by
    intro t (ht : 0 < t); dsimp only [φ']; positivity
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) :=
    (strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht => (hderiv t ht).continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        rw [(hderiv t ht).hasDerivAt (Ioi_mem_nhds ht) |>.deriv]
        exact hφ'_pos t ht)).injOn
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext s; simp only [Set.mem_univ, iff_true]
    let t : ℝ := s + Real.sqrt (s ^ 2 + a * b)
    have hrt : |s| < Real.sqrt (s ^ 2 + a * b) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by nlinarith)
    have ht_pos : 0 < t := by
      dsimp only [t]; linarith [neg_le_abs s]
    refine ⟨t, ht_pos, ?_⟩
    dsimp only [φ]
    have hsq : Real.sqrt (s ^ 2 + a * b) ^ 2 = s ^ 2 + a * b := Real.sq_sqrt (by positivity)
    have hprod : t * (Real.sqrt (s ^ 2 + a * b) - s) = a * b := by
      dsimp only [t]; nlinarith [hsq]
    have hdiv : a * b / t = Real.sqrt (s ^ 2 + a * b) - s := by
      rw [div_eq_iff ht_pos.ne']; linarith [hprod]
    rw [hdiv]; dsimp only [t]; ring
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj g
  rw [himg, MeasureTheory.setIntegral_univ] at hchg
  have hrhs : (∫ t in Set.Ioi (0 : ℝ), |φ' t| • g (φ t)) = 2 * agmJ a b := by
    unfold agmJ
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hp := hφ'_pos t ht
    rw [smul_eq_mul, abs_of_pos hp]
    have h1 : (φ t) ^ 2 + d ^ 2 = (t * φ' t) ^ 2 := by
      dsimp only [φ, φ']; rw [hd2]; field_simp [ht.ne']; ring
    have h2 : (φ t) ^ 2 + c ^ 2 = ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) / (4 * t ^ 2) := by
      dsimp only [φ, c]; field_simp [ht.ne']; ring
    have htφ : 0 < t * φ' t := mul_pos ht hp
    dsimp only [g]
    rw [h2, h1, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
        Real.sqrt_sq htφ.le,
        show (4 * t ^ 2 : ℝ) = (2 * t) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hrad_ne : Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [ht.ne', hp.ne', hrad_ne]
  have hfull : (∫ s : ℝ, g s) = 2 * agmJ c d := by
    let m : ℝ := min c d
    have hm : 0 < m := lt_min hc hd
    have hbound : ∀ s : ℝ, ‖g s‖ ≤ (s ^ 2 + m ^ 2)⁻¹ := by
      intro s
      have hnn : 0 ≤ g s := by dsimp only [g]; positivity
      rw [Real.norm_of_nonneg hnn]
      dsimp only [g]
      apply inv_anti₀ (by positivity)
      have h1 : m ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hm, abs_of_pos hc]; exact min_le_left _ _)
      have h2 : m ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hm, abs_of_pos hd]; exact min_le_right _ _)
      calc s ^ 2 + m ^ 2 = Real.sqrt ((s ^ 2 + m ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((s ^ 2 + c ^ 2) * (s ^ 2 + d ^ 2)) :=
            Real.sqrt_le_sqrt (by nlinarith)
    have hint_dom : MeasureTheory.Integrable (fun s : ℝ => (s ^ 2 + m ^ 2)⁻¹) := by
      have h1 := integrable_inv_one_add_sq.comp_div hm.ne'
      have h2 := h1.const_mul ((m ^ 2)⁻¹)
      refine h2.congr (Filter.Eventually.of_forall fun s => ?_)
      field_simp [hm.ne']; ring
    have hcont : Continuous g := by
      dsimp only [g]
      refine Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun s => ?_
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hint_g : MeasureTheory.Integrable g :=
      hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
    have heven : (∫ s in Set.Iio (0 : ℝ), g s) = ∫ s in Set.Ioi (0 : ℝ), g s := by
      let gpos : ℝ → ℝ := fun s => if 0 < s then g s else 0
      have h := MeasureTheory.Measure.integral_comp_mul_left gpos (-1 : ℝ)
      have hneg : (∫ s : ℝ, gpos (-s)) = ∫ s : ℝ, gpos s := by simpa [neg_one_mul] using h
      have h1 : (∫ s : ℝ, gpos (-s)) = ∫ s in Set.Iio (0 : ℝ), g s := by
        rw [← MeasureTheory.integral_indicator measurableSet_Iio]
        congr 1; funext s
        by_cases hs : s < 0
        · simp [gpos, g, hs, Set.indicator_of_mem]
        · simp [gpos, hs, Set.indicator_of_notMem]
      have h2 : (∫ s : ℝ, gpos s) = ∫ s in Set.Ioi (0 : ℝ), g s := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi]; rfl
      rw [← h1, ← h2]; exact hneg
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun u (h1 : u < 0) (h2 : 0 < u) => not_lt.mpr h1.le h2
    have hsplit : (∫ s : ℝ, g s) =
        (∫ s in Set.Iio (0 : ℝ), g s) + (∫ s in Set.Ioi (0 : ℝ), g s) := by
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
            hint_g.integrableOn hint_g.integrableOn]
      have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) =ᵐ[MeasureTheory.volume] Set.univ := by
        have hne : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
          ext u
          exact ⟨fun h => h.elim (fun h1 => ne_of_lt h1) (fun h2 => (ne_of_gt h2).symm ∘ Eq.symm),
            fun h => lt_or_gt_of_ne h⟩
        rw [hne, MeasureTheory.ae_eq_univ]; simp
      rw [MeasureTheory.setIntegral_congr_set hae, MeasureTheory.setIntegral_univ]
    rw [hsplit, heven]
    change (∫ s in Set.Ioi (0 : ℝ), g s) + (∫ s in Set.Ioi (0 : ℝ), g s) = 2 * ∫ s in Set.Ioi (0 : ℝ), g s
    ring
  linarith [hchg, hrhs, hfull]

/-- **Ascending Landen ratio-doubling theorem**:
    for `0 < k < 1`, setting `k₁ = 2 √k / (1 + k)`, we have `0 < k₁ < 1` and
    `ellipK k₁ / ellipK' k₁ = 2 * (ellipK k / ellipK' k)`! -/
theorem ellipK_ratio_landen_step {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k1 : ℝ := 2 * Real.sqrt k / (1 + k)
    0 < k1 ∧ k1 < 1 ∧
    ellipK k1 / ellipK' k1 = 2 * (ellipK k / ellipK' k) := by
  intro k1
  have h1pk : 0 < 1 + k := by linarith
  have h1mk : 0 < 1 - k := by linarith
  have hk1_pos : 0 < k1 := div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hk0)) h1pk
  have hk1_sq : k1 ^ 2 = 4 * k / (1 + k) ^ 2 := by
    dsimp only [k1]; rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]; ring
  have hk1_lt : k1 < 1 := by
    have hsq : k1 ^ 2 < 1 := by
      rw [hk1_sq, div_lt_one (sq_pos_of_pos h1pk)]; nlinarith
    nlinarith
  have hk1'_eq : Real.sqrt (1 - k1 ^ 2) = (1 - k) / (1 + k) := by
    have h1 : 1 - k1 ^ 2 = ((1 - k) / (1 + k)) ^ 2 := by
      rw [hk1_sq]; field_simp [h1pk.ne']; ring
    rw [h1, Real.sqrt_sq (div_pos h1mk h1pk).le]
  have hK1 : ellipK k1 = (1 + k) * ellipK k := by
    rw [ellipK_eq_agmInt hk1_pos.le hk1_lt, hk1'_eq,
        ellipK_eq_agmInt hk0.le hk1]
    have hsc := agmInt_scale (c := 1 + k) h1pk (a := 1) (b := (1 - k) / (1 + k))
    have h1 : (1 + k) * ((1 - k) / (1 + k)) = 1 - k := mul_div_cancel₀ _ h1pk.ne'
    rw [mul_one, h1] at hsc
    have hG := agmInt_gauss_invariance h1pk h1mk
    have hm : (1 + k + (1 - k)) / 2 = 1 := by ring
    have hg : Real.sqrt ((1 + k) * (1 - k)) = Real.sqrt (1 - k ^ 2) := by congr 1; ring
    rw [hm, hg] at hG
    have hinv : agmInt 1 ((1 - k) / (1 + k)) = (1 + k) * agmInt (1 + k) (1 - k) := by
      rw [hsc, ← mul_assoc, mul_inv_cancel₀ h1pk.ne', one_mul]
    rw [hinv, ← hG]
  have hK1' : ellipK' k1 = ((1 + k) / 2) * ellipK' k := by
    rw [ellipK'_eq_agmInt hk1_pos hk1_lt, ellipK'_eq_agmInt hk0 hk1]
    have hsc := agmInt_scale (c := (1 + k) / 2) (div_pos h1pk two_pos) (a := 1) (b := k1)
    have h1 : (1 + k) / 2 * k1 = Real.sqrt k := by
      dsimp only [k1]; field_simp [h1pk.ne']
    rw [mul_one, h1] at hsc
    have hG := agmInt_gauss_invariance one_pos hk0
    have hg : Real.sqrt (1 * k) = Real.sqrt k := by rw [one_mul]
    rw [hg] at hG
    have hinv : agmInt 1 k1 = ((1 + k) / 2) * agmInt ((1 + k) / 2) (Real.sqrt k) := by
      rw [hsc, ← mul_assoc, mul_inv_cancel₀ (div_pos h1pk two_pos).ne', one_mul]
    rw [hinv, hG]
  refine ⟨hk1_pos, hk1_lt, ?_⟩
  rw [hK1, hK1']
  have hK'ne : ellipK' k ≠ 0 := by
    rw [ellipK'_eq_agmInt hk0 hk1]
    linarith [agmInt_one_ge_pi_div_two hk0 hk1, Real.pi_pos]
  field_simp [h1pk.ne', hK'ne]

/-- Elementary lower bound `π / 2 ≤ ellipK' k` for all `0 < k < 1`. -/
lemma pi_div_two_le_ellipK' {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.pi / 2 ≤ ellipK' k := by
  rw [ellipK'_eq_agmInt hk0 hk1]
  exact agmInt_one_ge_pi_div_two hk0 hk1

/-- Ascending Landen sequence starting at `k₀ = tanh u`. -/
def landenK (u : ℝ) : ℕ → ℝ
  | 0 => Real.tanh u
  | n + 1 => 2 * Real.sqrt (landenK u n) / (1 + landenK u n)

/-- Complementary modulus `k'_n = √(1 - k_n²)` of `landenK u n`. -/
def landenK' (u : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (1 - (landenK u n) ^ 2)

lemma landenK_mem_Ioo {u : ℝ} (hu : 0 < u) :
    ∀ n : ℕ, 0 < landenK u n ∧ landenK u n < 1
  | 0 => ⟨by
      show 0 < Real.tanh u; rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u),
    by
      show Real.tanh u < 1; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos u)]
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-u)]⟩
  | n + 1 => by
      obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu n
      have hs := ellipK_ratio_landen_step h0 h1
      exact ⟨hs.1, hs.2.1⟩

lemma landenK'_succ {u : ℝ} (hu : 0 < u) (n : ℕ) :
    landenK' u (n + 1) = (1 - landenK u n) / (1 + landenK u n) := by
  obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu n
  unfold landenK'
  rw [show landenK u (n + 1) = 2 * Real.sqrt (landenK u n) / (1 + landenK u n) from rfl]
  have h1pk : 0 < 1 + landenK u n := by linarith
  have h1mk : 0 < 1 - landenK u n := by linarith
  have hsq : 1 - (2 * Real.sqrt (landenK u n) / (1 + landenK u n)) ^ 2 =
      ((1 - landenK u n) / (1 + landenK u n)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt h0.le]; field_simp [h1pk.ne']; ring
  rw [hsq, Real.sqrt_sq (div_pos h1mk h1pk).le]

lemma landenK'_one {u : ℝ} (hu : 0 < u) :
    landenK' u 1 = Real.exp (-2 * u) := by
  rw [landenK'_succ hu 0]
  change (1 - Real.tanh u) / (1 + Real.tanh u) = Real.exp (-2 * u)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hch : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
  field_simp [hch]
  rw [show -(u * 2) = -u - u by ring, Real.exp_sub, Real.exp_neg]
  field_simp [(Real.exp_pos u).ne']; ring

lemma landenK'_pos {u : ℝ} (hu : 0 < u) (n : ℕ) : 0 < landenK' u n := by
  obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu n
  unfold landenK'; exact Real.sqrt_pos.mpr (by nlinarith)

lemma landenK'_le_pow {u : ℝ} (hu : 0 < u) :
    ∀ n : ℕ, 1 ≤ n → landenK' u n ≤ (Real.exp (-2 * u)) ^ (2 ^ (n - 1))
  | 0, h => absurd h (by omega)
  | 1, _ => by rw [landenK'_one hu]; simp
  | n + 2, _ => by
      have ih := landenK'_le_pow hu (n + 1) (by omega)
      obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu (n + 1)
      have hrec : landenK' u (n + 2) ≤ (landenK' u (n + 1)) ^ 2 := by
        rw [landenK'_succ hu (n + 1)]
        unfold landenK'
        rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - (landenK u (n + 1)) ^ 2)]
        have h1pk : 0 < 1 + landenK u (n + 1) := by linarith
        rw [div_le_iff₀ h1pk]
        nlinarith [sq_nonneg (landenK u (n + 1))]
      have hnn := (landenK'_pos hu (n + 1)).le
      calc landenK' u (n + 2) ≤ (landenK' u (n + 1)) ^ 2 := hrec
        _ ≤ ((Real.exp (-2 * u)) ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ hnn ih 2
        _ = (Real.exp (-2 * u)) ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]

lemma landenK'_log_bound {u : ℝ} (hu : 0 < u) :
    ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ (-(n : ℤ)) * Real.log (4 / landenK' u n) ≤ u + Real.log 2
  | 0, h => absurd h (by omega)
  | 1, _ => by
      rw [landenK'_one hu]
      have h1 : 4 / Real.exp (-2 * u) = (2 : ℝ) ^ 2 * Real.exp (2 * u) := by
        rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, div_inv_eq_mul]; norm_num
      rw [h1, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
      norm_num; ring_nf; linarith
  | n + 2, _ => by
      have ih := landenK'_log_bound hu (n + 1) (by omega)
      obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu (n + 1)
      have hkp_pos := landenK'_pos hu (n + 1)
      have h1pk : 0 < 1 + landenK u (n + 1) := by linarith
      have hrel : 4 / landenK' u (n + 2) =
          (4 / landenK' u (n + 1)) ^ 2 * ((1 + landenK u (n + 1)) / 2) ^ 2 := by
        rw [landenK'_succ hu (n + 1)]
        unfold landenK'
        have hsq : Real.sqrt (1 - (landenK u (n + 1)) ^ 2) ^ 2 = 1 - (landenK u (n + 1)) ^ 2 :=
          Real.sq_sqrt (by nlinarith)
        field_simp [h1pk.ne', (show 1 - landenK u (n + 1) ≠ 0 by linarith),
          (Real.sqrt_pos.mpr (by nlinarith : 0 < 1 - (landenK u (n + 1)) ^ 2)).ne']
        rw [hsq]; ring
      have hle_sq : 4 / landenK' u (n + 2) ≤ (4 / landenK' u (n + 1)) ^ 2 := by
        rw [hrel]
        have hfrac : ((1 + landenK u (n + 1)) / 2) ^ 2 ≤ 1 := by
          have : (1 + landenK u (n + 1)) / 2 ≤ 1 := by linarith
          have : 0 ≤ (1 + landenK u (n + 1)) / 2 := by linarith
          nlinarith
        nlinarith [sq_nonneg (4 / landenK' u (n + 1))]
      have hlog_le : Real.log (4 / landenK' u (n + 2)) ≤ 2 * Real.log (4 / landenK' u (n + 1)) := by
        have h := Real.log_le_log (div_pos (by norm_num) (landenK'_pos hu (n + 2))) hle_sq
        rw [Real.log_pow] at h; simpa using h
      have hpow_step : (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
        rw [show (-((n + 1 : ℕ) : ℤ)) = (-((n + 2 : ℕ) : ℤ)) + 1 by omega, zpow_add₀ (by norm_num)]
        simp
      calc (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) * Real.log (4 / landenK' u (n + 2))
          ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) * (2 * Real.log (4 / landenK' u (n + 1))) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * Real.log (4 / landenK' u (n + 1)) := by
            rw [← mul_assoc, hpow_step]
        _ ≤ u + Real.log 2 := ih

lemma ellipK_ratio_iter {u : ℝ} (hu : 0 < u) :
    ∀ n : ℕ, ellipK (landenK u n) / ellipK' (landenK u n) =
      (2 : ℝ) ^ n * (ellipK (Real.tanh u) / ellipK' (Real.tanh u))
  | 0 => by simp [landenK]
  | n + 1 => by
      obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu n
      have hstep := (ellipK_ratio_landen_step h0 h1).2.2
      rw [show landenK u (n + 1) = 2 * Real.sqrt (landenK u n) / (1 + landenK u n) from rfl,
          hstep, ellipK_ratio_iter hu n, pow_succ']
      ring

/-- Elementary `ε`-slope upper bound on `K(k)` for `0 < k < 1` and `ε ∈ (0, 1/2)`:
    there exists `C > 0` independent of `k` such that
    `ellipK k ≤ (1 / (1 - ε)) * Real.log (4 / √(1 - k²)) + C`. -/
lemma ellipK_le_log_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C : ℝ, ∀ k : ℝ, 0 < k → k < 1 →
      ellipK k ≤ (1 / (1 - ε)) * Real.log (4 / Real.sqrt (1 - k ^ 2)) + C := by
  have hc_pos : 0 < 1 - ε := by linarith
  have hc_lt : 1 - ε < 1 := by linarith
  -- Choose δ ∈ (0, 1) such that cos δ ≥ 1 - ε and δ² / 6 ≤ ε (so sin θ ≥ (1 - ε) θ on [0, δ]).
  have hcos_cont : Filter.Tendsto (fun t : ℝ => Real.cos t) (nhds 0) (nhds 1) := by
    simpa using (Real.continuous_cos.tendsto 0)
  have hsin_slope : Filter.Tendsto (fun t : ℝ => Real.sin t / t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0))
    rw [Real.cos_zero] at h
    refine h.congr fun t => ?_
    simp [slope_def_field, div_eq_mul_inv]
  have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, 1 - ε < Real.sin t / t :=
    hsin_slope.eventually (Ioi_mem_nhds hc_lt)
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, 1 - ε < Real.cos t :=
    (hcos_cont.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hc_lt)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at h1 h2
  obtain ⟨δ₁, hδ₁, hS⟩ := h1
  obtain ⟨δ₂, hδ₂, hC⟩ := h2
  let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) 1
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin_on : ∀ θ ∈ Set.Icc (0 : ℝ) δ, (1 - ε) * θ ≤ Real.sin θ := by
    intro θ hθ
    by_cases h0 : θ = 0
    · simp [h0]
    · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      have hdist : dist θ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
        have : δ ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith [hθ.2]
      have hq := hS ⟨hdist, h0⟩
      exact ((lt_div_iff₀ hpos).mp hq).le
  have hcos_on : ∀ θ ∈ Set.Icc (0 : ℝ) δ, 1 - ε ≤ Real.cos θ := by
    intro θ hθ
    by_cases h0 : θ = 0
    · simp [h0]; linarith
    · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      have hdist : dist θ 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
        have : δ ≤ δ₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith [hθ.2]
      exact (hC ⟨hdist, h0⟩).le
  have hsin_δ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_gt_three])
  refine ⟨(Real.pi / 2) / Real.sin δ, fun k hk0 hk1 => ?_⟩
  set k' : ℝ := Real.sqrt (1 - k ^ 2)
  have hk'_pos : 0 < k' := Real.sqrt_pos.mpr (by nlinarith)
  have hk'_lt1 : k' < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith
  have hk'2 : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsym : ellipK k =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (Real.sin φ ^ 2 + k' ^ 2 * Real.cos φ ^ 2))⁻¹ := by
    unfold ellipK
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun θ : ℝ => (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹)
      (a := (0 : ℝ)) (b := Real.pi / 2) (Real.pi / 2)
    have hsimp : (∫ x in (0 : ℝ)..(Real.pi / 2),
        (Real.sqrt (1 - k ^ 2 * Real.sin (Real.pi / 2 - x) ^ 2))⁻¹) =
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          (Real.sqrt (Real.sin x ^ 2 + k' ^ 2 * Real.cos x ^ 2))⁻¹ := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [Real.sin_pi_div_two_sub, hk'2]
      have hsc := Real.sin_sq_add_cos_sq x
      congr 2; linarith
    rw [sub_self, sub_zero] at h
    exact h.symm.trans hsimp
  let g : ℝ → ℝ := fun φ => (Real.sqrt (Real.sin φ ^ 2 + k' ^ 2 * Real.cos φ ^ 2))⁻¹
  have hg_cont : Continuous g := by
    refine Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun φ => ?_
    exact (Real.sqrt_pos.mpr (by
      have hsc := Real.sin_sq_add_cos_sq φ
      have : min 1 (k' ^ 2) > 0 := lt_min one_pos (sq_pos_of_pos hk'_pos)
      nlinarith [sq_nonneg (Real.sin φ), sq_nonneg (Real.cos φ)])).ne'
  have hsplit : ellipK k = (∫ φ in (0 : ℝ)..δ, g φ) + (∫ φ in δ..(Real.pi / 2), g φ) := by
    rw [hsym]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 δ) (hg_cont.intervalIntegrable δ (Real.pi / 2))).symm
  have hpart1 : (∫ φ in (0 : ℝ)..δ, g φ) ≤ (1 / (1 - ε)) * Real.log (4 / k') := by
    have hmono : (∫ φ in (0 : ℝ)..δ, g φ) ≤
        (1 / (1 - ε)) * ∫ φ in (0 : ℝ)..δ, (Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hδ_pos.le (hg_cont.intervalIntegrable 0 δ)
        ((by
          have : Continuous (fun φ : ℝ => (1 / (1 - ε)) * (Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹) :=
            continuous_const.mul (Continuous.inv₀ (Continuous.sqrt (by fun_prop))
              fun φ => (Real.sqrt_pos.mpr (by positivity)).ne')
          exact this.intervalIntegrable 0 δ)) ?_
      intro φ hφ
      have hs := hsin_on φ hφ
      have hc := hcos_on φ hφ
      have hrad : (1 - ε) * Real.sqrt (φ ^ 2 + k' ^ 2) ≤
          Real.sqrt (Real.sin φ ^ 2 + k' ^ 2 * Real.cos φ ^ 2) := by
        rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
        apply Real.sqrt_le_sqrt
        have h1 : ((1 - ε) * φ) ^ 2 ≤ Real.sin φ ^ 2 :=
          pow_le_pow_left₀ (by nlinarith [hφ.1]) hs 2
        have h2 : (1 - ε) ^ 2 ≤ Real.cos φ ^ 2 := pow_le_pow_left₀ hc_pos.le hc 2
        nlinarith [sq_nonneg k']
      calc g φ ≤ ((1 - ε) * Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹ :=
            inv_anti₀ (mul_pos hc_pos (Real.sqrt_pos.mpr (by positivity))) hrad
        _ = (1 / (1 - ε)) * (Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹ := by rw [one_div, mul_inv]
    have harsinh : (∫ φ in (0 : ℝ)..δ, (Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹) =
        Real.arsinh (δ / k') := by
      have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) δ,
          HasDerivAt (fun t => Real.arsinh (t / k')) ((Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹) φ := by
        intro φ _
        have h1 := (Real.hasDerivAt_arsinh (φ / k')).comp φ ((hasDerivAt_id φ).div_const k')
        refine h1.congr_deriv ?_
        have hsq : 1 + (φ / k') ^ 2 = (φ ^ 2 + k' ^ 2) / k' ^ 2 := by field_simp [hk'_pos.ne']; ring
        rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hk'_pos.le]
        field_simp [hk'_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < φ ^ 2 + k' ^ 2)).ne']
      have hcont : Continuous (fun φ : ℝ => (Real.sqrt (φ ^ 2 + k' ^ 2))⁻¹) :=
        Continuous.inv₀ (Continuous.sqrt (by fun_prop))
          fun φ => (Real.sqrt_pos.mpr (by positivity)).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 δ)
      simpa using hftc
    have harsinh_le : Real.arsinh (δ / k') ≤ Real.log (4 / k') := by
      rw [Real.arsinh]
      apply Real.log_le_log (by positivity)
      have hrt : Real.sqrt (1 + (δ / k') ^ 2) ≤ 3 / k' := by
        rw [Real.sqrt_le_left (by positivity)]
        have h1 : 1 ≤ 1 / k' ^ 2 := (one_le_div (sq_pos_of_pos hk'_pos)).mpr (by nlinarith)
        have h2 : (δ / k') ^ 2 ≤ 1 / k' ^ 2 := by
          rw [div_pow]; apply div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
        have h3 : (3 / k') ^ 2 = 9 / k' ^ 2 := by rw [div_pow]; norm_num
        rw [h3]
        calc 1 + (δ / k') ^ 2 ≤ 1 / k' ^ 2 + 1 / k' ^ 2 := add_le_add h1 h2
          _ = 2 / k' ^ 2 := by ring
          _ ≤ 9 / k' ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      have hδk : δ / k' ≤ 1 / k' := div_le_div_of_nonneg_right hδ_le1 hk'_pos.le
      calc δ / k' + Real.sqrt (1 + (δ / k') ^ 2) ≤ 1 / k' + 3 / k' := add_le_add hδk hrt
        _ = 4 / k' := by ring
    calc (∫ φ in (0 : ℝ)..δ, g φ)
        ≤ (1 / (1 - ε)) * Real.arsinh (δ / k') := by rwa [← harsinh]
      _ ≤ (1 / (1 - ε)) * Real.log (4 / k') :=
          mul_le_mul_of_nonneg_left harsinh_le (by positivity)
  have hpart2 : (∫ φ in δ..(Real.pi / 2), g φ) ≤ (Real.pi / 2) / Real.sin δ := by
    calc (∫ φ in δ..(Real.pi / 2), g φ)
        ≤ ∫ _φ in δ..(Real.pi / 2), (Real.sin δ)⁻¹ := by
            refine intervalIntegral.integral_mono_on hδ_lt_pi2.le
              (hg_cont.intervalIntegrable δ (Real.pi / 2)) intervalIntegrable_const fun φ hφ => ?_
            have hsin_le : Real.sin δ ≤ Real.sin φ :=
              Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ.2 hφ.1
            exact inv_anti₀ hsin_δ (by
              calc Real.sin δ = Real.sqrt (Real.sin δ ^ 2) := (Real.sqrt_sq hsin_δ.le).symm
                _ ≤ Real.sqrt (Real.sin φ ^ 2 + k' ^ 2 * Real.cos φ ^ 2) :=
                    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k', sq_nonneg (Real.cos φ)]))
      _ = (Real.pi / 2 - δ) / Real.sin δ := by simp [div_eq_mul_inv]
      _ ≤ (Real.pi / 2) / Real.sin δ := div_le_div_of_nonneg_right (by linarith) hsin_δ.le
  linarith [hsplit, hpart1, hpart2]

/-- **Unconditional sharp elliptic-integral ratio inequality (`v8`)**:
    for ALL `u > 0`, `K(tanh u) / K'(tanh u) ≤ (2 / π) * (u + log 2)`! -/
theorem ellipK_ratio_tanh_le {u : ℝ} (hu : 0 < u) :
    ellipK (Real.tanh u) / ellipK' (Real.tanh u) ≤ (2 / Real.pi) * (u + Real.log 2) := by
  have hkey : (Real.pi / 2) * (ellipK (Real.tanh u) / ellipK' (Real.tanh u)) ≤ u + Real.log 2 := by
    by_contra hlt
    push Not at hlt
    set LHS : ℝ := (Real.pi / 2) * (ellipK (Real.tanh u) / ellipK' (Real.tanh u))
    set U : ℝ := u + Real.log 2
    have hUpos : 0 < U := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    let ε : ℝ := min (1 / 4) ((LHS - U) / (2 * LHS))
    have hLHS_pos : 0 < LHS := by linarith
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hgap : (1 / (1 - ε)) * U < LHS := by
      have hc : 0 < 1 - ε := by linarith
      rw [one_div, inv_mul_lt_iff₀ hc]
      have hεle : ε ≤ (LHS - U) / (2 * LHS) := min_le_right _ _
      have hεL : ε * LHS ≤ (LHS - U) / 2 := by
        have := mul_le_mul_of_nonneg_right hεle hLHS_pos.le
        have hsimp : (LHS - U) / (2 * LHS) * LHS = (LHS - U) / 2 := by
          field_simp [hLHS_pos.ne']
        linarith
      linarith
    obtain ⟨C, hC⟩ := ellipK_le_log_eps hε0 hε1
    have hbound : ∀ n : ℕ, 1 ≤ n →
        LHS ≤ (1 / (1 - ε)) * U + (2 : ℝ) ^ (-(n : ℤ)) * max C 0 := by
      intro n hn
      obtain ⟨hk0, hk1⟩ := landenK_mem_Ioo hu n
      have hiter := ellipK_ratio_iter hu n
      have hK_le := hC (landenK u n) hk0 hk1
      have hK'_ge := pi_div_two_le_ellipK' hk0 hk1
      have hK'_pos : 0 < ellipK' (landenK u n) := lt_of_lt_of_le (by linarith [Real.pi_pos]) hK'_ge
      have hK_nn : 0 ≤ ellipK (landenK u n) := by
        unfold ellipK
        exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => by positivity
      have hdiv_le : (Real.pi / 2) * (ellipK (landenK u n) / ellipK' (landenK u n)) ≤
          ellipK (landenK u n) := by
        have h1 : ellipK (landenK u n) / ellipK' (landenK u n) ≤
            ellipK (landenK u n) / (Real.pi / 2) :=
          div_le_div_of_nonneg_left hK_nn (by linarith [Real.pi_pos]) hK'_ge
        have hmul := mul_le_mul_of_nonneg_left h1 (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2)
        have hcancel : (Real.pi / 2) * (ellipK (landenK u n) / (Real.pi / 2)) =
            ellipK (landenK u n) := mul_div_cancel₀ _ (by linarith [Real.pi_pos])
        linarith
      have hLHS_eq : LHS = (2 : ℝ) ^ (-(n : ℤ)) *
          ((Real.pi / 2) * (ellipK (landenK u n) / ellipK' (landenK u n))) := by
        rw [hiter]
        have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n (by norm_num))]
        dsimp only [LHS]
        calc (Real.pi / 2) * (ellipK (Real.tanh u) / ellipK' (Real.tanh u))
            = 1 * ((Real.pi / 2) * (ellipK (Real.tanh u) / ellipK' (Real.tanh u))) := by ring
          _ = ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n) *
                ((Real.pi / 2) * (ellipK (Real.tanh u) / ellipK' (Real.tanh u))) := by rw [hpow]
          _ = _ := by ring
      have hlog_le := landenK'_log_bound hu n hn
      rw [hLHS_eq]
      calc (2 : ℝ) ^ (-(n : ℤ)) *
            ((Real.pi / 2) * (ellipK (landenK u n) / ellipK' (landenK u n)))
          ≤ (2 : ℝ) ^ (-(n : ℤ)) * ellipK (landenK u n) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ((1 / (1 - ε)) * Real.log (4 / landenK' u n) + max C 0) :=
            mul_le_mul_of_nonneg_left
              (by change ellipK (landenK u n) ≤ (1 / (1 - ε)) * Real.log (4 / landenK' u n) + C at hK_le
                  linarith [le_max_left C 0]) (by positivity)
        _ = (1 / (1 - ε)) * ((2 : ℝ) ^ (-(n : ℤ)) * Real.log (4 / landenK' u n)) +
              (2 : ℝ) ^ (-(n : ℤ)) * max C 0 := by ring
        _ ≤ (1 / (1 - ε)) * U + (2 : ℝ) ^ (-(n : ℤ)) * max C 0 := by
            linarith [mul_le_mul_of_nonneg_left hlog_le (div_nonneg zero_le_one (by linarith : 0 ≤ 1 - ε))]
    have hdiff_pos : 0 < LHS - (1 / (1 - ε)) * U := by linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hdiff_pos (by linarith [le_max_right C 0] : 0 < max C 0 + 1))
      (by norm_num : (2⁻¹ : ℝ) < 1)
    have hb := hbound (N + 1) (by omega)
    have hpow_le : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) ≤ (2⁻¹ : ℝ) ^ N := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hterm : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) * max C 0 < LHS - (1 / (1 - ε)) * U := by
      have h1 : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) * max C 0 ≤ (2⁻¹ : ℝ) ^ N * (max C 0 + 1) :=
        mul_le_mul hpow_le (by linarith [le_max_right C 0]) (le_max_right C 0) (by positivity)
      have h2 : (2⁻¹ : ℝ) ^ N * (max C 0 + 1) < LHS - (1 / (1 - ε)) * U :=
        (lt_div_iff₀ (by linarith [le_max_right C 0])).mp hN
      linarith
    linarith
  have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ 2 / Real.pi)
  have hcancel : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

/-- **Unconditional Hale–Trefethen conformal-strip modulus bound (`v8`)**:
    zero unproved `K / K'` hypothesis! Directly chains `ellipK_ratio_tanh_le` into
    `hale_trefethen_of_ellipK_ratio_le`. -/
theorem hale_trefethen_unconditional {u : ℝ} (hu : 0 < u) :
    haleTrefethenLB (Real.pi / (4 * u)) <
      (Real.pi / 2) * (ellipK' (Real.tanh u) / ellipK (Real.tanh u)) := by
  obtain ⟨h0, h1⟩ := landenK_mem_Ioo hu 0
  have h0' : 0 < Real.tanh u := h0
  have h1' : Real.tanh u < 1 := h1
  have hK_pos : 0 < ellipK (Real.tanh u) := by
    rw [ellipK_eq_agmInt h0'.le h1']
    have hk'_pos : 0 < Real.sqrt (1 - Real.tanh u ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hk'_lt : Real.sqrt (1 - Real.tanh u ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; nlinarith
    linarith [agmInt_one_ge_pi_div_two hk'_pos hk'_lt, Real.pi_pos]
  have hK'_pos : 0 < ellipK' (Real.tanh u) :=
    lt_of_lt_of_le (by linarith [Real.pi_pos]) (pi_div_two_le_ellipK' h0 h1)
  have h := hale_trefethen_of_ellipK_ratio_le hu (div_pos hK_pos hK'_pos) (ellipK_ratio_tanh_le hu)
  have heq : (Real.pi / 2) / (ellipK (Real.tanh u) / ellipK' (Real.tanh u)) =
      (Real.pi / 2) * (ellipK' (Real.tanh u) / ellipK (Real.tanh u)) := by
    field_simp [hK_pos.ne', hK'_pos.ne']
  rwa [heq] at h

end

end DbSp2sBridges.ConfCCStripV7
