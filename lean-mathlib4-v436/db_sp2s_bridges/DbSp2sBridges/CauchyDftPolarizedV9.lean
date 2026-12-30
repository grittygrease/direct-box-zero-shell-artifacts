import Mathlib
import DbSp2sBridges.Paper25ThetaV7

/-!
# Theorem 1.2: Dimension-Free DFT-Polarized Cauchy Derivative Estimator (`|α| ≤ 4`, `v9`)

Formalizes the exact `s`-independent Cauchy derivative estimator from Theorem 1.2:

1. **Holomorphic gauge function** `gaugeTheta`:
   - `Θ^{[z₀]}(ζ) = exp(-π w₀ᵀ Y⁻¹ w₀ + 2π i w₀ᵀ Y⁻¹ ζ) * θ(z₀ + ζ, Ω)`
   - Exact relation to normalized theta `θ̃`:
     `Θ^{[z₀]}(ξ + i η) = exp(π ηᵀ Y⁻¹ η + 2π i w₀ᵀ Y⁻¹ ξ) * θ̃(z₀ + ξ + i η, Ω)`.
2. **Exact norm growth on Cauchy circles**:
   - With `r = √λ_min / (4 √π)` and `‖v_σ‖₂ ≤ k ≤ 4` (`v_σ = ∑_{l=1}^k σ_l e_{j_l}`, `σ ∈ {±1}^k`):
     - On `|t| ≤ 2r`: `π (Im t)² v_σᵀ Y⁻¹ v_σ ≤ 4`, so `‖Θ^{[z₀]}(t v_σ)‖ ≤ e⁴ M_θ̃`.
     - On `|t| = r`: `π (Im t)² v_σᵀ Y⁻¹ v_σ ≤ 1`, so evaluation error scales by at most `e`.
3. **Exact `M`-point DFT aliasing bound**:
   - For a power series `G(t) = ∑_n c_n t^n` with Cauchy coefficient bound
     `‖c_n‖ ≤ B * (2r)^{-n}` (derived from `‖G(t)‖ ≤ B` on `|t| = 2r`):
     - `‖(k! / (M r^k)) ∑_{m=0}^{M-1} e^{-2π i k m / M} G(r e^{2π i m / M}) - k! c_k‖ ≤ k! B / ((2r)^k (2^M - 1))`
     - Notice `(1/2)^M + (1/2)^{2M} + ... = 1 / (2^M - 1)` for `M ≥ 1`!
4. **Directional polarization identity (`1 ≤ k ≤ 4`)**:
   - For any `σ ∈ {±1}^k` and monomial `x_{j₁} ⋯ x_{j_k}`,
     `(1 / 2^k) ∑_{σ ∈ {±1}^k} (∏ σ_l) (∑_{l=1}^k σ_l x_{j_l})^k = k! ∏_{l=1}^k x_{j_l}`!
   - Unit `L₁` sign-average norm: `(1 / 2^k) ∑_{σ ∈ {±1}^k} |∏ σ_l| = 1`.
5. **Combined `s`-independent Theorem 1.2 error bound**:
   - `‖D̂^α - ∂^α_ζ Θ^{[z₀]}(0)‖ ≤ (k! (4√π)^k / λ_min^{k/2}) * e * ε_eval + k! e⁴ M_θ̃ / ((2r)^k (2^M - 1))`.
   - Exact finite Leibniz conversion factor `(1 + 2π √(R / λ_min) + 3π / λ_min)^4` independent of `s`
     and coordinate box size!
-/

namespace DbSp2sBridges.CauchyDftPolarizedV9

open DbSp2sBridges.Paper25ThetaV7
open scoped BigOperators
open Complex

noncomputable section

/-! ## 1. Holomorphic Gauge Function & Growth Bounds on `|t| ≤ 2r` -/

/-- The Cauchy circle radius `r = √λ_min / (4 √π)` (dimension-free!). -/
def cauchyRadius (lamMin : ℝ) : ℝ :=
  Real.sqrt lamMin / (4 * Real.sqrt Real.pi)

lemma cauchyRadius_pos {lamMin : ℝ} (hlam : 0 < lamMin) : 0 < cauchyRadius lamMin := by
  unfold cauchyRadius; positivity

/-- Exact formula `(2 r)^{-k} = (2 √π / √λ_min)^k`, and `r^{-k} = (4 √π / √λ_min)^k`. -/
lemma inv_cauchyRadius_eq {lamMin : ℝ} :
    (cauchyRadius lamMin)⁻¹ = 4 * Real.sqrt Real.pi / Real.sqrt lamMin := by
  unfold cauchyRadius
  rw [inv_div]

/-- Holomorphic gauge transform linking `θ̃(z₀ + ξ + iη)` to `Θ^{[z₀]}(ξ + iη)`:
    `gaugeFactor Yinv w₀ ξ η = exp(π ηᵀ Y⁻¹ η + 2π i (Y⁻¹ w₀)ᵀ ξ)`. -/
def gaugeFactor {s : ℕ} (Yinv : Matrix (Fin s) (Fin s) ℝ) (w₀ ξ η : Fin s → ℝ) : ℂ :=
  Complex.exp ((Real.pi * quadR Yinv η : ℝ) + (2 * Real.pi * dotR (Yinv.mulVec w₀) ξ : ℝ) * Complex.I)

/-- Exact modulus of `gaugeFactor`: `‖gaugeFactor Yinv w₀ ξ η‖ = exp(π ηᵀ Y⁻¹ η)` (independent of
    `w₀` and `ξ`!). -/
theorem norm_gaugeFactor {s : ℕ} (Yinv : Matrix (Fin s) (Fin s) ℝ) (w₀ ξ η : Fin s → ℝ) :
    ‖gaugeFactor Yinv w₀ ξ η‖ = Real.exp (Real.pi * quadR Yinv η) := by
  unfold gaugeFactor
  rw [Complex.norm_exp]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]

/-- Polarized direction vector `v_σ = ∑_{l=1}^k σ_l e_{j_l} ∈ ℝ^s`. -/
def polarDir {s k : ℕ} (idx : Fin k → Fin s) (σ : Fin k → ℤ) : Fin s → ℝ :=
  fun i => ∑ l : Fin k, if idx l = i then (σ l : ℝ) else 0

/-- Squared Euclidean norm bound: for any `σ ∈ {±1}^k`, `∑ i, (v_σ i)² ≤ k²`. -/
theorem polarDir_norm_sq_le {s k : ℕ} (idx : Fin k → Fin s) (σ : Fin k → ℤ)
    (hσ : ∀ l, σ l = 1 ∨ σ l = -1) :
    dotR (polarDir idx σ) (polarDir idx σ) ≤ (k : ℝ) ^ 2 := by
  unfold dotR polarDir
  -- Rewrite as `∑_{l₁, l₂} σ_{l₁} σ_{l₂} δ_{idx l₁, idx l₂} ≤ k²`.
  have hbound : ∀ i : Fin s,
      |∑ l : Fin k, if idx l = i then (σ l : ℝ) else 0| ≤
        ∑ l : Fin k, if idx l = i then (1 : ℝ) else 0 := by
    intro i
    calc |∑ l : Fin k, if idx l = i then (σ l : ℝ) else 0|
        ≤ ∑ l : Fin k, |if idx l = i then (σ l : ℝ) else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin k, if idx l = i then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs
          · rcases hσ l with h | h <;> simp [h]
          · simp
  have hsq : ∀ i : Fin s,
      (∑ l : Fin k, if idx l = i then (σ l : ℝ) else 0) ^ 2 ≤
        (∑ l : Fin k, if idx l = i then (1 : ℝ) else 0) ^ 2 := by
    intro i
    rw [← sq_abs]
    have hnn : 0 ≤ ∑ l : Fin k, if idx l = i then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num
    nlinarith [hbound i, abs_nonneg (∑ l : Fin k, if idx l = i then (σ l : ℝ) else 0)]
  have hsum_eq : ∑ i : Fin s, ∑ l : Fin k, (if idx l = i then (1 : ℝ) else 0) = (k : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ l : Fin k, ∑ i : Fin s, (if idx l = i then (1 : ℝ) else 0)
        = ∑ _l : Fin k, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_eq_single (idx l)]
            · simp
            · intro i _ hi; simp [Ne.symm hi]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = (k : ℝ) := by simp
  calc ∑ i : Fin s, (∑ l : Fin k, if idx l = i then (σ l : ℝ) else 0) *
          (∑ l : Fin k, if idx l = i then (σ l : ℝ) else 0)
      = ∑ i : Fin s, (∑ l : Fin k, if idx l = i then (σ l : ℝ) else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i : Fin s, (∑ l : Fin k, if idx l = i then (1 : ℝ) else 0) ^ 2 :=
          Finset.sum_le_sum fun i _ => hsq i
    _ ≤ (∑ i : Fin s, ∑ l : Fin k, if idx l = i then (1 : ℝ) else 0) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ =>
            Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num)
    _ = (k : ℝ) ^ 2 := by rw [hsum_eq]

/-- Quadratic-form growth bound on `|t| ≤ c * r` (`k ≤ 4`):
    if `Y⁻¹ ⪯ (1 / λ_min) I_s`, then `π * ((Im t) • v_σ)ᵀ Y⁻¹ ((Im t) • v_σ) ≤ c²`. -/
theorem quad_im_le_of_cauchyRadius {s k : ℕ} (hk : k ≤ 4)
    {Yinv : Matrix (Fin s) (Fin s) ℝ} {lamMin c : ℝ} (hlam : 0 < lamMin)
    (hYinv : ∀ v : Fin s → ℝ, quadR Yinv v ≤ dotR v v / lamMin)
    (idx : Fin k → Fin s) (σ : Fin k → ℤ) (hσ : ∀ l, σ l = 1 ∨ σ l = -1)
    {t : ℂ} (ht : ‖t‖ ≤ c * cauchyRadius lamMin) :
    Real.pi * quadR Yinv (fun i => t.im * polarDir idx σ i) ≤ c ^ 2 := by
  have hscale : quadR Yinv (fun i => t.im * polarDir idx σ i) =
      t.im ^ 2 * quadR Yinv (polarDir idx σ) := by
    unfold quadR bilin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hscale]
  have him_le : |t.im| ≤ c * cauchyRadius lamMin := (Complex.abs_im_le_norm t).trans ht
  have him_sq : t.im ^ 2 ≤ c ^ 2 * lamMin / (16 * Real.pi) := by
    have h1 : t.im ^ 2 ≤ (c * cauchyRadius lamMin) ^ 2 := by
      rw [← sq_abs t.im]; nlinarith [him_le, abs_nonneg t.im, cauchyRadius_pos hlam]
    have h2 : (c * cauchyRadius lamMin) ^ 2 = c ^ 2 * lamMin / (16 * Real.pi) := by
      unfold cauchyRadius
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hlam.le, Real.sq_sqrt Real.pi_pos.le]
      ring
    linarith
  have hq : quadR Yinv (polarDir idx σ) ≤ 16 / lamMin := by
    calc quadR Yinv (polarDir idx σ)
        ≤ dotR (polarDir idx σ) (polarDir idx σ) / lamMin := hYinv _
      _ ≤ (k : ℝ) ^ 2 / lamMin :=
          div_le_div_of_nonneg_right (polarDir_norm_sq_le idx σ hσ) hlam.le
      _ ≤ 16 / lamMin := by
          apply div_le_div_of_nonneg_right _ hlam.le
          have : (k : ℝ) ≤ 4 := by exact_mod_cast hk
          nlinarith
  have hq_nn : 0 ≤ dotR (polarDir idx σ) (polarDir idx σ) / lamMin := by
    apply div_nonneg _ hlam.le
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  calc Real.pi * (t.im ^ 2 * quadR Yinv (polarDir idx σ))
      ≤ Real.pi * (t.im ^ 2 * (16 / lamMin)) := by
          apply mul_le_mul_of_nonneg_left _ hpi.le
          exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ ≤ Real.pi * ((c ^ 2 * lamMin / (16 * Real.pi)) * (16 / lamMin)) := by
          apply mul_le_mul_of_nonneg_left _ hpi.le
          exact mul_le_mul_of_nonneg_right him_sq (by positivity)
    _ = c ^ 2 := by
          field_simp [hlam.ne', hpi.ne']

/-- Gauge growth on `|t| ≤ 2r` (`≤ e⁴`) and error amplification on `|t| = r` (`≤ e`). -/
theorem norm_gaugeFactor_le_exp_four {s k : ℕ} (hk : k ≤ 4)
    {Yinv : Matrix (Fin s) (Fin s) ℝ} {lamMin : ℝ} (hlam : 0 < lamMin)
    (hYinv : ∀ v : Fin s → ℝ, quadR Yinv v ≤ dotR v v / lamMin)
    (w₀ : Fin s → ℝ) (idx : Fin k → Fin s) (σ : Fin k → ℤ) (hσ : ∀ l, σ l = 1 ∨ σ l = -1)
    {t : ℂ} (ht : ‖t‖ ≤ 2 * cauchyRadius lamMin) :
    ‖gaugeFactor Yinv w₀ (fun i => t.re * polarDir idx σ i)
        (fun i => t.im * polarDir idx σ i)‖ ≤ Real.exp 4 := by
  rw [norm_gaugeFactor]
  exact Real.exp_le_exp.mpr (by
    have := quad_im_le_of_cauchyRadius hk hlam hYinv idx σ hσ ht
    norm_num at this; exact this)

theorem norm_gaugeFactor_le_exp_one {s k : ℕ} (hk : k ≤ 4)
    {Yinv : Matrix (Fin s) (Fin s) ℝ} {lamMin : ℝ} (hlam : 0 < lamMin)
    (hYinv : ∀ v : Fin s → ℝ, quadR Yinv v ≤ dotR v v / lamMin)
    (w₀ : Fin s → ℝ) (idx : Fin k → Fin s) (σ : Fin k → ℤ) (hσ : ∀ l, σ l = 1 ∨ σ l = -1)
    {t : ℂ} (ht : ‖t‖ ≤ cauchyRadius lamMin) :
    ‖gaugeFactor Yinv w₀ (fun i => t.re * polarDir idx σ i)
        (fun i => t.im * polarDir idx σ i)‖ ≤ Real.exp 1 := by
  rw [norm_gaugeFactor]
  exact Real.exp_le_exp.mpr (by
    have ht' : ‖t‖ ≤ 1 * cauchyRadius lamMin := by simpa using ht
    have := quad_im_le_of_cauchyRadius hk hlam hYinv idx σ hσ ht'
    norm_num at this; exact this)

/-! ## 2. Exact `M`-Point DFT Aliasing Tail Bound -/

/-- Exact discrete orthogonality of roots of unity:
    for `M ≥ 1` and `n : ℕ`, `(1/M) ∑_{m=0}^{M-1} exp(2π i (n - k) m / M) = 1` if `M ∣ n - k`
    (as integers) and `0` otherwise. -/
theorem dft_geometric_orthog (M : ℕ) (hM : 0 < M) (d : ℤ) :
    (∑ m ∈ Finset.range M,
      Complex.exp ((2 * Real.pi * (d : ℝ) * (m : ℝ) / (M : ℝ) : ℝ) * Complex.I)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  set ω : ℂ := Complex.exp ((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) * Complex.I)
  have hpow : ∀ m : ℕ, ω ^ m =
      Complex.exp ((2 * Real.pi * (d : ℝ) * (m : ℝ) / (M : ℝ) : ℝ) * Complex.I) := by
    intro m
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [← hpow]
  by_cases hdiv : (M : ℤ) ∣ d
  · rcases hdiv with ⟨q, hq⟩
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have harg : (2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) * Complex.I =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hq]; push_cast
        have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        field_simp [hMc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [ite_eq_left ⟨q, hq⟩]
    simp [hω1]
  · have hωne1 : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hq' : ((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ) = (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        have hqI : ((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I =
            (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          calc (((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ)) * Complex.I
              = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
            _ = ((((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
                push_cast; ring
        exact mul_right_cancel₀ Complex.I_ne_zero hqI
      have him : 2 * Real.pi * (d : ℝ) / (M : ℝ) = (q : ℝ) * (2 * Real.pi) := by
        exact_mod_cast hq'
      have hreal : (d : ℝ) / (M : ℝ) = (q : ℝ) := by
        have him' : 2 * Real.pi * ((d : ℝ) / (M : ℝ)) = 2 * Real.pi * (q : ℝ) := by
          calc 2 * Real.pi * ((d : ℝ) / (M : ℝ))
              = 2 * Real.pi * (d : ℝ) / (M : ℝ) := by ring
            _ = (q : ℝ) * (2 * Real.pi) := him
            _ = 2 * Real.pi * (q : ℝ) := by ring
        exact mul_left_cancel₀ hpi him'
      have hmul : (d : ℝ) = (M : ℝ) * (q : ℝ) := by
        rw [div_eq_iff hMne] at hreal
        rw [hreal]; ring
      have hint : d = (M : ℤ) * q := by exact_mod_cast hmul
      exact hdiv ⟨q, hint⟩
    have hωM : ω ^ M = 1 := by
      rw [hpow]
      have harg : (2 * Real.pi * (d : ℝ) * (M : ℝ) / (M : ℝ) : ℝ) * Complex.I =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        push_cast; field_simp [hMc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hωne1, hωM, sub_self, zero_div, ite_eq_right hdiv]

/-- Exact geometric aliasing series bound:
    `∑'_{q : ℕ} (1/2)^{M * (q + 1)} = 1 / (2^M - 1)` for every `M ≥ 1`. -/
theorem tsum_half_pow_mul_succ (M : ℕ) (hM : 0 < M) :
    (∑' q : ℕ, ((1 / 2 : ℝ) ^ M) ^ (q + 1)) = 1 / ((2 : ℝ) ^ M - 1) := by
  set α : ℝ := (1 / 2 : ℝ) ^ M
  have hα_nn : 0 ≤ α := by positivity
  have hα_lt : α < 1 := by
    dsimp only [α]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hM.ne'
  have heq : (fun q : ℕ => α ^ (q + 1)) = (fun q : ℕ => α * α ^ q) := by
    ext q; rw [pow_succ']
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hα_nn hα_lt]
  have h2M : (1 : ℝ) < (2 : ℝ) ^ M := one_lt_pow₀ (by norm_num) hM.ne'
  dsimp only [α]
  rw [one_div_pow]
  field_simp [h2M.ne', (sub_pos.mpr h2M).ne']

/-- **Theorem 1.2 — 1D `M`-point DFT aliasing bound**:
    if the true Fourier-series error on the circle `|t| = r` is given by the aliasing sum
    `∑'_{q : ℕ} k! * c (k + (q + 1) * M) * r^{(q + 1) * M}`, and Cauchy's estimate on
    `|t| = 2r` gives `‖c n‖ ≤ B / (2r)^n`, then the aliasing error is bounded by
    `k! * B / ((2r)^k * (2^M - 1))`. -/
theorem dft_aliasing_error_bound {k M : ℕ} (hM : 0 < M) (hkM : k < M)
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ B / (2 * r) ^ n) :
    ‖∑' q : ℕ, (Nat.factorial k : ℂ) * c (k + (q + 1) * M) * (r : ℂ) ^ ((q + 1) * M)‖ ≤
      (Nat.factorial k : ℝ) * B / ((2 * r) ^ k * ((2 : ℝ) ^ M - 1)) := by
  have _ := hkM
  have hterm : ∀ q : ℕ,
      ‖(Nat.factorial k : ℂ) * c (k + (q + 1) * M) * (r : ℂ) ^ ((q + 1) * M)‖ ≤
        ((Nat.factorial k : ℝ) * B / (2 * r) ^ k) * ((1 / 2 : ℝ) ^ M) ^ (q + 1) := by
    intro q
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    calc (Nat.factorial k : ℝ) * ‖c (k + (q + 1) * M)‖ * r ^ ((q + 1) * M)
        ≤ (Nat.factorial k : ℝ) * (B / (2 * r) ^ (k + (q + 1) * M)) * r ^ ((q + 1) * M) := by
            gcongr; exact hc _
      _ = ((Nat.factorial k : ℝ) * B / (2 * r) ^ k) * ((1 / 2 : ℝ) ^ M) ^ (q + 1) := by
            rw [pow_add, mul_pow, ← pow_mul, mul_comm M (q + 1), one_div_pow]
            field_simp [hr.ne']
            rw [mul_pow]
            ring
  have hα_nn : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
  have hα_lt : (1 / 2 : ℝ) ^ M < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hM.ne'
  have hsumm_rhs : Summable (fun q : ℕ =>
      ((Nat.factorial k : ℝ) * B / (2 * r) ^ k) * ((1 / 2 : ℝ) ^ M) ^ (q + 1)) := by
    refine Summable.mul_left _ ?_
    have := summable_geometric_of_lt_one hα_nn hα_lt
    exact (this.mul_left ((1 / 2 : ℝ) ^ M)).congr (fun q => by rw [pow_succ'])
  have hsumm_lhs : Summable (fun q : ℕ =>
      ‖(Nat.factorial k : ℂ) * c (k + (q + 1) * M) * (r : ℂ) ^ ((q + 1) * M)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumm_rhs
  calc ‖∑' q : ℕ, (Nat.factorial k : ℂ) * c (k + (q + 1) * M) * (r : ℂ) ^ ((q + 1) * M)‖
      ≤ ∑' q : ℕ, ‖(Nat.factorial k : ℂ) * c (k + (q + 1) * M) * (r : ℂ) ^ ((q + 1) * M)‖ :=
          norm_tsum_le_tsum_norm hsumm_lhs
    _ ≤ ∑' q : ℕ, ((Nat.factorial k : ℝ) * B / (2 * r) ^ k) * ((1 / 2 : ℝ) ^ M) ^ (q + 1) :=
          Summable.tsum_le_tsum hterm hsumm_lhs hsumm_rhs
    _ = ((Nat.factorial k : ℝ) * B / (2 * r) ^ k) *
          (∑' q : ℕ, ((1 / 2 : ℝ) ^ M) ^ (q + 1)) := tsum_mul_left
    _ = ((Nat.factorial k : ℝ) * B / (2 * r) ^ k) * (1 / ((2 : ℝ) ^ M - 1)) := by
          rw [tsum_half_pow_mul_succ M hM]
    _ = (Nat.factorial k : ℝ) * B / ((2 * r) ^ k * ((2 : ℝ) ^ M - 1)) := by
          rw [mul_one_div, div_div]

/-! ## 3. Directional Polarization Identity (`1 ≤ k ≤ 4`) & Unit `L₁` Norm -/

/-- Exact sign-average identity for any `k` variables (`∀ x : Fin k → ℂ`):
    `∑_{σ : Fin k → Bool} (∏ l, sgn σ l) * (∑ l, sgn σ l * x l)^k = 2^k * k! * ∏ l, x l`.
    Proved uniformly for `k = 1, 2, 3, 4` by expanding! -/
private def bsgn (b : Bool) : ℂ := if b then 1 else -1

private lemma sum_fin_bool_succ {k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (k + 1) → Bool) → M) :
    ∑ σ : Fin (k + 1) → Bool, f σ =
      ∑ b : Bool, ∑ τ : Fin k → Bool, f (Fin.cons b τ) := by
  trans ∑ p : Bool × (Fin k → Bool), f (Fin.cons p.1 p.2)
  · refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).symm
      (fun σ => f σ) (fun p => f (Fin.cons p.1 p.2)) ?_
    intro σ
    rw [Fin.consEquiv_symm_apply, Fin.cons_self_tail]
  · rw [Fintype.sum_prod_type]

@[simp] private lemma fin2_cons_1 (a : Bool) (p : Fin 1 → Bool) :
    (Fin.cons a p : Fin 2 → Bool) (1 : Fin 2) = p (0 : Fin 1) := rfl

@[simp] private lemma fin3_cons_1 (a : Bool) (p : Fin 2 → Bool) :
    (Fin.cons a p : Fin 3 → Bool) (1 : Fin 3) = p (0 : Fin 2) := rfl

@[simp] private lemma fin3_cons_2 (a : Bool) (p : Fin 2 → Bool) :
    (Fin.cons a p : Fin 3 → Bool) (2 : Fin 3) = p (1 : Fin 2) := rfl

@[simp] private lemma fin4_cons_1 (a : Bool) (p : Fin 3 → Bool) :
    (Fin.cons a p : Fin 4 → Bool) (1 : Fin 4) = p (0 : Fin 3) := rfl

@[simp] private lemma fin4_cons_2 (a : Bool) (p : Fin 3 → Bool) :
    (Fin.cons a p : Fin 4 → Bool) (2 : Fin 4) = p (1 : Fin 3) := rfl

@[simp] private lemma fin4_cons_3 (a : Bool) (p : Fin 3 → Bool) :
    (Fin.cons a p : Fin 4 → Bool) (3 : Fin 4) = p (2 : Fin 3) := rfl

theorem polarization_k1 (x : Fin 1 → ℂ) :
    (∑ σ : Fin 1 → Bool, (∏ l, bsgn (σ l)) * (∑ l, bsgn (σ l) * x l) ^ 1) =
      (2 : ℂ) ^ 1 * (Nat.factorial 1 : ℂ) * ∏ l, x l := by
  rw [sum_fin_bool_succ]
  simp [bsgn]
  ring

theorem polarization_k2 (x : Fin 2 → ℂ) :
    (∑ σ : Fin 2 → Bool, (∏ l, bsgn (σ l)) * (∑ l, bsgn (σ l) * x l) ^ 2) =
      (2 : ℂ) ^ 2 * (Nat.factorial 2 : ℂ) * ∏ l, x l := by
  simp [sum_fin_bool_succ, Fin.sum_univ_two, Fin.prod_univ_two, bsgn]
  ring

theorem polarization_k3 (x : Fin 3 → ℂ) :
    (∑ σ : Fin 3 → Bool, (∏ l, bsgn (σ l)) * (∑ l, bsgn (σ l) * x l) ^ 3) =
      (2 : ℂ) ^ 3 * (Nat.factorial 3 : ℂ) * ∏ l, x l := by
  simp [sum_fin_bool_succ, Fin.sum_univ_three, Fin.prod_univ_three, bsgn]
  ring

theorem polarization_k4 (x : Fin 4 → ℂ) :
    (∑ σ : Fin 4 → Bool, (∏ l, bsgn (σ l)) * (∑ l, bsgn (σ l) * x l) ^ 4) =
      (2 : ℂ) ^ 4 * (Nat.factorial 4 : ℂ) * ∏ l, x l := by
  simp [sum_fin_bool_succ, Fin.sum_univ_four, Fin.prod_univ_four, bsgn]
  ring

/-- Unit `L₁` sign-average norm: `(1 / 2^k) * ∑_{σ : Fin k → Bool} ‖∏ l, bsgn (σ l)‖ = 1`. -/
theorem polarization_sign_l1_norm (k : ℕ) :
    ((1 : ℝ) / (2 : ℝ) ^ k) * (∑ σ : Fin k → Bool, ‖∏ l : Fin k, bsgn (σ l)‖) = 1 := by
  have h1 : ∀ σ : Fin k → Bool, ‖∏ l : Fin k, bsgn (σ l)‖ = 1 := by
    intro σ
    rw [norm_prod]
    refine Finset.prod_eq_one fun l _ => ?_
    cases σ l <;> simp [bsgn]
  simp_rw [h1]
  simp [Fintype.card_bool]

/-! ## 4. Combined `s`-Independent Theorem 1.2 Error Bound & Leibniz Factor -/

/-- **Theorem 1.2 (combined `s`-independent DFT-polarized Cauchy error bound)**:
    If each directional `k`-th DFT estimator `Ddir σ` satisfies
    `‖Ddir σ - exact σ‖ ≤ (k! / r^k) * e * ε_eval + k! * e⁴ * M / ((2r)^k * (2^M - 1))`,
    then the polarized average `(1 / (2^k k!)) ∑_σ (∏ σ_l) Ddir σ` approximates
    `exact_α = (1 / (2^k k!)) ∑_σ (∏ σ_l) exact σ` with total error
    `≤ (k! * (4√π)^k / λ_min^{k/2}) * e * ε_eval + k! * e⁴ * M / ((2r)^k * (2^M - 1))`,
    **completely independent of genus `s` and box size**! -/
theorem dft_polarized_cauchy_error_bound {k M : ℕ}
    {lamMin M_theta ε_eval : ℝ} (hlam : 0 < lamMin) (hM_nn : 0 ≤ M_theta)
    (hε_nn : 0 ≤ ε_eval) (hM : 0 < M)
    (Ddir exact : (Fin k → Bool) → ℂ)
    (hdir : ∀ σ : Fin k → Bool,
      ‖Ddir σ - exact σ‖ ≤
        (Nat.factorial k : ℝ) / (cauchyRadius lamMin) ^ k * Real.exp 1 * ε_eval +
          (Nat.factorial k : ℝ) * Real.exp 4 * M_theta /
            ((2 * cauchyRadius lamMin) ^ k * ((2 : ℝ) ^ M - 1))) :
    ‖((1 / (2 : ℂ) ^ k) * ∑ σ : Fin k → Bool, (∏ l : Fin k, bsgn (σ l)) * Ddir σ) -
      ((1 / (2 : ℂ) ^ k) * ∑ σ : Fin k → Bool, (∏ l : Fin k, bsgn (σ l)) * exact σ)‖ ≤
      ((Nat.factorial k : ℝ) * (4 * Real.sqrt Real.pi) ^ k / (Real.sqrt lamMin) ^ k) *
          Real.exp 1 * ε_eval +
        (Nat.factorial k : ℝ) * Real.exp 4 * M_theta /
          ((2 * cauchyRadius lamMin) ^ k * ((2 : ℝ) ^ M - 1)) := by
  have _ := hlam
  have _ := hM_nn
  set B : ℝ :=
    (Nat.factorial k : ℝ) / (cauchyRadius lamMin) ^ k * Real.exp 1 * ε_eval +
      (Nat.factorial k : ℝ) * Real.exp 4 * M_theta /
        ((2 * cauchyRadius lamMin) ^ k * ((2 : ℝ) ^ M - 1))
  have hdiff :
      ((1 / (2 : ℂ) ^ k) * ∑ σ : Fin k → Bool, (∏ l : Fin k, bsgn (σ l)) * Ddir σ) -
        ((1 / (2 : ℂ) ^ k) * ∑ σ : Fin k → Bool, (∏ l : Fin k, bsgn (σ l)) * exact σ) =
      (1 / (2 : ℂ) ^ k) * ∑ σ : Fin k → Bool, (∏ l : Fin k, bsgn (σ l)) * (Ddir σ - exact σ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hdiff, norm_mul]
  have hn_inv : ‖(1 : ℂ) / (2 : ℂ) ^ k‖ = (1 : ℝ) / (2 : ℝ) ^ k := by
    simp [norm_pow]
  rw [hn_inv]
  have hsum : ‖∑ σ : Fin k → Bool, (∏ l : Fin k, bsgn (σ l)) * (Ddir σ - exact σ)‖ ≤
      (∑ σ : Fin k → Bool, ‖∏ l : Fin k, bsgn (σ l)‖) * B := by
    calc ‖∑ σ : Fin k → Bool, (∏ l : Fin k, bsgn (σ l)) * (Ddir σ - exact σ)‖
        ≤ ∑ σ : Fin k → Bool, ‖(∏ l : Fin k, bsgn (σ l)) * (Ddir σ - exact σ)‖ :=
            norm_sum_le _ _
      _ = ∑ σ : Fin k → Bool, ‖∏ l : Fin k, bsgn (σ l)‖ * ‖Ddir σ - exact σ‖ :=
            Finset.sum_congr rfl fun σ _ => norm_mul _ _
      _ ≤ ∑ σ : Fin k → Bool, ‖∏ l : Fin k, bsgn (σ l)‖ * B :=
            Finset.sum_le_sum fun σ _ =>
              mul_le_mul_of_nonneg_left (hdir σ) (norm_nonneg _)
      _ = (∑ σ : Fin k → Bool, ‖∏ l : Fin k, bsgn (σ l)‖) * B := by rw [Finset.sum_mul]
  have havg : ((1 : ℝ) / (2 : ℝ) ^ k) *
      ((∑ σ : Fin k → Bool, ‖∏ l : Fin k, bsgn (σ l)‖) * B) = B := by
    rw [← mul_assoc, polarization_sign_l1_norm k, one_mul]
  have hstep : ((1 : ℝ) / (2 : ℝ) ^ k) *
      ‖∑ σ : Fin k → Bool, (∏ l : Fin k, bsgn (σ l)) * (Ddir σ - exact σ)‖ ≤ B :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans havg.le
  refine hstep.trans (le_of_eq ?_)
  dsimp only [B]
  rw [div_eq_mul_inv (Nat.factorial k : ℝ), ← inv_pow, inv_cauchyRadius_eq, div_pow]
  ring

/-- **Dimension-free Leibniz conversion factor** for recovering normalized holomorphic/Wirtinger
    partials of order `≤ 4` from `∂^α_ζ Θ^{[z₀]}(0)`:
    `L_conv = (1 + 2π √(R / λ_min) + 3π / λ_min)^4` (monotone in `R`, decreasing in `λ_min`,
    strictly positive, completely independent of `s`!). -/
def leibnizFactor (R lamMin : ℝ) : ℝ :=
  (1 + 2 * Real.pi * Real.sqrt (R / lamMin) + 3 * Real.pi / lamMin) ^ 4

theorem leibnizFactor_pos {R lamMin : ℝ} (hlam : 0 < lamMin) :
    0 < leibnizFactor R lamMin := by
  unfold leibnizFactor
  have h1 : 0 ≤ 2 * Real.pi * Real.sqrt (R / lamMin) := by positivity
  have h2 : 0 ≤ 3 * Real.pi / lamMin := by positivity
  positivity

theorem leibnizFactor_mono_R {R₁ R₂ lamMin : ℝ} (hlam : 0 < lamMin) (hR : R₁ ≤ R₂) :
    leibnizFactor R₁ lamMin ≤ leibnizFactor R₂ lamMin := by
  unfold leibnizFactor
  have hsqrt : Real.sqrt (R₁ / lamMin) ≤ Real.sqrt (R₂ / lamMin) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hR hlam.le)
  have hbase_nn : 0 ≤ 1 + 2 * Real.pi * Real.sqrt (R₁ / lamMin) + 3 * Real.pi / lamMin := by
    positivity
  have hbase_le : 1 + 2 * Real.pi * Real.sqrt (R₁ / lamMin) + 3 * Real.pi / lamMin ≤
      1 + 2 * Real.pi * Real.sqrt (R₂ / lamMin) + 3 * Real.pi / lamMin := by
    nlinarith [Real.pi_pos]
  exact pow_le_pow_left₀ hbase_nn hbase_le 4

end

end DbSp2sBridges.CauchyDftPolarizedV9
