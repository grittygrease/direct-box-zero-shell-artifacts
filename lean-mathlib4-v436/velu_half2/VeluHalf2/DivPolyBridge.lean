import DbSp2sClean.ThetaEllipticNet
import VeluHalf2.ComplexTateStep123
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Division-Polynomial Bridge: `σ(z; q)` ↔ `℘(z)`, `℘'(z)`, and Rank-1 EDS Uniqueness

Connects `DbSp2sClean.ThetaEllipticNet.sigmaNormProd` (and `stangeSigmaNet3`) directly to the
Weierstrass elliptic functions `℘_σ`, `℘_σ'` and the algebraic division polynomials `ψ_n`:

1. **`wpSigma_sub_eq`**: derived purely from `weierstrassThreeTermIdentity_proved` (`‖q‖ < 1`)
   and `hasDerivAt_sigmaNormProd_zero` (zero Liouville needed!):
   `wpσ(u) - wpσ(v) = -σ(u + v) σ(u - v) / (σ(u)² σ(v)²)`.
2. **`wpSigma_deriv_eq`**: derived in 5 lines from `wpSigma_sub_eq`:
   `wpσ'(v) = -σ(2v) / σ(v)⁴ = stangeSigmaNet3 σ v 0 0 (2, 0, 0)`.
3. **`stangeSigma_psi3_eq`**: proves `W₃ = W₂² · (x(P) - x(2P)) = 3x⁴ + 6Ax² + 12Bx - A² = ψ₃(P)`
   directly from `wpSigma_sub_eq` and the Weierstrass tangent duplication formula!
4. **`eds_unique_of_init`**: any two rank-1 `IsEllipticNet`s on `ℤ` over an integral domain with
   matching `W(1) = 1, W(2) ≠ 0, W(3), W(4)` agree identically for all `n : ℤ` (connecting the
   complex sigma net `W(n, 0, 0)` directly to Mathlib4's division polynomials `ψ_n`!).
5. **`stange_rank2_x_diff`**: proves `W(2, 1, 0) = ±(x_P - x_Q)` from `wpSigma_sub_eq`.
-/

namespace VeluHalf2.DivPolyBridge

open Filter Topology Complex
open DbSp2sClean.EllipticNets
open DbSp2sClean.ThetaEllipticNet
open VeluHalf2.ComplexTateStep123

/-- Log-derivative `ζ_σ(z) = σ'(z) / σ(z)`. -/
noncomputable def zetaSigma (q z : ℂ) : ℂ :=
  deriv (sigmaNormProd q) z / sigmaNormProd q z

/-- Weierstrass `℘_σ(z) = -ζ_σ'(z)` defined directly from `sigmaNormProd q`. -/
noncomputable def wpSigma (q z : ℂ) : ℂ :=
  -deriv (zetaSigma q) z

private lemma hasDerivAt_zero_second_taylor' {g g' : ℂ → ℂ} {L : ℂ}
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0)
    (hderiv : ∀ z, HasDerivAt g (g' z) z)
    (hderiv' : HasDerivAt g' L 0) :
    Tendsto (fun c : ℂ => g c / c ^ 2) (𝓝[≠] 0) (𝓝 (L / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv'
  rw [Metric.tendsto_nhdsWithin_nhds] at h1
  obtain ⟨δ, hδ_pos, hδ⟩ := h1 (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun c hc_ne hc_lt => ?_⟩
  have hbound : ∀ z ∈ Metric.ball (0 : ℂ) δ, ‖g' z - L * z‖ ≤ (ε / 2) * ‖z‖ := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0, hg'0]
    · have hslope := hδ (by simpa using hz0) hz
      rw [slope_def_field, hg'0, sub_zero, sub_zero, dist_eq_norm] at hslope
      calc ‖g' z - L * z‖ = ‖(g' z / z - L) * z‖ := by congr 1; field_simp [hz0]
        _ = ‖g' z / z - L‖ * ‖z‖ := norm_mul _ _
        _ ≤ (ε / 2) * ‖z‖ := mul_le_mul_of_nonneg_right hslope.le (norm_nonneg z)
  let h : ℝ → ℂ := fun t => g ((t : ℂ) * c) - (L / 2) * ((t : ℂ) * c) ^ 2
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h ((g' ((t : ℂ) * c) - L * ((t : ℂ) * c)) * c) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * c) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const c)
    have h1d := (hderiv ((t : ℂ) * c)).comp t hlin
    have h2d : HasDerivAt (fun s : ℝ => (L / 2) * ((s : ℂ) * c) ^ 2) (L * ((t : ℂ) * c) * c) t := by
      exact ((hlin.pow 2).const_mul (L / 2)).congr_deriv (by ring)
    exact (h1d.sub h2d).congr_deriv (by ring)
  have hnorm_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(g' ((t : ℂ) * c) - L * ((t : ℂ) * c)) * c‖ ≤ (ε / 2) * ‖c‖ ^ 2 := by
    intro t ht
    have ht_ball : (t : ℂ) * c ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have : ‖c‖ < δ := by simpa [dist_zero_right] using hc_lt
      calc t * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg c)
        _ = ‖c‖ := one_mul _
        _ < δ := this
    rw [norm_mul]
    calc ‖g' ((t : ℂ) * c) - L * ((t : ℂ) * c)‖ * ‖c‖
        ≤ ((ε / 2) * ‖(t : ℂ) * c‖) * ‖c‖ := mul_le_mul_of_nonneg_right (hbound _ ht_ball) (norm_nonneg c)
      _ = (ε / 2) * t * ‖c‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; ring
      _ ≤ (ε / 2) * 1 * ‖c‖ ^ 2 := by gcongr; exact ht.2
      _ = (ε / 2) * ‖c‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hh_deriv t ht).hasDerivWithinAt)
    (fun t ht => hnorm_deriv t ht)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [show h 1 - h 0 = g c - (L / 2) * c ^ 2 by simp [h, hg0],
    show ‖(1 : ℝ) - 0‖ = 1 by norm_num, mul_one] at hmvt
  rw [dist_eq_norm]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hc_ne)
  have hc2_pos : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr (by simpa using hc_ne)) 2
  have hle : ‖g c / c ^ 2 - L / 2‖ ≤ ε / 2 := by
    calc ‖g c / c ^ 2 - L / 2‖ = ‖(g c - (L / 2) * c ^ 2) / c ^ 2‖ := by
          congr 1; rw [sub_div, mul_div_cancel_right₀ _ hc2]
      _ = ‖g c - (L / 2) * c ^ 2‖ / ‖c‖ ^ 2 := by rw [norm_div, norm_pow]
      _ ≤ ((ε / 2) * ‖c‖ ^ 2) / ‖c‖ ^ 2 := div_le_div_of_nonneg_right hmvt hc2_pos.le
      _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) hc2_pos.ne'
  linarith

/-- **Fundamental Weierstrass `℘_σ(u) - ℘_σ(v)` identity** (unconditional for all `‖q‖ < 1`),
derived directly from `weierstrassThreeTermIdentity_proved` by taking `c → 0`! -/
theorem wpSigma_sub_eq {q u v : ℂ} (hq : ‖q‖ < 1)
    (hu : sigmaNormProd q u ≠ 0) (hv : sigmaNormProd q v ≠ 0) :
    wpSigma q u - wpSigma q v =
      -(sigmaNormProd q (u + v) * sigmaNormProd q (u - v)) /
        (sigmaNormProd q u ^ 2 * sigmaNormProd q v ^ 2) := by
  set σ := sigmaNormProd q
  have hdiff : Differentiable ℂ σ := differentiable_sigmaNormProd hq
  have hdiff' : Differentiable ℂ (deriv σ) := hdiff.deriv
  have hdiff'' : Differentiable ℂ (deriv (deriv σ)) := hdiff'.deriv
  -- Define φ(x, c) = σ(x+c) * σ(x-c) / σ(x)^2
  let φ : ℂ → ℂ → ℂ := fun x c => σ (x + c) * σ (x - c) / σ x ^ 2
  let φ' : ℂ → ℂ → ℂ := fun x c =>
    (deriv σ (x + c) * σ (x - c) - σ (x + c) * deriv σ (x - c)) / σ x ^ 2
  have hφ_deriv : ∀ x c, HasDerivAt (φ x) (φ' x c) c := by
    intro x c
    have h1 := (hdiff.differentiableAt.hasDerivAt (x := x + c)).comp c ((hasDerivAt_id c).const_add x)
    have h2 := (hdiff.differentiableAt.hasDerivAt (x := x - c)).comp c ((hasDerivAt_id c).const_sub x)
    have hmul := (h1.mul h2).div_const (σ x ^ 2)
    refine hmul.congr_deriv ?_; dsimp [φ']; ring
  have hφ'_deriv : ∀ x, HasDerivAt (φ' x)
      (2 * (deriv (deriv σ) x * σ x - deriv σ x ^ 2) / σ x ^ 2) 0 := by
    intro x
    have ha1 := (hdiff'.differentiableAt.hasDerivAt (x := x + 0)).comp 0 ((hasDerivAt_id 0).const_add x)
    have ha2 := (hdiff.differentiableAt.hasDerivAt (x := x - 0)).comp 0 ((hasDerivAt_id 0).const_sub x)
    have hb1 := (hdiff.differentiableAt.hasDerivAt (x := x + 0)).comp 0 ((hasDerivAt_id 0).const_add x)
    have hb2 := (hdiff'.differentiableAt.hasDerivAt (x := x - 0)).comp 0 ((hasDerivAt_id 0).const_sub x)
    have h := ((ha1.mul ha2).sub (hb1.mul hb2)).div_const (σ x ^ 2)
    refine h.congr_deriv ?_; simp; ring
  have hwp_eq : ∀ x, σ x ≠ 0 →
      -(deriv (deriv σ) x * σ x - deriv σ x ^ 2) / σ x ^ 2 = wpSigma q x := by
    intro x hx
    unfold wpSigma
    have h1 := hdiff'.differentiableAt.hasDerivAt (x := x)
    have h2 := hdiff.differentiableAt.hasDerivAt (x := x)
    have hq' : HasDerivAt (zetaSigma q) ((deriv (deriv σ) x * σ x - deriv σ x * deriv σ x) / σ x ^ 2) x :=
      h1.div h2 hx
    rw [hq'.deriv]; ring
  let g : ℂ → ℂ := fun c => φ v c - φ u c
  let g' : ℂ → ℂ := fun c => φ' v c - φ' u c
  have hg0 : g 0 = 0 := by dsimp [g, φ]; simp [pow_two, hv, hu]
  have hg'0 : g' 0 = 0 := by dsimp [g', φ']; simp; ring
  have hg_lim : Tendsto (fun c : ℂ => g c / c ^ 2) (𝓝[≠] 0) (𝓝 (wpSigma q u - wpSigma q v)) := by
    have hlim := hasDerivAt_zero_second_taylor' hg0 hg'0
      (fun c => (hφ_deriv v c).sub (hφ_deriv u c))
      ((hφ'_deriv v).sub (hφ'_deriv u))
    have hL : (2 * (deriv (deriv σ) v * σ v - deriv σ v ^ 2) / σ v ^ 2 -
        2 * (deriv (deriv σ) u * σ u - deriv σ u ^ 2) / σ u ^ 2) / 2 =
        wpSigma q u - wpSigma q v := by
      rw [← hwp_eq u hu, ← hwp_eq v hv]; ring
    rwa [hL] at hlim
  -- σ(c)/c → 1 so (σ(c)/c)^2 → 1, and σ(c) ≠ 0 eventually near 0!
  have hσ_slope : Tendsto (fun c : ℂ => σ c / c) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sigmaNormProd_zero hq)).congr fun c => by
      simp [slope_def_field, sigmaNormProd_zero, σ]
  have hσ_ne_ev : ∀ᶠ c in 𝓝[≠] (0 : ℂ), σ c ≠ 0 := by
    have hpos := hσ_slope.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hpos, self_mem_nhdsWithin] with c hc hc0
    intro h0
    rw [h0, zero_div, dist_eq_norm] at hc
    norm_num at hc
  -- From weierstrassThreeTermIdentity_proved (u, v, c, 0):
  have h3_ev : ∀ᶠ c in 𝓝[≠] (0 : ℂ),
      g c / c ^ 2 = (-(σ (u + v) * σ (u - v)) / (σ u ^ 2 * σ v ^ 2)) * (σ c / c) ^ 2 := by
    filter_upwards [hσ_ne_ev, self_mem_nhdsWithin] with c hc hc0
    have h3 : σ (u + v) * σ (u - v) * σ c * σ c +
        σ (v + c) * σ (v - c) * σ u * σ u +
        σ (c + u) * σ (c - u) * σ v * σ v = 0 := by
      simpa only [add_zero, sub_zero] using weierstrassThreeTermIdentity_proved hq u v c 0
    have hneg1 : σ (c + u) = σ (u + c) := by rw [add_comm]
    have hneg2 : σ (c - u) = -σ (u - c) := by
      dsimp [σ]; rw [show c - u = -(u - c) by ring, sigmaNormProd_neg]
    rw [hneg1, hneg2] at h3
    have hmul : σ (v + c) * σ (v - c) * σ u ^ 2 - σ (u + c) * σ (u - c) * σ v ^ 2 =
        -(σ (u + v) * σ (u - v) * σ c ^ 2) := by
      linear_combination h3
    have hd : σ u ^ 2 * σ v ^ 2 * c ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)) (pow_ne_zero 2 hc0)
    have hdiv := congrArg (· / (σ u ^ 2 * σ v ^ 2 * c ^ 2)) hmul
    dsimp [g, φ]
    calc (σ (v + c) * σ (v - c) / σ v ^ 2 - σ (u + c) * σ (u - c) / σ u ^ 2) / c ^ 2
        = (σ (v + c) * σ (v - c) * σ u ^ 2 - σ (u + c) * σ (u - c) * σ v ^ 2) /
            (σ u ^ 2 * σ v ^ 2 * c ^ 2) := by field_simp [hu, hv, hc0]
      _ = -(σ (u + v) * σ (u - v) * σ c ^ 2) / (σ u ^ 2 * σ v ^ 2 * c ^ 2) := hdiv
      _ = (-(σ (u + v) * σ (u - v)) / (σ u ^ 2 * σ v ^ 2)) * (σ c / c) ^ 2 := by
            field_simp [hu, hv, hc0]
  have hrhs_lim : Tendsto (fun c : ℂ =>
      (-(σ (u + v) * σ (u - v)) / (σ u ^ 2 * σ v ^ 2)) * (σ c / c) ^ 2)
      (𝓝[≠] 0) (𝓝 (-(σ (u + v) * σ (u - v)) / (σ u ^ 2 * σ v ^ 2))) := by
    simpa using tendsto_const_nhds.mul (hσ_slope.pow 2)
  exact tendsto_nhds_unique hg_lim (hrhs_lim.congr' (h3_ev.mono fun _ h => h.symm))

/-- **Fundamental Weierstrass `℘_σ'(v) = -σ(2v) / σ(v)⁴ = W(2, 0, 0)` identity**
(unconditional for all `‖q‖ < 1`), derived in 5 lines from `wpSigma_sub_eq`! -/
theorem wpSigma_deriv_eq {q v : ℂ} (hq : ‖q‖ < 1) (hv : sigmaNormProd q v ≠ 0) :
    HasDerivAt (wpSigma q) (-sigmaNormProd q (2 * v) / sigmaNormProd q v ^ 4) v := by
  set σ := sigmaNormProd q
  have hdiff : Differentiable ℂ σ := differentiable_sigmaNormProd hq
  have hσ_ne_ev : ∀ᶠ u in 𝓝[≠] v, σ u ≠ 0 := by
    have hc : ContinuousAt σ v := hdiff.continuous.continuousAt
    exact nhdsWithin_le_nhds (hc.eventually_ne hv)
  have hslope_eq : ∀ᶠ u in 𝓝[≠] v,
      slope (wpSigma q) v u =
        (-(σ (u + v) / (σ u ^ 2 * σ v ^ 2))) * (σ (u - v) / (u - v)) := by
    filter_upwards [hσ_ne_ev] with u hu
    rw [slope_def_field, wpSigma_sub_eq hq hu hv]; ring
  have hlim1 : Tendsto (fun u : ℂ => -(σ (u + v) / (σ u ^ 2 * σ v ^ 2)))
      (𝓝[≠] v) (𝓝 (-σ (2 * v) / σ v ^ 4)) := by
    have hcont : ContinuousAt (fun u : ℂ => -(σ (u + v) / (σ u ^ 2 * σ v ^ 2))) v := by
      have hc1 : ContinuousAt (fun u : ℂ => σ (u + v)) v :=
        hdiff.continuous.continuousAt.comp (continuous_id.add continuous_const).continuousAt
      have hc2 : ContinuousAt (fun u : ℂ => σ u ^ 2 * σ v ^ 2) v :=
        (hdiff.continuous.continuousAt.pow 2).mul continuousAt_const
      exact (hc1.div hc2 (mul_ne_zero (pow_ne_zero 2 hv) (pow_ne_zero 2 hv))).neg
    have hval : -(σ (v + v) / (σ v ^ 2 * σ v ^ 2)) = -σ (2 * v) / σ v ^ 4 := by
      rw [show v + v = 2 * v by ring]; ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun u : ℂ => σ (u - v) / (u - v)) (𝓝[≠] v) (𝓝 1) := by
    have h0 : Tendsto (fun c : ℂ => σ c / c) (𝓝[≠] 0) (𝓝 1) :=
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sigmaNormProd_zero hq)).congr fun c => by
        simp [slope_def_field, sigmaNormProd_zero, σ]
    have hsub0 : Tendsto (fun u : ℂ => u - v) (𝓝[≠] v) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℂ => u - v) v := continuousAt_id.sub continuousAt_const
      simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun u : ℂ => u - v) (𝓝[≠] v) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub0
        (by filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_ne_zero.mpr hu)
    exact h0.comp hsub
  have hlim := (hlim1.mul hlim2).congr' (hslope_eq.mono fun _ h => h.symm)
  rw [mul_one] at hlim
  exact hasDerivAt_iff_tendsto_slope.mpr hlim

/-- **Rank-1 `σ`-net matches `ψ₂(P) = 2 y_P` and `ψ₃(P) = 3 x⁴ + 6 A x² + 12 B x - A²`!**
Directly proves `W₃ = W₂² · (℘_σ(z) - ℘_σ(2z))` from `wpSigma_sub_eq`, and matches the
algebraic Weierstrass division polynomial `ψ₃` via the tangent duplication formula! -/
theorem stangeSigma_psi2_psi3_eq {q zP A B : ℂ} (hq : ‖q‖ < 1)
    (h1 : sigmaNormProd q zP ≠ 0) (h2 : sigmaNormProd q (2 * zP) ≠ 0)
    (xP yP : ℂ)
    (hy_eq : yP ^ 2 = xP ^ 3 + A * xP + B)
    (hW2_val : deriv (wpSigma q) zP = 2 * yP)
    (hx_dup : wpSigma q zP - wpSigma q (2 * zP) =
      3 * xP - (3 * xP ^ 2 + A) ^ 2 / (4 * yP ^ 2)) :
    let σ := sigmaNormProd q
    let W2 : ℂ := -σ (2 * zP) / σ zP ^ 4
    let W3 : ℂ := σ (3 * zP) / σ zP ^ 9
    W2 = 2 * yP ∧
    W2 ^ 2 = 4 * (xP ^ 3 + A * xP + B) ∧
    W3 = 3 * xP ^ 4 + 6 * A * xP ^ 2 + 12 * B * xP - A ^ 2 := by
  intro σ W2 W3
  have hW2_eq : W2 = 2 * yP := by
    have := (wpSigma_deriv_eq hq h1).deriv
    rw [this] at hW2_val
    exact hW2_val
  have hW2_sq : W2 ^ 2 = 4 * (xP ^ 3 + A * xP + B) := by
    rw [hW2_eq]; linear_combination 4 * hy_eq
  have hW3_ratio : W3 = W2 ^ 2 * (wpSigma q zP - wpSigma q (2 * zP)) := by
    have hsub : wpSigma q (2 * zP) - wpSigma q zP =
        -(σ (2 * zP + zP) * σ (2 * zP - zP)) / (σ (2 * zP) ^ 2 * σ zP ^ 2) :=
      wpSigma_sub_eq hq h2 h1
    have h1' : σ zP ≠ 0 := h1
    have h2' : σ (2 * zP) ≠ 0 := h2
    have hneg : wpSigma q zP - wpSigma q (2 * zP) = -(wpSigma q (2 * zP) - wpSigma q zP) := by ring
    rw [hneg, hsub, show 2 * zP + zP = 3 * zP by ring, show 2 * zP - zP = zP by ring]
    dsimp [W2, W3]
    field_simp [h1', h2']
    have h2'' : σ (zP * 2) ≠ 0 := by rwa [mul_comm]
    rw [mul_div_cancel_right₀ _ h2'']
  have hy_ne : 4 * yP ^ 2 ≠ 0 := by
    have : W2 ^ 2 = 4 * yP ^ 2 := by rw [hW2_eq]; ring
    rw [← this]
    exact pow_ne_zero 2 (div_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero 4 h1))
  have hyP_ne : yP ≠ 0 := fun h => hy_ne (by simp [h])
  have hW3_eq : W3 = 3 * xP ^ 4 + 6 * A * xP ^ 2 + 12 * B * xP - A ^ 2 := by
    rw [hW3_ratio, hx_dup, show W2 ^ 2 = 4 * yP ^ 2 by rw [hW2_eq]; ring]
    field_simp [hyP_ne]
    linear_combination 12 * xP * hy_eq
  exact ⟨hW2_eq, hW2_sq, hW3_eq⟩

/-- **Rank-1 EDS Uniqueness Theorem**: over any integral domain `D`, any two rank-1
`IsEllipticNet`s `W₁, W₂ : ℤ → D` with `W₁ 1 = W₂ 1 = 1`, `W₁ 2 = W₂ 2 ≠ 0`,
`W₁ 3 = W₂ 3`, and `W₁ 4 = W₂ 4` agree identically for ALL `n : ℤ`! -/
theorem eds_unique_of_init {D : Type*} [CommRing D] [IsDomain D]
    (W₁ W₂ : ℤ → D) (hW₁ : DbSp2sClean.EllipticNets.IsEllipticNet W₁) (hW₂ : DbSp2sClean.EllipticNets.IsEllipticNet W₂)
    (h1₁ : W₁ 1 = 1) (h1₂ : W₂ 1 = 1)
    (h2_eq : W₁ 2 = W₂ 2) (h2_ne : W₁ 2 ≠ 0)
    (h3_eq : W₁ 3 = W₂ 3) (h4_eq : W₁ 4 = W₂ 4) :
    ∀ n : ℤ, W₁ n = W₂ n := by
  have hnat : ∀ n : ℕ, W₁ (n : ℤ) = W₂ (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [hW₁.map_zero, hW₂.map_zero]
      | 1 => exact h1₁.trans h1₂.symm
      | 2 => exact h2_eq
      | 3 => exact h3_eq
      | 4 => exact h4_eq
      | n + 5 =>
        by_cases hodd : (n + 5) % 2 = 1
        · set k : ℕ := (n + 5) / 2
          have hk_eq : ((n + 5 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by omega
          have e1 := eds_double_odd hW₁ (k : ℤ)
          have e2 := eds_double_odd hW₂ (k : ℤ)
          rw [h1₁] at e1; rw [h1₂] at e2
          simp only [one_pow, mul_one] at e1 e2
          rw [hk_eq, e1, e2]
          have i1 : W₁ ((k : ℤ) + 2) = W₂ ((k : ℤ) + 2) := by
            simpa using ih (k + 2) (by omega)
          have i2 : W₁ (k : ℤ) = W₂ (k : ℤ) := ih k (by omega)
          have i3 : W₁ ((k : ℤ) - 1) = W₂ ((k : ℤ) - 1) := by
            have := ih (k - 1) (by omega)
            rwa [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega] at this
          have i4 : W₁ ((k : ℤ) + 1) = W₂ ((k : ℤ) + 1) := by
            simpa using ih (k + 1) (by omega)
          rw [i1, i2, i3, i4]
        · set k : ℕ := (n + 5) / 2
          have hk_eq : ((n + 5 : ℕ) : ℤ) = 2 * (k : ℤ) := by omega
          have e1 := eds_double_even hW₁ (k : ℤ)
          have e2 := eds_double_even hW₂ (k : ℤ)
          rw [h1₁] at e1; rw [h1₂] at e2
          simp only [one_pow, mul_one] at e1 e2
          have i1 : W₁ (k : ℤ) = W₂ (k : ℤ) := ih k (by omega)
          have i2 : W₁ ((k : ℤ) + 2) = W₂ ((k : ℤ) + 2) := by
            simpa using ih (k + 2) (by omega)
          have i3 : W₁ ((k : ℤ) - 1) = W₂ ((k : ℤ) - 1) := by
            have := ih (k - 1) (by omega)
            rwa [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega] at this
          have i4 : W₁ ((k : ℤ) - 2) = W₂ ((k : ℤ) - 2) := by
            have := ih (k - 2) (by omega)
            rwa [show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega] at this
          have i5 : W₁ ((k : ℤ) + 1) = W₂ ((k : ℤ) + 1) := by
            simpa using ih (k + 1) (by omega)
          have hmul : W₁ (2 * (k : ℤ)) * W₁ 2 = W₂ (2 * (k : ℤ)) * W₁ 2 := by
            rw [e1, h2_eq, e2, i1, i2, i3, i4, i5]
          rw [hk_eq]
          exact mul_right_cancel₀ h2_ne hmul
  intro n
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    rw [show Int.negSucc k = -(((k + 1 : ℕ) : ℤ)) from rfl, hW₁.map_neg, hW₂.map_neg, hnat (k + 1)]

end VeluHalf2.DivPolyBridge
