import ThetaHomotopyAnalyticLean4.RieszBlaschkeRayFull
import ThetaHomotopyAnalyticLean4.BorelCaratheodoryPhase
import ThetaHomotopyAnalyticLean4.TightRayPhase
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Basic

noncomputable section

namespace ChainedDiskLogRay

open Complex Metric Set Filter
open RieszBlaschkeRayFull BorelCaratheodoryPhase
open scoped BigOperators

/-! ## Explicit tubular radius and basic positivity -/

def deltaTube (M A R ρ α : ℝ) : ℝ :=
  ((1 - R) / 4) * Real.exp (-(C_f_disk R ρ α * Real.log (M / A)))

def zeroFreeTubeRadius (M A R ρ α : ℝ) : ℝ :=
  (1 - R) * Real.exp (-(C_f_disk R ρ α * Real.log (M / A)))

lemma deltaTube_pos {M A R ρ α : ℝ} (_hR0 : 0 < R) (hR1 : R < 1) (_hA : 0 < A)
    (_hM : 0 < M) : 0 < deltaTube M A R ρ α := by
  unfold deltaTube
  have h1 : 0 < (1 - R) / 4 := by linarith
  exact mul_pos h1 (Real.exp_pos _)

lemma zeroFreeTubeRadius_pos {M A R ρ α : ℝ} (_hR0 : 0 < R) (hR1 : R < 1) (_hA : 0 < A)
    (_hM : 0 < M) : 0 < zeroFreeTubeRadius M A R ρ α := by
  unfold zeroFreeTubeRadius
  exact mul_pos (by linarith) (Real.exp_pos _)

lemma one_lt_C_f_disk_ratio {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    1 < (1 + R) / (1 - R) := by
  have hden : 0 < 1 - R := by linarith
  rw [lt_div_iff₀ hden]
  linarith

lemma one_le_C_f_disk {R ρ α : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    1 ≤ C_f_disk R ρ α := by
  have h1 : 1 < (1 + R) / (1 - R) := one_lt_C_f_disk_ratio hR0 hR1
  have h2 : (1 + R) / (1 - R) ≤ C_f_disk R ρ α := by
    unfold C_f_disk
    exact le_max_left _ _
  linarith

lemma C_f_disk_nonneg {R ρ α : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    0 ≤ C_f_disk R ρ α :=
  le_trans zero_le_one (one_le_C_f_disk hR0 hR1)

/-! ## Ray geometry: points, tubes, and chained centers -/

def rayPoint (ψ t : ℝ) : ℂ :=
  (t : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)

def rayTube (ψ R δ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ t ∈ Set.Icc (0 : ℝ) R, z ∈ ball (rayPoint ψ t) δ}

@[simp] lemma mem_rayTube {ψ R δ : ℝ} {z : ℂ} :
    z ∈ rayTube ψ R δ ↔ ∃ t ∈ Set.Icc (0 : ℝ) R, z ∈ ball (rayPoint ψ t) δ := Iff.rfl

lemma rayPoint_zero (ψ : ℝ) : rayPoint ψ 0 = 0 := by
  simp [rayPoint]

lemma norm_exp_I (ψ : ℝ) : ‖Complex.exp ((ψ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : ((ψ : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, Real.exp_zero]

lemma norm_rayPoint (ψ t : ℝ) : ‖rayPoint ψ t‖ = |t| := by
  rw [rayPoint, norm_mul, Complex.norm_real, norm_exp_I, mul_one, Real.norm_eq_abs]

lemma rayPoint_sub (ψ t s : ℝ) :
    rayPoint ψ t - rayPoint ψ s =
      ((t - s : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
  simp only [rayPoint, Complex.ofReal_sub, sub_mul]

lemma norm_rayPoint_sub (ψ t s : ℝ) : ‖rayPoint ψ t - rayPoint ψ s‖ = |t - s| := by
  rw [rayPoint_sub, norm_mul, Complex.norm_real, norm_exp_I, mul_one, Real.norm_eq_abs]

lemma rayPoint_add_smul (ψ t₁ t₂ a b : ℝ) :
    rayPoint ψ (a * t₁ + b * t₂) = a • rayPoint ψ t₁ + b • rayPoint ψ t₂ := by
  simp only [rayPoint, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, add_mul]
  ring

lemma rayPoint_continuous (ψ : ℝ) : Continuous (fun t : ℝ => rayPoint ψ t) := by
  unfold rayPoint
  exact Complex.continuous_ofReal.mul continuous_const

def chainStepSize (N : ℕ) (R : ℝ) : ℝ := R / (N : ℝ)

def chainCenter (N : ℕ) (R ψ : ℝ) (k : ℕ) : ℂ :=
  rayPoint ψ ((k : ℝ) * chainStepSize N R)

lemma chainCenter_zero (N : ℕ) (R ψ : ℝ) : chainCenter N R ψ 0 = 0 := by
  simp [chainCenter, chainStepSize, rayPoint]

def UChain (N : ℕ) (R δ ψ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ k : Fin (N + 1), z ∈ ball (chainCenter N R ψ k.val) δ}

@[simp] lemma mem_UChain {N : ℕ} {R δ ψ : ℝ} {z : ℂ} :
    z ∈ UChain N R δ ψ ↔ ∃ k : Fin (N + 1), z ∈ ball (chainCenter N R ψ k.val) δ := Iff.rfl

lemma norm_chainCenter_sub {N : ℕ} {R ψ : ℝ} (hR : 0 < R) (j k : ℕ) :
    ‖chainCenter N R ψ k - chainCenter N R ψ j‖ =
      |(k : ℝ) - (j : ℝ)| * (R / (N : ℝ)) := by
  have hstep_nn : 0 ≤ chainStepSize N R := div_nonneg hR.le (Nat.cast_nonneg N)
  simp only [chainCenter, norm_rayPoint_sub]
  have harg : (k : ℝ) * chainStepSize N R - (j : ℝ) * chainStepSize N R =
      ((k : ℝ) - (j : ℝ)) * chainStepSize N R := by ring
  rw [harg, abs_mul, abs_of_nonneg hstep_nn]
  simp [chainStepSize]

lemma norm_chainCenter_succ_sub {N : ℕ} {R ψ : ℝ} (hR : 0 < R) (k : ℕ) :
    ‖chainCenter N R ψ (k + 1) - chainCenter N R ψ k‖ = R / (N : ℝ) := by
  rw [norm_chainCenter_sub (ψ := ψ) hR k (k + 1)]
  have h1 : |((k + 1 : ℕ) : ℝ) - (k : ℝ)| = 1 := by
    push_cast
    rw [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, abs_one]
  rw [h1, one_mul]

lemma ball_chainCenter_subset_rayTube {N : ℕ} {R δ ψ : ℝ} (hR : 0 < R) (hN : 0 < N) {k : ℕ}
    (hk : k ≤ N) : ball (chainCenter N R ψ k) δ ⊆ rayTube ψ R δ := by
  intro z hz
  refine ⟨(k : ℝ) * chainStepSize N R, ?_, ?_⟩
  · constructor
    · exact mul_nonneg (Nat.cast_nonneg k) (div_nonneg hR.le (Nat.cast_nonneg N))
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hle : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      calc (k : ℝ) * chainStepSize N R
          ≤ (N : ℝ) * chainStepSize N R :=
            mul_le_mul_of_nonneg_right hle (div_nonneg hR.le hNpos.le)
        _ = R := by simp only [chainStepSize]; field_simp [hNpos.ne']
  · simpa [chainCenter] using hz

lemma chainCenter_mem_ball_of_endpoints {N : ℕ} {R ψ δ : ℝ} {j m k : ℕ} {z : ℂ}
    (hjm : j ≤ m) (hmk : m ≤ k)
    (hzj : z ∈ ball (chainCenter N R ψ j) δ)
    (hzk : z ∈ ball (chainCenter N R ψ k) δ) :
    z ∈ ball (chainCenter N R ψ m) δ := by
  by_cases hjk : j = k
  · subst hjk
    have hmj : m = j := le_antisymm hmk hjm
    subst hmj
    exact hzj
  · have hlt : j < k := lt_of_le_of_ne (le_trans hjm hmk) hjk
    let den : ℝ := (k - j : ℕ)
    have hden_pos : 0 < den := by
      have h : (0 : ℕ) < k - j := Nat.sub_pos_of_lt hlt
      simp only [den]
      exact_mod_cast h
    let a : ℝ := (k - m : ℕ) / den
    let b : ℝ := (m - j : ℕ) / den
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hden_pos.le
    have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hden_pos.le
    have hkj_cast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) :=
      Nat.cast_sub (le_trans hjm hmk)
    have hkm_cast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
    have hmj_cast : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjm
    have hkj_pos : (0 : ℝ) < (k : ℝ) - (j : ℝ) := by
      have h : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
      rwa [hkj_cast] at h
    have hab1 : a + b = 1 := by
      simp only [a, b, den]
      rw [hkm_cast, hmj_cast, hkj_cast, ← add_div]
      field_simp [hkj_pos.ne']
      ring
    have hb_le : b ≤ 1 := by linarith
    have hcoeff : a * (j : ℝ) + b * (k : ℝ) = (m : ℝ) := by
      simp only [a, b, den]
      rw [hkm_cast, hmj_cast, hkj_cast]
      field_simp [hkj_pos.ne']
      ring
    have hstep : a * ((j : ℝ) * chainStepSize N R) + b * ((k : ℝ) * chainStepSize N R) =
        (m : ℝ) * chainStepSize N R := by
      calc a * ((j : ℝ) * chainStepSize N R) + b * ((k : ℝ) * chainStepSize N R)
          = (a * (j : ℝ) + b * (k : ℝ)) * chainStepSize N R := by ring
        _ = (m : ℝ) * chainStepSize N R := by rw [hcoeff]
    have hwm : chainCenter N R ψ m = a • chainCenter N R ψ j + b • chainCenter N R ψ k := by
      rw [chainCenter, chainCenter, chainCenter, ← rayPoint_add_smul, hstep]
    have hwj_ball : chainCenter N R ψ j ∈ ball z δ := by
      rw [mem_ball, dist_comm]
      exact hzj
    have hwk_ball : chainCenter N R ψ k ∈ ball z δ := by
      rw [mem_ball, dist_comm]
      exact hzk
    have hcombo :
        chainCenter N R ψ j + b • (chainCenter N R ψ k - chainCenter N R ψ j) ∈ ball z δ :=
      (convex_ball z δ).add_smul_sub_mem hwj_ball hwk_ball ⟨hb0, hb_le⟩
    have hcombo_eq :
        chainCenter N R ψ j + b • (chainCenter N R ψ k - chainCenter N R ψ j) =
          chainCenter N R ψ m := by
      rw [hwm]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq, sub_smul, one_smul, smul_sub]
      abel
    rw [hcombo_eq] at hcombo
    rw [mem_ball, dist_comm]
    exact hcombo

/-! ## Scalar bounds and Schwarz-lemma tube estimate -/

lemma log_div_le_of_lower_bound {M x ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hx : ε ≤ x) :
    Real.log (M / x) ≤ Real.log (M / ε) := by
  have hxpos : 0 < x := lt_of_lt_of_le hε hx
  exact Real.log_le_log (div_pos hM hxpos) (div_le_div_of_nonneg_left hM.le hε hx)

lemma log_div_half_exp_neg {M A R ρ α : ℝ} (hM : 0 < M) (_hA : 0 < A) :
    Real.log (M / ((M / 2) * Real.exp (-(C_f_disk R ρ α * Real.log (M / A))))) =
      C_f_disk R ρ α * Real.log (M / A) + Real.log 2 := by
  have hexp_pos : 0 < Real.exp (-(C_f_disk R ρ α * Real.log (M / A))) := Real.exp_pos _
  have hEq : M / ((M / 2) * Real.exp (-(C_f_disk R ρ α * Real.log (M / A)))) =
      2 * Real.exp (C_f_disk R ρ α * Real.log (M / A)) := by
    rw [Real.exp_neg]
    field_simp [hM.ne', hexp_pos.ne']
  rw [hEq, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma tube_schwarz_bound {f : ℂ → ℂ} {M A R ρ α : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hAM : A ≤ M)
    (hR0 : 0 < R) (hR1 : R < 1)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
    {ψ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) R)
    (hfw : f (rayPoint ψ t) ≠ 0)
    (hlog_w : Real.log (M / ‖f (rayPoint ψ t)‖) ≤
      C_f_disk R ρ α * Real.log (M / A))
    {z : ℂ} (hz : z ∈ ball (rayPoint ψ t) (deltaTube M A R ρ α)) :
    z ∈ ball 0 1 ∧
    (M / 2) * Real.exp (-(C_f_disk R ρ α * Real.log (M / A))) ≤ ‖f z‖ ∧
    f z ≠ 0 ∧
    Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / A) + Real.log 2 ∧
    Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / (A / 2)) := by
  set C : ℝ := C_f_disk R ρ α with hCdef
  set B : ℝ := C * Real.log (M / A) with hBdef
  set δ : ℝ := deltaTube M A R ρ α with hδdef
  have hB_eq_full : B = C_f_disk R ρ α * Real.log (M / A) := by rw [hBdef, hCdef]
  have hδ_eq : δ = ((1 - R) / 4) * Real.exp (-B) := by
    rw [hδdef]
    unfold deltaTube
    rw [← hCdef, ← hBdef]
  have hC1 : 1 ≤ C := by rw [hCdef]; exact one_le_C_f_disk hR0 hR1
  have hCnn : 0 ≤ C := le_trans zero_le_one hC1
  have hMA_ge : 1 ≤ M / A := (one_le_div hA).mpr hAM
  have hlog_nn : 0 ≤ Real.log (M / A) := Real.log_nonneg hMA_ge
  have hBnn : 0 ≤ B := by rw [hBdef]; exact mul_nonneg hCnn hlog_nn
  have hδpos : 0 < δ := by
    rw [hδdef]; exact deltaTube_pos hR0 hR1 hA hM
  have hδ_le : δ ≤ (1 - R) / 4 := by
    rw [hδ_eq]
    have hexp_le : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h14 : 0 ≤ (1 - R) / 4 := by linarith
    calc ((1 - R) / 4) * Real.exp (-B) ≤ ((1 - R) / 4) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le h14
      _ = (1 - R) / 4 := mul_one _
  have hδ_lt : δ < 1 - R := lt_of_le_of_lt hδ_le (by linarith)
  have hw0_norm : ‖rayPoint ψ t‖ = t := by
    rw [norm_rayPoint, abs_of_nonneg ht.1]
  have hw0_ball : rayPoint ψ t ∈ ball 0 1 := by
    rw [mem_ball, dist_zero_right, hw0_norm]
    linarith [ht.2]
  have hsub_ball : ball (rayPoint ψ t) (1 - R) ⊆ ball 0 1 := by
    intro x hx
    have hxw : dist x (rayPoint ψ t) < 1 - R := (mem_ball.mp hx)
    have htri : dist x 0 ≤ dist x (rayPoint ψ t) + dist (rayPoint ψ t) 0 :=
      dist_triangle _ _ _
    have hwx : dist (rayPoint ψ t) 0 = t := by rw [dist_zero_right, hw0_norm]
    rw [mem_ball]
    linarith [ht.2]
  have hz_ball_R : z ∈ ball (rayPoint ψ t) (1 - R) :=
    mem_ball.mpr (lt_trans (mem_ball.mp hz) hδ_lt)
  have hz1 : z ∈ ball 0 1 := hsub_ball hz_ball_R
  have hf_diff : DifferentiableOn ℂ f (ball (rayPoint ψ t) (1 - R)) :=
    hf_an.differentiableOn.mono hsub_ball
  have hMaps : MapsTo f (ball (rayPoint ψ t) (1 - R))
      (closedBall (f (rayPoint ψ t)) (2 * M)) := by
    intro x hx
    have hx1 : x ∈ ball 0 1 := hsub_ball hx
    rw [mem_closedBall]
    have hfx : ‖f x‖ ≤ M := hf_le x hx1
    have hfw_le : ‖f (rayPoint ψ t)‖ ≤ M := hf_le _ hw0_ball
    calc dist (f x) (f (rayPoint ψ t)) = ‖f x - f (rayPoint ψ t)‖ := dist_eq_norm _ _
      _ ≤ ‖f x‖ + ‖f (rayPoint ψ t)‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add hfx hfw_le
      _ = 2 * M := by ring
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf_diff hMaps hz_ball_R
  have hsch_norm : ‖f z - f (rayPoint ψ t)‖ ≤
      (2 * M / (1 - R)) * ‖z - rayPoint ψ t‖ := by
    simpa only [dist_eq_norm] using hsch
  have hz_norm_lt : ‖z - rayPoint ψ t‖ < δ := by
    simpa only [dist_eq_norm] using mem_ball.mp hz
  have hcoef_pos : 0 < 2 * M / (1 - R) := div_pos (by positivity) (by linarith)
  have hdiff_lt : ‖f z - f (rayPoint ψ t)‖ < (M / 2) * Real.exp (-B) := by
    have h1 : (2 * M / (1 - R)) * ‖z - rayPoint ψ t‖ < (2 * M / (1 - R)) * δ :=
      mul_lt_mul_of_pos_left hz_norm_lt hcoef_pos
    have h2 : (2 * M / (1 - R)) * δ = (M / 2) * Real.exp (-B) := by
      rw [hδ_eq]
      field_simp [show (1 - R) ≠ 0 by linarith]
      ring
    linarith
  have hlog_w' : Real.log (M / ‖f (rayPoint ψ t)‖) ≤ B := by
    rw [hB_eq_full]
    exact hlog_w
  have hfw_pos : 0 < ‖f (rayPoint ψ t)‖ := norm_pos_iff.mpr hfw
  have hlog_div_pos : 0 < M / ‖f (rayPoint ψ t)‖ := div_pos hM hfw_pos
  have hle_exp : M / ‖f (rayPoint ψ t)‖ ≤ Real.exp B :=
    (Real.log_le_iff_le_exp hlog_div_pos).mp hlog_w'
  have hmul : M ≤ Real.exp B * ‖f (rayPoint ψ t)‖ := (div_le_iff₀ hfw_pos).mp hle_exp
  have hfw_ge : M * Real.exp (-B) ≤ ‖f (rayPoint ψ t)‖ := by
    have hmul' : M ≤ ‖f (rayPoint ψ t)‖ * Real.exp B := by
      linarith [mul_comm (Real.exp B) ‖f (rayPoint ψ t)‖, hmul]
    have h := (div_le_iff₀ (Real.exp_pos B)).mpr hmul'
    rw [Real.exp_neg, show M * (Real.exp B)⁻¹ = M / Real.exp B by ring]
    exact h
  have hfz_gt : (M / 2) * Real.exp (-B) < ‖f z‖ := by
    have htri_raw : ‖f (rayPoint ψ t)‖ ≤
        ‖f (rayPoint ψ t) - f z‖ + ‖f z‖ := by
      have h := norm_add_le (f (rayPoint ψ t) - f z) (f z)
      simpa using h
    rw [norm_sub_rev] at htri_raw
    have htwo : M * Real.exp (-B) = 2 * ((M / 2) * Real.exp (-B)) := by ring
    linarith
  have hfz_ne : f z ≠ 0 := by
    have hpos : 0 < ‖f z‖ :=
      lt_of_lt_of_le (by positivity : 0 < (M / 2) * Real.exp (-B)) hfz_gt.le
    exact norm_pos_iff.mp hpos
  have hlog_eq : Real.log (M / ((M / 2) * Real.exp (-B))) = B + Real.log 2 := by
    have h := log_div_half_exp_neg (M := M) (A := A) (R := R) (ρ := ρ) (α := α) hM hA
    rw [← hB_eq_full] at h
    exact h
  have hε_pos : 0 < (M / 2) * Real.exp (-B) := by positivity
  have hlog_z1 : Real.log (M / ‖f z‖) ≤ B + Real.log 2 := by
    calc Real.log (M / ‖f z‖) ≤ Real.log (M / ((M / 2) * Real.exp (-B))) :=
          log_div_le_of_lower_bound hM hε_pos hfz_gt.le
      _ = B + Real.log 2 := hlog_eq
  have hlog_z1_full : Real.log (M / ‖f z‖) ≤
      C_f_disk R ρ α * Real.log (M / A) + Real.log 2 := by
    rw [← hB_eq_full]
    exact hlog_z1
  have hMA2_eq : Real.log (M / (A / 2)) = Real.log (M / A) + Real.log 2 := by
    have hMA_pos : 0 < M / A := div_pos hM hA
    have hEq : M / (A / 2) = (M / A) * 2 := by field_simp [hA.ne']
    rw [hEq, Real.log_mul hMA_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hCmul : Real.log 2 ≤ C * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hC1 hlog2_nn
    simpa using this
  have hlog_z2 : Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / (A / 2)) := by
    rw [← hCdef]
    calc Real.log (M / ‖f z‖) ≤ B + Real.log 2 := hlog_z1
      _ = C * Real.log (M / A) + Real.log 2 := by rw [hBdef]
      _ ≤ C * Real.log (M / A) + C * Real.log 2 := by linarith
      _ = C * (Real.log (M / A) + Real.log 2) := by ring
      _ = C * Real.log (M / (A / 2)) := by rw [hMA2_eq]
  exact ⟨hz1, hfz_gt.le, hfz_ne, hlog_z1_full, hlog_z2⟩

/-! ## Zero-free tubular theorem for the good ray -/

theorem disk_riesz_blaschke_zero_free_tube {f : ℂ → ℂ} {M A R ρ α : ℝ}
    (N_max : ℕ) (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ)
    (hρ1 : ρ < 1) (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) (hf0_ge : A ≤ ‖f 0‖)
    (hzeros : (∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 ρ) u) ≤ (N_max : ℤ)) :
    ∃ θ ∈ Set.Icc (-α) α,
      (∀ t ∈ Set.Icc (0 : ℝ) R, f (rayPoint θ t) ≠ 0 ∧
        Real.log (M / ‖f (rayPoint θ t)‖) ≤
          C_f_disk R ρ α * Real.log (M / A)) ∧
      rayTube θ R (deltaTube M A R ρ α) ⊆ ball 0 1 ∧
      (∀ z ∈ rayTube θ R (deltaTube M A R ρ α), f z ≠ 0) ∧
      (∀ z ∈ rayTube θ R (deltaTube M A R ρ α),
        Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / (A / 2))) ∧
      (∀ z ∈ rayTube θ R (deltaTube M A R ρ α),
        Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / A) + Real.log 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R, rayPoint θ t ∈ rayTube θ R (deltaTube M A R ρ α)) := by
  have hR1 : R < 1 := lt_trans hRρ hρ1
  have hAM : A ≤ M := le_trans hf0_ge (hf_le 0 (mem_ball_self zero_lt_one))
  obtain ⟨j, hθ_mem, hforall, -, -⟩ :=
    disk_riesz_blaschke_harnack_ray (f := f) (M := M) (A := A) (R := R) (ρ := ρ) (α := α)
      N_max hM hA hR0 hRρ hρ1 hα0 hα_lt hf_an hf_le hf0_ge hzeros
  let θ : ℝ := if N_max = 0 then 0 else -α + (j : ℝ) * (2 * α / (3 * (N_max : ℝ)))
  have hθ_mem' : θ ∈ Set.Icc (-α) α := by simpa only [θ] using hθ_mem
  have hray : ∀ t ∈ Set.Icc (0 : ℝ) R, f (rayPoint θ t) ≠ 0 ∧
      Real.log (M / ‖f (rayPoint θ t)‖) ≤ C_f_disk R ρ α * Real.log (M / A) := by
    intro t ht
    have h := hforall t ht
    simpa [θ, rayPoint] using h
  refine ⟨θ, hθ_mem', hray, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_rayTube.mp hz
    exact (tube_schwarz_bound hM hA hAM hR0 hR1 hf_an hf_le ht
      (hray t ht).1 (hray t ht).2 hzt).1
  · intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_rayTube.mp hz
    exact (tube_schwarz_bound hM hA hAM hR0 hR1 hf_an hf_le ht
      (hray t ht).1 (hray t ht).2 hzt).2.2.1
  · intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_rayTube.mp hz
    exact (tube_schwarz_bound hM hA hAM hR0 hR1 hf_an hf_le ht
      (hray t ht).1 (hray t ht).2 hzt).2.2.2.2
  · intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_rayTube.mp hz
    exact (tube_schwarz_bound hM hA hAM hR0 hR1 hf_an hf_le ht
      (hray t ht).1 (hray t ht).2 hzt).2.2.2.1
  · intro t ht
    have hδpos : 0 < deltaTube M A R ρ α := deltaTube_pos hR0 hR1 hA hM
    exact ⟨t, ht, mem_ball_self hδpos⟩

/-! ## Local Borel--Carathéodory phase bounds for a chosen holomorphic log -/

lemma phase_bound_of_log_branch {L f : ℂ → ℂ} {w₀ : ℂ} {M B radius r : ℝ}
    (hM : 0 < M) (hradius : 0 < radius) (hrr : r < radius)
    (hLdiff : DifferentiableOn ℂ L (ball w₀ radius))
    (hexp : ∀ z ∈ ball w₀ radius, Complex.exp (L z) = f z)
    (hbound : ∀ z ∈ ball w₀ radius, Real.log (M / ‖f z‖) ≤ B)
    {w : ℂ} (hw : ‖w - w₀‖ ≤ r) :
    |(L w - L w₀).im| ≤ (2 * r / (radius - r)) * (B - Real.log (M / ‖f w₀‖)) := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg (w - w₀)) hw
  let G : ℂ → ℂ := fun z => (Real.log M : ℂ) - L z
  have hGdiff : DifferentiableOn ℂ G (ball w₀ radius) :=
    (differentiableOn_const _).sub hLdiff
  have hGre : ∀ z ∈ ball w₀ radius, (G z).re = Real.log (M / ‖f z‖) := by
    intro z hz
    have hnorm : ‖f z‖ = Real.exp (L z).re := by
      rw [← hexp z hz, Complex.norm_exp]
    have hLre : (L z).re = Real.log ‖f z‖ := by
      rw [hnorm, Real.log_exp]
    have hfz_pos : 0 < ‖f z‖ := by
      rw [hnorm]; exact Real.exp_pos _
    simp only [G, Complex.sub_re, Complex.ofReal_re, hLre]
    rw [Real.log_div hM.ne' hfz_pos.ne']
  have hre_le : ∀ z ∈ ball w₀ radius, (G z).re ≤ B := by
    intro z hz
    rw [hGre z hz]
    exact hbound z hz
  have hbc := borel_caratheodory_center hradius hr0 hrr hGdiff hre_le hw
  have hsub : ‖G w - G w₀‖ = ‖L w - L w₀‖ := by
    have hEq : G w - G w₀ = -(L w - L w₀) := by simp only [G]; ring
    rw [hEq, norm_neg]
  have hGw0 : (G w₀).re = Real.log (M / ‖f w₀‖) := hGre w₀ (mem_ball_self hradius)
  rw [hsub, hGw0] at hbc
  exact le_trans (Complex.abs_im_le_norm (L w - L w₀)) hbc

lemma local_log_phase_half_of_le {L f : ℂ → ℂ} {w₀ : ℂ} {M B δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ)
    (hLdiff : DifferentiableOn ℂ L (ball w₀ δ))
    (hexp : ∀ z ∈ ball w₀ δ, Complex.exp (L z) = f z)
    (hf_le : ∀ z ∈ ball w₀ δ, ‖f z‖ ≤ M)
    (hlog_le : ∀ z ∈ ball w₀ δ, Real.log (M / ‖f z‖) ≤ B)
    {w : ℂ} (hw : ‖w - w₀‖ ≤ δ / 2) :
    |(L w - L w₀).im| ≤ 2 * B := by
  have hbd := phase_bound_of_log_branch hM hδ (by linarith : δ / 2 < δ)
    hLdiff hexp hlog_le hw
  have hfac : 2 * (δ / 2) / (δ - δ / 2) = 2 := by field_simp [hδ.ne']; ring
  rw [hfac] at hbd
  have hlog_nn : 0 ≤ Real.log (M / ‖f w₀‖) := by
    have hfw : f w₀ ≠ 0 := by
      intro hzero
      have h := hexp w₀ (mem_ball_self hδ)
      rw [hzero] at h
      exact (Complex.exp_ne_zero (L w₀)) h
    have hpos : 0 < ‖f w₀‖ := norm_pos_iff.mpr hfw
    exact Real.log_nonneg ((one_le_div hpos).mpr (hf_le w₀ (mem_ball_self hδ)))
  linarith

lemma local_phi_sq_phase_third_of_le {L f : ℂ → ℂ} {w₀ : ℂ} {M A C δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ)
    (hLdiff : DifferentiableOn ℂ L (ball w₀ δ))
    (hexp : ∀ z ∈ ball w₀ δ, Complex.exp (L z) = (f z) ^ 2)
    (hf_ne : ∀ z ∈ ball w₀ δ, f z ≠ 0)
    (hf_le : ∀ z ∈ ball w₀ δ, ‖f z‖ ≤ M)
    (hlog_le : ∀ z ∈ ball w₀ δ, Real.log (M / ‖f z‖) ≤ C * Real.log (M / A))
    {w : ℂ} (hw : ‖w - w₀‖ ≤ δ / 3) :
    |(L w - L w₀).im| ≤ 2 * C * Real.log (M / A) := by
  have hbound : ∀ z ∈ ball w₀ δ,
      Real.log (M ^ 2 / ‖(f z) ^ 2‖) ≤ (2 * C) * Real.log (M / A) := by
    intro z hz
    exact phi_sq_log_norm_bound hM (hf_ne z hz) (hlog_le z hz)
  have hbd := phase_bound_of_log_branch (L := L) (f := fun z => (f z) ^ 2) (w₀ := w₀)
    (M := M ^ 2) (B := (2 * C) * Real.log (M / A)) (radius := δ) (r := δ / 3)
    (sq_pos_of_pos hM) hδ (by linarith : δ / 3 < δ) hLdiff hexp hbound hw
  have hfac : 2 * (δ / 3) / (δ - δ / 3) = 1 := by field_simp [hδ.ne']; ring
  rw [hfac] at hbd
  have hlog_nn : 0 ≤ Real.log (M ^ 2 / ‖(f w₀) ^ 2‖) := by
    have hfw_ne : f w₀ ≠ 0 := hf_ne w₀ (mem_ball_self hδ)
    have hpos : 0 < ‖(f w₀) ^ 2‖ := by
      rw [norm_pow]
      exact pow_pos (norm_pos_iff.mpr hfw_ne) 2
    have hle : ‖(f w₀) ^ 2‖ ≤ M ^ 2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf_le w₀ (mem_ball_self hδ)) 2
    exact Real.log_nonneg ((one_le_div hpos).mpr hle)
  linarith

/-! ## Chain count and segment covering lemmas -/

def chainCount (d R δ : ℝ) : ℕ := Nat.ceil (d * R / δ) + 1

lemma one_le_chainCount (d R δ : ℝ) : 1 ≤ chainCount d R δ :=
  Nat.succ_le_succ (Nat.zero_le _)

lemma chainCount_step_lt {d R δ : ℝ} (_hR : 0 < R) (hδ : 0 < δ) (hd : 0 < d) :
    R / (chainCount d R δ : ℝ) < δ / d := by
  set N : ℕ := chainCount d R δ with hNdef
  have hN1 : 1 ≤ N := one_le_chainCount d R δ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hx_le : d * R / δ ≤ (Nat.ceil (d * R / δ) : ℝ) := Nat.le_ceil _
  have hx_lt_N : d * R / δ < (N : ℝ) := by
    have hNcast : (N : ℝ) = (Nat.ceil (d * R / δ) : ℝ) + 1 := by
      simp [N, chainCount]
    linarith
  have hmul : d * R < (N : ℝ) * δ := by
    have h := (div_lt_iff₀ hδ).mp hx_lt_N
    linarith [mul_comm (N : ℝ) δ]
  rw [div_lt_div_iff₀ hNpos hd]
  nlinarith [hmul]

lemma exists_chain_index {R : ℝ} {N : ℕ} (hN : 1 ≤ N) (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) R) :
    ∃ k : ℕ, k < N ∧
      t ∈ Set.Icc ((k : ℝ) * (R / (N : ℝ)))
        (((k + 1 : ℕ) : ℝ) * (R / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hstep_pos : (0 : ℝ) < R / (N : ℝ) := div_pos hR hNpos
  by_cases htR : t = R
  · refine ⟨N - 1, by omega, ?_, ?_⟩
    · rw [htR]
      have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      calc ((N - 1 : ℕ) : ℝ) * (R / (N : ℝ))
          ≤ (N : ℝ) * (R / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hstep_pos.le
        _ = R := by field_simp [hNpos.ne']
    · rw [htR]
      have hEq : (((N - 1 + 1 : ℕ) : ℝ)) = (N : ℝ) := by rw [Nat.sub_add_cancel hN]
      rw [hEq]
      exact le_of_eq (mul_div_cancel₀ R hNpos.ne').symm
  · have ht_lt_R : t < R := lt_of_le_of_ne ht.2 htR
    let x : ℝ := t * (N : ℝ) / R
    have hx0 : 0 ≤ x := by
      simp only [x]
      exact div_nonneg (mul_nonneg ht.1 hNpos.le) hR.le
    have hx_lt_N : x < (N : ℝ) := by
      simp only [x]
      rw [div_lt_iff₀ hR]
      nlinarith [ht_lt_R, hNpos]
    have hfloor_lt : Nat.floor x < N := by
      have hle : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
      have : (Nat.floor x : ℝ) < (N : ℝ) := lt_of_le_of_lt hle hx_lt_N
      exact_mod_cast this
    refine ⟨Nat.floor x, hfloor_lt, ?_, ?_⟩
    · have hle : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
      have hmul : (Nat.floor x : ℝ) * (R / (N : ℝ)) ≤ x * (R / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hle hstep_pos.le
      have hxmul : x * (R / (N : ℝ)) = t := by
        simp only [x]
        field_simp [hNpos.ne', hR.ne']
      linarith
    · have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
      have hmul : x * (R / (N : ℝ)) ≤ ((Nat.floor x : ℝ) + 1) * (R / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hlt.le hstep_pos.le
      have hxmul : x * (R / (N : ℝ)) = t := by
        simp only [x]
        field_simp [hNpos.ne', hR.ne']
      have hcast : (((Nat.floor x + 1 : ℕ) : ℝ)) = (Nat.floor x : ℝ) + 1 := by
        push_cast; rfl
      rw [hcast]
      linarith

lemma rayPoint_mem_ball_chainCenter_of_Icc {N : ℕ} {R δ ψ : ℝ}
    (_hN : 1 ≤ N) (_hR : 0 < R) (hstep_lt_delta : R / (N : ℝ) < δ)
    {t : ℝ} {k : ℕ}
    (ht : t ∈ Set.Icc ((k : ℝ) * chainStepSize N R)
      (((k + 1 : ℕ) : ℝ) * chainStepSize N R)) :
    rayPoint ψ t ∈ ball (chainCenter N R ψ k) δ := by
  have hdiff : t - (k : ℝ) * chainStepSize N R ∈ Set.Icc (0 : ℝ) (chainStepSize N R) := by
    constructor
    · linarith [ht.1]
    · have hsucc : (((k + 1 : ℕ) : ℝ)) * chainStepSize N R =
          (k : ℝ) * chainStepSize N R + chainStepSize N R := by
        push_cast; ring
      linarith [ht.2]
  have habs : |t - (k : ℝ) * chainStepSize N R| = t - (k : ℝ) * chainStepSize N R :=
    abs_of_nonneg hdiff.1
  rw [mem_ball, dist_eq_norm]
  simp only [chainCenter]
  rw [norm_rayPoint_sub, habs]
  calc t - (k : ℝ) * chainStepSize N R
      ≤ chainStepSize N R := hdiff.2
    _ = R / (N : ℝ) := by simp [chainStepSize]
    _ < δ := hstep_lt_delta

lemma norm_rayPoint_sub_chainCenter_of_Icc {N : ℕ} {R ψ : ℝ}
    (_hN : 1 ≤ N) (_hR : 0 < R)
    {t : ℝ} {k : ℕ}
    (ht : t ∈ Set.Icc ((k : ℝ) * chainStepSize N R)
      (((k + 1 : ℕ) : ℝ) * chainStepSize N R)) :
    ‖rayPoint ψ t - chainCenter N R ψ k‖ ≤ R / (N : ℝ) := by
  have hdiff_nn : 0 ≤ t - (k : ℝ) * chainStepSize N R := by linarith [ht.1]
  have hdiff_le : t - (k : ℝ) * chainStepSize N R ≤ chainStepSize N R := by
    have hsucc : (((k + 1 : ℕ) : ℝ)) * chainStepSize N R =
        (k : ℝ) * chainStepSize N R + chainStepSize N R := by
      push_cast; ring
    linarith [ht.2]
  simp only [chainCenter]
  rw [norm_rayPoint_sub, abs_of_nonneg hdiff_nn]
  calc t - (k : ℝ) * chainStepSize N R
      ≤ chainStepSize N R := hdiff_le
    _ = R / (N : ℝ) := by simp [chainStepSize]

lemma rayPoint_mem_UChain {N : ℕ} {R δ ψ : ℝ} (hN : 1 ≤ N) (hR : 0 < R)
    (hstep_lt_delta : R / (N : ℝ) < δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) R) :
    rayPoint ψ t ∈ UChain N R δ ψ := by
  obtain ⟨k, hklt, htk⟩ := exists_chain_index hN hR ht
  have hk_le : k ≤ N := le_of_lt hklt
  have hmem : rayPoint ψ t ∈ ball (chainCenter N R ψ k) δ :=
    rayPoint_mem_ball_chainCenter_of_Icc hN hR hstep_lt_delta htk
  exact ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, hmem⟩

/-! ## Generic chained overlapping-disk holomorphic log theorem -/

lemma chained_bound_of_phase {g : ℂ → ℂ} {L : ℂ → ℂ} {Lloc Ltilde : ℕ → ℂ → ℂ}
    {N : ℕ} {R δ ψ r B_loc : ℝ}
    (hR : 0 < R) (hN1 : 1 ≤ N)
    (hstep_le_r : R / (N : ℝ) ≤ r) (hstep_lt_delta : R / (N : ℝ) < δ)
    (hB_nn : 0 ≤ B_loc)
    (hL_eq : ∀ (k : ℕ) (_hk : k ≤ N) {z : ℂ},
      z ∈ ball (chainCenter N R ψ k) δ → L z = Ltilde k z)
    (hL0 : L 0 = Ltilde 0 (chainCenter N R ψ 0))
    (hLtilde_diff : ∀ (k : ℕ) (z w : ℂ),
      Ltilde k z - Ltilde k w = Lloc k z - Lloc k w)
    (hsucc : ∀ k, Ltilde (k + 1) (chainCenter N R ψ (k + 1)) =
      Ltilde k (chainCenter N R ψ (k + 1)))
    (hLloc : ∀ k ≤ N, Lloc k (chainCenter N R ψ k) = Complex.log (g (chainCenter N R ψ k)) ∧
      (∀ z ∈ ball (chainCenter N R ψ k) δ, HasDerivAt (Lloc k) (deriv g z / g z) z) ∧
      (∀ z ∈ ball (chainCenter N R ψ k) δ, Complex.exp (Lloc k z) = g z))
    (hphase : ∀ (k : ℕ) (_hk : k ≤ N) (K : ℂ → ℂ),
      K (chainCenter N R ψ k) = Complex.log (g (chainCenter N R ψ k)) →
      (∀ z ∈ ball (chainCenter N R ψ k) δ, HasDerivAt K (deriv g z / g z) z) →
      (∀ z ∈ ball (chainCenter N R ψ k) δ, Complex.exp (K z) = g z) →
      ∀ w : ℂ, ‖w - chainCenter N R ψ k‖ ≤ r →
        |(K w - K (chainCenter N R ψ k)).im| ≤ B_loc) :
    ∀ t ∈ Set.Icc (0 : ℝ) R,
      |(L (rayPoint ψ t) - L 0).im| ≤ (N : ℝ) * B_loc := by
  have htel : ∀ k : ℕ, k ≤ N → ∀ z : ℂ,
      Ltilde k z - Ltilde 0 (chainCenter N R ψ 0) =
        (Ltilde k z - Ltilde k (chainCenter N R ψ k)) +
        ∑ m ∈ Finset.range k,
          (Ltilde m (chainCenter N R ψ (m + 1)) -
            Ltilde m (chainCenter N R ψ m)) := by
    intro k
    induction k with
    | zero =>
        intro _ z
        simp
    | succ k ih =>
        intro hkN z
        have hkN' : k ≤ N := Nat.le_of_succ_le hkN
        have h1 : Ltilde (k + 1) z - Ltilde 0 (chainCenter N R ψ 0) =
            (Ltilde (k + 1) z - Ltilde (k + 1) (chainCenter N R ψ (k + 1))) +
            (Ltilde k (chainCenter N R ψ (k + 1)) - Ltilde 0 (chainCenter N R ψ 0)) := by
          rw [hsucc k]
          ring
        rw [h1, ih hkN' (chainCenter N R ψ (k + 1)), Finset.sum_range_succ]
        ring
  intro t ht
  obtain ⟨k, hklt, htk⟩ := exists_chain_index hN1 hR ht
  have hk_le : k ≤ N := le_of_lt hklt
  have hk1_le : k + 1 ≤ N := Nat.succ_le_of_lt hklt
  have hzk_ball : rayPoint ψ t ∈ ball (chainCenter N R ψ k) δ :=
    rayPoint_mem_ball_chainCenter_of_Icc hN1 hR hstep_lt_delta htk
  have hzk_dist : ‖rayPoint ψ t - chainCenter N R ψ k‖ ≤ r :=
    le_trans (norm_rayPoint_sub_chainCenter_of_Icc hN1 hR htk) hstep_le_r
  have hLzk : L (rayPoint ψ t) = Ltilde k (rayPoint ψ t) := hL_eq k hk_le hzk_ball
  rw [hLzk, hL0, htel k hk_le (rayPoint ψ t)]
  have hterm_k : |(Ltilde k (rayPoint ψ t) - Ltilde k (chainCenter N R ψ k)).im| ≤ B_loc := by
    rw [hLtilde_diff k (rayPoint ψ t) (chainCenter N R ψ k)]
    exact hphase k hk_le (Lloc k) (hLloc k hk_le).1 (hLloc k hk_le).2.1
      (hLloc k hk_le).2.2 (rayPoint ψ t) hzk_dist
  have hterm_sum : ∀ m ∈ Finset.range k,
      |(Ltilde m (chainCenter N R ψ (m + 1)) - Ltilde m (chainCenter N R ψ m)).im| ≤ B_loc := by
    intro m hm
    have hm_lt : m < k := Finset.mem_range.mp hm
    have hm_le : m ≤ N := le_trans (le_of_lt hm_lt) hk_le
    have hdist : ‖chainCenter N R ψ (m + 1) - chainCenter N R ψ m‖ ≤ r := by
      rw [norm_chainCenter_succ_sub hR]
      exact hstep_le_r
    rw [hLtilde_diff m (chainCenter N R ψ (m + 1)) (chainCenter N R ψ m)]
    exact hphase m hm_le (Lloc m) (hLloc m hm_le).1 (hLloc m hm_le).2.1
      (hLloc m hm_le).2.2 (chainCenter N R ψ (m + 1)) hdist
  have hsum_le : ∑ m ∈ Finset.range k,
      |(Ltilde m (chainCenter N R ψ (m + 1)) - Ltilde m (chainCenter N R ψ m)).im| ≤
      (k : ℝ) * B_loc := by
    have h := Finset.sum_le_sum hterm_sum
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have h_im_le : |((Ltilde k (rayPoint ψ t) - Ltilde k (chainCenter N R ψ k)) +
      ∑ m ∈ Finset.range k,
        (Ltilde m (chainCenter N R ψ (m + 1)) -
          Ltilde m (chainCenter N R ψ m))).im| ≤ B_loc + (k : ℝ) * B_loc := by
    have hsum_im : (∑ m ∈ Finset.range k,
        (Ltilde m (chainCenter N R ψ (m + 1)) -
          Ltilde m (chainCenter N R ψ m))).im =
        ∑ m ∈ Finset.range k,
          (Ltilde m (chainCenter N R ψ (m + 1)) -
            Ltilde m (chainCenter N R ψ m)).im :=
      Complex.im_sum _ _
    rw [Complex.add_im, hsum_im]
    calc |(Ltilde k (rayPoint ψ t) - Ltilde k (chainCenter N R ψ k)).im +
            ∑ m ∈ Finset.range k,
              (Ltilde m (chainCenter N R ψ (m + 1)) -
                Ltilde m (chainCenter N R ψ m)).im|
        ≤ |(Ltilde k (rayPoint ψ t) - Ltilde k (chainCenter N R ψ k)).im| +
            |∑ m ∈ Finset.range k,
              (Ltilde m (chainCenter N R ψ (m + 1)) -
                Ltilde m (chainCenter N R ψ m)).im| :=
          abs_add_le _ _
      _ ≤ |(Ltilde k (rayPoint ψ t) - Ltilde k (chainCenter N R ψ k)).im| +
            ∑ m ∈ Finset.range k,
              |(Ltilde m (chainCenter N R ψ (m + 1)) -
                Ltilde m (chainCenter N R ψ m)).im| :=
            add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ B_loc + (k : ℝ) * B_loc := add_le_add hterm_k hsum_le
  have hmul_le : B_loc + (k : ℝ) * B_loc ≤ (N : ℝ) * B_loc := by
    have hk1_cast : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk1_le
    have h : B_loc + (k : ℝ) * B_loc = ((k + 1 : ℕ) : ℝ) * B_loc := by
      push_cast; ring
    rw [h]
    exact mul_le_mul_of_nonneg_right hk1_cast hB_nn
  exact le_trans h_im_le hmul_le

theorem chained_disk_log_exists {g : ℂ → ℂ} {R δ ψ r B_loc : ℝ} {N : ℕ}
    (hR : 0 < R) (hδ : 0 < δ) (hN1 : 1 ≤ N)
    (hstep_le_r : R / (N : ℝ) ≤ r) (hr_lt_delta : r < δ) (hB_nn : 0 ≤ B_loc)
    (hg_diff : ∀ k ≤ N, DifferentiableOn ℂ g (ball (chainCenter N R ψ k) δ))
    (hg_ne : ∀ k ≤ N, ∀ z ∈ ball (chainCenter N R ψ k) δ, g z ≠ 0)
    (hphase : ∀ (k : ℕ) (_hk : k ≤ N) (L : ℂ → ℂ),
      L (chainCenter N R ψ k) = Complex.log (g (chainCenter N R ψ k)) →
      (∀ z ∈ ball (chainCenter N R ψ k) δ, HasDerivAt L (deriv g z / g z) z) →
      (∀ z ∈ ball (chainCenter N R ψ k) δ, Complex.exp (L z) = g z) →
      ∀ w : ℂ, ‖w - chainCenter N R ψ k‖ ≤ r →
        |(L w - L (chainCenter N R ψ k)).im| ≤ B_loc) :
    ∃ L : ℂ → ℂ,
      L 0 = Complex.log (g 0) ∧
      (∀ z ∈ UChain N R δ ψ, HasDerivAt L (deriv g z / g z) z) ∧
      (∀ z ∈ UChain N R δ ψ, Complex.exp (L z) = g z) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R, rayPoint ψ t ∈ UChain N R δ ψ) ∧
      ContinuousOn (fun t : ℝ => L (rayPoint ψ t)) (Set.Icc (0 : ℝ) R) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        |(L (rayPoint ψ t) - L 0).im| ≤ (N : ℝ) * B_loc) := by
  classical
  have hstep_lt_delta : R / (N : ℝ) < δ := lt_of_le_of_lt hstep_le_r hr_lt_delta
  have hex : ∀ (k : ℕ), k ≤ N → ∃ L : ℂ → ℂ,
      L (chainCenter N R ψ k) = Complex.log (g (chainCenter N R ψ k)) ∧
      (∀ z ∈ ball (chainCenter N R ψ k) δ, HasDerivAt L (deriv g z / g z) z) ∧
      (∀ z ∈ ball (chainCenter N R ψ k) δ, Complex.exp (L z) = g z) :=
    fun k hk => exists_holomorphic_log_on_ball hδ (hg_diff k hk) (hg_ne k hk)
  let Lloc : ℕ → ℂ → ℂ := fun k =>
    if hk : k ≤ N then Classical.choose (hex k hk) else fun _ => 0
  have hLloc : ∀ (k : ℕ) (hk : k ≤ N),
      Lloc k (chainCenter N R ψ k) = Complex.log (g (chainCenter N R ψ k)) ∧
      (∀ z ∈ ball (chainCenter N R ψ k) δ, HasDerivAt (Lloc k) (deriv g z / g z) z) ∧
      (∀ z ∈ ball (chainCenter N R ψ k) δ, Complex.exp (Lloc k z) = g z) := by
    intro k hk
    simp only [Lloc]
    rw [dite_eq_left hk]
    exact Classical.choose_spec (hex k hk)
  let shift : ℕ → ℂ := fun k => ∑ i ∈ Finset.range k,
    (Lloc i (chainCenter N R ψ (i + 1)) - Lloc (i + 1) (chainCenter N R ψ (i + 1)))
  let Ltilde : ℕ → ℂ → ℂ := fun k z => Lloc k z + shift k
  have hshift_succ : ∀ k : ℕ, shift (k + 1) = shift k +
      (Lloc k (chainCenter N R ψ (k + 1)) - Lloc (k + 1) (chainCenter N R ψ (k + 1))) := by
    intro k
    simp only [shift, Finset.sum_range_succ]
  have hLtilde_succ_center : ∀ k : ℕ,
      Ltilde (k + 1) (chainCenter N R ψ (k + 1)) = Ltilde k (chainCenter N R ψ (k + 1)) := by
    intro k
    simp only [Ltilde, hshift_succ]
    ring
  have hLtilde_deriv : ∀ (k : ℕ) (hk : k ≤ N) {z : ℂ},
      z ∈ ball (chainCenter N R ψ k) δ →
      HasDerivAt (Ltilde k) (deriv g z / g z) z := by
    intro k hk z hz
    have h := ((hLloc k hk).2.1 z hz).add_const (shift k)
    simpa only [Ltilde] using h
  have hsucc_mem : ∀ k : ℕ, k < N →
      chainCenter N R ψ (k + 1) ∈ ball (chainCenter N R ψ k) δ := by
    intro k hk
    rw [mem_ball, dist_eq_norm, norm_chainCenter_succ_sub hR]
    exact hstep_lt_delta
  have hLtilde_exp : ∀ k : ℕ, k ≤ N → ∀ z ∈ ball (chainCenter N R ψ k) δ,
      Complex.exp (Ltilde k z) = g z := by
    intro k
    induction k with
    | zero =>
        intro hk z hz
        have h := (hLloc 0 (Nat.zero_le N)).2.2 z hz
        simpa only [Ltilde, shift, Finset.range_zero, Finset.sum_empty, add_zero] using h
    | succ k ih =>
        intro hk z hz
        have hkN : k ≤ N := Nat.le_of_succ_le hk
        have hmem := hsucc_mem k (Nat.lt_of_succ_le hk)
        have h_eq_at := hLtilde_succ_center k
        have h_exp_k : Complex.exp (Ltilde k (chainCenter N R ψ (k + 1))) =
            g (chainCenter N R ψ (k + 1)) := ih hkN _ hmem
        have h_exp_loc : Complex.exp (Lloc (k + 1) (chainCenter N R ψ (k + 1))) =
            g (chainCenter N R ψ (k + 1)) :=
          (hLloc (k + 1) hk).2.2 _ (mem_ball_self hδ)
        have h_exp_shift : Complex.exp (shift (k + 1)) = 1 := by
          have h1 : Complex.exp (Ltilde (k + 1) (chainCenter N R ψ (k + 1))) =
              Complex.exp (Lloc (k + 1) (chainCenter N R ψ (k + 1))) *
                Complex.exp (shift (k + 1)) := by
            simp only [Ltilde, Complex.exp_add]
          rw [h_eq_at, h_exp_k, h_exp_loc] at h1
          have hne : g (chainCenter N R ψ (k + 1)) ≠ 0 :=
            hg_ne (k + 1) hk _ (mem_ball_self hδ)
          have h2 : g (chainCenter N R ψ (k + 1)) * 1 =
              g (chainCenter N R ψ (k + 1)) * Complex.exp (shift (k + 1)) := by
            rw [mul_one]
            exact h1
          exact (mul_left_cancel₀ hne h2).symm
        calc Complex.exp (Ltilde (k + 1) z)
            = Complex.exp (Lloc (k + 1) z + shift (k + 1)) := by simp only [Ltilde]
          _ = Complex.exp (Lloc (k + 1) z) * Complex.exp (shift (k + 1)) :=
              Complex.exp_add _ _
          _ = g z * 1 := by rw [(hLloc (k + 1) hk).2.2 z hz, h_exp_shift]
          _ = g z := mul_one _
  have hadj : ∀ k : ℕ, k < N → ∀ z ∈ ball (chainCenter N R ψ k) δ ∩
      ball (chainCenter N R ψ (k + 1)) δ, Ltilde k z = Ltilde (k + 1) z := by
    intro k hk z hz
    let hfun : ℂ → ℂ := Ltilde (k + 1) - Ltilde k
    have hderiv : ∀ x ∈ ball (chainCenter N R ψ k) δ ∩
        ball (chainCenter N R ψ (k + 1)) δ, HasDerivAt hfun 0 x := by
      intro x hx
      have hk_le : k ≤ N := le_of_lt hk
      have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
      have h1 := (hLtilde_deriv (k + 1) hk1 hx.2).sub (hLtilde_deriv k hk_le hx.1)
      simpa only [hfun, sub_self] using h1
    have hs_convex : Convex ℝ
        (ball (chainCenter N R ψ k) δ ∩ ball (chainCenter N R ψ (k + 1)) δ) :=
      (convex_ball _ _).inter (convex_ball _ _)
    have hs_open : IsOpen
        (ball (chainCenter N R ψ k) δ ∩ ball (chainCenter N R ψ (k + 1)) δ) :=
      isOpen_ball.inter isOpen_ball
    have hcenter_mem : chainCenter N R ψ (k + 1) ∈
        ball (chainCenter N R ψ k) δ ∩ ball (chainCenter N R ψ (k + 1)) δ :=
      ⟨hsucc_mem k hk, mem_ball_self hδ⟩
    have hcenter_zero : hfun (chainCenter N R ψ (k + 1)) = 0 := by
      simp only [hfun, Pi.sub_apply, hLtilde_succ_center k, sub_self]
    have hconst : ∀ x ∈ ball (chainCenter N R ψ k) δ ∩
        ball (chainCenter N R ψ (k + 1)) δ,
        hfun x = hfun (chainCenter N R ψ (k + 1)) := by
      intro x hx
      exact hs_convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [fderivWithin_of_isOpen hs_open hy, (hderiv y hy).hasFDerivAt.fderiv]
          ext
          simp)
        hx hcenter_mem
    have hz0 : hfun z = 0 := by
      rw [hconst z hz, hcenter_zero]
    have hz0' : Ltilde (k + 1) z - Ltilde k z = 0 := by
      simpa only [hfun, Pi.sub_apply] using hz0
    exact (sub_eq_zero.mp hz0').symm
  have hglobal : ∀ {j k : ℕ} (hj : j ≤ N) (hk : k ≤ N) {z : ℂ},
      z ∈ ball (chainCenter N R ψ j) δ →
      z ∈ ball (chainCenter N R ψ k) δ →
      Ltilde j z = Ltilde k z := by
    intro j k hj hk z hzj hzk
    have aux : ∀ (i m : ℕ), i ≤ m → i ≤ N → m ≤ N →
        ∀ z : ℂ, z ∈ ball (chainCenter N R ψ i) δ →
          z ∈ ball (chainCenter N R ψ m) δ → Ltilde i z = Ltilde m z := by
      intro i m him
      induction m, him using Nat.le_induction with
      | base =>
          intro _ _ z _ _; rfl
      | succ m hjm ih =>
          intro hiN hmN z hzi hzsm
          have hzm : z ∈ ball (chainCenter N R ψ m) δ :=
            chainCenter_mem_ball_of_endpoints (N := N) (R := R) (ψ := ψ) (δ := δ)
              hjm (Nat.le_succ m) hzi hzsm
          have h1 : Ltilde i z = Ltilde m z :=
            ih hiN (Nat.le_of_succ_le hmN) z hzi hzm
          have h2 : Ltilde m z = Ltilde (m + 1) z :=
            hadj m (Nat.lt_of_succ_le hmN) z ⟨hzm, hzsm⟩
          exact h1.trans h2
    by_cases hjk : j ≤ k
    · exact aux j k hjk hj hk z hzj hzk
    · have hkj : k ≤ j := le_of_lt (lt_of_not_ge hjk)
      exact (aux k j hkj hk hj z hzk hzj).symm
  let L : ℂ → ℂ := fun z =>
    if h : z ∈ UChain N R δ ψ then Ltilde (Classical.choose h).val z else 0
  have hL_eq : ∀ (k : ℕ) (hk : k ≤ N) {z : ℂ},
      z ∈ ball (chainCenter N R ψ k) δ → L z = Ltilde k z := by
    intro k hk z hz
    have hU : z ∈ UChain N R δ ψ := ⟨⟨k, Nat.lt_succ_of_le hk⟩, hz⟩
    have hchoose : z ∈ ball (chainCenter N R ψ (Classical.choose hU).val) δ :=
      Classical.choose_spec hU
    have hch_le : (Classical.choose hU).val ≤ N :=
      Nat.lt_succ_iff.mp (Classical.choose hU).isLt
    have hval : Ltilde (Classical.choose hU).val z = Ltilde k z :=
      hglobal hch_le hk hchoose hz
    simp only [L]
    rw [dite_eq_left hU]
    exact hval
  have hL_zero : L 0 = Complex.log (g 0) := by
    have h0mem : (0 : ℂ) ∈ ball (chainCenter N R ψ 0) δ := by
      rw [chainCenter_zero]
      exact mem_ball_self hδ
    have hL0 : L 0 = Ltilde 0 0 := hL_eq 0 (Nat.zero_le N) h0mem
    have hLt0 : Ltilde 0 0 = Complex.log (g 0) := by
      have hshift0 : shift 0 = 0 := by simp [shift]
      have h := (hLloc 0 (Nat.zero_le N)).1
      rw [chainCenter_zero] at h
      simp only [Ltilde, hshift0, add_zero]
      exact h
    exact hL0.trans hLt0
  have hL_deriv : ∀ z ∈ UChain N R δ ψ, HasDerivAt L (deriv g z / g z) z := by
    intro z hz
    obtain ⟨kf, hzkf⟩ := hz
    have hkf : kf.val ≤ N := Nat.lt_succ_iff.mp kf.isLt
    have hder := hLtilde_deriv kf.val hkf hzkf
    have hev : L =ᶠ[nhds z] Ltilde kf.val :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzkf)
        (fun x hx => hL_eq kf.val hkf hx)
    exact hder.congr_of_eventuallyEq hev
  have hL_exp : ∀ z ∈ UChain N R δ ψ, Complex.exp (L z) = g z := by
    intro z hz
    obtain ⟨kf, hzkf⟩ := hz
    have hkf : kf.val ≤ N := Nat.lt_succ_iff.mp kf.isLt
    rw [hL_eq kf.val hkf hzkf]
    exact hLtilde_exp kf.val hkf z hzkf
  have hray_U : ∀ t ∈ Set.Icc (0 : ℝ) R, rayPoint ψ t ∈ UChain N R δ ψ :=
    fun t ht => rayPoint_mem_UChain hN1 hR hstep_lt_delta ht
  have hray_cont : Continuous (fun t : ℝ => rayPoint ψ t) := rayPoint_continuous ψ
  have hcont : ContinuousOn (fun t : ℝ => L (rayPoint ψ t)) (Set.Icc (0 : ℝ) R) := by
    intro t0 ht0
    obtain ⟨k, hklt, htk⟩ := exists_chain_index hN1 hR ht0
    have hk_le : k ≤ N := le_of_lt hklt
    have hmem : rayPoint ψ t0 ∈ ball (chainCenter N R ψ k) δ :=
      rayPoint_mem_ball_chainCenter_of_Icc hN1 hR hstep_lt_delta htk
    have hopen :
        (fun t : ℝ => rayPoint ψ t) ⁻¹' ball (chainCenter N R ψ k) δ ∈ nhds t0 :=
      (isOpen_ball.preimage hray_cont).mem_nhds hmem
    have heq : (fun t : ℝ => L (rayPoint ψ t)) =ᶠ[nhds t0]
        (fun t : ℝ => Ltilde k (rayPoint ψ t)) :=
      Filter.eventuallyEq_of_mem hopen (fun t ht => hL_eq k hk_le ht)
    have hLk_deriv : DifferentiableAt ℂ (Ltilde k) (rayPoint ψ t0) :=
      (hLtilde_deriv k hk_le hmem).differentiableAt
    have hLk_cont : ContinuousAt (Ltilde k) (rayPoint ψ t0) := hLk_deriv.continuousAt
    have hcomp_cont : ContinuousAt (fun t : ℝ => Ltilde k (rayPoint ψ t)) t0 :=
      hLk_cont.comp hray_cont.continuousAt
    have hcont_at : ContinuousAt (fun t : ℝ => L (rayPoint ψ t)) t0 :=
      hcomp_cont.congr heq.symm
    exact hcont_at.continuousWithinAt
  have hL0_center : L 0 = Ltilde 0 (chainCenter N R ψ 0) := by
    have h0mem : (0 : ℂ) ∈ ball (chainCenter N R ψ 0) δ := by
      rw [chainCenter_zero]; exact mem_ball_self hδ
    rw [chainCenter_zero]
    exact hL_eq 0 (Nat.zero_le N) h0mem
  have hLtilde_diff : ∀ (k : ℕ) (z w : ℂ),
      Ltilde k z - Ltilde k w = Lloc k z - Lloc k w := by
    intro k z w
    simp only [Ltilde]
    ring
  have hbound_all : ∀ t ∈ Set.Icc (0 : ℝ) R,
      |(L (rayPoint ψ t) - L 0).im| ≤ (N : ℝ) * B_loc :=
    chained_bound_of_phase hR hN1 hstep_le_r hstep_lt_delta hB_nn
      hL_eq hL0_center hLtilde_diff hLtilde_succ_center hLloc hphase
  exact ⟨L, hL_zero, hL_deriv, hL_exp, hray_U, hcont, hbound_all⟩

/-! ## End-to-end Riesz--Blaschke log-ray theorems for `f` and `f^2` -/

theorem chained_disk_riesz_blaschke_log_ray {f : ℂ → ℂ} {M A R ρ α : ℝ}
    (N_max : ℕ) (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ)
    (hρ1 : ρ < 1) (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) (hf0_ge : A ≤ ‖f 0‖)
    (hzeros : (∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 ρ) u) ≤ (N_max : ℤ)) :
    let δ := deltaTube M A R ρ α
    let N := chainCount 2 R δ
    ∃ θ ∈ Set.Icc (-α) α, ∃ L : ℂ → ℂ,
      L 0 = Complex.log (f 0) ∧
      (∀ z ∈ UChain N R δ θ, HasDerivAt L (deriv f z / f z) z) ∧
      (∀ z ∈ UChain N R δ θ, Complex.exp (L z) = f z) ∧
      (∀ z ∈ UChain N R δ θ, z ∈ ball 0 1 ∧ f z ≠ 0 ∧
        Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / (A / 2))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R, rayPoint θ t ∈ UChain N R δ θ) ∧
      ContinuousOn (fun t : ℝ => L (rayPoint θ t)) (Set.Icc (0 : ℝ) R) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        |(L (rayPoint θ t) - L 0).im| ≤
          (N : ℝ) * (2 * (C_f_disk R ρ α * Real.log (M / A) + Real.log 2))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        |(L (rayPoint θ t) - L 0).im| ≤
          (N : ℝ) * (2 * C_f_disk R ρ α * Real.log (M / (A / 2)))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R, f (rayPoint θ t) ≠ 0 ∧
        Real.log (M / ‖f (rayPoint θ t)‖) ≤ C_f_disk R ρ α * Real.log (M / A)) := by
  dsimp only
  set δ : ℝ := deltaTube M A R ρ α with hδdef
  set N : ℕ := chainCount 2 R δ with hNdef
  have hR1 : R < 1 := lt_trans hRρ hρ1
  have hAM : A ≤ M := le_trans hf0_ge (hf_le 0 (mem_ball_self zero_lt_one))
  have hδpos : 0 < δ := by rw [hδdef]; exact deltaTube_pos hR0 hR1 hA hM
  have hC1 : 1 ≤ C_f_disk R ρ α := one_le_C_f_disk hR0 hR1
  have hCnn : 0 ≤ C_f_disk R ρ α := le_trans zero_le_one hC1
  obtain ⟨θ, hθ_mem, hray_props, htube_ball, htube_ne, htube_log, htube_log_sharp, htube_mem⟩ :=
    disk_riesz_blaschke_zero_free_tube (f := f) (M := M) (A := A) (R := R) (ρ := ρ) (α := α)
      N_max hM hA hR0 hRρ hρ1 hα0 hα_lt hf_an hf_le hf0_ge hzeros
  have hN1 : 1 ≤ N := by rw [hNdef]; exact one_le_chainCount 2 R δ
  have hNpos_nat : 0 < N := by omega
  have hstep_lt : R / (N : ℝ) < δ / 2 := by
    rw [hNdef]
    exact chainCount_step_lt hR0 hδpos (by norm_num : (0 : ℝ) < 2)
  have hstep_le_r : R / (N : ℝ) ≤ δ / 2 := hstep_lt.le
  have hr_lt_delta : δ / 2 < δ := by linarith
  let Bsharp : ℝ := 2 * (C_f_disk R ρ α * Real.log (M / A) + Real.log 2)
  have hBsharp_nn : 0 ≤ Bsharp := by
    simp only [Bsharp]
    have hlogMA_nn : 0 ≤ Real.log (M / A) := Real.log_nonneg ((one_le_div hA).mpr hAM)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : 0 ≤ C_f_disk R ρ α * Real.log (M / A) := mul_nonneg hCnn hlogMA_nn
    nlinarith
  have hsub_ray : ∀ k ≤ N, ball (chainCenter N R θ k) δ ⊆ rayTube θ R δ :=
    fun k hk => ball_chainCenter_subset_rayTube hR0 hNpos_nat hk
  have hg_diff : ∀ k ≤ N, DifferentiableOn ℂ f (ball (chainCenter N R θ k) δ) := by
    intro k hk
    exact hf_an.differentiableOn.mono (subset_trans (hsub_ray k hk) htube_ball)
  have hg_ne : ∀ k ≤ N, ∀ z ∈ ball (chainCenter N R θ k) δ, f z ≠ 0 := by
    intro k hk z hz
    exact htube_ne z (hsub_ray k hk hz)
  have hphase : ∀ (k : ℕ) (hk : k ≤ N) (L : ℂ → ℂ),
      L (chainCenter N R θ k) = Complex.log (f (chainCenter N R θ k)) →
      (∀ z ∈ ball (chainCenter N R θ k) δ, HasDerivAt L (deriv f z / f z) z) →
      (∀ z ∈ ball (chainCenter N R θ k) δ, Complex.exp (L z) = f z) →
      ∀ w : ℂ, ‖w - chainCenter N R θ k‖ ≤ δ / 2 →
        |(L w - L (chainCenter N R θ k)).im| ≤ Bsharp := by
    intro k hk L _hLw hLderiv hexp w hw
    have hLdiff : DifferentiableOn ℂ L (ball (chainCenter N R θ k) δ) :=
      fun z hz => (hLderiv z hz).differentiableAt.differentiableWithinAt
    have hf_le_ball : ∀ z ∈ ball (chainCenter N R θ k) δ, ‖f z‖ ≤ M := by
      intro z hz
      exact hf_le z (htube_ball (hsub_ray k hk hz))
    have hlog_ball : ∀ z ∈ ball (chainCenter N R θ k) δ,
        Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / A) + Real.log 2 := by
      intro z hz
      exact htube_log_sharp z (hsub_ray k hk hz)
    have h := local_log_phase_half_of_le hM hδpos hLdiff hexp hf_le_ball hlog_ball hw
    simpa only [Bsharp] using h
  obtain ⟨L, hL0, hLderiv, hLexp, hray_U, hcont, hbound_sharp⟩ :=
    chained_disk_log_exists (g := f) (R := R) (δ := δ) (ψ := θ) (r := δ / 2)
      (B_loc := Bsharp) (N := N)
      hR0 hδpos hN1 hstep_le_r hr_lt_delta hBsharp_nn hg_diff hg_ne hphase
  have hsharp_le_std : Bsharp ≤ 2 * C_f_disk R ρ α * Real.log (M / (A / 2)) := by
    have hMA2_eq : Real.log (M / (A / 2)) = Real.log (M / A) + Real.log 2 := by
      have hMA_pos : 0 < M / A := div_pos hM hA
      have hEq : M / (A / 2) = (M / A) * 2 := by field_simp [hA.ne']
      rw [hEq, Real.log_mul hMA_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hCmul : Real.log 2 ≤ C_f_disk R ρ α * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hC1 hlog2_nn
      simpa using this
    simp only [Bsharp]
    rw [hMA2_eq]
    nlinarith
  have hbound_std : ∀ t ∈ Set.Icc (0 : ℝ) R,
      |(L (rayPoint θ t) - L 0).im| ≤
        (N : ℝ) * (2 * C_f_disk R ρ α * Real.log (M / (A / 2))) := by
    intro t ht
    have h1 := hbound_sharp t ht
    have hmul : (N : ℝ) * Bsharp ≤
        (N : ℝ) * (2 * C_f_disk R ρ α * Real.log (M / (A / 2))) :=
      mul_le_mul_of_nonneg_left hsharp_le_std (Nat.cast_nonneg N)
    exact le_trans h1 hmul
  have hU_props : ∀ z ∈ UChain N R δ θ, z ∈ ball 0 1 ∧ f z ≠ 0 ∧
      Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / (A / 2)) := by
    intro z hz
    obtain ⟨kf, hzkf⟩ := hz
    have hkf : kf.val ≤ N := Nat.lt_succ_iff.mp kf.isLt
    have hzray : z ∈ rayTube θ R δ := hsub_ray kf.val hkf hzkf
    exact ⟨htube_ball hzray, htube_ne z hzray, htube_log z hzray⟩
  refine ⟨θ, hθ_mem, L, hL0, hLderiv, hLexp, hU_props, hray_U, hcont,
    hbound_sharp, hbound_std, hray_props⟩

theorem chained_disk_riesz_blaschke_log_ray_phi_sq {f : ℂ → ℂ} {M A R ρ α : ℝ}
    (N_max : ℕ) (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ)
    (hρ1 : ρ < 1) (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) (hf0_ge : A ≤ ‖f 0‖)
    (hzeros : (∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 ρ) u) ≤ (N_max : ℤ)) :
    let δ := deltaTube M A R ρ α
    let NΦ := chainCount 3 R δ
    ∃ θ ∈ Set.Icc (-α) α, ∃ L : ℂ → ℂ,
      L 0 = Complex.log ((f 0) ^ 2) ∧
      (∀ z ∈ UChain NΦ R δ θ,
        HasDerivAt L (deriv (fun w : ℂ => (f w) ^ 2) z / (f z) ^ 2) z) ∧
      (∀ z ∈ UChain NΦ R δ θ, Complex.exp (L z) = (f z) ^ 2) ∧
      (∀ z ∈ UChain NΦ R δ θ, z ∈ ball 0 1 ∧ f z ≠ 0 ∧
        Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / (A / 2))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R, rayPoint θ t ∈ UChain NΦ R δ θ) ∧
      ContinuousOn (fun t : ℝ => L (rayPoint θ t)) (Set.Icc (0 : ℝ) R) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        |(L (rayPoint θ t) - L 0).im| ≤
          (NΦ : ℝ) * (2 * C_f_disk R ρ α * Real.log (M / (A / 2)))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R, f (rayPoint θ t) ≠ 0 ∧
        Real.log (M / ‖f (rayPoint θ t)‖) ≤ C_f_disk R ρ α * Real.log (M / A)) := by
  dsimp only
  set δ : ℝ := deltaTube M A R ρ α with hδdef
  set NΦ : ℕ := chainCount 3 R δ with hNΦdef
  have hR1 : R < 1 := lt_trans hRρ hρ1
  have hAM : A ≤ M := le_trans hf0_ge (hf_le 0 (mem_ball_self zero_lt_one))
  have hδpos : 0 < δ := by rw [hδdef]; exact deltaTube_pos hR0 hR1 hA hM
  have hCnn : 0 ≤ C_f_disk R ρ α := C_f_disk_nonneg hR0 hR1
  obtain ⟨θ, hθ_mem, hray_props, htube_ball, htube_ne, htube_log, -, htube_mem⟩ :=
    disk_riesz_blaschke_zero_free_tube (f := f) (M := M) (A := A) (R := R) (ρ := ρ) (α := α)
      N_max hM hA hR0 hRρ hρ1 hα0 hα_lt hf_an hf_le hf0_ge hzeros
  have hN1 : 1 ≤ NΦ := by rw [hNΦdef]; exact one_le_chainCount 3 R δ
  have hNpos_nat : 0 < NΦ := by omega
  have hstep_lt : R / (NΦ : ℝ) < δ / 3 := by
    rw [hNΦdef]
    exact chainCount_step_lt hR0 hδpos (by norm_num : (0 : ℝ) < 3)
  have hstep_le_r : R / (NΦ : ℝ) ≤ δ / 3 := hstep_lt.le
  have hr_lt_delta : δ / 3 < δ := by linarith
  let BΦ : ℝ := 2 * C_f_disk R ρ α * Real.log (M / (A / 2))
  have hBΦ_nn : 0 ≤ BΦ := by
    simp only [BΦ]
    have hA2_pos : 0 < A / 2 := by linarith
    have hM_A2 : 1 ≤ M / (A / 2) := by
      rw [one_le_div hA2_pos]
      linarith
    have hlog_nn : 0 ≤ Real.log (M / (A / 2)) := Real.log_nonneg hM_A2
    have h1 : 0 ≤ C_f_disk R ρ α * Real.log (M / (A / 2)) := mul_nonneg hCnn hlog_nn
    nlinarith
  have hsub_ray : ∀ k ≤ NΦ, ball (chainCenter NΦ R θ k) δ ⊆ rayTube θ R δ :=
    fun k hk => ball_chainCenter_subset_rayTube hR0 hNpos_nat hk
  have hg_diff : ∀ k ≤ NΦ,
      DifferentiableOn ℂ (fun z : ℂ => (f z) ^ 2) (ball (chainCenter NΦ R θ k) δ) := by
    intro k hk
    have hsub : ball (chainCenter NΦ R θ k) δ ⊆ ball 0 1 :=
      subset_trans (hsub_ray k hk) htube_ball
    have hfdiff : DifferentiableOn ℂ f (ball (chainCenter NΦ R θ k) δ) :=
      hf_an.differentiableOn.mono hsub
    have hpow := hfdiff.pow 2
    have hfun : (fun z : ℂ => (f z) ^ 2) = (f ^ 2) := by
      funext z
      simp only [Pi.pow_apply]
    rw [hfun]
    exact hpow
  have hg_ne : ∀ k ≤ NΦ, ∀ z ∈ ball (chainCenter NΦ R θ k) δ, (f z) ^ 2 ≠ 0 := by
    intro k hk z hz
    exact pow_ne_zero 2 (htube_ne z (hsub_ray k hk hz))
  have hphase : ∀ (k : ℕ) (hk : k ≤ NΦ) (L : ℂ → ℂ),
      L (chainCenter NΦ R θ k) = Complex.log ((f (chainCenter NΦ R θ k)) ^ 2) →
      (∀ z ∈ ball (chainCenter NΦ R θ k) δ,
        HasDerivAt L (deriv (fun w : ℂ => (f w) ^ 2) z / (f z) ^ 2) z) →
      (∀ z ∈ ball (chainCenter NΦ R θ k) δ, Complex.exp (L z) = (f z) ^ 2) →
      ∀ w : ℂ, ‖w - chainCenter NΦ R θ k‖ ≤ δ / 3 →
        |(L w - L (chainCenter NΦ R θ k)).im| ≤ BΦ := by
    intro k hk L _hLw hLderiv hexp w hw
    have hLdiff : DifferentiableOn ℂ L (ball (chainCenter NΦ R θ k) δ) :=
      fun z hz => (hLderiv z hz).differentiableAt.differentiableWithinAt
    have hf_ne_ball : ∀ z ∈ ball (chainCenter NΦ R θ k) δ, f z ≠ 0 := by
      intro z hz
      exact htube_ne z (hsub_ray k hk hz)
    have hf_le_ball : ∀ z ∈ ball (chainCenter NΦ R θ k) δ, ‖f z‖ ≤ M := by
      intro z hz
      exact hf_le z (htube_ball (hsub_ray k hk hz))
    have hlog_ball : ∀ z ∈ ball (chainCenter NΦ R θ k) δ,
        Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / (A / 2)) := by
      intro z hz
      exact htube_log z (hsub_ray k hk hz)
    have h := local_phi_sq_phase_third_of_le (L := L) (f := f)
      (w₀ := chainCenter NΦ R θ k) (M := M) (A := A / 2)
      (C := C_f_disk R ρ α) (δ := δ)
      hM hδpos hLdiff hexp hf_ne_ball hf_le_ball hlog_ball hw
    simpa only [BΦ] using h
  obtain ⟨L, hL0, hLderiv, hLexp, hray_U, hcont, hbound⟩ :=
    chained_disk_log_exists (g := fun z : ℂ => (f z) ^ 2) (R := R) (δ := δ) (ψ := θ)
      (r := δ / 3) (B_loc := BΦ) (N := NΦ)
      hR0 hδpos hN1 hstep_le_r hr_lt_delta hBΦ_nn hg_diff hg_ne hphase
  have hU_props : ∀ z ∈ UChain NΦ R δ θ, z ∈ ball 0 1 ∧ f z ≠ 0 ∧
      Real.log (M / ‖f z‖) ≤ C_f_disk R ρ α * Real.log (M / (A / 2)) := by
    intro z hz
    obtain ⟨kf, hzkf⟩ := hz
    have hkf : kf.val ≤ NΦ := Nat.lt_succ_iff.mp kf.isLt
    have hzray : z ∈ rayTube θ R δ := hsub_ray kf.val hkf hzkf
    exact ⟨htube_ball hzray, htube_ne z hzray, htube_log z hzray⟩
  refine ⟨θ, hθ_mem, L, ?_, ?_, ?_, hU_props, hray_U, hcont, hbound, hray_props⟩
  · simpa only [Pi.pow_apply] using hL0
  · intro z hz
    simpa only [Pi.pow_apply] using hLderiv z hz
  · intro z hz
    simpa only [Pi.pow_apply] using hLexp z hz

theorem chained_disk_riesz_blaschke_log_ray_tight {f : ℂ → ℂ} {M A R ρ α : ℝ}
    (N_max : ℕ) (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ)
    (hρ1 : ρ < 1) (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) (hf0_ge : A ≤ ‖f 0‖)
    (hzeros : (∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 ρ) u) ≤ (N_max : ℤ)) :
    let δ := deltaTube M A R ρ α
    let N := chainCount 2 R δ
    ∃ θ ∈ Set.Icc (-α) α, ∃ L : ℂ → ℂ,
      L 0 = Complex.log (f 0) ∧
      (∀ z ∈ UChain N R δ θ, HasDerivAt L (deriv f z / f z) z) ∧
      (∀ z ∈ UChain N R δ θ, Complex.exp (L z) = f z) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R, rayPoint θ t ∈ UChain N R δ θ) ∧
      ContinuousOn (fun t : ℝ => L (rayPoint θ t)) (Set.Icc (0 : ℝ) R) ∧
      ∃ r1 : ℝ, (2 * R + ρ) / 3 < r1 ∧ r1 < (R + 2 * ρ) / 3 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) R,
          |(L (rayPoint θ t) - L 0).im| ≤
            TightRayPhase.tightConst R ρ r1 * Real.log (M / A) := by
  dsimp only
  set δ : ℝ := deltaTube M A R ρ α
  set N : ℕ := chainCount 2 R δ
  obtain ⟨θ, hθ, L, hL0, hLderiv, hLexp, -, hrayU, hcont, -, -, hray_props⟩ :=
    chained_disk_riesz_blaschke_log_ray (f := f) (M := M) (A := A) (R := R)
      (ρ := ρ) (α := α) N_max hM hA hR0 hRρ hρ1 hα0 hα_lt hf_an hf_le hf0_ge hzeros
  have hray_ne : ∀ t ∈ Set.Icc (0 : ℝ) R, f (TightRayPhase.rayPt θ t) ≠ 0 := by
    intro t ht
    simpa [TightRayPhase.rayPt, rayPoint] using (hray_props t ht).1
  have hLexp' : ∀ t ∈ Set.Icc (0 : ℝ) R,
      Complex.exp (L (TightRayPhase.rayPt θ t)) = f (TightRayPhase.rayPt θ t) := by
    intro t ht
    have hmem : TightRayPhase.rayPt θ t ∈ UChain N R δ θ := by
      simpa [TightRayPhase.rayPt, rayPoint] using hrayU t ht
    simpa [TightRayPhase.rayPt, rayPoint] using hLexp (TightRayPhase.rayPt θ t) hmem
  have hcont' : ContinuousOn (fun t : ℝ => L (TightRayPhase.rayPt θ t)) (Set.Icc 0 R) := by
    simpa [TightRayPhase.rayPt, rayPoint] using hcont
  obtain ⟨r1, hab, hba, hbound⟩ :=
    TightRayPhase.tight_ray_phase_of_log (f := f) (L := L) (M := M) (A := A)
      (R := R) (ρ := ρ) (θ := θ) hM hA hR0 hRρ hρ1 hf_an hf_le hf0_ge
      hray_ne hLexp' hcont'
  refine ⟨θ, hθ, L, hL0, hLderiv, hLexp, hrayU, hcont, r1, hab, hba, fun t ht => ?_⟩
  have hb := hbound t ht
  simpa [TightRayPhase.rayPt, rayPoint, rayPoint_zero, hL0] using hb

theorem chained_disk_riesz_blaschke_log_ray_phi_sq_tight {f : ℂ → ℂ} {M A R ρ α : ℝ}
    (N_max : ℕ) (hM : 0 < M) (hA : 0 < A) (hR0 : 0 < R) (hRρ : R < ρ)
    (hρ1 : ρ < 1) (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (hf_an : AnalyticOnNhd ℂ f (ball 0 1))
    (hf_le : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) (hf0_ge : A ≤ ‖f 0‖)
    (hzeros : (∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 ρ) u) ≤ (N_max : ℤ)) :
    let δ := deltaTube M A R ρ α
    let NΦ := chainCount 3 R δ
    ∃ θ ∈ Set.Icc (-α) α, ∃ L : ℂ → ℂ,
      L 0 = Complex.log ((f 0) ^ 2) ∧
      (∀ z ∈ UChain NΦ R δ θ,
        HasDerivAt L (deriv (fun w : ℂ => (f w) ^ 2) z / (f z) ^ 2) z) ∧
      (∀ z ∈ UChain NΦ R δ θ, Complex.exp (L z) = (f z) ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R, rayPoint θ t ∈ UChain NΦ R δ θ) ∧
      ContinuousOn (fun t : ℝ => L (rayPoint θ t)) (Set.Icc (0 : ℝ) R) ∧
      ∃ r1 : ℝ, (2 * R + ρ) / 3 < r1 ∧ r1 < (R + 2 * ρ) / 3 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) R,
          |(L (rayPoint θ t) - L 0).im| ≤
            2 * TightRayPhase.tightConst R ρ r1 * Real.log (M / A) := by
  dsimp only
  set δ : ℝ := deltaTube M A R ρ α
  set NΦ : ℕ := chainCount 3 R δ
  obtain ⟨θ, hθ, L, hL0, hLderiv, hLexp, -, hrayU, hcont, -, hray_props⟩ :=
    chained_disk_riesz_blaschke_log_ray_phi_sq (f := f) (M := M) (A := A) (R := R)
      (ρ := ρ) (α := α) N_max hM hA hR0 hRρ hρ1 hα0 hα_lt hf_an hf_le hf0_ge hzeros
  have hray_ne : ∀ t ∈ Set.Icc (0 : ℝ) R, f (TightRayPhase.rayPt θ t) ≠ 0 := by
    intro t ht
    simpa [TightRayPhase.rayPt, rayPoint] using (hray_props t ht).1
  have hLexp' : ∀ t ∈ Set.Icc (0 : ℝ) R,
      Complex.exp (L (TightRayPhase.rayPt θ t)) = (f (TightRayPhase.rayPt θ t)) ^ 2 := by
    intro t ht
    have hmem : TightRayPhase.rayPt θ t ∈ UChain NΦ R δ θ := by
      simpa [TightRayPhase.rayPt, rayPoint] using hrayU t ht
    simpa [TightRayPhase.rayPt, rayPoint] using hLexp (TightRayPhase.rayPt θ t) hmem
  have hcont' : ContinuousOn (fun t : ℝ => L (TightRayPhase.rayPt θ t)) (Set.Icc 0 R) := by
    simpa [TightRayPhase.rayPt, rayPoint] using hcont
  obtain ⟨r1, hab, hba, hbound⟩ :=
    TightRayPhase.tight_ray_phase_phi_sq_of_log (f := f) (L2 := L) (M := M) (A := A)
      (R := R) (ρ := ρ) (θ := θ) hM hA hR0 hRρ hρ1 hf_an hf_le hf0_ge
      hray_ne hLexp' hcont'
  refine ⟨θ, hθ, L, hL0, hLderiv, hLexp, hrayU, hcont, r1, hab, hba, fun t ht => ?_⟩
  have hb := hbound t ht
  simpa [TightRayPhase.rayPt, rayPoint, rayPoint_zero, hL0] using hb

#print axioms disk_riesz_blaschke_zero_free_tube
#print axioms chained_disk_log_exists
#print axioms chained_disk_riesz_blaschke_log_ray
#print axioms chained_disk_riesz_blaschke_log_ray_phi_sq
#print axioms chained_disk_riesz_blaschke_log_ray_tight
#print axioms chained_disk_riesz_blaschke_log_ray_phi_sq_tight

end ChainedDiskLogRay
