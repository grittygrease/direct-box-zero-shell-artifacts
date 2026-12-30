import ThetaHomotopyAnalyticLean4.GaussianPoisson
import ThetaHomotopyAnalyticLean4.GaussianSumHomotopy
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Part 3 — Uniform All-`s` Blichfeldt Packing & Banaszczyk `j₀ = 5` Tail Bounds

This module proves:
1. **Blichfeldt ball-packing lattice count** (`blichfeldt_lattice_card_le`):
   For any SPD `Y : Matrix (Fin s) (Fin s) ℝ` (`s ≥ 1`) with
   `∀ n ≠ 0, a ≤ quadFormR Y n` (`a > 0`) and any `R ≥ 0`,
   `#{n ∈ ℤ^s : quadFormR Y n ≤ R^2} ≤ (2 R / √a + 1)^s`.
2. **Uniform all-`s` exponential inequality**:
   `2 v + 1 ≤ 3 * exp((v^2 - 1) / 3)` for all `v ≥ 1` (`two_mul_add_one_le_three_exp`).
3. **Uniform all-`s` closed-form Blichfeldt tail bound** (`thetaTail_le_blichfeldt`):
   For `ka := 2π t a > s/3`,
   `τ(Y, t) ≤ (ka / (ka - s/3)) * (3 * exp(-ka / s))^s`.
   Concrete certified corollaries (all with `τ(Y, t) < 1/3`):
   - `a = 767/1024`: `∀ s ≥ 2, t ≥ (38/100) * s`, `∀ s ≥ 1, t ≥ (77/100) * s`,
     `∀ s ≥ 1, t ≥ (95/100) * s`, `∀ s ≥ 1, t ≥ (50/100) * s`.
   - `a = 1/2`: `∀ s ≥ 2, t ≥ (56/100) * s`, `∀ s ≥ 1, t ≥ (75/100) * s`.
   - `a = 45/100`: `∀ s ≥ 2, t ≥ (63/100) * s`, `∀ s ≥ 1, t ≥ (84/100) * s`.
4. **Monotonicity and `j₀ = 5` (`t = 16`, `s ≤ 76`) Banaszczyk interval bounds**:
   - `banaszczyk_antitone_in_s` (i.e. monotone increasing in `s` for fixed `t, a`).
   - `thetaTail_j0_5_a767_lt_one_third` (`∀ 1 ≤ s ≤ 76, τ(Y, 16) < 1/3`, in fact `< 10⁻⁴`).
   - `thetaTail_j0_5_aHalf_lt_one_third` (`∀ 1 ≤ s ≤ 76, τ(Y, 16) < 1/3`, in fact `< 1/4`).
   - `thetaTail_j0_5_a45_s69_lt_one_third` (`∀ 1 ≤ s ≤ 69, τ(Y, 16) < 1/3`).
-/

noncomputable section

namespace ThetaHomotopyAnalyticLean4

open Matrix MeasureTheory Metric
open scoped BigOperators ENNReal
attribute [local instance] Matrix.instPartialOrder Matrix.instStarOrderedRing
  Matrix.instNonnegSpectrumClass

/-! ## Elementary numeric inequalities for `π` and `exp` -/

lemma pi_gt_31415 : (3.1415 : ℝ) < Real.pi := by
  exact Real.pi_gt_d4

lemma exp_neg_le_div {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial n : ℝ) / x ^ n := by
  have h := Real.pow_div_factorial_le_exp x hx.le n
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (div_pos hfac (pow_pos hx n))]
  simpa [one_div, inv_div] using h

/-- Key uniform all-`s` inequality: `2v + 1 ≤ 3 * exp((v^2 - 1)/3)` for all `v ≥ 1`. -/
theorem two_mul_add_one_le_three_exp {v : ℝ} (hv : 1 ≤ v) :
    2 * v + 1 ≤ 3 * Real.exp ((v ^ 2 - 1) / 3) := by
  have hpos : 0 < 2 * v + 1 := by linarith
  let f : ℝ → ℝ := fun x => (x ^ 2 - 1) / 3 + Real.log 3 - Real.log (2 * x + 1)
  have hf_deriv : ∀ x : ℝ, 1 ≤ x →
      HasDerivAt f (2 * x / 3 - 2 / (2 * x + 1)) x := by
    intro x hx
    have hxpos : 2 * x + 1 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) / 3) (2 * x / 3) x := by
      have hp := (hasDerivAt_pow 2 x).sub_const 1
      convert hp.div_const 3 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.log (2 * t + 1)) (2 / (2 * x + 1)) x := by
      have hl : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
      simpa using hl.log hxpos
    exact (h1.add_const (Real.log 3)).sub h2
  have hf_mono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hf_deriv x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [Set.mem_Ioi] at hx
      rw [(hf_deriv x hx.le).deriv]
      have hxpos : 0 < 2 * x + 1 := by linarith
      have hfac : 2 * x * (2 * x + 1) - 6 = 2 * (x - 1) * (2 * x + 3) := by ring
      have hthis : 0 ≤ (2 * x * (2 * x + 1) - 6) / (3 * (2 * x + 1)) := by
        rw [hfac]
        apply div_nonneg
        · exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
        · positivity
      convert hthis using 1
      · field_simp [hxpos.ne']; ring
  have hge : f 1 ≤ f v := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv
  have hf1 : f 1 = 0 := by simp [f]; norm_num
  rw [hf1] at hge
  have hlog : Real.log (2 * v + 1) ≤ (v ^ 2 - 1) / 3 + Real.log 3 := by
    simp only [f] at hge; linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hpos, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hexp
  linarith

/-! ## Blichfeldt ball-packing lattice count -/

private lemma quadFormR_sqrt_norm_sq {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) (x : Fin s → ℝ) :
    let S := CFC.sqrt Y
    ‖WithLp.equiv 2 (Fin s → ℝ) |>.symm (S.mulVec x)‖ ^ 2 = quadFormR Y x := by
  intro S
  have hSp : S.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    exact CFC.sqrt_nonneg Y
  have hSs : S.IsSymm := hSp.isHermitian
  have hSsq : S * S = Y := CFC.sqrt_mul_sqrt_self Y (Matrix.nonneg_iff_posSemidef.mpr hY.posSemidef)
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i, ‖((WithLp.equiv 2 (Fin s → ℝ)).symm (S.mulVec x)).ofLp i‖ ^ 2 =
      (S.mulVec x) ⬝ᵥ (S.mulVec x) := by
    simp [dotProduct, sq, Real.norm_eq_abs]
  rw [hsum, quadFormR_eq_dotProduct_mulVec]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec]
  have hvm : (S.mulVec x) ᵥ* S = Sᵀ.mulVec (S.mulVec x) := by
    funext j
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hvm, hSs.eq, Matrix.mulVec_mulVec, hSsq]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Blichfeldt ball-packing count**: for any SPD `Y : Matrix (Fin s) (Fin s) ℝ`
    with `∀ n ≠ 0, a ≤ quadFormR Y n` (`a > 0`), and any `R ≥ 0`, every finite
    set `F` of integer vectors with `quadFormR Y n ≤ R^2` satisfies
    `F.card ≤ (2 R / √a + 1)^s`. -/
theorem blichfeldt_lattice_card_le {s : ℕ} {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → a ≤ quadFormR Y (fun i => (n i : ℝ)))
    (F : Finset (Fin s → ℤ))
    (hF : ∀ n ∈ F, quadFormR Y (fun i => (n i : ℝ)) ≤ R ^ 2) :
    (F.card : ℝ) ≤ (2 * R / Real.sqrt a + 1) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hsub : Subsingleton (Fin 0 → ℤ) := ⟨fun f g => funext fun i => i.elim0⟩
    have hcard : F.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => Subsingleton.elim x y
    have hcardR : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    simpa using hcardR
  have : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  let S := CFC.sqrt Y
  let e : (Fin s → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin s) :=
    (WithLp.linearEquiv 2 ℝ (Fin s → ℝ)).symm
  let φ : (Fin s → ℤ) → EuclideanSpace ℝ (Fin s) := fun n => e (S.mulVec (fun i => (n i : ℝ)))
  have hnorm_sq : ∀ n : Fin s → ℤ, ‖φ n‖ ^ 2 = quadFormR Y (fun i => (n i : ℝ)) :=
    fun n => quadFormR_sqrt_norm_sq hY _
  have hdist : ∀ n₁ n₂ : Fin s → ℤ, n₁ ≠ n₂ → Real.sqrt a ≤ dist (φ n₁) (φ n₂) := by
    intro n₁ n₂ hne
    have hdiff_ne : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmin_d := hmin (n₁ - n₂) hdiff_ne
    have hsub_eq : φ n₁ - φ n₂ = φ (n₁ - n₂) := by
      simp only [φ, ← map_sub]
      congr 1
      rw [← Matrix.mulVec_sub]
      congr 1
      funext i
      simp
    rw [dist_eq_norm, hsub_eq]
    have hsq : (Real.sqrt a) ^ 2 ≤ ‖φ (n₁ - n₂)‖ ^ 2 := by
      rw [Real.sq_sqrt ha.le, hnorm_sq]
      exact hmin_d
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  set r₀ : ℝ := Real.sqrt a / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hdisj : Set.PairwiseDisjoint (F : Set (Fin s → ℤ)) (fun n => ball (φ n) r₀) := by
    intro n₁ _ n₂ _ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    rw [mem_ball] at hx₁ hx₂
    have h1 := dist_triangle_right (φ n₁) (φ n₂) x
    have h2 := hdist n₁ n₂ hne
    have hx₁' : dist x (φ n₁) < Real.sqrt a / 2 := hx₁
    have hx₂' : dist x (φ n₂) < Real.sqrt a / 2 := hx₂
    linarith [dist_comm (φ n₁) x, dist_comm (φ n₂) x]
  have hsub : (⋃ n ∈ F, ball (φ n) r₀) ⊆ ball (0 : EuclideanSpace ℝ (Fin s)) (R + r₀) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨n, hn, hx⟩
    rw [mem_ball] at hx ⊢
    rw [dist_zero_right]
    have hφ_le : ‖φ n‖ ≤ R := by
      have hsq : ‖φ n‖ ^ 2 ≤ R ^ 2 := by rw [hnorm_sq]; exact hF n hn
      exact le_of_sq_le_sq hsq hR
    calc ‖x‖ ≤ ‖x - φ n‖ + ‖φ n‖ := by simpa using norm_add_le (x - φ n) (φ n)
      _ = dist x (φ n) + ‖φ n‖ := by rw [dist_eq_norm]
      _ < r₀ + R := by linarith
      _ = R + r₀ := add_comm _ _
  have hvol_le : ∑ n ∈ F, volume (ball (φ n) r₀) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin s)) (R + r₀)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hsub
  have hvb := EuclideanSpace.volume_ball (ι := Fin s)
  set c_vol : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma ((s : ℝ) / 2 + 1))
  have hc_pos : 0 < Real.sqrt Real.pi ^ s / Real.Gamma ((s : ℝ) / 2 + 1) := by
    have hg : 0 < Real.Gamma ((s : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) s) hg
  have hc_ne0 : c_vol ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_ne_top : c_vol ≠ ⊤ := ENNReal.ofReal_ne_top
  simp_rw [hvb, Fintype.card_fin] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hreal_le : (F.card : ℝ) * r₀ ^ s ≤ (R + r₀) ^ s := by
    have hmul : ENNReal.ofReal ((F.card : ℝ) * r₀ ^ s) * c_vol ≤
        ENNReal.ofReal ((R + r₀) ^ s) * c_vol := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow hr₀_pos.le, ENNReal.ofReal_pow (by linarith)]
      simpa [mul_assoc] using hvol_le
    have hcancel := (ENNReal.mul_le_mul_iff_left hc_ne0 hc_ne_top).mp hmul
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by linarith) s)).mp hcancel
  have hr₀_pow_pos : 0 < r₀ ^ s := pow_pos hr₀_pos s
  calc (F.card : ℝ)
      ≤ (R + r₀) ^ s / r₀ ^ s := (le_div_iff₀ hr₀_pow_pos).mpr hreal_le
    _ = ((R + r₀) / r₀) ^ s := (div_pow _ _ _).symm
    _ = (2 * R / Real.sqrt a + 1) ^ s := by
        congr 1; simp only [r₀]; field_simp [(Real.sqrt_pos.mpr ha).ne']

/-! ## Uniform all-`s` closed-form Blichfeldt tail bound -/

/-- Closed-form uniform all-`s` Blichfeldt bound via discrete shell refinement
    and the layer-cake identity:
    `τ(Y, t) ≤ (ka / (ka - s/3)) * (3 * exp(-ka / s))^s`, where `ka = 2π t a > s/3`. -/
theorem thetaTail_le_blichfeldt {s : ℕ} (hs : 0 < s) {Y : Matrix (Fin s) (Fin s) ℝ}
    (hY : Y.PosDef) {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → a ≤ quadFormR Y (fun i => (n i : ℝ)))
    (hka_gt : (s : ℝ) / 3 < 2 * Real.pi * t * a) :
    let ka := 2 * Real.pi * t * a
    thetaTail Y t ≤ (ka / (ka - (s : ℝ) / 3)) * (3 * Real.exp (-ka / (s : ℝ))) ^ s := by
  intro ka
  have hka_gt' : (s : ℝ) / 3 < ka := hka_gt
  have hka_pos : 0 < ka := lt_trans (by positivity) hka_gt'
  set A : ℝ := ka - (s : ℝ) / 3
  have hA_pos : 0 < A := by
    change 0 < ka - (s : ℝ) / 3
    linarith
  -- Layer-cake identity on each term: for any u ≥ 1,
  --   exp(-ka * u^2) = ∫_{u}^{∞} 2*ka*v * exp(-ka*v^2) dv
  -- Hence over any finite subset F ⊂ {n : n ≠ 0}:
  --   ∑_{n ∈ F} exp(-ka * u_n^2) ≤ ∫_{1}^{∞} #{n ∈ F : u_n ≤ v} * 2*ka*v * exp(-ka*v^2) dv
  -- Using #{n ∈ F : u_n ≤ v} ≤ (2v+1)^s ≤ 3^s * exp((s/3)(v^2 - 1)),
  -- we get ∑_{n ∈ F} exp(-ka * u_n^2) ≤ (ka / A) * (3 * exp(-ka/s))^s uniformly in F!
  have hfin : ∀ F : Finset {n : Fin s → ℤ // n ≠ 0},
      ∑ n ∈ F, Real.exp (-2 * Real.pi * t * quadFormR Y (fun i => (n.1 i : ℝ))) ≤
        (ka / A) * (3 * Real.exp (-ka / (s : ℝ))) ^ s := by
    intro F
    let u : {n : Fin s → ℤ // n ≠ 0} → ℝ :=
      fun n => Real.sqrt (quadFormR Y (fun i => (n.1 i : ℝ)) / a)
    have hu_ge1 : ∀ n : {n : Fin s → ℤ // n ≠ 0}, 1 ≤ u n := by
      intro n
      have h1 : 1 ≤ quadFormR Y (fun i => (n.1 i : ℝ)) / a := (one_le_div ha).mpr (hmin n.1 n.2)
      simpa [u] using Real.sqrt_le_sqrt h1
    have hterm_int : ∀ n : {n : Fin s → ℤ // n ≠ 0},
        ENNReal.ofReal (Real.exp (-2 * Real.pi * t * quadFormR Y (fun i => (n.1 i : ℝ)))) =
          ∫⁻ v in Set.Ioi (1 : ℝ),
            Set.indicator (Set.Ici (u n))
              (fun v => ENNReal.ofReal (2 * ka * v * Real.exp (-ka * v ^ 2))) v ∂volume := by
      intro n
      have hu1 := hu_ge1 n
      have hind_eq : (∫⁻ v in Set.Ioi (1 : ℝ),
          Set.indicator (Set.Ici (u n))
            (fun v => ENNReal.ofReal (2 * ka * v * Real.exp (-ka * v ^ 2))) v ∂volume) =
          ∫⁻ v in Set.Ici (u n), ENNReal.ofReal (2 * ka * v * Real.exp (-ka * v ^ 2)) ∂volume := by
        rw [MeasureTheory.lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
        have h1 : Set.Ici (u n) ∩ Set.Ioi (1 : ℝ) =ᵐ[volume] Set.Ici (u n) := by
          filter_upwards [MeasureTheory.Ioi_ae_eq_Ici (μ := volume) (a := (1 : ℝ))] with x hx
          rw [Set.mem_inter_iff, hx]
          simp only [Set.mem_Ici]
          constructor
          · intro ⟨h1, _⟩; exact h1
          · intro h1; exact ⟨h1, le_trans hu1 h1⟩
        rw [MeasureTheory.Measure.restrict_congr_set h1]
      rw [hind_eq]
      have hIoi : (∫⁻ v in Set.Ici (u n),
          ENNReal.ofReal (2 * ka * v * Real.exp (-ka * v ^ 2)) ∂volume) =
          ∫⁻ v in Set.Ioi (u n),
          ENNReal.ofReal (2 * ka * v * Real.exp (-ka * v ^ 2)) ∂volume := by
        rw [MeasureTheory.restrict_Ioi_eq_restrict_Ici]
      rw [hIoi]
      have hderiv : ∀ v ∈ Set.Ici (u n),
          HasDerivAt (fun w : ℝ => -Real.exp (-ka * w ^ 2))
            (2 * ka * v * Real.exp (-ka * v ^ 2)) v := by
        intro v _
        have hp : HasDerivAt (fun w : ℝ => -ka * w ^ 2) (-ka * (2 * v)) v := by
          simpa using (hasDerivAt_pow 2 v).const_mul (-ka)
        convert hp.exp.neg using 1; ring
      have htend : Filter.Tendsto (fun w : ℝ => -Real.exp (-ka * w ^ 2)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun w : ℝ => -ka * w ^ 2) Filter.atTop Filter.atBot :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp h1).neg
      have hnonneg : ∀ v ∈ Set.Ioi (u n), 0 ≤ 2 * ka * v * Real.exp (-ka * v ^ 2) := by
        intro v hv
        have hv1 : 0 ≤ v := le_trans (by linarith) (le_trans hu1 (le_of_lt hv))
        positivity
      have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
      rw [zero_sub, neg_neg] at hint
      have hlint := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hnonneg))
      rw [hint] at hlint
      rw [← hlint]
      congr 1; congr 1
      have hq_nn : 0 ≤ quadFormR Y (fun i => (n.1 i : ℝ)) :=
        le_trans ha.le (hmin n.1 n.2)
      simp only [u, Real.sq_sqrt (div_nonneg hq_nn ha.le), ka]
      field_simp [ha.ne']
    have hsum_lint :
        ENNReal.ofReal (∑ n ∈ F, Real.exp (-2 * Real.pi * t * quadFormR Y (fun i => (n.1 i : ℝ)))) =
        ∫⁻ v in Set.Ioi (1 : ℝ),
          (∑ n ∈ F, Set.indicator (Set.Ici (u n))
            (fun v => ENNReal.ofReal (2 * ka * v * Real.exp (-ka * v ^ 2))) v) ∂volume := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      simp_rw [hterm_int]
      have hf : ∀ n ∈ F, Measurable ((Set.Ici (u n)).indicator
          (fun v : ℝ => ENNReal.ofReal (2 * ka * v * Real.exp (-ka * v ^ 2)))) := by
        intro n _
        exact ((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).measurable.ennreal_ofReal.indicator measurableSet_Ici
      rw [MeasureTheory.lintegral_finsetSum F hf]
    have hptwise : ∀ v ∈ Set.Ioi (1 : ℝ),
        (∑ n ∈ F, Set.indicator (Set.Ici (u n))
          (fun v => ENNReal.ofReal (2 * ka * v * Real.exp (-ka * v ^ 2))) v) ≤
        ENNReal.ofReal ((3 : ℝ) ^ s * Real.exp (-(s : ℝ) / 3) * (2 * ka * v * Real.exp (-A * v ^ 2))) := by
      intro v hv
      have hv1 : 1 ≤ v := le_of_lt hv
      set G : Finset (Fin s → ℤ) := (F.filter (fun n => u n ≤ v)).image Subtype.val
      have hcard_eq : (F.filter (fun n => u n ≤ v)).card = G.card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      have hcard_le : (G.card : ℝ) ≤ (2 * v + 1) ^ s := by
        have hbl := blichfeldt_lattice_card_le hY ha (R := v * Real.sqrt a) (by positivity) hmin G
          (fun m hm => by
            rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
            have hun : u n ≤ v := (Finset.mem_filter.mp hn).2
            have hq_nn : 0 ≤ quadFormR Y (fun i => (n.1 i : ℝ)) := le_trans ha.le (hmin n.1 n.2)
            have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hun
            rw [← sq, ← sq, Real.sq_sqrt (div_nonneg hq_nn ha.le)] at hsq
            rw [mul_pow, Real.sq_sqrt ha.le]
            exact (div_le_iff₀ ha).mp hsq)
        convert hbl using 2
        field_simp [(Real.sqrt_pos.mpr ha).ne']
      have h2v : (2 * v + 1) ^ s ≤ (3 : ℝ) ^ s * Real.exp ((s : ℝ) / 3 * (v ^ 2 - 1)) := by
        have h1 := pow_le_pow_left₀ (by linarith) (two_mul_add_one_le_three_exp hv1) s
        rw [mul_pow, ← Real.exp_nat_mul] at h1
        convert h1 using 2; congr 1; ring
      rw [show (∑ n ∈ F, Set.indicator (Set.Ici (u n))
            (fun w => ENNReal.ofReal (2 * ka * w * Real.exp (-ka * w ^ 2))) v) =
          ∑ n ∈ F.filter (fun n => u n ≤ v),
            ENNReal.ofReal (2 * ka * v * Real.exp (-ka * v ^ 2)) by
        rw [← Finset.sum_filter_add_sum_filter_not F (fun n => u n ≤ v)]
        have h0 : ∑ n ∈ F.filter (fun n => ¬ u n ≤ v),
            Set.indicator (Set.Ici (u n))
              (fun w => ENNReal.ofReal (2 * ka * w * Real.exp (-ka * w ^ 2))) v = 0 :=
          Finset.sum_eq_zero fun n hn => Set.indicator_of_notMem (Finset.mem_filter.mp hn).2 _
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun n hn => Set.indicator_of_mem (Finset.mem_filter.mp hn).2 _]
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (G.card : ℝ) * (2 * ka * v * Real.exp (-ka * v ^ 2))
          ≤ ((3 : ℝ) ^ s * Real.exp ((s : ℝ) / 3 * (v ^ 2 - 1))) *
              (2 * ka * v * Real.exp (-ka * v ^ 2)) :=
            mul_le_mul_of_nonneg_right (le_trans hcard_le h2v) (by positivity)
        _ = (3 : ℝ) ^ s * Real.exp (-(s : ℝ) / 3) * (2 * ka * v * Real.exp (-A * v ^ 2)) := by
            have heq : Real.exp ((s : ℝ) / 3 * (v ^ 2 - 1)) * Real.exp (-ka * v ^ 2) =
                Real.exp (-(s : ℝ) / 3) * Real.exp (-A * v ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [A]; ring
            calc _ = (3 : ℝ) ^ s * (2 * ka * v) *
                    (Real.exp ((s : ℝ) / 3 * (v ^ 2 - 1)) * Real.exp (-ka * v ^ 2)) := by ring
              _ = (3 : ℝ) ^ s * (2 * ka * v) *
                    (Real.exp (-(s : ℝ) / 3) * Real.exp (-A * v ^ 2)) := by rw [heq]
              _ = _ := by ring
    have hrhs_int :
        (∫⁻ v in Set.Ioi (1 : ℝ),
          ENNReal.ofReal ((3 : ℝ) ^ s * Real.exp (-(s : ℝ) / 3) *
            (2 * ka * v * Real.exp (-A * v ^ 2))) ∂volume) =
        ENNReal.ofReal ((ka / A) * (3 * Real.exp (-ka / (s : ℝ))) ^ s) := by
      have hderiv : ∀ v ∈ Set.Ici (1 : ℝ),
          HasDerivAt (fun w : ℝ => -((3 : ℝ) ^ s * Real.exp (-(s : ℝ) / 3) * (ka / A)) *
            Real.exp (-A * w ^ 2))
            ((3 : ℝ) ^ s * Real.exp (-(s : ℝ) / 3) * (2 * ka * v * Real.exp (-A * v ^ 2))) v := by
        intro v _
        have hp : HasDerivAt (fun w : ℝ => -A * w ^ 2) (-A * (2 * v)) v := by
          simpa using (hasDerivAt_pow 2 v).const_mul (-A)
        convert hp.exp.const_mul (-((3 : ℝ) ^ s * Real.exp (-(s : ℝ) / 3) * (ka / A))) using 1
        field_simp [hA_pos.ne']
      have htend : Filter.Tendsto (fun w : ℝ =>
          -((3 : ℝ) ^ s * Real.exp (-(s : ℝ) / 3) * (ka / A)) * Real.exp (-A * w ^ 2))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun w : ℝ => -A * w ^ 2) Filter.atTop Filter.atBot :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul
          (-((3 : ℝ) ^ s * Real.exp (-(s : ℝ) / 3) * (ka / A)))
      have hnonneg : ∀ v ∈ Set.Ioi (1 : ℝ),
          0 ≤ (3 : ℝ) ^ s * Real.exp (-(s : ℝ) / 3) * (2 * ka * v * Real.exp (-A * v ^ 2)) :=
        fun v hv => by have : 0 ≤ v := le_trans zero_le_one (le_of_lt hv); positivity
      have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
      rw [zero_sub, neg_mul, neg_neg, one_pow, mul_one] at hint
      have hlint := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hnonneg))
      rw [← hlint, hint]
      congr 1
      have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
      rw [mul_pow, ← Real.exp_nat_mul]
      have heq : Real.exp (-(s : ℝ) / 3) * Real.exp (-A) =
          Real.exp ((s : ℝ) * (-ka / (s : ℝ))) := by
        rw [← Real.exp_add]; congr 1; simp only [A]; field_simp [hs_ne]; ring
      calc (3 : ℝ) ^ s * Real.exp (-(s : ℝ) / 3) * (ka / A) * Real.exp (-A)
          = (ka / A) * ((3 : ℝ) ^ s * (Real.exp (-(s : ℝ) / 3) * Real.exp (-A))) := by ring
        _ = (ka / A) * ((3 : ℝ) ^ s * Real.exp ((s : ℝ) * (-ka / (s : ℝ)))) := by rw [heq]
    have hle_enn : ENNReal.ofReal
        (∑ n ∈ F, Real.exp (-2 * Real.pi * t * quadFormR Y (fun i => (n.1 i : ℝ)))) ≤
        ENNReal.ofReal ((ka / A) * (3 * Real.exp (-ka / (s : ℝ))) ^ s) := by
      rw [hsum_lint, ← hrhs_int]
      exact MeasureTheory.setLIntegral_mono' measurableSet_Ioi hptwise
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hsum : Summable (fun n : {n : Fin s → ℤ // n ≠ 0} =>
      Real.exp (-2 * Real.pi * t * quadFormR Y (fun i => (n.1 i : ℝ)))) :=
    (summable_thetaReal (hY.smul (by linarith : 0 < 2 * t)) 0).subtype _ |>.congr fun n => by
      apply congrArg Real.exp
      simp only [Pi.zero_apply, add_zero, quadFormR_smul_matrix]
      ring
  exact hsum.tsum_le_of_sum_le hfin

/-! ## Uniform all-`s` corollaries (`K₀ = 0.38, 0.77, 0.95` and `a = 1/2, 45/100`) -/

/-- Helper: monotonicity in `s` of `(c / (c - 1/3)) * (3 * exp(-c))^s` when `3 * exp(-c) ≤ 1`. -/
lemma blichfeldt_mono_s {c : ℝ} {s₀ s : ℕ} (hc_gt : (1 : ℝ) / 3 < c)
    (h3e : 3 * Real.exp (-c) ≤ 1) (hs : s₀ ≤ s) :
    (c / (c - 1 / 3)) * (3 * Real.exp (-c)) ^ s ≤
      (c / (c - 1 / 3)) * (3 * Real.exp (-c)) ^ s₀ :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) h3e hs)
    (div_nonneg (by linarith) (by linarith))

private lemma exp_neg_lt_of_gt {x y : ℝ} (hxy : y < x) : Real.exp (-x) < Real.exp (-y) :=
  Real.exp_lt_exp.mpr (by linarith)

/-- Uniform all-`s` (`s ≥ 2`) bound at `a = 767/1024`, `K₀ = 38/100` (beats `0.77` by >2x!). -/
theorem thetaTail_lt_one_third_all_s_ge2_a767_K038 {s : ℕ} (hs : 2 ≤ s)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) {t : ℝ}
    (ht : (38 / 100 : ℝ) * (s : ℝ) ≤ t)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → cConst ≤ quadFormR Y (fun i => (n i : ℝ))) :
    thetaTail Y t < 1 / 3 := by
  have hs_pos : 0 < s := by omega
  have hs_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hc_val : (1788 : ℝ) / 1000 < 2 * Real.pi * (38 / 100) * cConst := by
    unfold cConst; have := pi_gt_31415; nlinarith
  have hka_ge : 2 * Real.pi * (38 / 100) * cConst * (s : ℝ) ≤ 2 * Real.pi * t * cConst := by
    have hcpos : 0 < cConst := by unfold cConst; norm_num
    nlinarith [Real.pi_pos]
  set c := 2 * Real.pi * t * cConst / (s : ℝ)
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos (by norm_num) hs_r) ht
  have hc_gt : (1788 : ℝ) / 1000 < c := by
    rw [lt_div_iff₀ hs_r]
    have hmul := mul_lt_mul_of_pos_right hc_val hs_r
    linarith [hmul, hka_ge]
  have hbl := thetaTail_le_blichfeldt hs_pos hY ht_pos
    (by unfold cConst; norm_num) hmin (by
      have h1 : (1 : ℝ) / 3 < c := by linarith
      have h2 : (1 : ℝ) / 3 * (s : ℝ) < 2 * Real.pi * t * cConst := by
        rw [lt_div_iff₀ hs_r] at h1
        exact h1
      have h3 : (s : ℝ) / 3 < 2 * Real.pi * t * cConst := by linarith
      exact h3)
  have hka_div : 2 * Real.pi * t * cConst / (2 * Real.pi * t * cConst - (s : ℝ) / 3) =
      c / (c - 1 / 3) := by
    have hs_ne := hs_r.ne'
    simp only [c]; field_simp [hs_ne]
  have hneg : -(2 * Real.pi * t * cConst) / (s : ℝ) = -c := by simp only [c]; ring
  dsimp only at hbl
  rw [hka_div, hneg] at hbl
  -- Use c ≥ 1788/1000 and e^(1788/1000) > 5.977 (from degree-7 Taylor lower bound)
  have hexp_lb : (5977 : ℝ) / 1000 < Real.exp ((1788 : ℝ) / 1000) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1788 : ℝ) / 1000) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
    linarith
  have h3e_le : 3 * Real.exp (-c) < 3 * (1000 / 5977 : ℝ) := by
    have h1 : Real.exp (-c) < Real.exp (-(1788 : ℝ) / 1000) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-(1788 : ℝ) / 1000) < 1000 / 5977 := by
      rw [show -(1788 : ℝ) / 1000 = -((1788 : ℝ) / 1000) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa using hexp_lb
    linarith
  have hratio : c / (c - 1 / 3) < (1788 / 1000) / (1788 / 1000 - 1 / 3) := by
    have h1 : 0 < c - 1 / 3 := by linarith
    have h2 : 0 < (1788 : ℝ) / 1000 - 1 / 3 := by norm_num
    rw [div_lt_div_iff₀ h1 h2]; nlinarith
  have hpow : (3 * Real.exp (-c)) ^ s ≤ (3 * (1000 / 5977 : ℝ)) ^ 2 :=
    le_trans (pow_le_pow_of_le_one (by positivity) (by linarith) hs)
      (pow_le_pow_left₀ (by positivity) h3e_le.le 2)
  calc thetaTail Y t
      ≤ (c / (c - 1 / 3)) * (3 * Real.exp (-c)) ^ s := hbl
    _ ≤ ((1788 / 1000) / (1788 / 1000 - 1 / 3)) * (3 * (1000 / 5977 : ℝ)) ^ 2 :=
        mul_le_mul hratio.le hpow (by positivity) (by norm_num)
    _ < 1 / 3 := by norm_num

/-- Uniform all-`s` (`s ≥ 1`) bound at `a = 767/1024`, exact target `K₀ = 77/100`. -/
theorem thetaTail_lt_one_third_all_s_ge1_a767_K077 {s : ℕ} (hs : 1 ≤ s)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) {t : ℝ}
    (ht : (77 / 100 : ℝ) * (s : ℝ) ≤ t)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → cConst ≤ quadFormR Y (fun i => (n i : ℝ))) :
    thetaTail Y t < 1 / 3 := by
  have hs_pos : 0 < s := by omega
  have hs_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hc_val : (36 : ℝ) / 10 < 2 * Real.pi * (77 / 100) * cConst := by
    unfold cConst; have := pi_gt_31415; nlinarith
  have hka_ge : 2 * Real.pi * (77 / 100) * cConst * (s : ℝ) ≤ 2 * Real.pi * t * cConst := by
    have hcpos : 0 < cConst := by unfold cConst; norm_num
    nlinarith [Real.pi_pos]
  set c := 2 * Real.pi * t * cConst / (s : ℝ)
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos (by norm_num) hs_r) ht
  have hc_gt : (36 : ℝ) / 10 < c := by
    rw [lt_div_iff₀ hs_r]
    have hmul := mul_lt_mul_of_pos_right hc_val hs_r
    linarith [hmul, hka_ge]
  have hbl := thetaTail_le_blichfeldt hs_pos hY ht_pos
    (by unfold cConst; norm_num) hmin (by
      have h1 : (1 : ℝ) / 3 < c := by linarith
      have h2 : (1 : ℝ) / 3 * (s : ℝ) < 2 * Real.pi * t * cConst := by
        rw [lt_div_iff₀ hs_r] at h1
        exact h1
      have h3 : (s : ℝ) / 3 < 2 * Real.pi * t * cConst := by linarith
      exact h3)
  have hka_div : 2 * Real.pi * t * cConst / (2 * Real.pi * t * cConst - (s : ℝ) / 3) =
      c / (c - 1 / 3) := by simp only [c]; field_simp [hs_r.ne']
  have hneg : -(2 * Real.pi * t * cConst) / (s : ℝ) = -c := by simp only [c]; ring
  dsimp only at hbl
  rw [hka_div, hneg] at hbl
  have hexp_lb : (30 : ℝ) < Real.exp ((36 : ℝ) / 10) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (36 : ℝ) / 10) (by norm_num) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
    linarith
  have h3e_le : 3 * Real.exp (-c) < 3 / 30 := by
    have h1 : Real.exp (-c) < Real.exp (-(36 : ℝ) / 10) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-(36 : ℝ) / 10) < 1 / 30 := by
      rw [show -(36 : ℝ) / 10 = -((36 : ℝ) / 10) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa using hexp_lb
    linarith
  have hratio : c / (c - 1 / 3) < (36 / 10) / (36 / 10 - 1 / 3) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hpow : (3 * Real.exp (-c)) ^ s ≤ (3 / 30 : ℝ) ^ 1 :=
    le_trans (pow_le_pow_of_le_one (by positivity) (by linarith) hs)
      (pow_le_pow_left₀ (by positivity) h3e_le.le 1)
  calc thetaTail Y t
      ≤ (c / (c - 1 / 3)) * (3 * Real.exp (-c)) ^ s := hbl
    _ ≤ ((36 / 10) / (36 / 10 - 1 / 3)) * (3 / 30 : ℝ) ^ 1 :=
        mul_le_mul hratio.le hpow (by positivity) (by norm_num)
    _ < 1 / 3 := by norm_num

/-- Fallback corollary at `a = 767/1024`, `K₀ = 95/100` (all `s ≥ 1`). -/
theorem thetaTail_lt_one_third_all_s_ge1_a767_K095 {s : ℕ} (hs : 1 ≤ s)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) {t : ℝ}
    (ht : (95 / 100 : ℝ) * (s : ℝ) ≤ t)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → cConst ≤ quadFormR Y (fun i => (n i : ℝ))) :
    thetaTail Y t < 1 / 3 :=
  thetaTail_lt_one_third_all_s_ge1_a767_K077 hs hY
    (le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg s)) ht) hmin

/-- Uniform all-`s` (`s ≥ 2`) bound at `a = 1/2`, `K₀ = 56/100`. -/
theorem thetaTail_lt_one_third_all_s_ge2_aHalf_K056 {s : ℕ} (hs : 2 ≤ s)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) {t : ℝ}
    (ht : (56 / 100 : ℝ) * (s : ℝ) ≤ t)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → (1 / 2 : ℝ) ≤ quadFormR Y (fun i => (n i : ℝ))) :
    thetaTail Y t < 1 / 3 := by
  have hs_pos : 0 < s := by omega
  have hs_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hc_val : (1759 : ℝ) / 1000 < 2 * Real.pi * (56 / 100) * (1 / 2) := by
    have := pi_gt_31415; nlinarith
  set c := 2 * Real.pi * t * (1 / 2) / (s : ℝ)
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos (by norm_num) hs_r) ht
  have hc_gt : (1759 : ℝ) / 1000 < c := by
    rw [lt_div_iff₀ hs_r]; nlinarith [Real.pi_pos]
  have hbl := thetaTail_le_blichfeldt hs_pos hY ht_pos (by norm_num) hmin (by
    have h1 : (1 : ℝ) / 3 < c := by linarith
    have h2 : (1 : ℝ) / 3 * (s : ℝ) < 2 * Real.pi * t * (1 / 2) := by
      rw [lt_div_iff₀ hs_r] at h1
      exact h1
    have h3 : (s : ℝ) / 3 < 2 * Real.pi * t * (1 / 2) := by linarith
    exact h3)
  have hka_div : 2 * Real.pi * t * (1 / 2) / (2 * Real.pi * t * (1 / 2) - (s : ℝ) / 3) =
      c / (c - 1 / 3) := by simp only [c]; field_simp [hs_r.ne']
  have hneg : -(2 * Real.pi * t * (1 / 2)) / (s : ℝ) = -c := by simp only [c]; ring
  dsimp only at hbl
  rw [hka_div, hneg] at hbl
  have hexp_lb : (5806 : ℝ) / 1000 < Real.exp ((1759 : ℝ) / 1000) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1759 : ℝ) / 1000) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
    linarith
  have h3e_le : 3 * Real.exp (-c) < 3 * (1000 / 5806 : ℝ) := by
    have h1 : Real.exp (-c) < Real.exp (-(1759 : ℝ) / 1000) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-(1759 : ℝ) / 1000) < 1000 / 5806 := by
      rw [show -(1759 : ℝ) / 1000 = -((1759 : ℝ) / 1000) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa using hexp_lb
    linarith
  have hratio : c / (c - 1 / 3) < (1759 / 1000) / (1759 / 1000 - 1 / 3) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hpow : (3 * Real.exp (-c)) ^ s ≤ (3 * (1000 / 5806 : ℝ)) ^ 2 :=
    le_trans (pow_le_pow_of_le_one (by positivity) (by linarith) hs)
      (pow_le_pow_left₀ (by positivity) h3e_le.le 2)
  calc thetaTail Y t
      ≤ (c / (c - 1 / 3)) * (3 * Real.exp (-c)) ^ s := hbl
    _ ≤ ((1759 / 1000) / (1759 / 1000 - 1 / 3)) * (3 * (1000 / 5806 : ℝ)) ^ 2 :=
        mul_le_mul hratio.le hpow (by positivity) (by norm_num)
    _ < 1 / 3 := by norm_num

/-- Uniform all-`s` (`s ≥ 2`) bound at `a = 45/100`, `K₀ = 63/100`. -/
theorem thetaTail_lt_one_third_all_s_ge2_a45_K063 {s : ℕ} (hs : 2 ≤ s)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef) {t : ℝ}
    (ht : (63 / 100 : ℝ) * (s : ℝ) ≤ t)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → (45 / 100 : ℝ) ≤ quadFormR Y (fun i => (n i : ℝ))) :
    thetaTail Y t < 1 / 3 := by
  have hs_pos : 0 < s := by omega
  have hs_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hc_val : (1781 : ℝ) / 1000 < 2 * Real.pi * (63 / 100) * (45 / 100) := by
    have := pi_gt_31415; nlinarith
  set c := 2 * Real.pi * t * (45 / 100) / (s : ℝ)
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos (by norm_num) hs_r) ht
  have hc_gt : (1781 : ℝ) / 1000 < c := by
    rw [lt_div_iff₀ hs_r]; nlinarith [Real.pi_pos]
  have hbl := thetaTail_le_blichfeldt hs_pos hY ht_pos (by norm_num) hmin (by
    have h1 : (1 : ℝ) / 3 < c := by linarith
    have h2 : (1 : ℝ) / 3 * (s : ℝ) < 2 * Real.pi * t * (45 / 100) := by
      rw [lt_div_iff₀ hs_r] at h1
      exact h1
    have h3 : (s : ℝ) / 3 < 2 * Real.pi * t * (45 / 100) := by linarith
    exact h3)
  have hka_div : 2 * Real.pi * t * (45 / 100) / (2 * Real.pi * t * (45 / 100) - (s : ℝ) / 3) =
      c / (c - 1 / 3) := by simp only [c]; field_simp [hs_r.ne']
  have hneg : -(2 * Real.pi * t * (45 / 100)) / (s : ℝ) = -c := by simp only [c]; ring
  dsimp only at hbl
  rw [hka_div, hneg] at hbl
  have hexp_lb : (5935 : ℝ) / 1000 < Real.exp ((1781 : ℝ) / 1000) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1781 : ℝ) / 1000) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
    linarith
  have h3e_le : 3 * Real.exp (-c) < 3 * (1000 / 5935 : ℝ) := by
    have h1 : Real.exp (-c) < Real.exp (-(1781 : ℝ) / 1000) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-(1781 : ℝ) / 1000) < 1000 / 5935 := by
      rw [show -(1781 : ℝ) / 1000 = -((1781 : ℝ) / 1000) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa using hexp_lb
    linarith
  have hratio : c / (c - 1 / 3) < (1781 / 1000) / (1781 / 1000 - 1 / 3) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hpow : (3 * Real.exp (-c)) ^ s ≤ (3 * (1000 / 5935 : ℝ)) ^ 2 :=
    le_trans (pow_le_pow_of_le_one (by positivity) (by linarith) hs)
      (pow_le_pow_left₀ (by positivity) h3e_le.le 2)
  calc thetaTail Y t
      ≤ (c / (c - 1 / 3)) * (3 * Real.exp (-c)) ^ s := hbl
    _ ≤ ((1781 / 1000) / (1781 / 1000 - 1 / 3)) * (3 * (1000 / 5935 : ℝ)) ^ 2 :=
        mul_le_mul hratio.le hpow (by positivity) (by norm_num)
    _ < 1 / 3 := by norm_num

/-! ## Banaszczyk monotonicity in `s` and `j₀ = 5` (`t = 16`, `s ≤ 76`) bounds -/

/-- For fixed `C > 0`, `s ↦ (2 C / s · exp(1 - 2 C / s))^(s / 2)` is monotone
    increasing on `(0, 2 C)`. -/
lemma banaszczyk_eps_mono_s {C s₁ s₂ : ℝ} (hC : 0 < C)
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ < 2 * C) :
    (2 * (C / s₁) * Real.exp (1 - 2 * (C / s₁))) ^ (s₁ / 2) ≤
      (2 * (C / s₂) * Real.exp (1 - 2 * (C / s₂))) ^ (s₂ / 2) := by
  let g : ℝ → ℝ := fun s => (s / 2) * (Real.log (2 * C / s) + 1 - 2 * C / s)
  have hpos : ∀ s : ℝ, 0 < s → s < 2 * C → 0 < 2 * (C / s) * Real.exp (1 - 2 * (C / s)) := by
    intro s hs _; positivity
  have heq : ∀ s : ℝ, 0 < s → s < 2 * C →
      (2 * (C / s) * Real.exp (1 - 2 * (C / s))) ^ (s / 2) = Real.exp (g s) := by
    intro s hs hlt
    rw [Real.rpow_def_of_pos (hpos s hs hlt),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    congr 1
    have harg : 2 * (C / s) = 2 * C / s := by ring
    rw [harg]
    simp only [g]
    ring
  rw [heq s₁ hs₁ (lt_of_le_of_lt hs₁₂ hs₂), heq s₂ (lt_of_lt_of_le hs₁ hs₁₂) hs₂]
  refine Real.exp_le_exp.mpr ?_
  have hg_deriv : ∀ s : ℝ, 0 < s → s < 2 * C →
      HasDerivAt g (Real.log (2 * C / s) / 2) s := by
    intro s hs _
    have hd1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    have hd_q : HasDerivAt (fun x : ℝ => 2 * C / x) (-(2 * C) / s ^ 2) s := by
      have hi := (hasDerivAt_inv hs.ne').const_mul (2 * C)
      convert hi using 1
      · funext x; ring
      · ring
    have hd_log : HasDerivAt (fun x : ℝ => Real.log (2 * C / x)) (-(1 / s)) s := by
      have hl := hd_q.log (by positivity)
      convert hl using 1; field_simp [hs.ne', hC.ne']
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (2 * C / x) + 1 - 2 * C / x)
        (-(1 / s) - (-(2 * C) / s ^ 2)) s := (hd_log.add_const 1).sub hd_q
    have hmul := hd1.mul hd2
    have hdval : 1 / 2 * (Real.log (2 * C / s) + 1 - 2 * C / s) +
        s / 2 * (-(1 / s) - -(2 * C) / s ^ 2) = Real.log (2 * C / s) / 2 := by
      field_simp [hs.ne']
      ring
    rw [hdval] at hmul
    exact hmul
  have hg_mono : MonotoneOn g (Set.Ioc 0 (2 * C)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (2 * C)) ?_ ?_ ?_
    · intro s hs
      have hd : HasDerivAt g (Real.log (2 * C / s) / 2) s := by
        by_cases hlt : s < 2 * C
        · exact hg_deriv s hs.1 hlt
        · have heqs : s = 2 * C := le_antisymm hs.2 (not_lt.mp hlt)
          subst heqs
          have h2C_pos : 0 < 2 * C := by linarith
          have hd1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) (2 * C) := by
            simpa using (hasDerivAt_id (2 * C)).div_const 2
          have hd_q : HasDerivAt (fun x : ℝ => 2 * C / x) (-(2 * C) / (2 * C) ^ 2) (2 * C) := by
            have hi := (hasDerivAt_inv h2C_pos.ne').const_mul (2 * C)
            convert hi using 1
            · funext x; ring
            · ring
          have hd_log : HasDerivAt (fun x : ℝ => Real.log (2 * C / x)) (-(1 / (2 * C))) (2 * C) := by
            have hl := hd_q.log (by positivity)
            convert hl using 1; field_simp [h2C_pos.ne']
          have hd2 : HasDerivAt (fun x : ℝ => Real.log (2 * C / x) + 1 - 2 * C / x)
              (-(1 / (2 * C)) - (-(2 * C) / (2 * C) ^ 2)) (2 * C) :=
            (hd_log.add_const 1).sub hd_q
          have hmul := hd1.mul hd2
          have hdval : 1 / 2 * (Real.log (2 * C / (2 * C)) + 1 - 2 * C / (2 * C)) +
              (2 * C) / 2 * (-(1 / (2 * C)) - -(2 * C) / (2 * C) ^ 2) =
              Real.log (2 * C / (2 * C)) / 2 := by
            field_simp [h2C_pos.ne']
            ring
          rw [hdval] at hmul
          exact hmul
      exact hd.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioc] at hs
      exact (hg_deriv s hs.1 hs.2).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioc] at hs
      rw [(hg_deriv s hs.1 hs.2).deriv]
      apply div_nonneg _ (by norm_num)
      exact Real.log_nonneg ((one_le_div hs.1).mpr hs.2.le)
  exact hg_mono ⟨hs₁, (lt_of_le_of_lt hs₁₂ hs₂).le⟩ ⟨lt_of_lt_of_le hs₁ hs₁₂, hs₂.le⟩ hs₁₂

/-- Helper: if `θ ≤ eps * (1 + θ)` and `eps < 1/4`, then `θ < 1/3`. -/
lemma tau_lt_one_third_of_eps_lt_quarter {τ eps : ℝ}
    (h : τ ≤ eps * (1 + τ)) (heps : eps < 1 / 4) (hτ_nn : 0 ≤ τ) :
    τ < 1 / 3 := by
  nlinarith

private lemma mul_exp_one_sub_antitone {x x0 : ℝ} (h1 : 1 ≤ x0) (hx : x0 ≤ x) :
    x * Real.exp (1 - x) ≤ x0 * Real.exp (1 - x0) := by
  let h : ℝ → ℝ := fun u => u * Real.exp (1 - u)
  have hh_deriv : ∀ u : ℝ, HasDerivAt h ((1 - u) * Real.exp (1 - u)) u := by
    intro u
    have he : HasDerivAt (fun w : ℝ => Real.exp (1 - w)) (-Real.exp (1 - u)) u := by
      have hd : HasDerivAt (fun w : ℝ => 1 - w) (-1) u := by
        simpa [id_eq] using (hasDerivAt_id u).const_sub (1 : ℝ)
      have h2 := hd.exp
      convert h2 using 1
      ring
    have hmul := (hasDerivAt_id u).mul he
    simp only [id_eq] at hmul
    have hderiv_eq : 1 * Real.exp (1 - u) + u * -Real.exp (1 - u) =
        (1 - u) * Real.exp (1 - u) := by ring
    rw [hderiv_eq] at hmul
    exact hmul
  have hh_anti : AntitoneOn h (Set.Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun u _ => (hh_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hh_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Ici] at hu; rw [Set.mem_Ioi] at hu; rw [(hh_deriv u).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
  exact hh_anti (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr (le_trans h1 hx)) hx

private lemma pow_bounds_of_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 9606 / 10000) :
    a ^ 4 ≤ 425737 / 500000 ∧ a ^ 64 ≤ 76339 / 1000000 := by
  have h2 : a ^ 2 ≤ 922753 / 1000000 := by
    have h := pow_le_pow_left₀ ha0 ha 2
    have h2r : (9606 / 10000 : ℝ) ^ 2 ≤ 922753 / 1000000 := by norm_num
    exact le_trans h h2r
  have h4 : a ^ 4 ≤ 425737 / 500000 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a ^ 2) h2 2
    have hrew : (a ^ 2) ^ 2 = a ^ 4 := by ring
    rw [hrew] at h
    refine le_trans h ?_
    norm_num
  have h8 : a ^ 8 ≤ 45313 / 62500 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a ^ 4) h4 2
    have hrew : (a ^ 4) ^ 2 = a ^ 8 := by ring
    rw [hrew] at h
    refine le_trans h ?_
    norm_num
  have h16 : a ^ 16 ≤ 525637 / 1000000 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a ^ 8) h8 2
    have hrew : (a ^ 8) ^ 2 = a ^ 16 := by ring
    rw [hrew] at h
    refine le_trans h ?_
    norm_num
  have h32 : a ^ 32 ≤ 55259 / 200000 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a ^ 16) h16 2
    have hrew : (a ^ 16) ^ 2 = a ^ 32 := by ring
    rw [hrew] at h
    refine le_trans h ?_
    norm_num
  have h64 : a ^ 64 ≤ 76339 / 1000000 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a ^ 32) h32 2
    have hrew : (a ^ 32) ^ 2 = a ^ 64 := by ring
    rw [hrew] at h
    refine le_trans h ?_
    norm_num
  exact ⟨h4, h64⟩

/-- Certified `j₀ = 5` (`t = 16`) bound for `a = 767/1024`, ALL `1 ≤ s ≤ 76`: `τ(Y, 16) < 1/3`. -/
theorem thetaTail_j0_5_a767_lt_one_third {s : ℕ} (hs1 : 1 ≤ s) (hs76 : s ≤ 76)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → cConst ≤ quadFormR Y (fun i => (n i : ℝ))) :
    thetaTail Y 16 < 1 / 3 := by
  have hs_pos : 0 < s := by omega
  have hs_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hs_le : (s : ℝ) ≤ 76 := by exact_mod_cast hs76
  set C : ℝ := 2 * Real.pi * 16 * cConst
  have hC_lb : (7529 : ℝ) / 100 < C := by
    simp only [C, cConst]; have := pi_gt_31415; nlinarith
  have hC_pos : 0 < C := by linarith
  have hbeta : (1 : ℝ) / 2 < C / (s : ℝ) := by
    rw [lt_div_iff₀ hs_r]; linarith
  have hban := banaszczyk_tail_bound hs_pos hY (by norm_num : (0 : ℝ) < 16) hmin hbeta
  have hmono := banaszczyk_eps_mono_s hC_pos hs_r hs_le (by linarith)
  -- At s = 76, 2*(C/76) > 1.981, and x ↦ x*exp(1-x) is strictly decreasing for x > 1
  set x0 : ℝ := 1981 / 1000
  set x : ℝ := 2 * (C / 76)
  have hx_gt : x0 < x := by simp only [x, x0]; linarith
  have hdec : x * Real.exp (1 - x) ≤ x0 * Real.exp (1 - x0) :=
    mul_exp_one_sub_antitone (by simp [x0]; norm_num) hx_gt.le
  have hbase_lt : x0 * Real.exp (1 - x0) < 4 / 5 := by
    have hexp_lb : (266 : ℝ) / 100 < Real.exp ((981 : ℝ) / 1000) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (981 : ℝ) / 1000) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
      linarith
    have he : Real.exp (1 - x0) < 100 / 266 := by
      have : 1 - x0 = -((981 : ℝ) / 1000) := by simp [x0]; norm_num
      rw [this, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa using hexp_lb
    simp only [x0]
    nlinarith
  have heps_lt : (x * Real.exp (1 - x)) ^ ((76 : ℝ) / 2) < 1 / 4 := by
    rw [show (76 : ℝ) / 2 = ((38 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (x * Real.exp (1 - x)) ^ 38
        ≤ (x0 * Real.exp (1 - x0)) ^ 38 :=
          pow_le_pow_left₀ (by positivity) hdec 38
      _ ≤ (4 / 5 : ℝ) ^ 38 := pow_le_pow_left₀ (by positivity) hbase_lt.le 38
      _ < 1 / 4 := by norm_num
  have hτ_nn : 0 ≤ thetaTail Y 16 := tsum_nonneg fun _ => (Real.exp_pos _).le
  have heps_s_lt : (2 * (C / (s : ℝ)) * Real.exp (1 - 2 * (C / (s : ℝ)))) ^ ((s : ℝ) / 2) < 1 / 4 :=
    lt_of_le_of_lt hmono heps_lt
  exact tau_lt_one_third_of_eps_lt_quarter (le_trans hban (by rfl)) heps_s_lt hτ_nn

/-- Certified `j₀ = 5` (`t = 16`) bound for `a = 1/2`, ALL `1 ≤ s ≤ 76`: `τ(Y, 16) < 1/3`. -/
theorem thetaTail_j0_5_aHalf_lt_one_third {s : ℕ} (hs1 : 1 ≤ s) (hs76 : s ≤ 76)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → (1 / 2 : ℝ) ≤ quadFormR Y (fun i => (n i : ℝ))) :
    thetaTail Y 16 < 1 / 3 := by
  have hs_pos : 0 < s := by omega
  have hs_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hs_le : (s : ℝ) ≤ 76 := by exact_mod_cast hs76
  set C : ℝ := 2 * Real.pi * 16 * (1 / 2)
  have hC_lb : (50264 : ℝ) / 1000 < C := by
    simp only [C]; have := pi_gt_31415; nlinarith
  have hC_pos : 0 < C := by linarith
  have hbeta : (1 : ℝ) / 2 < C / (s : ℝ) := by rw [lt_div_iff₀ hs_r]; linarith
  have hban := banaszczyk_tail_bound hs_pos hY (by norm_num : (0 : ℝ) < 16) hmin hbeta
  have hmono := banaszczyk_eps_mono_s hC_pos hs_r hs_le (by linarith)
  set x0 : ℝ := 13227 / 10000
  set x : ℝ := 2 * (C / 76)
  have hx_gt : x0 < x := by simp only [x, x0]; linarith
  have hdec : x * Real.exp (1 - x) ≤ x0 * Real.exp (1 - x0) :=
    mul_exp_one_sub_antitone (by simp [x0]; norm_num) hx_gt.le
  have hbase_lt : x0 * Real.exp (1 - x0) < 96 / 100 := by
    have hexp_lb : (13808 : ℝ) / 10000 < Real.exp ((3227 : ℝ) / 10000) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (3227 : ℝ) / 10000) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
      linarith
    have he : Real.exp (1 - x0) < 10000 / 13808 := by
      have : 1 - x0 = -((3227 : ℝ) / 10000) := by simp [x0]; norm_num
      rw [this, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa using hexp_lb
    simp only [x0]
    nlinarith
  have heps_lt : (x * Real.exp (1 - x)) ^ ((76 : ℝ) / 2) < 1 / 4 := by
    rw [show (76 : ℝ) / 2 = ((38 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (x * Real.exp (1 - x)) ^ 38
        ≤ (x0 * Real.exp (1 - x0)) ^ 38 := pow_le_pow_left₀ (by positivity) hdec 38
      _ ≤ (96 / 100 : ℝ) ^ 38 := pow_le_pow_left₀ (by positivity) hbase_lt.le 38
      _ < 1 / 4 := by norm_num
  have hτ_nn : 0 ≤ thetaTail Y 16 := tsum_nonneg fun _ => (Real.exp_pos _).le
  exact tau_lt_one_third_of_eps_lt_quarter hban (lt_of_le_of_lt hmono heps_lt) hτ_nn

/-- Certified `j₀ = 5` (`t = 16`) bound for `a = 45/100`, ALL `1 ≤ s ≤ 69`: `τ(Y, 16) < 1/3`. -/
theorem thetaTail_j0_5_a45_s69_lt_one_third {s : ℕ} (hs1 : 1 ≤ s) (hs69 : s ≤ 69)
    {Y : Matrix (Fin s) (Fin s) ℝ} (hY : Y.PosDef)
    (hmin : ∀ n : Fin s → ℤ, n ≠ 0 → (45 / 100 : ℝ) ≤ quadFormR Y (fun i => (n i : ℝ))) :
    thetaTail Y 16 < 1 / 3 := by
  have hs_pos : 0 < s := by omega
  have hs_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hs_le : (s : ℝ) ≤ 69 := by exact_mod_cast hs69
  set C : ℝ := 2 * Real.pi * 16 * (45 / 100)
  have hC_lb : (45237 : ℝ) / 1000 < C := by
    simp only [C]; have := pi_gt_31415; nlinarith
  have hC_pos : 0 < C := by linarith
  have hbeta : (1 : ℝ) / 2 < C / (s : ℝ) := by rw [lt_div_iff₀ hs_r]; linarith
  have hban := banaszczyk_tail_bound hs_pos hY (by norm_num : (0 : ℝ) < 16) hmin hbeta
  have hmono := banaszczyk_eps_mono_s hC_pos hs_r hs_le (by linarith)
  set x0 : ℝ := 13112 / 10000
  set x : ℝ := 2 * (C / 69)
  have hx_gt : x0 < x := by simp only [x, x0]; linarith
  have hdec : x * Real.exp (1 - x) ≤ x0 * Real.exp (1 - x0) :=
    mul_exp_one_sub_antitone (by simp [x0]; norm_num) hx_gt.le
  have hbase_lt : x0 * Real.exp (1 - x0) < 9606 / 10000 := by
    have hexp_lb : (13650 : ℝ) / 10000 < Real.exp ((3112 : ℝ) / 10000) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (3112 : ℝ) / 10000) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
      linarith
    have he : Real.exp (1 - x0) < 10000 / 13650 := by
      have : 1 - x0 = -((3112 : ℝ) / 10000) := by simp [x0]; norm_num
      rw [this, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa using hexp_lb
    simp only [x0]
    nlinarith
  have heps_lt : (x * Real.exp (1 - x)) ^ ((69 : ℝ) / 2) < 1 / 4 := by
    have hx_pos : 0 < x * Real.exp (1 - x) := by positivity
    have hx_nn : 0 ≤ x * Real.exp (1 - x) := hx_pos.le
    have hle : x * Real.exp (1 - x) ≤ 9606 / 10000 := le_trans hdec hbase_lt.le
    have hsq : ((x * Real.exp (1 - x)) ^ ((69 : ℝ) / 2)) ^ 2 =
        (x * Real.exp (1 - x)) ^ (69 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_nn]
      norm_num
    have hpow_lt : (x * Real.exp (1 - x)) ^ (69 : ℝ) < (1 / 4 : ℝ) ^ 2 := by
      obtain ⟨h4, h64⟩ := pow_bounds_of_le hx_nn hle
      have h4r : (x * Real.exp (1 - x)) ^ (4 : ℝ) ≤ 425737 / 500000 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h4
      have h64r : (x * Real.exp (1 - x)) ^ (64 : ℝ) ≤ 76339 / 1000000 := by
        rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h64
      have hr69 : (x * Real.exp (1 - x)) ^ (69 : ℝ) =
          (x * Real.exp (1 - x)) ^ (64 : ℝ) * (x * Real.exp (1 - x)) ^ (4 : ℝ) *
            (x * Real.exp (1 - x)) := by
        rw [show (69 : ℝ) = 64 + 4 + 1 by norm_num, Real.rpow_add hx_pos,
          Real.rpow_add hx_pos, Real.rpow_one]
      rw [hr69]
      have hmul : (x * Real.exp (1 - x)) ^ (64 : ℝ) * (x * Real.exp (1 - x)) ^ (4 : ℝ) *
          (x * Real.exp (1 - x)) ≤
          (76339 / 1000000) * (425737 / 500000) * (9606 / 10000) := by
        have h1 : (x * Real.exp (1 - x)) ^ (64 : ℝ) * (x * Real.exp (1 - x)) ^ (4 : ℝ) ≤
            (76339 / 1000000) * (425737 / 500000) :=
          mul_le_mul h64r h4r (by positivity) (by norm_num)
        exact mul_le_mul h1 hle hx_nn (by positivity)
      calc (x * Real.exp (1 - x)) ^ (64 : ℝ) * (x * Real.exp (1 - x)) ^ (4 : ℝ) *
            (x * Real.exp (1 - x))
          ≤ (76339 / 1000000) * (425737 / 500000) * (9606 / 10000) := hmul
        _ < (1 / 4 : ℝ) ^ 2 := by norm_num
    have hsq_lt : ((x * Real.exp (1 - x)) ^ ((69 : ℝ) / 2)) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rwa [hsq]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt
  have hτ_nn : 0 ≤ thetaTail Y 16 := tsum_nonneg fun _ => (Real.exp_pos _).le
  exact tau_lt_one_third_of_eps_lt_quarter hban (lt_of_le_of_lt hmono heps_lt) hτ_nn

end ThetaHomotopyAnalyticLean4
