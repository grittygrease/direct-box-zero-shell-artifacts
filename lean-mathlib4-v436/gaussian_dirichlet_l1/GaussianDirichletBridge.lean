import Mathlib
import GaussianDirichletL1
import RestrictedTermLowerBound

noncomputable section

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

namespace GaussianDirichletBridge

open GaussianDirichletL1

/-! ## Concrete bridge lemmas between `GaussianDirichletL1` and `RestrictedTermLowerBound` -/

private lemma quadForm_diagonal {D : ℕ} (d v : Fin D → ℝ) :
    quadForm (Matrix.diagonal d) v = ∑ j : Fin D, d j * v j ^ 2 := by
  simp [quadForm, dotProduct, Matrix.mulVec, Matrix.diagonal]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma gaussianAtom_diagonal_zero {D : ℕ} (y c : Fin D → ℝ) (z : Fin D → ℤ) :
    gaussianAtom (Matrix.diagonal y) c (fun _ => 0) (fun r => (z r : ℝ)) =
      (Real.exp (-Real.pi * ∑ j : Fin D, y j * ((z j : ℝ) - c j) ^ 2) : ℂ) := by
  unfold gaussianAtom
  have hq : quadForm (Matrix.diagonal y) ((fun r => (z r : ℝ)) - c) =
      ∑ j : Fin D, y j * ((z j : ℝ) - c j) ^ 2 := by
    simpa [Pi.sub_apply] using quadForm_diagonal y ((fun r => (z r : ℝ)) - c)
  have hdot : dotProduct ((fun r => (z r : ℝ)) - c) (fun _ : Fin D => (0 : ℝ)) = 0 := by
    simp [dotProduct]
  rw [hq, hdot]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  rw [show -(Real.pi : ℂ) * ((∑ j : Fin D, y j * ((z j : ℝ) - c j) ^ 2 : ℝ) : ℂ) =
      ((((-Real.pi) * ∑ j : Fin D, y j * ((z j : ℝ) - c j) ^ 2 : ℝ)) : ℂ) by
    push_cast
    ring]
  exact (Complex.ofReal_exp
    (-Real.pi * ∑ j : Fin D, y j * ((z j : ℝ) - c j) ^ 2)).symm

private lemma gaussianSuperposition_diag_eq_point {N D : ℕ} (w : Fin N → ℂ)
    (y c ξ : Fin N → Fin D → ℝ) (z : Fin D → ℤ) :
    gaussianSuperposition w (fun k => Matrix.diagonal (y k)) c ξ z =
      complexDiagSuperposition w y c ξ z := by
  unfold gaussianSuperposition complexDiagSuperposition
  apply Finset.sum_congr rfl
  intro k _
  have hk : gaussianAtom (Matrix.diagonal (y k)) (c k) (ξ k) (fun r => (z r : ℝ)) =
      complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) := by
    unfold gaussianAtom complexDiagAtom
    have hq : quadForm (Matrix.diagonal (y k)) ((fun r => (z r : ℝ)) - c k) =
        ∑ j : Fin D, y k j * ((z j : ℝ) - c k j) ^ 2 := by
      simpa [Pi.sub_apply] using quadForm_diagonal (y k) ((fun r => (z r : ℝ)) - c k)
    have hdot : dotProduct ((fun r => (z r : ℝ)) - c k) (ξ k) =
        ∑ r : Fin D, ((z r : ℝ) - c k r) * ξ k r := by
      simp only [dotProduct, Pi.sub_apply]
    rw [hq, hdot]
  rw [hk]

private lemma gaussianSuperposition_diag_zero_eq {N D : ℕ} (wR : Fin N → ℝ)
    (y c : Fin N → Fin D → ℝ) (z : Fin D → ℤ) :
    gaussianSuperposition (fun k => (wR k : ℂ)) (fun k => Matrix.diagonal (y k))
        c (fun _ _ => 0) z =
      ((∑ k : Fin N, posDiagAtom (wR k) (y k) (c k) z : ℝ) : ℂ) := by
  unfold gaussianSuperposition posDiagAtom
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [gaussianAtom_diagonal_zero]
  rw [← Complex.ofReal_mul]

private lemma posDiag_error_norm_eq {N D B : ℕ} (wR : Fin N → ℝ)
    (y c : Fin N → Fin D → ℝ) (z : Fin D → ℤ) :
    ‖gaussianSuperposition (fun k => (wR k : ℂ)) (fun k => Matrix.diagonal (y k))
        c (fun _ _ => 0) z - boxIndicator B z‖ =
      |(∑ k : Fin N, posDiagAtom (wR k) (y k) (c k) z) - boxIndicatorReal B z| := by
  rw [gaussianSuperposition_diag_zero_eq wR y c z]
  have hbox : boxIndicator B z = (boxIndicatorReal B z : ℂ) := by
    unfold boxIndicator boxIndicatorReal
    by_cases h : ∀ j : Fin D, (0 : ℤ) ≤ z j ∧ z j < (B : ℤ)
    · simp [h]
    · simp [h]
  rw [hbox, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-! ## Bridge theorems -/

theorem bridge_bounded_amplitude_term_lower_bound {D N B : ℕ} {ε w_max : ℝ}
    {w : Fin N → ℂ} {Y : Fin N → Matrix (Fin D) (Fin D) ℝ} {c ξ : Fin N → Fin D → ℝ}
    (hY : ∀ k, (Y k).PosDef)
    (hErr : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤ ε)
    (hwmax : 0 < w_max) (hw : ∀ k, ‖w k‖ ≤ w_max) :
    ((dirichletL1 B) ^ D - ε) / w_max ≤ (N : ℝ) := by
  exact bounded_amplitude_term_lower_bound w hwmax
    (weight_sum_ge_dirichlet_pow_sub_eps hY hErr) hw

theorem bridge_bounded_amplitude_term_lower_bound_weighted_l1 {D N B : ℕ}
    (hD : 1 ≤ D) (hB : 1 ≤ B) {ε w_max : ℝ}
    {w : Fin N → ℂ} {Y : Fin N → Matrix (Fin D) (Fin D) ℝ} {c ξ : Fin N → Fin D → ℝ}
    (hY : ∀ k, (Y k).PosDef)
    (hErr : ∑' z : Fin D → ℤ,
      (1 + (Finset.univ.sup'
        (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty)
        (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 *
        ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤ ε)
    (hwmax : 0 < w_max) (hw : ∀ k, ‖w k‖ ≤ w_max) :
    ((dirichletL1 B) ^ D - ε) / w_max ≤ (N : ℝ) := by
  exact bounded_amplitude_term_lower_bound w hwmax
    (weight_sum_ge_dirichlet_pow_sub_eps_of_weighted_l1 hD hB hY hErr) hw

theorem bridge_bounded_amplitude_log_eulerMascheroni {D N B : ℕ} {ε w_max : ℝ}
    {w : Fin N → ℂ} {Y : Fin N → Matrix (Fin D) (Fin D) ℝ} {c ξ : Fin N → Fin D → ℝ}
    (hY : ∀ k, (Y k).PosDef) (hB : 2 ≤ B)
    (hErr : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤ ε)
    (hwmax : 0 < w_max) (hw : ∀ k, ‖w k‖ ≤ w_max) :
    (((4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant)) ^ D - ε) /
        w_max ≤ (N : ℝ) := by
  exact bounded_amplitude_term_lower_bound w hwmax
    (weight_sum_ge_log_eulerMascheroni_bound hY hB hErr) hw

theorem bridge_bounded_amplitude_log_half {D N B : ℕ} {ε w_max : ℝ}
    {w : Fin N → ℂ} {Y : Fin N → Matrix (Fin D) (Fin D) ℝ} {c ξ : Fin N → Fin D → ℝ}
    (hY : ∀ k, (Y k).PosDef) (hB : 2 ≤ B)
    (hErr : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition w Y c ξ z - boxIndicator B z‖ ≤ ε)
    (hwmax : 0 < w_max) (hw : ∀ k, ‖w k‖ ≤ w_max) :
    (((4 / Real.pi ^ 2) * (Real.log (B / 2 : ℕ) + 1 / 2)) ^ D - ε) / w_max ≤ (N : ℝ) := by
  exact bounded_amplitude_term_lower_bound w hwmax
    (weight_sum_ge_log_half_bound hY hB hErr) hw

theorem bridge_gaussianSuperposition_diag_eq {N D B : ℕ} (w : Fin N → ℂ)
    (y c ξ : Fin N → Fin D → ℝ) (z : Fin D → ℤ) :
    gaussianSuperposition w (fun k => Matrix.diagonal (y k)) c ξ z =
      complexDiagSuperposition w y c ξ z ∧
    boxIndicator B z = boxIndicatorC B z := by
  constructor
  · exact gaussianSuperposition_diag_eq_point w y c ξ z
  · unfold boxIndicator boxIndicatorC
    rfl

theorem bridge_bounded_total_weight_complex_term_lower_bound {D N B : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε W_max : ℝ} (hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max)
    (hy : ∀ k r, 0 < y k r) (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition w (fun k => Matrix.diagonal (y k)) c ξ z -
        boxIndicator B z‖ ≤ ε)
    (hpos : 0 ≤ (lpDirichletLower B p / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) :
    (((lpDirichletLower B p / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^
      (1 / (1 - p)) ≤ (N : ℝ) := by
  have hfun : (fun z : Fin D → ℤ =>
      ‖gaussianSuperposition w (fun k => Matrix.diagonal (y k)) c ξ z - boxIndicator B z‖) =
      (fun z : Fin D → ℤ =>
        ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖) := by
    funext z
    rw [(bridge_gaussianSuperposition_diag_eq (B := B) w y c ξ z).1,
      (bridge_gaussianSuperposition_diag_eq (B := B) w y c ξ z).2]
  rw [hfun] at hErr
  exact bounded_total_weight_complex_term_lower_bound hD hB hε hp0 hp1 hWmax hy hW hErr hpos

theorem bridge_bounded_total_weight_complex_term_lower_bound_weighted_l1 {D N B : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε W_max : ℝ} (hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max)
    (hy : ∀ k r, 0 < y k r) (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      (1 + (Finset.univ.sup'
        (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty)
        (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 *
        ‖gaussianSuperposition w (fun k => Matrix.diagonal (y k)) c ξ z -
          boxIndicator B z‖ ≤ ε)
    (hpos : 0 ≤ (lpDirichletLower B p / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) :
    (((lpDirichletLower B p / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^
      (1 / (1 - p)) ≤ (N : ℝ) := by
  have hfun : (fun z : Fin D → ℤ =>
      (1 + (Finset.univ.sup'
        (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty)
        (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 *
        ‖gaussianSuperposition w (fun k => Matrix.diagonal (y k)) c ξ z -
          boxIndicator B z‖) =
      (fun z : Fin D → ℤ =>
        (1 + (Finset.univ.sup'
          (⟨(⟨0, by omega⟩ : Fin D), Finset.mem_univ _⟩ : Finset.univ.Nonempty)
          (fun i => |(z i : ℝ)|)) / (B : ℝ)) ^ 4 *
          ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖) := by
    funext z
    rw [(bridge_gaussianSuperposition_diag_eq (B := B) w y c ξ z).1,
      (bridge_gaussianSuperposition_diag_eq (B := B) w y c ξ z).2]
  rw [hfun] at hErr
  exact bounded_total_weight_complex_term_lower_bound_weighted_l1
    hD hB hε hp0 hp1 hWmax hy hW hErr hpos

theorem bridge_bounded_total_weight_complex_log_eulerMascheroni {D N B : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε W_max : ℝ} (hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max)
    (hy : ∀ k r, 0 < y k r) (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition w (fun k => Matrix.diagonal (y k)) c ξ z -
        boxIndicator B z‖ ≤ ε)
    (hpos_log : 0 ≤
      ((lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
          (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)) / lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) :
    ((((lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
          (Real.log (B / 2 : ℕ) + Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)) / lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^
        (1 / (1 - p)) ≤ (N : ℝ) := by
  have hfun : (fun z : Fin D → ℤ =>
      ‖gaussianSuperposition w (fun k => Matrix.diagonal (y k)) c ξ z - boxIndicator B z‖) =
      (fun z : Fin D → ℤ =>
        ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖) := by
    funext z
    rw [(bridge_gaussianSuperposition_diag_eq (B := B) w y c ξ z).1,
      (bridge_gaussianSuperposition_diag_eq (B := B) w y c ξ z).2]
  rw [hfun] at hErr
  exact bounded_total_weight_complex_term_lower_bound_log_eulerMascheroni
    hD hB hε hp0 hp1 hWmax hy hW hErr hpos_log

theorem bridge_bounded_total_weight_complex_log_neg_one_eighth {D N B : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ}
    {p ε W_max : ℝ} (hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max)
    (hy : ∀ k r, 0 < y k r) (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition w (fun k => Matrix.diagonal (y k)) c ξ z -
        boxIndicator B z‖ ≤ ε)
    (hpos_log : 0 ≤
      ((lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
          (Real.log (B / 2 : ℕ) - (1 / 8 : ℝ))) / lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) :
    ((((lpMainLobeBound p + (2 * lpWallisArch p / Real.pi ^ p) *
          (Real.log (B / 2 : ℕ) - (1 / 8 : ℝ))) / lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^
        (1 / (1 - p)) ≤ (N : ℝ) := by
  have hfun : (fun z : Fin D → ℤ =>
      ‖gaussianSuperposition w (fun k => Matrix.diagonal (y k)) c ξ z - boxIndicator B z‖) =
      (fun z : Fin D → ℤ =>
        ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖) := by
    funext z
    rw [(bridge_gaussianSuperposition_diag_eq (B := B) w y c ξ z).1,
      (bridge_gaussianSuperposition_diag_eq (B := B) w y c ξ z).2]
  rw [hfun] at hErr
  exact bounded_total_weight_complex_term_lower_bound_log_neg_one_eighth
    hD hB hε hp0 hp1 hWmax hy hW hErr hpos_log

theorem bridge_positive_diagonal_term_lower_bound {D B r N : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) (hr : 12 ≤ r) (h2r : 2 * r < B)
    {ε θ : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 4)) (hθ : θ ∈ Set.Ioo 0 1)
    (hLcut : 4 ≤ (1 - θ) * Real.log (1 / ε))
    (wR : Fin N → ℝ) (y c : Fin N → Fin D → ℝ)
    (hw : ∀ k, 0 ≤ wR k) (hy : ∀ k j, 0 < y k j)
    (herror : ∑' z : Fin D → ℤ,
      ‖gaussianSuperposition (fun k => (wR k : ℂ)) (fun k => Matrix.diagonal (y k))
          c (fun _ _ => 0) z - boxIndicator B z‖ ≤ ε)
    (hS : 0 < S1 B r)
    (hU : 0 < U1 B r ((1 - θ) * Real.log (1 / ε))) :
    min ((1 - ε / (S1 B r) ^ D) / ε ^ θ)
        ((4 / 5) * ((S1 B r) ^ D - ε) /
          (U1 B r ((1 - θ) * Real.log (1 / ε))) ^ D) ≤ (N : ℝ) := by
  have herror' : ∑' z : Fin D → ℤ,
      |(∑ k : Fin N, posDiagAtom (wR k) (y k) (c k) z) -
        (if ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) then 1 else 0)| ≤ ε := by
    have hfun : (fun z : Fin D → ℤ =>
        ‖gaussianSuperposition (fun k => (wR k : ℂ)) (fun k => Matrix.diagonal (y k))
            c (fun _ _ => 0) z - boxIndicator B z‖) =
        (fun z : Fin D → ℤ =>
          |(∑ k : Fin N, posDiagAtom (wR k) (y k) (c k) z) -
            (if ∀ j : Fin D, 0 ≤ z j ∧ z j < (B : ℤ) then 1 else 0)|) := by
      funext z
      rw [posDiag_error_norm_eq wR y c z]
      rfl
    rwa [hfun] at herror
  exact positive_diagonal_gaussian_term_lower_bound hD hB hr h2r hε hθ hLcut
    wR y c hw hy herror' hS hU

end GaussianDirichletBridge

#print axioms GaussianDirichletBridge.bridge_bounded_amplitude_term_lower_bound
#print axioms GaussianDirichletBridge.bridge_bounded_amplitude_term_lower_bound_weighted_l1
#print axioms GaussianDirichletBridge.bridge_bounded_amplitude_log_eulerMascheroni
#print axioms GaussianDirichletBridge.bridge_bounded_amplitude_log_half
#print axioms GaussianDirichletBridge.bridge_gaussianSuperposition_diag_eq
#print axioms GaussianDirichletBridge.bridge_bounded_total_weight_complex_term_lower_bound
#print axioms GaussianDirichletBridge.bridge_bounded_total_weight_complex_term_lower_bound_weighted_l1
#print axioms GaussianDirichletBridge.bridge_bounded_total_weight_complex_log_eulerMascheroni
#print axioms GaussianDirichletBridge.bridge_bounded_total_weight_complex_log_neg_one_eighth
#print axioms GaussianDirichletBridge.bridge_positive_diagonal_term_lower_bound
