import SiegelLLLFull.StepBackwardError

/-!
# Cumulative `T`-Step Drift Induction, Working Precision, and Swap Termination

This module closes the cumulative fixed-point / floating-point Siegel-LLL error and
termination analysis:
1. **True cumulative `T`-step induction** (with `g_step^T`, never `T · g_step`), proved
   explicitly for both `T = 0` and `T ≥ 1`:
   `‖Ŷ_T - Y_T‖₂ ≤ (∑_{k=0}^{T-1} g_step^{T-1-k}) · eps_local + g_step^T · eps_0
                  ≤ (1/4) · d_* · (4/9)^{s-1} ≤ (1/4) · λ_min(Y_T)`
   (and the sharper `1 / f_s` variant), wired directly to the concrete rounded congruence
   steps of `StepBackwardError` and the `LDLᵀ` eigenvalue bounds of `LDLTMinEigenvalue`.
2. **Exact cumulative working precision `P_red_cum(s, m_y, M_y, T_max)`**:
   formalized via `sInf`, proven nonempty and sound for all `s ≥ 1, c_s > 0, α > 0`,
   evaluated at `s = 16, m_y = 107, M_y = 123, T_max = 5000`:
   - `1,160,022 ≤ P_red_cum_zero ≤ 1,165,025` (zero initial error),
   - `1,160,254 ≤ P_red_cum_init ≤ 1,165,258` (`eps_0 ≤ eps_local`),
   contrasted against `5000 · 233 = 1,165,000` and `5000 · 1,135 = 5,675,000` (and
   explicitly separating the `501`-bit single-step / re-exactified bound).
3. **Exact and rounded Siegel-LLL swap potential and finite termination**:
   - Explicit `LDLᵀ` update under an adjacent swap `(k, k + 1)`:
     `d'_k = d_{k+1} + L_{k+1,k}² d_k`, `d'_{k+1} = d_k d_{k+1} / d'_k`, others unchanged.
   - Potential function `Φ(d) = ∏_{m=1}^{s-1} ∏_{j<m} d_j`, satisfying
     `Φ(d') = (d'_k / d_k) Φ(d)`, bounded below by `λ_0^{s(s-1)/2}` from `λ_min(Y) ≥ λ_0`
     and equal to `∏_{m=1}^{s-1} det(Y_{[0..m)})` (hence `≥ 1` for integer Gram matrices).
   - Finite termination bound `N < K` whenever `θ^K Φ(0) < Φ_min` (and exact `Real.log` bound).
   - Exact Loewner sandwich `(1 - α) d_k ≤ d̂_k ≤ (1 + α) d_k` for `‖Ŷ - Y‖₂ ≤ α λ_min(Y)`,
     yielding the exact rounded swap ratio `d'_k / d_k ≤ δ̂ (1 + α) / (1 - α)`:
     - Explicit `2 × 2` counterexample at `α = 1/4, δ̂ = 3/4` showing `Φ(d') = (11/10) Φ(d) > Φ(d)`.
     - Guaranteed strict decrease instantiations: `(α = 1/4, δ̂ = 9/20, θ = 3/4)`,
       `(α = 1/8, δ̂ = 3/4, θ = 27/28)`, `(α = 1/31, δ̂ = 3/4, θ = 4/5)`, and
       `(α = 1/31, δ̂ = 4/5, θ = 64/75)` (whose non-swap implies exact `3/4`-Siegel reduction).
-/

namespace SiegelLLLFull

open scoped BigOperators Matrix

noncomputable section

/-! ## 1. Geometric Accumulation Sum and Cumulative `T`-Step Induction -/

/-- Cumulative geometric propagation sum `∑_{k=0}^{T-1} g^{T-1-k}`. -/
def geomSum (g : ℝ) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T, g ^ (T - 1 - k)

lemma geomSum_zero (g : ℝ) : geomSum g 0 = 0 := by
  simp [geomSum]

lemma geomSum_one (g : ℝ) : geomSum g 1 = 1 := by
  simp [geomSum]

lemma geomSum_succ (g : ℝ) (T : ℕ) : geomSum g (T + 1) = g * geomSum g T + 1 := by
  unfold geomSum
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hexp : T - k = (T - 1 - k) + 1 := by omega
  rw [hexp, pow_succ']

lemma geomSum_nonneg {g : ℝ} (hg : 0 ≤ g) (T : ℕ) : 0 ≤ geomSum g T :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hg _

lemma geomSum_mono_g {g₁ g₂ : ℝ} (h1 : 0 ≤ g₁) (h12 : g₁ ≤ g₂) (T : ℕ) :
    geomSum g₁ T ≤ geomSum g₂ T :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ h1 h12 _

lemma geomSum_mono_T {g : ℝ} (hg : 1 ≤ g) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    geomSum g T₁ ≤ geomSum g T₂ := by
  induction T₂ with
  | zero =>
      have : T₁ = 0 := by omega
      subst this
      exact le_rfl
  | succ m ih =>
      by_cases h : T₁ = m + 1
      · subst h; rfl
      · have hle := ih (by omega)
        rw [geomSum_succ]
        have hnn : 0 ≤ geomSum g m := geomSum_nonneg (by linarith) m
        nlinarith

lemma geomSum_eq_div {g : ℝ} (hg : 1 < g) (T : ℕ) :
    geomSum g T = (g ^ T - 1) / (g - 1) := by
  have hne : g - 1 ≠ 0 := by linarith
  induction T with
  | zero => simp [geomSum_zero]
  | succ m ih =>
      rw [geomSum_succ, ih, pow_succ]
      field_simp [hne]
      ring

lemma geomSum_ge_pow_pred {g : ℝ} (hg : 0 ≤ g) {T : ℕ} (hT : 1 ≤ T) :
    g ^ (T - 1) ≤ geomSum g T := by
  have hmem : 0 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f := fun k => g ^ (T - 1 - k))
    (fun k _ => pow_nonneg hg _) hmem
  simpa [geomSum] using h

lemma geomSum_le_two_mul_pow_pred {g : ℝ} (hg : 2 ≤ g) {T : ℕ} (hT : 1 ≤ T) :
    geomSum g T ≤ 2 * g ^ (T - 1) := by
  rw [geomSum_eq_div (by linarith) T, div_le_iff₀ (by linarith)]
  have hpow : g ^ T = g * g ^ (T - 1) := by
    conv_lhs => rw [show T = (T - 1) + 1 by omega, pow_succ']
  have hnn : 0 ≤ g ^ (T - 1) := pow_nonneg (by linarith) _
  nlinarith

lemma geomSum_lt_pow {g : ℝ} (hg : 2 ≤ g) (T : ℕ) :
    geomSum g T < g ^ T := by
  rw [geomSum_eq_div (by linarith) T, div_lt_iff₀ (by linarith)]
  have hpos : 0 < g ^ T := pow_pos (by linarith) T
  nlinarith

/-- **True cumulative `T`-step error induction** (valid for `T = 0` and all `T ≥ 1`):
    from `err 0 ≤ eps_0` and `∀ t < T, err (t + 1) ≤ g · err t + eps_local` (`0 ≤ g`),
    `err T ≤ (∑_{k=0}^{T-1} g^{T-1-k}) · eps_local + g^T · eps_0`. -/
theorem cumulative_err_recurrence {g eps_local eps_0 : ℝ} (hg : 0 ≤ g)
    (err : ℕ → ℝ) (T : ℕ)
    (h0 : err 0 ≤ eps_0)
    (hrec : ∀ t : ℕ, t < T → err (t + 1) ≤ g * err t + eps_local) :
    err T ≤ geomSum g T * eps_local + g ^ T * eps_0 := by
  induction T with
  | zero => simpa [geomSum_zero] using h0
  | succ m ih =>
      have hih := ih (fun t ht => hrec t (by omega))
      have hstep := hrec m (by omega)
      have hmul := mul_le_mul_of_nonneg_left hih hg
      rw [geomSum_succ, pow_succ']
      linarith

/-- Explicit `T = 0` base case of the cumulative drift bound: zero rounding steps leave
    only the input error `‖Ŷ_0 - Y_0‖₂`. -/
theorem cumulative_siegel_lll_drift_zero {s : ℕ} (hs : 1 ≤ s)
    (Yhat Yexact L : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℝ) {dStar α : ℝ}
    (hLDLT : IsLDLT Yexact L d) (hSR : IsSizeReducedLower L)
    (hdStar : 0 ≤ dStar) (hd : ∀ i : Fin s, dStar ≤ d i) (hα : 0 ≤ α)
    (hinit : opNorm2 (Yhat - Yexact) ≤ α * dStar * (4 / 9 : ℝ) ^ (s - 1)) :
    opNorm2 (Yhat - Yexact) ≤
      geomSum 1 0 * 0 + (1 : ℝ) ^ 0 * opNorm2 (Yhat - Yexact) ∧
    opNorm2 (Yhat - Yexact) ≤ α * dStar * (4 / 9 : ℝ) ^ (s - 1) ∧
    opNorm2 (Yhat - Yexact) ≤ α * (dStar / fBound s) ∧
    (∀ v : Fin s → ℝ, opNorm2 (Yhat - Yexact) * normSq v ≤ α * quadForm Yexact v) := by
  have hf : α * dStar * (4 / 9 : ℝ) ^ (s - 1) ≤ α * (dStar / fBound s) := by
    have hinv : (4 / 9 : ℝ) ^ (s - 1) ≤ 1 / fBound s := by
      rw [le_div_iff₀ (fBound_pos hs)]
      calc (4 / 9 : ℝ) ^ (s - 1) * fBound s
          ≤ (4 / 9 : ℝ) ^ (s - 1) * (9 / 4 : ℝ) ^ (s - 1) :=
            mul_le_mul_of_nonneg_left (fBound_le_nine_fourths_pow hs) (by positivity)
        _ = ((4 / 9 : ℝ) * (9 / 4 : ℝ)) ^ (s - 1) := (mul_pow _ _ _).symm
        _ = 1 := by norm_num
    calc α * dStar * (4 / 9 : ℝ) ^ (s - 1)
        = (α * dStar) * (4 / 9 : ℝ) ^ (s - 1) := by ring
      _ ≤ (α * dStar) * (1 / fBound s) := mul_le_mul_of_nonneg_left hinv (mul_nonneg hα hdStar)
      _ = α * (dStar / fBound s) := by ring
  refine ⟨by simp [geomSum_zero], hinit, hinit.trans hf, fun v => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (hinit.trans hf) (normSq_nonneg v)
  have h2 := mul_le_mul_of_nonneg_left (ldlt_lambda_min_ge_fBound hs hLDLT hSR hdStar hd v) hα
  linarith

/-- One concrete elementary Siegel-LLL step: either a rounded size-reduction
    `U = I - q E_{ij}` (`i ≠ j`, `|q| ≤ Q_s`) with entrywise error `≤ 2^{M_y + 2} η₃(u)`,
    or an exact adjacent swap `S_k` (zero rounding error). -/
inductive ElemSiegelStep (s M_y m_y : ℕ) (u : ℝ) :
    Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ →
    Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ → Prop
  | sizeRed {i j : Fin s} (hij : i ≠ j) {q : ℝ} (hq : |q| ≤ (Qs s M_y m_y : ℝ))
      (roundOp : Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ)
      (hround : entrywiseRoundErr ((2 : ℝ) ^ (M_y + 2) * eta 3 u) roundOp)
      (Yhat Yexact : Matrix (Fin s) (Fin s) ℝ) :
      ElemSiegelStep s M_y m_y u Yhat Yexact
        (roundOp ((elemTrans s i j q)ᵀ * Yhat * elemTrans s i j q))
        ((elemTrans s i j q)ᵀ * Yexact * elemTrans s i j q)
  | swap {k : Fin s} (hk : k.val + 1 < s) (Yhat Yexact : Matrix (Fin s) (Fin s) ℝ) :
      ElemSiegelStep s M_y m_y u Yhat Yexact
        ((swapMat s k hk)ᵀ * Yhat * swapMat s k hk)
        ((swapMat s k hk)ᵀ * Yexact * swapMat s k hk)

lemma elemSiegelStep_drift {s M_y m_y : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {Yhat Yexact Yhat' Yexact' : Matrix (Fin s) (Fin s) ℝ}
    (hstep : ElemSiegelStep s M_y m_y u Yhat Yexact Yhat' Yexact') :
    opNorm2 (Yhat' - Yexact') ≤
      gStepExact s M_y m_y * opNorm2 (Yhat - Yexact) +
        (s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 u) := by
  cases hstep with
  | sizeRed hij hq roundOp hround Yhat Yexact =>
      exact rounded_size_reduction_step_drift hij hu hq Yhat Yexact roundOp hround
  | swap =>
      rename_i k hk
      rw [rounded_swap_step_drift k hk Yhat Yexact]
      have hg1 : 1 ≤ gStepExact s M_y m_y := gAmp_ge_one _
      have hloc : 0 ≤ (s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 u) :=
        mul_nonneg (Nat.cast_nonneg s) (mul_nonneg (by positivity) (eta_nonneg hu))
      nlinarith [opNorm2_nonneg (Yhat - Yexact)]

/-- **Master cumulative `T`-step Siegel-LLL backward-error theorem** (zero abstract
    `hrec`, zero abstract `hlam`, valid for both `T = 0` and `T ≥ 1`):
    from a concrete chain of `T` rounded size-reduction and exact swap steps, an `LDLᵀ`
    factorization of `Y_exact T` with `d_i ≥ d_* ≥ 0` and `|L_{ij}| ≤ 1/2`, and the
    cumulative precision budget (against `c_s = 1 / f_s`), we prove:
    1. `‖Ŷ_T - Y_T‖₂ ≤ geomSum(g_step, T) · eps_local + g_step^T · ‖Ŷ_0 - Y_0‖₂`,
    2. `‖Ŷ_T - Y_T‖₂ ≤ (1/4) · d_* / f_s`,
    3. `∀ v, ‖Ŷ_T - Y_T‖₂ · ‖v‖₂² ≤ (1/4) · vᵀ Y_T v`. -/
theorem cumulative_siegel_lll_drift {s M_y m_y T : ℕ} (hs : 1 ≤ s) {u dStar : ℝ}
    (hu : 0 ≤ u) (hdStar : 0 ≤ dStar)
    (Yhat Yexact : ℕ → Matrix (Fin s) (Fin s) ℝ)
    (hsteps : ∀ t : ℕ, t < T →
      ElemSiegelStep s M_y m_y u (Yhat t) (Yexact t) (Yhat (t + 1)) (Yexact (t + 1)))
    (L : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℝ)
    (hLDLT : IsLDLT (Yexact T) L d) (hSR : IsSizeReducedLower L)
    (hd : ∀ i : Fin s, dStar ≤ d i)
    (hbudget :
      geomSum (gStepExact s M_y m_y) T * ((s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 u)) +
        (gStepExact s M_y m_y) ^ T * opNorm2 (Yhat 0 - Yexact 0) ≤
        (1 / 4 : ℝ) * (dStar / fBound s)) :
    let g := gStepExact s M_y m_y
    let eps_local := (s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 u)
    opNorm2 (Yhat T - Yexact T) ≤ geomSum g T * eps_local + g ^ T * opNorm2 (Yhat 0 - Yexact 0) ∧
    opNorm2 (Yhat T - Yexact T) ≤ (1 / 4 : ℝ) * (dStar / fBound s) ∧
    (∀ v : Fin s → ℝ, opNorm2 (Yhat T - Yexact T) * normSq v ≤ (1 / 4 : ℝ) * quadForm (Yexact T) v) := by
  have hcum := cumulative_err_recurrence
    (g := gStepExact s M_y m_y)
    (eps_local := (s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 u))
    (eps_0 := opNorm2 (Yhat 0 - Yexact 0))
    (gAmp_nonneg _)
    (fun t => opNorm2 (Yhat t - Yexact t))
    T le_rfl (fun t ht => elemSiegelStep_drift hu (hsteps t ht))
  have hle : opNorm2 (Yhat T - Yexact T) ≤ (1 / 4 : ℝ) * (dStar / fBound s) :=
    hcum.trans hbudget
  refine ⟨hcum, hle, fun v => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hle (normSq_nonneg v)
  have h2 := mul_le_mul_of_nonneg_left (ldlt_lambda_min_ge_fBound hs hLDLT hSR hdStar hd v)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith

/-- Classic `(4/9)^{s-1}` corollary of `cumulative_siegel_lll_drift`: if the cumulative
    budget is bounded by `(1/4) · d_* · (4/9)^{s-1}`, then
    `‖Ŷ_T - Y_T‖₂ ≤ (1/4) · d_* · (4/9)^{s-1} ≤ (1/4) · d_* / f_s ≤ (1/4) · λ_min(Y_T)`. -/
theorem cumulative_siegel_lll_drift_four_ninths {s M_y m_y T : ℕ} (hs : 1 ≤ s) {u dStar : ℝ}
    (hu : 0 ≤ u) (hdStar : 0 ≤ dStar)
    (Yhat Yexact : ℕ → Matrix (Fin s) (Fin s) ℝ)
    (hsteps : ∀ t : ℕ, t < T →
      ElemSiegelStep s M_y m_y u (Yhat t) (Yexact t) (Yhat (t + 1)) (Yexact (t + 1)))
    (L : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℝ)
    (hLDLT : IsLDLT (Yexact T) L d) (hSR : IsSizeReducedLower L)
    (hd : ∀ i : Fin s, dStar ≤ d i)
    (hbudget :
      geomSum (gStepExact s M_y m_y) T * ((s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 u)) +
        (gStepExact s M_y m_y) ^ T * opNorm2 (Yhat 0 - Yexact 0) ≤
        (1 / 4 : ℝ) * dStar * (4 / 9 : ℝ) ^ (s - 1)) :
    let g := gStepExact s M_y m_y
    let eps_local := (s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 u)
    opNorm2 (Yhat T - Yexact T) ≤ geomSum g T * eps_local + g ^ T * opNorm2 (Yhat 0 - Yexact 0) ∧
    opNorm2 (Yhat T - Yexact T) ≤ (1 / 4 : ℝ) * dStar * (4 / 9 : ℝ) ^ (s - 1) ∧
    (1 / 4 : ℝ) * dStar * (4 / 9 : ℝ) ^ (s - 1) ≤ (1 / 4 : ℝ) * (dStar / fBound s) ∧
    (∀ v : Fin s → ℝ, opNorm2 (Yhat T - Yexact T) * normSq v ≤ (1 / 4 : ℝ) * quadForm (Yexact T) v) := by
  have hchain : (1 / 4 : ℝ) * dStar * (4 / 9 : ℝ) ^ (s - 1) ≤ (1 / 4 : ℝ) * (dStar / fBound s) := by
    have hinv : (4 / 9 : ℝ) ^ (s - 1) ≤ 1 / fBound s := by
      rw [le_div_iff₀ (fBound_pos hs)]
      calc (4 / 9 : ℝ) ^ (s - 1) * fBound s
          ≤ (4 / 9 : ℝ) ^ (s - 1) * (9 / 4 : ℝ) ^ (s - 1) :=
            mul_le_mul_of_nonneg_left (fBound_le_nine_fourths_pow hs) (by positivity)
        _ = ((4 / 9 : ℝ) * (9 / 4 : ℝ)) ^ (s - 1) := (mul_pow _ _ _).symm
        _ = 1 := by norm_num
    calc (1 / 4 : ℝ) * dStar * (4 / 9 : ℝ) ^ (s - 1)
        = ((1 / 4 : ℝ) * dStar) * (4 / 9 : ℝ) ^ (s - 1) := by ring
      _ ≤ ((1 / 4 : ℝ) * dStar) * (1 / fBound s) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (1 / 4 : ℝ) * (dStar / fBound s) := by ring
  have hmain := cumulative_siegel_lll_drift hs hu hdStar Yhat Yexact hsteps L d hLDLT hSR hd
    (hbudget.trans hchain)
  have hcum_le := hmain.1.trans hbudget
  exact ⟨hmain.1, hcum_le, hchain, hmain.2.2⟩

/-! ## 2. Exact Cumulative Working Precision `P_red_cum` -/

/-- Precision sufficiency predicate for cumulative `T_max` steps with exact input (`eps_0 = 0`). -/
def precCumZeroInitOk (s m_y M_y T_max : ℕ) (c_s α : ℝ) (P : ℕ) : Prop :=
  geomSum (gStepExact s M_y m_y) T_max *
      ((s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 ((2 : ℝ) ^ (-(P : ℤ))))) ≤
    α * (2 : ℝ) ^ (-(m_y : ℤ)) * c_s

/-- Precision sufficiency predicate for cumulative `T_max` steps with `eps_0 ≤ eps_local`. -/
def precCumWithInitOk (s m_y M_y T_max : ℕ) (c_s α : ℝ) (P : ℕ) : Prop :=
  (geomSum (gStepExact s M_y m_y) T_max + (gStepExact s M_y m_y) ^ T_max) *
      ((s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 ((2 : ℝ) ^ (-(P : ℤ))))) ≤
    α * (2 : ℝ) ^ (-(m_y : ℤ)) * c_s

/-- Minimal cumulative working precision `P_red_cum` (zero initial error). -/
def P_red_cum_zero (s m_y M_y T_max : ℕ) (c_s α : ℝ) : ℕ :=
  sInf { P : ℕ | 3 ≤ P ∧ precCumZeroInitOk s m_y M_y T_max c_s α P }

/-- Minimal cumulative working precision `P_red_cum` (including `eps_0 ≤ eps_local`). -/
def P_red_cum_init (s m_y M_y T_max : ℕ) (c_s α : ℝ) : ℕ :=
  sInf { P : ℕ | 3 ≤ P ∧ precCumWithInitOk s m_y M_y T_max c_s α P }

private lemma exists_pow_ge_real {x : ℝ} (_hx : 0 ≤ x) : ∃ n : ℕ, x ≤ (2 : ℝ) ^ n := by
  obtain ⟨k, hk⟩ := exists_nat_ge x
  refine ⟨k, hk.trans ?_⟩
  exact_mod_cast (Nat.lt_two_pow_self (n := k)).le

/-- Satisfiability of `precCumWithInitOk` for every `c_s > 0`, `α > 0`. -/
theorem precCumWithInitOk_exists (s m_y M_y T_max : ℕ) {c_s α : ℝ}
    (hc : 0 < c_s) (hα : 0 < α) :
    ∃ P : ℕ, 3 ≤ P ∧ precCumWithInitOk s m_y M_y T_max c_s α P := by
  have hg_nn : 0 ≤ gStepExact s M_y m_y := gAmp_nonneg (Qs s M_y m_y : ℝ)
  have hsum_nn : 0 ≤ geomSum (gStepExact s M_y m_y) T_max + (gStepExact s M_y m_y) ^ T_max :=
    add_nonneg (geomSum_nonneg hg_nn T_max) (pow_nonneg hg_nn T_max)
  have hCnn : 0 ≤ (geomSum (gStepExact s M_y m_y) T_max + (gStepExact s M_y m_y) ^ T_max) *
      (s : ℝ) * (2 : ℝ) ^ (M_y + 2) * 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg hsum_nn (Nat.cast_nonneg s)) (by positivity)) (by norm_num)
  set C : ℝ :=
    (geomSum (gStepExact s M_y m_y) T_max + (gStepExact s M_y m_y) ^ T_max) *
      (s : ℝ) * (2 : ℝ) ^ (M_y + 2) * 4
  set R : ℝ := α * (2 : ℝ) ^ (-(m_y : ℤ)) * c_s
  have hRpos : 0 < R := by dsimp [R]; positivity
  obtain ⟨n, hn⟩ := exists_pow_ge_real (div_nonneg hCnn hRpos.le)
  refine ⟨max 3 n, le_max_left 3 n, ?_⟩
  unfold precCumWithInitOk
  have hP3 : 3 ≤ max 3 n := le_max_left 3 n
  have heta := eta_3_pow_neg_le (P := max 3 n) (by omega)
  have hpow_le : (2 : ℝ) ^ (-((max 3 n : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hCR : C * (2 : ℝ) ^ (-(n : ℤ)) ≤ R := by
    rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hRpos).mp hn
    linarith
  calc (geomSum (gStepExact s M_y m_y) T_max + (gStepExact s M_y m_y) ^ T_max) *
        ((s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 ((2 : ℝ) ^ (-((max 3 n : ℕ) : ℤ)))))
      ≤ (geomSum (gStepExact s M_y m_y) T_max + (gStepExact s M_y m_y) ^ T_max) *
        ((s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * (4 * (2 : ℝ) ^ (-((max 3 n : ℕ) : ℤ))))) := by
        gcongr
    _ = C * (2 : ℝ) ^ (-((max 3 n : ℕ) : ℤ)) := by dsimp [C]; ring
    _ ≤ C * (2 : ℝ) ^ (-(n : ℤ)) := mul_le_mul_of_nonneg_left hpow_le hCnn
    _ ≤ R := hCR

theorem P_red_cum_init_spec (s m_y M_y T_max : ℕ) {c_s α : ℝ} (hc : 0 < c_s) (hα : 0 < α) :
    3 ≤ P_red_cum_init s m_y M_y T_max c_s α ∧
    precCumWithInitOk s m_y M_y T_max c_s α (P_red_cum_init s m_y M_y T_max c_s α) :=
  Nat.sInf_mem (s := { P : ℕ | 3 ≤ P ∧ precCumWithInitOk s m_y M_y T_max c_s α P })
    (precCumWithInitOk_exists s m_y M_y T_max hc hα)

theorem P_red_cum_zero_spec (s m_y M_y T_max : ℕ) {c_s α : ℝ} (hc : 0 < c_s) (hα : 0 < α) :
    3 ≤ P_red_cum_zero s m_y M_y T_max c_s α ∧
    precCumZeroInitOk s m_y M_y T_max c_s α (P_red_cum_zero s m_y M_y T_max c_s α) := by
  have hne : ({ P : ℕ | 3 ≤ P ∧ precCumZeroInitOk s m_y M_y T_max c_s α P }).Nonempty := by
    obtain ⟨P, hP3, hok⟩ := precCumWithInitOk_exists s m_y M_y T_max hc hα
    refine ⟨P, hP3, ?_⟩
    unfold precCumZeroInitOk
    have hg := gAmp_nonneg (Qs s M_y m_y : ℝ)
    have hle : geomSum (gStepExact s M_y m_y) T_max ≤
        geomSum (gStepExact s M_y m_y) T_max + (gStepExact s M_y m_y) ^ T_max :=
      le_add_of_nonneg_right (pow_nonneg hg T_max)
    have hloc : 0 ≤ (s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 ((2 : ℝ) ^ (-(P : ℤ)))) :=
      mul_nonneg (Nat.cast_nonneg s) (mul_nonneg (by positivity) (eta_nonneg (by positivity)))
    exact (mul_le_mul_of_nonneg_right hle hloc).trans hok
  exact Nat.sInf_mem hne

private lemma two_zpow_mul_eq (a b : ℤ) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) :=
  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm

private lemma two_pow_le_two_zpow (n : ℕ) : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℤ) :=
  (zpow_natCast (2 : ℝ) n).symm

/-- **Concrete cumulative precision upper bound (`eps_0 ≤ eps_local`) at
    `s = 16, m_y = 107, M_y = 123, T_max = 5000`**:
    `P_red_cum_init 16 107 123 5000 (1 / f_16) (1 / 4) ≤ 1,165,258`. -/
theorem P_red_cum_init_16_le :
    P_red_cum_init 16 107 123 5000 (1 / fBound 16) (1 / 4) ≤ 1165258 := by
  refine Nat.sInf_le ⟨by decide, ?_⟩
  unfold precCumWithInitOk
  have hg := gStepExact_16_123_107_bracket
  have h2_232_ge : (2 : ℝ) ≤ (2 : ℝ) ^ 232 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 1 ≤ 232)
    rwa [pow_one] at h
  have hg2 : 2 ≤ gStepExact 16 123 107 := h2_232_ge.trans hg.1
  have hsum_le : geomSum (gStepExact 16 123 107) 5000 + (gStepExact 16 123 107) ^ 5000 ≤
      2 * (2 : ℝ) ^ ((233 * 5000 : ℕ) : ℤ) := by
    have hg_nn : 0 ≤ gStepExact 16 123 107 := by linarith
    have h1 : geomSum (gStepExact 16 123 107) 5000 ≤ (gStepExact 16 123 107) ^ 5000 := by
      have ha : geomSum (gStepExact 16 123 107) 5000 ≤ 2 * (gStepExact 16 123 107) ^ 4999 :=
        geomSum_le_two_mul_pow_pred hg2 (Nat.succ_pos 4999)
      have hsucc : (gStepExact 16 123 107) ^ 5000 =
          gStepExact 16 123 107 * (gStepExact 16 123 107) ^ 4999 :=
        pow_succ' (gStepExact 16 123 107) 4999
      have hb : 2 * (gStepExact 16 123 107) ^ 4999 ≤ (gStepExact 16 123 107) ^ 5000 := by
        rw [hsucc]
        exact mul_le_mul_of_nonneg_right hg2 (pow_nonneg hg_nn 4999)
      exact ha.trans hb
    have h2 : (gStepExact 16 123 107) ^ 5000 ≤ ((2 : ℝ) ^ 233) ^ 5000 :=
      pow_le_pow_left₀ hg_nn hg.2 5000
    have h3 : ((2 : ℝ) ^ 233) ^ 5000 = (2 : ℝ) ^ ((233 * 5000 : ℕ) : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) 233, ← zpow_natCast _ 5000, ← zpow_mul (2 : ℝ), Nat.cast_mul]
    calc geomSum (gStepExact 16 123 107) 5000 + (gStepExact 16 123 107) ^ 5000
        ≤ (gStepExact 16 123 107) ^ 5000 + (gStepExact 16 123 107) ^ 5000 :=
          add_le_add h1 le_rfl
      _ = 2 * (gStepExact 16 123 107) ^ 5000 := by ring
      _ ≤ 2 * ((2 : ℝ) ^ 233) ^ 5000 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 2 * (2 : ℝ) ^ ((233 * 5000 : ℕ) : ℤ) := by rw [h3]
  have heta := eta_3_pow_neg_le (P := 1165258) (by decide)
  have hf := fBound_16_bounds
  have hfl : (1 / 69044 : ℝ) ≤ 1 / fBound 16 :=
    one_div_le_one_div_of_le (by linarith) hf.2.2
  have hloc_le : (16 : ℝ) * ((2 : ℝ) ^ (123 + 2) * eta 3 ((2 : ℝ) ^ (-(1165258 : ℤ)))) ≤
      (16 : ℝ) * ((2 : ℝ) ^ 125 * (4 * (2 : ℝ) ^ (-(1165258 : ℤ)))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heta ?_) (by norm_num)
    exact pow_nonneg (by norm_num) 125
  have hloc_nn : 0 ≤ (16 : ℝ) * ((2 : ℝ) ^ (123 + 2) * eta 3 ((2 : ℝ) ^ (-(1165258 : ℤ)))) :=
    mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) 125)
      (eta_nonneg (zpow_nonneg (by norm_num) _)))
  have hsum_rhs_nn : 0 ≤ 2 * (2 : ℝ) ^ ((233 * 5000 : ℕ) : ℤ) :=
    mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _)
  have hlhs := mul_le_mul hsum_le hloc_le hloc_nn hsum_rhs_nn
  have h2eq : (2 * (2 : ℝ) ^ ((233 * 5000 : ℕ) : ℤ)) *
      ((16 : ℝ) * ((2 : ℝ) ^ 125 * (4 * (2 : ℝ) ^ (-(1165258 : ℤ))))) =
      (2 : ℝ) ^ (-(126 : ℤ)) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ ((233 * 5000 : ℕ) : ℤ) =
          (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ ((233 * 5000 : ℕ) : ℤ) by rw [zpow_one],
      two_zpow_mul_eq,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
      two_pow_le_two_zpow 125,
      two_zpow_mul_eq, two_zpow_mul_eq, two_zpow_mul_eq, two_zpow_mul_eq, Nat.cast_ofNat]
    have hadd : (1 : ℤ) + ((233 * 5000 : ℕ) : ℤ) + (4 + (125 + (2 + -(1165258 : ℤ)))) = -(126 : ℤ) := by
      rw [Nat.cast_mul]; norm_num
    rw [hadd]
  have hreq : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / 69044 : ℝ) =
      (2 : ℝ) ^ (-(109 : ℤ)) * (1 / 69044 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) by norm_num, two_zpow_mul_eq]
    norm_num
  have hinv : (2 : ℝ) ^ (-(17 : ℤ)) ≤ (1 / 69044 : ℝ) := by
    rw [zpow_neg, one_div]
    exact inv_anti₀ (by norm_num) (by norm_num : (69044 : ℝ) ≤ (2 : ℝ) ^ (17 : ℤ))
  have hmid : (2 * (2 : ℝ) ^ ((233 * 5000 : ℕ) : ℤ)) *
      ((16 : ℝ) * ((2 : ℝ) ^ 125 * (4 * (2 : ℝ) ^ (-(1165258 : ℤ))))) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / 69044 : ℝ) := by
    rw [h2eq, hreq]
    calc (2 : ℝ) ^ (-(126 : ℤ))
        = (2 : ℝ) ^ (-(109 : ℤ)) * (2 : ℝ) ^ (-(17 : ℤ)) := by rw [two_zpow_mul_eq]; norm_num
      _ ≤ (2 : ℝ) ^ (-(109 : ℤ)) * (1 / 69044 : ℝ) :=
          mul_le_mul_of_nonneg_left hinv (zpow_nonneg (by norm_num) _)
  have hrhs : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / 69044 : ℝ) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / fBound 16) :=
    mul_le_mul_of_nonneg_left hfl (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _))
  exact hlhs.trans (hmid.trans hrhs)

/-- **Concrete cumulative precision upper bound (`eps_0 = 0`) at
    `s = 16, m_y = 107, M_y = 123, T_max = 5000`**:
    `P_red_cum_zero 16 107 123 5000 (1 / f_16) (1 / 4) ≤ 1,165,025`. -/
theorem P_red_cum_zero_16_le :
    P_red_cum_zero 16 107 123 5000 (1 / fBound 16) (1 / 4) ≤ 1165025 := by
  refine Nat.sInf_le ⟨by decide, ?_⟩
  unfold precCumZeroInitOk
  have hg := gStepExact_16_123_107_bracket
  have h2_232_ge : (2 : ℝ) ≤ (2 : ℝ) ^ 232 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 1 ≤ 232)
    rwa [pow_one] at h
  have hg2 : 2 ≤ gStepExact 16 123 107 := h2_232_ge.trans hg.1
  have hsum_le : geomSum (gStepExact 16 123 107) 5000 ≤
      2 * (2 : ℝ) ^ ((233 * 4999 : ℕ) : ℤ) := by
    have h1 : geomSum (gStepExact 16 123 107) 5000 ≤ 2 * (gStepExact 16 123 107) ^ 4999 :=
      geomSum_le_two_mul_pow_pred hg2 (by decide : 1 ≤ 5000)
    have h2 : (gStepExact 16 123 107) ^ 4999 ≤ ((2 : ℝ) ^ 233) ^ 4999 :=
      pow_le_pow_left₀ (by linarith) hg.2 4999
    have h3 : ((2 : ℝ) ^ 233) ^ 4999 = (2 : ℝ) ^ ((233 * 4999 : ℕ) : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) 233, ← zpow_natCast _ 4999, ← zpow_mul (2 : ℝ), Nat.cast_mul]
    calc geomSum (gStepExact 16 123 107) 5000
        ≤ 2 * (gStepExact 16 123 107) ^ 4999 := h1
      _ ≤ 2 * ((2 : ℝ) ^ 233) ^ 4999 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 2 * (2 : ℝ) ^ ((233 * 4999 : ℕ) : ℤ) := by rw [h3]
  have heta := eta_3_pow_neg_le (P := 1165025) (by decide)
  have hf := fBound_16_bounds
  have hfl : (1 / 69044 : ℝ) ≤ 1 / fBound 16 :=
    one_div_le_one_div_of_le (by linarith) hf.2.2
  have hloc_le : (16 : ℝ) * ((2 : ℝ) ^ (123 + 2) * eta 3 ((2 : ℝ) ^ (-(1165025 : ℤ)))) ≤
      (16 : ℝ) * ((2 : ℝ) ^ 125 * (4 * (2 : ℝ) ^ (-(1165025 : ℤ)))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heta ?_) (by norm_num)
    exact pow_nonneg (by norm_num) 125
  have hloc_nn : 0 ≤ (16 : ℝ) * ((2 : ℝ) ^ (123 + 2) * eta 3 ((2 : ℝ) ^ (-(1165025 : ℤ)))) :=
    mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) 125)
      (eta_nonneg (zpow_nonneg (by norm_num) _)))
  have hsum_rhs_nn : 0 ≤ 2 * (2 : ℝ) ^ ((233 * 4999 : ℕ) : ℤ) :=
    mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _)
  have hlhs := mul_le_mul hsum_le hloc_le hloc_nn hsum_rhs_nn
  have h2eq : (2 * (2 : ℝ) ^ ((233 * 4999 : ℕ) : ℤ)) *
      ((16 : ℝ) * ((2 : ℝ) ^ 125 * (4 * (2 : ℝ) ^ (-(1165025 : ℤ))))) =
      (2 : ℝ) ^ (-(126 : ℤ)) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ ((233 * 4999 : ℕ) : ℤ) =
          (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ ((233 * 4999 : ℕ) : ℤ) by rw [zpow_one],
      two_zpow_mul_eq,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
      two_pow_le_two_zpow 125,
      two_zpow_mul_eq, two_zpow_mul_eq, two_zpow_mul_eq, two_zpow_mul_eq, Nat.cast_ofNat]
    have hadd : (1 : ℤ) + ((233 * 4999 : ℕ) : ℤ) + (4 + (125 + (2 + -(1165025 : ℤ)))) = -(126 : ℤ) := by
      rw [Nat.cast_mul]; norm_num
    rw [hadd]
  have hreq : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / 69044 : ℝ) =
      (2 : ℝ) ^ (-(109 : ℤ)) * (1 / 69044 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) by norm_num, two_zpow_mul_eq]
    norm_num
  have hinv : (2 : ℝ) ^ (-(17 : ℤ)) ≤ (1 / 69044 : ℝ) := by
    rw [zpow_neg, one_div]
    exact inv_anti₀ (by norm_num) (by norm_num : (69044 : ℝ) ≤ (2 : ℝ) ^ (17 : ℤ))
  have hmid : (2 * (2 : ℝ) ^ ((233 * 4999 : ℕ) : ℤ)) *
      ((16 : ℝ) * ((2 : ℝ) ^ 125 * (4 * (2 : ℝ) ^ (-(1165025 : ℤ))))) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / 69044 : ℝ) := by
    rw [h2eq, hreq]
    calc (2 : ℝ) ^ (-(126 : ℤ))
        = (2 : ℝ) ^ (-(109 : ℤ)) * (2 : ℝ) ^ (-(17 : ℤ)) := by rw [two_zpow_mul_eq]; norm_num
      _ ≤ (2 : ℝ) ^ (-(109 : ℤ)) * (1 / 69044 : ℝ) :=
          mul_le_mul_of_nonneg_left hinv (zpow_nonneg (by norm_num) _)
  have hrhs : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / 69044 : ℝ) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / fBound 16) :=
    mul_le_mul_of_nonneg_left hfl (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _))
  exact hlhs.trans (hmid.trans hrhs)

/-- **Concrete cumulative precision lower bound** proving the exponential `g_step^{T_max}`
    cost is genuine (not an artifact of loose bounding):
    `1,160,022 ≤ P_red_cum_zero 16 107 123 5000 (1 / f_16) (1 / 4)` and
    `1,160,254 ≤ P_red_cum_init 16 107 123 5000 (1 / f_16) (1 / 4)`. -/
theorem P_red_cum_16_ge :
    1160022 ≤ P_red_cum_zero 16 107 123 5000 (1 / fBound 16) (1 / 4) ∧
    1160254 ≤ P_red_cum_init 16 107 123 5000 (1 / fBound 16) (1 / 4) := by
  have hf := fBound_16_bounds
  have hf_pos : 0 < fBound 16 := by linarith
  have hg := gStepExact_16_123_107_bracket
  have hg_nn : 0 ≤ gStepExact 16 123 107 :=
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 232).trans hg.1
  have h69lo : (1 / fBound 16 : ℝ) ≤ (2 : ℝ) ^ (-(16 : ℤ)) := by
    rw [zpow_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [hf.1])
  have hhi : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / fBound 16) ≤
      (2 : ℝ) ^ (-(125 : ℤ)) := by
    have hreq : (2 : ℝ) ^ (-(125 : ℤ)) =
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (2 : ℝ) ^ (-(16 : ℤ)) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) by norm_num, two_zpow_mul_eq, two_zpow_mul_eq]
      norm_num
    rw [hreq]
    exact mul_le_mul_of_nonneg_left h69lo (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _))
  have hpow_lb : ∀ (m : ℕ) (P : ℕ),
      (2 : ℝ) ^ (((232 * m + 129 : ℕ) : ℤ) - (P : ℤ)) ≤
      (2 : ℝ) ^ ((232 * m : ℕ) : ℤ) *
        ((16 : ℝ) * ((2 : ℝ) ^ (123 + 2) * eta 3 ((2 : ℝ) ^ (-(P : ℤ))))) := by
    intro m P
    have heta_lo := eta_3_ge_three_mul (u := (2 : ℝ) ^ (-(P : ℤ))) (zpow_nonneg (by norm_num) _)
    have h3 : (2 : ℝ) ^ (-(P : ℤ)) ≤ eta 3 ((2 : ℝ) ^ (-(P : ℤ))) := by
      linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(P : ℤ))]
    have heq : (2 : ℝ) ^ (((232 * m + 129 : ℕ) : ℤ) - (P : ℤ)) =
        (2 : ℝ) ^ ((232 * m : ℕ) : ℤ) *
          ((16 : ℝ) * ((2 : ℝ) ^ (123 + 2) * (2 : ℝ) ^ (-(P : ℤ)))) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num,
        two_pow_le_two_zpow (123 + 2),
        two_zpow_mul_eq, two_zpow_mul_eq, two_zpow_mul_eq]
      congr 1; omega
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h3 (pow_nonneg (by norm_num) _))
        (by norm_num))
      (zpow_nonneg (by norm_num) _)
  constructor
  · set P := P_red_cum_zero 16 107 123 5000 (1 / fBound 16) (1 / 4)
    have hspec := P_red_cum_zero_spec 16 107 123 5000 (c_s := 1 / fBound 16) (α := 1 / 4)
      (one_div_pos.mpr hf_pos) (by norm_num)
    have hsum_lo : (2 : ℝ) ^ ((232 * 4999 : ℕ) : ℤ) ≤ geomSum (gStepExact 16 123 107) 5000 := by
      have h1 : (2 : ℝ) ^ ((232 * 4999 : ℕ) : ℤ) ≤ (gStepExact 16 123 107) ^ 4999 := by
        rw [Nat.cast_mul, zpow_mul, zpow_natCast, zpow_natCast]
        exact pow_le_pow_left₀ (pow_nonneg (by norm_num) 232) hg.1 4999
      have h2 : (gStepExact 16 123 107) ^ (5000 - 1) ≤ geomSum (gStepExact 16 123 107) 5000 :=
        geomSum_ge_pow_pred hg_nn (Nat.succ_pos 4999)
      exact h1.trans (by simpa only [Nat.add_sub_cancel] using h2)
    have hloc_nn : 0 ≤ (16 : ℝ) * ((2 : ℝ) ^ (123 + 2) * eta 3 ((2 : ℝ) ^ (-(P : ℤ)))) :=
      mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) _)
        (eta_nonneg (zpow_nonneg (by norm_num) _)))
    have hz : (2 : ℝ) ^ (((232 * 4999 + 129 : ℕ) : ℤ) - (P : ℤ)) ≤ (2 : ℝ) ^ (-(125 : ℤ)) :=
      (hpow_lb 4999 P).trans
        ((mul_le_mul_of_nonneg_right hsum_lo hloc_nn).trans (hspec.2.trans hhi))
    have hexp : ((232 * 4999 + 129 : ℕ) : ℤ) - (P : ℤ) ≤ -(125 : ℤ) :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hz
    omega
  · set P := P_red_cum_init 16 107 123 5000 (1 / fBound 16) (1 / 4)
    have hspec := P_red_cum_init_spec 16 107 123 5000 (c_s := 1 / fBound 16) (α := 1 / 4)
      (one_div_pos.mpr hf_pos) (by norm_num)
    have hsum_lo : (2 : ℝ) ^ ((232 * 5000 : ℕ) : ℤ) ≤
        geomSum (gStepExact 16 123 107) 5000 + (gStepExact 16 123 107) ^ 5000 := by
      have h1 : (2 : ℝ) ^ ((232 * 5000 : ℕ) : ℤ) ≤ (gStepExact 16 123 107) ^ 5000 := by
        rw [Nat.cast_mul, zpow_mul, zpow_natCast, zpow_natCast]
        exact pow_le_pow_left₀ (pow_nonneg (by norm_num) 232) hg.1 5000
      exact h1.trans (le_add_of_nonneg_left (geomSum_nonneg hg_nn 5000))
    have hloc_nn : 0 ≤ (16 : ℝ) * ((2 : ℝ) ^ (123 + 2) * eta 3 ((2 : ℝ) ^ (-(P : ℤ)))) :=
      mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) _)
        (eta_nonneg (zpow_nonneg (by norm_num) _)))
    have hz : (2 : ℝ) ^ (((232 * 5000 + 129 : ℕ) : ℤ) - (P : ℤ)) ≤ (2 : ℝ) ^ (-(125 : ℤ)) :=
      (hpow_lb 5000 P).trans
        ((mul_le_mul_of_nonneg_right hsum_lo hloc_nn).trans (hspec.2.trans hhi))
    have hexp : ((232 * 5000 + 129 : ℕ) : ℤ) - (P : ℤ) ≤ -(125 : ℤ) :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hz
    omega

/-- Numerical comparison at `T_max = 5000`:
    `5000 · 233 = 1,165,000` vs `5000 · 1,135 = 5,675,000`, and the cumulative
    precision `P_red_cum_init ≤ 1,165,258` is more than `4×` below `5000 · 1,135`. -/
theorem precision_comparison_5000 :
    5000 * 233 = 1165000 ∧
    5000 * 1135 = 5675000 ∧
    P_red_cum_init 16 107 123 5000 (1 / fBound 16) (1 / 4) ≤ 1165258 ∧
    4 * P_red_cum_init 16 107 123 5000 (1 / fBound 16) (1 / 4) < 5000 * 1135 := by
  have h := P_red_cum_init_16_le
  exact ⟨by decide, by decide, h, by omega⟩

/-- Single-step (re-exactified / non-cumulative) precision check at `s = 16, m_y = 107,
    M_y = 123, T_max = 5000`: `P = 501` satisfies the *linear* budget
    `s · T_max · g_step · 2^{M_y + 2} · η₃(2^{-P}) ≤ (1/4) · 2^{-m_y} / f_16`,
    included strictly to contrast against the genuine cumulative `P_red_cum ≥ 1,160,022`. -/
theorem linear_single_step_budget_501 :
    (16 : ℝ) * (5000 : ℝ) * gStepExact 16 123 107 *
      ((2 : ℝ) ^ (123 + 2) * eta 3 ((2 : ℝ) ^ (-(501 : ℤ)))) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / fBound 16) := by
  have hg := gStepExact_16_123_107_bracket.2
  have hf := fBound_16_bounds.2.2
  have hfl : (1 / 69044 : ℝ) ≤ 1 / fBound 16 :=
    one_div_le_one_div_of_le (by linarith [fBound_16_bounds.1]) hf
  have heta : eta 3 ((2 : ℝ) ^ (-(501 : ℤ))) ≤ (3.001 : ℝ) * (2 : ℝ) ^ (-(501 : ℤ)) := by
    rw [eta_3_eq]
    have hu : (2 : ℝ) ^ (-(501 : ℤ)) ≤ (1 / 65536 : ℝ) := by
      calc (2 : ℝ) ^ (-(501 : ℤ))
          ≤ (2 : ℝ) ^ (-(16 : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = 1 / 65536 := by norm_num
    have hnn : 0 ≤ (2 : ℝ) ^ (-(501 : ℤ)) := zpow_nonneg (by norm_num) _
    nlinarith [sq_nonneg ((2 : ℝ) ^ (-(501 : ℤ)))]
  have hstep : (16 : ℝ) * (5000 : ℝ) * gStepExact 16 123 107 *
        ((2 : ℝ) ^ (123 + 2) * eta 3 ((2 : ℝ) ^ (-(501 : ℤ)))) ≤
      (16 : ℝ) * (5000 : ℝ) * (2 : ℝ) ^ 233 *
        ((2 : ℝ) ^ 125 * ((3.001 : ℝ) * (2 : ℝ) ^ (-(501 : ℤ)))) := by
    refine mul_le_mul
      (mul_le_mul_of_nonneg_left hg (by norm_num))
      (mul_le_mul_of_nonneg_left heta (pow_nonneg (by norm_num) _))
      (mul_nonneg (pow_nonneg (by norm_num) _) (eta_nonneg (zpow_nonneg (by norm_num) _)))
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  have hnum : (16 : ℝ) * (5000 : ℝ) * (2 : ℝ) ^ 233 *
        ((2 : ℝ) ^ 125 * ((3.001 : ℝ) * (2 : ℝ) ^ (-(501 : ℤ)))) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / 69044 : ℝ) := by
    have hl' : (16 : ℝ) * (5000 : ℝ) * (2 : ℝ) ^ 233 *
        ((2 : ℝ) ^ 125 * ((3.001 : ℝ) * (2 : ℝ) ^ (-(501 : ℤ)))) =
        (5000 * 3.001 : ℝ) * (2 : ℝ) ^ (-(139 : ℤ)) := by
      have : (2 : ℝ) ^ 233 * (2 : ℝ) ^ 125 * (2 : ℝ) ^ (-(501 : ℤ)) = (2 : ℝ) ^ (-(143 : ℤ)) := by
        rw [two_pow_le_two_zpow 233, two_pow_le_two_zpow 125, two_zpow_mul_eq, two_zpow_mul_eq]
        norm_num
      have h16 : (16 : ℝ) * (2 : ℝ) ^ (-(143 : ℤ)) = (2 : ℝ) ^ (-(139 : ℤ)) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, two_zpow_mul_eq]
        norm_num
      calc _ = (5000 * 3.001 : ℝ) *
              ((16 : ℝ) * ((2 : ℝ) ^ 233 * (2 : ℝ) ^ 125 * (2 : ℝ) ^ (-(501 : ℤ)))) := by ring
        _ = (5000 * 3.001 : ℝ) * (2 : ℝ) ^ (-(139 : ℤ)) := by rw [this, h16]
    rw [hl']
    have hr : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / 69044 : ℝ) =
        ((2 : ℝ) ^ (30 : ℤ) / 69044) * (2 : ℝ) ^ (-(139 : ℤ)) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) by norm_num]
      have : (2 : ℝ) ^ (-(2 : ℤ)) * (2 : ℝ) ^ (-(107 : ℤ)) =
          (2 : ℝ) ^ (30 : ℤ) * (2 : ℝ) ^ (-(139 : ℤ)) := by
        simp only [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      calc (2 : ℝ) ^ (-(2 : ℤ)) * (2 : ℝ) ^ (-(107 : ℤ)) * (1 / 69044 : ℝ)
          = (1 / 69044 : ℝ) * ((2 : ℝ) ^ (-(2 : ℤ)) * (2 : ℝ) ^ (-(107 : ℤ))) := by ring
        _ = (1 / 69044 : ℝ) * ((2 : ℝ) ^ (30 : ℤ) * (2 : ℝ) ^ (-(139 : ℤ))) := by rw [this]
        _ = ((2 : ℝ) ^ (30 : ℤ) / 69044) * (2 : ℝ) ^ (-(139 : ℤ)) := by ring
    rw [hr]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact hstep.trans (hnum.trans (mul_le_mul_of_nonneg_left hfl (by positivity)))

/-! ## 3. Exact & Rounded Siegel-LLL Swap Potential and Finite Termination -/

/-- `k`-th leading principal minor product `D_m = ∏_{j < m} d_j`. -/
def leadingMinorProd {s : ℕ} (d : Fin s → ℝ) (m : ℕ) : ℝ :=
  ∏ j : Fin s, if j.val < m then d j else 1

/-- Siegel-LLL potential `Φ(d) = ∏_{m=1}^{s-1} D_m`. -/
def potentialPhi {s : ℕ} (d : Fin s → ℝ) : ℝ :=
  ∏ m ∈ Finset.Icc 1 (s - 1), leadingMinorProd d m

/-- Diagonal vector after swapping adjacent indices `(k, k + 1)` in `Y = L diag(d) Lᵀ`. -/
def swapDiag {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℝ)
    (k : Fin s) (hk : k.val + 1 < s) : Fin s → ℝ :=
  let kp : Fin s := ⟨k.val + 1, hk⟩
  let a' := d kp + (L kp k) ^ 2 * d k
  fun j =>
    if j = k then a'
    else if j = kp then d k * d kp / a'
    else d j

/-- Explicit `2 × 2` transformation matrix `R⁻¹` establishing `L' = S_kᵀ L R⁻¹` for
    the swapped `LDLᵀ` factorization. -/
private def swapRinv {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℝ)
    (k : Fin s) (hk : k.val + 1 < s) : Matrix (Fin s) (Fin s) ℝ :=
  let kp : Fin s := ⟨k.val + 1, hk⟩
  let μ := L kp k
  let a := d k
  let b := d kp
  let a' := b + μ ^ 2 * a
  Matrix.of fun i j =>
    if i = k ∧ j = k then a * μ / a'
    else if i = k ∧ j = kp then 1
    else if i = kp ∧ j = k then b / a'
    else if i = kp ∧ j = kp then -μ
    else if i = j then 1
    else 0

/-- **Exact `LDLᵀ` factorization after an adjacent swap `(k, k + 1)`**:
    `S_kᵀ Y S_k = L' diag(swapDiag L d k hk) L'ᵀ` with `L'` unit lower triangular and
    all diagonal entries strictly positive. -/
theorem swap_ldlt_factorization {s : ℕ} {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L) (hd : ∀ i : Fin s, 0 < d i)
    (k : Fin s) (hk : k.val + 1 < s) :
    let S := swapMat s k hk
    let d' := swapDiag L d k hk
    ∃ L' : Matrix (Fin s) (Fin s) ℝ,
      IsUnitLowerTri L' ∧ IsLDLT (Sᵀ * Y * S) L' d' ∧ (∀ i : Fin s, 0 < d' i) := by
  intro S d'
  let kp : Fin s := ⟨k.val + 1, hk⟩
  have hk_ne_kp : k ≠ kp := by intro h; have := congrArg Fin.val h; dsimp [kp] at this; omega
  let μ := L kp k
  let a := d k
  let b := d kp
  let a' := b + μ ^ 2 * a
  have ha'_pos : 0 < a' := by
    have ha : 0 < a := hd k
    have hb : 0 < b := hd kp
    nlinarith [sq_nonneg μ]
  have hd'_pos : ∀ i : Fin s, 0 < d' i := by
    intro i
    dsimp only [d', swapDiag]
    split_ifs with h1 h2
    · exact ha'_pos
    · exact div_pos (mul_pos (hd k) (hd kp)) ha'_pos
    · exact hd i
  let R := swapRinv L d k hk
  let L' := Sᵀ * L * R
  have hR_diag : R * Matrix.diagonal d' * Rᵀ = Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hDRt : ∀ r c : Fin s, (R * Matrix.diagonal d') r c = R r c * d' c := by
      intro r c
      rw [Matrix.mul_apply, Finset.sum_eq_single c]
      · simp
      · intro x _ hxc; simp [Matrix.diagonal_apply_ne _ hxc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    have hsum : ∑ c : Fin s, (R * Matrix.diagonal d') i c * Rᵀ c j =
        ∑ c : Fin s, R i c * d' c * R j c :=
      Finset.sum_congr rfl fun c _ => by rw [hDRt, Matrix.transpose_apply]
    change ∑ c : Fin s, (R * Matrix.diagonal d') i c * Rᵀ c j = if i = j then d i else 0
    rw [hsum]
    have hRkk : R k k = a * μ / a' := by
      change (if k = k ∧ k = k then a * μ / a' else _) = a * μ / a'
      rw [ite_eq_left ⟨rfl, rfl⟩]
    have hRkkp : R k kp = 1 := by
      change (if k = k ∧ kp = k then _ else if k = k ∧ kp = kp then 1 else _) = 1
      rw [ite_eq_right (fun h => hk_ne_kp.symm h.2), ite_eq_left ⟨rfl, rfl⟩]
    have hRkpk : R kp k = b / a' := by
      change (if kp = k ∧ k = k then _ else if kp = k ∧ k = kp then _
        else if kp = kp ∧ k = k then b / a' else _) = b / a'
      rw [ite_eq_right (fun h => hk_ne_kp.symm h.1),
        ite_eq_right (fun h => hk_ne_kp.symm h.1), ite_eq_left ⟨rfl, rfl⟩]
    have hRkpkp : R kp kp = -μ := by
      change (if kp = k ∧ kp = k then _ else if kp = k ∧ kp = kp then _
        else if kp = kp ∧ kp = k then _ else if kp = kp ∧ kp = kp then -μ else _) = -μ
      rw [ite_eq_right (fun h => hk_ne_kp.symm h.1),
        ite_eq_right (fun h => hk_ne_kp.symm h.1),
        ite_eq_right (fun h => hk_ne_kp.symm h.2), ite_eq_left ⟨rfl, rfl⟩]
    have hR_pair : ∀ r : Fin s, r = k ∨ r = kp →
        ∀ c : Fin s, c ∉ ({k, kp} : Finset (Fin s)) → R r c = 0 := by
      intro r hr c hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      have hcr : c ≠ r := by rcases hr with rfl | rfl; exact hc.1; exact hc.2
      change (if r = k ∧ c = k then _ else if r = k ∧ c = kp then _
        else if r = kp ∧ c = k then _ else if r = kp ∧ c = kp then _
        else if r = c then 1 else 0) = 0
      rw [ite_eq_right (fun h => hc.1 h.2), ite_eq_right (fun h => hc.2 h.2),
        ite_eq_right (fun h => hc.1 h.2), ite_eq_right (fun h => hc.2 h.2),
        ite_eq_right (Ne.symm hcr)]
    have hR_off : ∀ r c : Fin s, r ≠ k → r ≠ kp → R r c = if r = c then 1 else 0 := by
      intro r c hr1 hr2
      change (if r = k ∧ c = k then _ else if r = k ∧ c = kp then _
        else if r = kp ∧ c = k then _ else if r = kp ∧ c = kp then _
        else if r = c then 1 else 0) = if r = c then 1 else 0
      rw [ite_eq_right (fun h => hr1 h.1), ite_eq_right (fun h => hr1 h.1),
        ite_eq_right (fun h => hr2 h.1), ite_eq_right (fun h => hr2 h.1)]
    have hR_col_off : ∀ r c : Fin s, c ≠ k → c ≠ kp → R r c = if r = c then 1 else 0 := by
      intro r c hc1 hc2
      change (if r = k ∧ c = k then _ else if r = k ∧ c = kp then _
        else if r = kp ∧ c = k then _ else if r = kp ∧ c = kp then _
        else if r = c then 1 else 0) = if r = c then 1 else 0
      rw [ite_eq_right (fun h => hc1 h.2), ite_eq_right (fun h => hc2 h.2),
        ite_eq_right (fun h => hc1 h.2), ite_eq_right (fun h => hc2 h.2)]
    have hd'_k : d' k = a' := by
      change (if k = k then a' else _) = a'; exact ite_eq_left rfl
    have hd'_kp : d' kp = a * b / a' := by
      change (if kp = k then _ else if kp = kp then a * b / a' else _) = a * b / a'
      rw [ite_eq_right hk_ne_kp.symm, ite_eq_left rfl]
    by_cases hi1 : i = k
    · rw [hi1]
      have hterm : ∀ c : Fin s, c ∉ ({k, kp} : Finset (Fin s)) → R k c * d' c * R j c = 0 :=
        fun c hc => by rw [hR_pair k (Or.inl rfl) c hc, zero_mul, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ ({k, kp} : Finset (Fin s)))
        (fun c _ hc => hterm c hc), Finset.sum_pair hk_ne_kp,
        hRkk, hRkkp, hd'_k, hd'_kp]
      by_cases hj1 : j = k
      · rw [hj1, hRkk, hRkkp, ite_eq_left rfl]
        field_simp [ha'_pos.ne']
        dsimp [a']; ring
      · by_cases hj2 : j = kp
        · rw [hj2, hRkpk, hRkpkp, ite_eq_right hk_ne_kp]
          field_simp [ha'_pos.ne']
          dsimp [a']; ring
        · rw [hR_off j k hj1 hj2, hR_off j kp hj1 hj2,
            ite_eq_right hj1, ite_eq_right hj2, ite_eq_right (Ne.symm hj1)]
          ring
    · by_cases hi2 : i = kp
      · rw [hi2]
        have hterm : ∀ c : Fin s, c ∉ ({k, kp} : Finset (Fin s)) → R kp c * d' c * R j c = 0 :=
          fun c hc => by rw [hR_pair kp (Or.inr rfl) c hc, zero_mul, zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ ({k, kp} : Finset (Fin s)))
          (fun c _ hc => hterm c hc), Finset.sum_pair hk_ne_kp,
          hRkpk, hRkpkp, hd'_k, hd'_kp]
        by_cases hj1 : j = k
        · rw [hj1, hRkk, hRkkp, ite_eq_right hk_ne_kp.symm]
          field_simp [ha'_pos.ne']
          dsimp [a']; ring
        · by_cases hj2 : j = kp
          · rw [hj2, hRkpk, hRkpkp, ite_eq_left rfl]
            field_simp [ha'_pos.ne']
            dsimp [a']; ring
          · rw [hR_off j k hj1 hj2, hR_off j kp hj1 hj2,
              ite_eq_right hj1, ite_eq_right hj2, ite_eq_right (Ne.symm hj2)]
            ring
      · rw [Finset.sum_eq_single i]
        · have hRii : R i i = 1 := by rw [hR_off i i hi1 hi2, ite_eq_left rfl]
          have hd'i : d' i = d i := by
            change (if i = k then _ else if i = kp then _ else d i) = d i
            rw [ite_eq_right hi1, ite_eq_right hi2]
          rw [hRii, hd'i, hR_col_off j i hi1 hi2]
          by_cases hij : i = j
          · rw [hij, ite_eq_left rfl, ite_eq_left rfl]; ring
          · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]; ring
        · intro c _ hci
          rw [hR_off i c hi1 hi2, ite_eq_right (Ne.symm hci), zero_mul, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  have hLDLT' : IsLDLT (Sᵀ * Y * S) L' d' := by
    unfold IsLDLT
    dsimp only [L']
    calc Sᵀ * Y * S
        = Sᵀ * (L * Matrix.diagonal d * Lᵀ) * S := by rw [hY]
      _ = Sᵀ * (L * (R * Matrix.diagonal d' * Rᵀ) * Lᵀ) * S := by rw [hR_diag]
      _ = (Sᵀ * L * R) * Matrix.diagonal d' * (Sᵀ * L * R)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hSL : ∀ i j : Fin s, (Sᵀ * L) i j = L (Equiv.swap k kp i) j := by
    intro i j
    rw [Matrix.mul_apply, swapMat_transpose]
    rw [Finset.sum_eq_single (Equiv.swap k kp i)]
    · have h1 : swapMat s k hk i (Equiv.swap k kp i) = 1 := by
        rw [swapMat, Matrix.of_apply]; simp [kp]
      rw [h1, one_mul]
    · intro c _ hc
      have hne : i ≠ Equiv.swap k kp c := by intro h; apply hc; rw [h, Equiv.swap_apply_self]
      have h0 : swapMat s k hk i c = 0 := by
        rw [swapMat, Matrix.of_apply]; exact ite_eq_right hne
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL'_entry : ∀ i j : Fin s, L' i j =
      if j = k then L (Equiv.swap k kp i) k * (a * μ / a') + L (Equiv.swap k kp i) kp * (b / a')
      else if j = kp then L (Equiv.swap k kp i) k - L (Equiv.swap k kp i) kp * μ
      else L (Equiv.swap k kp i) j := by
    intro i j
    dsimp only [L']
    rw [Matrix.mul_apply]
    simp_rw [hSL]
    have hRkk : R k k = a * μ / a' := by
      change (if k = k ∧ k = k then a * μ / a' else _) = a * μ / a'
      rw [ite_eq_left ⟨rfl, rfl⟩]
    have hRkkp : R k kp = 1 := by
      change (if k = k ∧ kp = k then _ else if k = k ∧ kp = kp then 1 else _) = 1
      rw [ite_eq_right (fun h => hk_ne_kp.symm h.2), ite_eq_left ⟨rfl, rfl⟩]
    have hRkpk : R kp k = b / a' := by
      change (if kp = k ∧ k = k then _ else if kp = k ∧ k = kp then _
        else if kp = kp ∧ k = k then b / a' else _) = b / a'
      rw [ite_eq_right (fun h => hk_ne_kp.symm h.1),
        ite_eq_right (fun h => hk_ne_kp.symm h.1), ite_eq_left ⟨rfl, rfl⟩]
    have hRkpkp : R kp kp = -μ := by
      change (if kp = k ∧ kp = k then _ else if kp = k ∧ kp = kp then _
        else if kp = kp ∧ kp = k then _ else if kp = kp ∧ kp = kp then -μ else _) = -μ
      rw [ite_eq_right (fun h => hk_ne_kp.symm h.1),
        ite_eq_right (fun h => hk_ne_kp.symm h.1),
        ite_eq_right (fun h => hk_ne_kp.symm h.2), ite_eq_left ⟨rfl, rfl⟩]
    have hR_col_off : ∀ r c : Fin s, c ≠ k → c ≠ kp → R r c = if r = c then 1 else 0 := by
      intro r c hc1 hc2
      change (if r = k ∧ c = k then _ else if r = k ∧ c = kp then _
        else if r = kp ∧ c = k then _ else if r = kp ∧ c = kp then _
        else if r = c then 1 else 0) = if r = c then 1 else 0
      rw [ite_eq_right (fun h => hc1 h.2), ite_eq_right (fun h => hc2 h.2),
        ite_eq_right (fun h => hc1 h.2), ite_eq_right (fun h => hc2 h.2)]
    have hR_off : ∀ r c : Fin s, r ≠ k → r ≠ kp → R r c = if r = c then 1 else 0 := by
      intro r c hr1 hr2
      change (if r = k ∧ c = k then _ else if r = k ∧ c = kp then _
        else if r = kp ∧ c = k then _ else if r = kp ∧ c = kp then _
        else if r = c then 1 else 0) = if r = c then 1 else 0
      rw [ite_eq_right (fun h => hr1 h.1), ite_eq_right (fun h => hr1 h.1),
        ite_eq_right (fun h => hr2 h.1), ite_eq_right (fun h => hr2 h.1)]
    by_cases hj1 : j = k
    · rw [hj1]
      have hterm : ∀ c : Fin s, c ∉ ({k, kp} : Finset (Fin s)) →
          L (Equiv.swap k kp i) c * R c k = 0 := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        rw [hR_off c k hc.1 hc.2, ite_eq_right hc.1, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({k, kp} : Finset (Fin s)))
        (fun c _ hc => hterm c hc), Finset.sum_pair hk_ne_kp,
        hRkk, hRkpk, ite_eq_left rfl]
    · by_cases hj2 : j = kp
      · rw [hj2]
        have hterm : ∀ c : Fin s, c ∉ ({k, kp} : Finset (Fin s)) →
            L (Equiv.swap k kp i) c * R c kp = 0 := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          rw [hR_off c kp hc.1 hc.2, ite_eq_right hc.2, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ ({k, kp} : Finset (Fin s)))
          (fun c _ hc => hterm c hc), Finset.sum_pair hk_ne_kp,
          hRkkp, hRkpkp, ite_eq_right hk_ne_kp.symm, ite_eq_left rfl]
        ring
      · rw [ite_eq_right hj1, ite_eq_right hj2, Finset.sum_eq_single j]
        · rw [hR_col_off j j hj1 hj2, ite_eq_left rfl, mul_one]
        · intro c _ hcj
          rw [hR_col_off c j hj1 hj2, ite_eq_right hcj, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
  have hkkp : k < kp := Fin.lt_def.mpr (by dsimp [kp]; omega)
  have hL'_unit : IsUnitLowerTri L' := by
    constructor
    · intro i
      rw [hL'_entry i i]
      by_cases hi1 : i = k
      · rw [hi1]
        simp only [ite_true, Equiv.swap_apply_left]
        rw [hL.1 kp]
        change μ * (a * μ / a') + 1 * (b / a') = 1
        field_simp [ha'_pos.ne']
        dsimp [a']; ring
      · by_cases hi2 : i = kp
        · rw [hi2]
          simp only [hk_ne_kp.symm, ite_false, ite_true, Equiv.swap_apply_right]
          rw [hL.1 k, hL.2 k kp hkkp]
          ring
        · simp only [hi1, hi2, ite_false, Equiv.swap_apply_of_ne_of_ne hi1 hi2, hL.1 i]
    · intro i j hij
      rw [hL'_entry i j]
      by_cases hj1 : j = k
      · rw [hj1] at hij ⊢
        have hi_lt : i < k := hij
        have h1 : i ≠ k := ne_of_lt hi_lt
        have h2 : i ≠ kp := ne_of_lt (lt_trans hi_lt hkkp)
        simp only [ite_true, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hL.2 i k hi_lt, hL.2 i kp (lt_trans hi_lt hkkp)]
        ring
      · by_cases hj2 : j = kp
        · rw [hj2] at hij ⊢
          have hi_lt_kp : i < kp := hij
          by_cases hi1 : i = k
          · rw [hi1]
            simp only [hk_ne_kp.symm, ite_false, ite_true, Equiv.swap_apply_left]
            rw [hL.1 kp]; change μ - 1 * μ = 0; ring
          · have hi_lt_k : i < k := by
              rw [Fin.lt_def] at hi_lt_kp ⊢; dsimp [kp] at hi_lt_kp
              have : i.val ≠ k.val := fun h => hi1 (Fin.ext h)
              omega
            have h2 : i ≠ kp := ne_of_lt hi_lt_kp
            simp only [hk_ne_kp.symm, ite_false, ite_true, Equiv.swap_apply_of_ne_of_ne hi1 h2]
            rw [hL.2 i k hi_lt_k, hL.2 i kp hi_lt_kp]
            ring
        · simp only [hj1, hj2, ite_false]
          have hswap_lt : Equiv.swap k kp i < j := by
            by_cases hi1 : i = k
            · rw [hi1] at hij ⊢
              rw [Equiv.swap_apply_left]
              rw [Fin.lt_def] at hij ⊢; dsimp [kp]
              have : j.val ≠ k.val + 1 := fun h => hj2 (Fin.ext h)
              omega
            · by_cases hi2 : i = kp
              · rw [hi2] at hij ⊢
                rw [Equiv.swap_apply_right]
                exact lt_trans hkkp hij
              · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
                exact hij
          exact hL.2 _ j hswap_lt
  exact ⟨L', hL'_unit, hLDLT', hd'_pos⟩

/-- Leading principal minors satisfy: `D_m(d') = D_m(d)` for `m ≠ k + 1`, and
    `D_{k+1}(d') = (d'_k / d_k) · D_{k+1}(d)`. -/
theorem leadingMinorProd_swap {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℝ)
    (hd : ∀ i : Fin s, 0 < d i) (k : Fin s) (hk : k.val + 1 < s) (m : ℕ) :
    let d' := swapDiag L d k hk
    leadingMinorProd d' m =
      if m = k.val + 1 then (d' k / d k) * leadingMinorProd d m else leadingMinorProd d m := by
  intro d'
  let kp : Fin s := ⟨k.val + 1, hk⟩
  have hk_ne_kp : k ≠ kp := by intro h; have := congrArg Fin.val h; dsimp [kp] at this; omega
  by_cases hm : m = k.val + 1
  · subst hm
    simp only [ite_true]
    unfold leadingMinorProd
    have hmem : k ∈ Finset.univ := Finset.mem_univ k
    rw [← Finset.mul_prod_erase Finset.univ _ hmem,
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin s => if j.val < k.val + 1 then d j else 1) hmem]
    have hd'_off : ∀ j : Fin s, j ≠ k → j ≠ kp → d' j = d j := by
      intro j hjk hjkp
      change (if j = k then _ else if j = kp then _ else d j) = d j
      rw [ite_eq_right hjk, ite_eq_right hjkp]
    have hrest : (∏ j ∈ Finset.univ.erase k, if j.val < k.val + 1 then d' j else 1) =
        ∏ j ∈ Finset.univ.erase k, if j.val < k.val + 1 then d j else 1 := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      by_cases hjlt : j.val < k.val + 1
      · have hjkp : j ≠ kp := by intro h; subst h; dsimp [kp] at hjlt; omega
        rw [ite_eq_left hjlt, ite_eq_left hjlt, hd'_off j hjk hjkp]
      · rw [ite_eq_right hjlt, ite_eq_right hjlt]
    rw [hrest]
    simp only [Nat.lt_succ_self, ite_true]
    field_simp [(hd k).ne']
  · simp only [hm, ite_false]
    have hd'_off : ∀ j : Fin s, j ≠ k → j ≠ kp → d' j = d j := by
      intro j hjk hjkp
      change (if j = k then _ else if j = kp then _ else d j) = d j
      rw [ite_eq_right hjk, ite_eq_right hjkp]
    by_cases hlt : m ≤ k.val
    · unfold leadingMinorProd
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hjm : j.val < m
      · have hjk : j ≠ k := by intro h; subst h; omega
        have hjkp : j ≠ kp := by intro h; subst h; dsimp [kp] at hjm; omega
        rw [ite_eq_left hjm, ite_eq_left hjm, hd'_off j hjk hjkp]
      · rw [ite_eq_right hjm, ite_eq_right hjm]
    · have hge : k.val + 2 ≤ m := by omega
      unfold leadingMinorProd
      have hpair : ({k, kp} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_sdiff hpair, ← Finset.prod_sdiff hpair (f := fun j : Fin s => if j.val < m then d j else 1)]
      have hrest : (∏ j ∈ Finset.univ \ {k, kp}, if j.val < m then d' j else 1) =
          ∏ j ∈ Finset.univ \ {k, kp}, if j.val < m then d j else 1 := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hj
        by_cases hjm : j.val < m
        · rw [ite_eq_left hjm, ite_eq_left hjm, hd'_off j hj.1 hj.2]
        · rw [ite_eq_right hjm, ite_eq_right hjm]
      rw [hrest, Finset.prod_pair hk_ne_kp, Finset.prod_pair hk_ne_kp]
      have hk_in : k.val < m := by omega
      have hkp_in : kp.val < m := by dsimp [kp]; omega
      rw [ite_eq_left hk_in, ite_eq_left hkp_in, ite_eq_left hk_in, ite_eq_left hkp_in]
      congr 1
      have hd'k : d' k = d kp + (L kp k) ^ 2 * d k := by
        change (if k = k then d kp + (L kp k) ^ 2 * d k else _) = _
        exact ite_eq_left rfl
      have hd'kp : d' kp = d k * d kp / (d kp + (L kp k) ^ 2 * d k) := by
        change (if kp = k then _ else if kp = kp then _ else _) = _
        rw [ite_eq_right hk_ne_kp.symm, ite_eq_left rfl]
      rw [hd'k, hd'kp]
      field_simp [show d kp + L kp k ^ 2 * d k ≠ 0 by
        have := hd k; have := hd kp; nlinarith [sq_nonneg (L kp k)]]

/-- **Exact potential ratio under an adjacent swap `(k, k + 1)`**:
    `Φ(d') = (d'_k / d_k) · Φ(d)`. -/
theorem potentialPhi_swap_eq {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℝ)
    (hd : ∀ i : Fin s, 0 < d i) (k : Fin s) (hk : k.val + 1 < s) :
    let d' := swapDiag L d k hk
    potentialPhi d' = (d' k / d k) * potentialPhi d := by
  intro d'
  unfold potentialPhi
  have hmem : k.val + 1 ∈ Finset.Icc 1 (s - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.mul_prod_erase _ _ hmem,
    ← Finset.mul_prod_erase _ (leadingMinorProd d) hmem]
  have h1 := leadingMinorProd_swap L d hd k hk (k.val + 1)
  simp only [ite_true] at h1
  have hrest : (∏ m ∈ (Finset.Icc 1 (s - 1)).erase (k.val + 1), leadingMinorProd d' m) =
      ∏ m ∈ (Finset.Icc 1 (s - 1)).erase (k.val + 1), leadingMinorProd d m := by
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ k.val + 1 := Finset.ne_of_mem_erase hm
    have := leadingMinorProd_swap L d hd k hk m
    simpa [hne] using this
  rw [h1, hrest, mul_assoc]

lemma potentialPhi_pos {s : ℕ} {d : Fin s → ℝ} (hd : ∀ i : Fin s, 0 < d i) :
    0 < potentialPhi d :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun j _ => by
    split_ifs
    · exact hd j
    · norm_num

/-- **Exact Siegel-LLL swap decrease**: if `d'_k ≤ (3/4) · d_k`, then
    `Φ(d') ≤ (3/4) · Φ(d)` (and strictly `<` when `d'_k < (3/4) · d_k`). -/
theorem exact_swap_potential_decrease {s : ℕ} (L : Matrix (Fin s) (Fin s) ℝ) (d : Fin s → ℝ)
    (hd : ∀ i : Fin s, 0 < d i) (k : Fin s) (hk : k.val + 1 < s)
    (hswap : (swapDiag L d k hk) k ≤ (3 / 4 : ℝ) * d k) :
    potentialPhi (swapDiag L d k hk) ≤ (3 / 4 : ℝ) * potentialPhi d := by
  rw [potentialPhi_swap_eq L d hd k hk]
  have hrat : (swapDiag L d k hk) k / d k ≤ 3 / 4 := (div_le_iff₀ (hd k)).mpr hswap
  exact mul_le_mul_of_nonneg_right hrat (potentialPhi_pos hd).le

/-- Variational lower bound on every `LDLᵀ` diagonal entry: `λ_min(Y) ≤ d_k`. -/
lemma ldlt_diag_ge_lambda_min {s : ℕ} {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L) {lam0 : ℝ}
    (hlam : ∀ v : Fin s → ℝ, lam0 * normSq v ≤ quadForm Y v) (hd_nn : 0 ≤ lam0) (k : Fin s) :
    lam0 ≤ d k := by
  set B := unitLowerInv L
  let ek : Fin s → ℝ := fun i => if i = k then 1 else 0
  let v := Bᵀ.mulVec ek
  have hv_k : v k = 1 := by
    simp only [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, ek]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, B]
    exact unitLowerInv_diag L k
  have hnorm_ge : 1 ≤ normSq v := by
    have := Finset.single_le_sum (f := fun i : Fin s => (v i) ^ 2)
      (fun i _ => sq_nonneg (v i)) (Finset.mem_univ k)
    rw [hv_k] at this
    unfold normSq; linarith
  have hLv : Lᵀ.mulVec v = ek := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, unitLowerInv_mul hL,
      Matrix.transpose_one, Matrix.one_mulVec]
  have hq : quadForm Y v = d k := by
    rw [quadForm_eq_dotProduct_mulVec, hY, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLv]
    unfold dotProduct
    simp [Matrix.mulVec_diagonal, ek]
  have h := hlam v
  rw [hq] at h
  nlinarith

private lemma finset_prod_le_prod_real {ι : Type*} (t : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ t, 0 ≤ f i) (hfg : ∀ i ∈ t, f i ≤ g i) :
    (∏ i ∈ t, f i) ≤ ∏ i ∈ t, g i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Lower bound on the Siegel-LLL potential from `λ_min(Y) ≥ λ_0 > 0`:
    `λ_0^{s(s-1)/2} ≤ Φ(d)`. -/
theorem potentialPhi_ge_of_lambda_min {s : ℕ} {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hlam : ∀ v : Fin s → ℝ, lam0 * normSq v ≤ quadForm Y v) :
    (∏ m ∈ Finset.Icc 1 (s - 1), lam0 ^ m) ≤ potentialPhi d := by
  unfold potentialPhi
  refine finset_prod_le_prod_real _ _ _ (fun m _ => pow_nonneg hlam0.le m) fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  unfold leadingMinorProd
  have hcard : (Finset.univ.filter (fun j : Fin s => j.val < m)).card = m := by
    have hbij : (Finset.univ.filter (fun j : Fin s => j.val < m)).card =
        (Finset.range m).card := by
      refine Finset.card_bij (fun (j : Fin s) _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro a _ b _ h; exact Fin.ext h
      · intro n hn
        rw [Finset.mem_range] at hn
        exact ⟨⟨n, by omega⟩, by simp [hn], rfl⟩
    rw [hbij, Finset.card_range]
  rw [← Finset.prod_filter]
  have hconst : lam0 ^ m = ∏ _j ∈ Finset.univ.filter (fun j : Fin s => j.val < m), lam0 := by
    rw [Finset.prod_const, hcard]
  rw [hconst]
  exact finset_prod_le_prod_real _ _ _ (fun _ _ => hlam0.le) fun j _ =>
    ldlt_diag_ge_lambda_min hY hL hlam hlam0.le j

/-- Leading principal minor product equals the determinant of the top-left `m × m` submatrix. -/
theorem leadingMinorProd_eq_det {s m : ℕ} (hm : m ≤ s)
    {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L) :
    let emb : Fin m → Fin s := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
    leadingMinorProd d m = (Y.submatrix emb emb).det := by
  intro emb
  let Lm : Matrix (Fin m) (Fin m) ℝ := L.submatrix emb emb
  let dm : Fin m → ℝ := fun i => d (emb i)
  have hsub : Y.submatrix emb emb = Lm * Matrix.diagonal dm * Lmᵀ := by
    ext i j
    rw [Matrix.submatrix_apply, hY]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Lm, dm, Matrix.submatrix_apply]
    symm
    have hvan : ∀ k : Fin s, (∀ r : Fin m, emb r ≠ k) → L (emb i) k * d k * L (emb j) k = 0 := by
      intro k hk
      have hge : m ≤ k.val := by
        by_contra hlt; push Not at hlt
        exact hk ⟨k.val, hlt⟩ (Fin.ext rfl)
      have hik : emb i < k := Fin.lt_def.mpr (lt_of_lt_of_le i.isLt hge)
      simp [hL.2 (emb i) k hik]
    have hsum_eq : ∑ r : Fin m, L (emb i) (emb r) * d (emb r) * L (emb j) (emb r) =
        ∑ k : Fin s, L (emb i) k * d k * L (emb j) k := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · refine Finset.sum_bij (fun (r : Fin m) _ => emb r) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
        · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h : (emb a).val = (emb b).val)
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
          exact ⟨r, Finset.mem_univ r, rfl⟩
        · intro _ _; rfl
      · intro k _ hk
        refine hvan k fun r hr => hk (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
    exact hsum_eq
  have hLm_det : Lm.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Lm (fun i j hij => hL.2 (emb i) (emb j) (Fin.lt_def.mpr hij))]
    exact Finset.prod_eq_one fun i _ => hL.1 (emb i)
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLm_det, one_mul, mul_one,
    Matrix.det_diagonal]
  unfold leadingMinorProd
  rw [← Finset.prod_filter]
  symm
  refine Finset.prod_bij (fun i _ => emb i) ?_ ?_ ?_ ?_
  · intro i _; simp [emb, i.isLt]
  · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h : (emb a).val = (emb b).val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

/-- **Finite termination of Siegel-LLL swaps**:
    if `0 < Φ_min ≤ Φ(t)` for all `t ≤ N` and every swap decreases `Φ` by factor `≤ θ`
    with `0 < θ < 1`, then `Φ_min ≤ θ^N Φ(0)`, so `N < K` for every `K` with
    `θ^K Φ(0) < Φ_min` (and `(N : ℝ) ≤ log(Φ(0) / Φ_min) / log(1 / θ)`). -/
theorem finite_swap_termination {Φ : ℕ → ℝ} {θ Φ_min : ℝ} (N : ℕ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hmin_pos : 0 < Φ_min)
    (hlo : ∀ t : ℕ, t ≤ N → Φ_min ≤ Φ t)
    (hdec : ∀ t : ℕ, t < N → Φ (t + 1) ≤ θ * Φ t) :
    Φ_min ≤ θ ^ N * Φ 0 ∧
    (∀ K : ℕ, θ ^ K * Φ 0 < Φ_min → N < K) ∧
    (N : ℝ) ≤ Real.log (Φ 0 / Φ_min) / Real.log (1 / θ) := by
  have hind : ∀ t : ℕ, t ≤ N → Φ t ≤ θ ^ t * Φ 0 := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        calc Φ (m + 1)
            ≤ θ * Φ m := hdec m (by omega)
          _ ≤ θ * (θ ^ m * Φ 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hθ0.le
          _ = θ ^ (m + 1) * Φ 0 := by rw [pow_succ']; ring
  have hmain : Φ_min ≤ θ ^ N * Φ 0 := (hlo N le_rfl).trans (hind N le_rfl)
  have hΦ0_pos : 0 < Φ 0 := lt_of_lt_of_le hmin_pos (hlo 0 (Nat.zero_le N))
  refine ⟨hmain, ?_, ?_⟩
  · intro K hK
    by_contra hge; push Not at hge
    have hpow : θ ^ N ≤ θ ^ K := pow_le_pow_of_le_one hθ0.le hθ1.le hge
    have : θ ^ N * Φ 0 ≤ θ ^ K * Φ 0 := mul_le_mul_of_nonneg_right hpow hΦ0_pos.le
    linarith
  · have hinv_gt : 1 < 1 / θ := (one_lt_div hθ0).mpr hθ1
    have hlog_pos : 0 < Real.log (1 / θ) := Real.log_pos hinv_gt
    have hratio : (1 / θ) ^ N ≤ Φ 0 / Φ_min := by
      rw [one_div, inv_pow, le_div_iff₀ hmin_pos]
      have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ (θ ^ N)⁻¹)
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hθ0.ne'), one_mul] at hmul
      linarith
    have hlog := Real.log_le_log (by positivity : 0 < (1 / θ) ^ N) hratio
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog_pos).mpr hlog

/-! ## 4. Rounded Swap Stability, Exact `α`-Slack, and Counterexample at `α = 1/4, δ̂ = 3/4` -/

/-- **Variational `LDLᵀ` diagonal sandwich under Loewner equivalence**:
    if `(1 - α) Y ⪯ Ŷ ⪯ (1 + α) Y` (`0 ≤ α < 1`), then every `LDLᵀ` diagonal entry satisfies
    `(1 - α) d_k ≤ d̂_k ≤ (1 + α) d_k`. -/
theorem ldlt_diag_sandwich_of_loewner {s : ℕ}
    {Y Yhat L Lhat : Matrix (Fin s) (Fin s) ℝ} {d dhat : Fin s → ℝ} {α : ℝ}
    (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L) (hd : ∀ i : Fin s, 0 < d i)
    (hYh : IsLDLT Yhat Lhat dhat) (hLh : IsUnitLowerTri Lhat) (hdh : ∀ i : Fin s, 0 < dhat i)
    (hlo : ∀ v : Fin s → ℝ, (1 - α) * quadForm Y v ≤ quadForm Yhat v)
    (hhi : ∀ v : Fin s → ℝ, quadForm Yhat v ≤ (1 + α) * quadForm Y v)
    (_hα0 : 0 ≤ α) (_hα1 : α < 1) (k : Fin s) :
    (1 - α) * d k ≤ dhat k ∧ dhat k ≤ (1 + α) * d k := by
  have hmin : ∀ {A M : Matrix (Fin s) (Fin s) ℝ} {c : Fin s → ℝ},
      IsLDLT A M c → IsUnitLowerTri M → (∀ i, 0 < c i) →
      (∀ v : Fin s → ℝ, v k = 1 → (∀ j : Fin s, k < j → v j = 0) → c k ≤ quadForm A v) ∧
      (∃ v : Fin s → ℝ, v k = 1 ∧ (∀ j : Fin s, k < j → v j = 0) ∧ quadForm A v = c k) := by
    intro A M c hA hM hc
    constructor
    · intro v hvk hv0
      have hMv_k : (Mᵀ.mulVec v) k = 1 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Finset.sum_eq_single k]
        · rw [hM.1 k, hvk, mul_one]
        · intro j _ hjk
          by_cases hkj : k < j
          · rw [hv0 j hkj, mul_zero]
          · have hjk' : j < k := lt_of_le_of_ne (not_lt.mp hkj) hjk
            rw [hM.2 j k hjk', zero_mul]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hq : quadForm A v = ∑ j : Fin s, c j * ((Mᵀ.mulVec v) j) ^ 2 := by
        rw [quadForm_eq_dotProduct_mulVec, hA, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        unfold dotProduct
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_diagonal]; ring
      rw [hq]
      have hterm := Finset.single_le_sum (f := fun j : Fin s => c j * ((Mᵀ.mulVec v) j) ^ 2)
        (fun j _ => mul_nonneg (hc j).le (sq_nonneg _)) (Finset.mem_univ k)
      rw [hMv_k] at hterm; linarith
    · let ek : Fin s → ℝ := fun i => if i = k then 1 else 0
      let v := (unitLowerInv M)ᵀ.mulVec ek
      refine ⟨v, ?_, ?_, ?_⟩
      · simp [v, Matrix.mulVec, dotProduct, ek, unitLowerInv_diag]
      · intro j hkj
        simp [v, Matrix.mulVec, dotProduct, ek, unitLowerInv_lt M hkj]
      · have hMv : Mᵀ.mulVec v = ek := by
          dsimp only [v]
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, unitLowerInv_mul hM,
            Matrix.transpose_one, Matrix.one_mulVec]
        rw [quadForm_eq_dotProduct_mulVec, hA, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMv]
        unfold dotProduct; simp [Matrix.mulVec_diagonal, ek]
  have hY_var := hmin hY hL hd
  have hYh_var := hmin hYh hLh hdh
  obtain ⟨v, hvk, hv0, hvq⟩ := hY_var.2
  obtain ⟨w, hwk, hw0, hwq⟩ := hYh_var.2
  constructor
  · have h1 := hY_var.1 w hwk hw0
    have h2 := hlo w
    rw [hwq] at h2
    nlinarith
  · have h1 := hYh_var.1 v hvk hv0
    have h2 := hhi v
    rw [hvq] at h2
    nlinarith

/-- Spectral perturbation `‖Ŷ - Y‖₂ ≤ α · λ_min(Y)` (`α ≥ 0`) implies the two-sided Loewner
    sandwich `(1 - α) Y ⪯ Ŷ ⪯ (1 + α) Y`. -/
lemma loewner_of_opNorm2_err {s : ℕ} (Y Yhat : Matrix (Fin s) (Fin s) ℝ) {lamMin α : ℝ}
    (hα0 : 0 ≤ α)
    (hlam : ∀ v : Fin s → ℝ, lamMin * normSq v ≤ quadForm Y v)
    (herr : opNorm2 (Yhat - Y) ≤ α * lamMin) (v : Fin s → ℝ) :
    (1 - α) * quadForm Y v ≤ quadForm Yhat v ∧ quadForm Yhat v ≤ (1 + α) * quadForm Y v := by
  have hdiff : quadForm Yhat v - quadForm Y v = quadForm (Yhat - Y) v := by
    unfold quadForm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.sub_apply]; ring
  have hpert : |quadForm (Yhat - Y) v| ≤ α * quadForm Y v :=
    (abs_quadForm_le_opNorm2 _ v).trans
      ((mul_le_mul_of_nonneg_right herr (normSq_nonneg v)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlam v) hα0))
  constructor <;> linarith [(abs_le.mp hpert).1, (abs_le.mp hpert).2]

/-- **Exact rounded swap potential ratio**:
    under `‖Ŷ - Y‖₂ ≤ α · λ_min(Y)` (`0 ≤ α < 1`), every rounded adjacent swap triggered by
    `d̂'_k ≤ δ̂ · d̂_k` satisfies `Φ(d') ≤ (δ̂ (1 + α) / (1 - α)) · Φ(d)`. -/
theorem rounded_swap_potential_ratio {s : ℕ}
    {Y Yhat L Lhat : Matrix (Fin s) (Fin s) ℝ} {d dhat : Fin s → ℝ}
    {lamMin α δhat θ : ℝ}
    (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L) (hd : ∀ i : Fin s, 0 < d i)
    (hYh : IsLDLT Yhat Lhat dhat) (hLh : IsUnitLowerTri Lhat) (hdh : ∀ i : Fin s, 0 < dhat i)
    (hlam : ∀ v : Fin s → ℝ, lamMin * normSq v ≤ quadForm Y v)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδhat : 0 < δhat)
    (herr : opNorm2 (Yhat - Y) ≤ α * lamMin)
    (k : Fin s) (hk : k.val + 1 < s)
    (hswap_hat : (swapDiag Lhat dhat k hk) k ≤ δhat * dhat k)
    (hslack : δhat * (1 + α) ≤ θ * (1 - α)) :
    potentialPhi (swapDiag L d k hk) ≤ θ * potentialPhi d := by
  let S := swapMat s k hk
  have hlo : ∀ v, (1 - α) * quadForm Y v ≤ quadForm Yhat v := by
    intro v
    have hdiff : quadForm Yhat v - quadForm Y v = quadForm (Yhat - Y) v := by
      unfold quadForm; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.sub_apply]; ring
    have hpert : |quadForm (Yhat - Y) v| ≤ α * quadForm Y v :=
      (abs_quadForm_le_opNorm2 _ v).trans
        ((mul_le_mul_of_nonneg_right herr (normSq_nonneg v)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlam v) hα0))
    linarith [(abs_le.mp hpert).1]
  have hhi : ∀ v, quadForm Yhat v ≤ (1 + α) * quadForm Y v := by
    intro v
    have hdiff : quadForm Yhat v - quadForm Y v = quadForm (Yhat - Y) v := by
      unfold quadForm; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.sub_apply]; ring
    have hpert : |quadForm (Yhat - Y) v| ≤ α * quadForm Y v :=
      (abs_quadForm_le_opNorm2 _ v).trans
        ((mul_le_mul_of_nonneg_right herr (normSq_nonneg v)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlam v) hα0))
    linarith [(abs_le.mp hpert).2]
  have hd_hi := (ldlt_diag_sandwich_of_loewner hY hL hd hYh hLh hdh hlo hhi hα0 hα1 k).2
  obtain ⟨L', hL', hLDLT', hd'⟩ := swap_ldlt_factorization hY hL hd k hk
  obtain ⟨Lh', hLh', hLDLTh', hdh'⟩ := swap_ldlt_factorization hYh hLh hdh k hk
  have hqS : ∀ (A : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ),
      quadForm (Sᵀ * A * S) v = quadForm A (S.mulVec v) := by
    intro A v
    rw [quadForm_eq_dotProduct_mulVec, quadForm_eq_dotProduct_mulVec,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hd'_lo := (ldlt_diag_sandwich_of_loewner hLDLT' hL' hd' hLDLTh' hLh' hdh'
    (fun v => by rw [hqS, hqS]; exact hlo _)
    (fun v => by rw [hqS, hqS]; exact hhi _)
    hα0 hα1 k).1
  have hkey : (1 - α) * (swapDiag L d k hk) k ≤ δhat * (1 + α) * d k := by
    calc (1 - α) * (swapDiag L d k hk) k
        ≤ (swapDiag Lhat dhat k hk) k := hd'_lo
      _ ≤ δhat * dhat k := hswap_hat
      _ ≤ δhat * ((1 + α) * d k) := mul_le_mul_of_nonneg_left hd_hi hδhat.le
      _ = δhat * (1 + α) * d k := by ring
  have hdk_le : (swapDiag L d k hk) k ≤ θ * d k := by
    have h1 : (1 - α) * (swapDiag L d k hk) k ≤ (1 - α) * (θ * d k) := by
      nlinarith [(hd k).le]
    exact le_of_mul_le_mul_left h1 (by linarith)
  rw [potentialPhi_swap_eq L d hd k hk]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hd k)).mpr hdk_le) (potentialPhi_pos hd).le

/-- **Explicit `2 × 2` counterexample showing `α = 1/4, δ̂ = 3/4` does NOT guarantee
    potential decrease**: `Y = diag(1, 11/10)`, `Ŷ = diag(5/4, 17/20)` satisfy
    `λ_min(Y) = 1`, `‖Ŷ - Y‖₂ ≤ 1/4 = (1/4) λ_min(Y)`, and the rounded swap test
    `d̂'_0 = 17/20 < 15/16 = (3/4) d̂_0` fires, yet `Φ(d') = 11/10 > 1 = Φ(d)`. -/
theorem rounded_swap_alpha_quarter_counterexample :
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (11 / 10 : ℝ)]
    let Yhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(5 / 4 : ℝ), (17 / 20 : ℝ)]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : Fin 2 → ℝ := ![1, (11 / 10 : ℝ)]
    let dhat : Fin 2 → ℝ := ![(5 / 4 : ℝ), (17 / 20 : ℝ)]
    IsLDLT Y L d ∧ IsLDLT Yhat L dhat ∧
    (∀ v : Fin 2 → ℝ, (1 : ℝ) * normSq v ≤ quadForm Y v) ∧
    opNorm2 (Yhat - Y) ≤ (1 / 4 : ℝ) * 1 ∧
    (swapDiag L dhat ⟨0, by decide⟩ (by decide)) ⟨0, by decide⟩ <
      (3 / 4 : ℝ) * dhat ⟨0, by decide⟩ ∧
    potentialPhi d < potentialPhi (swapDiag L d ⟨0, by decide⟩ (by decide)) := by
  dsimp only
  refine ⟨by simp [IsLDLT], by simp [IsLDLT], ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [quadForm, normSq, Fin.sum_univ_two, Matrix.diagonal_apply, ite_true,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    nlinarith [sq_nonneg (v 1)]
  · refine opNorm2_le_of_mulVec_sq (by norm_num) fun v => ?_
    simp only [normSq, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · simp only [swapDiag, Matrix.one_apply]
    norm_num
  · simp only [potentialPhi, leadingMinorProd, Finset.Icc_self, Finset.prod_singleton,
      Fin.prod_univ_two, swapDiag, Fin.isValue, Matrix.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

/-- Instantiation 1: keeping `α = 1/4` requires tightening the swap threshold to `δ̂ = 9/20`
    to guarantee potential decrease factor `θ = 3/4`. -/
theorem rounded_swap_alpha_quarter_delta_9_20 :
    (9 / 20 : ℝ) * (1 + 1 / 4) ≤ (3 / 4) * (1 - 1 / 4) := by norm_num

/-- Instantiation 2: keeping `δ̂ = 3/4` with `α = 1/8` (`+1` bit of precision over `α = 1/4`)
    guarantees strict potential decrease factor `θ = 27/28 < 1`. -/
theorem rounded_swap_alpha_eighth_delta_3_4 :
    (3 / 4 : ℝ) * (1 + 1 / 8) ≤ (27 / 28) * (1 - 1 / 8) ∧ (27 / 28 : ℝ) < 1 := by norm_num

/-- Instantiation 3: exact `0.75 → 0.80` swap slack requires `α = 1/31` (`+3` bits over `α = 1/4`):
    `δ̂ = 3/4` guarantees `Φ(d') ≤ (4/5) · Φ(d)`. -/
theorem rounded_swap_alpha_31_delta_3_4 :
    (3 / 4 : ℝ) * (1 + 1 / 31) ≤ (4 / 5) * (1 - 1 / 31) ∧ (4 / 5 : ℝ) < 1 := by norm_num

/-- Instantiation 4: with `α = 1/31` and `δ̂ = 4/5`, every swap shrinks `Φ` by `≤ 64/75 < 1`,
    AND a non-swap (`d̂'_k ≥ (4/5) d̂_k`) guarantees the exact `(3/4)`-Siegel condition
    `d'_k ≥ (3/4) d_k`! -/
theorem rounded_swap_alpha_31_delta_4_5 :
    (4 / 5 : ℝ) * (1 + 1 / 31) ≤ (64 / 75) * (1 - 1 / 31) ∧
    (64 / 75 : ℝ) < 1 ∧
    (3 / 4 : ℝ) * (1 + 1 / 31) ≤ (4 / 5) * (1 - 1 / 31) := by norm_num

/-- General non-swap exactness guarantee: if `‖Ŷ - Y‖₂ ≤ α · λ_min(Y)` and the rounded test
    does NOT swap (`δ̂ · d̂_k ≤ d̂'_k`), then exact `d` satisfies
    `δ̂ (1 - α) / (1 + α) · d_k ≤ d'_k`. -/
theorem rounded_nonswap_exact_siegel {s : ℕ}
    {Y Yhat L Lhat : Matrix (Fin s) (Fin s) ℝ} {d dhat : Fin s → ℝ}
    {lamMin α δhat δexact : ℝ}
    (hY : IsLDLT Y L d) (hL : IsUnitLowerTri L) (hd : ∀ i : Fin s, 0 < d i)
    (hYh : IsLDLT Yhat Lhat dhat) (hLh : IsUnitLowerTri Lhat) (hdh : ∀ i : Fin s, 0 < dhat i)
    (hlam : ∀ v : Fin s → ℝ, lamMin * normSq v ≤ quadForm Y v)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδhat : 0 < δhat)
    (herr : opNorm2 (Yhat - Y) ≤ α * lamMin)
    (k : Fin s) (hk : k.val + 1 < s)
    (hnoswap_hat : δhat * dhat k ≤ (swapDiag Lhat dhat k hk) k)
    (hslack : δexact * (1 + α) ≤ δhat * (1 - α)) :
    δexact * d k ≤ (swapDiag L d k hk) k := by
  let S := swapMat s k hk
  have hlo : ∀ v, (1 - α) * quadForm Y v ≤ quadForm Yhat v := by
    intro v
    have hdiff : quadForm Yhat v - quadForm Y v = quadForm (Yhat - Y) v := by
      unfold quadForm; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.sub_apply]; ring
    have hpert : |quadForm (Yhat - Y) v| ≤ α * quadForm Y v :=
      (abs_quadForm_le_opNorm2 _ v).trans
        ((mul_le_mul_of_nonneg_right herr (normSq_nonneg v)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlam v) hα0))
    linarith [(abs_le.mp hpert).1]
  have hhi : ∀ v, quadForm Yhat v ≤ (1 + α) * quadForm Y v := by
    intro v
    have hdiff : quadForm Yhat v - quadForm Y v = quadForm (Yhat - Y) v := by
      unfold quadForm; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.sub_apply]; ring
    have hpert : |quadForm (Yhat - Y) v| ≤ α * quadForm Y v :=
      (abs_quadForm_le_opNorm2 _ v).trans
        ((mul_le_mul_of_nonneg_right herr (normSq_nonneg v)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlam v) hα0))
    linarith [(abs_le.mp hpert).2]
  have hd_lo := (ldlt_diag_sandwich_of_loewner hY hL hd hYh hLh hdh hlo hhi hα0 hα1 k).1
  obtain ⟨L', hL', hLDLT', hd'⟩ := swap_ldlt_factorization hY hL hd k hk
  obtain ⟨Lh', hLh', hLDLTh', hdh'⟩ := swap_ldlt_factorization hYh hLh hdh k hk
  have hqS : ∀ (A : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ),
      quadForm (Sᵀ * A * S) v = quadForm A (S.mulVec v) := by
    intro A v
    rw [quadForm_eq_dotProduct_mulVec, quadForm_eq_dotProduct_mulVec,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hd'_hi := (ldlt_diag_sandwich_of_loewner hLDLT' hL' hd' hLDLTh' hLh' hdh'
    (fun v => by rw [hqS, hqS]; exact hlo _)
    (fun v => by rw [hqS, hqS]; exact hhi _)
    hα0 hα1 k).2
  have hkey : δhat * (1 - α) * d k ≤ (1 + α) * (swapDiag L d k hk) k := by
    calc δhat * (1 - α) * d k
        = δhat * ((1 - α) * d k) := by ring
      _ ≤ δhat * dhat k := mul_le_mul_of_nonneg_left hd_lo hδhat.le
      _ ≤ (swapDiag Lhat dhat k hk) k := hnoswap_hat
      _ ≤ (1 + α) * (swapDiag L d k hk) k := hd'_hi
  have h1 : (1 + α) * (δexact * d k) ≤ (1 + α) * (swapDiag L d k hk) k := by
    nlinarith [(hd k).le]
  exact le_of_mul_le_mul_left h1 (by linarith)

end

end SiegelLLLFull
