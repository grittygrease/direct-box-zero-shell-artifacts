import SiegelLLLFull.LDLTMinEigenvalue

/-!
# Step-3 Squared-Norm Roundoff and Concrete Rounded Congruence Error Bounds

This module proves:
1. Exact relative roundoff constants `eta r u = (1 + u)^r - 1` and the Step-3 squared-norm
   bound `|D̂ - D| ≤ eta r u * 2^{M_y + 2}` for all `M_y : ℤ` (covering all `M_y ≥ 0`),
   with `r = 2` for `fl(fl(c²) + fl(d²))`, `r = 3` for three-rounding error budgets
   (`12 u · 2^{M_y}` to first order), and `r = 4` when `c, d` themselves carry an extra
   multiplicative input rounding. Includes the fixed-point quantum bound `|D̂ - D| ≤ 3 ū`
   and an explicit counterexample refuting the old `6 u` bound at `M_y = 0`.
2. Exact spectral-norm identity `‖I - q E_{ij}‖₂² = g(q) = 1 + q²/2 + |q| √(q² + 4)/2`
   for elementary unimodular size-reduction matrices (`i ≠ j`), and `‖S‖₂² = 1` for
   adjacent permutation swaps `S`.
3. Sharp uniform quotient bound `Q_s = ⌊√((s+3)/4 · 2^{M_y+m_y}) + 1/2⌋` from `LDLᵀ`
   diagonal bounds `d_k ≤ 2^{M_y}`, `d_j ≥ 2^{-m_y}`, and size reduction.
4. Concrete rounded size-reduction and swap congruence steps (with explicit entrywise
   rounding error `≤ δ_op`, including a concrete rounding-to-nearest-multiple instance),
   directly proving `‖Ŷ' - Uᵀ Y U‖₂ ≤ g(Q_s) ‖Ŷ - Y‖₂ + eps_local` and the composite
   multi-step product bound with zero abstract recurrence hypotheses.
5. Concrete evaluations at `s = 16, m_y = 107, M_y = 123`:
   `Q_16 = 90530789164868073061846898690607240`, `2^{232} ≤ g(Q_16) ≤ 2^{233}` (and for
   the normalized `B_s = 1` case, `2^{230} < g(2^{115}) ≤ 2^{231}`).
-/

namespace SiegelLLLFull

open scoped BigOperators Matrix

noncomputable section

/-! ## 1. Relative Roundoff Factors and Step-3 Squared-Norm Error -/

/-- Higham relative-error accumulation constant `η_r(u) = (1 + u)^r - 1`. -/
def eta (r : ℕ) (u : ℝ) : ℝ :=
  (1 + u) ^ r - 1

lemma eta_nonneg {r : ℕ} {u : ℝ} (hu : 0 ≤ u) : 0 ≤ eta r u := by
  unfold eta
  have : (1 : ℝ) ≤ (1 + u) ^ r := one_le_pow₀ (by linarith)
  linarith

lemma eta_mono_u {r : ℕ} {u₁ u₂ : ℝ} (h1 : 0 ≤ u₁) (h12 : u₁ ≤ u₂) :
    eta r u₁ ≤ eta r u₂ := by
  unfold eta
  have := pow_le_pow_left₀ (by linarith) (by linarith : 1 + u₁ ≤ 1 + u₂) r
  linarith

lemma eta_2_eq (u : ℝ) : eta 2 u = 2 * u + u ^ 2 := by
  unfold eta; ring

lemma eta_3_eq (u : ℝ) : eta 3 u = 3 * u + 3 * u ^ 2 + u ^ 3 := by
  unfold eta; ring

lemma eta_4_eq (u : ℝ) : eta 4 u = 4 * u + 6 * u ^ 2 + 4 * u ^ 3 + u ^ 4 := by
  unfold eta; ring

lemma eta_3_le_four_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    eta 3 u ≤ 4 * u := by
  rw [eta_3_eq]
  nlinarith [sq_nonneg u]

lemma eta_3_ge_three_mul {u : ℝ} (hu0 : 0 ≤ u) :
    3 * u ≤ eta 3 u := by
  rw [eta_3_eq]
  nlinarith [sq_nonneg u]

lemma eta_3_pow_neg_le {P : ℕ} (hP : 2 ≤ P) :
    eta 3 ((2 : ℝ) ^ (-(P : ℤ))) ≤ 4 * (2 : ℝ) ^ (-(P : ℤ)) := by
  refine eta_3_le_four_mul (by positivity) ?_
  calc (2 : ℝ) ^ (-(P : ℤ))
      ≤ (2 : ℝ) ^ (-(2 : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    _ = 1 / 4 := by norm_num

private lemma abs_mul_one_add_pair {a b u : ℝ} (hu : 0 ≤ u) (ha : |a| ≤ u) (hb : |b| ≤ u) :
    |(1 + a) * (1 + b) - 1| ≤ eta 2 u := by
  rw [eta_2_eq]
  have hid : (1 + a) * (1 + b) - 1 = a + b + a * b := by ring
  rw [hid]
  calc |a + b + a * b|
      ≤ |a + b| + |a * b| := abs_add_le _ _
    _ ≤ |a| + |b| + |a| * |b| := by rw [abs_mul]; linarith [abs_add_le a b]
    _ ≤ u + u + u * u := by
        have hab : |a| * |b| ≤ u * u := mul_le_mul ha hb (abs_nonneg b) hu
        linarith
    _ = 2 * u + u ^ 2 := by ring

private lemma abs_mul_one_add_triple {a b c u : ℝ} (hu : 0 ≤ u)
    (ha : |a| ≤ u) (hb : |b| ≤ u) (hc : |c| ≤ u) :
    |(1 + a) * (1 + b) * (1 + c) - 1| ≤ eta 3 u := by
  have h2 := abs_mul_one_add_pair hu ha hb
  set t := (1 + a) * (1 + b) - 1
  have hid : (1 + a) * (1 + b) * (1 + c) - 1 = t + c + t * c := by dsimp [t]; ring
  rw [hid]
  calc |t + c + t * c|
      ≤ |t + c| + |t * c| := abs_add_le _ _
    _ ≤ |t| + |c| + |t| * |c| := by rw [abs_mul]; linarith [abs_add_le t c]
    _ ≤ eta 2 u + u + eta 2 u * u := by
        have htc : |t| * |c| ≤ eta 2 u * u := mul_le_mul h2 hc (abs_nonneg c) (eta_nonneg hu)
        linarith
    _ = eta 3 u := by rw [eta_2_eq, eta_3_eq]; ring

private lemma abs_mul_one_add_quad {a b c d u : ℝ} (hu : 0 ≤ u)
    (ha : |a| ≤ u) (hb : |b| ≤ u) (hc : |c| ≤ u) (hd : |d| ≤ u) :
    |(1 + a) * (1 + b) * (1 + c) * (1 + d) - 1| ≤ eta 4 u := by
  have h3 := abs_mul_one_add_triple hu ha hb hc
  set t := (1 + a) * (1 + b) * (1 + c) - 1
  have hid : (1 + a) * (1 + b) * (1 + c) * (1 + d) - 1 = t + d + t * d := by dsimp [t]; ring
  rw [hid]
  calc |t + d + t * d|
      ≤ |t + d| + |t * d| := abs_add_le _ _
    _ ≤ |t| + |d| + |t| * |d| := by rw [abs_mul]; linarith [abs_add_le t d]
    _ ≤ eta 3 u + u + eta 3 u * u := by
        have htd : |t| * |d| ≤ eta 3 u * u := mul_le_mul h3 hd (abs_nonneg d) (eta_nonneg hu)
        linarith
    _ = eta 4 u := by rw [eta_3_eq, eta_4_eq]; ring

/-- Standard multiplicative floating-point rounding model: `fl(x) = x(1 + δ)` with `|δ| ≤ u`. -/
def RelRound (u : ℝ) (fl : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ∃ δ : ℝ, |δ| ≤ u ∧ fl x = x * (1 + δ)

/-- **Sharp Step-3 squared-norm roundoff (`r = 2`)**:
    for `D̂ = fl_add(fl_sq₁(c²) + fl_sq₂(d²))` with relative unit roundoff `u ≥ 0`,
    there exists `θ` with `|θ| ≤ η₂(u) = 2u + u²` such that `D̂ = D(1 + θ)`,
    and whenever `D = c² + d² ≤ 2^{M_y + 2}` (for any `M_y : ℤ`),
    `|D̂ - D| ≤ η₂(u) · 2^{M_y + 2}`. -/
theorem step3_sq_norm_r2 {u : ℝ} (hu : 0 ≤ u) {flMul flAdd : ℝ → ℝ}
    (hMul : RelRound u flMul) (hAdd : RelRound u flAdd) (c d : ℝ) :
    let D := c ^ 2 + d ^ 2
    let Dhat := flAdd (flMul (c ^ 2) + flMul (d ^ 2))
    (∃ θ : ℝ, |θ| ≤ eta 2 u ∧ Dhat = D * (1 + θ)) ∧
    |Dhat - D| ≤ eta 2 u * D ∧
    (∀ M_y : ℤ, D ≤ (2 : ℝ) ^ (M_y + 2) → |Dhat - D| ≤ eta 2 u * (2 : ℝ) ^ (M_y + 2)) := by
  intro D Dhat
  obtain ⟨δ1, hδ1, h1⟩ := hMul (c ^ 2)
  obtain ⟨δ2, hδ2, h2⟩ := hMul (d ^ 2)
  obtain ⟨δ3, hδ3, h3⟩ := hAdd (flMul (c ^ 2) + flMul (d ^ 2))
  have hθ1 : |(1 + δ1) * (1 + δ3) - 1| ≤ eta 2 u := abs_mul_one_add_pair hu hδ1 hδ3
  have hθ2 : |(1 + δ2) * (1 + δ3) - 1| ≤ eta 2 u := abs_mul_one_add_pair hu hδ2 hδ3
  have hdiff : Dhat - D =
      c ^ 2 * ((1 + δ1) * (1 + δ3) - 1) + d ^ 2 * ((1 + δ2) * (1 + δ3) - 1) := by
    dsimp only [Dhat, D]
    rw [h3, h1, h2]
    ring
  have habs : |Dhat - D| ≤ eta 2 u * D := by
    rw [hdiff]
    calc |c ^ 2 * ((1 + δ1) * (1 + δ3) - 1) + d ^ 2 * ((1 + δ2) * (1 + δ3) - 1)|
        ≤ |c ^ 2 * ((1 + δ1) * (1 + δ3) - 1)| + |d ^ 2 * ((1 + δ2) * (1 + δ3) - 1)| :=
          abs_add_le _ _
      _ = c ^ 2 * |(1 + δ1) * (1 + δ3) - 1| + d ^ 2 * |(1 + δ2) * (1 + δ3) - 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (sq_nonneg d)]
      _ ≤ c ^ 2 * eta 2 u + d ^ 2 * eta 2 u := by
          gcongr
      _ = eta 2 u * D := by dsimp only [D]; ring
  have hex : ∃ θ : ℝ, |θ| ≤ eta 2 u ∧ Dhat = D * (1 + θ) := by
    by_cases hD : D = 0
    · have hc0 : c = 0 := by
        have : c ^ 2 = 0 := by linarith [sq_nonneg c, sq_nonneg d, hD]
        exact sq_eq_zero_iff.mp this
      have hd0 : d = 0 := by
        have : d ^ 2 = 0 := by linarith [sq_nonneg c, sq_nonneg d, hD]
        exact sq_eq_zero_iff.mp this
      refine ⟨0, by simpa using eta_nonneg hu, ?_⟩
      dsimp only [Dhat]
      rw [h3, h1, h2, hc0, hd0, hD]
      ring
    · have hDpos : 0 < D := lt_of_le_of_ne (by dsimp [D]; positivity) (Ne.symm hD)
      refine ⟨(Dhat - D) / D, ?_, ?_⟩
      · rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
        exact habs
      · field_simp [hD]
        ring
  exact ⟨hex, habs, fun M_y hMy =>
    habs.trans (mul_le_mul_of_nonneg_left hMy (eta_nonneg hu))⟩

/-- Backward form of Step-3 `r = 2`: `D̂ = c̃² + d̃²` with nonnegative terms
    `|c̃² - c²| ≤ η₂(u) c²` and `|d̃² - d²| ≤ η₂(u) d²` (for `0 ≤ u ≤ 1`). -/
theorem step3_sq_norm_r2_backward {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {flMul flAdd : ℝ → ℝ} (hMul : RelRound u flMul) (hAdd : RelRound u flAdd) (c d : ℝ) :
    ∃ ct2 dt2 : ℝ,
      0 ≤ ct2 ∧ 0 ≤ dt2 ∧
      |ct2 - c ^ 2| ≤ eta 2 u * c ^ 2 ∧
      |dt2 - d ^ 2| ≤ eta 2 u * d ^ 2 ∧
      flAdd (flMul (c ^ 2) + flMul (d ^ 2)) = ct2 + dt2 := by
  obtain ⟨δ1, hδ1, h1⟩ := hMul (c ^ 2)
  obtain ⟨δ2, hδ2, h2⟩ := hMul (d ^ 2)
  obtain ⟨δ3, hδ3, h3⟩ := hAdd (flMul (c ^ 2) + flMul (d ^ 2))
  refine ⟨c ^ 2 * (1 + δ1) * (1 + δ3), d ^ 2 * (1 + δ2) * (1 + δ3), ?_, ?_, ?_, ?_, ?_⟩
  · have h1p : 0 ≤ 1 + δ1 := by linarith [(abs_le.mp hδ1).1]
    have h3p : 0 ≤ 1 + δ3 := by linarith [(abs_le.mp hδ3).1]
    positivity
  · have h2p : 0 ≤ 1 + δ2 := by linarith [(abs_le.mp hδ2).1]
    have h3p : 0 ≤ 1 + δ3 := by linarith [(abs_le.mp hδ3).1]
    positivity
  · rw [show c ^ 2 * (1 + δ1) * (1 + δ3) - c ^ 2 = c ^ 2 * ((1 + δ1) * (1 + δ3) - 1) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg c), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_mul_one_add_pair hu0 hδ1 hδ3) (sq_nonneg c)
  · rw [show d ^ 2 * (1 + δ2) * (1 + δ3) - d ^ 2 = d ^ 2 * ((1 + δ2) * (1 + δ3) - 1) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg d), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_mul_one_add_pair hu0 hδ2 hδ3) (sq_nonneg d)
  · rw [h3, h1, h2]; ring

/-- **Conservative Step-3 squared-norm roundoff (`r = 3`)**:
    three relative roundings per term (e.g., `fl_post(fl_add(fl_mul(c²) + fl_mul(d²)))`)
    yield `|θ| ≤ η₃(u) = 3u + 3u² + u³` and `|D̂ - D| ≤ η₃(u) · 2^{M_y + 2}
    = (12u + 12u² + 4u³) · 2^{M_y}` for all `M_y : ℤ`. -/
theorem step3_sq_norm_r3 {u : ℝ} (hu : 0 ≤ u) {flMul flAdd flPost : ℝ → ℝ}
    (hMul : RelRound u flMul) (hAdd : RelRound u flAdd) (hPost : RelRound u flPost) (c d : ℝ) :
    let D := c ^ 2 + d ^ 2
    let Dhat := flPost (flAdd (flMul (c ^ 2) + flMul (d ^ 2)))
    (∃ θ : ℝ, |θ| ≤ eta 3 u ∧ Dhat = D * (1 + θ)) ∧
    |Dhat - D| ≤ eta 3 u * D ∧
    (∀ M_y : ℤ, D ≤ (2 : ℝ) ^ (M_y + 2) →
      |Dhat - D| ≤ eta 3 u * (2 : ℝ) ^ (M_y + 2) ∧
      |Dhat - D| ≤ (12 * u + 12 * u ^ 2 + 4 * u ^ 3) * (2 : ℝ) ^ M_y) := by
  intro D Dhat
  obtain ⟨δ1, hδ1, h1⟩ := hMul (c ^ 2)
  obtain ⟨δ2, hδ2, h2⟩ := hMul (d ^ 2)
  obtain ⟨δ3, hδ3, h3⟩ := hAdd (flMul (c ^ 2) + flMul (d ^ 2))
  obtain ⟨δ4, hδ4, h4⟩ := hPost (flAdd (flMul (c ^ 2) + flMul (d ^ 2)))
  have hθ1 := abs_mul_one_add_triple hu hδ1 hδ3 hδ4
  have hθ2 := abs_mul_one_add_triple hu hδ2 hδ3 hδ4
  have hdiff : Dhat - D =
      c ^ 2 * ((1 + δ1) * (1 + δ3) * (1 + δ4) - 1) +
        d ^ 2 * ((1 + δ2) * (1 + δ3) * (1 + δ4) - 1) := by
    dsimp only [Dhat, D]; rw [h4, h3, h1, h2]; ring
  have habs : |Dhat - D| ≤ eta 3 u * D := by
    rw [hdiff]
    calc _ ≤ |c ^ 2 * ((1 + δ1) * (1 + δ3) * (1 + δ4) - 1)| +
              |d ^ 2 * ((1 + δ2) * (1 + δ3) * (1 + δ4) - 1)| := abs_add_le _ _
      _ = c ^ 2 * |(1 + δ1) * (1 + δ3) * (1 + δ4) - 1| +
            d ^ 2 * |(1 + δ2) * (1 + δ3) * (1 + δ4) - 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (sq_nonneg d)]
      _ ≤ c ^ 2 * eta 3 u + d ^ 2 * eta 3 u := by gcongr
      _ = eta 3 u * D := by dsimp only [D]; ring
  have hex : ∃ θ : ℝ, |θ| ≤ eta 3 u ∧ Dhat = D * (1 + θ) := by
    by_cases hD : D = 0
    · have hc0 : c = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg c, sq_nonneg d, hD])
      have hd0 : d = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg c, sq_nonneg d, hD])
      refine ⟨0, by simpa using eta_nonneg hu, ?_⟩
      dsimp only [Dhat]; rw [h4, h3, h1, h2, hc0, hd0, hD]; ring
    · have hDpos : 0 < D := lt_of_le_of_ne (by dsimp [D]; positivity) (Ne.symm hD)
      refine ⟨(Dhat - D) / D, by rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]; exact habs,
        by field_simp [hD]; ring⟩
  refine ⟨hex, habs, fun M_y hMy => ?_⟩
  have hb := habs.trans (mul_le_mul_of_nonneg_left hMy (eta_nonneg hu))
  have heq : eta 3 u * (2 : ℝ) ^ (M_y + 2) = (12 * u + 12 * u ^ 2 + 4 * u ^ 3) * (2 : ℝ) ^ M_y := by
    rw [eta_3_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
    ring
  exact ⟨hb, heq ▸ hb⟩

/-- **Four-rounding squared-norm bound (`r = 4`)**:
    when `c` and `d` themselves carry an extra multiplicative rounding (`c' = fl_in c`,
    `d' = fl_in d`), squaring doubles that rounding error, yielding four factors `(1 + δ)`
    per term and the exact sharp bound `|θ| ≤ η₄(u)`. -/
theorem step3_sq_norm_r4 {u : ℝ} (hu : 0 ≤ u) {flIn flMul flAdd : ℝ → ℝ}
    (hIn : RelRound u flIn) (hMul : RelRound u flMul) (hAdd : RelRound u flAdd) (c d : ℝ) :
    let D := c ^ 2 + d ^ 2
    let Dhat := flAdd (flMul ((flIn c) ^ 2) + flMul ((flIn d) ^ 2))
    |Dhat - D| ≤ eta 4 u * D ∧
    (∀ M_y : ℤ, D ≤ (2 : ℝ) ^ (M_y + 2) → |Dhat - D| ≤ eta 4 u * (2 : ℝ) ^ (M_y + 2)) := by
  intro D Dhat
  obtain ⟨δc, hδc, hc⟩ := hIn c
  obtain ⟨δd, hδd, hd⟩ := hIn d
  obtain ⟨δ1, hδ1, h1⟩ := hMul ((flIn c) ^ 2)
  obtain ⟨δ2, hδ2, h2⟩ := hMul ((flIn d) ^ 2)
  obtain ⟨δ3, hδ3, h3⟩ := hAdd (flMul ((flIn c) ^ 2) + flMul ((flIn d) ^ 2))
  have hθ1 := abs_mul_one_add_quad hu hδc hδc hδ1 hδ3
  have hθ2 := abs_mul_one_add_quad hu hδd hδd hδ2 hδ3
  have hdiff : Dhat - D =
      c ^ 2 * ((1 + δc) * (1 + δc) * (1 + δ1) * (1 + δ3) - 1) +
        d ^ 2 * ((1 + δd) * (1 + δd) * (1 + δ2) * (1 + δ3) - 1) := by
    dsimp only [Dhat, D]; rw [h3, h1, h2, hc, hd]; ring
  have habs : |Dhat - D| ≤ eta 4 u * D := by
    rw [hdiff]
    calc _ ≤ |c ^ 2 * ((1 + δc) * (1 + δc) * (1 + δ1) * (1 + δ3) - 1)| +
              |d ^ 2 * ((1 + δd) * (1 + δd) * (1 + δ2) * (1 + δ3) - 1)| := abs_add_le _ _
      _ = c ^ 2 * |(1 + δc) * (1 + δc) * (1 + δ1) * (1 + δ3) - 1| +
            d ^ 2 * |(1 + δd) * (1 + δd) * (1 + δ2) * (1 + δ3) - 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (sq_nonneg d)]
      _ ≤ c ^ 2 * eta 4 u + d ^ 2 * eta 4 u := by gcongr
      _ = eta 4 u * D := by dsimp only [D]; ring
  exact ⟨habs, fun M_y hMy => habs.trans (mul_le_mul_of_nonneg_left hMy (eta_nonneg hu))⟩

/-- **Fixed-point Step-3 squared-norm roundoff**:
    with absolute rounding quantum `ū ≥ 0` per operation, `|D̂ - D| ≤ 3 ū`.
    Scaling `ū = u · 2^{M_y + 2}` gives `|D̂ - D| ≤ 12 u · 2^{M_y}`. -/
theorem step3_sq_norm_fixed_point {uBar : ℝ} (_huBar : 0 ≤ uBar)
    {flOp : ℝ → ℝ} (hfl : ∀ x : ℝ, |flOp x - x| ≤ uBar) (c d : ℝ) :
    |flOp (flOp (c ^ 2) + flOp (d ^ 2)) - (c ^ 2 + d ^ 2)| ≤ 3 * uBar ∧
    (∀ (u : ℝ) (M_y : ℤ), uBar = u * (2 : ℝ) ^ (M_y + 2) →
      |flOp (flOp (c ^ 2) + flOp (d ^ 2)) - (c ^ 2 + d ^ 2)| ≤ 12 * u * (2 : ℝ) ^ M_y) := by
  have h1 := hfl (c ^ 2)
  have h2 := hfl (d ^ 2)
  have h3 := hfl (flOp (c ^ 2) + flOp (d ^ 2))
  have htot : |flOp (flOp (c ^ 2) + flOp (d ^ 2)) - (c ^ 2 + d ^ 2)| ≤ 3 * uBar := by
    have hsplit : flOp (flOp (c ^ 2) + flOp (d ^ 2)) - (c ^ 2 + d ^ 2) =
        (flOp (flOp (c ^ 2) + flOp (d ^ 2)) - (flOp (c ^ 2) + flOp (d ^ 2))) +
          ((flOp (c ^ 2) - c ^ 2) + (flOp (d ^ 2) - d ^ 2)) := by ring
    rw [hsplit]
    calc _ ≤ |flOp (flOp (c ^ 2) + flOp (d ^ 2)) - (flOp (c ^ 2) + flOp (d ^ 2))| +
              |(flOp (c ^ 2) - c ^ 2) + (flOp (d ^ 2) - d ^ 2)| := abs_add_le _ _
      _ ≤ uBar + (|flOp (c ^ 2) - c ^ 2| + |flOp (d ^ 2) - d ^ 2|) :=
          add_le_add h3 (abs_add_le _ _)
      _ ≤ 3 * uBar := by linarith
  refine ⟨htot, fun u M_y hscale => ?_⟩
  rw [hscale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at htot
  norm_num at htot
  linarith

/-- **Refutation of the old `6 u` Step-3 bound at `M_y = 0`**:
    at `M_y = 0`, `c = 2`, `d = 0` (so `D = 4 = 2^{0+2}`), for every `u > 0`, both the
    two-rounding error `4 η₂(u) = 8u + 4u²` and the three-rounding error
    `4 η₃(u) = 12u + 12u² + 4u³` strictly exceed `6 u` (and the three-rounding error
    strictly exceeds `12 u`). -/
theorem old_six_u_bound_invalid {u : ℝ} (hu : 0 < u) :
    let c : ℝ := 2
    let d : ℝ := 0
    let D : ℝ := c ^ 2 + d ^ 2
    D = (2 : ℝ) ^ ((0 : ℤ) + 2) ∧
    let Dhat2 : ℝ := (1 + u) * (c ^ 2 * (1 + u) + d ^ 2 * (1 + 0))
    let Dhat3 : ℝ := (1 + u) * ((1 + u) * (c ^ 2 * (1 + u) + d ^ 2 * (1 + u)))
    6 * u < |Dhat2 - D| ∧ 12 * u < |Dhat3 - D| ∧ 6 * u < |Dhat3 - D| := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have h : |(1 + u) * (2 ^ 2 * (1 + u) + 0 ^ 2 * (1 + 0)) - (2 ^ 2 + 0 ^ 2)| =
        8 * u + 4 * u ^ 2 := by
      rw [show (1 + u) * (2 ^ 2 * (1 + u) + 0 ^ 2 * (1 + 0)) - (2 ^ 2 + 0 ^ 2) =
            8 * u + 4 * u ^ 2 by ring, abs_of_pos (by positivity)]
    rw [h]; nlinarith [sq_nonneg u]
  · have h : |(1 + u) * ((1 + u) * (2 ^ 2 * (1 + u) + 0 ^ 2 * (1 + u))) - (2 ^ 2 + 0 ^ 2)| =
        12 * u + 12 * u ^ 2 + 4 * u ^ 3 := by
      rw [show (1 + u) * ((1 + u) * (2 ^ 2 * (1 + u) + 0 ^ 2 * (1 + u))) - (2 ^ 2 + 0 ^ 2) =
            12 * u + 12 * u ^ 2 + 4 * u ^ 3 by ring, abs_of_pos (by positivity)]
    rw [h]; nlinarith [sq_nonneg u]
  · have h : |(1 + u) * ((1 + u) * (2 ^ 2 * (1 + u) + 0 ^ 2 * (1 + u))) - (2 ^ 2 + 0 ^ 2)| =
        12 * u + 12 * u ^ 2 + 4 * u ^ 3 := by
      rw [show (1 + u) * ((1 + u) * (2 ^ 2 * (1 + u) + 0 ^ 2 * (1 + u))) - (2 ^ 2 + 0 ^ 2) =
            12 * u + 12 * u ^ 2 + 4 * u ^ 3 by ring, abs_of_pos (by positivity)]
    rw [h]; nlinarith [sq_nonneg u]

/-! ## 2. Elementary Size-Reduction Matrices, Adjacent Swaps, and Exact `g(q)` -/

/-- Elementary unimodular transvection `U = I - q E_{ij}`. -/
def elemTrans (s : ℕ) (i j : Fin s) (q : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - (if a = i ∧ b = j then q else 0)

/-- Adjacent transposition matrix `S_k` swapping indices `k` and `k + 1`. -/
def swapMat (s : ℕ) (k : Fin s) (hk : k.val + 1 < s) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun a b => if a = Equiv.swap k ⟨k.val + 1, hk⟩ b then 1 else 0

/-- Exact squared spectral norm `g(q) = 1 + q²/2 + |q| √(q² + 4)/2` of `I - q E_{ij}` (`i ≠ j`). -/
def gAmp (q : ℝ) : ℝ :=
  1 + q ^ 2 / 2 + |q| * Real.sqrt (q ^ 2 + 4) / 2

lemma gAmp_ge_one (q : ℝ) : 1 ≤ gAmp q := by
  unfold gAmp
  have h1 : 0 ≤ q ^ 2 / 2 := by positivity
  have h2 : 0 ≤ |q| * Real.sqrt (q ^ 2 + 4) / 2 := by positivity
  linarith

lemma gAmp_nonneg (q : ℝ) : 0 ≤ gAmp q := by linarith [gAmp_ge_one q]

lemma gAmp_ge_sq_add_one (q : ℝ) : q ^ 2 + 1 ≤ gAmp q := by
  unfold gAmp
  have hsq : |q| ≤ Real.sqrt (q ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs q]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmul : q ^ 2 ≤ |q| * Real.sqrt (q ^ 2 + 4) := by
    calc q ^ 2 = |q| * |q| := by rw [← sq, sq_abs]
      _ ≤ |q| * Real.sqrt (q ^ 2 + 4) := mul_le_mul_of_nonneg_left hsq (abs_nonneg q)
  linarith

lemma gAmp_le_sq_add_two (q : ℝ) : gAmp q ≤ q ^ 2 + 2 := by
  unfold gAmp
  have hsq : (|q| * Real.sqrt (q ^ 2 + 4)) ^ 2 ≤ (q ^ 2 + 2) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg q]
  have hle : |q| * Real.sqrt (q ^ 2 + 4) ≤ q ^ 2 + 2 :=
    le_of_sq_le_sq hsq (by positivity)
  linarith

lemma gAmp_mono_abs {q₁ q₂ : ℝ} (h : |q₁| ≤ |q₂|) : gAmp q₁ ≤ gAmp q₂ := by
  unfold gAmp
  have hsq : q₁ ^ 2 ≤ q₂ ^ 2 := by
    rw [← sq_abs q₁, ← sq_abs q₂]
    exact pow_le_pow_left₀ (abs_nonneg q₁) h 2
  have hsqrt : Real.sqrt (q₁ ^ 2 + 4) ≤ Real.sqrt (q₂ ^ 2 + 4) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul : |q₁| * Real.sqrt (q₁ ^ 2 + 4) ≤ |q₂| * Real.sqrt (q₂ ^ 2 + 4) :=
    mul_le_mul h hsqrt (Real.sqrt_nonneg _) (abs_nonneg q₂)
  linarith

lemma elemTrans_mul_neg {s : ℕ} {i j : Fin s} (hij : i ≠ j) (q : ℝ) :
    elemTrans s i j q * elemTrans s i j (-q) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrew : ∀ k : Fin s,
      elemTrans s i j q a k * elemTrans s i j (-q) k b =
        (if a = k then (1 : ℝ) else 0) * (if k = b then 1 else 0) -
          (if a = k then (1 : ℝ) else 0) * (if k = i ∧ b = j then -q else 0) -
          (if a = i ∧ k = j then q else 0) * (if k = b then 1 else 0) +
          (if a = i ∧ k = j then q else 0) * (if k = i ∧ b = j then -q else 0) := by
    intro k; simp only [elemTrans, Matrix.of_apply]; ring
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ k : Fin s, (if a = k then (1 : ℝ) else 0) * (if k = b then 1 else 0)) =
      if a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have h2 : (∑ k : Fin s, (if a = k then (1 : ℝ) else 0) * (if k = i ∧ b = j then -q else 0)) =
      if a = i ∧ b = j then -q else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have h3 : (∑ k : Fin s, (if a = i ∧ k = j then q else 0) * (if k = b then 1 else 0)) =
      if a = i ∧ b = j then q else 0 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hk; simp [hk]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have h4 : (∑ k : Fin s, (if a = i ∧ k = j then q else 0) * (if k = i ∧ b = j then -q else 0)) =
      0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = j
    · subst hk; simp [hij.symm]
    · simp [hk]
  rw [h1, h2, h3, h4]
  by_cases h : a = i ∧ b = j <;> simp [h]

lemma elemTrans_mulVec {s : ℕ} {i j : Fin s} (q : ℝ) (v : Fin s → ℝ) (a : Fin s) :
    ((elemTrans s i j q).mulVec v) a = v a - if a = i then q * v j else 0 := by
  simp only [Matrix.mulVec, dotProduct, elemTrans, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · by_cases hai : a = i
    · subst hai
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · simp [hai]

private lemma gAmp_quad_le (q x y : ℝ) :
    (x - q * y) ^ 2 + y ^ 2 ≤ gAmp q * (x ^ 2 + y ^ 2) := by
  set a : ℝ := gAmp q - 1
  set b : ℝ := gAmp q - 1 - q ^ 2
  have ha_eq : a = (q ^ 2 + |q| * Real.sqrt (q ^ 2 + 4)) / 2 := by dsimp [a, gAmp]; ring
  have hb_eq : b = (|q| * Real.sqrt (q ^ 2 + 4) - q ^ 2) / 2 := by dsimp [b, gAmp]; ring
  have hprod : a * b = q ^ 2 := by
    rw [ha_eq, hb_eq]
    have hsq : (|q| * Real.sqrt (q ^ 2 + 4)) ^ 2 = q ^ 2 * (q ^ 2 + 4) := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    nlinarith
  have ha_nn : 0 ≤ a := by linarith [gAmp_ge_one q]
  have hb_nn : 0 ≤ b := by linarith [gAmp_ge_sq_add_one q]
  have hsq_nn : 0 ≤ (Real.sqrt a * x + (if 0 ≤ q then (1 : ℝ) else -1) * Real.sqrt b * y) ^ 2 :=
    sq_nonneg _
  have hsign : (if 0 ≤ q then (1 : ℝ) else -1) * |q| = q := by
    split_ifs with hq
    · rw [one_mul, abs_of_nonneg hq]
    · rw [neg_one_mul, abs_of_neg (not_le.mp hq), neg_neg]
  have hsqrt_prod : Real.sqrt a * Real.sqrt b = |q| := by
    rw [← Real.sqrt_mul ha_nn, hprod, Real.sqrt_sq_eq_abs]
  have hsign_sq : (if 0 ≤ q then (1 : ℝ) else -1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  have hexp : (Real.sqrt a * x + (if 0 ≤ q then (1 : ℝ) else -1) * Real.sqrt b * y) ^ 2 =
      a * x ^ 2 + 2 * q * x * y + b * y ^ 2 := by
    rw [add_sq, mul_pow, mul_pow, mul_pow, hsign_sq,
      Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    have hmid : 2 * (Real.sqrt a * x) * ((if 0 ≤ q then (1 : ℝ) else -1) * Real.sqrt b * y) =
        2 * ((if 0 ≤ q then (1 : ℝ) else -1) * (Real.sqrt a * Real.sqrt b)) * x * y := by ring
    rw [hmid, hsqrt_prod, hsign]
    ring
  rw [hexp] at hsq_nn
  dsimp [a, b] at hsq_nn
  linarith

/-- **Exact operator norm of `I - q E_{ij}` (`i ≠ j`)**:
    `‖I - q E_{ij}‖₂² = g(q) = 1 + q²/2 + |q| √(q² + 4)/2`. -/
theorem opNorm2_sq_elemTrans {s : ℕ} {i j : Fin s} (hij : i ≠ j) (q : ℝ) :
    (opNorm2 (elemTrans s i j q)) ^ 2 = gAmp q := by
  set U := elemTrans s i j q
  have hnorm_diff : ∀ v : Fin s → ℝ,
      normSq (U.mulVec v) = normSq v + ((v i - q * v j) ^ 2 + v j ^ 2 - (v i ^ 2 + v j ^ 2)) := by
    intro v
    have hsplit : ∀ k : Fin s,
        (U.mulVec v k) ^ 2 - v k ^ 2 = if k = i then (v i - q * v j) ^ 2 - v i ^ 2 else 0 := by
      intro k
      rw [elemTrans_mulVec]
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have hsum : normSq (U.mulVec v) - normSq v = (v i - q * v j) ^ 2 - v i ^ 2 := by
      unfold normSq
      rw [← Finset.sum_sub_distrib]
      simp_rw [hsplit]
      simp
    linarith
  have hle : (opNorm2 U) ^ 2 ≤ gAmp q := by
    have hop : opNorm2 U ≤ Real.sqrt (gAmp q) := by
      refine opNorm2_le_of_mulVec_sq (Real.sqrt_nonneg _) fun v => ?_
      rw [Real.sq_sqrt (gAmp_nonneg q), hnorm_diff v]
      have hpair : v i ^ 2 + v j ^ 2 ≤ normSq v := by
        have hsub : ({i, j} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
        have hle_s := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => sq_nonneg (v k))
        rw [Finset.sum_pair hij] at hle_s
        exact hle_s
      have hrest_nn : 0 ≤ normSq v - (v i ^ 2 + v j ^ 2) := by linarith
      have hg1 : 1 ≤ gAmp q := gAmp_ge_one q
      have hq := gAmp_quad_le q (v i) (v j)
      nlinarith
    calc (opNorm2 U) ^ 2
        ≤ (Real.sqrt (gAmp q)) ^ 2 := pow_le_pow_left₀ (opNorm2_nonneg U) hop 2
      _ = gAmp q := Real.sq_sqrt (gAmp_nonneg q)
  have hge : gAmp q ≤ (opNorm2 U) ^ 2 := by
    by_cases hq : q = 0
    · subst hq
      have hg0 : gAmp 0 = 1 := by simp [gAmp]
      rw [hg0]
      let ei : Fin s → ℝ := fun k => if k = i then 1 else 0
      have hei : normSq ei = 1 := by simp [normSq, ei]
      have hUi : normSq (U.mulVec ei) = 1 := by rw [hnorm_diff]; simp [ei, hei]
      have hw := opNorm2_sq_ge_of_witness U (v := ei) (by linarith)
      rw [hUi, hei, div_one] at hw
      exact hw
    · set a : ℝ := gAmp q - 1
      set b : ℝ := gAmp q - 1 - q ^ 2
      have ha_eq : a = (q ^ 2 + |q| * Real.sqrt (q ^ 2 + 4)) / 2 := by dsimp [a, gAmp]; ring
      have hb_eq : b = (|q| * Real.sqrt (q ^ 2 + 4) - q ^ 2) / 2 := by dsimp [b, gAmp]; ring
      have hprod : a * b = q ^ 2 := by
        rw [ha_eq, hb_eq]
        have hsq : (|q| * Real.sqrt (q ^ 2 + 4)) ^ 2 = q ^ 2 * (q ^ 2 + 4) := by
          rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
        nlinarith
      have ha_pos : 0 < a := by
        have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
        rw [ha_eq]; positivity
      have hb_pos : 0 < b := by
        have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
        have : a * b = q ^ 2 := hprod
        nlinarith [gAmp_ge_sq_add_one q]
      set sgn : ℝ := if 0 ≤ q then 1 else -1
      have hsign : sgn * |q| = q := by
        dsimp [sgn]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]
      have hsign_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      set x : ℝ := Real.sqrt b
      set y : ℝ := -sgn * Real.sqrt a
      let v : Fin s → ℝ := fun k => if k = i then x else if k = j then y else 0
      have hv_norm : normSq v = a + b := by
        have hsub : ∀ k : Fin s, k ∉ ({i, j} : Finset (Fin s)) → (v k) ^ 2 = 0 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [v, hk.1, hk.2]
        unfold normSq
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin s)))
          (fun k _ hk => hsub k hk), Finset.sum_pair hij]
        have hvi : v i = x := by simp [v]
        have hvj : v j = y := by simp [v, hij.symm]
        rw [hvi, hvj]
        dsimp [x, y]
        rw [mul_pow, neg_sq, hsign_sq, one_mul, Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le]
        ring
      have hvi : v i = x := by simp [v]
      have hvj : v j = y := by simp [v, hij.symm]
      have hxy : x ^ 2 + y ^ 2 = a + b := by
        dsimp [x, y]
        rw [mul_pow, neg_sq, hsign_sq, one_mul, Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le]
        ring
      have hzero : Real.sqrt a * x + sgn * Real.sqrt b * y = 0 := by
        dsimp [x, y]
        rw [show Real.sqrt a * Real.sqrt b + sgn * Real.sqrt b * (-sgn * Real.sqrt a) =
              Real.sqrt a * Real.sqrt b * (1 - sgn ^ 2) by ring, hsign_sq]
        ring
      have hquad_eq : (x - q * y) ^ 2 + y ^ 2 = gAmp q * (a + b) := by
        have hsqrt_prod : Real.sqrt a * Real.sqrt b = |q| := by
          rw [← Real.sqrt_mul ha_pos.le, hprod, Real.sqrt_sq_eq_abs]
        have hexp : (Real.sqrt a * x + sgn * Real.sqrt b * y) ^ 2 =
            a * x ^ 2 + 2 * q * x * y + b * y ^ 2 := by
          rw [add_sq, mul_pow, mul_pow, mul_pow, hsign_sq,
            Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le]
          have hmid : 2 * (Real.sqrt a * x) * (sgn * Real.sqrt b * y) =
              2 * (sgn * (Real.sqrt a * Real.sqrt b)) * x * y := by ring
          rw [hmid, hsqrt_prod, hsign]; ring
        rw [hzero] at hexp
        have hqg : (x - q * y) ^ 2 + y ^ 2 = gAmp q * (x ^ 2 + y ^ 2) := by
          dsimp [a, b] at hexp; linarith
        rwa [hxy] at hqg
      have hUv : normSq (U.mulVec v) = gAmp q * (a + b) := by
        rw [hnorm_diff v, hvi, hvj, hv_norm, hxy, hquad_eq]
        ring
      have hw := opNorm2_sq_ge_of_witness U (v := v) (by rw [hv_norm]; linarith)
      rw [hUv, hv_norm, mul_div_cancel_right₀ _ (by linarith)] at hw
      exact hw
  exact le_antisymm hle hge

lemma swapMat_mulVec {s : ℕ} (k : Fin s) (hk : k.val + 1 < s) (v : Fin s → ℝ) (a : Fin s) :
    ((swapMat s k hk).mulVec v) a = v (Equiv.swap k ⟨k.val + 1, hk⟩ a) := by
  simp only [Matrix.mulVec, dotProduct, swapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap k ⟨k.val + 1, hk⟩ a)]
  · simp
  · intro b _ hb
    have hne : a ≠ Equiv.swap k ⟨k.val + 1, hk⟩ b := by
      intro h; apply hb
      rw [h, Equiv.swap_apply_self]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma normSq_swapMat_mulVec {s : ℕ} (k : Fin s) (hk : k.val + 1 < s) (v : Fin s → ℝ) :
    normSq ((swapMat s k hk).mulVec v) = normSq v := by
  unfold normSq
  simp_rw [swapMat_mulVec]
  exact Equiv.sum_comp (Equiv.swap k ⟨k.val + 1, hk⟩) (fun i => (v i) ^ 2)

lemma swapMat_transpose {s : ℕ} (k : Fin s) (hk : k.val + 1 < s) :
    (swapMat s k hk)ᵀ = swapMat s k hk := by
  ext a b
  simp only [Matrix.transpose_apply, swapMat, Matrix.of_apply]
  have : b = Equiv.swap k ⟨k.val + 1, hk⟩ a ↔ a = Equiv.swap k ⟨k.val + 1, hk⟩ b := by
    constructor <;> rintro rfl <;> simp
  simp [this]

/-- **Adjacent swaps have unit spectral norm**: `‖S_k‖₂ = 1` and `‖S_k‖₂² = 1`. -/
theorem opNorm2_swapMat {s : ℕ} (k : Fin s) (hk : k.val + 1 < s) :
    opNorm2 (swapMat s k hk) = 1 ∧ (opNorm2 (swapMat s k hk)) ^ 2 = 1 := by
  have hle : opNorm2 (swapMat s k hk) ≤ 1 :=
    opNorm2_le_of_mulVec_sq (by norm_num) fun v => by rw [normSq_swapMat_mulVec]; ring_nf; rfl
  let ek : Fin s → ℝ := fun i => if i = k then 1 else 0
  have hek : normSq ek = 1 := by simp [normSq, ek]
  have hge_sq := opNorm2_sq_ge_of_witness (swapMat s k hk) (v := ek) (by linarith)
  rw [normSq_swapMat_mulVec, hek, div_one] at hge_sq
  have hge : 1 ≤ opNorm2 (swapMat s k hk) := by
    nlinarith [opNorm2_nonneg (swapMat s k hk)]
  have heq : opNorm2 (swapMat s k hk) = 1 := le_antisymm hle hge
  exact ⟨heq, by rw [heq]; norm_num⟩

/-! ## 3. Sharp Uniform Quotient Bound `Q_s` from `LDLᵀ` Diagonal Bounds -/

/-- Diagonal-to-column-norm factor `B_s = (s + 3) / 4`. -/
def Bs (s : ℕ) : ℝ :=
  ((s : ℝ) + 3) / 4

/-- Uniform integer quotient bound `Q_s = ⌊√(B_s · 2^{M_y + m_y}) + 1/2⌋`. -/
def Qs (s M_y m_y : ℕ) : ℕ :=
  ⌊Real.sqrt (Bs s * (2 : ℝ) ^ (M_y + m_y)) + 1 / 2⌋₊

/-- Uniform elementary size-reduction amplification `g_step = g(Q_s)`. -/
def gStepExact (s M_y m_y : ℕ) : ℝ :=
  gAmp (Qs s M_y m_y)

private lemma diag_eq_ldlt_sum {s : ℕ} {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (i : Fin s) :
    Y i i = ∑ k : Fin s, (L i k) ^ 2 * d k := by
  let ei : Fin s → ℝ := fun a => if a = i then 1 else 0
  have h1 : quadForm Y ei = Y i i := by simp [quadForm, ei]
  have h2 : quadForm Y ei = ∑ k : Fin s, d k * ((Lᵀ.mulVec ei) k) ^ 2 := by
    rw [quadForm_eq_dotProduct_mulVec, hY, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    unfold dotProduct
    refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_diagonal]; ring
  rw [← h1, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hLk : (Lᵀ.mulVec ei) k = L i k := by
    simp [Matrix.mulVec, dotProduct, ei]
  rw [hLk]; ring

/-- From `Y = L diag(d) Lᵀ`, size-reduction `|L_{ik}| ≤ 1/2` (`k < i`), and `0 ≤ d_k ≤ 2^{M_y}`,
    every diagonal entry satisfies `Y_{ii} ≤ B_s · 2^{M_y}` with `B_s = (s + 3) / 4`. -/
theorem diag_le_Bs_mul_pow {s M_y : ℕ} {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (hL : IsSizeReducedLower L)
    (hd_nn : ∀ k : Fin s, 0 ≤ d k) (hd_hi : ∀ k : Fin s, d k ≤ (2 : ℝ) ^ M_y) (i : Fin s) :
    Y i i ≤ Bs s * (2 : ℝ) ^ M_y := by
  rw [diag_eq_ldlt_sum hY i]
  have hsum : ∑ k : Fin s, (L i k) ^ 2 * d k ≤
      (2 : ℝ) ^ M_y * (1 + (i.val : ℝ) / 4) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k => (L i k) ^ 2 * d k) (Finset.mem_univ i)]
    have hdiag : (L i i) ^ 2 * d i ≤ (2 : ℝ) ^ M_y := by
      rw [hL.1.1 i]; simpa using hd_hi i
    have hoff : ∑ k ∈ Finset.univ.erase i, (L i k) ^ 2 * d k ≤
        (i.val : ℝ) * ((1 / 4 : ℝ) * (2 : ℝ) ^ M_y) := by
      calc ∑ k ∈ Finset.univ.erase i, (L i k) ^ 2 * d k
          ≤ ∑ k ∈ Finset.univ.erase i, if k < i then (1 / 4 : ℝ) * (2 : ℝ) ^ M_y else 0 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hne : k ≠ i := Finset.ne_of_mem_erase hk
            by_cases hki : k < i
            · simp only [hki, ite_true]
              have hmu : (L i k) ^ 2 ≤ (1 / 4 : ℝ) := by
                rw [← sq_abs (L i k)]
                have := pow_le_pow_left₀ (abs_nonneg _) (hL.2 i k hki) 2
                linarith
              exact mul_le_mul hmu (hd_hi k) (hd_nn k) (by norm_num)
            · have hik : i < k := lt_of_le_of_ne (not_lt.mp hki) (Ne.symm hne)
              simp [hki, hL.1.2 i k hik]
        _ = ∑ k ∈ Finset.univ.filter (fun k : Fin s => k < i),
              (1 / 4 : ℝ) * (2 : ℝ) ^ M_y := by
            rw [← Finset.sum_filter]
            congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
              true_and, and_true]
            exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
        _ = ((Finset.univ.filter (fun k : Fin s => k < i)).card : ℝ) *
              ((1 / 4 : ℝ) * (2 : ℝ) ^ M_y) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (i.val : ℝ) * ((1 / 4 : ℝ) * (2 : ℝ) ^ M_y) := by
            have hcard : (Finset.univ.filter (fun k : Fin s => k < i)).card ≤ i.val := by
              have hbij : (Finset.univ.filter (fun k : Fin s => k < i)).card =
                  (Finset.range i.val).card := by
                refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
                · intro k hk
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                  exact Finset.mem_range.mpr (Fin.lt_def.mp hk)
                · intro a _ b _ h; exact Fin.ext h
                · intro n hn
                  rw [Finset.mem_range] at hn
                  exact ⟨⟨n, lt_trans hn i.isLt⟩, by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact hn, rfl⟩
              rw [hbij, Finset.card_range]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    linarith
  have hi_le : (i.val : ℝ) ≤ (s : ℝ) - 1 := by
    have : i.val + 1 ≤ s := i.isLt
    have : (i.val : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast this
    linarith
  have hBs : 1 + (i.val : ℝ) / 4 ≤ Bs s := by unfold Bs; linarith
  exact hsum.trans (by
    rw [mul_comm (Bs s)]
    exact mul_le_mul_of_nonneg_left hBs (by positivity))

/-- From `Y = L diag(d) Lᵀ`, `d_k ≥ 0`, `Y_{ii} ≤ B_s · 2^{M_y}`, and `d_j ≥ 2^{-m_y}`,
    every entry `L_{ij}` satisfies `|L_{ij}| ≤ √(B_s · 2^{M_y + m_y})`. -/
theorem mu_abs_le_of_diag_bound {s M_y m_y : ℕ}
    {Y L : Matrix (Fin s) (Fin s) ℝ} {d : Fin s → ℝ}
    (hY : IsLDLT Y L d) (hd_nn : ∀ k : Fin s, 0 ≤ d k)
    (i j : Fin s) (hYii : Y i i ≤ Bs s * (2 : ℝ) ^ M_y)
    (hdj : (2 : ℝ) ^ (-(m_y : ℤ)) ≤ d j) :
    |L i j| ≤ Real.sqrt (Bs s * (2 : ℝ) ^ (M_y + m_y)) := by
  have hterm : (L i j) ^ 2 * d j ≤ Y i i := by
    rw [diag_eq_ldlt_sum hY i]
    exact Finset.single_le_sum (f := fun k : Fin s => (L i k) ^ 2 * d k)
      (fun k _ => mul_nonneg (sq_nonneg _) (hd_nn k)) (Finset.mem_univ j)
  have hmul : (L i j) ^ 2 * (2 : ℝ) ^ (-(m_y : ℤ)) ≤ Bs s * (2 : ℝ) ^ M_y :=
    (mul_le_mul_of_nonneg_left hdj (sq_nonneg _)).trans (hterm.trans hYii)
  have hsq : (L i j) ^ 2 ≤ Bs s * (2 : ℝ) ^ (M_y + m_y) := by
    have hstep := mul_le_mul_of_nonneg_right hmul (show 0 ≤ (2 : ℝ) ^ m_y by positivity)
    have hinv : (2 : ℝ) ^ (-(m_y : ℤ)) * (2 : ℝ) ^ m_y = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hpow : (2 : ℝ) ^ M_y * (2 : ℝ) ^ m_y = (2 : ℝ) ^ (M_y + m_y) := (pow_add _ _ _).symm
    linarith [show (L i j) ^ 2 * (2 : ℝ) ^ (-(m_y : ℤ)) * (2 : ℝ) ^ m_y = (L i j) ^ 2 by
      rw [mul_assoc, hinv, mul_one],
      show Bs s * (2 : ℝ) ^ M_y * (2 : ℝ) ^ m_y = Bs s * (2 : ℝ) ^ (M_y + m_y) by
        rw [mul_assoc, hpow]]
  rw [← Real.sqrt_sq_eq_abs (L i j)]
  exact Real.sqrt_le_sqrt hsq

/-- Nearest-integer rounding `q = ⌊μ + 1/2⌋` satisfies `|q| ≤ Q_s` whenever
    `|μ| ≤ √(B_s · 2^{M_y + m_y})`. -/
theorem nearestInt_abs_le_Qs {s M_y m_y : ℕ} {μ : ℝ}
    (hμ : |μ| ≤ Real.sqrt (Bs s * (2 : ℝ) ^ (M_y + m_y))) :
    |(⌊μ + 1 / 2⌋ : ℝ)| ≤ (Qs s M_y m_y : ℝ) := by
  set q : ℤ := ⌊μ + 1 / 2⌋
  have hlo : μ + 1 / 2 - 1 < (q : ℝ) := Int.sub_one_lt_floor (μ + 1 / 2)
  have hhi : (q : ℝ) ≤ μ + 1 / 2 := Int.floor_le (μ + 1 / 2)
  have hq_abs : |(q : ℝ)| ≤ |μ| + 1 / 2 := abs_le.mpr
    ⟨by linarith [(abs_le.mp hμ).1, neg_abs_le μ],
     by linarith [(abs_le.mp hμ).2, le_abs_self μ]⟩
  have hbound : |(q : ℝ)| ≤ Real.sqrt (Bs s * (2 : ℝ) ^ (M_y + m_y)) + 1 / 2 :=
    hq_abs.trans (by linarith)
  have hnat_eq : (q.natAbs : ℝ) = |(q : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hnat : q.natAbs ≤ Qs s M_y m_y := by
    unfold Qs
    refine Nat.le_floor ?_
    rw [hnat_eq]
    exact hbound
  have hcast : (q.natAbs : ℝ) ≤ (Qs s M_y m_y : ℝ) := by exact_mod_cast hnat
  rwa [hnat_eq] at hcast

theorem opNorm2_sq_elemTrans_le_gStepExact {s M_y m_y : ℕ} {i j : Fin s} (hij : i ≠ j)
    {q : ℝ} (hq : |q| ≤ (Qs s M_y m_y : ℝ)) :
    (opNorm2 (elemTrans s i j q)) ^ 2 ≤ gStepExact s M_y m_y := by
  rw [opNorm2_sq_elemTrans hij q]
  unfold gStepExact
  refine gAmp_mono_abs ?_
  have hnn : (0 : ℝ) ≤ (Qs s M_y m_y : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg hnn]
  exact hq

/-! ## 4. Concrete Rounded Congruence Steps (No Abstract `hrec`) -/

/-- Entrywise rounding-error specification: every entry is perturbed by at most `δ_op`. -/
def entrywiseRoundErr {s : ℕ} (δ_op : ℝ)
    (roundOp : Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∀ (A : Matrix (Fin s) (Fin s) ℝ) (i j : Fin s), |roundOp A i j - A i j| ≤ δ_op

/-- Concrete scalar rounding to the nearest integer multiple of `δ_op`. -/
def roundToQuantum (δ_op : ℝ) (x : ℝ) : ℝ :=
  δ_op * (⌊x / δ_op + 1 / 2⌋ : ℝ)

/-- Concrete entrywise matrix rounding to the nearest integer multiple of `δ_op`. -/
def roundMatQuantum {s : ℕ} (δ_op : ℝ) (A : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => roundToQuantum δ_op (A i j)

/-- Satisfiability witness: `roundMatQuantum δ_op` satisfies `entrywiseRoundErr δ_op`
    (in fact with error `≤ δ_op / 2`) for every `δ_op > 0`. -/
theorem roundMatQuantum_satisfies_entrywiseRoundErr {s : ℕ} {δ_op : ℝ} (hδ : 0 < δ_op) :
    entrywiseRoundErr δ_op (roundMatQuantum (s := s) δ_op) := by
  intro A i j
  simp only [roundMatQuantum, Matrix.of_apply, roundToQuantum]
  set x := A i j
  have h1 : x / δ_op - 1 / 2 < (⌊x / δ_op + 1 / 2⌋ : ℝ) := by
    have := Int.sub_one_lt_floor (x / δ_op + 1 / 2); linarith
  have h2 : (⌊x / δ_op + 1 / 2⌋ : ℝ) ≤ x / δ_op + 1 / 2 := Int.floor_le _
  have habs : |(⌊x / δ_op + 1 / 2⌋ : ℝ) - x / δ_op| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hrew : δ_op * (⌊x / δ_op + 1 / 2⌋ : ℝ) - x =
      δ_op * ((⌊x / δ_op + 1 / 2⌋ : ℝ) - x / δ_op) := by
    field_simp [hδ.ne']
  rw [hrew, abs_mul, abs_of_pos hδ]
  calc δ_op * |(⌊x / δ_op + 1 / 2⌋ : ℝ) - x / δ_op|
      ≤ δ_op * (1 / 2) := mul_le_mul_of_nonneg_left habs hδ.le
    _ ≤ δ_op := by linarith

/-- **Direct single-step congruence drift bound** (zero abstract recurrence assumptions):
    if `Ŷ' = roundOp (Uᵀ Ŷ U)` and `Y' = Uᵀ Y U` with `‖U‖₂² ≤ G` and entrywise rounding
    error `≤ δ_op`, then `‖Ŷ' - Y'‖₂ ≤ G ‖Ŷ - Y‖₂ + s · δ_op`. -/
theorem rounded_congruence_step_drift {s : ℕ}
    (U Yhat Yexact : Matrix (Fin s) (Fin s) ℝ)
    (roundOp : Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ)
    {G δ_op : ℝ} (hδ : 0 ≤ δ_op)
    (hU : (opNorm2 U) ^ 2 ≤ G)
    (hround : entrywiseRoundErr δ_op roundOp) :
    opNorm2 (roundOp (Uᵀ * Yhat * U) - Uᵀ * Yexact * U) ≤
      G * opNorm2 (Yhat - Yexact) + (s : ℝ) * δ_op := by
  set Mhat := Uᵀ * Yhat * U
  set Mex := Uᵀ * Yexact * U
  have hsplit : roundOp Mhat - Mex = (Mhat - Mex) + (roundOp Mhat - Mhat) := by abel
  have hdiff : Mhat - Mex = Uᵀ * (Yhat - Yexact) * U := by
    dsimp [Mhat, Mex]; simp [Matrix.mul_sub, Matrix.sub_mul]
  have hprop : opNorm2 (Mhat - Mex) ≤ G * opNorm2 (Yhat - Yexact) := by
    rw [hdiff]
    exact (opNorm2_congruence_le U (Yhat - Yexact)).trans
      (mul_le_mul_of_nonneg_right hU (opNorm2_nonneg _))
  have hloc : opNorm2 (roundOp Mhat - Mhat) ≤ (s : ℝ) * δ_op :=
    opNorm2_le_s_mul_entry _ hδ (fun i j => hround Mhat i j)
  rw [hsplit]
  exact (opNorm2_add_le _ _).trans (add_le_add hprop hloc)

/-- **Concrete rounded size-reduction step drift bound**:
    for `U = I - q E_{ij}` (`i ≠ j`, `|q| ≤ Q_s`) and Step-3 rounding quantum
    `δ_op = 2^{M_y + 2} · η₃(u)`,
    `‖Ŷ' - Uᵀ Y U‖₂ ≤ g(Q_s) ‖Ŷ - Y‖₂ + s · 2^{M_y + 2} · η₃(u)`. -/
theorem rounded_size_reduction_step_drift {s M_y m_y : ℕ}
    {i j : Fin s} (hij : i ≠ j) {q u : ℝ} (hu : 0 ≤ u)
    (hq : |q| ≤ (Qs s M_y m_y : ℝ))
    (Yhat Yexact : Matrix (Fin s) (Fin s) ℝ)
    (roundOp : Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ)
    (hround : entrywiseRoundErr ((2 : ℝ) ^ (M_y + 2) * eta 3 u) roundOp) :
    let U := elemTrans s i j q
    opNorm2 (roundOp (Uᵀ * Yhat * U) - Uᵀ * Yexact * U) ≤
      gStepExact s M_y m_y * opNorm2 (Yhat - Yexact) +
        (s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 u) :=
  rounded_congruence_step_drift (elemTrans s i j q) Yhat Yexact roundOp
    (mul_nonneg (by positivity) (eta_nonneg hu))
    (opNorm2_sq_elemTrans_le_gStepExact hij hq) hround

/-- **Exact adjacent-swap congruence is an isometry in `‖·‖₂`** (zero rounding error). -/
theorem rounded_swap_step_drift {s : ℕ} (k : Fin s) (hk : k.val + 1 < s)
    (Yhat Yexact : Matrix (Fin s) (Fin s) ℝ) :
    let S := swapMat s k hk
    opNorm2 (Sᵀ * Yhat * S - Sᵀ * Yexact * S) = opNorm2 (Yhat - Yexact) := by
  intro S
  have hS : (opNorm2 S) ^ 2 = 1 := (opNorm2_swapMat k hk).2
  have hSS_base : S * S = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hmul : ∀ c : Fin s, S a c * S c b =
        if c = Equiv.swap k ⟨k.val + 1, hk⟩ a then
          (if c = Equiv.swap k ⟨k.val + 1, hk⟩ b then 1 else 0)
        else 0 := by
      intro c
      dsimp only [S]
      rw [swapMat, Matrix.of_apply, Matrix.of_apply]
      by_cases h1 : c = Equiv.swap k ⟨k.val + 1, hk⟩ a
      · have h1' : a = Equiv.swap k ⟨k.val + 1, hk⟩ c := by rw [h1, Equiv.swap_apply_self]
        rw [ite_eq_left h1', ite_eq_left h1, one_mul]
      · have h1' : a ≠ Equiv.swap k ⟨k.val + 1, hk⟩ c := by
          intro h; apply h1; rw [h, Equiv.swap_apply_self]
        rw [ite_eq_right h1', ite_eq_right h1, zero_mul]
    simp_rw [hmul]
    rw [Finset.sum_eq_single (Equiv.swap k ⟨k.val + 1, hk⟩ a)]
    · simp [(Equiv.swap k ⟨k.val + 1, hk⟩).injective.eq_iff]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS_sq : S * Sᵀ = 1 := by
    dsimp only [S]; rw [swapMat_transpose]; exact hSS_base
  have hdiff : Sᵀ * Yhat * S - Sᵀ * Yexact * S = Sᵀ * (Yhat - Yexact) * S := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  have hle : opNorm2 (Sᵀ * (Yhat - Yexact) * S) ≤ opNorm2 (Yhat - Yexact) := by
    have := opNorm2_congruence_le S (Yhat - Yexact)
    rwa [hS, one_mul] at this
  have hrev : Yhat - Yexact = S * (Sᵀ * (Yhat - Yexact) * S) * Sᵀ := by
    calc Yhat - Yexact
        = 1 * (Yhat - Yexact) * 1 := by simp
      _ = (S * Sᵀ) * (Yhat - Yexact) * (S * Sᵀ) := by rw [hS_sq]
      _ = S * (Sᵀ * (Yhat - Yexact) * S) * Sᵀ := by simp only [Matrix.mul_assoc]
  have hge : opNorm2 (Yhat - Yexact) ≤ opNorm2 (Sᵀ * (Yhat - Yexact) * S) := by
    have hS' : (opNorm2 Sᵀ) ^ 2 = 1 := by rwa [opNorm2_transpose]
    conv_lhs => rw [hrev]
    have := opNorm2_congruence_le Sᵀ (Sᵀ * (Yhat - Yexact) * S)
    simp only [Matrix.transpose_transpose] at this
    rwa [hS', one_mul] at this
  exact le_antisymm hle hge

/-- **Relative entrywise floating-point congruence step**:
    if `|flMat A i j - A i j| ≤ η₃(u) · |A i j|` and `|(Uᵀ Ŷ U)_{ij}| ≤ 2^{M_y + 2}`,
    then `‖flMat(Uᵀ Ŷ U) - Uᵀ Y U‖₂ ≤ g(Q_s) ‖Ŷ - Y‖₂ + s · 2^{M_y + 2} · η₃(u)`. -/
theorem rounded_rel_size_reduction_step_drift {s M_y m_y : ℕ}
    {i j : Fin s} (hij : i ≠ j) {q u : ℝ} (hu : 0 ≤ u)
    (hq : |q| ≤ (Qs s M_y m_y : ℝ))
    (Yhat Yexact : Matrix (Fin s) (Fin s) ℝ)
    (flMat : Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ)
    (hfl : ∀ A a b, |flMat A a b - A a b| ≤ eta 3 u * |A a b|)
    (hbound : ∀ a b, |((elemTrans s i j q)ᵀ * Yhat * elemTrans s i j q) a b| ≤ (2 : ℝ) ^ (M_y + 2)) :
    let U := elemTrans s i j q
    opNorm2 (flMat (Uᵀ * Yhat * U) - Uᵀ * Yexact * U) ≤
      gStepExact s M_y m_y * opNorm2 (Yhat - Yexact) +
        (s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 u) := by
  intro U
  set Mhat := Uᵀ * Yhat * U
  set Mex := Uᵀ * Yexact * U
  have hsplit : flMat Mhat - Mex = (Mhat - Mex) + (flMat Mhat - Mhat) := by abel
  have hdiff : Mhat - Mex = Uᵀ * (Yhat - Yexact) * U := by
    dsimp [Mhat, Mex]; simp [Matrix.mul_sub, Matrix.sub_mul]
  have hprop : opNorm2 (Mhat - Mex) ≤ gStepExact s M_y m_y * opNorm2 (Yhat - Yexact) := by
    rw [hdiff]
    exact (opNorm2_congruence_le U (Yhat - Yexact)).trans
      (mul_le_mul_of_nonneg_right (opNorm2_sq_elemTrans_le_gStepExact hij hq) (opNorm2_nonneg _))
  have hloc : opNorm2 (flMat Mhat - Mhat) ≤ (s : ℝ) * ((2 : ℝ) ^ (M_y + 2) * eta 3 u) := by
    refine opNorm2_le_s_mul_entry _ (mul_nonneg (by positivity) (eta_nonneg hu)) fun a b => ?_
    calc |flMat Mhat a b - Mhat a b|
        ≤ eta 3 u * |Mhat a b| := hfl Mhat a b
      _ ≤ eta 3 u * (2 : ℝ) ^ (M_y + 2) := mul_le_mul_of_nonneg_left (hbound a b) (eta_nonneg hu)
      _ = (2 : ℝ) ^ (M_y + 2) * eta 3 u := mul_comm _ _
  rw [hsplit]
  exact (opNorm2_add_le _ _).trans (add_le_add hprop hloc)

/-- Concrete composite multi-step update folding a list of `(U, roundOp)` elementary steps. -/
def runRoundedSteps {s : ℕ}
    (Y : Matrix (Fin s) (Fin s) ℝ) :
    List (Matrix (Fin s) (Fin s) ℝ × (Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ)) →
    Matrix (Fin s) (Fin s) ℝ
  | [] => Y
  | (U, rnd) :: rest => runRoundedSteps (rnd (Uᵀ * Y * U)) rest

/-- Corresponding exact congruence chain (zero rounding). -/
def runExactSteps {s : ℕ}
    (Y : Matrix (Fin s) (Fin s) ℝ) :
    List (Matrix (Fin s) (Fin s) ℝ × (Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ)) →
    Matrix (Fin s) (Fin s) ℝ
  | [] => Y
  | (U, _) :: rest => runExactSteps (Uᵀ * Y * U) rest

/-- **Composite step amplification rule**: multiplying elementary amplification factors
    `G_r` across a sequence of rounded congruence steps gives exact error propagation
    `(∏ G_r) · err₀ + ∑_r (∏_{j>r} G_j) · (s · δ_r)`. -/
theorem composite_rounded_step_drift {s : ℕ}
    (steps : List (Matrix (Fin s) (Fin s) ℝ ×
      (Matrix (Fin s) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ)))
    (G δ : ℕ → ℝ) (Yhat Yexact : Matrix (Fin s) (Fin s) ℝ)
    (hG : ∀ k, 0 ≤ G k) (hδ : ∀ k, 0 ≤ δ k)
    (hstep : ∀ k (hk : k < steps.length),
      (opNorm2 (steps[k].1)) ^ 2 ≤ G k ∧ entrywiseRoundErr (δ k) (steps[k].2)) :
    opNorm2 (runRoundedSteps Yhat steps - runExactSteps Yexact steps) ≤
      (∏ k ∈ Finset.range steps.length, G k) * opNorm2 (Yhat - Yexact) +
        ∑ k ∈ Finset.range steps.length,
          (∏ j ∈ Finset.Ioo k steps.length, G j) * ((s : ℝ) * δ k) := by
  induction steps generalizing Yhat Yexact G δ with
  | nil => simp [runRoundedSteps, runExactSteps]
  | cons hd tl ih =>
      rcases hd with ⟨U, rnd⟩
      simp only [runRoundedSteps, runExactSteps, List.length_cons]
      have h0 := hstep 0 (by simp only [List.length_cons]; omega)
      have hrest := ih (fun k => G (k + 1)) (fun k => δ (k + 1))
        (rnd (Uᵀ * Yhat * U)) (Uᵀ * Yexact * U)
        (fun k => hG (k + 1)) (fun k => hδ (k + 1))
        (fun k hk => hstep (k + 1) (by simp only [List.length_cons]; omega))
      have hd0 : opNorm2 (rnd (Uᵀ * Yhat * U) - Uᵀ * Yexact * U) ≤
          G 0 * opNorm2 (Yhat - Yexact) + (s : ℝ) * δ 0 :=
        rounded_congruence_step_drift U Yhat Yexact rnd (hδ 0) h0.1 h0.2
      have hprod_nn : 0 ≤ ∏ k ∈ Finset.range tl.length, G (k + 1) :=
        Finset.prod_nonneg fun k _ => hG (k + 1)
      have hcomb := hrest.trans (add_le_add
        (mul_le_mul_of_nonneg_left hd0 hprod_nn) le_rfl)
      have hprod_eq : (∏ k ∈ Finset.range tl.length, G (k + 1)) * G 0 =
          ∏ k ∈ Finset.range (tl.length + 1), G k := by
        rw [Finset.prod_range_succ' G tl.length, mul_comm]
      have hioo0 : ∏ k ∈ Finset.range tl.length, G (k + 1) =
          ∏ j ∈ Finset.Ioo 0 (tl.length + 1), G j := by
        refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        · intro a _ b _ h; omega
        · intro j hj; rw [Finset.mem_Ioo] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      have hsum_eq : (∑ k ∈ Finset.range tl.length,
            (∏ j ∈ Finset.Ioo k tl.length, G (j + 1)) * ((s : ℝ) * δ (k + 1))) +
          (∏ k ∈ Finset.range tl.length, G (k + 1)) * ((s : ℝ) * δ 0) =
          ∑ k ∈ Finset.range (tl.length + 1),
            (∏ j ∈ Finset.Ioo k (tl.length + 1), G j) * ((s : ℝ) * δ k) := by
        rw [Finset.sum_range_succ' _ tl.length, hioo0]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ioo] at hj ⊢; exact ⟨by omega, by omega⟩
        · intro a _ b _ h; omega
        · intro j hj; rw [Finset.mem_Ioo] at hj
          exact ⟨j - 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [mul_add, ← mul_assoc, hprod_eq] at hcomb
      have hrhs_eq :
          (∏ k ∈ Finset.range (tl.length + 1), G k) * opNorm2 (Yhat - Yexact) +
            (∏ k ∈ Finset.range tl.length, G (k + 1)) * ((s : ℝ) * δ 0) +
            ∑ k ∈ Finset.range tl.length,
              (∏ j ∈ Finset.Ioo k tl.length, G (j + 1)) * ((s : ℝ) * δ (k + 1)) =
          (∏ k ∈ Finset.range (tl.length + 1), G k) * opNorm2 (Yhat - Yexact) +
            ∑ k ∈ Finset.range (tl.length + 1),
              (∏ j ∈ Finset.Ioo k (tl.length + 1), G j) * ((s : ℝ) * δ k) := by
        rw [← hsum_eq]; ring
      exact hcomb.trans_eq hrhs_eq

/-! ## 5. Concrete Evaluations at `s = 16, m_y = 107, M_y = 123` -/

private lemma two_pow_230_eq :
    (2 : ℕ) ^ 230 = 1725436586697640946858688965569256363112777243042596638790631055949824 := by
  have h1 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have h2 : (8388608 : ℕ) ^ 2 = 70368744177664 := by norm_num
  have h3 : (70368744177664 : ℕ) ^ 5 =
      1725436586697640946858688965569256363112777243042596638790631055949824 := by norm_num
  calc (2 : ℕ) ^ 230 = ((2 ^ 23) ^ 2) ^ 5 := by simp only [← pow_mul]
    _ = 70368744177664 ^ 5 := by rw [h1, h2]
    _ = _ := h3

private lemma q16_lo_nat :
    (2 * 90530789164868073061846898690607240 - 1 : ℕ) ^ 2 ≤ 19 * 2 ^ 230 := by
  rw [two_pow_230_eq]; norm_num

private lemma q16_hi_nat :
    19 * 2 ^ 230 < (2 * 90530789164868073061846898690607240 + 1 : ℕ) ^ 2 := by
  rw [two_pow_230_eq]; norm_num

private lemma q16_sq_lo_nat :
    (2 : ℕ) ^ 232 ≤ 90530789164868073061846898690607240 ^ 2 + 1 := by
  rw [show (2 : ℕ) ^ 232 = 4 * 2 ^ 230 by rw [show 232 = 2 + 230 by omega, pow_add]; norm_num,
    two_pow_230_eq]
  norm_num

private lemma q16_sq_hi_nat :
    90530789164868073061846898690607240 ^ 2 + 2 ≤ (2 : ℕ) ^ 233 := by
  rw [show (2 : ℕ) ^ 233 = 8 * 2 ^ 230 by rw [show 233 = 3 + 230 by omega, pow_add]; norm_num,
    two_pow_230_eq]
  norm_num

/-- Exact integer quotient bound at `s = 16, M_y = 123, m_y = 107` (`B_16 = 19/4`). -/
theorem Qs_16_123_107_eq : Qs 16 123 107 = 90530789164868073061846898690607240 := by
  unfold Qs Bs
  rw [Nat.floor_eq_iff (by positivity)]
  have hcast_eq : ((16 : ℝ) + 3) / 4 * (2 : ℝ) ^ (123 + 107) =
      (((19 * 2 ^ 230 : ℕ) : ℝ)) / 4 := by
    rw [show (123 + 107 : ℕ) = 230 by omega, Nat.cast_mul, Nat.cast_pow]
    norm_num
  constructor
  · have hlo_r : (((2 * 90530789164868073061846898690607240 - 1 : ℕ) ^ 2 : ℕ) : ℝ) ≤
        (((19 * 2 ^ 230 : ℕ) : ℝ)) := Nat.cast_le.mpr q16_lo_nat
    have hq_pos : 1 ≤ 2 * 90530789164868073061846898690607240 := by omega
    have hsq_eq : ((90530789164868073061846898690607240 : ℝ) - 1 / 2) ^ 2 =
        (((2 * 90530789164868073061846898690607240 - 1 : ℕ) ^ 2 : ℕ) : ℝ) / 4 := by
      rw [Nat.cast_pow, Nat.cast_sub hq_pos, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    have hlo : (90530789164868073061846898690607240 : ℝ) - 1 / 2 ≤
        Real.sqrt (((16 : ℝ) + 3) / 4 * (2 : ℝ) ^ (123 + 107)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hsq_eq, hcast_eq]
      exact div_le_div_of_nonneg_right hlo_r (by norm_num)
    push_cast; linarith
  · have hhi_r : (((19 * 2 ^ 230 : ℕ) : ℝ)) <
        (((2 * 90530789164868073061846898690607240 + 1 : ℕ) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr q16_hi_nat
    have hsq_eq : ((90530789164868073061846898690607240 : ℝ) + 1 / 2) ^ 2 =
        (((2 * 90530789164868073061846898690607240 + 1 : ℕ) ^ 2 : ℕ) : ℝ) / 4 := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    have hhi : Real.sqrt (((16 : ℝ) + 3) / 4 * (2 : ℝ) ^ (123 + 107)) <
        (90530789164868073061846898690607240 : ℝ) + 1 / 2 := by
      refine (Real.sqrt_lt' (by positivity)).mpr ?_
      rw [hsq_eq, hcast_eq]
      exact div_lt_div_of_pos_right hhi_r (by norm_num)
    push_cast; linarith

/-- Sharp amplification bracket at `s = 16, M_y = 123, m_y = 107`:
    `2^{232} ≤ g_step ≤ 2^{233}`, proving `e_min = ⌈log₂(g_step)⌉ = 233`. -/
theorem gStepExact_16_123_107_bracket :
    (2 : ℝ) ^ 232 ≤ gStepExact 16 123 107 ∧ gStepExact 16 123 107 ≤ (2 : ℝ) ^ 233 := by
  unfold gStepExact
  rw [Qs_16_123_107_eq]
  constructor
  · have h1 := gAmp_ge_sq_add_one (90530789164868073061846898690607240 : ℝ)
    have h2 : (2 : ℝ) ^ 232 ≤ (90530789164868073061846898690607240 : ℝ) ^ 2 + 1 := by
      have h := Nat.cast_le (α := ℝ).mpr q16_sq_lo_nat
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
      simpa only [Nat.cast_ofNat] using h
    exact h2.trans (by simpa only [Nat.cast_ofNat] using h1)
  · have h1 := gAmp_le_sq_add_two (90530789164868073061846898690607240 : ℝ)
    have h2 : (90530789164868073061846898690607240 : ℝ) ^ 2 + 2 ≤ (2 : ℝ) ^ 233 := by
      have h := Nat.cast_le (α := ℝ).mpr q16_sq_hi_nat
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at h
      simpa only [Nat.cast_ofNat] using h
    rw [Nat.cast_ofNat]
    exact h1.trans h2

/-- Normalized diagonal case (`B_s = 1`, `Q = 2^{115}`): `2^{230} < g(2^{115}) ≤ 2^{231}`,
    proving `e_min = 231`. -/
theorem gAmp_norm_16_123_107_bracket :
    (2 : ℝ) ^ 230 < gAmp ((2 : ℝ) ^ 115) ∧ gAmp ((2 : ℝ) ^ 115) ≤ (2 : ℝ) ^ 231 := by
  have hsq : ((2 : ℝ) ^ 115) ^ 2 = (2 : ℝ) ^ 230 := by rw [← pow_mul]
  constructor
  · calc (2 : ℝ) ^ 230
        < (2 : ℝ) ^ 230 + 1 := lt_add_one _
      _ = ((2 : ℝ) ^ 115) ^ 2 + 1 := by rw [hsq]
      _ ≤ gAmp ((2 : ℝ) ^ 115) := gAmp_ge_sq_add_one _
  · have h1 := gAmp_le_sq_add_two ((2 : ℝ) ^ 115)
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ 230 := by
      have hn : (2 : ℕ) ≤ 2 ^ 230 := by norm_num
      have := Nat.cast_le (α := ℝ).mpr hn
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
    have h231 : (2 : ℝ) ^ 231 = (2 : ℝ) ^ 230 + (2 : ℝ) ^ 230 := by rw [pow_succ]; ring
    calc gAmp ((2 : ℝ) ^ 115)
        ≤ ((2 : ℝ) ^ 115) ^ 2 + 2 := h1
      _ = (2 : ℝ) ^ 230 + 2 := by rw [hsq]
      _ ≤ (2 : ℝ) ^ 230 + (2 : ℝ) ^ 230 := add_le_add le_rfl h2ge
      _ = (2 : ℝ) ^ 231 := h231.symm

end

end SiegelLLLFull
