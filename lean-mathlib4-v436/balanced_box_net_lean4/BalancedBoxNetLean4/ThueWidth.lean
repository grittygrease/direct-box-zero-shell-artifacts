import BalancedBoxNetLean4.ThetaExponent

namespace BalancedBoxNetLean4

/-!
# Thue Width of the Convolution Weight (Priority 6(b))

For `v₁ = (u, -k)` and `v₂ = (k, u)` in `Fin (2*a) → ℤ` we define the
convolution/Thue-width weight

  `thueWidth u k = 4 * ((∑ |v₁|)^2 + (∑ |v₂|)^2)`

so that each ordered column pair contributes `8` products and the total
coefficient is `E_conv = 8 s² = 32 a²` (`s = 2a`). We prove:

* exact identity `thueWidth = 8 A²` with `A = ∑_m (|u_m| + |k_m|)`;
* block decomposition `thueWidth = 8 ∑_m x_m² + 8 ∑_{m≠m'} x_m x_{m'}`
  with `x_m = |u_m| + |k_m|`;
* sharp upper bound `thueWidth ≤ 32 a² M_b²` (attained at `|u_m| = |k_m| = M_b`);
* arithmetic inequality `(32 a² - 28 a) M_b² ≤ 32 a² M_b²` for all `a : ℕ`.
-/

/-- `E_conv = 8 s²` with `s = 2a`. -/
def EConvCount (a : ℕ) : ℤ :=
  8 * (2 * (a : ℤ)) ^ 2

lemma EConvCount_eq_32a2 (a : ℕ) :
    EConvCount a = 32 * (a : ℤ) ^ 2 := by
  unfold EConvCount
  ring

lemma EConvCount_eq_8_sCols2 (a : ℕ) :
    EConvCount a = 8 * (sCols a) ^ 2 := by
  unfold EConvCount sCols
  ring

/-- Squared ℓ₁ norm of a length-`2a` vector. -/
def convSquareWeight {a : ℕ} (v : Fin (2 * a) → ℤ) : ℤ :=
  (∑ i : Fin (2 * a), |v i|) ^ 2

/-- Pair convolution weight of two length-`2a` vectors. -/
def convPairWeight {a : ℕ} (v w : Fin (2 * a) → ℤ) : ℤ :=
  (∑ i : Fin (2 * a), |v i|) * (∑ j : Fin (2 * a), |w j|)

lemma convSquareWeight_eq_convPairWeight_self {a : ℕ} (v : Fin (2 * a) → ℤ) :
    convSquareWeight v = convPairWeight v v := by
  unfold convSquareWeight convPairWeight
  rw [sq]

/-- The Thue width of `c(v)`: `4 * ((∑ |v₁|)^2 + (∑ |v₂|)^2)`. -/
def thueWidth {a : ℕ} (u k : Fin a → ℤ) : ℤ :=
  4 * (convSquareWeight (v1 u k) + convSquareWeight (v2 u k))

/-- Exact identity `thueWidth = 8 A²`, where `A = ∑_m (|u_m| + |k_m|)`. -/
lemma thueWidth_eq_eight_A2 {a : ℕ} (u k : Fin a → ℤ) :
    thueWidth u k = 8 * (∑ m : Fin a, (|u m| + |k m|)) ^ 2 := by
  unfold thueWidth convSquareWeight
  rw [sum_abs_v1, sum_abs_v2]
  have h2 : (∑ m : Fin a, (|k m| + |u m|)) =
      ∑ m : Fin a, (|u m| + |k m|) := by
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [h2]
  ring

/-- Block off-diagonal sum over `m ≠ m'` in `Fin a`. -/
def blockOffWeight {a : ℕ} (u k : Fin a → ℤ) : ℤ :=
  ∑ m : Fin a, ∑ m' : Fin a,
    if m = m' then 0 else (|u m| + |k m|) * (|u m'| + |k m'|)

/-- Exact block decomposition:
`thueWidth = 8 ∑_m x_m² + 8 ∑_{m≠m'} x_m x_{m'}` with `x_m = |u_m| + |k_m|`. -/
lemma thueWidth_block_decomposition {a : ℕ} (u k : Fin a → ℤ) :
    thueWidth u k =
      8 * (∑ m : Fin a, (|u m| + |k m|) ^ 2) + 8 * blockOffWeight u k := by
  rw [thueWidth_eq_eight_A2]
  have hsq := sq_sum_eq_diag_add_offDiag (fun m : Fin a => |u m| + |k m|)
  unfold blockOffWeight
  rw [hsq]
  ring

/-- Each block `x_m = |u_m| + |k_m|` is bounded by `2 M_b` (`p_max = 2`). -/
lemma blockCoord_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    ∀ m : Fin a, |u m| + |k m| ≤ 2 * M_b := by
  intro m
  have h1 := hu m
  have h2 := hk m
  linarith

/-- Block diagonal bound `∑_m x_m² ≤ 4 a M_b²`. -/
lemma blockDiagWeight_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hM : 0 ≤ M_b)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    (∑ m : Fin a, (|u m| + |k m|) ^ 2) ≤ 4 * (a : ℤ) * M_b ^ 2 := by
  have hx := blockCoord_le u k hu hk
  have hterm : ∀ m : Fin a, (|u m| + |k m|) ^ 2 ≤ 4 * M_b ^ 2 := by
    intro m
    have h0 : 0 ≤ |u m| + |k m| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hxm := hx m
    have h2M : 0 ≤ 2 * M_b := by nlinarith
    have h := mul_le_mul hxm hxm h0 h2M
    have hsq : (|u m| + |k m|) ^ 2 ≤ (2 * M_b) ^ 2 := by
      simpa [sq] using h
    calc
      (|u m| + |k m|) ^ 2 ≤ (2 * M_b) ^ 2 := hsq
      _ = 4 * M_b ^ 2 := by ring
  calc
    (∑ m : Fin a, (|u m| + |k m|) ^ 2)
        ≤ ∑ _m : Fin a, (4 * M_b ^ 2) := Finset.sum_le_sum (fun m _ => hterm m)
    _ = (a : ℤ) * (4 * M_b ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
    _ = 4 * (a : ℤ) * M_b ^ 2 := by ring

/-- Block off-diagonal bound `∑_{m≠m'} x_m x_{m'} ≤ 4 a(a-1) M_b²`. -/
lemma blockOffWeight_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    blockOffWeight u k ≤ 4 * (a : ℤ) * ((a : ℤ) - 1) * M_b ^ 2 := by
  let p : Fin a → ℤ := fun m => |u m| + |k m|
  have hp_le : ∀ m : Fin a, |p m| ≤ 2 * M_b := by
    intro m
    have h0 : 0 ≤ p m := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hxm := blockCoord_le u k hu hk m
    simpa [p, abs_of_nonneg h0] using hxm
  have heq : blockOffWeight u k = offDiag11 p := by
    unfold blockOffWeight offDiag11
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro m' _
    by_cases h : m = m'
    · simp [h]
    · have hpm : 0 ≤ p m := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hpm' : 0 ≤ p m' := add_nonneg (abs_nonneg _) (abs_nonneg _)
      simp [h, p, abs_of_nonneg hpm, abs_of_nonneg hpm']
  rw [heq]
  have hbound := offDiag11_le p hp_le
  have hrew : (2 * M_b) ^ 2 = 4 * M_b ^ 2 := by ring
  rw [hrew] at hbound
  linarith

/-- Sharp upper bound `thueWidth ≤ E_conv M_b² = 32 a² M_b²`. -/
theorem thueWidth_le_EConv {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hM : 0 ≤ M_b)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    thueWidth u k ≤ EConvCount a * M_b ^ 2 := by
  rw [thueWidth_eq_eight_A2, EConvCount_eq_32a2]
  let A : ℤ := ∑ m : Fin a, (|u m| + |k m|)
  have hx := blockCoord_le u k hu hk
  have hA_le : A ≤ 2 * (a : ℤ) * M_b := by
    have hsum : (∑ m : Fin a, (|u m| + |k m|)) ≤ ∑ _m : Fin a, (2 * M_b) :=
      Finset.sum_le_sum (fun m _ => hx m)
    have hconst : (∑ _m : Fin a, (2 * M_b)) = (a : ℤ) * (2 * M_b) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    have hrew : (a : ℤ) * (2 * M_b) = 2 * (a : ℤ) * M_b := by ring
    linarith
  have hA_nonneg : 0 ≤ A :=
    Finset.sum_nonneg (fun m _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2aM : 0 ≤ 2 * (a : ℤ) * M_b := by
    have ha : 0 ≤ (a : ℤ) := Nat.cast_nonneg a
    exact mul_nonneg (mul_nonneg (by norm_num) ha) hM
  have hA_sq : A ^ 2 ≤ (2 * (a : ℤ) * M_b) ^ 2 := by
    have h := mul_le_mul hA_le hA_le hA_nonneg h2aM
    simpa [sq] using h
  have h8 : 8 * A ^ 2 ≤ 8 * (2 * (a : ℤ) * M_b) ^ 2 := by linarith
  have hrew2 : 8 * (2 * (a : ℤ) * M_b) ^ 2 = 32 * (a : ℤ) ^ 2 * M_b ^ 2 := by ring
  linarith

/-- Arithmetic inequality `(32 a² - 28 a) M_b² ≤ 32 a² M_b²` for all `a : ℕ`. -/
theorem thue_bound_arithmetic (a : ℕ) {M_b : ℤ} :
    (32 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2 ≤
      32 * (a : ℤ) ^ 2 * M_b ^ 2 := by
  have hdiff : 32 * (a : ℤ) ^ 2 * M_b ^ 2 -
      (32 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2 =
      28 * (a : ℤ) * M_b ^ 2 := by ring
  have hnonneg : 0 ≤ 28 * (a : ℤ) * M_b ^ 2 := by
    have ha : 0 ≤ (a : ℤ) := Nat.cast_nonneg a
    have hsq : 0 ≤ M_b ^ 2 := sq_nonneg M_b
    exact mul_nonneg (mul_nonneg (by norm_num) ha) hsq
  linarith

/-- Explicit arithmetic checks at `a = 0, 1, 2, 3` for Priority 6(b). -/
lemma thue_bound_arithmetic_examples :
    (32 * (0 : ℤ) ^ 2 - 28 * (0 : ℤ) = 0 ∧ 32 * (0 : ℤ) ^ 2 = 0) ∧
    (32 * (1 : ℤ) ^ 2 - 28 * (1 : ℤ) = 4 ∧ 32 * (1 : ℤ) ^ 2 = 32) ∧
    (32 * (2 : ℤ) ^ 2 - 28 * (2 : ℤ) = 72 ∧ 32 * (2 : ℤ) ^ 2 = 128) ∧
    (32 * (3 : ℤ) ^ 2 - 28 * (3 : ℤ) = 204 ∧ 32 * (3 : ℤ) ^ 2 = 288) := by
  norm_num

/-- `32 a² - 28 a = 32 a(a-1) + 4a`, showing the `-28 a` is the block
off-diagonal coefficient plus a `4a` diagonal floor. -/
lemma blockCount_eq_32a2_sub_28a (a : ℕ) :
    32 * (a : ℤ) ^ 2 - 28 * (a : ℤ) =
      32 * (a : ℤ) * ((a : ℤ) - 1) + 4 * (a : ℤ) := by
  ring

/-- Combined Priority 6(b) statement. -/
theorem thue_width_bounds {a : ℕ} {M_b : ℤ}
    (_ha : 3 ≤ a) (hM : 0 ≤ M_b) (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    ((32 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2 ≤
        32 * (a : ℤ) ^ 2 * M_b ^ 2) ∧
      (thueWidth u k ≤ EConvCount a * M_b ^ 2) ∧
      (thueWidth u k ≤ 32 * (a : ℤ) ^ 2 * M_b ^ 2) ∧
      (8 * blockOffWeight u k ≤
        32 * (a : ℤ) * ((a : ℤ) - 1) * M_b ^ 2) := by
  refine ⟨thue_bound_arithmetic a, ?_, ?_, ?_⟩
  · exact thueWidth_le_EConv u k hM hu hk
  · have h := thueWidth_le_EConv u k hM hu hk
    rw [EConvCount_eq_32a2] at h
    exact h
  · have h := blockOffWeight_le u k hu hk
    have h8 : 8 * blockOffWeight u k ≤
        8 * (4 * (a : ℤ) * ((a : ℤ) - 1) * M_b ^ 2) := by linarith
    have hcoef : 8 * (4 * (a : ℤ) * ((a : ℤ) - 1) * M_b ^ 2) =
        32 * (a : ℤ) * ((a : ℤ) - 1) * M_b ^ 2 := by ring
    linarith

/-- Corner attainment: at `u_m = k_m = M_b` the Thue width equals `32 a² M_b²`. -/
theorem thueWidth_corner_attained (a : ℕ) {M_b : ℤ} (hM : 0 ≤ M_b) :
    thueWidth (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) =
      EConvCount a * M_b ^ 2 := by
  rw [thueWidth_eq_eight_A2, EConvCount_eq_32a2]
  have hx : ∀ m : Fin a, |M_b| + |M_b| = 2 * M_b := by
    intro m
    rw [abs_of_nonneg hM]
    ring
  have hA : (∑ m : Fin a, (|M_b| + |M_b|)) = 2 * (a : ℤ) * M_b := by
    have h1 : (∑ m : Fin a, (|M_b| + |M_b|)) = ∑ _m : Fin a, (2 * M_b) := by
      apply Finset.sum_congr rfl
      intro m _
      exact hx m
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hA]
  ring

end BalancedBoxNetLean4
