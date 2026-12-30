import Mathlib

namespace BalancedBoxNetLean4

/-!
# Rank-3 Cubic-Pencil Degree Formula on Balanced Boxes (Priority 6)

We formalize Stange's cleared exponent

  `deg_S W_tilde_v = qPlus(v) - 1`
    `= (∑_i v_i²) + (∑_{i<j} v_i v_j) - 1`
    `= (1/2) * ((∑_i v_i)² + (∑_i v_i²)) - 1`

on balanced boxes `v ∈ [-M, M]^m` for `m ≥ 2`, `M ≥ 1`, and certify:

* the exact algebraic exponent identities (`stangeOmegaExponent`, `stangeClearedExponent`);
* the box **maximum** `≤ (1/2) * m * (m + 1) * M² - 1`, with exact rational
  arithmetic `2 * deg = m * (m + 1) * M² - 2`;
* exact attainment at `v = (M, …, M)` and `v = (-M, …, -M)`;
* explicit refutation of **pointwise** equality on the box via the witness
  `v = (M, 0, …, 0)`, which gives `M² - 1 < m(m+1)/2 * M² - 1` for all `m ≥ 2, M ≥ 1`.
-/

def pairSum {m : ℕ} (v : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j), v i * v j

def qPlus {m : ℕ} (v : Fin m → ℤ) : ℤ :=
  (∑ i : Fin m, v i ^ 2) + pairSum v

def qMinus {m : ℕ} (v : Fin m → ℤ) : ℤ :=
  (∑ i : Fin m, v i ^ 2) - pairSum v

lemma pairSum_eq_ite {m : ℕ} (v : Fin m → ℤ) :
    pairSum v = ∑ i : Fin m, ∑ j : Fin m, if i < j then v i * v j else 0 := by
  unfold pairSum
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter]

lemma sum_split_lt_eq {m : ℕ} (v : Fin m → ℤ) :
    (∑ i : Fin m, ∑ j : Fin m, v i * v j) =
      (∑ i : Fin m, v i ^ 2) +
      (∑ i : Fin m, ∑ j : Fin m, if j < i then v i * v j else 0) +
      (∑ i : Fin m, ∑ j : Fin m, if i < j then v i * v j else 0) := by
  have hpoint : ∀ i j : Fin m,
      v i * v j =
        (if i = j then v i * v j else 0) +
        (if j < i then v i * v j else 0) +
        (if i < j then v i * v j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · have hne : i ≠ j := h.ne
      have hnot : ¬ j < i := not_lt.mpr h.le
      simp [h, hne, hnot]
    · simp
    · have hne : i ≠ j := h.ne'
      have hnot : ¬ i < j := not_lt.mpr h.le
      simp [h, hne, hnot]
  have hsum : (∑ i : Fin m, ∑ j : Fin m, v i * v j) =
      (∑ i : Fin m, ∑ j : Fin m, (if i = j then v i * v j else 0)) +
      (∑ i : Fin m, ∑ j : Fin m, (if j < i then v i * v j else 0)) +
      (∑ i : Fin m, ∑ j : Fin m, (if i < j then v i * v j else 0)) := by
    calc
      (∑ i : Fin m, ∑ j : Fin m, v i * v j)
          = ∑ i : Fin m, ∑ j : Fin m,
              ((if i = j then v i * v j else 0) +
                (if j < i then v i * v j else 0) +
                (if i < j then v i * v j else 0)) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            exact hpoint i j
      _ = ∑ i : Fin m,
            ((∑ j : Fin m, (if i = j then v i * v j else 0)) +
             (∑ j : Fin m, (if j < i then v i * v j else 0)) +
             (∑ j : Fin m, (if i < j then v i * v j else 0))) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsum]
  have hdiag : (∑ i : Fin m, ∑ j : Fin m, (if i = j then v i * v j else 0)) =
      ∑ i : Fin m, v i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_ite_eq]
    simp [sq]
  rw [hdiag]

lemma sum_gt_eq_pairSum {m : ℕ} (v : Fin m → ℤ) :
    (∑ i : Fin m, ∑ j : Fin m, if j < i then v i * v j else 0) = pairSum v := by
  rw [pairSum_eq_ite, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a < b
  · simp [h, mul_comm]
  · simp [h]

lemma double_sum_eq_diag_add_two_pairSum {m : ℕ} (v : Fin m → ℤ) :
    (∑ i : Fin m, ∑ j : Fin m, v i * v j) = (∑ i : Fin m, v i ^ 2) + 2 * pairSum v := by
  have h1 := sum_split_lt_eq v
  have h2 := sum_gt_eq_pairSum v
  have h3 := pairSum_eq_ite v
  rw [h2, ← h3] at h1
  rw [h1]
  ring

lemma sum_sq_eq_diag_add_two_pairSum {m : ℕ} (v : Fin m → ℤ) :
    (∑ i : Fin m, v i) ^ 2 = (∑ i : Fin m, v i ^ 2) + 2 * pairSum v := by
  rw [sq, Finset.sum_mul_sum]
  exact double_sum_eq_diag_add_two_pairSum v

lemma qPlus_eq_half {m : ℕ} (v : Fin m → ℤ) :
    2 * qPlus v = (∑ i : Fin m, v i) ^ 2 + (∑ i : Fin m, v i ^ 2) := by
  unfold qPlus
  have h := sum_sq_eq_diag_add_two_pairSum v
  linarith

lemma qMinus_eq_half {m : ℕ} (v : Fin m → ℤ) :
    2 * qMinus v = 3 * (∑ i : Fin m, v i ^ 2) - (∑ i : Fin m, v i) ^ 2 := by
  unfold qMinus
  have h := sum_sq_eq_diag_add_two_pairSum v
  linarith

lemma sum_A_eq {m : ℕ} (v : Fin m → ℤ) :
    (∑ i : Fin m, (2 * v i ^ 2 - v i * (∑ j : Fin m, v j))) =
      2 * (∑ i : Fin m, v i ^ 2) - (∑ i : Fin m, v i) ^ 2 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sq]

/-- Stange's raw omega exponent for `W_v`. -/
def stangeOmegaExponent {m : ℕ} (v : Fin m → ℤ) : ℤ :=
  (-1 : ℤ) +
    (∑ i : Fin m, (2 * v i ^ 2 - v i * (∑ j : Fin m, v j))) +
    pairSum v

/-- Stange's cleared exponent for `W_tilde_v = W_v * ∏ (x_i - x_j)^{v_i v_j}`. -/
def stangeClearedExponent {m : ℕ} (v : Fin m → ℤ) : ℤ :=
  stangeOmegaExponent v + 2 * pairSum v

lemma stangeOmegaExponent_eq_qMinus_sub_one {m : ℕ} (v : Fin m → ℤ) :
    stangeOmegaExponent v = qMinus v - 1 := by
  unfold stangeOmegaExponent qMinus
  rw [sum_A_eq, sum_sq_eq_diag_add_two_pairSum]
  ring

lemma stangeClearedExponent_eq_qPlus_sub_one {m : ℕ} (v : Fin m → ℤ) :
    stangeClearedExponent v = qPlus v - 1 := by
  unfold stangeClearedExponent
  rw [stangeOmegaExponent_eq_qMinus_sub_one]
  unfold qPlus qMinus
  ring

/-- Exact rational form: `2 * stangeClearedExponent v = (∑ v_i)² + (∑ v_i²) - 2`. -/
lemma two_mul_stangeClearedExponent {m : ℕ} (v : Fin m → ℤ) :
    2 * stangeClearedExponent v =
      (∑ i : Fin m, v i) ^ 2 + (∑ i : Fin m, v i ^ 2) - 2 := by
  rw [stangeClearedExponent_eq_qPlus_sub_one]
  have h := qPlus_eq_half v
  linarith

/-- `qPlus` is invariant under `v ↦ -v`. -/
lemma pairSum_neg {m : ℕ} (v : Fin m → ℤ) :
    pairSum (fun i => -v i) = pairSum v := by
  unfold pairSum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma qPlus_neg {m : ℕ} (v : Fin m → ℤ) :
    qPlus (fun i => -v i) = qPlus v := by
  unfold qPlus
  rw [pairSum_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma stangeClearedExponent_neg {m : ℕ} (v : Fin m → ℤ) :
    stangeClearedExponent (fun i => -v i) = stangeClearedExponent v := by
  rw [stangeClearedExponent_eq_qPlus_sub_one, stangeClearedExponent_eq_qPlus_sub_one, qPlus_neg]

/-- Exact value of `qPlus` on a constant vector `(z, …, z)`. -/
lemma qPlus_const_int {m : ℕ} (z : ℤ) :
    qPlus (fun _ : Fin m => z) = ((m * (m + 1) / 2 : ℕ) : ℤ) * z ^ 2 := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
  have h2 := qPlus_eq_half (fun _ : Fin m => z)
  have hsum1 : (∑ _i : Fin m, z) = (m : ℤ) * z := by simp [Finset.sum_const]
  have hsum2 : (∑ _i : Fin m, z ^ 2) = (m : ℤ) * z ^ 2 := by simp [Finset.sum_const]
  have hnat : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    have hev : Even (m * (m + 1)) := Nat.even_mul_succ_self m
    rcases hev with ⟨k, hk⟩
    have hk2 : m * (m + 1) = 2 * k := by omega
    rw [hk2, Nat.mul_div_right k (by norm_num : 0 < 2)]
  have hcast : ((m * (m + 1) / 2 : ℕ) : ℤ) * 2 = (m : ℤ) * (m + 1) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hnat
    push_cast at this ⊢
    omega
  have hrhs : ((m * (m + 1) / 2 : ℕ) : ℤ) * z ^ 2 * 2 =
      ((m : ℤ) * z) ^ 2 + (m : ℤ) * z ^ 2 := by
    calc
      ((m * (m + 1) / 2 : ℕ) : ℤ) * z ^ 2 * 2 =
          (((m * (m + 1) / 2 : ℕ) : ℤ) * 2) * z ^ 2 := by ring
      _ = (m : ℤ) * (m + 1) * z ^ 2 := by rw [hcast]
      _ = ((m : ℤ) * z) ^ 2 + (m : ℤ) * z ^ 2 := by ring
  rw [h2, hsum1, hsum2, ← hrhs]
  ring

lemma qPlus_ge_one_of_ne_zero {m : ℕ} (v : Fin m → ℤ) (hv : v ≠ 0) :
    1 ≤ qPlus v := by
  have hsome : ∃ i : Fin m, v i ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    exact h i
  rcases hsome with ⟨i, hi⟩
  have hvi_abs : 1 ≤ |v i| := by
    have hpos : 0 < |v i| := abs_pos.mpr hi
    omega
  have hvi_sq : 1 ≤ v i ^ 2 := by
    have hsq : (1 : ℤ) ^ 2 ≤ |v i| ^ 2 := by
      exact (sq_le_sq).mpr (by simpa using hvi_abs)
    simpa [sq_abs] using hsq
  have hN_ge : v i ^ 2 ≤ ∑ j : Fin m, v j ^ 2 := by
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hhalf := qPlus_eq_half v
  have hSsq : 0 ≤ (∑ j : Fin m, v j) ^ 2 := sq_nonneg _
  omega

/-- Box upper bound `qPlus v ≤ (1/2) m (m + 1) M²` for `v ∈ [-M, M]^m`. -/
lemma qPlus_le_box {m : ℕ} {M : ℕ} (v : Fin m → ℤ)
    (hv : ∀ i : Fin m, |v i| ≤ (M : ℤ)) :
    qPlus v ≤ ((m * (m + 1) / 2 : ℕ) : ℤ) * (M : ℤ) ^ 2 := by
  have hSabs : |(∑ i : Fin m, v i)| ≤ ∑ i : Fin m, |v i| :=
    Finset.abs_sum_le_sum_abs (fun i : Fin m => v i) Finset.univ
  have hsum_abs : (∑ i : Fin m, |v i|) ≤ (m : ℤ) * (M : ℤ) := by
    have h1 : (∑ i : Fin m, |v i|) ≤ ∑ _i : Fin m, (M : ℤ) :=
      Finset.sum_le_sum (fun i _ => hv i)
    have h2 : (∑ _i : Fin m, (M : ℤ)) = (m : ℤ) * (M : ℤ) := by simp [Finset.sum_const]
    exact h1.trans_eq h2
  have hS_bound : |(∑ i : Fin m, v i)| ≤ (m : ℤ) * (M : ℤ) := hSabs.trans hsum_abs
  have hS_sq : (∑ i : Fin m, v i) ^ 2 ≤ ((m : ℤ) * (M : ℤ)) ^ 2 := by
    exact (sq_le_sq).mpr (by simpa using hS_bound)
  have hN_sum : (∑ i : Fin m, v i ^ 2) ≤ (m : ℤ) * (M : ℤ) ^ 2 := by
    have h1 : (∑ i : Fin m, v i ^ 2) ≤ ∑ _i : Fin m, (M : ℤ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hvi := hv i
      exact (sq_le_sq).mpr (by simpa using hvi)
    have h2 : (∑ _i : Fin m, (M : ℤ) ^ 2) = (m : ℤ) * (M : ℤ) ^ 2 := by
      simp [Finset.sum_const]
    exact h1.trans_eq h2
  have hhalf := qPlus_eq_half v
  have h2q : 2 * qPlus v ≤ (m : ℤ) * (m + 1) * (M : ℤ) ^ 2 := by
    rw [hhalf]
    nlinarith [hS_sq, hN_sum]
  have hcoef : ((m * (m + 1) / 2 : ℕ) : ℤ) * (M : ℤ) ^ 2 * 2 =
      (m : ℤ) * (m + 1) * (M : ℤ) ^ 2 := by
    have hnat := (show 2 * (m * (m + 1) / 2) = m * (m + 1) from by
      have hev : Even (m * (m + 1)) := Nat.even_mul_succ_self m
      rcases hev with ⟨k, hk⟩
      have hk2 : m * (m + 1) = 2 * k := by omega
      rw [hk2, Nat.mul_div_right k (by norm_num : 0 < 2)])
    have hcast : ((m * (m + 1) / 2 : ℕ) : ℤ) * 2 = (m : ℤ) * (m + 1) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hnat
      push_cast at this ⊢
      omega
    calc
      ((m * (m + 1) / 2 : ℕ) : ℤ) * (M : ℤ) ^ 2 * 2 =
          (((m * (m + 1) / 2 : ℕ) : ℤ) * 2) * (M : ℤ) ^ 2 := by ring
      _ = (m : ℤ) * (m + 1) * (M : ℤ) ^ 2 := by rw [hcast]
  omega

/-- Box maximum of the cleared degree:
`deg_S W_tilde_v ≤ (1/2) m (m + 1) M² - 1` for `v ∈ [-M, M]^m`. -/
lemma rank3_cubic_pencil_degree_box_max {m : ℕ} {M : ℕ} (v : Fin m → ℤ)
    (hv : ∀ i : Fin m, |v i| ≤ (M : ℤ)) :
    stangeClearedExponent v ≤
      ((m * (m + 1) / 2 : ℕ) : ℤ) * (M : ℤ) ^ 2 - 1 := by
  rw [stangeClearedExponent_eq_qPlus_sub_one]
  have h := qPlus_le_box v hv
  omega

/-- Exact attainment at `v = (M, …, M)`. -/
lemma rank3_cubic_pencil_degree_box_attained_pos (m M : ℕ) :
    stangeClearedExponent (fun _ : Fin m => (M : ℤ)) =
      ((m * (m + 1) / 2 : ℕ) : ℤ) * (M : ℤ) ^ 2 - 1 := by
  rw [stangeClearedExponent_eq_qPlus_sub_one, qPlus_const_int]

/-- Exact attainment at `v = (-M, …, -M)`. -/
lemma rank3_cubic_pencil_degree_box_attained_neg (m M : ℕ) :
    stangeClearedExponent (fun _ : Fin m => -((M : ℤ))) =
      ((m * (m + 1) / 2 : ℕ) : ℤ) * (M : ℤ) ^ 2 - 1 := by
  rw [stangeClearedExponent_eq_qPlus_sub_one, qPlus_const_int]
  ring

/-- Exact rational arithmetic at the box maximum:
`2 * deg_S W_tilde_v = m * (m + 1) * M² - 2`. -/
lemma two_mul_rank3_cubic_pencil_degree_attained (m M : ℕ) :
    2 * stangeClearedExponent (fun _ : Fin m => (M : ℤ)) =
      (m : ℤ) * (m + 1) * (M : ℤ) ^ 2 - 2 := by
  rw [rank3_cubic_pencil_degree_box_attained_pos]
  have hnat : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    have hev : Even (m * (m + 1)) := Nat.even_mul_succ_self m
    rcases hev with ⟨k, hk⟩
    have hk2 : m * (m + 1) = 2 * k := by omega
    rw [hk2, Nat.mul_div_right k (by norm_num : 0 < 2)]
  have hcast : ((m * (m + 1) / 2 : ℕ) : ℤ) * 2 = (m : ℤ) * (m + 1) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hnat
    push_cast at this ⊢
    omega
  calc
    2 * (((m * (m + 1) / 2 : ℕ) : ℤ) * (M : ℤ) ^ 2 - 1) =
        (((m * (m + 1) / 2 : ℕ) : ℤ) * 2) * (M : ℤ) ^ 2 - 2 := by ring
    _ = (m : ℤ) * (m + 1) * (M : ℤ) ^ 2 - 2 := by rw [hcast]

/-- Explicit box witness `v = (M, 0, …, 0)`. -/
def singleZeroVec (m : ℕ) (M : ℤ) : Fin m → ℤ :=
  fun i => if i.val = 0 then M else 0

lemma singleZeroVec_abs_le (m : ℕ) (M : ℕ) (i : Fin m) :
    |singleZeroVec m (M : ℤ) i| ≤ (M : ℤ) := by
  unfold singleZeroVec
  by_cases h : i.val = 0
  · simp [h]
  · simp [h]

lemma sum_sq_singleZeroVec {m : ℕ} (hm : 2 ≤ m) (M : ℤ) :
    (∑ i : Fin m, (singleZeroVec m M i) ^ 2) = M ^ 2 := by
  have h0 : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
  · simp [singleZeroVec]
  · intro i _ hi
    have hne : i.val ≠ 0 := by
      intro h
      apply hi
      apply Fin.ext
      simpa using h
    simp [singleZeroVec, hne]
  · intro h
    simp at h

lemma pairSum_singleZeroVec {m : ℕ} (M : ℤ) :
    pairSum (singleZeroVec m M) = 0 := by
  unfold pairSum
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_filter] at hj
  have hlt : i.val < j.val := hj.2
  unfold singleZeroVec
  by_cases hi : i.val = 0
  · have hjne : j.val ≠ 0 := by omega
    simp [hi, hjne]
  · simp [hi]

lemma qPlus_singleZeroVec {m : ℕ} (hm : 2 ≤ m) (M : ℤ) :
    qPlus (singleZeroVec m M) = M ^ 2 := by
  unfold qPlus
  rw [sum_sq_singleZeroVec hm M, pairSum_singleZeroVec M]
  ring

lemma stangeClearedExponent_singleZeroVec {m : ℕ} (hm : 2 ≤ m) (M : ℤ) :
    stangeClearedExponent (singleZeroVec m M) = M ^ 2 - 1 := by
  rw [stangeClearedExponent_eq_qPlus_sub_one, qPlus_singleZeroVec hm M]

/-- Pointwise equality on `[-M, M]^m` is **false** for `m ≥ 2, M ≥ 1`:
the witness `v = (M, 0, …, 0)` gives `M² - 1 < (1/2) m(m+1) M² - 1`. -/
theorem rank3_cubic_pencil_pointwise_strict_witness {m : ℕ} {M : ℕ}
    (hm : 2 ≤ m) (hM : 1 ≤ M) :
    (∀ i : Fin m, |singleZeroVec m (M : ℤ) i| ≤ (M : ℤ)) ∧
      stangeClearedExponent (singleZeroVec m (M : ℤ)) <
        ((m * (m + 1) / 2 : ℕ) : ℤ) * (M : ℤ) ^ 2 - 1 := by
  constructor
  · intro i
    exact singleZeroVec_abs_le m M i
  · rw [stangeClearedExponent_singleZeroVec hm]
    have hnat : 6 ≤ m * (m + 1) := by
      calc
        6 = 2 * 3 := by norm_num
        _ ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega)
    have hC_nat : 3 ≤ m * (m + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      omega
    have hC : (3 : ℤ) ≤ ((m * (m + 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast hC_nat
    have hM_ge : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    have hM2_ge : (1 : ℤ) ≤ (M : ℤ) ^ 2 := by nlinarith
    have hC_gt : (1 : ℤ) < ((m * (m + 1) / 2 : ℕ) : ℤ) := by linarith
    have hM2_pos : (0 : ℤ) < (M : ℤ) ^ 2 := by linarith
    have hmul : (M : ℤ) ^ 2 <
        ((m * (m + 1) / 2 : ℕ) : ℤ) * (M : ℤ) ^ 2 := by
      have h := mul_lt_mul_of_pos_right hC_gt hM2_pos
      simpa [one_mul] using h
    linarith

theorem rank3_cubic_pencil_pointwise_eq_false {m : ℕ} {M : ℕ}
    (hm : 2 ≤ m) (hM : 1 ≤ M) :
    ¬ (∀ v : Fin m → ℤ, (∀ i : Fin m, |v i| ≤ (M : ℤ)) →
      stangeClearedExponent v =
        ((m * (m + 1) / 2 : ℕ) : ℤ) * (M : ℤ) ^ 2 - 1) := by
  intro hall
  have hw := rank3_cubic_pencil_pointwise_strict_witness hm hM
  have heq := hall (singleZeroVec m (M : ℤ)) hw.1
  linarith

/-- Explicit `m = 2` case: `deg_S W_tilde_v` maximum is `3 M² - 1`. -/
lemma rank3_cubic_pencil_m2_attained (M : ℕ) :
    stangeClearedExponent (fun _ : Fin 2 => (M : ℤ)) = 3 * (M : ℤ) ^ 2 - 1 := by
  simpa using rank3_cubic_pencil_degree_box_attained_pos 2 M

/-- Explicit `m = 3` rank-3 case: `deg_S W_tilde_v` maximum is `6 M² - 1`. -/
lemma rank3_cubic_pencil_m3_attained (M : ℕ) :
    stangeClearedExponent (fun _ : Fin 3 => (M : ℤ)) = 6 * (M : ℤ) ^ 2 - 1 := by
  simpa using rank3_cubic_pencil_degree_box_attained_pos 3 M

/-- Explicit `m = 2` strict pointwise counterexample `M² - 1 < 3 M² - 1`. -/
lemma rank3_cubic_pencil_m2_pointwise_strict {M : ℕ} (hM : 1 ≤ M) :
    stangeClearedExponent (singleZeroVec 2 (M : ℤ)) < 3 * (M : ℤ) ^ 2 - 1 := by
  have hw := rank3_cubic_pencil_pointwise_strict_witness (by norm_num : 2 ≤ 2) hM
  simpa using hw.2

/-- Explicit `m = 3` strict pointwise counterexample `M² - 1 < 6 M² - 1`. -/
lemma rank3_cubic_pencil_m3_pointwise_strict {M : ℕ} (hM : 1 ≤ M) :
    stangeClearedExponent (singleZeroVec 3 (M : ℤ)) < 6 * (M : ℤ) ^ 2 - 1 := by
  have hw := rank3_cubic_pencil_pointwise_strict_witness (by norm_num : 2 ≤ 3) hM
  simpa using hw.2

/-! ## Four-term `qPlus` symmetry (Stange net relation) -/

lemma four_term_sq_additive {m : ℕ} (L : (Fin m → ℤ) →+ ℤ) (p q r s : Fin m → ℤ) :
    (L (p + q + s)) ^ 2 + (L (p - q)) ^ 2 + (L (r + s)) ^ 2 + (L r) ^ 2 =
    (L (q + r + s)) ^ 2 + (L (q - r)) ^ 2 + (L (p + s)) ^ 2 + (L p) ^ 2 := by
  simp only [map_add, map_sub]
  ring

def sumHom {m : ℕ} : (Fin m → ℤ) →+ ℤ where
  toFun v := ∑ i : Fin m, v i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

def coordHom {m : ℕ} (i : Fin m) : (Fin m → ℤ) →+ ℤ where
  toFun v := v i
  map_zero' := rfl
  map_add' _ _ := rfl

lemma four_term_N {m : ℕ} (p q r s : Fin m → ℤ) :
    (∑ i : Fin m, (p + q + s) i ^ 2) + (∑ i : Fin m, (p - q) i ^ 2) +
      (∑ i : Fin m, (r + s) i ^ 2) + (∑ i : Fin m, r i ^ 2) =
    (∑ i : Fin m, (q + r + s) i ^ 2) + (∑ i : Fin m, (q - r) i ^ 2) +
      (∑ i : Fin m, (p + s) i ^ 2) + (∑ i : Fin m, p i ^ 2) := by
  have hpoint : ∀ i : Fin m,
      ((p + q + s) i) ^ 2 + ((p - q) i) ^ 2 + ((r + s) i) ^ 2 + (r i) ^ 2 =
      ((q + r + s) i) ^ 2 + ((q - r) i) ^ 2 + ((p + s) i) ^ 2 + (p i) ^ 2 := by
    intro i
    exact four_term_sq_additive (coordHom i) p q r s
  calc
    (∑ i : Fin m, (p + q + s) i ^ 2) + (∑ i : Fin m, (p - q) i ^ 2) +
        (∑ i : Fin m, (r + s) i ^ 2) + (∑ i : Fin m, r i ^ 2)
        = ∑ i : Fin m, (((p + q + s) i) ^ 2 + ((p - q) i) ^ 2 +
            ((r + s) i) ^ 2 + (r i) ^ 2) := by
          simp only [Finset.sum_add_distrib]
    _ = ∑ i : Fin m, (((q + r + s) i) ^ 2 + ((q - r) i) ^ 2 +
            ((p + s) i) ^ 2 + (p i) ^ 2) := by
          apply Finset.sum_congr rfl; intro i _; exact hpoint i
    _ = (∑ i : Fin m, (q + r + s) i ^ 2) + (∑ i : Fin m, (q - r) i ^ 2) +
        (∑ i : Fin m, (p + s) i ^ 2) + (∑ i : Fin m, p i ^ 2) := by
          simp only [Finset.sum_add_distrib]

lemma qPlus_stange_symmetry {m : ℕ} (p q r s : Fin m → ℤ) :
    qPlus (p + q + s) + qPlus (p - q) + qPlus (r + s) + qPlus r =
      qPlus (q + r + s) + qPlus (q - r) + qPlus (p + s) + qPlus p := by
  have hS := four_term_sq_additive (sumHom (m := m)) p q r s
  have hN := four_term_N p q r s
  have hL : 2 * (qPlus (p + q + s) + qPlus (p - q) + qPlus (r + s) + qPlus r) =
      2 * (qPlus (q + r + s) + qPlus (q - r) + qPlus (p + s) + qPlus p) := by
    calc
      2 * (qPlus (p + q + s) + qPlus (p - q) + qPlus (r + s) + qPlus r)
          = 2 * qPlus (p + q + s) + 2 * qPlus (p - q) + 2 * qPlus (r + s) + 2 * qPlus r := by ring
      _ = ((sumHom (m := m) (p + q + s)) ^ 2 + (sumHom (m := m) (p - q)) ^ 2 +
            (sumHom (m := m) (r + s)) ^ 2 + (sumHom (m := m) r) ^ 2) +
          ((∑ i : Fin m, (p + q + s) i ^ 2) + (∑ i : Fin m, (p - q) i ^ 2) +
            (∑ i : Fin m, (r + s) i ^ 2) + (∑ i : Fin m, r i ^ 2)) := by
            rw [qPlus_eq_half (p + q + s), qPlus_eq_half (p - q),
              qPlus_eq_half (r + s), qPlus_eq_half r]
            simp only [sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            ring
      _ = ((sumHom (m := m) (q + r + s)) ^ 2 + (sumHom (m := m) (q - r)) ^ 2 +
            (sumHom (m := m) (p + s)) ^ 2 + (sumHom (m := m) p) ^ 2) +
          ((∑ i : Fin m, (q + r + s) i ^ 2) + (∑ i : Fin m, (q - r) i ^ 2) +
            (∑ i : Fin m, (p + s) i ^ 2) + (∑ i : Fin m, p i ^ 2)) := by
            rw [hS, hN]
      _ = 2 * qPlus (q + r + s) + 2 * qPlus (q - r) + 2 * qPlus (p + s) + 2 * qPlus p := by
            rw [qPlus_eq_half (q + r + s), qPlus_eq_half (q - r),
              qPlus_eq_half (p + s), qPlus_eq_half p]
            simp only [sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            ring
      _ = 2 * (qPlus (q + r + s) + qPlus (q - r) + qPlus (p + s) + qPlus p) := by ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hL

end BalancedBoxNetLean4
