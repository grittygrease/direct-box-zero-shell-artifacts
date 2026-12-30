import BalancedBoxNetLean4.BalancedBox

namespace BalancedBoxNetLean4

/-!
# Theta-Exponent Weight Bounds (Priority 6(a))

We derive the diagonal + off-diagonal theta-exponent weight for the vectors
`v₁ = (u, -k)` and `v₂ = (k, u)` in `Fin (2*a) → ℤ`:

* `offDiag11` and `offDiag12` are the off-diagonal pair sums over `i ≠ j`;
* `EOffWeight` combines the three off-diagonal sums, with pair count
  `E_off = 3 * s * (s - 1)` (`s = 2a = D_m`), i.e. `12 a² - 6 a`;
* `ThetaExpWeight = (∑ i, (|v₁ i| + |v₂ i|))² + EOffWeight`;
* the unmatched off-diagonal weight `unmatchedWeight` has `7` terms per
  ordered unmatched pair and `s(s - 2)` such pairs, giving
  `(28 a² - 28 a) M_b²`; adding `s` matched pairs (`7s`) and the column
  diagonal (`4s`) gives `11s = 22a`, so
  `(28a² - 28a) M_b² ≤ (28a² - 6a) M_b²`.
-/

/-- Off-diagonal sum `∑_{i ≠ j} |v i| |v j|`. -/
def offDiag11 {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else |v i| * |v j|

/-- Cross off-diagonal sum `∑_{i ≠ j} |v i| |w j|`. -/
def offDiag12 {n : ℕ} (v w : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else |v i| * |w j|

/-- Auxiliary identity: the off-diagonal constant sum in one row. -/
lemma sum_ite_eq_zero_add (n : ℕ) (i : Fin n) (C : ℤ) :
    (∑ j : Fin n, if i = j then (0 : ℤ) else C) = (n : ℤ) * C - C := by
  have hsingle : (∑ j : Fin n, if i = j then C else 0) = C := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i ≠ j := fun h => hji h.symm
      simp [hij]
    · intro h; simp at h
  have hconst : (∑ j : Fin n, C) = (n : ℤ) * C := by
    simp [Finset.sum_const]
  have hsub : (∑ j : Fin n, if i = j then (0 : ℤ) else C) =
      (∑ j : Fin n, C) - (∑ j : Fin n, if i = j then C else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h]
  rw [hsub, hsingle, hconst]

/-- Exact value of the constant off-diagonal double sum: `n(n-1) C`. -/
lemma sum_offDiag_ite_const (n : ℕ) (C : ℤ) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℤ) else C) =
      (n : ℤ) * ((n : ℤ) - 1) * C := by
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, if i = j then (0 : ℤ) else C) = ((n : ℤ) - 1) * C := by
    intro i
    have h1 := sum_ite_eq_zero_add n i C
    have h2 : (n : ℤ) * C - C = ((n : ℤ) - 1) * C := by ring
    linarith
  calc
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℤ) else C)
        = ∑ i : Fin n, (((n : ℤ) - 1) * C) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hinner i
    _ = (n : ℤ) * (((n : ℤ) - 1) * C) := by simp [Finset.sum_const]
    _ = (n : ℤ) * ((n : ℤ) - 1) * C := by ring

/-- Off-diagonal `11` sum bounded by `n(n-1) M²`. -/
lemma offDiag11_le {n : ℕ} {M : ℤ} (v : Fin n → ℤ)
    (hv : ∀ i : Fin n, |v i| ≤ M) :
    offDiag11 v ≤ (n : ℤ) * ((n : ℤ) - 1) * M ^ 2 := by
  have hterm : ∀ i j : Fin n,
      (if i = j then (0 : ℤ) else |v i| * |v j|) ≤
        (if i = j then (0 : ℤ) else M ^ 2) := by
    intro i j
    by_cases h : i = j
    · simp [h]
    · simp only [h, ite_false]
      have h0 : 0 ≤ |v i| := abs_nonneg (v i)
      have hM : 0 ≤ M := le_trans h0 (hv i)
      have hvi := hv i
      have hvj := hv j
      have hprod : |v i| * |v j| ≤ M * M :=
        mul_le_mul hvi hvj (abs_nonneg (v j)) hM
      simpa [sq] using hprod
  calc
    offDiag11 v
        = ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℤ) else |v i| * |v j| := rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℤ) else M ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          exact hterm i j
    _ = (n : ℤ) * ((n : ℤ) - 1) * M ^ 2 := sum_offDiag_ite_const n (M ^ 2)

/-- Cross off-diagonal `12` sum bounded by `n(n-1) M²`. -/
lemma offDiag12_le {n : ℕ} {M : ℤ} (v w : Fin n → ℤ)
    (hv : ∀ i : Fin n, |v i| ≤ M) (hw : ∀ j : Fin n, |w j| ≤ M) :
    offDiag12 v w ≤ (n : ℤ) * ((n : ℤ) - 1) * M ^ 2 := by
  have hterm : ∀ i j : Fin n,
      (if i = j then (0 : ℤ) else |v i| * |w j|) ≤
        (if i = j then (0 : ℤ) else M ^ 2) := by
    intro i j
    by_cases h : i = j
    · simp [h]
    · simp only [h, ite_false]
      have h0 : 0 ≤ |v i| := abs_nonneg (v i)
      have hM : 0 ≤ M := le_trans h0 (hv i)
      have hvi := hv i
      have hwj := hw j
      have hprod : |v i| * |w j| ≤ M * M :=
        mul_le_mul hvi hwj (abs_nonneg (w j)) hM
      simpa [sq] using hprod
  calc
    offDiag12 v w
        = ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℤ) else |v i| * |w j| := rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℤ) else M ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          exact hterm i j
    _ = (n : ℤ) * ((n : ℤ) - 1) * M ^ 2 := sum_offDiag_ite_const n (M ^ 2)

/-- `E_off = 3 * s * (s - 1)` with `s = 2a = D_m`. -/
def EOffCount (a : ℕ) : ℤ :=
  3 * (2 * (a : ℤ)) * (2 * (a : ℤ) - 1)

lemma EOffCount_eq_12a2_sub_6a (a : ℕ) :
    EOffCount a = 12 * (a : ℤ) ^ 2 - 6 * (a : ℤ) := by
  unfold EOffCount
  ring

lemma EOffCount_eq_3s_s1 (a : ℕ) :
    EOffCount a = 3 * (2 * (a : ℤ)) * (2 * (a : ℤ) - 1) := rfl

lemma EOffCount_eq_3_sCols (a : ℕ) :
    EOffCount a = 3 * sCols a * (sCols a - 1) := rfl

lemma EOffCount_plus_4s2 (a : ℕ) :
    4 * (2 * (a : ℤ)) ^ 2 + EOffCount a = 28 * (a : ℤ) ^ 2 - 6 * (a : ℤ) := by
  unfold EOffCount
  ring

/-- Three off-diagonal sums over `i ≠ j`, matching `E_off = 3 s (s - 1)`. -/
def EOffWeight {a : ℕ} (u k : Fin a → ℤ) : ℤ :=
  offDiag11 (v1 u k) + offDiag11 (v2 u k) + offDiag12 (v1 u k) (v2 u k)

lemma EOffWeight_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    EOffWeight u k ≤ EOffCount a * M_b ^ 2 := by
  unfold EOffWeight
  have h1 := offDiag11_le (v1 u k) (abs_v1_le u k hu hk)
  have h2 := offDiag11_le (v2 u k) (abs_v2_le u k hu hk)
  have h3 := offDiag12_le (v1 u k) (v2 u k) (abs_v1_le u k hu hk) (abs_v2_le u k hu hk)
  have hn : ((2 * a : ℕ) : ℤ) = 2 * (a : ℤ) := by push_cast; ring
  rw [hn] at h1 h2 h3
  have hsum : offDiag11 (v1 u k) + offDiag11 (v2 u k) + offDiag12 (v1 u k) (v2 u k) ≤
      (2 * (a : ℤ)) * (2 * (a : ℤ) - 1) * M_b ^ 2 +
        (2 * (a : ℤ)) * (2 * (a : ℤ) - 1) * M_b ^ 2 +
        (2 * (a : ℤ)) * (2 * (a : ℤ) - 1) * M_b ^ 2 := by
    linarith
  have hcoef : (2 * (a : ℤ)) * (2 * (a : ℤ) - 1) * M_b ^ 2 +
        (2 * (a : ℤ)) * (2 * (a : ℤ) - 1) * M_b ^ 2 +
        (2 * (a : ℤ)) * (2 * (a : ℤ) - 1) * M_b ^ 2 = EOffCount a * M_b ^ 2 := by
    unfold EOffCount
    ring
  linarith

/-- Diagonal column weight `∑_i (|v₁ i| + |v₂ i|)²`. -/
def diagColWeight {a : ℕ} (u k : Fin a → ℤ) : ℤ :=
  ∑ i : Fin (2 * a), (|v1 u k i| + |v2 u k i|) ^ 2

/-- Cross off-diagonal weight `∑_{i ≠ j} p_i p_j` with `p_i = |v₁ i| + |v₂ i|`. -/
def crossOffWeight {a : ℕ} (u k : Fin a → ℤ) : ℤ :=
  ∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
    if i = j then 0 else (|v1 u k i| + |v2 u k i|) * (|v1 u k j| + |v2 u k j|)

/-- Squaring a sum splits into diagonal squares plus off-diagonal ordered pairs. -/
lemma sq_sum_eq_diag_add_offDiag {n : ℕ} (p : Fin n → ℤ) :
    (∑ i : Fin n, p i) ^ 2 =
      (∑ i : Fin n, (p i) ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else p i * p j := by
  rw [sq, Finset.sum_mul_sum]
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, p i * p j) =
        (∑ j : Fin n, if i = j then p i * p j else 0) +
          (∑ j : Fin n, if i = j then 0 else p i * p j) := by
    intro i
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h]
  calc
    (∑ i : Fin n, ∑ j : Fin n, p i * p j)
        = ∑ i : Fin n,
            ((∑ j : Fin n, if i = j then p i * p j else 0) +
              (∑ j : Fin n, if i = j then 0 else p i * p j)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hsplit i
    _ = (∑ i : Fin n, ∑ j : Fin n, if i = j then p i * p j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else p i * p j) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin n, (p i) ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else p i * p j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_ite_eq]
          simp [sq]

/-- Column-sum square decomposes into `diagColWeight + crossOffWeight`. -/
lemma pairColSum_sq_eq {a : ℕ} (u k : Fin a → ℤ) :
    (∑ i : Fin (2 * a), (|v1 u k i| + |v2 u k i|)) ^ 2 =
      diagColWeight u k + crossOffWeight u k := by
  unfold diagColWeight crossOffWeight
  exact sq_sum_eq_diag_add_offDiag (fun i => |v1 u k i| + |v2 u k i|)

lemma colSum_nonneg {a : ℕ} (u k : Fin a → ℤ) (i : Fin (2 * a)) :
    0 ≤ |v1 u k i| + |v2 u k i| :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Column-sum square upper bound: `≤ 4 s² M_b² = 16 a² M_b²` with `s = 2a`. -/
lemma pairColSum_sq_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hM : 0 ≤ M_b)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    (∑ i : Fin (2 * a), (|v1 u k i| + |v2 u k i|)) ^ 2 ≤
      4 * (2 * (a : ℤ)) ^ 2 * M_b ^ 2 := by
  have hle := sum_col_abs_le u k hu hk
  have hnonneg : 0 ≤ ∑ i : Fin (2 * a), (|v1 u k i| + |v2 u k i|) :=
    Finset.sum_nonneg (fun i _ => colSum_nonneg u k i)
  have h4a : 0 ≤ 4 * (a : ℤ) * M_b := by
    have ha : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
    exact mul_nonneg (mul_nonneg (by norm_num) ha) hM
  have hsq : (∑ i : Fin (2 * a), (|v1 u k i| + |v2 u k i|)) ^ 2 ≤
      (4 * (a : ℤ) * M_b) ^ 2 := by
    have h := mul_le_mul hle hle hnonneg h4a
    simpa [sq] using h
  have hrew : (4 * (a : ℤ) * M_b) ^ 2 = 4 * (2 * (a : ℤ)) ^ 2 * M_b ^ 2 := by
    ring
  linarith

/-- Diagonal column weight bounded by `4 s M_b² = 8 a M_b²` (`p_max = 2`). -/
lemma diagColWeight_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hM : 0 ≤ M_b)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    diagColWeight u k ≤ 4 * (2 * (a : ℤ)) * M_b ^ 2 := by
  unfold diagColWeight
  have hp := col_pmax_le u k hu hk
  have hterm : ∀ i : Fin (2 * a),
      (|v1 u k i| + |v2 u k i|) ^ 2 ≤ 4 * M_b ^ 2 := by
    intro i
    have h0 : 0 ≤ |v1 u k i| + |v2 u k i| := colSum_nonneg u k i
    have hpi := hp i
    have h2M : 0 ≤ 2 * M_b := by nlinarith
    have hsq : (|v1 u k i| + |v2 u k i|) ^ 2 ≤ (2 * M_b) ^ 2 := by
      have h := mul_le_mul hpi hpi h0 h2M
      simpa [sq] using h
    calc
      (|v1 u k i| + |v2 u k i|) ^ 2 ≤ (2 * M_b) ^ 2 := hsq
      _ = 4 * M_b ^ 2 := by ring
  calc
    (∑ i : Fin (2 * a), (|v1 u k i| + |v2 u k i|) ^ 2)
        ≤ ∑ _i : Fin (2 * a), (4 * M_b ^ 2) :=
          Finset.sum_le_sum (fun i _ => hterm i)
    _ = (2 * (a : ℤ)) * (4 * M_b ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
    _ = 4 * (2 * (a : ℤ)) * M_b ^ 2 := by ring

/-- Cross off-diagonal weight bounded by `4 s(s-1) M_b²`. -/
lemma crossOffWeight_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    crossOffWeight u k ≤ 4 * (2 * (a : ℤ)) * (2 * (a : ℤ) - 1) * M_b ^ 2 := by
  let p : Fin (2 * a) → ℤ := fun i => |v1 u k i| + |v2 u k i|
  have hp_le : ∀ i : Fin (2 * a), |p i| ≤ 2 * M_b := by
    intro i
    have h0 : 0 ≤ p i := colSum_nonneg u k i
    have hpi := col_pmax_le u k hu hk i
    simpa [p, abs_of_nonneg h0] using hpi
  have heq : crossOffWeight u k = offDiag11 p := by
    unfold crossOffWeight offDiag11
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · simp [h]
    · have hpi : 0 ≤ p i := colSum_nonneg u k i
      have hpj : 0 ≤ p j := colSum_nonneg u k j
      simp [h, p, abs_of_nonneg hpi, abs_of_nonneg hpj]
  rw [heq]
  have hbound := offDiag11_le p hp_le
  have hcast : ((2 * a : ℕ) : ℤ) = 2 * (a : ℤ) := by push_cast; ring
  rw [hcast] at hbound
  have hrew : (2 * M_b) ^ 2 = 4 * M_b ^ 2 := by ring
  rw [hrew] at hbound
  linarith

/-- The diagonal + off-diagonal theta-exponent weight. -/
def ThetaExpWeight {a : ℕ} (u k : Fin a → ℤ) : ℤ :=
  (∑ i : Fin (2 * a), (|v1 u k i| + |v2 u k i|)) ^ 2 + EOffWeight u k

/-- Upper bound `(28 a² - 6 a) M_b²` for `ThetaExpWeight`. -/
theorem thetaExpWeight_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hM : 0 ≤ M_b)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    ThetaExpWeight u k ≤
      (28 * (a : ℤ) ^ 2 - 6 * (a : ℤ)) * M_b ^ 2 := by
  unfold ThetaExpWeight
  have hsq := pairColSum_sq_le u k hM hu hk
  have hoff := EOffWeight_le u k hu hk
  have h2 : 4 * (2 * (a : ℤ)) ^ 2 + EOffCount a =
      28 * (a : ℤ) ^ 2 - 6 * (a : ℤ) := EOffCount_plus_4s2 a
  have hsum :
      (∑ i : Fin (2 * a), (|v1 u k i| + |v2 u k i|)) ^ 2 + EOffWeight u k ≤
        4 * (2 * (a : ℤ)) ^ 2 * M_b ^ 2 + EOffCount a * M_b ^ 2 :=
    add_le_add hsq hoff
  have hrhs : 4 * (2 * (a : ℤ)) ^ 2 * M_b ^ 2 + EOffCount a * M_b ^ 2 =
      (28 * (a : ℤ) ^ 2 - 6 * (a : ℤ)) * M_b ^ 2 := by
    have hfac : 4 * (2 * (a : ℤ)) ^ 2 * M_b ^ 2 + EOffCount a * M_b ^ 2 =
        (4 * (2 * (a : ℤ)) ^ 2 + EOffCount a) * M_b ^ 2 := by ring
    rw [hfac, h2]
  exact hsum.trans_eq hrhs

/-- Arithmetic inequality between the two coefficient bounds
`(28 a² - 28 a) M_b² ≤ (28 a² - 6 a) M_b²`, for all `a ≥ 3` (and in fact all `a : ℕ`). -/
theorem theta_bound_arithmetic (a : ℕ) {M_b : ℤ} :
    (28 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2 ≤
      (28 * (a : ℤ) ^ 2 - 6 * (a : ℤ)) * M_b ^ 2 := by
  have hdiff : (28 * (a : ℤ) ^ 2 - 6 * (a : ℤ)) * M_b ^ 2 -
      (28 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2 =
      22 * (a : ℤ) * M_b ^ 2 := by ring
  have hnonneg : 0 ≤ 22 * (a : ℤ) * M_b ^ 2 := by
    have ha : 0 ≤ (a : ℤ) := Nat.cast_nonneg a
    have hsq : 0 ≤ M_b ^ 2 := sq_nonneg M_b
    exact mul_nonneg (mul_nonneg (by norm_num) ha) hsq
  linarith

/-- Explicit arithmetic checks at `a = 0, 1, 2, 3` for Priority 6(a). -/
lemma theta_bound_arithmetic_examples :
    (28 * (0 : ℤ) ^ 2 - 28 * (0 : ℤ) = 0 ∧ 28 * (0 : ℤ) ^ 2 - 6 * (0 : ℤ) = 0) ∧
    (28 * (1 : ℤ) ^ 2 - 28 * (1 : ℤ) = 0 ∧ 28 * (1 : ℤ) ^ 2 - 6 * (1 : ℤ) = 22) ∧
    (28 * (2 : ℤ) ^ 2 - 28 * (2 : ℤ) = 56 ∧ 28 * (2 : ℤ) ^ 2 - 6 * (2 : ℤ) = 100) ∧
    (28 * (3 : ℤ) ^ 2 - 28 * (3 : ℤ) = 168 ∧ 28 * (3 : ℤ) ^ 2 - 6 * (3 : ℤ) = 234) := by
  norm_num

/-! ## Matched / unmatched decomposition and the `-28 a` origin -/

/-- Partner relation on columns of `Fin (2*a)`: `(m, a+m)` and `(a+m, m)`. -/
def isPartner {a : ℕ} (i j : Fin (2 * a)) : Prop :=
  (i.val + a = j.val) ∨ (j.val + a = i.val)

instance {a : ℕ} (i j : Fin (2 * a)) : Decidable (isPartner i j) := by
  unfold isPartner
  infer_instance

/-- The unique partner column of `i`. -/
def partnerIdx {a : ℕ} (i : Fin (2 * a)) : Fin (2 * a) :=
  if h : i.val < a then ⟨i.val + a, by omega⟩ else ⟨i.val - a, by omega⟩

lemma isPartner_iff_eq_partnerIdx {a : ℕ} (i j : Fin (2 * a)) :
    isPartner i j ↔ j = partnerIdx i := by
  unfold isPartner partnerIdx
  by_cases hi : i.val < a
  · simp [hi]
    constructor
    · intro h
      rcases h with h | h
      · apply Fin.ext
        simp only
        omega
      · omega
    · intro h
      left
      have := congrArg Fin.val h
      simp only at this
      omega
  · have hige : a ≤ i.val := by omega
    simp [hi]
    constructor
    · intro h
      rcases h with h | h
      · omega
      · apply Fin.ext
        simp only
        omega
    · intro h
      right
      have := congrArg Fin.val h
      simp only at this
      omega

lemma partnerIdx_ne_self {a : ℕ} (i : Fin (2 * a)) : partnerIdx i ≠ i := by
  unfold partnerIdx
  intro h
  have hval := congrArg Fin.val h
  by_cases hi : i.val < a
  · simp [hi] at hval
    omega
  · simp [hi] at hval
    omega

lemma not_isPartner_self {a : ℕ} (i : Fin (2 * a)) : ¬ isPartner i i := by
  intro h
  have h2 := (isPartner_iff_eq_partnerIdx i i).mp h
  exact partnerIdx_ne_self i h2.symm

/-- The 7-term off-diagonal pair weight:
4 terms from `p_i p_j` plus 3 terms from `EOffWeight`. -/
def offPairTerm {a : ℕ} (u k : Fin a → ℤ) (i j : Fin (2 * a)) : ℤ :=
  (|v1 u k i| + |v2 u k i|) * (|v1 u k j| + |v2 u k j|)
    + |v1 u k i| * |v1 u k j|
    + |v2 u k i| * |v2 u k j|
    + |v1 u k i| * |v2 u k j|

/-- Matched off-diagonal pairs `(i, partnerIdx i)`. -/
def matchedWeight {a : ℕ} (u k : Fin a → ℤ) : ℤ :=
  ∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
    if i ≠ j ∧ isPartner i j then offPairTerm u k i j else 0

/-- Unmatched off-diagonal pairs (all ordered pairs `i ≠ j` that are not partners). -/
def unmatchedWeight {a : ℕ} (u k : Fin a → ℤ) : ℤ :=
  ∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
    if i ≠ j ∧ ¬ isPartner i j then offPairTerm u k i j else 0

lemma mul_abs_le_sq_of_abs_le {M_b x y : ℤ} (hM : 0 ≤ M_b)
    (hx : |x| ≤ M_b) (hy : |y| ≤ M_b) :
    |x| * |y| ≤ M_b ^ 2 := by
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hprod : |x| * |y| ≤ M_b * M_b :=
    mul_le_mul hx hy hy0 hM
  simpa [sq] using hprod

/-- Each off-diagonal pair term is bounded by `7 M_b²`. -/
lemma offPairTerm_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hM : 0 ≤ M_b)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b)
    (i j : Fin (2 * a)) :
    offPairTerm u k i j ≤ 7 * M_b ^ 2 := by
  have hv1 := abs_v1_le u k hu hk
  have hv2 := abs_v2_le u k hu hk
  have h11 : |v1 u k i| * |v1 u k j| ≤ M_b ^ 2 := mul_abs_le_sq_of_abs_le hM (hv1 i) (hv1 j)
  have h12 : |v1 u k i| * |v2 u k j| ≤ M_b ^ 2 := mul_abs_le_sq_of_abs_le hM (hv1 i) (hv2 j)
  have h21 : |v2 u k i| * |v1 u k j| ≤ M_b ^ 2 := mul_abs_le_sq_of_abs_le hM (hv2 i) (hv1 j)
  have h22 : |v2 u k i| * |v2 u k j| ≤ M_b ^ 2 := mul_abs_le_sq_of_abs_le hM (hv2 i) (hv2 j)
  have hexp : (|v1 u k i| + |v2 u k i|) * (|v1 u k j| + |v2 u k j|) =
      |v1 u k i| * |v1 u k j| + |v1 u k i| * |v2 u k j| +
        |v2 u k i| * |v1 u k j| + |v2 u k i| * |v2 u k j| := by ring
  unfold offPairTerm
  rw [hexp]
  linarith

/-- Sum of `if i ≠ j ∧ isPartner i j then C else 0` over `j` is exactly `C`. -/
lemma sum_matched_const {a : ℕ} (i : Fin (2 * a)) (C : ℤ) :
    (∑ j : Fin (2 * a), if i ≠ j ∧ isPartner i j then C else 0) = C := by
  rw [Finset.sum_eq_single (partnerIdx i)]
  · have hne : i ≠ partnerIdx i := (partnerIdx_ne_self i).symm
    have hpart : isPartner i (partnerIdx i) :=
      (isPartner_iff_eq_partnerIdx i (partnerIdx i)).mpr rfl
    simp [hne, hpart]
  · intro j _ hne
    have hnot : ¬ (i ≠ j ∧ isPartner i j) := by
      intro h
      exact hne ((isPartner_iff_eq_partnerIdx i j).mp h.2)
    simp [hnot]
  · intro h
    simp at h

/-- Sum of unmatched indicator constants over `j`: `(2a - 2) * C`. -/
lemma sum_unmatched_const_row {a : ℕ} (i : Fin (2 * a)) (C : ℤ) :
    (∑ j : Fin (2 * a), if i ≠ j ∧ ¬ isPartner i j then C else 0) =
      (2 * (a : ℤ) - 2) * C := by
  have hne_self : i ≠ partnerIdx i := (partnerIdx_ne_self i).symm
  have hpoint : ∀ j : Fin (2 * a),
      (if i ≠ j ∧ ¬ isPartner i j then C else 0) +
        (if j = i then C else 0) +
        (if j = partnerIdx i then C else 0) = C := by
    intro j
    by_cases h1 : j = i
    · subst h1
      have hns : ¬ isPartner j j := not_isPartner_self j
      simp [hns, hne_self]
    · by_cases h2 : j = partnerIdx i
      · subst h2
        have hpart : isPartner i (partnerIdx i) :=
          (isPartner_iff_eq_partnerIdx i (partnerIdx i)).mpr rfl
        simp [h1, hpart, hne_self]
      · have hnotpart : ¬ isPartner i j := by
          intro hp
          exact h2 ((isPartner_iff_eq_partnerIdx i j).mp hp)
        have h1' : i ≠ j := Ne.symm h1
        simp [h1', h1, h2, hnotpart]
  have hsum :
      (∑ j : Fin (2 * a),
        ((if i ≠ j ∧ ¬ isPartner i j then C else 0) +
          (if j = i then C else 0) +
          (if j = partnerIdx i then C else 0))) =
      ∑ j : Fin (2 * a), C := by
    apply Finset.sum_congr rfl
    intro j _
    exact hpoint j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have h1 : (∑ j : Fin (2 * a), if j = i then C else 0) = C := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; simp at h
  have h2 : (∑ j : Fin (2 * a), if j = partnerIdx i then C else 0) = C := by
    rw [Finset.sum_eq_single (partnerIdx i)]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; simp at h
  have hconst : (∑ j : Fin (2 * a), C) = (2 * (a : ℤ)) * C := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [h1, h2, hconst] at hsum
  have hrew : (2 * (a : ℤ)) * C = (2 * (a : ℤ) - 2) * C + C + C := by ring
  linarith

lemma matchedWeight_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hM : 0 ≤ M_b)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    matchedWeight u k ≤ (2 * (a : ℤ)) * (7 * M_b ^ 2) := by
  unfold matchedWeight
  have hterm : ∀ i j : Fin (2 * a), offPairTerm u k i j ≤ 7 * M_b ^ 2 :=
    fun i j => offPairTerm_le u k hM hu hk i j
  calc
    (∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
        if i ≠ j ∧ isPartner i j then offPairTerm u k i j else 0)
        ≤ ∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
            if i ≠ j ∧ isPartner i j then (7 * M_b ^ 2) else 0 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          by_cases h : i ≠ j ∧ isPartner i j
          · simp [h, hterm i j]
          · simp [h]
    _ = ∑ i : Fin (2 * a), (7 * M_b ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          exact sum_matched_const i (7 * M_b ^ 2)
    _ = (2 * (a : ℤ)) * (7 * M_b ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring

lemma unmatchedWeight_le {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hM : 0 ≤ M_b)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    unmatchedWeight u k ≤
      (2 * (a : ℤ)) * (2 * (a : ℤ) - 2) * (7 * M_b ^ 2) := by
  unfold unmatchedWeight
  have hterm : ∀ i j : Fin (2 * a), offPairTerm u k i j ≤ 7 * M_b ^ 2 :=
    fun i j => offPairTerm_le u k hM hu hk i j
  calc
    (∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
        if i ≠ j ∧ ¬ isPartner i j then offPairTerm u k i j else 0)
        ≤ ∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
            if i ≠ j ∧ ¬ isPartner i j then (7 * M_b ^ 2) else 0 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          by_cases h : i ≠ j ∧ ¬ isPartner i j
          · simp [h, hterm i j]
          · simp [h]
    _ = ∑ i : Fin (2 * a), (2 * (a : ℤ) - 2) * (7 * M_b ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          exact sum_unmatched_const_row i (7 * M_b ^ 2)
    _ = (2 * (a : ℤ)) * ((2 * (a : ℤ) - 2) * (7 * M_b ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
    _ = (2 * (a : ℤ)) * (2 * (a : ℤ) - 2) * (7 * M_b ^ 2) := by ring

/-- Exact three-way decomposition of the theta-exponent weight. -/
lemma ThetaExpWeight_eq_three_parts {a : ℕ} (u k : Fin a → ℤ) :
    ThetaExpWeight u k =
      diagColWeight u k + matchedWeight u k + unmatchedWeight u k := by
  unfold ThetaExpWeight
  rw [pairColSum_sq_eq]
  -- Combine `crossOffWeight + EOffWeight` into `∑_{i≠j} offPairTerm`.
  have hcombine :
      crossOffWeight u k + EOffWeight u k =
      ∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
        if i = j then (0 : ℤ) else offPairTerm u k i j := by
    unfold crossOffWeight EOffWeight offDiag11 offDiag12 offPairTerm
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · simp [h]
    · simp only [h, ite_false]
      ring_nf
  have hcombine' :
      diagColWeight u k + crossOffWeight u k + EOffWeight u k =
      diagColWeight u k + ∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
        if i = j then (0 : ℤ) else offPairTerm u k i j := by
    rw [add_assoc, hcombine]
  rw [hcombine']
  have hsplit_sum :
      (∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
        if i = j then (0 : ℤ) else offPairTerm u k i j) =
      matchedWeight u k + unmatchedWeight u k := by
    unfold matchedWeight unmatchedWeight
    have hterm : ∀ i j : Fin (2 * a),
        (if i = j then (0 : ℤ) else offPairTerm u k i j) =
          (if i ≠ j ∧ isPartner i j then offPairTerm u k i j else 0) +
          (if i ≠ j ∧ ¬ isPartner i j then offPairTerm u k i j else 0) := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · by_cases hp : isPartner i j <;> simp [hij, hp]
    calc
      (∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
          if i = j then (0 : ℤ) else offPairTerm u k i j)
          = ∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
              ((if i ≠ j ∧ isPartner i j then offPairTerm u k i j else 0) +
                (if i ≠ j ∧ ¬ isPartner i j then offPairTerm u k i j else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact hterm i j
      _ = (∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
              if i ≠ j ∧ isPartner i j then offPairTerm u k i j else 0) +
            (∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
              if i ≠ j ∧ ¬ isPartner i j then offPairTerm u k i j else 0) := by
            simp only [Finset.sum_add_distrib]
  rw [hsplit_sum]
  ring_nf

/-- Exact value of the `-28a` unmatched coefficient bound:
`7 * (2a) * (2a - 2) = 28 a² - 28 a`. -/
lemma unmatchedCount_eq_28a2_sub_28a (a : ℕ) :
    (2 * (a : ℤ)) * (2 * (a : ℤ) - 2) * 7 = 28 * (a : ℤ) ^ 2 - 28 * (a : ℤ) := by
  ring

theorem unmatchedWeight_bound {a : ℕ} {M_b : ℤ} (u k : Fin a → ℤ)
    (hM : 0 ≤ M_b)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    unmatchedWeight u k ≤
      (28 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2 := by
  have h := unmatchedWeight_le u k hM hu hk
  have hrew : (2 * (a : ℤ)) * (2 * (a : ℤ) - 2) * (7 * M_b ^ 2) =
      ((2 * (a : ℤ)) * (2 * (a : ℤ) - 2) * 7) * M_b ^ 2 := by ring
  rw [hrew] at h
  have hcount := unmatchedCount_eq_28a2_sub_28a a
  linarith

/-- Combined Priority 6(a) statement:
the diagonal + off-diagonal theta-exponent weight is bounded by
`(28a² - 6a) M_b²`, the unmatched part by `(28a² - 28a) M_b²`, and
`(28a² - 28a) M_b² ≤ (28a² - 6a) M_b²` for all `a` (in particular `a ≥ 3`). -/
theorem theta_exponent_weight_bounds {a : ℕ} {M_b : ℤ}
    (_ha : 3 ≤ a) (hM : 0 ≤ M_b) (u k : Fin a → ℤ)
    (hu : ∀ m : Fin a, |u m| ≤ M_b) (hk : ∀ m : Fin a, |k m| ≤ M_b) :
    ((28 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2 ≤
        (28 * (a : ℤ) ^ 2 - 6 * (a : ℤ)) * M_b ^ 2) ∧
      (unmatchedWeight u k ≤
        (28 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2) ∧
      (ThetaExpWeight u k ≤
        (28 * (a : ℤ) ^ 2 - 6 * (a : ℤ)) * M_b ^ 2) := by
  refine ⟨theta_bound_arithmetic a, ?_, ?_⟩
  · exact unmatchedWeight_bound u k hM hu hk
  · exact thetaExpWeight_le u k hM hu hk

/-- Corner attainment at `u = M_b`, `k = M_b`: the full weight reaches
`(28a² - 6a) M_b²` and the unmatched part reaches `(28a² - 28a) M_b²`. -/
theorem theta_exp_weight_corner_attained (a : ℕ) {M_b : ℤ} (hM : 0 ≤ M_b) :
    ThetaExpWeight (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) =
      (28 * (a : ℤ) ^ 2 - 6 * (a : ℤ)) * M_b ^ 2 ∧
    unmatchedWeight (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) =
      (28 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2 ∧
    matchedWeight (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) =
      (2 * (a : ℤ)) * (7 * M_b ^ 2) ∧
    diagColWeight (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) =
      4 * (2 * (a : ℤ)) * M_b ^ 2 := by
  have hdiag : diagColWeight (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) =
      4 * (2 * (a : ℤ)) * M_b ^ 2 := by
    unfold diagColWeight
    have hx : ∀ i : Fin (2 * a),
        (|v1 (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) i| +
          |v2 (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) i|) ^ 2 = 4 * M_b ^ 2 := by
      intro i
      have h1 : v1 (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) i = M_b ∨
          v1 (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) i = -M_b := by
        unfold v1; split_ifs <;> simp
      have h2 : v2 (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) i = M_b := by
        unfold v2; split_ifs <;> simp
      rcases h1 with h1 | h1 <;> rw [h1, h2] <;>
        simp [sq, abs_of_nonneg hM, abs_neg] <;> ring
    simp [hx]
    ring
  have hoffterm : ∀ i j : Fin (2 * a),
      offPairTerm (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) i j = 7 * M_b ^ 2 := by
    intro i j
    unfold offPairTerm
    have h1 : |v1 (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) i| = |M_b| := by
      unfold v1; split_ifs <;> simp
    have h2 : |v2 (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) i| = |M_b| := by
      unfold v2; split_ifs <;> simp
    have h3 : |v1 (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) j| = |M_b| := by
      unfold v1; split_ifs <;> simp
    have h4 : |v2 (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) j| = |M_b| := by
      unfold v2; split_ifs <;> simp
    rw [h1, h2, h3, h4, abs_of_nonneg hM]
    ring
  have hmat : matchedWeight (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) =
      (2 * (a : ℤ)) * (7 * M_b ^ 2) := by
    unfold matchedWeight
    have : ∀ i j : Fin (2 * a),
        (if i ≠ j ∧ isPartner i j then
          offPairTerm (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) i j else 0) =
        (if i ≠ j ∧ isPartner i j then (7 * M_b ^ 2) else 0) := by
      intro i j; rw [hoffterm i j]
    simp only [this]
    have hrow : ∀ i : Fin (2 * a),
        (∑ j : Fin (2 * a),
          if i ≠ j ∧ isPartner i j then (7 * M_b ^ 2) else (0 : ℤ)) = 7 * M_b ^ 2 := by
      intro i
      rw [Finset.sum_eq_single (partnerIdx i)]
      · have hne : i ≠ partnerIdx i := (partnerIdx_ne_self i).symm
        have hpart : isPartner i (partnerIdx i) :=
          (isPartner_iff_eq_partnerIdx i (partnerIdx i)).mpr rfl
        simp [hne, hpart]
      · intro j _ hne
        have hnot : ¬ (i ≠ j ∧ isPartner i j) := by
          intro h; exact hne ((isPartner_iff_eq_partnerIdx i j).mp h.2)
        simp [hnot]
      · intro h; simp at h
    calc
      (∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
          if i ≠ j ∧ isPartner i j then (7 * M_b ^ 2) else 0)
          = ∑ i : Fin (2 * a), (7 * M_b ^ 2) :=
            Finset.sum_congr rfl (fun i _ => hrow i)
      _ = (2 * (a : ℤ)) * (7 * M_b ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            ring
  have hunm : unmatchedWeight (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) =
      (28 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2 := by
    unfold unmatchedWeight
    have : ∀ i j : Fin (2 * a),
        (if i ≠ j ∧ ¬ isPartner i j then
          offPairTerm (fun _ : Fin a => M_b) (fun _ : Fin a => M_b) i j else 0) =
        (if i ≠ j ∧ ¬ isPartner i j then (7 * M_b ^ 2) else 0) := by
      intro i j; rw [hoffterm i j]
    simp only [this]
    have hrow : ∀ i : Fin (2 * a),
        (∑ j : Fin (2 * a),
          if i ≠ j ∧ ¬ isPartner i j then (7 * M_b ^ 2) else (0 : ℤ)) =
        (2 * (a : ℤ) - 2) * (7 * M_b ^ 2) := by
      intro i
      exact sum_unmatched_const_row i (7 * M_b ^ 2)
    calc
      (∑ i : Fin (2 * a), ∑ j : Fin (2 * a),
          if i ≠ j ∧ ¬ isPartner i j then (7 * M_b ^ 2) else 0)
          = ∑ i : Fin (2 * a), (2 * (a : ℤ) - 2) * (7 * M_b ^ 2) :=
            Finset.sum_congr rfl (fun i _ => hrow i)
      _ = (2 * (a : ℤ)) * ((2 * (a : ℤ) - 2) * (7 * M_b ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            ring
      _ = (28 * (a : ℤ) ^ 2 - 28 * (a : ℤ)) * M_b ^ 2 := by ring
  refine ⟨?_, hunm, hmat, hdiag⟩
  rw [ThetaExpWeight_eq_three_parts, hdiag, hmat, hunm]
  ring

end BalancedBoxNetLean4
