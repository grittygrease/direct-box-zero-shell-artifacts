import Mathlib

namespace EllipticNetDegree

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

def stangeOmegaExponent {m : ℕ} (v : Fin m → ℤ) : ℤ :=
  (-1 : ℤ) +
    (∑ i : Fin m, (2 * v i ^ 2 - v i * (∑ j : Fin m, v j))) +
    pairSum v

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

lemma qPlus_const {m h : ℕ} :
    qPlus (fun _ : Fin m => (h : ℤ)) = ((m * (m + 1) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
  have h2 := qPlus_eq_half (fun _ : Fin m => (h : ℤ))
  have hsum1 : (∑ _i : Fin m, (h : ℤ)) = (m : ℤ) * (h : ℤ) := by simp [Finset.sum_const]
  have hsum2 : (∑ _i : Fin m, (h : ℤ) ^ 2) = (m : ℤ) * (h : ℤ) ^ 2 := by simp [Finset.sum_const]
  have hnat : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    have hev : Even (m * (m + 1)) := Nat.even_mul_succ_self m
    rcases hev with ⟨k, hk⟩
    have hk2 : m * (m + 1) = 2 * k := by omega
    rw [hk2, Nat.mul_div_right k (by norm_num : 0 < 2)]
  have hcast : ((m * (m + 1) / 2 : ℕ) : ℤ) * 2 = (m : ℤ) * (m + 1) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hnat
    push_cast at this ⊢
    omega
  have hrhs : ((m * (m + 1) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 * 2 =
      ((m : ℤ) * (h : ℤ)) ^ 2 + (m : ℤ) * (h : ℤ) ^ 2 := by
    calc
      ((m * (m + 1) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 * 2 =
          (((m * (m + 1) / 2 : ℕ) : ℤ) * 2) * (h : ℤ) ^ 2 := by ring
      _ = (m : ℤ) * (m + 1) * (h : ℤ) ^ 2 := by rw [hcast]
      _ = ((m : ℤ) * (h : ℤ)) ^ 2 + (m : ℤ) * (h : ℤ) ^ 2 := by ring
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

lemma qPlus_le_box {m : ℕ} {h : ℕ} (v : Fin m → ℤ)
    (hv : ∀ i : Fin m, |v i| ≤ (h : ℤ)) :
    qPlus v ≤ ((m * (m + 1) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 := by
  have hSabs : |(∑ i : Fin m, v i)| ≤ ∑ i : Fin m, |v i| :=
    Finset.abs_sum_le_sum_abs (fun i : Fin m => v i) Finset.univ
  have hsum_abs : (∑ i : Fin m, |v i|) ≤ (m : ℤ) * (h : ℤ) := by
    have h1 : (∑ i : Fin m, |v i|) ≤ ∑ _i : Fin m, (h : ℤ) :=
      Finset.sum_le_sum (fun i _ => hv i)
    have h2 : (∑ _i : Fin m, (h : ℤ)) = (m : ℤ) * (h : ℤ) := by simp [Finset.sum_const]
    exact h1.trans_eq h2
  have hS_bound : |(∑ i : Fin m, v i)| ≤ (m : ℤ) * (h : ℤ) := hSabs.trans hsum_abs
  have hS_sq : (∑ i : Fin m, v i) ^ 2 ≤ ((m : ℤ) * (h : ℤ)) ^ 2 := by
    exact (sq_le_sq).mpr (by simpa using hS_bound)
  have hN_sum : (∑ i : Fin m, v i ^ 2) ≤ (m : ℤ) * (h : ℤ) ^ 2 := by
    have h1 : (∑ i : Fin m, v i ^ 2) ≤ ∑ _i : Fin m, (h : ℤ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hvi := hv i
      exact (sq_le_sq).mpr (by simpa using hvi)
    have h2 : (∑ _i : Fin m, (h : ℤ) ^ 2) = (m : ℤ) * (h : ℤ) ^ 2 := by simp [Finset.sum_const]
    exact h1.trans_eq h2
  have hhalf := qPlus_eq_half v
  have h2q : 2 * qPlus v ≤ (m : ℤ) * (m + 1) * (h : ℤ) ^ 2 := by
    rw [hhalf]
    nlinarith [hS_sq, hN_sum]
  have hcoef : ((m * (m + 1) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 * 2 =
      (m : ℤ) * (m + 1) * (h : ℤ) ^ 2 := by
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
      ((m * (m + 1) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 * 2 =
          (((m * (m + 1) / 2 : ℕ) : ℤ) * 2) * (h : ℤ) ^ 2 := by ring
      _ = (m : ℤ) * (m + 1) * (h : ℤ) ^ 2 := by rw [hcast]
  omega

lemma qPlus_box_max {m : ℕ} {h : ℕ} (v : Fin m → ℤ)
    (hv : ∀ i : Fin m, |v i| ≤ (h : ℤ)) :
    qPlus v - 1 ≤ ((m * (m + 1) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 - 1 := by
  have h := qPlus_le_box v hv
  omega

lemma qPlus_box_attained (m h : ℕ) :
    qPlus (fun _ : Fin m => (h : ℤ)) - 1 =
      ((m * (m + 1) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 - 1 := by
  rw [qPlus_const]

lemma cleared_degree_box_max {m : ℕ} {h : ℕ} (v : Fin m → ℤ)
    (hv : ∀ i : Fin m, |v i| ≤ (h : ℤ)) :
    stangeClearedExponent v ≤ ((m * (m + 1) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 - 1 := by
  rw [stangeClearedExponent_eq_qPlus_sub_one]
  exact qPlus_box_max v hv

lemma cleared_degree_box_attained (m h : ℕ) :
    stangeClearedExponent (fun _ : Fin m => (h : ℤ)) =
      ((m * (m + 1) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 - 1 := by
  rw [stangeClearedExponent_eq_qPlus_sub_one]
  exact qPlus_box_attained m h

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

end EllipticNetDegree

#print axioms EllipticNetDegree.stangeOmegaExponent_eq_qMinus_sub_one
#print axioms EllipticNetDegree.stangeClearedExponent_eq_qPlus_sub_one
#print axioms EllipticNetDegree.cleared_degree_box_max
#print axioms EllipticNetDegree.cleared_degree_box_attained
#print axioms EllipticNetDegree.qPlus_stange_symmetry
#print axioms EllipticNetDegree.qPlus_ge_one_of_ne_zero
