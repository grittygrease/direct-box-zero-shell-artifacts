import VoronoiHalving6sFullLean4.BoxBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Kronecker tie-break matrix `D₂`

Explicit symmetric integer matrix `D₂` on `Fin s` whose base-`W` digits encode the
unordered pair products `x_i x_j`, with `W = 4 M^2 + 1` large enough to avoid carries
on the box `‖x‖_∞ ≤ M`:

* `pairIdx i j` enumerates unordered pairs `{i,j}` in `[0, s(s+1)/2)`.
* `D₂` is positive definite (Gershgorin/geometric-sum domination).
* `xᵀ D₂ x = yᵀ D₂ y` on the box implies `x = y` or `x = -y`.
* For sufficiently small explicit `ε₀ > 0`, `G_ε = G + ε • D₂` is positive definite and
  has no non-antipodal ties on the box, matching lexicographic `(Q_G, Q_{D₂})`.
-/

namespace VoronoiHalving6sFullLean4

open scoped BigOperators
open Matrix

noncomputable section

/-! ## Triangular pair index -/

/-- Block start for unordered pairs whose smaller index is `a`. -/
def tri (s a : ℕ) : ℕ := ∑ k ∈ Finset.range a, (s - k)

lemma tri_succ (s a : ℕ) : tri s (a + 1) = tri s a + (s - a) := by
  simp [tri, Finset.sum_range_succ]

lemma tri_zero (s : ℕ) : tri s 0 = 0 := by simp [tri]

lemma tri_lt_succ {s a : ℕ} (ha : a < s) : tri s a < tri s (a + 1) := by
  rw [tri_succ]
  have : 0 < s - a := Nat.sub_pos_of_lt ha
  omega

lemma tri_self_mul_two (s : ℕ) : 2 * tri s s = s * (s + 1) := by
  have hreflect : tri s s = ∑ j ∈ Finset.range s, (j + 1) := by
    have h := Finset.sum_range_reflect (fun j => j + 1) s
    rw [tri]
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    omega
  rw [hreflect, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rcases s with _ | k
  · simp
  · have hsum := Finset.sum_range_id_mul_two (k + 1)
    simp only [Nat.add_sub_cancel] at hsum
    nlinarith [hsum]

lemma tri_self (s : ℕ) : tri s s = s * (s + 1) / 2 := by
  have h2 : 2 * tri s s = s * (s + 1) := tri_self_mul_two s
  have heven : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self s)
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by omega)

lemma tri_le {s a b : ℕ} (hab : a ≤ b) (hb : b ≤ s) : tri s a ≤ tri s b := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      exact le_rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with h | h
      · subst h; exact le_rfl
      · have hk : k < s := by omega
        exact le_trans (ih (by omega) (by omega)) (le_of_lt (tri_lt_succ hk))

/-- Explicit symmetric pair index of the unordered pair `{i, j}` in `[0, s(s+1)/2)`. -/
def pairIdx {s : ℕ} (i j : Fin s) : ℕ :=
  tri s (min i.val j.val) + (max i.val j.val - min i.val j.val)

lemma pairIdx_comm {s : ℕ} (i j : Fin s) : pairIdx i j = pairIdx j i := by
  simp [pairIdx, Nat.min_comm, Nat.max_comm]

lemma pairIdx_lt {s : ℕ} (i j : Fin s) : pairIdx i j < s * (s + 1) / 2 := by
  unfold pairIdx
  set a := min i.val j.val
  set b := max i.val j.val
  have hab : a ≤ b := min_le_max
  have hb : b < s := max_lt i.isLt j.isLt
  have ha : a < s := lt_of_le_of_lt hab hb
  have h1 : b - a < s - a := by omega
  have h2 : tri s a + (b - a) < tri s a + (s - a) := by omega
  have h3 : tri s a + (s - a) = tri s (a + 1) := (tri_succ s a).symm
  have h4 : tri s (a + 1) ≤ tri s s := tri_le (by omega) (le_refl s)
  have h5 : tri s s = s * (s + 1) / 2 := tri_self s
  omega

lemma pairIdx_nat_inj {s a b c d : ℕ} (ha : a ≤ b) (hb : b < s)
    (hc : c ≤ d) (hd : d < s)
    (heq : tri s a + (b - a) = tri s c + (d - c)) : a = c ∧ b = d := by
  by_cases hac : a ≤ c
  · by_cases heqac : a = c
    · subst heqac; constructor <;> omega
    · have hlt : a < c := lt_of_le_of_ne hac heqac
      have h1 : tri s a + (b - a) < tri s (a + 1) := by
        have h := tri_succ s a
        have hlt2 : b - a < s - a := by omega
        omega
      have h2 : tri s (a + 1) ≤ tri s c := tri_le (by omega) (by omega)
      have h3 : tri s c ≤ tri s c + (d - c) := Nat.le_add_right _ _
      omega
  · have hca : c < a := by omega
    have h1 : tri s c + (d - c) < tri s (c + 1) := by
      have h := tri_succ s c
      have hlt2 : d - c < s - c := by omega
      omega
    have h2 : tri s (c + 1) ≤ tri s a := tri_le (by omega) (by omega)
    have h3 : tri s a ≤ tri s a + (b - a) := Nat.le_add_right _ _
    omega

lemma pairIdx_eq_unordered {s : ℕ} {i j i' j' : Fin s}
    (h : pairIdx i j = pairIdx i' j') :
    (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  unfold pairIdx at h
  have hn := pairIdx_nat_inj (s := s) (a := min i.val j.val) (b := max i.val j.val)
      (c := min i'.val j'.val) (d := max i'.val j'.val)
      (min_le_max) (max_lt i.isLt j.isLt) (min_le_max) (max_lt i'.isLt j'.isLt) h
  rcases hn with ⟨hmin, hmax⟩
  by_cases hle : i.val ≤ j.val
  · have hmin_i : i.val = min i'.val j'.val := by
      have hh := hmin; rw [min_eq_left hle] at hh; exact hh
    have hmax_j : j.val = max i'.val j'.val := by
      have hh := hmax; rw [max_eq_right hle] at hh; exact hh
    by_cases hle' : i'.val ≤ j'.val
    · have h1 : i.val = i'.val := by
        have hh := hmin_i; rw [min_eq_left hle'] at hh; exact hh
      have h2 : j.val = j'.val := by
        have hh := hmax_j; rw [max_eq_right hle'] at hh; exact hh
      left; exact ⟨Fin.ext h1, Fin.ext h2⟩
    · have hle'2 : j'.val ≤ i'.val := by omega
      have h1 : i.val = j'.val := by
        have hh := hmin_i; rw [min_eq_right hle'2] at hh; exact hh
      have h2 : j.val = i'.val := by
        have hh := hmax_j; rw [max_eq_left hle'2] at hh; exact hh
      right; exact ⟨Fin.ext h1, Fin.ext h2⟩
  · have hle2 : j.val ≤ i.val := by omega
    have hmin_j : j.val = min i'.val j'.val := by
      have hh := hmin; rw [min_eq_right hle2] at hh; exact hh
    have hmax_i : i.val = max i'.val j'.val := by
      have hh := hmax; rw [max_eq_left hle2] at hh; exact hh
    by_cases hle' : i'.val ≤ j'.val
    · have h1 : j.val = i'.val := by
        have hh := hmin_j; rw [min_eq_left hle'] at hh; exact hh
      have h2 : i.val = j'.val := by
        have hh := hmax_i; rw [max_eq_right hle'] at hh; exact hh
      right; exact ⟨Fin.ext h2, Fin.ext h1⟩
    · have hle'2 : j'.val ≤ i'.val := by omega
      have h1 : j.val = j'.val := by
        have hh := hmin_j; rw [min_eq_right hle'2] at hh; exact hh
      have h2 : i.val = i'.val := by
        have hh := hmax_i; rw [max_eq_left hle'2] at hh; exact hh
      left; exact ⟨Fin.ext h2, Fin.ext h1⟩

lemma pairIdx_inj_of_ne {s : ℕ} {i j j' : Fin s} (hj' : j' ≠ i)
    (h : pairIdx i j = pairIdx i j') : j = j' := by
  rcases pairIdx_eq_unordered h with ⟨_, h2⟩ | ⟨hi, _⟩
  · exact h2
  · exact absurd hi.symm hj'

/-- Geometric sum `∑_{k<N} W^k`. -/
def geomSum (W N : ℕ) : ℕ := ∑ k ∈ Finset.range N, W ^ k

lemma geomSum_le_pow {W N : ℕ} (hW : 2 ≤ W) : geomSum W N ≤ W ^ N := by
  induction N with
  | zero => simp [geomSum]
  | succ n ih =>
      unfold geomSum at ih ⊢
      rw [Finset.sum_range_succ]
      have hpow : 0 < W ^ n := by positivity
      have h2 : W ^ n + W ^ n ≤ W ^ n * W := by nlinarith
      calc (∑ k ∈ Finset.range n, W ^ k) + W ^ n
          ≤ W ^ n + W ^ n := by omega
        _ ≤ W ^ n * W := h2
        _ = W ^ (n + 1) := by rw [pow_succ, mul_comm]

/-! ## Explicit matrix `D₂` and Kronecker-bound components -/

/-- Base `W = 4 M^2 + 1`. -/
def W (M : ℕ) : ℕ := 4 * M ^ 2 + 1

/-- Number of unordered pairs `s(s+1)/2`. -/
def Npairs (s : ℕ) : ℕ := s * (s + 1) / 2

/-- Diagonal shift `2 s W^{N+1}`. -/
def Kdiag (s M : ℕ) : ℕ := 2 * s * (W M) ^ (Npairs s + 1)

/-- Explicit integer Kronecker tie-break matrix `D₂`. -/
def D2 (s M : ℕ) : Matrix (Fin s) (Fin s) ℤ :=
  fun i j =>
    if i = j then (Kdiag s M : ℤ) + 2 * (W M : ℤ) ^ pairIdx i j
    else (W M : ℤ) ^ pairIdx i j

/-- Real cast of `D₂`. -/
def D2R (s M : ℕ) : Matrix (Fin s) (Fin s) ℝ := matZtoR (D2 s M)

/-- Matrix of pair weights `W^{pairIdx i j}`, with doubled diagonal. -/
def Cmat (s M : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  fun i j => if i = j then 2 * (W M : ℝ) ^ pairIdx i j else (W M : ℝ) ^ pairIdx i j

lemma W_pos (M : ℕ) : 0 < W M := by unfold W; positivity

lemma W_ge_one (M : ℕ) : 1 ≤ W M := W_pos M

lemma W_ge_two {M : ℕ} (hM : 1 ≤ M) : 2 ≤ W M := by
  unfold W
  nlinarith

lemma W_ge_five {M : ℕ} (hM : 1 ≤ M) : 5 ≤ W M := by
  unfold W
  nlinarith

lemma Npairs_pos {s : ℕ} (hs : 0 < s) : 0 < Npairs s := by
  unfold Npairs
  have h2 : 2 ≤ s * (s + 1) := by nlinarith
  exact Nat.div_pos h2 (by norm_num)

lemma D2_transpose (s M : ℕ) : (D2 s M)ᵀ = D2 s M := by
  ext i j
  by_cases h : i = j
  · subst h; simp [D2]
  · have h' : j ≠ i := Ne.symm h
    simp [D2, h, h', pairIdx_comm]

lemma D2R_transpose (s M : ℕ) : (D2R s M)ᵀ = D2R s M := by
  unfold D2R
  rw [matZtoR_transpose, D2_transpose]

lemma D2R_eq (s M : ℕ) :
    D2R s M = (Kdiag s M : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ) + Cmat s M := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [D2R, D2, Cmat, matZtoR]
  · simp [D2R, D2, Cmat, matZtoR, h]

/-! ## Quadratic form helpers for real matrices -/

lemma qfR_add_mat {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    qfR (A + B) v = qfR A v + qfR B v := by
  unfold qfR
  rw [Matrix.add_mulVec, dotProduct_add]

lemma qfR_smul_mat {s : ℕ} (c : ℝ) (A : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    qfR (c • A) v = c * qfR A v := by
  unfold qfR
  rw [Matrix.smul_mulVec, dotProduct_smul]
  simp [smul_eq_mul]

lemma qfR_one_mat {s : ℕ} (v : Fin s → ℝ) :
    qfR (1 : Matrix (Fin s) (Fin s) ℝ) v = ∑ i : Fin s, v i ^ 2 := by
  unfold qfR
  simp [dotProduct, Matrix.mulVec, Matrix.one_apply, pow_two]

lemma qfR_eq_sum {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    qfR H v = ∑ i : Fin s, ∑ j : Fin s, v i * H i j * v j := by
  simp only [qfR, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qfR_D2R_eq (s M : ℕ) (v : Fin s → ℝ) :
    qfR (D2R s M) v =
      (Kdiag s M : ℝ) * (∑ i : Fin s, v i ^ 2) + qfR (Cmat s M) v := by
  rw [D2R_eq, qfR_add_mat, qfR_smul_mat, qfR_one_mat]

/-! ## Positivity of `D₂` -/

lemma sum_sq_pos {s : ℕ} {v : Fin s → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : Fin s, v i ^ 2 := by
  by_contra hle
  push Not at hle
  have hzero : ∀ i, v i = 0 := by
    intro i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin s)), 0 ≤ v j ^ 2 :=
      fun j _ => sq_nonneg _
    have hle_i : v i ^ 2 ≤ ∑ j : Fin s, v j ^ 2 :=
      Finset.single_le_sum hnonneg (Finset.mem_univ i)
    have hsq0 : v i ^ 2 ≤ 0 := hle_i.trans hle
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hsq0 (sq_nonneg _))
  exact hv (funext hzero)

lemma qfR_C_abs_le {s : ℕ} (hs : 0 < s) (M : ℕ) (v : Fin s → ℝ) :
    |qfR (Cmat s M) v| ≤
      (∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j|) * (∑ i : Fin s, v i ^ 2) := by
  by_cases hv : v = 0
  · subst hv
    simp [qfR]
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin s))
      (fun i => |v i|) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    set Mv := |v i0|
    have hMv_nonneg : 0 ≤ Mv := abs_nonneg _
    have hvi_le : ∀ i : Fin s, |v i| ≤ Mv := fun i => hi0 i (Finset.mem_univ i)
    have hMv_sq_le : Mv ^ 2 ≤ ∑ i : Fin s, v i ^ 2 := by
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin s)), 0 ≤ v j ^ 2 :=
        fun j _ => sq_nonneg _
      have hle := Finset.single_le_sum hnonneg (Finset.mem_univ i0)
      simpa [Mv, sq_abs] using hle
    have hT_nonneg : 0 ≤ ∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [qfR_eq_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _) ?_
    have hinner : ∀ i : Fin s,
        ∑ j : Fin s, |v i * Cmat s M i j * v j| ≤
          ∑ j : Fin s, |Cmat s M i j| * Mv ^ 2 := by
      intro i
      refine Finset.sum_le_sum fun j _ => ?_
      have hC : 0 ≤ |Cmat s M i j| := abs_nonneg _
      calc |v i * Cmat s M i j * v j|
          = |v i| * |Cmat s M i j| * |v j| := by rw [abs_mul, abs_mul]
        _ ≤ Mv * |Cmat s M i j| * Mv := by
            have h1 : |v i| * |Cmat s M i j| ≤ Mv * |Cmat s M i j| :=
              mul_le_mul_of_nonneg_right (hvi_le i) hC
            exact mul_le_mul h1 (hvi_le j) (abs_nonneg _) (mul_nonneg hMv_nonneg hC)
        _ = |Cmat s M i j| * Mv ^ 2 := by ring
    refine le_trans (Finset.sum_le_sum fun i _ => hinner i) ?_
    have hsum : ∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j| * Mv ^ 2 =
        (∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j|) * Mv ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left hMv_sq_le hT_nonneg

/-- Off-diagonal row sum bound by the geometric sum. -/
lemma row_offdiag_le_geomSum {s M : ℕ} (i : Fin s) :
    ∑ j ∈ (Finset.univ.erase i), W M ^ pairIdx i j ≤ geomSum (W M) (Npairs s) := by
  classical
  set S := (Finset.univ.erase i : Finset (Fin s))
  set f : Fin s → ℕ := fun j => pairIdx i j
  have hinj : Set.InjOn f (S : Set (Fin s)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S, Finset.mem_erase, Finset.mem_univ, and_true] at hx hy
    by_contra hne
    -- `pairIdx_eq_unordered`: either x = y or i = y and x = i.
    rcases pairIdx_eq_unordered hxy with ⟨_, h2⟩ | ⟨hi, hxi⟩
    · exact hne h2
    · exact hy hi.symm
  have hsub : S.image f ⊆ Finset.range (Npairs s) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    simp only [Finset.mem_range]
    exact pairIdx_lt i j
  have hsum_img : ∑ k ∈ S.image f, W M ^ k = ∑ j ∈ S, W M ^ (f j) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact hinj hx hy hxy
  have hle : ∑ k ∈ S.image f, W M ^ k ≤ ∑ k ∈ Finset.range (Npairs s), W M ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => Nat.zero_le _)
  rw [hsum_img] at hle
  simpa [geomSum, S, f] using hle

lemma row_abs_sum_le {s M : ℕ} (hW : 2 ≤ W M) (i : Fin s) :
    ∑ j : Fin s, |Cmat s M i j| ≤ 3 * (W M : ℝ) ^ Npairs s := by
  classical
  have hsplit : ∑ j : Fin s, |Cmat s M i j| =
      |Cmat s M i i| + ∑ j ∈ (Finset.univ.erase i), |Cmat s M i j| := by
    rw [Finset.add_sum_erase (Finset.univ : Finset (Fin s))
      (fun j => |Cmat s M i j|) (Finset.mem_univ i)]
  have hdiag : |Cmat s M i i| = 2 * (W M : ℝ) ^ pairIdx i i := by
    simp [Cmat, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * (W M : ℝ) ^ pairIdx i i)]
  have hdiag_le : (W M : ℝ) ^ pairIdx i i ≤ (W M : ℝ) ^ Npairs s := by
    exact_mod_cast Nat.pow_le_pow_right (W_pos M) (Nat.le_of_lt (pairIdx_lt i i))
  have hoff_eq : ∀ j ∈ (Finset.univ.erase i), |Cmat s M i j| = (W M : ℝ) ^ pairIdx i j := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne : i ≠ j := Ne.symm hji
    simp [Cmat, hne, abs_of_nonneg (by positivity : 0 ≤ (W M : ℝ) ^ pairIdx i j)]
  have hoff_le_nat : ∑ j ∈ (Finset.univ.erase i), W M ^ pairIdx i j ≤ geomSum (W M) (Npairs s) :=
    row_offdiag_le_geomSum i
  have hgeom : geomSum (W M) (Npairs s) ≤ W M ^ Npairs s := geomSum_le_pow hW
  have hoff_le : ∑ j ∈ (Finset.univ.erase i), |Cmat s M i j| ≤ (W M : ℝ) ^ Npairs s := by
    have hsum_eq : ∑ j ∈ (Finset.univ.erase i), |Cmat s M i j| =
        ∑ j ∈ (Finset.univ.erase i), (W M : ℝ) ^ pairIdx i j :=
      Finset.sum_congr rfl hoff_eq
    rw [hsum_eq]
    have hnat : (∑ j ∈ (Finset.univ.erase i), W M ^ pairIdx i j : ℕ) ≤ W M ^ Npairs s :=
      le_trans hoff_le_nat hgeom
    exact_mod_cast hnat
  rw [hsplit, hdiag]
  have hdiag_le2 : 2 * (W M : ℝ) ^ pairIdx i i ≤ 2 * (W M : ℝ) ^ Npairs s :=
    mul_le_mul_of_nonneg_left hdiag_le (by norm_num)
  linarith

lemma Cmat_abs_sum_le_geom {s M : ℕ} (hW : 2 ≤ W M) :
    (∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j|) ≤
      3 * (s : ℝ) * (W M : ℝ) ^ Npairs s := by
  calc (∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j|)
      ≤ ∑ _i : Fin s, 3 * (W M : ℝ) ^ Npairs s :=
        Finset.sum_le_sum fun i _ => row_abs_sum_le hW i
    _ = (s : ℝ) * (3 * (W M : ℝ) ^ Npairs s) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = 3 * (s : ℝ) * (W M : ℝ) ^ Npairs s := by ring

lemma Cmat_abs_sum_lt_Kdiag {s M : ℕ} (hs : 0 < s) (hW : 2 ≤ W M) :
    (∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j|) < (Kdiag s M : ℝ) := by
  refine lt_of_le_of_lt (Cmat_abs_sum_le_geom hW) ?_
  have hWpos : (0 : ℝ) < (W M : ℝ) := by exact_mod_cast W_pos M
  have hWNpos : (0 : ℝ) < (W M : ℝ) ^ Npairs s := pow_pos hWpos _
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hW2 : (2 : ℝ) ≤ (W M : ℝ) := by exact_mod_cast hW
  have hKW : (Kdiag s M : ℝ) = 2 * (s : ℝ) * (W M : ℝ) ^ (Npairs s + 1) := by
    simp [Kdiag, Nat.cast_mul, Nat.cast_pow]
  rw [hKW, pow_succ]
  have h1 : 3 * (s : ℝ) * (W M : ℝ) ^ Npairs s <
      2 * (s : ℝ) * (W M : ℝ) * (W M : ℝ) ^ Npairs s := by
    have hfactor : (0 : ℝ) < (s : ℝ) * (W M : ℝ) ^ Npairs s := mul_pos hsR hWNpos
    have : (3 : ℝ) < 2 * (W M : ℝ) := by linarith
    nlinarith [mul_lt_mul_of_pos_right this hfactor]
  nlinarith [h1]

/-- `D₂` is positive definite for `s > 0` and `M ≥ 1`. -/
lemma D2R_posDef_of_M_pos {s M : ℕ} (hs : 0 < s) (hM : 1 ≤ M) :
    (D2R s M).PosDef := by
  have hsym : (D2R s M)ᵀ = D2R s M := D2R_transpose s M
  have hHerm : (D2R s M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsym
  have hW : 2 ≤ W M := W_ge_two hM
  have hTlt : (∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j|) < (Kdiag s M : ℝ) :=
    Cmat_abs_sum_lt_Kdiag hs hW
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro v hv
  have hq : star v ⬝ᵥ (D2R s M).mulVec v = qfR (D2R s M) v := by
    simp [qfR]
  rw [hq, qfR_D2R_eq]
  have hSpos : 0 < ∑ i : Fin s, v i ^ 2 := sum_sq_pos hv
  have hCbound := qfR_C_abs_le hs M v
  have hneg : -(qfR (Cmat s M) v) ≤ |qfR (Cmat s M) v| := neg_le_abs _
  have hTnonneg : 0 ≤ ∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hCS : |qfR (Cmat s M) v| ≤
      (∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j|) * (∑ i : Fin s, v i ^ 2) := hCbound
  have hCSlt : (∑ i : Fin s, ∑ j : Fin s, |Cmat s M i j|) * (∑ i : Fin s, v i ^ 2) <
      (Kdiag s M : ℝ) * (∑ i : Fin s, v i ^ 2) :=
    mul_lt_mul_of_pos_right hTlt hSpos
  have hsum := add_le_add_left (le_trans hneg hCS) ((Kdiag s M : ℝ) * ∑ i : Fin s, v i ^ 2)
  have hpos : (0 : ℝ) < ((Kdiag s M : ℝ) * (∑ i : Fin s, v i ^ 2) - |qfR (Cmat s M) v|) := by
    linarith
  linarith

/-- `D₂` is positive definite when `M = 0` (then `W = 1`). -/
lemma D2R_posDef_of_M_zero {s : ℕ} (hs : 0 < s) : (D2R s 0).PosDef := by
  have hsym : (D2R s 0)ᵀ = D2R s 0 := D2R_transpose s 0
  have hHerm : (D2R s 0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsym
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro v hv
  have hq : star v ⬝ᵥ (D2R s 0).mulVec v = qfR (D2R s 0) v := by
    simp [qfR]
  rw [hq]
  -- For M=0: W=1, K=2s, D2R = (2s+1)I + J, so qf = (2s+1)S + (∑ v_i)^2.
  have hW1 : W 0 = 1 := by unfold W; norm_num
  have hK : Kdiag s 0 = 2 * s := by
    unfold Kdiag
    rw [hW1]
    simp
  have hD_entry : ∀ i j : Fin s,
      D2R s 0 i j = ((2 * (s : ℝ) + 1) * (if i = j then 1 else 0) + 1) := by
    intro i j
    rw [D2R, matZtoR_apply, D2, hK, hW1]
    by_cases h : i = j
    · subst h
      simp
      ring
    · simp [h]
  -- direct quadratic evaluation
  have hqf : qfR (D2R s 0) v = ((2 * (s : ℝ) + 1) * (∑ i : Fin s, v i ^ 2))
      + (∑ i : Fin s, v i) ^ 2 := by
    rw [qfR_eq_sum]
    have hterm : ∀ i : Fin s, ∀ j : Fin s,
        v i * D2R s 0 i j * v j =
        (2 * (s : ℝ) + 1) * (if i = j then v i * v j else 0) + v i * v j := by
      intro i j
      rw [hD_entry i j]
      by_cases h : i = j
      · subst h
        simp
        ring
      · simp [h]
    calc ∑ i : Fin s, ∑ j : Fin s,
          v i * D2R s 0 i j * v j
        = ∑ i : Fin s, ∑ j : Fin s,
          ((2 * (s : ℝ) + 1) * (if i = j then v i * v j else 0) + v i * v j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      _ = (2 * (s : ℝ) + 1) * (∑ i : Fin s, ∑ j : Fin s, (if i = j then v i * v j else 0))
          + ∑ i : Fin s, ∑ j : Fin s, v i * v j := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (2 * (s : ℝ) + 1) * (∑ i : Fin s, v i ^ 2) + (∑ i : Fin s, v i) ^ 2 := by
          congr 2
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp
            ring
          · rw [sq, Finset.sum_mul_sum]
  rw [hqf]
  have hSpos : 0 < ∑ i : Fin s, v i ^ 2 := sum_sq_pos hv
  have hsq_nonneg : 0 ≤ (∑ i : Fin s, v i) ^ 2 := sq_nonneg _
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hcoef : 0 < 2 * (s : ℝ) + 1 := by linarith
  nlinarith [mul_pos hcoef hSpos]

/-- `D₂` is positive definite for all `s, M`. -/
theorem D2R_posDef (s M : ℕ) : (D2R s M).PosDef := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · -- `s = 0`: no nonzero vectors
    have hsym : (D2R 0 M)ᵀ = D2R 0 M := D2R_transpose 0 M
    have hHerm : (D2R 0 M).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hsym
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
    intro v hv
    exfalso
    apply hv
    funext i
    exact Fin.elim0 i
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact D2R_posDef_of_M_zero hs
    · exact D2R_posDef_of_M_pos hs hM

/-! ## Tie elimination on the box -/

/-- Integer quadratic form `∑ i, ∑ j, x i * H i j * x j`. -/
def qZi {s : ℕ} (H : Matrix (Fin s) (Fin s) ℤ) (x : ZVec s) : ℤ :=
  ∑ i : Fin s, ∑ j : Fin s, x i * H i j * x j

lemma qZ_matZtoR_eq_intCast {s : ℕ} (H : Matrix (Fin s) (Fin s) ℤ) (x : ZVec s) :
    qZ (matZtoR H) x = (qZi H x : ℝ) := by
  rw [qZ_def]
  simp only [qZi, Int.cast_sum, Int.cast_mul, matZtoR_apply]

lemma qZi_D2_eq (s M : ℕ) (x : ZVec s) :
    qZi (D2 s M) x =
      (Kdiag s M : ℤ) * (∑ i : Fin s, x i * x i) +
        ∑ i : Fin s, ∑ j : Fin s,
          (if i = j then (2 : ℤ) else 1) * (W M : ℤ) ^ pairIdx i j * (x i * x j) := by
  unfold qZi
  have hterm : ∀ i j : Fin s, x i * D2 s M i j * x j =
      (if i = j then (Kdiag s M : ℤ) * (x i * x i) else 0) +
        (if i = j then (2 : ℤ) else 1) * (W M : ℤ) ^ pairIdx i j * (x i * x j) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp [D2]
      ring
    · simp [D2, h]
      ring
  calc ∑ i : Fin s, ∑ j : Fin s, x i * D2 s M i j * x j
      = ∑ i : Fin s, ∑ j : Fin s,
          ((if i = j then (Kdiag s M : ℤ) * (x i * x i) else 0) +
            (if i = j then (2 : ℤ) else 1) * (W M : ℤ) ^ pairIdx i j * (x i * x j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    _ = ∑ i : Fin s, ∑ j : Fin s, (if i = j then (Kdiag s M : ℤ) * (x i * x i) else 0) +
          ∑ i : Fin s, ∑ j : Fin s,
            (if i = j then (2 : ℤ) else 1) * (W M : ℤ) ^ pairIdx i j * (x i * x j) := by
          simp only [Finset.sum_add_distrib]
    _ = (Kdiag s M : ℤ) * (∑ i : Fin s, x i * x i) +
          ∑ i : Fin s, ∑ j : Fin s,
            (if i = j then (2 : ℤ) else 1) * (W M : ℤ) ^ pairIdx i j * (x i * x j) := by
          congr 1
          calc ∑ i : Fin s, ∑ j : Fin s,
                (if i = j then (Kdiag s M : ℤ) * (x i * x i) else 0)
              = ∑ i : Fin s, (Kdiag s M : ℤ) * (x i * x i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [Finset.sum_ite_eq]
            _ = (Kdiag s M : ℤ) * (∑ i : Fin s, x i * x i) := by
                rw [Finset.mul_sum]

lemma abs_box_d_le {s M : ℕ} {x y : ZVec s} (hx : x ∈ box (s := s) M)
    (hy : y ∈ box (s := s) M) (i j : Fin s) :
    |x i * x j - y i * y j| ≤ 2 * (M : ℤ) ^ 2 := by
  rw [mem_box] at hx hy
  have hx_i : |x i| ≤ (M : ℤ) := hx i
  have hx_j : |x j| ≤ (M : ℤ) := hx j
  have hy_i : |y i| ≤ (M : ℤ) := hy i
  have hy_j : |y j| ≤ (M : ℤ) := hy j
  have h1 : |x i * x j| ≤ (M : ℤ) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hx_i hx_j (abs_nonneg _) (by positivity)
  have h2 : |y i * y j| ≤ (M : ℤ) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hy_i hy_j (abs_nonneg _) (by positivity)
  calc |x i * x j - y i * y j|
      ≤ |x i * x j| + |y i * y j| := abs_sub _ _
    _ ≤ (M : ℤ) ^ 2 + (M : ℤ) ^ 2 := add_le_add h1 h2
    _ = 2 * (M : ℤ) ^ 2 := by ring

/-- All ordered pairs of coordinates. -/
def Pord (s : ℕ) : Finset (Fin s × Fin s) :=
  Finset.univ.product Finset.univ

lemma fiber_set_diag {s : ℕ} (i : Fin s) :
    (Pord s).filter (fun p => pairIdx p.1 p.2 = pairIdx i i) = {(i, i)} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro hp
    rcases pairIdx_eq_unordered hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact Prod.ext h1 h2
  · intro hp
    subst hp
    simp [Pord]

lemma fiber_set_offdiag {s : ℕ} {i j : Fin s} (_hij : i ≠ j) :
    (Pord s).filter (fun p => pairIdx p.1 p.2 = pairIdx i j) = {(i, j), (j, i)} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    rcases pairIdx_eq_unordered hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
  · intro hp
    rcases hp with hp | hp
    · subst hp; simp [Pord]
    · subst hp; simp [Pord, pairIdx_comm]

lemma fiber_sum_diag {s : ℕ} (x y : ZVec s) (i : Fin s) :
    (∑ p ∈ (Pord s).filter (fun p => pairIdx p.1 p.2 = pairIdx i i),
        (if p.1 = p.2 then (2 : ℤ) else 1) * (x p.1 * x p.2 - y p.1 * y p.2))
      = 2 * (x i * x i - y i * y i) := by
  rw [fiber_set_diag i]
  simp

lemma fiber_sum_offdiag {s : ℕ} (x y : ZVec s) {i j : Fin s} (hij : i ≠ j) :
    (∑ p ∈ (Pord s).filter (fun p => pairIdx p.1 p.2 = pairIdx i j),
        (if p.1 = p.2 then (2 : ℤ) else 1) * (x p.1 * x p.2 - y p.1 * y p.2))
      = 2 * (x i * x j - y i * y j) := by
  rw [fiber_set_offdiag hij]
  have hne : (i, j) ≠ (j, i) := by
    intro h
    exact hij (Prod.mk.inj h).1
  rw [Finset.sum_pair hne]
  have hji : j ≠ i := Ne.symm hij
  simp [hij, hji]
  ring

lemma fiber_abs_lt_W {s M : ℕ} {x y : ZVec s} (hx : x ∈ box (s := s) M)
    (hy : y ∈ box (s := s) M) (k : ℕ) :
    |∑ p ∈ (Pord s).filter (fun p => pairIdx p.1 p.2 = k),
        (if p.1 = p.2 then (2 : ℤ) else 1) * (x p.1 * x p.2 - y p.1 * y p.2)|
      < (W M : ℤ) := by
  classical
  set S := (Pord s).filter (fun p => pairIdx p.1 p.2 = k) with hSdef
  by_cases hEmpty : S = ∅
  · rw [hEmpty]
    simp only [Finset.sum_empty, abs_zero]
    have : (0 : ℤ) < (W M : ℤ) := by exact_mod_cast W_pos M
    exact this
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    obtain ⟨⟨i, j⟩, hp0⟩ := hne
    have hp0mem := Finset.mem_filter.mp hp0
    have hk : pairIdx i j = k := hp0mem.2
    by_cases hij : i = j
    · subst hij
      have hset : S = {(i, i)} := by
        rw [hSdef, ← hk]
        exact fiber_set_diag i
      rw [hset]
      simp only [Finset.sum_singleton]
      simp only [↓reduceIte]
      have hd := abs_box_d_le hx hy i i
      have h4 : |2 * (x i * x i - y i * y i)| = 2 * |x i * x i - y i * y i| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      rw [h4]
      have hW : (W M : ℤ) = 4 * (M : ℤ) ^ 2 + 1 := by
        unfold W
        push_cast
        ring
      nlinarith [hd]
    · have hset : S = {(i, j), (j, i)} := by
        rw [hSdef, ← hk]
        exact fiber_set_offdiag hij
      rw [hset]
      have hne : (i, j) ≠ (j, i) := by
        intro h
        exact hij (Prod.mk.inj h).1
      rw [Finset.sum_pair hne]
      have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
      -- remaining goal: |(x i * x j - y i * y j) + (x j * x i - y j * y i)| < W
      have hsym : (x i * x j - y i * y j) + (x j * x i - y j * y i)
          = 2 * (x i * x j - y i * y j) := by ring
      rw [hsym]
      have hd := abs_box_d_le hx hy i j
      have h4 : |2 * (x i * x j - y i * y j)| = 2 * |x i * x j - y i * y j| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      rw [h4]
      have hW : (W M : ℤ) = 4 * (M : ℤ) ^ 2 + 1 := by
        unfold W
        push_cast
        ring
      nlinarith [hd]

lemma abs_eq_zero_of_dvd_of_lt {a : ℤ} {W : ℕ} (hW : 0 < W)
    (hdvd : (W : ℤ) ∣ a) (hlt : |a| < (W : ℤ)) : a = 0 := by
  rcases hdvd with ⟨t, rfl⟩
  have hWpos : (0 : ℤ) < (W : ℤ) := by exact_mod_cast hW
  have habs : |(W : ℤ) * t| = (W : ℤ) * |t| := by
    rw [abs_mul, abs_of_nonneg (le_of_lt hWpos)]
  rw [habs] at hlt
  have ht0 : |t| = 0 := by nlinarith [abs_nonneg t]
  have ht : t = 0 := abs_eq_zero.mp ht0
  rw [ht, mul_zero]

/-- Base-`W` digit uniqueness with a high-order shift. -/
lemma digits_zero (W : ℕ) (hW : 0 < W) :
    ∀ (N : ℕ) (c : ℕ → ℤ) (A Δ : ℤ),
      (∀ k < N, |c k| < (W : ℤ)) →
      (∑ k ∈ Finset.range N, (W : ℤ) ^ k * c k) + A * (W : ℤ) ^ (N + 1) * Δ = 0 →
      ∀ k < N, c k = 0 := by
  intro N
  induction N with
  | zero =>
      intro c A Δ hc heq k hk
      omega
  | succ n ih =>
      intro c A Δ hc heq k hk
      rw [Finset.sum_range_succ'] at heq
      simp only [pow_zero, one_mul] at heq
      have hsum_shift : ∑ k ∈ Finset.range n, (W : ℤ) ^ (k + 1) * c (k + 1) =
          (W : ℤ) * (∑ k ∈ Finset.range n, (W : ℤ) ^ k * c (k + 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
      rw [hsum_shift] at heq
      let R : ℤ := (∑ k ∈ Finset.range n, (W : ℤ) ^ k * c (k + 1))
        + A * (W : ℤ) ^ (n + 1) * Δ
      have heq' : c 0 + (W : ℤ) * R = 0 := by
        have hfold : (W : ℤ) * (∑ k ∈ Finset.range n, (W : ℤ) ^ k * c (k + 1))
              + c 0 + A * (W : ℤ) ^ (n + 1 + 1) * Δ = c 0 + (W : ℤ) * R := by
          dsimp [R]
          rw [pow_succ]
          ring
        rw [← hfold]
        exact heq
      have hdvd : (W : ℤ) ∣ c 0 := by
        refine ⟨-R, ?_⟩
        rw [mul_neg]
        linarith
      have hc0_lt : |c 0| < (W : ℤ) := hc 0 (Nat.succ_pos n)
      have hc0 : c 0 = 0 := abs_eq_zero_of_dvd_of_lt hW hdvd hc0_lt
      rw [hc0, zero_add] at heq'
      have hWZ : (W : ℤ) ≠ 0 := by exact_mod_cast hW.ne'
      have hR : R = 0 := (mul_eq_zero.mp heq').resolve_left hWZ
      dsimp [R] at hR
      have ih' := ih (fun k => c (k + 1)) A Δ
        (fun k hk => hc (k + 1) (Nat.succ_lt_succ hk)) hR
      have hk_cases : k = 0 ∨ 0 < k := Nat.eq_zero_or_pos k
      rcases hk_cases with rfl | hkpos
      · exact hc0
      · exact ih' (k - 1) (by omega) |> fun h => by
          have hk1 : k - 1 + 1 = k := by omega
          simpa [hk1] using h

lemma D2_tie_elimination_box {s M : ℕ} {x y : ZVec s}
    (hx : x ∈ box (s := s) M) (hy : y ∈ box (s := s) M)
    (hEq : qZ (D2R s M) x = qZ (D2R s M) y) :
    x = y ∨ x = -y := by
  classical
  -- integer equality
  have hQZi : qZi (D2 s M) x = qZi (D2 s M) y := by
    have hxq := qZ_matZtoR_eq_intCast (D2 s M) x
    have hyq := qZ_matZtoR_eq_intCast (D2 s M) y
    rw [D2R] at hEq
    rw [hxq, hyq] at hEq
    exact Int.cast_inj.mp hEq
  set Sx : ℤ := ∑ i : Fin s, x i * x i
  set Sy : ℤ := ∑ i : Fin s, y i * y i
  set coeff : Fin s → Fin s → ℤ := fun i j => if i = j then 2 else 1
  set d : Fin s → Fin s → ℤ := fun i j => x i * x j - y i * y j
  set Bx : ℤ := ∑ i : Fin s, ∑ j : Fin s, coeff i j * (W M : ℤ) ^ pairIdx i j * (x i * x j)
  set By : ℤ := ∑ i : Fin s, ∑ j : Fin s, coeff i j * (W M : ℤ) ^ pairIdx i j * (y i * y j)
  have hxdecomp := qZi_D2_eq s M x
  have hydecomp := qZi_D2_eq s M y
  change qZi (D2 s M) x = qZi (D2 s M) y at hQZi
  have hBsub : Bx - By =
      ∑ p ∈ Pord s, (W M : ℤ) ^ pairIdx p.1 p.2 * (coeff p.1 p.2 * d p.1 p.2) := by
    have hloop : Bx - By = ∑ i : Fin s, ∑ j : Fin s,
        (coeff i j * (W M : ℤ) ^ pairIdx i j * (x i * x j)
          - coeff i j * (W M : ℤ) ^ pairIdx i j * (y i * y j)) := by
      simp only [Bx, By, ← Finset.sum_sub_distrib]
    rw [hloop]
    have hRHS : (∑ p ∈ Pord s, (W M : ℤ) ^ pairIdx p.1 p.2 * (coeff p.1 p.2 * d p.1 p.2))
        = ∑ i : Fin s, ∑ j : Fin s, (W M : ℤ) ^ pairIdx i j * (coeff i j * d i j) := by
      rw [Pord]
      exact Finset.sum_product Finset.univ Finset.univ
        (fun p : Fin s × Fin s => (W M : ℤ) ^ pairIdx p.1 p.2 * (coeff p.1 p.2 * d p.1 p.2))
    rw [hRHS]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [d, coeff]
    ring
  have hKdiff : (Kdiag s M : ℤ) * (Sx - Sy) +
      (∑ p ∈ Pord s, (W M : ℤ) ^ pairIdx p.1 p.2 * (coeff p.1 p.2 * d p.1 p.2)) = 0 := by
    have hq := hQZi
    rw [hxdecomp, hydecomp] at hq
    change (Kdiag s M : ℤ) * Sx + Bx = (Kdiag s M : ℤ) * Sy + By at hq
    have hring : (Kdiag s M : ℤ) * (Sx - Sy) + (Bx - By) =
        ((Kdiag s M : ℤ) * Sx + Bx) - ((Kdiag s M : ℤ) * Sy + By) := by ring
    have h0 : (Kdiag s M : ℤ) * (Sx - Sy) + (Bx - By) = 0 := by
      rw [hring, hq, sub_self]
    rwa [hBsub] at h0
  -- fiberwise decomposition over pairIdx
  set N := Npairs s
  have hmaps : ∀ p ∈ Pord s, pairIdx p.1 p.2 ∈ Finset.range N := by
    intro p hp
    simp only [Finset.mem_range]
    exact pairIdx_lt p.1 p.2
  set fiberC : ℕ → ℤ := fun k =>
    ∑ p ∈ (Pord s).filter (fun p => pairIdx p.1 p.2 = k),
      (if p.1 = p.2 then (2 : ℤ) else 1) * d p.1 p.2
  have hfiber_eq : (∑ k ∈ Finset.range N, (W M : ℤ) ^ k * fiberC k) =
      ∑ p ∈ Pord s, (W M : ℤ) ^ pairIdx p.1 p.2 * (coeff p.1 p.2 * d p.1 p.2) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Pord s) (t := Finset.range N)
      (g := fun p : Fin s × Fin s => pairIdx p.1 p.2)
      (f := fun p : Fin s × Fin s => (W M : ℤ) ^ pairIdx p.1 p.2 * (coeff p.1 p.2 * d p.1 p.2))
      hmaps
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < N := Finset.mem_range.mp hk
    have hcongr : ∀ p ∈ (Pord s).filter (fun p => pairIdx p.1 p.2 = k),
        (W M : ℤ) ^ pairIdx p.1 p.2 * (coeff p.1 p.2 * d p.1 p.2) =
          (W M : ℤ) ^ k * (coeff p.1 p.2 * d p.1 p.2) := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      rw [hp']
    rw [Finset.sum_congr rfl hcongr, Finset.mul_sum]
  -- digit equation
  have hEqDigits : (∑ k ∈ Finset.range N, (W M : ℤ) ^ k * fiberC k)
      + (2 * (s : ℤ)) * (W M : ℤ) ^ (N + 1) * (Sx - Sy) = 0 := by
    have hKcast : (Kdiag s M : ℤ) = (2 * (s : ℤ)) * (W M : ℤ) ^ (N + 1) := by
      unfold Kdiag N
      push_cast
      ring
    have h1 := hKdiff
    rw [← hfiber_eq, hKcast] at h1
    linarith
  have hc_bound : ∀ k < N, |fiberC k| < (W M : ℤ) := by
    intro k hk
    exact fiber_abs_lt_W hx hy k
  have hfiber_zero : ∀ k < N, fiberC k = 0 :=
    digits_zero (W M) (W_pos M) N fiberC (2 * (s : ℤ)) (Sx - Sy) hc_bound hEqDigits
  -- extract diagonal and off-diagonal products
  have hdiag : ∀ i : Fin s, x i * x i = y i * y i := by
    intro i
    have hlt : pairIdx i i < N := by
      simpa [N, Npairs] using pairIdx_lt (s := s) i i
    have h0 := hfiber_zero (pairIdx i i) hlt
    have hfd := fiber_sum_diag x y i
    have hfd' : fiberC (pairIdx i i) = 2 * (x i * x i - y i * y i) := by
      simpa [fiberC, d] using hfd
    rw [hfd'] at h0
    have h2 : (2 : ℤ) ≠ 0 := by norm_num
    have := (mul_eq_zero.mp h0).resolve_left h2
    linarith
  have hoff : ∀ i j : Fin s, i ≠ j → x i * x j = y i * y j := by
    intro i j hij
    have hlt : pairIdx i j < N := by
      simpa [N, Npairs] using pairIdx_lt (s := s) i j
    have h0 := hfiber_zero (pairIdx i j) hlt
    have hfo := fiber_sum_offdiag x y hij
    have hfo' : fiberC (pairIdx i j) = 2 * (x i * x j - y i * y j) := by
      simpa [fiberC, d] using hfo
    rw [hfo'] at h0
    have h2 : (2 : ℤ) ≠ 0 := by norm_num
    have := (mul_eq_zero.mp h0).resolve_left h2
    linarith
  have hprod : ∀ i j : Fin s, x i * x j = y i * y j := by
    intro i j
    by_cases h : i = j
    · subst h; exact hdiag i
    · exact hoff i j h
  -- conclude `x = y` or `x = -y`
  by_cases hx0 : ∀ i : Fin s, x i = 0
  · have hy0 : ∀ i : Fin s, y i = 0 := by
      intro i
      have h1 : y i * y i = 0 := by
        have := hdiag i
        rw [hx0 i, mul_zero] at this
        exact this.symm
      exact (mul_self_eq_zero.mp h1)
    left
    funext i
    rw [hx0 i, hy0 i]
  · push Not at hx0
    obtain ⟨i0, hi0⟩ := hx0
    have hy0_sq : y i0 * y i0 = x i0 * x i0 := (hdiag i0).symm
    have hy_cases : y i0 = x i0 ∨ y i0 = -x i0 := by
      have hsq : (y i0) ^ 2 = (x i0) ^ 2 := by
        simpa [sq] using hy0_sq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · left; exact h
      · right; simpa using h
    rcases hy_cases with hpos | hneg
    · left
      funext j
      by_cases hj0 : j = i0
      · subst hj0; exact hpos.symm
      · -- `x j * x i0 = y j * y i0` and `y i0 = x i0`, cancel `x i0`
        have h1 := hprod j i0
        rw [hpos] at h1
        exact mul_right_cancel₀ hi0 h1
    · right
      funext j
      by_cases hj0 : j = i0
      · subst hj0; simp [hneg]
      · have h1 := hprod j i0
        rw [hneg] at h1
        have h1' : x j * x i0 = -(y j * x i0) := by
          rw [h1]
          ring
        have h2 : (x j + y j) * x i0 = 0 := by
          rw [add_mul]
          linarith
        have h3 : x j + y j = 0 := (mul_eq_zero.mp h2).resolve_right hi0
        have hxneg : x j = -y j := by linarith
        simpa using hxneg

/-! ## Perturbed form `G_ε = G + ε • D₂` and explicit `ε₀` -/

/-- Perturbed Gram matrix `G_ε = G + ε • D₂`. -/
def Geps {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) (ε : ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  G + ε • D2R s M

lemma qZ_Geps {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) (ε : ℝ) (x : ZVec s) :
    qZ (Geps G M ε) x = qZ G x + ε * qZ (D2R s M) x := by
  unfold qZ Geps
  rw [qfR_add_mat, qfR_smul_mat]

/-- Pairs of points in the box `[-M, M]^s`. -/
noncomputable def boxPairs (s M : ℕ) : Finset (ZVec s × ZVec s) :=
  (box (s := s) M).product (box (s := s) M)

lemma boxPairs_nonempty (s M : ℕ) : (boxPairs s M).Nonempty := by
  refine ⟨((0 : ZVec s), (0 : ZVec s)), ?_⟩
  exact Finset.mem_product.mpr ⟨box_zero_mem, box_zero_mem⟩

/-- Absolute `D₂`-quadratic-form gap of a box pair. -/
noncomputable def Dgap (s M : ℕ) (p : ZVec s × ZVec s) : ℝ :=
  |qZ (D2R s M) p.1 - qZ (D2R s M) p.2|

/-- Maximum `|Q_D(x) - Q_D(y)|` over box pairs. -/
noncomputable def Dmax (s M : ℕ) : ℝ :=
  (boxPairs s M).sup' (boxPairs_nonempty s M) (Dgap s M)

lemma Dmax_nonneg (s M : ℕ) : 0 ≤ Dmax s M := by
  unfold Dmax
  have h0 : ((0 : ZVec s), (0 : ZVec s)) ∈ boxPairs s M := by
    exact Finset.mem_product.mpr ⟨box_zero_mem, box_zero_mem⟩
  have hle := Finset.le_sup' (s := boxPairs s M) (f := Dgap s M) h0
  have hz : Dgap s M ((0 : ZVec s), (0 : ZVec s)) = 0 := by simp [Dgap]
  linarith

lemma Dgap_le_Dmax {s M : ℕ} {p : ZVec s × ZVec s} (hp : p ∈ boxPairs s M) :
    Dgap s M p ≤ Dmax s M := by
  unfold Dmax
  exact Finset.le_sup' (s := boxPairs s M) (f := Dgap s M) hp

lemma abs_Ddiff_le_Dmax {s M : ℕ} {x y : ZVec s}
    (hx : x ∈ box (s := s) M) (hy : y ∈ box (s := s) M) :
    |qZ (D2R s M) x - qZ (D2R s M) y| ≤ Dmax s M := by
  have h := Dgap_le_Dmax (s := s) (M := M) (p := (x, y))
    (Finset.mem_product.mpr ⟨hx, hy⟩)
  simpa [Dgap] using h

/-- Box pairs where the primary quadratic form `Q_G` has distinct values. -/
noncomputable def GgapSet {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) :
    Finset (ZVec s × ZVec s) := by
  classical
  exact (boxPairs s M).filter (fun p => qZ G p.1 ≠ qZ G p.2)

/-- Minimum positive gap `|Q_G(x) - Q_G(y)|` on the box (or `1` if none). -/
noncomputable def minGap {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) : ℝ := by
  classical
  exact if hS : (GgapSet G M).Nonempty then
    ((GgapSet G M).image (fun p => |qZ G p.1 - qZ G p.2|)).min' (Finset.image_nonempty.mpr hS)
  else 1

/-- Explicit `ε₀ = minGap / (1 + max |ΔQ_D|) > 0`. -/
noncomputable def eps0 {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) : ℝ :=
  minGap G M / (1 + Dmax s M)

lemma minGap_pos {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) : 0 < minGap G M := by
  classical
  unfold minGap
  split_ifs with hS
  · set vals := (GgapSet G M).image (fun p => |qZ G p.1 - qZ G p.2|)
    have hmem : vals.min' (Finset.image_nonempty.mpr hS) ∈ vals :=
      Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hpval⟩
    have hp' := Finset.mem_filter.mp hp
    have hne : qZ G p.1 ≠ qZ G p.2 := hp'.2
    have hpos : 0 < |qZ G p.1 - qZ G p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rwa [← hpval]
  · norm_num

lemma eps0_pos {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) : 0 < eps0 G M := by
  unfold eps0
  have hden : 0 < 1 + Dmax s M := by linarith [Dmax_nonneg s M]
  exact div_pos (minGap_pos G M) hden

lemma minGap_le_abs_gap {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} {M : ℕ}
    {x y : ZVec s} (hx : x ∈ box (s := s) M) (hy : y ∈ box (s := s) M)
    (hne : qZ G x ≠ qZ G y) :
    minGap G M ≤ |qZ G x - qZ G y| := by
  classical
  have hmem : (x, y) ∈ GgapSet G M := by
    unfold GgapSet
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩
  have hS : (GgapSet G M).Nonempty := ⟨(x, y), hmem⟩
  unfold minGap
  simp only [hS, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩)

lemma eps0_mul_lt_abs_gap {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} {M : ℕ} {ε : ℝ}
    {x y : ZVec s} (hx : x ∈ box (s := s) M) (hy : y ∈ box (s := s) M)
    (hne : qZ G x ≠ qZ G y) (hε : ε < eps0 G M) :
    ε * (1 + Dmax s M) < |qZ G x - qZ G y| := by
  have hden : 0 < 1 + Dmax s M := by linarith [Dmax_nonneg s M]
  have h1 : ε * (1 + Dmax s M) < minGap G M := by
    unfold eps0 at hε
    exact (lt_div_iff₀ hden).mp hε
  exact lt_of_lt_of_le h1 (minGap_le_abs_gap hx hy hne)

lemma Geps_posDef {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {M : ℕ} {ε : ℝ} (hε : 0 < ε) : (Geps G M ε).PosDef := by
  have hHermG : G.IsHermitian := hG.isHermitian
  have hHermD : (D2R s M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact D2R_transpose s M
  have hHermEps : (ε • D2R s M).IsHermitian := by
    refine Matrix.IsHermitian.smul hHermD ?_
    simp [IsSelfAdjoint]
  have hHerm : (Geps G M ε).IsHermitian := hHermG.add hHermEps
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro v hv
  have hstar : star v = v := by
    funext i
    simp
  rw [hstar]
  change 0 < qfR (Geps G M ε) v
  have hEq : qfR (Geps G M ε) v = qfR G v + ε * qfR (D2R s M) v := by
    unfold Geps
    rw [qfR_add_mat, qfR_smul_mat]
  rw [hEq]
  have hGq : 0 < qfR G v := by
    have h := hG.dotProduct_mulVec_pos hv
    rw [hstar] at h
    exact h
  have hDq : 0 < qfR (D2R s M) v := by
    have hD := D2R_posDef s M
    have h := hD.dotProduct_mulVec_pos hv
    rw [hstar] at h
    exact h
  have hprod : 0 < ε * qfR (D2R s M) v := mul_pos hε hDq
  linarith

theorem qZ_Geps_lt_iff {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} {M : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < eps0 G M) {x y : ZVec s}
    (hx : x ∈ box (s := s) M) (hy : y ∈ box (s := s) M) :
    qZ (Geps G M ε) x < qZ (Geps G M ε) y ↔
      qZ G x < qZ G y ∨
        (qZ G x = qZ G y ∧ qZ (D2R s M) x < qZ (D2R s M) y) := by
  have hdiff : qZ (Geps G M ε) x - qZ (Geps G M ε) y =
      (qZ G x - qZ G y) + ε * (qZ (D2R s M) x - qZ (D2R s M) y) := by
    rw [qZ_Geps, qZ_Geps]
    ring
  have hlt_iff_sub : qZ (Geps G M ε) x < qZ (Geps G M ε) y ↔
      (qZ G x - qZ G y) + ε * (qZ (D2R s M) x - qZ (D2R s M) y) < 0 := by
    constructor <;> intro h <;> linarith
  rw [hlt_iff_sub]
  set dG : ℝ := qZ G x - qZ G y
  set dD : ℝ := qZ (D2R s M) x - qZ (D2R s M) y
  have hdGdef : dG = qZ G x - qZ G y := rfl
  have hdDdef : dD = qZ (D2R s M) x - qZ (D2R s M) y := rfl
  rcases lt_trichotomy (qZ G x) (qZ G y) with hlt | heq | hgt
  · have hne : qZ G x ≠ qZ G y := ne_of_lt hlt
    have hbound := eps0_mul_lt_abs_gap hx hy hne hε
    have hDle : |dD| ≤ Dmax s M := abs_Ddiff_le_Dmax hx hy
    have hεDle : |ε * dD| ≤ ε * Dmax s M := by
      rw [abs_mul, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_left hDle (le_of_lt hε0)
    have hεDlt : |ε * dD| < |dG| := by
      have hle : ε * Dmax s M ≤ ε * (1 + Dmax s M) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε0)
      change ε * (1 + Dmax s M) < |qZ G x - qZ G y| at hbound
      linarith
    have hdGneg : dG < 0 := by rw [hdGdef]; linarith
    have habs : |dG| = -dG := abs_of_neg hdGneg
    have hsum_neg : dG + ε * dD < 0 := by
      have h1 : ε * dD ≤ |ε * dD| := le_abs_self _
      linarith
    constructor
    · intro _; left; exact hlt
    · intro _; exact hsum_neg
  · have hdG : dG = 0 := by rw [hdGdef]; linarith
    have hsum : dG + ε * dD = ε * dD := by rw [hdG, zero_add]
    rw [hsum]
    have hmul_neg : ε * dD < 0 ↔ dD < 0 := by
      constructor
      · intro h
        by_contra hge
        push Not at hge
        have : 0 ≤ ε * dD := mul_nonneg (le_of_lt hε0) hge
        linarith
      · intro h; exact mul_neg_of_pos_of_neg hε0 h
    rw [hmul_neg]
    constructor
    · intro h; right; exact ⟨heq, by rw [hdDdef] at h; linarith⟩
    · intro h
      rcases h with h1 | ⟨_, h2⟩
      · linarith
      · rw [hdDdef]; linarith
  · have hne : qZ G x ≠ qZ G y := ne_of_gt hgt
    have hbound := eps0_mul_lt_abs_gap hx hy hne hε
    have hDle : |dD| ≤ Dmax s M := abs_Ddiff_le_Dmax hx hy
    have hεDle : |ε * dD| ≤ ε * Dmax s M := by
      rw [abs_mul, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_left hDle (le_of_lt hε0)
    have hεDlt : |ε * dD| < |dG| := by
      have hle : ε * Dmax s M ≤ ε * (1 + Dmax s M) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε0)
      change ε * (1 + Dmax s M) < |qZ G x - qZ G y| at hbound
      linarith
    have hdGpos : 0 < dG := by rw [hdGdef]; linarith
    have habs : |dG| = dG := abs_of_pos hdGpos
    have hsum_pos : 0 < dG + ε * dD := by
      have h1 : -|ε * dD| ≤ ε * dD := neg_abs_le _
      linarith
    constructor
    · intro h; linarith
    · intro h
      rcases h with h1 | ⟨h2, _⟩
      · linarith
      · linarith

theorem qZ_Geps_eq_iff {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} {M : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < eps0 G M) {x y : ZVec s}
    (hx : x ∈ box (s := s) M) (hy : y ∈ box (s := s) M) :
    qZ (Geps G M ε) x = qZ (Geps G M ε) y ↔
      qZ G x = qZ G y ∧ qZ (D2R s M) x = qZ (D2R s M) y := by
  have hdiff : qZ (Geps G M ε) x - qZ (Geps G M ε) y =
      (qZ G x - qZ G y) + ε * (qZ (D2R s M) x - qZ (D2R s M) y) := by
    rw [qZ_Geps, qZ_Geps]
    ring
  set dG : ℝ := qZ G x - qZ G y
  set dD : ℝ := qZ (D2R s M) x - qZ (D2R s M) y
  have hdGdef : dG = qZ G x - qZ G y := rfl
  have hdDdef : dD = qZ (D2R s M) x - qZ (D2R s M) y := rfl
  have heq_iff : qZ (Geps G M ε) x = qZ (Geps G M ε) y ↔ dG + ε * dD = 0 := by
    constructor <;> intro h <;> linarith
  rw [heq_iff]
  by_cases hG : qZ G x = qZ G y
  · have hdG : dG = 0 := sub_eq_zero.mpr hG
    have hsum : dG + ε * dD = ε * dD := by rw [hdG, zero_add]
    rw [hsum]
    have hεne : ε ≠ 0 := ne_of_gt hε0
    constructor
    · intro h
      have hdD : dD = 0 := by
        have := (mul_eq_zero.mp h).resolve_left hεne
        exact this
      exact ⟨hG, by rw [hdDdef] at hdD; linarith⟩
    · intro h
      have hdD : dD = 0 := by rw [hdDdef]; linarith [h.2]
      rw [hdD, mul_zero]
  · have hne : qZ G x ≠ qZ G y := hG
    have hbound := eps0_mul_lt_abs_gap hx hy hne hε
    have hDle : |dD| ≤ Dmax s M := abs_Ddiff_le_Dmax hx hy
    have hεDle : |ε * dD| ≤ ε * Dmax s M := by
      rw [abs_mul, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_left hDle (le_of_lt hε0)
    have hεDlt : |ε * dD| < |dG| := by
      have hle : ε * Dmax s M ≤ ε * (1 + Dmax s M) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε0)
      change ε * (1 + Dmax s M) < |qZ G x - qZ G y| at hbound
      linarith
    have hdGne : dG ≠ 0 := sub_ne_zero.mpr hG
    have hsum_ne : dG + ε * dD ≠ 0 := by
      intro hsum
      have hεneg : ε * dD = -dG := by linarith
      have habs : |ε * dD| = |dG| := by rw [hεneg, abs_neg]
      linarith
    constructor
    · intro h; exact absurd h hsum_ne
    · intro h; exact absurd h.1 hG

theorem qZ_Geps_le_iff {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} {M : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < eps0 G M) {x y : ZVec s}
    (hx : x ∈ box (s := s) M) (hy : y ∈ box (s := s) M) :
    qZ (Geps G M ε) x ≤ qZ (Geps G M ε) y ↔
      qZ G x < qZ G y ∨
        (qZ G x = qZ G y ∧ qZ (D2R s M) x ≤ qZ (D2R s M) y) := by
  rw [le_iff_lt_or_eq, qZ_Geps_lt_iff hε0 hε hx hy, qZ_Geps_eq_iff hε0 hε hx hy]
  constructor
  · intro h
    rcases h with (h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩
    · left; exact h1
    · right; exact ⟨h2, le_of_lt h3⟩
    · right; exact ⟨h4, le_of_eq h5⟩
  · intro h
    rcases h with h1 | ⟨h2, h3⟩
    · left; left; exact h1
    · rcases lt_or_eq_of_le h3 with hlt | heq
      · left; right; exact ⟨h2, hlt⟩
      · right; exact ⟨h2, heq⟩

theorem Geps_no_ties_box {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} {M : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < eps0 G M) {x y : ZVec s}
    (hx : x ∈ box (s := s) M) (hy : y ∈ box (s := s) M)
    (hEq : qZ (Geps G M ε) x = qZ (Geps G M ε) y) :
    x = y ∨ x = -y := by
  have h := (qZ_Geps_eq_iff hε0 hε hx hy).mp hEq
  exact D2_tie_elimination_box hx hy h.2

end

end VoronoiHalving6sFullLean4
