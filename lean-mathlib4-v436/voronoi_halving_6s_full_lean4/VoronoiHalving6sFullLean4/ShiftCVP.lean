import VoronoiHalving6sFullLean4.VoronoiHalving6s
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
open scoped BigOperators
open Matrix
open VoronoiHalving6sFullLean4

namespace VoronoiHalving6sFullLean4
namespace ShiftCVP

def InQcoset {s : ℕ} (q : ℕ) (α x : ZVec s) : Prop :=
  ∃ y : ZVec s, x = α + smulZ q y

@[simp] lemma smulZ_mul {s : ℕ} (a b : ℕ) (x : ZVec s) :
    smulZ a (smulZ b x) = smulZ (a * b) x := by
  ext i; simp only [smulZ]; push_cast; ring

@[simp] lemma smulZ_mul' {s : ℕ} (a b : ℕ) (x : ZVec s) :
    smulZ (a * b) x = smulZ a (smulZ b x) := (smulZ_mul a b x).symm

lemma inQcoset_zero_iff {s : ℕ} {q : ℕ} {x : ZVec s} :
    InQcoset q 0 x ↔ ∃ y : ZVec s, x = smulZ q y := by
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, by simp⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, by simp⟩

lemma InQcoset.add_smul {s : ℕ} {q : ℕ} {α x : ZVec s}
    (h : InQcoset q α x) (k : ℕ) (z : ZVec s) :
    InQcoset q α (x + smulZ (k * q) z) := by
  rcases h with ⟨y, rfl⟩
  refine ⟨y + smulZ k z, ?_⟩
  ext i
  simp only [Pi.add_apply, smulZ]
  push_cast
  ring

lemma InQcoset.sub_eq {s : ℕ} {q : ℕ} {α x r : ZVec s}
    (hx : InQcoset q α x) (hr : InQcoset q α r) :
    ∃ w : ZVec s, x = r + smulZ q w := by
  rcases hx with ⟨y, rfl⟩
  rcases hr with ⟨z, rfl⟩
  refine ⟨y - z, ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, smulZ]
  ring

lemma InQcoset.of_repr {s : ℕ} {q : ℕ} {α : ZVec s} {y : ZVec s} :
    InQcoset q α (α + smulZ q y) := ⟨y, rfl⟩

lemma InQcoset.zero {s : ℕ} (q : ℕ) : InQcoset q (0 : ZVec s) 0 :=
  ⟨0, by simp⟩

lemma isMinMod_smulZ_iff {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    {m q : ℕ} (hq : 0 < q) (x : ZVec s) :
    IsMinMod H (m * q) (smulZ q x) ↔ IsMinMod H m x := by
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have harg : ∀ z : ZVec s, smulZ q x + smulZ (m * q) z
      = smulZ q (x + smulZ m z) := by
    intro z
    ext i
    simp only [Pi.add_apply, smulZ]
    push_cast
    ring
  constructor
  · intro h z
    have hz := h z
    rw [harg] at hz
    simp only [qZ_smulZ] at hz
    exact (mul_le_mul_iff_of_pos_left hq2).mp hz
  · intro h z
    rw [harg]
    simp only [qZ_smulZ]
    exact mul_le_mul_of_nonneg_left (h z) (le_of_lt hq2)

lemma isMinMod_two_imp_three {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {x : ZVec s} (hx : IsMinMod H 2 x) : IsMinMod H 3 x := by
  have hHt : Hᵀ = H := transpose_eq_of_posDef hH
  rw [isMinMod_iff hHt (by norm_num : 0 < 3) x]
  intro z
  have h2 := (isMinMod_iff hHt (by norm_num : 0 < 2) x).mp hx z
  have hq := qZ_nonneg hH z
  norm_num at h2 ⊢
  linarith

theorem U4_subset_L2_add_U3 {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {q : ℕ} (hq : 0 < q) {α u : ZVec s}
    (hαu : InQcoset q α u) (hu : IsMinMod H (4 * q) u) :
    ∃ v1 v2 : ZVec s,
      InQcoset q α v1 ∧ IsMinMod H (2 * q) v1 ∧
      IsMinMod H 3 v2 ∧ u = v1 + smulZ (2 * q) v2 ∧
      ipZ H v1 v2 ≤ 0 := by
  have hHt : Hᵀ = H := transpose_eq_of_posDef hH
  have h2q : 0 < 2 * q := by positivity
  have h4q : 0 < 4 * q := by positivity
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨v1, z, hv1, hv1eq⟩ := exists_minMod_coset hH h2q u
  let v2 : ZVec s := -z
  have hueq : u = v1 + smulZ (2 * q) v2 := by
    rw [hv1eq]
    ext i
    simp only [v2, Pi.add_apply, smulZ, Pi.neg_apply]
    push_cast
    ring
  have hv1α : InQcoset q α v1 := by
    rcases hαu with ⟨y, rfl⟩
    have hsum : α + smulZ q y + smulZ (2 * q) z
        = α + smulZ q (y + smulZ 2 z) := by
      ext i
      simp only [Pi.add_apply, smulZ]
      push_cast
      ring
    exact ⟨y + smulZ 2 z, by rw [hv1eq]; exact hsum⟩
  have hv2 : IsMinMod H 3 v2 := by
    rw [isMinMod_iff hHt (by norm_num : 0 < 3) v2]
    intro w
    have hu_w := (isMinMod_iff hHt h4q u).mp hu w
    have hv1_neg := (isMinMod_iff hHt h2q v1).mp hv1 (-w)
    rw [ipZ_neg_right, qZ_neg] at hv1_neg
    have hsubst : 2 * ipZ H u w
        = 2 * ipZ H v1 w + 4 * (q : ℝ) * ipZ H v2 w := by
      rw [hueq, ipZ_add_left, ipZ_smulZ_left]
      simp only [v2]
      push_cast
      ring
    rw [hsubst] at hu_w
    push_cast at hu_w hv1_neg ⊢
    have hsum : 4 * (q : ℝ) * ipZ H v2 w + 6 * (q : ℝ) * qZ H w ≥ 0 := by
      linarith
    have hfac : (2 * (q : ℝ)) * (2 * ipZ H v2 w + 3 * qZ H w) ≥ 0 := by
      have hEq : (2 * (q : ℝ)) * (2 * ipZ H v2 w + 3 * qZ H w)
          = 4 * (q : ℝ) * ipZ H v2 w + 6 * (q : ℝ) * qZ H w := by ring
      rw [hEq]; exact hsum
    have h2qpos : (0 : ℝ) < 2 * (q : ℝ) := by linarith
    by_contra hneg
    push Not at hneg
    have hlt : (2 * (q : ℝ)) * (2 * ipZ H v2 w + 3 * qZ H w) < 0 :=
      mul_neg_of_pos_of_neg h2qpos hneg
    linarith
  have hip : ipZ H v1 v2 ≤ 0 := by
    have h4 := (isMinMod_iff hHt h4q u).mp hu (-v2)
    rw [ipZ_neg_right, qZ_neg] at h4
    have hexp : ipZ H u v2 = ipZ H v1 v2 + (2 * (q : ℝ)) * qZ H v2 := by
      rw [hueq, ipZ_add_left, ipZ_smulZ_left]
      rw [ipZ_self]
      push_cast
      ring
    rw [hexp] at h4
    push_cast at h4 ⊢
    linarith
  exact ⟨v1, v2, hv1α, hv1, hv2, hueq, hip⟩

theorem L2_subset_r_add {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {q : ℕ} (hq : 0 < q) {α r x : ZVec s}
    (hrα : InQcoset q α r) (hr : IsMinMod H q r)
    (hxα : InQcoset q α x) (hx : IsMinMod H (2 * q) x) :
    ∃ v u : ZVec s,
      IsMinMod H 2 v ∧ IsMinMod H 3 u ∧
      x = r + smulZ q v + smulZ (2 * q) u := by
  have hHt : Hᵀ = H := transpose_eq_of_posDef hH
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨w, hxw⟩ := InQcoset.sub_eq hxα hrα
  obtain ⟨v, z, hv, hveq⟩ := exists_minMod_coset hH (by norm_num : 0 < 2) w
  let u : ZVec s := -z
  have hw : w = v + smulZ 2 u := by
    rw [hveq]
    ext i
    simp only [u, Pi.add_apply, smulZ, Pi.neg_apply]
    push_cast
    ring
  have hxeq : x = r + smulZ q v + smulZ (2 * q) u := by
    rw [hxw, hw]
    ext i
    simp only [Pi.add_apply, smulZ]
    push_cast
    ring
  have hu : IsMinMod H 3 u := by
    rw [isMinMod_iff hHt (by norm_num : 0 < 3) u]
    intro a
    have hx_a := (isMinMod_iff hHt (by positivity : 0 < 2 * q) x).mp hx a
    have hr_neg := (isMinMod_iff hHt hq r).mp hr (-a)
    rw [ipZ_neg_right, qZ_neg] at hr_neg
    have hv_neg := (isMinMod_iff hHt (by norm_num : 0 < 2) v).mp hv (-a)
    rw [ipZ_neg_right, qZ_neg] at hv_neg
    have hx_exp : 2 * ipZ H x a
        = 2 * ipZ H r a + 2 * (q : ℝ) * ipZ H v a
          + 4 * (q : ℝ) * ipZ H u a := by
      rw [hxeq]
      simp only [ipZ_add_left, ipZ_smulZ_left]
      push_cast
      ring
    rw [hx_exp] at hx_a
    have hqza := qZ_nonneg hH a
    push_cast at hx_a hr_neg hv_neg ⊢
    have h1 : 2 * (q : ℝ) * ipZ H v a + 4 * (q : ℝ) * ipZ H u a
        + 3 * (q : ℝ) * qZ H a ≥ 0 := by linarith
    have hBQ : 2 * (q : ℝ) * ipZ H v a ≤ 2 * (q : ℝ) * qZ H a :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith : (0 : ℝ) ≤ 2 * (q : ℝ))
    have h2 : (q : ℝ) * (4 * ipZ H u a + 5 * qZ H a) ≥ 0 := by
      have h2' : 4 * (q : ℝ) * ipZ H u a + 5 * (q : ℝ) * qZ H a ≥ 0 := by linarith
      have hEq : (q : ℝ) * (4 * ipZ H u a + 5 * qZ H a)
          = 4 * (q : ℝ) * ipZ H u a + 5 * (q : ℝ) * qZ H a := by ring
      rw [hEq]; exact h2'
    have h3 : 4 * ipZ H u a + 5 * qZ H a ≥ 0 := by
      by_contra hneg
      push Not at hneg
      have hlt : (q : ℝ) * (4 * ipZ H u a + 5 * qZ H a) < 0 :=
        mul_neg_of_pos_of_neg hqR hneg
      linarith
    linarith
  exact ⟨v, u, hv, hu, hxeq⟩

theorem L2Zero_subset_U3 {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {q : ℕ} (hq : 0 < q) {x : ZVec s}
    (hx0 : InQcoset q 0 x) (hx : IsMinMod H (2 * q) x) :
    ∃ u : ZVec s, IsMinMod H 3 u ∧ x = smulZ q u := by
  rcases (inQcoset_zero_iff).mp hx0 with ⟨u, rfl⟩
  refine ⟨u, ?_, rfl⟩
  have h2 : IsMinMod H 2 u := (isMinMod_smulZ_iff (H := H) (m := 2) (q := q) hq u).mp hx
  exact isMinMod_two_imp_three hH h2

theorem U4_zero_corollary {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {q : ℕ} (hq : 0 < q) {u : ZVec s}
    (hu0 : InQcoset q 0 u) (hu : IsMinMod H (4 * q) u) :
    ∃ u1 u2 : ZVec s, IsMinMod H 3 u1 ∧ IsMinMod H 3 u2 ∧
      u = smulZ q u1 + smulZ (2 * q) u2 := by
  obtain ⟨v1, v2, hv1α, hv1, hv2, hueq, _⟩ :=
    U4_subset_L2_add_U3 hH hq hu0 hu
  obtain ⟨u1, hu1, hv1eq⟩ := L2Zero_subset_U3 hH hq hv1α hv1
  exact ⟨u1, v2, hu1, hv2, by rw [hueq, hv1eq]⟩

lemma matAbsSum_add_le {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ) :
    matAbsSum (A + B) ≤ matAbsSum A + matAbsSum B := by
  unfold matAbsSum
  calc ∑ i : Fin s, ∑ j : Fin s, |(A + B) i j|
      ≤ ∑ i : Fin s, ∑ j : Fin s, (|A i j| + |B i j|) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [Matrix.add_apply]
        exact abs_add_le _ _
    _ = (∑ i : Fin s, ∑ j : Fin s, |A i j|)
          + (∑ i : Fin s, ∑ j : Fin s, |B i j|) := by
        simp only [Finset.sum_add_distrib]

lemma matAbsSum_smul_nonneg {s : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix (Fin s) (Fin s) ℝ) :
    matAbsSum (c • A) = c * matAbsSum A := by
  unfold matAbsSum
  calc ∑ i : Fin s, ∑ j : Fin s, |(c • A) i j|
      = ∑ i : Fin s, ∑ j : Fin s, c * |A i j| := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    _ = ∑ i : Fin s, c * ∑ j : Fin s, |A i j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = c * ∑ i : Fin s, ∑ j : Fin s, |A i j| := by
        rw [Finset.mul_sum]

lemma matAbsSum_Geps_le {s : ℕ} {G D : Matrix (Fin s) (Fin s) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) :
    matAbsSum (G + ε • D) ≤ matAbsSum G + ε * matAbsSum D := by
  calc matAbsSum (G + ε • D) ≤ matAbsSum G + matAbsSum (ε • D) :=
        matAbsSum_add_le G (ε • D)
    _ = matAbsSum G + ε * matAbsSum D := by rw [matAbsSum_smul_nonneg hε]

lemma invDiag_le_of_posDef_add {s : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (hH : (A + c • B).PosDef) (i : Fin s) :
    (A + c • B)⁻¹ i i ≤ A⁻¹ i i := by
  set H : Matrix (Fin s) (Fin s) ℝ := A + c • B
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  let e : Fin s → ℝ := Pi.single i 1
  let w : Fin s → ℝ := H⁻¹.mulVec e
  have hHw : H.mulVec w = e := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH_unit, Matrix.one_mulVec]
  have hwi : w i = H⁻¹ i i := by
    simp [w, e]
  have hwe : w ⬝ᵥ e = w i := by
    simp [e, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  have hR : w ⬝ᵥ (H.mulVec w) = H⁻¹ i i := by
    rw [hHw, hwe, hwi]
  have hAB : w ⬝ᵥ (H.mulVec w)
      = w ⬝ᵥ (A.mulVec w) + c * (w ⬝ᵥ (B.mulVec w)) := by
    dsimp [H]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    simp only [smul_eq_mul]
  have hBnonneg : 0 ≤ w ⬝ᵥ (B.mulVec w) := by
    simpa [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg w
  have hle : w ⬝ᵥ (A.mulVec w) ≤ w ⬝ᵥ (H.mulVec w) := by
    rw [hAB]
    have hcB : 0 ≤ c * (w ⬝ᵥ (B.mulVec w)) := mul_nonneg hc hBnonneg
    linarith
  have hcoord := ellipsoid_coord_bound hA (w ⬝ᵥ (H.mulVec w)) w hle i
  rw [hR, hwi] at hcoord
  have hdiag : 0 < H⁻¹ i i := hH.inv.diag_pos
  have hsq : H⁻¹ i i * H⁻¹ i i ≤ H⁻¹ i i * A⁻¹ i i := by
    simpa [sq] using hcoord
  exact (mul_le_mul_iff_of_pos_left hdiag).mp hsq

lemma invDiagSum_Geps_le {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {M : ℕ} {ε : ℝ} (hε : 0 < ε) :
    invDiagSum (Geps G M ε) ≤ invDiagSum G := by
  unfold invDiagSum
  refine Finset.sum_le_sum fun i _ => ?_
  exact invDiag_le_of_posDef_add hG (D2R_posDef s M) (le_of_lt hε)
    (Geps_posDef hG hε) i

noncomputable def epsBox {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) : ℝ :=
  1 / (matAbsSum (D2R s M) * invDiagSum G + 1)

lemma epsBox_pos {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (M : ℕ) :
    0 < epsBox (s := s) G M := by
  unfold epsBox
  have hS : 0 ≤ matAbsSum (D2R s M) := matAbsSum_nonneg _
  have hI : 0 ≤ invDiagSum G := invDiagSum_nonneg hG
  have hden : 0 < matAbsSum (D2R s M) * invDiagSum G + 1 := by
    have := mul_nonneg hS hI
    linarith
  exact one_div_pos.mpr hden

lemma prod_Geps_le {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {M : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsBox G M) :
    matAbsSum (Geps G M ε) * invDiagSum (Geps G M ε)
      ≤ matAbsSum G * invDiagSum G + 1 := by
  set H : Matrix (Fin s) (Fin s) ℝ := Geps G M ε
  have hS_H : matAbsSum H ≤ matAbsSum G + ε * matAbsSum (D2R s M) :=
    matAbsSum_Geps_le (le_of_lt hε0)
  have hD_H : invDiagSum H ≤ invDiagSum G := invDiagSum_Geps_le hG hε0
  have hSH_nonneg : 0 ≤ matAbsSum H := matAbsSum_nonneg H
  have hDG_nonneg : 0 ≤ invDiagSum G := invDiagSum_nonneg hG
  have hSD_nonneg : 0 ≤ matAbsSum (D2R s M) := matAbsSum_nonneg _
  have h1 : matAbsSum H * invDiagSum H ≤ matAbsSum H * invDiagSum G :=
    mul_le_mul_of_nonneg_left hD_H hSH_nonneg
  have h2 : matAbsSum H * invDiagSum G ≤
      (matAbsSum G + ε * matAbsSum (D2R s M)) * invDiagSum G :=
    mul_le_mul_of_nonneg_right hS_H hDG_nonneg
  have h3 : (matAbsSum G + ε * matAbsSum (D2R s M)) * invDiagSum G
      = matAbsSum G * invDiagSum G
        + ε * (matAbsSum (D2R s M) * invDiagSum G) := by ring
  have hsmall : ε * (matAbsSum (D2R s M) * invDiagSum G) < 1 := by
    set X : ℝ := matAbsSum (D2R s M) * invDiagSum G
    have hX : 0 ≤ X := mul_nonneg hSD_nonneg hDG_nonneg
    have hden : 0 < X + 1 := by linarith
    have hdiv : ε < 1 / (X + 1) := by
      simpa [epsBox, X] using hε
    have hlt := (lt_div_iff₀ hden).mp hdiv
    have hεle : 0 ≤ ε := le_of_lt hε0
    have hleX : ε * X ≤ ε * (X + 1) :=
      mul_le_mul_of_nonneg_left (by linarith : X ≤ X + 1) hεle
    linarith
  linarith

lemma isMinMod_mem_box_of_prod_le {s : ℕ} {G H : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) (hH : H.PosDef)
    {m q : ℕ} (hm : 0 < m) (hmq : m ≤ 8 * q)
    {x : ZVec s} (hx : IsMinMod H m x)
    (hP : matAbsSum H * invDiagSum H ≤ matAbsSum G * invDiagSum G + 1) :
    x ∈ box (s := s) (q * boxRadius G) := by
  rw [mem_box]
  intro i
  obtain ⟨y, z, hyrange, hxz⟩ := exists_round_mod hm x
  have hy8q : ∀ j : Fin s, |(y j : ℝ)| ≤ 8 * (q : ℝ) := by
    intro j
    have h0 : (0 : ℝ) ≤ (y j : ℝ) := by exact_mod_cast (hyrange j).1
    have hlt : (y j : ℝ) < (m : ℝ) := by exact_mod_cast (hyrange j).2
    have hmqR : (m : ℝ) ≤ 8 * (q : ℝ) := by exact_mod_cast hmq
    rw [abs_of_nonneg h0]
    linarith
  have hqy : qZ H y ≤ matAbsSum H * (8 * (q : ℝ)) ^ 2 :=
    qZ_le_matAbsSum H y (8 * (q : ℝ)) (by positivity) hy8q
  have hqxy : qZ H x ≤ qZ H y := by
    have hcomp : qZ H x ≤ qZ H (x + smulZ m (-z)) := hx (-z)
    have harg : x + smulZ m (-z) = y := by
      ext j
      have hxzj : x j = y j + (m : ℤ) * z j := by
        simpa [smulZ] using congr_fun hxz j
      have h1 : (x + smulZ m (-z)) j = x j + (m : ℤ) * (-z j) := rfl
      have h2 : (m : ℤ) * (-z j) = -((m : ℤ) * z j) := by ring
      rw [h1, h2]
      linarith [hxzj]
    rwa [harg] at hcomp
  have hq64 : qZ H x ≤ matAbsSum H * (64 * (q : ℝ) ^ 2) := by
    have hEq : (8 * (q : ℝ)) ^ 2 = 64 * (q : ℝ) ^ 2 := by ring
    rw [hEq] at hqy
    linarith
  have hcoord := coord_sq_le_invDiagSum hH x i
  have hDH : 0 ≤ invDiagSum H := invDiagSum_nonneg hH
  have hSH : 0 ≤ matAbsSum H := matAbsSum_nonneg H
  have hsq1 : invDiagSum H * qZ H x
      ≤ invDiagSum H * (matAbsSum H * (64 * (q : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hq64 hDH
  have hsq2 : invDiagSum H * (matAbsSum H * (64 * (q : ℝ) ^ 2))
      = 64 * (q : ℝ) ^ 2 * (matAbsSum H * invDiagSum H) := by ring
  have hq2nonneg : (0 : ℝ) ≤ 64 * (q : ℝ) ^ 2 := by positivity
  have hsq3 : 64 * (q : ℝ) ^ 2 * (matAbsSum H * invDiagSum H)
      ≤ 64 * (q : ℝ) ^ 2 * (matAbsSum G * invDiagSum G + 1) :=
    mul_le_mul_of_nonneg_left hP hq2nonneg
  have hsq4 : ((x i : ℝ)) ^ 2 ≤ 64 * (q : ℝ) ^ 2
      * (matAbsSum G * invDiagSum G + 1) := by
    have h1 := le_trans hcoord hsq1
    have h2 := le_trans h1 (le_of_eq hsq2)
    exact le_trans h2 hsq3
  have hPG : 0 ≤ matAbsSum G * invDiagSum G :=
    mul_nonneg (matAbsSum_nonneg G) (invDiagSum_nonneg hG)
  have hu1 : (1 : ℝ) ≤ matAbsSum G * invDiagSum G + 1 := by linarith
  have hceil : (16 : ℝ) * (matAbsSum G * invDiagSum G + 1)
      ≤ (boxRadius G : ℝ) := by
    simpa [boxRadius] using Nat.le_ceil (16 * (matAbsSum G * invDiagSum G + 1))
  have hR2 : 64 * (matAbsSum G * invDiagSum G + 1)
      ≤ (boxRadius G : ℝ) ^ 2 := by
    set u : ℝ := matAbsSum G * invDiagSum G + 1
    have hu4 : (1 : ℝ) ≤ 4 * u := by linarith
    have h64 : 64 * u ≤ 256 * u ^ 2 := by
      calc 64 * u = (64 * u) * 1 := by ring
        _ ≤ (64 * u) * (4 * u) :=
            mul_le_mul_of_nonneg_left hu4 (by positivity)
        _ = 256 * u ^ 2 := by ring
    have hsquare : (boxRadius G : ℝ) ^ 2 ≥ (16 * u) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hceil 2
    have h256 : (16 * u) ^ 2 = 256 * u ^ 2 := by ring
    linarith [h64, hsquare, h256]
  have hsqR : ((x i : ℝ)) ^ 2 ≤ (((q * boxRadius G : ℕ) : ℝ)) ^ 2 := by
    have hstep : (q : ℝ) ^ 2 * (64 * (matAbsSum G * invDiagSum G + 1))
        ≤ (q : ℝ) ^ 2 * (boxRadius G : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hR2 (by positivity)
    calc ((x i : ℝ)) ^ 2 ≤ 64 * (q : ℝ) ^ 2
          * (matAbsSum G * invDiagSum G + 1) := hsq4
      _ = (q : ℝ) ^ 2 * (64 * (matAbsSum G * invDiagSum G + 1)) := by ring
      _ ≤ (q : ℝ) ^ 2 * (boxRadius G : ℝ) ^ 2 := hstep
      _ = (((q * boxRadius G : ℕ) : ℝ)) ^ 2 := by push_cast; ring
  have habsR : |(x i : ℝ)| ≤ ((q * boxRadius G : ℕ) : ℝ) := by
    have h := sq_le_sq.mp hsqR
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((q * boxRadius G : ℕ) : ℝ))] at h
  have hbound := abs_le.mp habsR
  have hl : -((q * boxRadius G : ℕ) : ℤ) ≤ x i := by exact_mod_cast hbound.1
  have hr : x i ≤ ((q * boxRadius G : ℕ) : ℤ) := by exact_mod_cast hbound.2
  exact abs_le.mpr ⟨hl, hr⟩

noncomputable def epsShift {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (q : ℕ) : ℝ :=
  min (eps0 G (q * boxRadius G)) (epsBox (s := s) G (q * boxRadius G)) / 2

lemma epsShift_pos {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    0 < epsShift (s := s) G q := by
  unfold epsShift
  have h1 : 0 < eps0 G (q * boxRadius G) := eps0_pos G _
  have h2 : 0 < epsBox (s := s) G (q * boxRadius G) := epsBox_pos hG _
  have hm : 0 < min (eps0 G (q * boxRadius G)) (epsBox (s := s) G (q * boxRadius G)) :=
    lt_min h1 h2
  linarith

lemma epsShift_lt_eps0 {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    epsShift (s := s) G q < eps0 G (q * boxRadius G) := by
  unfold epsShift
  have h1 : 0 < eps0 G (q * boxRadius G) := eps0_pos G _
  have h2 : 0 < epsBox (s := s) G (q * boxRadius G) := epsBox_pos hG _
  have hm : 0 < min (eps0 G (q * boxRadius G)) (epsBox (s := s) G (q * boxRadius G)) :=
    lt_min h1 h2
  have hle := min_le_left (eps0 G (q * boxRadius G)) (epsBox (s := s) G (q * boxRadius G))
  linarith

lemma epsShift_lt_epsBox {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    epsShift (s := s) G q < epsBox (s := s) G (q * boxRadius G) := by
  unfold epsShift
  have h1 : 0 < eps0 G (q * boxRadius G) := eps0_pos G _
  have h2 : 0 < epsBox (s := s) G (q * boxRadius G) := epsBox_pos hG _
  have hm : 0 < min (eps0 G (q * boxRadius G)) (epsBox (s := s) G (q * boxRadius G)) :=
    lt_min h1 h2
  have hle := min_le_right (eps0 G (q * boxRadius G)) (epsBox (s := s) G (q * boxRadius G))
  linarith

lemma epsShift_prod_le {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    matAbsSum (Geps G (q * boxRadius G) (epsShift G q))
        * invDiagSum (Geps G (q * boxRadius G) (epsShift G q))
      ≤ matAbsSum G * invDiagSum G + 1 :=
  prod_Geps_le hG (epsShift_pos hG q) (epsShift_lt_epsBox hG q)

lemma epsShift_noTies {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    NoTiesOnBox (Geps G (q * boxRadius G) (epsShift G q)) (q * boxRadius G) :=
  geps_noTiesOnBox (epsShift_pos hG q) (epsShift_lt_eps0 hG q)

lemma epsShift_box_bound {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {q : ℕ} {m : ℕ} (hm : 0 < m) (hmq : m ≤ 8 * q) {x : ZVec s}
    (hx : IsMinMod (Geps G (q * boxRadius G) (epsShift G q)) m x) :
    x ∈ box (s := s) (q * boxRadius G) :=
  isMinMod_mem_box_of_prod_le hG
    (Geps_posDef hG (epsShift_pos hG q)) hm hmq hx (epsShift_prod_le hG q)

theorem card_U3_Geps {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {q : ℕ} (hq : 1 ≤ q) :
    (U3Finset (Geps G (q * boxRadius G) (epsShift G q)) (q * boxRadius G)).card
      = 3 ^ s := by
  set M : ℕ := q * boxRadius G
  set ε : ℝ := epsShift G q
  have hε0 : 0 < ε := epsShift_pos hG q
  have hH : (Geps G M ε).PosDef := Geps_posDef hG hε0
  have hbox3 : ∀ x : ZVec s, IsMinMod (Geps G M ε) 3 x → x ∈ box (s := s) M := by
    intro x hx
    exact epsShift_box_bound hG (by norm_num : 0 < 3) (by omega : 3 ≤ 8 * q) hx
  have hnotie : NoTiesOnBox (Geps G M ε) M := epsShift_noTies hG q
  exact card_U3_eq_three_pow hH hbox3 hnotie

noncomputable abbrev shiftM {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (q : ℕ) : ℕ :=
  q * boxRadius G

noncomputable abbrev shiftEps {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (q : ℕ) : ℝ :=
  epsShift G q

noncomputable abbrev Hshift {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (q : ℕ) :
    Matrix (Fin s) (Fin s) ℝ :=
  Geps G (shiftM G q) (shiftEps G q)

noncomputable def L2Shift {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (q : ℕ)
    (α : ZVec s) (M : ℕ) : Finset (ZVec s) := by
  classical
  exact (box (s := s) M).filter (fun x => InQcoset q α x ∧ IsMinMod H (2 * q) x)

noncomputable def U4Shift {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (q : ℕ)
    (α : ZVec s) (M : ℕ) : Finset (ZVec s) := by
  classical
  exact (box (s := s) M).filter (fun x => InQcoset q α x ∧ IsMinMod H (4 * q) x)

@[simp] lemma mem_L2Shift {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {q : ℕ}
    {α : ZVec s} {M : ℕ} {x : ZVec s} :
    x ∈ L2Shift H q α M ↔
      x ∈ box (s := s) M ∧ InQcoset q α x ∧ IsMinMod H (2 * q) x := by
  classical
  unfold L2Shift
  simp

@[simp] lemma mem_U4Shift {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {q : ℕ}
    {α : ZVec s} {M : ℕ} {x : ZVec s} :
    x ∈ U4Shift H q α M ↔
      x ∈ box (s := s) M ∧ InQcoset q α x ∧ IsMinMod H (4 * q) x := by
  classical
  unfold U4Shift
  simp

def qDiv {s : ℕ} (q : ℕ) (x α : ZVec s) : ZVec s :=
  fun i => (x i - α i) / (q : ℤ)

lemma qDiv_eq_of_repr {s : ℕ} {q : ℕ} (hq : 0 < q) {α y x : ZVec s}
    (h : x = α + smulZ q y) : qDiv q x α = y := by
  funext i
  have hi : x i - α i = y i * (q : ℤ) := by
    have hh := congr_fun h i
    simp only [Pi.add_apply, smulZ] at hh
    linarith
  unfold qDiv
  exact Int.ediv_eq_of_eq_mul_left (by exact_mod_cast hq.ne') hi

lemma qDiv_repr {s : ℕ} {q : ℕ} (hq : 0 < q) {α x : ZVec s}
    (h : InQcoset q α x) :
    α + smulZ q (qDiv q x α) = x := by
  rcases h with ⟨y, rfl⟩
  have hy : qDiv q (α + smulZ q y) α = y := qDiv_eq_of_repr hq rfl
  rw [hy]

lemma exists_add_smulZ_twoq_of_qDiv_eq {s : ℕ} {q : ℕ} (hq : 0 < q)
    {α x y : ZVec s} (hx : InQcoset q α x) (hy : InQcoset q α y)
    (h : toV2 (qDiv q x α) = toV2 (qDiv q y α)) :
    ∃ z : ZVec s, y = x + smulZ (2 * q) z := by
  obtain ⟨z, hz⟩ := exists_eq_add_smulZ_two_of_toV2_eq (x := qDiv q x α) (y := qDiv q y α) h
  refine ⟨z, ?_⟩
  have hxr := qDiv_repr hq hx
  have hyr := qDiv_repr hq hy
  calc y = α + smulZ q (qDiv q y α) := hyr.symm
    _ = α + smulZ q (qDiv q x α + smulZ 2 z) := by rw [hz]
    _ = (α + smulZ q (qDiv q x α)) + smulZ (2 * q) z := by
        ext i
        simp only [Pi.add_apply, smulZ]
        push_cast
        ring
    _ = x + smulZ (2 * q) z := by rw [hxr]

lemma L2Shift_injOn_qDiv {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {q M : ℕ}
    {α : ZVec s} (hq : 0 < q) (hnotie : NoTiesOnBox H M)
    (hα : ¬ InQcoset q 0 α) :
    Set.InjOn (fun x => toV2 (qDiv q x α)) (L2Shift H q α M : Set (ZVec s)) := by
  intro x hx y hy hxy
  rcases mem_L2Shift.mp hx with ⟨hxbox, hxα, hxmin⟩
  rcases mem_L2Shift.mp hy with ⟨hybox, hyα, hymin⟩
  obtain ⟨z, hyz⟩ := exists_add_smulZ_twoq_of_qDiv_eq hq hxα hyα hxy
  have hqx_le : qZ H x ≤ qZ H y := by
    have h := hxmin z
    rwa [← hyz] at h
  have hqy_le : qZ H y ≤ qZ H x := by
    have h := hymin (-z)
    have harg : y + smulZ (2 * q) (-z) = x := by
      rw [hyz]
      ext i
      simp only [Pi.add_apply, smulZ, Pi.neg_apply]
      push_cast
      ring
    rwa [harg] at h
  have hqeq : qZ H x = qZ H y := le_antisymm hqx_le hqy_le
  rcases hnotie x hxbox y hybox hqeq with h | h
  · exact h
  · exfalso
    apply hα
    have hxneg : x = smulZ q (-z) := by
      ext i
      have hyzi := congr_fun hyz i
      have hyxi := congr_fun h i
      simp only [Pi.add_apply, smulZ, Pi.neg_apply] at hyzi hyxi
      push_cast at hyzi
      have h2 : (2 : ℤ) * x i = -((2 : ℤ) * (q : ℤ) * z i) := by linarith
      have hfac : (2 : ℤ) * (x i + (q : ℤ) * z i) = 0 := by linarith
      have hzero : x i + (q : ℤ) * z i = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (by norm_num)
      simp only [smulZ, Pi.neg_apply]
      linarith
    rcases hxα with ⟨y', hxy'⟩
    refine ⟨-z - y', ?_⟩
    have hsub : α = x - smulZ q y' := by
      rw [hxy']
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, smulZ]
      ring
    rw [hsub, hxneg]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, smulZ, Pi.neg_apply, Pi.zero_apply]
    ring

theorem card_L2Shift {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {q M : ℕ}
    {α : ZVec s} (hH : H.PosDef) (hq : 0 < q) (hnotie : NoTiesOnBox H M)
    (hbox2q : ∀ x : ZVec s, IsMinMod H (2 * q) x → x ∈ box (s := s) M)
    (hα : ¬ InQcoset q 0 α) :
    (L2Shift H q α M).card = 2 ^ s := by
  classical
  let f : ZVec s → V2 s := fun x => toV2 (qDiv q x α)
  have hinj : Set.InjOn f (L2Shift H q α M : Set (ZVec s)) :=
    L2Shift_injOn_qDiv hq hnotie hα
  have himg : (L2Shift H q α M).image f = Finset.univ := by
    apply Finset.ext
    intro c
    constructor
    · intro _; exact Finset.mem_univ c
    · intro _
      let y0 : ZVec s := fun i => (((c i).val : ℕ) : ℤ)
      have hy0 : toV2 y0 = c := by
        funext i
        simp only [toV2, y0, Int.cast_natCast]
        exact ZMod.natCast_zmod_val (c i)
      let x0 : ZVec s := α + smulZ q y0
      obtain ⟨x, z, hxmin, hxeq⟩ := exists_minMod_coset hH (by positivity : 0 < 2 * q) x0
      have hxbox : x ∈ box (s := s) M := hbox2q x hxmin
      have hxeq' : x = α + smulZ q (y0 + smulZ 2 z) := by
        rw [hxeq]
        ext i
        simp only [x0, Pi.add_apply, smulZ]
        push_cast
        ring
      have hxα : InQcoset q α x := ⟨y0 + smulZ 2 z, hxeq'⟩
      have hxmem : x ∈ L2Shift H q α M :=
        mem_L2Shift.mpr ⟨hxbox, hxα, hxmin⟩
      have hqd : qDiv q x α = y0 + smulZ 2 z := qDiv_eq_of_repr hq hxeq'
      have hfx : f x = c := by
        dsimp [f]
        rw [hqd, toV2_add, toV2_smulZ_two, add_zero, hy0]
      exact Finset.mem_image.mpr ⟨x, hxmem, hfx⟩
  have hcard := Finset.card_image_of_injOn hinj
  rw [himg] at hcard
  have hV2 : (Finset.univ : Finset (V2 s)).card = 2 ^ s := by
    rw [Finset.card_univ, card_V2]
  exact hcard.symm.trans hV2

theorem card_L2Shift_Hshift {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {q : ℕ} (hq : 1 ≤ q) {α : ZVec s}
    (hα : ¬ InQcoset q 0 α) :
    (L2Shift (Hshift G q) q α (shiftM G q)).card = 2 ^ s :=
  card_L2Shift (Geps_posDef hG (epsShift_pos hG q)) (by omega : 0 < q)
    (epsShift_noTies hG q)
    (fun x hx => epsShift_box_bound hG (by positivity : 0 < 2 * q)
      (by omega : 2 * q ≤ 8 * q) hx) hα

noncomputable def pairSum {s : ℕ} (A B : Finset (ZVec s)) (k : ℕ) : Finset (ZVec s) := by
  classical
  exact (A.product B).image (fun p => p.1 + smulZ k p.2)

noncomputable def shiftTripleSum {s : ℕ} (r : ZVec s) (A B : Finset (ZVec s)) (k : ℕ) :
    Finset (ZVec s) := by
  classical
  exact (A.product B).image (fun p => r + p.1 + smulZ k p.2)

lemma exists_qcoset_min {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {q : ℕ} (hq : 0 < q) (α : ZVec s) :
    ∃ r : ZVec s, InQcoset q α r ∧ IsMinMod H q r := by
  obtain ⟨r, z, hrmin, hreq⟩ := exists_minMod_coset hH hq α
  exact ⟨r, ⟨z, hreq⟩, hrmin⟩

theorem U4Shift_subset_pairSum {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {q : ℕ} (hq : 1 ≤ q) {α : ZVec s} :
    U4Shift (Hshift G q) q α (shiftM G q) ⊆
      pairSum (L2Shift (Hshift G q) q α (shiftM G q))
        (U3Finset (Hshift G q) (shiftM G q)) (2 * q) := by
  intro u hu
  rcases mem_U4Shift.mp hu with ⟨_, huα, humin⟩
  have hH : (Hshift G q).PosDef := Geps_posDef hG (epsShift_pos hG q)
  obtain ⟨v1, v2, hv1α, hv1min, hv2min, hueq, _⟩ :=
    U4_subset_L2_add_U3 hH (by omega : 0 < q) huα humin
  have hv1box : v1 ∈ box (s := s) (shiftM G q) :=
    epsShift_box_bound hG (by positivity : 0 < 2 * q)
      (by omega : 2 * q ≤ 8 * q) hv1min
  have hv2box : v2 ∈ box (s := s) (shiftM G q) :=
    epsShift_box_bound hG (by norm_num : 0 < 3) (by omega : 3 ≤ 8 * q) hv2min
  have hv1L : v1 ∈ L2Shift (Hshift G q) q α (shiftM G q) :=
    mem_L2Shift.mpr ⟨hv1box, hv1α, hv1min⟩
  have hv2U : v2 ∈ U3Finset (Hshift G q) (shiftM G q) :=
    mem_U3Finset.mpr ⟨hv2box, hv2min⟩
  exact Finset.mem_image.mpr
    ⟨(v1, v2), Finset.mem_product.mpr ⟨hv1L, hv2U⟩, hueq.symm⟩

theorem L2Shift_subset_shiftTripleSum {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {q : ℕ} (hq : 1 ≤ q) {α r : ZVec s}
    (hrα : InQcoset q α r) (hrmin : IsMinMod (Hshift G q) q r) :
    L2Shift (Hshift G q) q α (shiftM G q) ⊆
      shiftTripleSum r (L2Shift (Hshift G q) q 0 (shiftM G q))
        (U3Finset (Hshift G q) (shiftM G q)) (2 * q) := by
  intro x hx
  rcases mem_L2Shift.mp hx with ⟨_, hxα, hxmin⟩
  have hH : (Hshift G q).PosDef := Geps_posDef hG (epsShift_pos hG q)
  obtain ⟨v, u, hv, hu3, hxeq⟩ :=
    L2_subset_r_add hH (by omega : 0 < q) hrα hrmin hxα hxmin
  have hvR : v ∈ box (s := s) (boxRadius G) := by
    have h1 := isMinMod_mem_box_of_prod_le hG hH
      (m := 2) (q := 1) (by norm_num : 0 < 2) (by norm_num : 2 ≤ 8 * 1) hv
      (epsShift_prod_le hG q)
    simpa using h1
  have hvL2 : smulZ q v ∈ L2Shift (Hshift G q) q 0 (shiftM G q) := by
    have hin : InQcoset q 0 (smulZ q v) := ⟨v, by simp⟩
    have hmin : IsMinMod (Hshift G q) (2 * q) (smulZ q v) :=
      (isMinMod_smulZ_iff (H := Hshift G q) (m := 2) (q := q) (by omega : 0 < q) v).mpr hv
    have hbox : smulZ q v ∈ box (s := s) (shiftM G q) := by
      simpa [shiftM] using box_smulZ_neg_mem (s := s) (M := boxRadius G) hvR q
    exact mem_L2Shift.mpr ⟨hbox, hin, hmin⟩
  have huU : u ∈ U3Finset (Hshift G q) (shiftM G q) := by
    have hubox : u ∈ box (s := s) (shiftM G q) :=
      epsShift_box_bound hG (by norm_num : 0 < 3) (by omega : 3 ≤ 8 * q) hu3
    exact mem_U3Finset.mpr ⟨hubox, hu3⟩
  exact Finset.mem_image.mpr
    ⟨(smulZ q v, u), Finset.mem_product.mpr ⟨hvL2, huU⟩, hxeq.symm⟩

theorem L2Shift_zero_subset_image {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {q : ℕ} (hq : 1 ≤ q) :
    L2Shift (Hshift G q) q 0 (shiftM G q) ⊆
      (U3Finset (Hshift G q) (shiftM G q)).image (smulZ q) := by
  intro x hx
  rcases mem_L2Shift.mp hx with ⟨_, hx0, hxmin⟩
  have hH : (Hshift G q).PosDef := Geps_posDef hG (epsShift_pos hG q)
  obtain ⟨u, hu3, hxu⟩ :=
    L2Zero_subset_U3 hH (by omega : 0 < q) hx0 hxmin
  have hubox : u ∈ box (s := s) (shiftM G q) :=
    epsShift_box_bound hG (by norm_num : 0 < 3) (by omega : 3 ≤ 8 * q) hu3
  exact Finset.mem_image.mpr ⟨u, mem_U3Finset.mpr ⟨hubox, hu3⟩, hxu.symm⟩

/-! ## Lexicographic sign rule on integer vectors -/

def lexNonneg {s : ℕ} (x : ZVec s) : Prop :=
  x = 0 ∨ ∃ i : Fin s, (∀ j : Fin s, j < i → x j = 0) ∧ 0 < x i

instance lexNonnegDecidable (s : ℕ) : DecidablePred (lexNonneg (s := s)) := by
  intro x
  unfold lexNonneg
  infer_instance

lemma lexNonneg_zero {s : ℕ} : lexNonneg (0 : ZVec s) :=
  Or.inl rfl

lemma lexNonneg_neg_iff {s : ℕ} {x : ZVec s} (hx : x ≠ 0) :
    lexNonneg (-x) ↔ ¬ lexNonneg x := by
  classical
  constructor
  · intro hneg hpos
    rcases hpos with h0 | ⟨i, hi0, hipos⟩
    · exact hx h0
    rcases hneg with h0 | ⟨k, hk0, hkpos⟩
    · exact hx (neg_eq_zero.mp h0)
    have hk_neg : x k < 0 := by
      have := hkpos
      simp only [Pi.neg_apply] at this
      linarith
    rcases lt_trichotomy i k with hlt | heq | hgt
    · have hz := hk0 i hlt
      simp only [Pi.neg_apply] at hz
      have hxi : x i = 0 := neg_eq_zero.mp hz
      linarith
    · subst heq; linarith
    · have hz := hi0 k hgt
      linarith
  · intro hnot
    let F : Finset (Fin s) := Finset.univ.filter (fun i => x i ≠ 0)
    have hFne : F.Nonempty := by
      by_contra hE
      apply hx
      funext i
      by_contra hi
      have hmem : i ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
      exact hE ⟨i, hmem⟩
    obtain ⟨i0, hi0F, hmin⟩ := Finset.exists_min_image F (fun i : Fin s => i) hFne
    have hi0 : x i0 ≠ 0 := by simpa [F] using hi0F
    have hbefore : ∀ j : Fin s, j < i0 → x j = 0 := by
      intro j hj
      by_contra hj0
      have hjF : j ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj0
      exact not_lt_of_ge (hmin j hjF) hj
    rcases lt_or_gt_of_ne hi0 with hlt | hgt
    · refine Or.inr ⟨i0, ?_, ?_⟩
      · intro j hj
        simp [hbefore j hj]
      · simp only [Pi.neg_apply]; linarith
    · exact absurd (Or.inr ⟨i0, hbefore, hgt⟩) hnot

lemma zero_mem_U3Finset {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {M : ℕ} : (0 : ZVec s) ∈ U3Finset H M := by
  classical
  rw [mem_U3Finset]
  refine ⟨box_zero_mem, ?_⟩
  intro z
  rw [zero_add, qZ_zero, qZ_smulZ]
  exact mul_nonneg (by positivity) (qZ_nonneg hH z)

lemma neg_mem_U3Finset {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {M : ℕ}
    {u : ZVec s} (hu : u ∈ U3Finset H M) : -u ∈ U3Finset H M := by
  classical
  rcases mem_U3Finset.mp hu with ⟨hbox, hmin⟩
  exact mem_U3Finset.mpr ⟨box_neg_mem hbox, IsMinMod.neg hmin⟩

lemma card_filter_half {s : ℕ} {U : Finset (ZVec s)} {P : ZVec s → Prop}
    [DecidablePred P] (h0 : (0 : ZVec s) ∈ U) (hneg : ∀ u ∈ U, -u ∈ U)
    (hP0 : P 0) (hPneg : ∀ u ∈ U, u ≠ 0 → (P (-u) ↔ ¬ P u)) :
    (U.filter P).card = (U.card + 1) / 2 := by
  classical
  let U' : Finset (ZVec s) := U.erase 0
  let S : Finset (ZVec s) := U'.filter P
  let T : Finset (ZVec s) := U'.filter (fun u => ¬ P u)
  have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem h0
  have hmaps : ∀ u ∈ S, -u ∈ T := by
    intro u hu
    have hu' : u ∈ U'.filter P := hu
    rcases Finset.mem_filter.mp hu' with ⟨huU', hPu⟩
    have huU : u ∈ U := Finset.mem_of_mem_erase huU'
    have hune : u ≠ 0 := (Finset.mem_erase.mp huU').1
    have hmemU' : -u ∈ U' := by
      rw [Finset.mem_erase]
      exact ⟨neg_ne_zero.mpr hune, hneg u huU⟩
    have hnot : ¬ P (-u) := fun h => ((hPneg u huU hune).mp h) hPu
    have hmemT : -u ∈ U'.filter (fun u => ¬ P u) :=
      Finset.mem_filter.mpr ⟨hmemU', hnot⟩
    exact hmemT
  have hcardST : S.card = T.card := by
    refine Finset.card_bij (fun u _ => -u) ?_ ?_ ?_
    · intro u hu; exact hmaps u hu
    · intro a _ b _ h; exact neg_injective h
    · intro v hv
      have hv' : v ∈ U'.filter (fun u => ¬ P u) := hv
      rcases Finset.mem_filter.mp hv' with ⟨hvU', hnv⟩
      have hvU : v ∈ U := Finset.mem_of_mem_erase hvU'
      have hvne : v ≠ 0 := (Finset.mem_erase.mp hvU').1
      have hmemS : -v ∈ S := by
        refine Finset.mem_filter.mpr ⟨?_, (hPneg v hvU hvne).mpr hnv⟩
        rw [Finset.mem_erase]
        exact ⟨neg_ne_zero.mpr hvne, hneg v hvU⟩
      exact ⟨-v, hmemS, by simp⟩
  have hS_T_card : S.card + T.card = U'.card := by
    have hunion : S ∪ T = U' := by
      apply Finset.ext
      intro u
      simp only [S, T, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu
        by_cases hp : P u
        · exact Or.inl ⟨hu, hp⟩
        · exact Or.inr ⟨hu, hp⟩
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro u huS huT
      have huS' : u ∈ U'.filter P := huS
      have huT' : u ∈ U'.filter (fun u => ¬ P u) := huT
      rcases Finset.mem_filter.mp huS' with ⟨_, hP⟩
      rcases Finset.mem_filter.mp huT' with ⟨_, hnP⟩
      exact hnP hP
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h2S : 2 * S.card = U'.card := by omega
  have hfilter : U.filter P = insert (0 : ZVec s) S := by
    apply Finset.ext
    intro u
    constructor
    · intro hu
      rcases Finset.mem_filter.mp hu with ⟨huU, hPu⟩
      by_cases hu0 : u = 0
      · subst hu0; exact Finset.mem_insert_self 0 S
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_filter.mpr ⟨?_, hPu⟩
        rw [Finset.mem_erase]
        exact ⟨hu0, huU⟩
    · intro hu
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact Finset.mem_filter.mpr ⟨h0, hP0⟩
      · have huS' : u ∈ U'.filter P := huS
        rcases Finset.mem_filter.mp huS' with ⟨hu', hPu⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu', hPu⟩
  have h0notS : (0 : ZVec s) ∉ S := by
    simp [S, U']
  have hcard_final : (U.filter P).card = S.card + 1 := by
    rw [hfilter, Finset.card_insert_of_notMem h0notS]
  have hUpos : 0 < U.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hUeq : U.card = 2 * S.card + 1 := by omega
  rw [hcard_final, hUeq]
  have hdiv : (2 * S.card + 1 + 1) / 2 = S.card + 1 := by
    have h2 : 2 * S.card + 1 + 1 = 2 * (S.card + 1) := by ring
    rw [h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  exact hdiv.symm

lemma card_U3Plus {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {q : ℕ} (hq : 1 ≤ q) :
    ((U3Finset (Hshift G q) (shiftM G q)).filter lexNonneg).card
      = (3 ^ s + 1) / 2 := by
  classical
  have hH : (Hshift G q).PosDef := Geps_posDef hG (epsShift_pos hG q)
  have hcard := card_U3_Geps hG hq
  have hhalf := card_filter_half (U := U3Finset (Hshift G q) (shiftM G q))
    (P := lexNonneg) (zero_mem_U3Finset hH)
    (fun u hu => neg_mem_U3Finset hu)
    lexNonneg_zero
    (fun u _ hu => lexNonneg_neg_iff (x := u) hu)
  rw [hhalf, hcard]

/-! ## Half-pair pruning `⟨v,u⟩ ≤_lex 0` -/

def pairLeLex {s : ℕ} (G D : Matrix (Fin s) (Fin s) ℝ) (v u : ZVec s) : Prop :=
  ipZ G v u < 0 ∨
    (ipZ G v u = 0 ∧ (ipZ D v u < 0 ∨ (ipZ D v u = 0 ∧ lexNonneg u)))

noncomputable instance pairLeLexDecidable (s : ℕ) (G D : Matrix (Fin s) (Fin s) ℝ) :
    DecidableRel (pairLeLex (s := s) G D) := by
  classical
  intro v u
  unfold pairLeLex
  infer_instance

lemma lex_sign_neg_iff (a b : ℝ) (L L' : Prop) (hL : L' ↔ ¬ L) :
    (-a < 0 ∨ (-a = 0 ∧ (-b < 0 ∨ (-b = 0 ∧ L')))) ↔
      ¬ (a < 0 ∨ (a = 0 ∧ (b < 0 ∨ (b = 0 ∧ L)))) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have h1 : ¬ (-a < 0) := by intro h; linarith
    have h2 : ¬ (-a = 0) := by intro h; linarith
    simp [h1, h2, ha]
  · subst ha
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have h1 : ¬ (-b < 0) := by intro h; linarith
      have h2 : ¬ (-b = 0) := by intro h; linarith
      simp [h1, h2, hb]
    · subst hb
      simp [hL]
    · have h1 : -b < 0 := by linarith
      have hbneg : ¬ (b < 0) := by linarith
      have hbne : b ≠ 0 := by linarith
      simp [h1, hbneg, hbne]
  · have h1 : -a < 0 := by linarith
    have haneg : ¬ (a < 0) := by linarith
    have hane : a ≠ 0 := by linarith
    simp [h1, haneg, hane]

lemma pairLeLex_zero {s : ℕ} (G D : Matrix (Fin s) (Fin s) ℝ) (v : ZVec s) :
    pairLeLex G D v 0 := by
  unfold pairLeLex
  simp [lexNonneg_zero]

lemma pairLeLex_neg_iff {s : ℕ} {G D : Matrix (Fin s) (Fin s) ℝ} {v u : ZVec s}
    (hu : u ≠ 0) :
    pairLeLex G D v (-u) ↔ ¬ pairLeLex G D v u := by
  unfold pairLeLex
  rw [ipZ_neg_right, ipZ_neg_right]
  exact lex_sign_neg_iff (ipZ G v u) (ipZ D v u) (lexNonneg u) (lexNonneg (-u))
    (lexNonneg_neg_iff (x := u) hu)

lemma card_filter_pairLeLex_fixed {s : ℕ} {G D : Matrix (Fin s) (Fin s) ℝ}
    {v : ZVec s} {U : Finset (ZVec s)} (h0 : (0 : ZVec s) ∈ U)
    (hneg : ∀ u ∈ U, -u ∈ U) :
    (U.filter (fun u => pairLeLex G D v u)).card = (U.card + 1) / 2 := by
  classical
  refine card_filter_half (U := U) (P := fun u => pairLeLex G D v u) h0 hneg ?_ ?_
  · exact pairLeLex_zero G D v
  · intro u _ hu; exact pairLeLex_neg_iff hu

lemma card_pairLeLex_product {s : ℕ} {G D : Matrix (Fin s) (Fin s) ℝ}
    {V U : Finset (ZVec s)} (h0 : (0 : ZVec s) ∈ U) (hneg : ∀ u ∈ U, -u ∈ U) :
    ((V.product U).filter (fun p => pairLeLex G D p.1 p.2)).card
      = V.card * ((U.card + 1) / 2) := by
  classical
  let S : Finset (ZVec s × ZVec s) :=
    (V.product U).filter (fun p => pairLeLex G D p.1 p.2)
  have hmaps : Set.MapsTo Prod.fst (S : Set (ZVec s × ZVec s)) (V : Set (ZVec s)) := by
    intro p hp
    have hp' : p ∈ (V.product U).filter (fun p => pairLeLex G D p.1 p.2) := hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1
  calc S.card = ∑ v ∈ V, (S.filter (fun p => p.1 = v)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) hmaps]
    _ = ∑ v ∈ V, (U.filter (fun u => pairLeLex G D v u)).card := by
        refine Finset.sum_congr rfl fun v hv => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, hpv⟩
          have hpS' : p ∈ (V.product U).filter (fun p => pairLeLex G D p.1 p.2) := hpS
          rcases Finset.mem_filter.mp hpS' with ⟨hpProd, hpair⟩
          rcases Finset.mem_product.mp hpProd with ⟨_, hpu⟩
          rw [hpv] at hpair
          exact Finset.mem_filter.mpr ⟨hpu, hpair⟩
        · intro p1 hp1 p2 hp2 heq
          rcases p1 with ⟨v1, u1⟩
          rcases p2 with ⟨v2, u2⟩
          rcases Finset.mem_filter.mp hp1 with ⟨_, hv1⟩
          rcases Finset.mem_filter.mp hp2 with ⟨_, hv2⟩
          simp only at heq hv1 hv2
          subst hv1; subst hv2; subst heq; rfl
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huU, hpair⟩
          refine ⟨(v, u), ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, huU⟩, hpair⟩
    _ = ∑ _v ∈ V, ((U.card + 1) / 2) := by
        refine Finset.sum_congr rfl fun v _ => card_filter_pairLeLex_fixed h0 hneg
    _ = V.card * ((U.card + 1) / 2) := by
        simp [Finset.sum_const]

lemma three_pow_odd (s : ℕ) : Odd (3 ^ s) := by
  have h3 : Odd (3 : ℕ) := by norm_num [Odd]
  exact h3.pow

lemma two_pow_mul_half_three_pow_add_one (s : ℕ) :
    2 ^ s * ((3 ^ s + 1) / 2) = (6 ^ s + 2 ^ s) / 2 := by
  obtain ⟨k, hk⟩ := three_pow_odd s
  rw [hk]
  have hhalf : (2 * k + 1 + 1) / 2 = k + 1 := by
    have h : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hhalf]
  have h6 : 6 ^ s = 2 ^ s * (2 * k + 1) := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow, hk]
  rw [h6]
  have hnum : 2 ^ s * (2 * k + 1) + 2 ^ s = 2 * (2 ^ s * (k + 1)) := by ring
  rw [hnum, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

theorem card_pairLeLex_shift {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {q : ℕ} (hq : 1 ≤ q) {α : ZVec s}
    (hα : ¬ InQcoset q 0 α) :
    (((L2Shift (Hshift G q) q α (shiftM G q)).product
        (U3Finset (Hshift G q) (shiftM G q))).filter
          (fun p => pairLeLex G (D2R s (shiftM G q)) p.1 p.2)).card
      = (6 ^ s + 2 ^ s) / 2 := by
  classical
  have hH : (Hshift G q).PosDef := Geps_posDef hG (epsShift_pos hG q)
  have hL : (L2Shift (Hshift G q) q α (shiftM G q)).card = 2 ^ s :=
    card_L2Shift_Hshift hG hq hα
  have hU : (U3Finset (Hshift G q) (shiftM G q)).card = 3 ^ s :=
    card_U3_Geps hG hq
  have h0 : (0 : ZVec s) ∈ U3Finset (Hshift G q) (shiftM G q) :=
    zero_mem_U3Finset hH
  have hneg : ∀ u ∈ U3Finset (Hshift G q) (shiftM G q), -u ∈ U3Finset (Hshift G q) (shiftM G q) :=
    fun u hu => neg_mem_U3Finset hu
  have hprod := card_pairLeLex_product (G := G) (D := D2R s (shiftM G q))
    (V := L2Shift (Hshift G q) q α (shiftM G q))
    (U := U3Finset (Hshift G q) (shiftM G q)) h0 hneg
  rw [hprod, hL, hU]
  exact two_pow_mul_half_three_pow_add_one s

/-! ## Final perturbation scale (also controls inner-product lexicographic signs) -/

noncomputable def epsInner {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (q : ℕ) : ℝ :=
  1 / (matAbsSum (D2R s (shiftM G q)) * ((shiftM G q : ℕ) : ℝ) ^ 2 + 1)

noncomputable def epsFinal {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (q : ℕ) : ℝ :=
  min (epsShift G q) (epsInner G q) / 2

noncomputable abbrev Hfinal {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (q : ℕ) :
    Matrix (Fin s) (Fin s) ℝ :=
  Geps G (shiftM G q) (epsFinal G q)

lemma epsInner_pos {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (q : ℕ) :
    0 < epsInner (s := s) G q := by
  unfold epsInner
  have hS : 0 ≤ matAbsSum (D2R s (shiftM G q)) := matAbsSum_nonneg _
  have hM : (0 : ℝ) ≤ ((shiftM G q : ℕ) : ℝ) ^ 2 := sq_nonneg _
  have hden : 0 < matAbsSum (D2R s (shiftM G q)) * ((shiftM G q : ℕ) : ℝ) ^ 2 + 1 := by
    have := mul_nonneg hS hM
    linarith
  exact one_div_pos.mpr hden

lemma epsFinal_pos {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    0 < epsFinal (s := s) G q := by
  unfold epsFinal
  have h1 : 0 < epsShift (s := s) G q := epsShift_pos hG q
  have h2 : 0 < epsInner (s := s) G q := epsInner_pos q
  have hm : 0 < min (epsShift (s := s) G q) (epsInner (s := s) G q) := lt_min h1 h2
  linarith

lemma epsFinal_lt_epsShift {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    epsFinal (s := s) G q < epsShift (s := s) G q := by
  unfold epsFinal
  have h1 : 0 < epsShift (s := s) G q := epsShift_pos hG q
  have h2 : 0 < epsInner (s := s) G q := epsInner_pos q
  have hm : 0 < min (epsShift (s := s) G q) (epsInner (s := s) G q) := lt_min h1 h2
  have hle := min_le_left (epsShift (s := s) G q) (epsInner (s := s) G q)
  linarith

lemma epsFinal_lt_epsInner {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    epsFinal (s := s) G q < epsInner (s := s) G q := by
  unfold epsFinal
  have h1 : 0 < epsShift (s := s) G q := epsShift_pos hG q
  have h2 : 0 < epsInner (s := s) G q := epsInner_pos q
  have hm : 0 < min (epsShift (s := s) G q) (epsInner (s := s) G q) := lt_min h1 h2
  have hle := min_le_right (epsShift (s := s) G q) (epsInner (s := s) G q)
  linarith

lemma epsFinal_lt_eps0 {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    epsFinal (s := s) G q < eps0 G (q * boxRadius G) :=
  lt_trans (epsFinal_lt_epsShift hG q) (epsShift_lt_eps0 hG q)

lemma epsFinal_lt_epsBox {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    epsFinal (s := s) G q < epsBox (s := s) G (q * boxRadius G) :=
  lt_trans (epsFinal_lt_epsShift hG q) (epsShift_lt_epsBox hG q)

lemma epsFinal_inner_small {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    epsFinal (s := s) G q
        * (matAbsSum (D2R s (shiftM G q)) * ((shiftM G q : ℕ) : ℝ) ^ 2) < 1 := by
  set B : ℝ := matAbsSum (D2R s (shiftM G q)) * ((shiftM G q : ℕ) : ℝ) ^ 2
  have hB : 0 ≤ B := by
    have hS : 0 ≤ matAbsSum (D2R s (shiftM G q)) := matAbsSum_nonneg _
    have hM : (0 : ℝ) ≤ ((shiftM G q : ℕ) : ℝ) ^ 2 := sq_nonneg _
    exact mul_nonneg hS hM
  have hεpos : 0 < epsFinal (s := s) G q := epsFinal_pos hG q
  have hlt : epsFinal (s := s) G q < 1 / (B + 1) := by
    simpa [epsInner, B] using epsFinal_lt_epsInner hG q
  have hden : 0 < B + 1 := by linarith
  have hmul : epsFinal (s := s) G q * (B + 1) < 1 := (lt_div_iff₀ hden).mp hlt
  have hle : epsFinal (s := s) G q * B ≤ epsFinal (s := s) G q * (B + 1) :=
    mul_le_mul_of_nonneg_left (by linarith : B ≤ B + 1) (le_of_lt hεpos)
  linarith

lemma epsFinal_prod_le {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    matAbsSum (Hfinal (s := s) G q) * invDiagSum (Hfinal (s := s) G q)
      ≤ matAbsSum G * invDiagSum G + 1 :=
  prod_Geps_le hG (epsFinal_pos hG q) (epsFinal_lt_epsBox hG q)

lemma epsFinal_noTies {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) (q : ℕ) :
    NoTiesOnBox (Hfinal (s := s) G q) (shiftM G q) :=
  geps_noTiesOnBox (epsFinal_pos hG q) (epsFinal_lt_eps0 hG q)

lemma epsFinal_box_bound {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {q : ℕ} {m : ℕ} (hm : 0 < m) (hmq : m ≤ 8 * q) {x : ZVec s}
    (hx : IsMinMod (Hfinal (s := s) G q) m x) :
    x ∈ box (s := s) (shiftM G q) :=
  isMinMod_mem_box_of_prod_le hG (Geps_posDef hG (epsFinal_pos hG q)) hm hmq hx
    (epsFinal_prod_le hG q)

theorem card_U3_final {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {q : ℕ} (hq : 1 ≤ q) :
    (U3Finset (Hfinal (s := s) G q) (shiftM G q)).card = 3 ^ s := by
  have hε0 : 0 < epsFinal (s := s) G q := epsFinal_pos hG q
  have hH : (Hfinal (s := s) G q).PosDef := Geps_posDef hG hε0
  have hbox3 : ∀ x : ZVec s, IsMinMod (Hfinal (s := s) G q) 3 x → x ∈ box (s := s) (shiftM G q) := by
    intro x hx
    exact epsFinal_box_bound hG (by norm_num : 0 < 3) (by omega : 3 ≤ 8 * q) hx
  exact card_U3_eq_three_pow hH hbox3 (epsFinal_noTies hG q)

theorem card_L2Shift_final {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {q : ℕ} (hq : 1 ≤ q) {α : ZVec s} (hα : ¬ InQcoset q 0 α) :
    (L2Shift (Hfinal (s := s) G q) q α (shiftM G q)).card = 2 ^ s :=
  card_L2Shift (Geps_posDef hG (epsFinal_pos hG q)) (by omega : 0 < q)
    (epsFinal_noTies hG q)
    (fun x hx => epsFinal_box_bound hG (by positivity : 0 < 2 * q)
      (by omega : 2 * q ≤ 8 * q) hx) hα

theorem card_U3Plus_final {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {q : ℕ} (hq : 1 ≤ q) :
    ((U3Finset (Hfinal (s := s) G q) (shiftM G q)).filter lexNonneg).card
      = (3 ^ s + 1) / 2 := by
  classical
  have hH : (Hfinal (s := s) G q).PosDef := Geps_posDef hG (epsFinal_pos hG q)
  have hhalf := card_filter_half (U := U3Finset (Hfinal (s := s) G q) (shiftM G q))
    (P := lexNonneg) (zero_mem_U3Finset hH)
    (fun u hu => neg_mem_U3Finset hu)
    lexNonneg_zero
    (fun u _ hu => lexNonneg_neg_iff (x := u) hu)
  rw [hhalf, card_U3_final hG hq]

theorem card_pairLeLex_final {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {q : ℕ} (hq : 1 ≤ q) {α : ZVec s} (hα : ¬ InQcoset q 0 α) :
    (((L2Shift (Hfinal (s := s) G q) q α (shiftM G q)).product
        (U3Finset (Hfinal (s := s) G q) (shiftM G q))).filter
          (fun p => pairLeLex G (D2R s (shiftM G q)) p.1 p.2)).card
      = (6 ^ s + 2 ^ s) / 2 := by
  classical
  have hH : (Hfinal (s := s) G q).PosDef := Geps_posDef hG (epsFinal_pos hG q)
  have hL : (L2Shift (Hfinal (s := s) G q) q α (shiftM G q)).card = 2 ^ s :=
    card_L2Shift_final hG hq hα
  have hU : (U3Finset (Hfinal (s := s) G q) (shiftM G q)).card = 3 ^ s :=
    card_U3_final hG hq
  have h0 : (0 : ZVec s) ∈ U3Finset (Hfinal (s := s) G q) (shiftM G q) :=
    zero_mem_U3Finset hH
  have hneg : ∀ u ∈ U3Finset (Hfinal (s := s) G q) (shiftM G q),
      -u ∈ U3Finset (Hfinal (s := s) G q) (shiftM G q) :=
    fun u hu => neg_mem_U3Finset hu
  have hprod := card_pairLeLex_product (G := G) (D := D2R s (shiftM G q))
    (V := L2Shift (Hfinal (s := s) G q) q α (shiftM G q))
    (U := U3Finset (Hfinal (s := s) G q) (shiftM G q)) h0 hneg
  rw [hprod, hL, hU]
  exact two_pow_mul_half_three_pow_add_one s

/-! ## Integer inner products and lexicographic sign extraction -/

def ipZi {s : ℕ} (H : Matrix (Fin s) (Fin s) ℤ) (x y : ZVec s) : ℤ :=
  ∑ i : Fin s, ∑ j : Fin s, x i * H i j * y j

lemma ipZ_matZtoR_eq_intCast {s : ℕ} (H : Matrix (Fin s) (Fin s) ℤ) (x y : ZVec s) :
    ipZ (matZtoR H) x y = (ipZi H x y : ℝ) := by
  unfold ipZi
  rw [ipZ_def]
  simp only [Int.cast_sum, Int.cast_mul, matZtoR_apply]

lemma ipZ_add_mat {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ) (x y : ZVec s) :
    ipZ (A + B) x y = ipZ A x y + ipZ B x y := by
  simp only [ipZ, ipH, Matrix.add_mulVec, dotProduct_add]

lemma ipZ_smul_mat {s : ℕ} (c : ℝ) (A : Matrix (Fin s) (Fin s) ℝ) (x y : ZVec s) :
    ipZ (c • A) x y = c * ipZ A x y := by
  simp only [ipZ, ipH, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma ipZ_Geps {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) (ε : ℝ) (x y : ZVec s) :
    ipZ (Geps G M ε) x y = ipZ G x y + ε * ipZ (D2R s M) x y := by
  unfold Geps
  rw [ipZ_add_mat, ipZ_smul_mat]

lemma abs_ipZ_le_matAbsSum {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x y : ZVec s)
    (M : ℝ) (hM : 0 ≤ M) (hx : ∀ i : Fin s, |(x i : ℝ)| ≤ M)
    (hy : ∀ i : Fin s, |(y i : ℝ)| ≤ M) :
    |ipZ H x y| ≤ matAbsSum H * M ^ 2 := by
  rw [ipZ_def]
  calc |∑ i : Fin s, ∑ j : Fin s, (x i : ℝ) * H i j * (y j : ℝ)|
      ≤ ∑ i : Fin s, |∑ j : Fin s, (x i : ℝ) * H i j * (y j : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin s, ∑ j : Fin s, |H i j| * M ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc |∑ j : Fin s, (x i : ℝ) * H i j * (y j : ℝ)|
            ≤ ∑ j : Fin s, |(x i : ℝ) * H i j * (y j : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin s, |H i j| * M ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hH : 0 ≤ |H i j| := abs_nonneg _
              calc |(x i : ℝ) * H i j * (y j : ℝ)|
                  = |(x i : ℝ)| * |H i j| * |(y j : ℝ)| := by rw [abs_mul, abs_mul]
                _ ≤ M * |H i j| * M := by
                    have h1 : |(x i : ℝ)| * |H i j| ≤ M * |H i j| :=
                      mul_le_mul_of_nonneg_right (hx i) hH
                    exact mul_le_mul h1 (hy j) (abs_nonneg _) (mul_nonneg hM hH)
                _ = |H i j| * M ^ 2 := by ring
    _ = matAbsSum H * M ^ 2 := by
        unfold matAbsSum
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]

lemma one_le_abs_intCast_of_ne_zero {m : ℤ} (hm : (m : ℝ) ≠ 0) :
    (1 : ℝ) ≤ |(m : ℝ)| := by
  have hmz : m ≠ 0 := by
    intro h
    apply hm
    simp [h]
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hmz
  have hcast : ((|m| : ℤ) : ℝ) = |(m : ℝ)| := by rw [Int.cast_abs]
  rw [← hcast]
  exact_mod_cast h1

lemma ipZ_Geps_lt_iff_int {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    {M : ℕ} {ε : ℝ} {v u : ZVec s}
    (hε0 : 0 < ε) (hv : v ∈ box (s := s) M) (hu : u ∈ box (s := s) M)
    (hεB : ε * (matAbsSum (D2R s M) * ((M : ℝ) ^ 2)) < 1) :
    ipZ (Geps (matZtoR GZ) M ε) v u < 0 ↔
      ipZ (matZtoR GZ) v u < 0 ∨
        (ipZ (matZtoR GZ) v u = 0 ∧ ipZ (D2R s M) v u < 0) := by
  have hvb : ∀ i : Fin s, |(v i : ℝ)| ≤ (M : ℝ) := by
    intro i
    exact_mod_cast (mem_box.mp hv) i
  have hub : ∀ i : Fin s, |(u i : ℝ)| ≤ (M : ℝ) := by
    intro i
    exact_mod_cast (mem_box.mp hu) i
  have hb : |ipZ (D2R s M) v u| ≤ matAbsSum (D2R s M) * ((M : ℝ) ^ 2) :=
    abs_ipZ_le_matAbsSum (D2R s M) v u (M : ℝ) (by positivity) hvb hub
  set B : ℝ := matAbsSum (D2R s M) * ((M : ℝ) ^ 2)
  have hBb : |ipZ (D2R s M) v u| ≤ B := hb
  have hεb_le : ε * |ipZ (D2R s M) v u| ≤ ε * B :=
    mul_le_mul_of_nonneg_left hBb (le_of_lt hε0)
  have hεb_lt1 : ε * |ipZ (D2R s M) v u| < 1 := lt_of_le_of_lt hεb_le hεB
  have hdiff := ipZ_Geps (G := matZtoR GZ) (M := M) (ε := ε) v u
  rw [hdiff]
  set a : ℝ := ipZ (matZtoR GZ) v u
  set b : ℝ := ipZ (D2R s M) v u
  have hεb_lt : |ε * b| < 1 := by
    rw [abs_mul, abs_of_pos hε0]
    exact hεb_lt1
  by_cases ha0 : a = 0
  · rw [ha0]
    have hmul : ε * b < 0 ↔ b < 0 := by
      constructor
      · intro h
        by_contra hb0
        push Not at hb0
        have : 0 ≤ ε * b := mul_nonneg (le_of_lt hε0) hb0
        linarith
      · intro h
        exact mul_neg_of_pos_of_neg hε0 h
    simp [hmul]
  · have ha_eq : a = (ipZi GZ v u : ℝ) := by
      dsimp [a]
      rw [ipZ_matZtoR_eq_intCast]
    have habs_a : (1 : ℝ) ≤ |a| := by
      have hm : (ipZi GZ v u : ℝ) ≠ 0 := by
        intro h0
        apply ha0
        rw [ha_eq]
        exact h0
      rw [ha_eq]
      exact one_le_abs_intCast_of_ne_zero hm
    have hεb_lt_a : |ε * b| < |a| := lt_of_lt_of_le hεb_lt habs_a
    have hneg_case : a < 0 → a + ε * b < 0 := by
      intro h
      have hA : |a| = -a := abs_of_neg h
      have h2 : ε * b ≤ |ε * b| := le_abs_self _
      linarith
    have hpos_case : ¬ (a < 0) → 0 < a + ε * b := by
      intro h
      have hge : 0 ≤ a := le_of_not_gt h
      have hA : |a| = a := abs_of_nonneg hge
      have h2 : -|ε * b| ≤ ε * b := neg_abs_le _
      linarith
    have hreal : a + ε * b < 0 ↔ a < 0 := by
      constructor
      · intro h
        by_contra hge
        have hpos := hpos_case hge
        linarith
      · exact hneg_case
    have hR : (a < 0 ∨ (a = 0 ∧ b < 0)) ↔ a < 0 := by
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact h
        · exact absurd h ha0
      · intro h; exact Or.inl h
    rw [hreal, hR]

lemma ipZ_Geps_eq_zero_iff_int {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    {M : ℕ} {ε : ℝ} {v u : ZVec s}
    (hε0 : 0 < ε) (hv : v ∈ box (s := s) M) (hu : u ∈ box (s := s) M)
    (hεB : ε * (matAbsSum (D2R s M) * ((M : ℝ) ^ 2)) < 1) :
    ipZ (Geps (matZtoR GZ) M ε) v u = 0 ↔
      ipZ (matZtoR GZ) v u = 0 ∧ ipZ (D2R s M) v u = 0 := by
  have hvb : ∀ i : Fin s, |(v i : ℝ)| ≤ (M : ℝ) := by
    intro i
    exact_mod_cast (mem_box.mp hv) i
  have hub : ∀ i : Fin s, |(u i : ℝ)| ≤ (M : ℝ) := by
    intro i
    exact_mod_cast (mem_box.mp hu) i
  have hb : |ipZ (D2R s M) v u| ≤ matAbsSum (D2R s M) * ((M : ℝ) ^ 2) :=
    abs_ipZ_le_matAbsSum (D2R s M) v u (M : ℝ) (by positivity) hvb hub
  set B : ℝ := matAbsSum (D2R s M) * ((M : ℝ) ^ 2)
  have hεb_le : ε * |ipZ (D2R s M) v u| ≤ ε * B :=
    mul_le_mul_of_nonneg_left (show |ipZ (D2R s M) v u| ≤ B from hb) (le_of_lt hε0)
  have hεb_lt1 : ε * |ipZ (D2R s M) v u| < 1 := lt_of_le_of_lt hεb_le hεB
  have hdiff := ipZ_Geps (G := matZtoR GZ) (M := M) (ε := ε) v u
  rw [hdiff]
  set a : ℝ := ipZ (matZtoR GZ) v u
  set b : ℝ := ipZ (D2R s M) v u
  have hεb_lt : |ε * b| < 1 := by
    rw [abs_mul, abs_of_pos hε0]
    exact hεb_lt1
  by_cases ha0 : a = 0
  · rw [ha0]
    have hmul0 : ε * b = 0 ↔ b = 0 := by
      constructor
      · intro h
        exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hε0)
      · intro h; rw [h, mul_zero]
    simp [hmul0]
  · have ha_eq : a = (ipZi GZ v u : ℝ) := by
      dsimp [a]
      rw [ipZ_matZtoR_eq_intCast]
    have habs_a : (1 : ℝ) ≤ |a| := by
      have hm : (ipZi GZ v u : ℝ) ≠ 0 := by
        intro h0
        apply ha0
        rw [ha_eq]
        exact h0
      rw [ha_eq]
      exact one_le_abs_intCast_of_ne_zero hm
    have hεb_lt_a : |ε * b| < |a| := lt_of_lt_of_le hεb_lt habs_a
    have hneg_case : a < 0 → a + ε * b < 0 := by
      intro h
      have hA : |a| = -a := abs_of_neg h
      have h2 : ε * b ≤ |ε * b| := le_abs_self _
      linarith
    have hpos_case : ¬ (a < 0) → 0 < a + ε * b := by
      intro h
      have hge : 0 ≤ a := le_of_not_gt h
      have hA : |a| = a := abs_of_nonneg hge
      have h2 : -|ε * b| ≤ ε * b := neg_abs_le _
      linarith
    have hne : a + ε * b ≠ 0 := by
      intro h0
      rcases lt_or_ge a 0 with h | h
      · have hlt := hneg_case h
        linarith
      · have hpos := hpos_case (not_lt_of_ge h)
        linarith
    simp [hne, ha0]

/-! ## Inclusions at the final scale -/

theorem U4Shift_subset_pairSum_final {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {q : ℕ} (hq : 1 ≤ q) {α : ZVec s} :
    U4Shift (Hfinal G q) q α (shiftM G q) ⊆
      pairSum (L2Shift (Hfinal G q) q α (shiftM G q))
        (U3Finset (Hfinal G q) (shiftM G q)) (2 * q) := by
  intro u hu
  rcases mem_U4Shift.mp hu with ⟨_, huα, humin⟩
  have hH : (Hfinal G q).PosDef := Geps_posDef hG (epsFinal_pos hG q)
  obtain ⟨v1, v2, hv1α, hv1min, hv2min, hueq, _⟩ :=
    U4_subset_L2_add_U3 hH (by omega : 0 < q) huα humin
  have hv1box : v1 ∈ box (s := s) (shiftM G q) :=
    epsFinal_box_bound hG (by positivity : 0 < 2 * q)
      (by omega : 2 * q ≤ 8 * q) hv1min
  have hv2box : v2 ∈ box (s := s) (shiftM G q) :=
    epsFinal_box_bound hG (by norm_num : 0 < 3) (by omega : 3 ≤ 8 * q) hv2min
  have hv1L : v1 ∈ L2Shift (Hfinal G q) q α (shiftM G q) :=
    mem_L2Shift.mpr ⟨hv1box, hv1α, hv1min⟩
  have hv2U : v2 ∈ U3Finset (Hfinal G q) (shiftM G q) :=
    mem_U3Finset.mpr ⟨hv2box, hv2min⟩
  exact Finset.mem_image.mpr
    ⟨(v1, v2), Finset.mem_product.mpr ⟨hv1L, hv2U⟩, hueq.symm⟩

theorem L2Shift_subset_shiftTripleSum_final {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {q : ℕ} (hq : 1 ≤ q) {α r : ZVec s}
    (hrα : InQcoset q α r) (hrmin : IsMinMod (Hfinal G q) q r) :
    L2Shift (Hfinal G q) q α (shiftM G q) ⊆
      shiftTripleSum r (L2Shift (Hfinal G q) q 0 (shiftM G q))
        (U3Finset (Hfinal G q) (shiftM G q)) (2 * q) := by
  intro x hx
  rcases mem_L2Shift.mp hx with ⟨_, hxα, hxmin⟩
  have hH : (Hfinal G q).PosDef := Geps_posDef hG (epsFinal_pos hG q)
  obtain ⟨v, u, hv, hu3, hxeq⟩ :=
    L2_subset_r_add hH (by omega : 0 < q) hrα hrmin hxα hxmin
  have hvR : v ∈ box (s := s) (boxRadius G) := by
    have h1 := isMinMod_mem_box_of_prod_le hG hH
      (m := 2) (q := 1) (by norm_num : 0 < 2) (by norm_num : 2 ≤ 8 * 1) hv
      (epsFinal_prod_le hG q)
    simpa using h1
  have hvL2 : smulZ q v ∈ L2Shift (Hfinal G q) q 0 (shiftM G q) := by
    have hin : InQcoset q 0 (smulZ q v) := ⟨v, by simp⟩
    have hmin : IsMinMod (Hfinal G q) (2 * q) (smulZ q v) :=
      (isMinMod_smulZ_iff (H := Hfinal G q) (m := 2) (q := q) (by omega : 0 < q) v).mpr hv
    have hbox : smulZ q v ∈ box (s := s) (shiftM G q) := by
      simpa [shiftM] using box_smulZ_neg_mem (s := s) (M := boxRadius G) hvR q
    exact mem_L2Shift.mpr ⟨hbox, hin, hmin⟩
  have huU : u ∈ U3Finset (Hfinal G q) (shiftM G q) := by
    have hubox : u ∈ box (s := s) (shiftM G q) :=
      epsFinal_box_bound hG (by norm_num : 0 < 3) (by omega : 3 ≤ 8 * q) hu3
    exact mem_U3Finset.mpr ⟨hubox, hu3⟩
  exact Finset.mem_image.mpr
    ⟨(smulZ q v, u), Finset.mem_product.mpr ⟨hvL2, huU⟩, hxeq.symm⟩

theorem L2Shift_zero_subset_image_final {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {q : ℕ} (hq : 1 ≤ q) :
    L2Shift (Hfinal G q) q 0 (shiftM G q) ⊆
      (U3Finset (Hfinal G q) (shiftM G q)).image (smulZ q) := by
  intro x hx
  rcases mem_L2Shift.mp hx with ⟨_, hx0, hxmin⟩
  have hH : (Hfinal G q).PosDef := Geps_posDef hG (epsFinal_pos hG q)
  obtain ⟨u, hu3, hxu⟩ :=
    L2Zero_subset_U3 hH (by omega : 0 < q) hx0 hxmin
  have hubox : u ∈ box (s := s) (shiftM G q) :=
    epsFinal_box_bound hG (by norm_num : 0 < 3) (by omega : 3 ≤ 8 * q) hu3
  exact Finset.mem_image.mpr ⟨u, mem_U3Finset.mpr ⟨hubox, hu3⟩, hxu.symm⟩

noncomputable def prunedPairSum {s : ℕ} (G D : Matrix (Fin s) (Fin s) ℝ)
    (A B : Finset (ZVec s)) (k : ℕ) : Finset (ZVec s) := by
  classical
  exact ((A.product B).filter (fun p => pairLeLex G D p.1 p.2)).image
    (fun p => p.1 + smulZ k p.2)

/-- `U₄(α)` is covered by the half-pair-pruned bracket pairs `(v₁,v₂)`. -/
theorem U4Shift_subset_pruned_final {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q) {α : ZVec s}
    (hα : ¬ InQcoset q 0 α) :
    U4Shift (Hfinal (matZtoR GZ) q) q α (shiftM (matZtoR GZ) q) ⊆
      prunedPairSum (matZtoR GZ) (D2R s (shiftM (matZtoR GZ) q))
        (L2Shift (Hfinal (matZtoR GZ) q) q α (shiftM (matZtoR GZ) q))
        (U3Finset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)) (2 * q) := by
  classical
  intro u hu
  rcases mem_U4Shift.mp hu with ⟨huBox, huα, humin⟩
  set G : Matrix (Fin s) (Fin s) ℝ := matZtoR GZ
  set M : ℕ := shiftM G q
  set D : Matrix (Fin s) (Fin s) ℝ := D2R s M
  have hG' : G.PosDef := hG
  have hH : (Hfinal G q).PosDef := Geps_posDef hG' (epsFinal_pos hG' q)
  obtain ⟨v1, v2, hv1α, hv1min, hv2min, hueq, hip⟩ :=
    U4_subset_L2_add_U3 hH (by omega : 0 < q) huα humin
  have hv1box : v1 ∈ box (s := s) M :=
    epsFinal_box_bound hG' (by positivity : 0 < 2 * q)
      (by omega : 2 * q ≤ 8 * q) hv1min
  have hv2box : v2 ∈ box (s := s) M :=
    epsFinal_box_bound hG' (by norm_num : 0 < 3) (by omega : 3 ≤ 8 * q) hv2min
  have hv1L : v1 ∈ L2Shift (Hfinal G q) q α M :=
    mem_L2Shift.mpr ⟨hv1box, hv1α, hv1min⟩
  have hv2U : v2 ∈ U3Finset (Hfinal G q) M :=
    mem_U3Finset.mpr ⟨hv2box, hv2min⟩
  have hinn : epsFinal G q * (matAbsSum (D2R s M) * ((M : ℝ) ^ 2)) < 1 :=
    epsFinal_inner_small hG' q
  have hpair : pairLeLex G D v1 v2 := by
    rcases lt_or_eq_of_le hip with hlt | heq
    · have hlt' := (ipZ_Geps_lt_iff_int (GZ := GZ) (M := M) (ε := epsFinal G q)
          (epsFinal_pos hG' q) hv1box hv2box hinn).mp hlt
      rcases hlt' with h | ⟨h0, h1⟩
      · exact Or.inl h
      · exact Or.inr ⟨h0, Or.inl h1⟩
    · have hv2zero : v2 = 0 := by
        let u' : ZVec s := u - smulZ (4 * q) v2
        have hu'eq : u' = v1 - smulZ (2 * q) v2 := by
          dsimp [u']
          rw [hueq]
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, smulZ]
          push_cast
          ring
        have hqeq : qZ (Hfinal G q) u' = qZ (Hfinal G q) u := by
          have hHt : (Hfinal G q)ᵀ = Hfinal G q := transpose_eq_of_posDef hH
          rw [hu'eq, hueq, qZ_sub hHt, qZ_add hHt]
          have hip0 : ipZ (Hfinal G q) v1 v2 = 0 := heq
          simp only [ipZ_smulZ_right, qZ_smulZ, hip0]
          ring
        have hu'min : IsMinMod (Hfinal G q) (4 * q) u' := by
          intro z
          have h1 := humin (z - v2)
          have harg : u + smulZ (4 * q) (z - v2) = u' + smulZ (4 * q) z := by
            dsimp [u']
            ext i
            simp only [Pi.add_apply, Pi.sub_apply, smulZ]
            push_cast
            ring
          rw [harg] at h1
          calc qZ (Hfinal G q) u' = qZ (Hfinal G q) u := hqeq
            _ ≤ qZ (Hfinal G q) (u' + smulZ (4 * q) z) := h1
        have hu'box : u' ∈ box (s := s) M :=
          epsFinal_box_bound hG' (by positivity : 0 < 4 * q)
            (by omega : 4 * q ≤ 8 * q) hu'min
        rcases epsFinal_noTies hG' q u' hu'box u huBox hqeq with hsame | hneg
        · dsimp [u'] at hsame
          have hzero4 : smulZ (4 * q) v2 = 0 := by
            ext i
            have hi := congr_fun hsame i
            simp only [Pi.sub_apply, smulZ, Pi.zero_apply] at hi ⊢
            linarith
          ext i
          have hi := congr_fun hzero4 i
          simp only [smulZ, Pi.zero_apply] at hi
          have hcoef : ((4 * q : ℕ) : ℤ) ≠ 0 := by
            have hq4 : (4 * q : ℕ) ≠ 0 := by omega
            exact_mod_cast hq4
          exact (mul_eq_zero.mp hi).resolve_left hcoef
        · exfalso
          apply hα
          have hu2q : u = smulZ (2 * q) v2 := by
            ext i
            have hi := congr_fun hneg i
            dsimp [u'] at hi
            simp [smulZ] at hi
            have hfac : (2 : ℤ) * (u i - (2 * (q : ℤ)) * v2 i) = 0 := by linarith
            have hzero2 : u i - (2 * (q : ℤ)) * v2 i = 0 :=
              (mul_eq_zero.mp hfac).resolve_left (by norm_num)
            simp only [smulZ]
            push_cast
            linarith
          rcases huα with ⟨y, huy⟩
          refine ⟨smulZ 2 v2 - y, ?_⟩
          have hsub : α = u - smulZ q y := by
            rw [huy]
            ext i
            simp only [Pi.add_apply, Pi.sub_apply, smulZ]
            ring
          rw [hsub, hu2q]
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, smulZ, Pi.zero_apply]
          push_cast
          ring
      rw [hv2zero]
      exact pairLeLex_zero G D v1
  refine Finset.mem_image.mpr ⟨(v1, v2), ?_, hueq.symm⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv1L, hv2U⟩, hpair⟩

/-! ## Explicit Kronecker–Gershgorin bit-length bounds -/

noncomputable def condG {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  matAbsSum G * matAbsSum G⁻¹

lemma invDiagSum_le_matAbsSum_inv {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) :
    invDiagSum G ≤ matAbsSum G⁻¹ := by
  unfold invDiagSum matAbsSum
  calc ∑ i : Fin s, G⁻¹ i i
      = ∑ i : Fin s, |G⁻¹ i i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_of_pos (hG.inv.diag_pos)]
    _ ≤ ∑ i : Fin s, ∑ j : Fin s, |G⁻¹ i j| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (fun j _ => abs_nonneg (G⁻¹ i j)) (Finset.mem_univ i)

lemma prod_le_condG {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef) :
    matAbsSum G * invDiagSum G ≤ condG G := by
  unfold condG
  exact mul_le_mul_of_nonneg_left (invDiagSum_le_matAbsSum_inv hG) (matAbsSum_nonneg G)

lemma boxRadius_le_two_pow {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {L : ℕ} (hκ : condG G ≤ (2 : ℝ) ^ L) :
    boxRadius G ≤ 2 ^ (L + 6) := by
  have hP : matAbsSum G * invDiagSum G ≤ (2 : ℝ) ^ L :=
    le_trans (prod_le_condG hG) hκ
  have hpow : ((2 ^ (L + 6) : ℕ) : ℝ) = (2 : ℝ) ^ (L + 6) := by
    push_cast
    ring
  have h1 : 16 * (matAbsSum G * invDiagSum G + 1) ≤ ((2 ^ (L + 6) : ℕ) : ℝ) := by
    rw [hpow]
    have hP1 : matAbsSum G * invDiagSum G + 1 ≤ (2 : ℝ) ^ L + 1 := by linarith
    have h2 : 16 * (matAbsSum G * invDiagSum G + 1) ≤ 16 * ((2 : ℝ) ^ L + 1) :=
      mul_le_mul_of_nonneg_left hP1 (by norm_num)
    have ha : (1 : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (Nat.one_le_two_pow (n := L))
    have h3 : 16 * ((2 : ℝ) ^ L + 1) ≤ 64 * (2 : ℝ) ^ L := by
      have h48 : (48 : ℝ) ≤ 48 * (2 : ℝ) ^ L := by
        have := mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 48)
        simpa using this
      linarith
    have h4 : 64 * (2 : ℝ) ^ L = (2 : ℝ) ^ (L + 6) := by
      rw [pow_add]
      norm_num
      ring
    linarith
  exact Nat.ceil_le.mpr h1

lemma nat_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := nat_le_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      calc n + 1 ≤ 2 ^ n + 1 := by omega
        _ ≤ 2 ^ n + 2 ^ n := by omega
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

lemma W_le_two_pow {q R Lq LR : ℕ} (hq : q ≤ 2 ^ Lq) (hR : R ≤ 2 ^ LR) :
    W (q * R) ≤ 2 ^ (2 * (Lq + LR) + 3) := by
  have hmul : q * R ≤ 2 ^ (Lq + LR) := by
    calc q * R ≤ 2 ^ Lq * 2 ^ LR := Nat.mul_le_mul hq hR
      _ = 2 ^ (Lq + LR) := (pow_add 2 Lq LR).symm
  have hsq : (q * R) ^ 2 ≤ 2 ^ (2 * (Lq + LR)) := by
    calc (q * R) ^ 2 = (q * R) * (q * R) := by ring
      _ ≤ 2 ^ (Lq + LR) * 2 ^ (Lq + LR) := Nat.mul_le_mul hmul hmul
      _ = 2 ^ ((Lq + LR) + (Lq + LR)) := by rw [← pow_add]
      _ = 2 ^ (2 * (Lq + LR)) := by
          congr 1
          omega
  have hW : W (q * R) = 4 * (q * R) ^ 2 + 1 := rfl
  rw [hW]
  have hE : 2 ^ (2 * (Lq + LR) + 3) = 8 * 2 ^ (2 * (Lq + LR)) := by
    rw [pow_add]
    norm_num
    ring
  rw [hE]
  have hpos : 0 < 2 ^ (2 * (Lq + LR)) := Nat.pow_pos (by norm_num)
  have h1 : 4 * (q * R) ^ 2 ≤ 4 * 2 ^ (2 * (Lq + LR)) :=
    Nat.mul_le_mul_left 4 hsq
  have h4le : 4 ≤ 4 * 2 ^ (2 * (Lq + LR)) :=
    Nat.le_mul_of_pos_right 4 hpos
  have h2 : 1 ≤ 4 * 2 ^ (2 * (Lq + LR)) := by omega
  have h3 := Nat.add_le_add h1 h2
  calc 4 * (q * R) ^ 2 + 1
      ≤ 4 * 2 ^ (2 * (Lq + LR)) + 4 * 2 ^ (2 * (Lq + LR)) := h3
    _ = 8 * 2 ^ (2 * (Lq + LR)) := by ring

lemma D2R_entry_nonneg (s M : ℕ) (i j : Fin s) :
    (0 : ℝ) ≤ D2R s M i j := by
  have hZ : 0 ≤ D2 s M i j := by
    unfold D2
    split_ifs <;> positivity
  have hR : (0 : ℝ) ≤ (D2 s M i j : ℝ) := by exact_mod_cast hZ
  simpa [D2R, matZtoR_apply] using hR

lemma D2R_entry_le {s : ℕ} {M : ℕ} (hs : 0 < s) (i j : Fin s) :
    D2R s M i j ≤ 4 * (s : ℝ) * (W M : ℝ) ^ (Npairs s + 1) := by
  have hW1 : (1 : ℝ) ≤ (W M : ℝ) := by exact_mod_cast W_ge_one M
  have hN : pairIdx i j < Npairs s := pairIdx_lt i j
  have hp : (W M : ℝ) ^ pairIdx i j ≤ (W M : ℝ) ^ Npairs s :=
    pow_le_pow_right₀ hW1 (le_of_lt hN)
  have hNle : (W M : ℝ) ^ Npairs s ≤ (W M : ℝ) ^ (Npairs s + 1) :=
    pow_le_pow_right₀ hW1 (Nat.le_succ _)
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  by_cases hij : i = j
  · subst hij
    have hD : D2R s M i i
        = (Kdiag s M : ℝ) + 2 * (W M : ℝ) ^ pairIdx i i := by
      simp [D2R, D2, matZtoR_apply]
    rw [hD]
    have hK : (Kdiag s M : ℝ)
        = 2 * (s : ℝ) * (W M : ℝ) ^ (Npairs s + 1) := by
      unfold Kdiag
      push_cast
      ring
    rw [hK]
    have h2p : 2 * (W M : ℝ) ^ pairIdx i i ≤ 2 * (W M : ℝ) ^ (Npairs s + 1) :=
      mul_le_mul_of_nonneg_left (le_trans hp hNle) (by norm_num : (0 : ℝ) ≤ 2)
    have hWpow_nonneg : 0 ≤ (W M : ℝ) ^ (Npairs s + 1) := by positivity
    have hs2 : (2 : ℝ) * (s : ℝ) + 2 ≤ 4 * (s : ℝ) := by linarith
    have hsum : 2 * (s : ℝ) * (W M : ℝ) ^ (Npairs s + 1)
          + 2 * (W M : ℝ) ^ (Npairs s + 1)
        ≤ 4 * (s : ℝ) * (W M : ℝ) ^ (Npairs s + 1) := by
      have hle := mul_le_mul_of_nonneg_right hs2 hWpow_nonneg
      calc 2 * (s : ℝ) * (W M : ℝ) ^ (Npairs s + 1)
            + 2 * (W M : ℝ) ^ (Npairs s + 1)
          = ((2 : ℝ) * (s : ℝ) + 2) * (W M : ℝ) ^ (Npairs s + 1) := by ring
        _ ≤ (4 * (s : ℝ)) * (W M : ℝ) ^ (Npairs s + 1) := hle
        _ = 4 * (s : ℝ) * (W M : ℝ) ^ (Npairs s + 1) := by ring
    linarith
  · have hD : D2R s M i j = (W M : ℝ) ^ pairIdx i j := by
      simp [D2R, D2, matZtoR_apply, hij]
    rw [hD]
    have h1 : (W M : ℝ) ^ pairIdx i j ≤ (W M : ℝ) ^ (Npairs s + 1) :=
      le_trans hp hNle
    have h4s : (1 : ℝ) ≤ 4 * (s : ℝ) := by linarith
    have h2 : (W M : ℝ) ^ (Npairs s + 1)
        ≤ 4 * (s : ℝ) * (W M : ℝ) ^ (Npairs s + 1) := by
      have := mul_le_mul_of_nonneg_right h4s (by positivity : 0 ≤ (W M : ℝ) ^ (Npairs s + 1))
      simpa using this
    linarith

lemma D2R_entry_two_pow_bound {s : ℕ} {M BW : ℕ} (hs : 0 < s)
    (hW : W M ≤ 2 ^ BW) (i j : Fin s) :
    D2R s M i j ≤ (2 : ℝ) ^ ((Npairs s + 1) * BW + s + 2) := by
  have hle : D2R s M i j ≤ 4 * (s : ℝ) * (W M : ℝ) ^ (Npairs s + 1) :=
    D2R_entry_le hs i j
  have hW' : (W M : ℝ) ≤ (2 : ℝ) ^ BW := by exact_mod_cast hW
  have hpow : (W M : ℝ) ^ (Npairs s + 1) ≤ ((2 : ℝ) ^ BW) ^ (Npairs s + 1) :=
    pow_le_pow_left₀ (by positivity) hW' _
  have hpow2 : ((2 : ℝ) ^ BW) ^ (Npairs s + 1)
      = (2 : ℝ) ^ ((Npairs s + 1) * BW) := by
    rw [← pow_mul, Nat.mul_comm]
  have h1 : 4 * (s : ℝ) * (W M : ℝ) ^ (Npairs s + 1)
      ≤ 4 * (s : ℝ) * (2 : ℝ) ^ ((Npairs s + 1) * BW) := by
    have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 4 * (s : ℝ))
    rw [hpow2] at this
    exact this
  have hsle : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast nat_le_two_pow s
  have h4s : 4 * (s : ℝ) ≤ 4 * (2 : ℝ) ^ s :=
    mul_le_mul_of_nonneg_left hsle (by norm_num)
  have hpow3 : (4 : ℝ) * (2 : ℝ) ^ s = (2 : ℝ) ^ (s + 2) := by
    rw [pow_add]
    norm_num
    ring
  have h2 : 4 * (s : ℝ) * (2 : ℝ) ^ ((Npairs s + 1) * BW)
      ≤ (2 : ℝ) ^ (s + 2) * (2 : ℝ) ^ ((Npairs s + 1) * BW) := by
    have h4s' : 4 * (s : ℝ) ≤ (2 : ℝ) ^ (s + 2) := by linarith
    exact mul_le_mul_of_nonneg_right h4s' (by positivity)
  have h3 : (2 : ℝ) ^ (s + 2) * (2 : ℝ) ^ ((Npairs s + 1) * BW)
      = (2 : ℝ) ^ ((Npairs s + 1) * BW + s + 2) := by
    rw [← pow_add]
    congr 1
    omega
  linarith

theorem D2_shift_entry_bit_bound {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) (hs : 1 ≤ s) {q Lq Lκ : ℕ}
    (hq : q ≤ 2 ^ Lq) (hκ : condG G ≤ (2 : ℝ) ^ Lκ) :
    boxRadius G ≤ 2 ^ (Lκ + 6) ∧
    W (shiftM G q) ≤ 2 ^ (2 * (Lq + (Lκ + 6)) + 3) ∧
    (∀ i j : Fin s,
      D2R s (shiftM G q) i j
        ≤ (2 : ℝ) ^ ((Npairs s + 1) * (2 * (Lq + (Lκ + 6)) + 3) + s + 2)) := by
  have hR : boxRadius G ≤ 2 ^ (Lκ + 6) := boxRadius_le_two_pow hG hκ
  have hRW : q * boxRadius G ≤ 2 ^ (Lq + (Lκ + 6)) := by
    calc q * boxRadius G ≤ 2 ^ Lq * 2 ^ (Lκ + 6) := Nat.mul_le_mul hq hR
      _ = 2 ^ (Lq + (Lκ + 6)) := (pow_add 2 Lq (Lκ + 6)).symm
  have hW : W (q * boxRadius G) ≤ 2 ^ (2 * (Lq + (Lκ + 6)) + 3) :=
    W_le_two_pow hq hR
  refine ⟨hR, hW, ?_⟩
  intro i j
  exact D2R_entry_two_pow_bound (by omega : 0 < s) hW i j

/-! ## Headline corollaries and flat mod-`3^s` Dijkstra without `hbox` -/

theorem L2Zero_final_subset_U3 {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q) {x : ZVec s}
    (hx0 : InQcoset q 0 x) (hx : IsMinMod (Hfinal (matZtoR GZ) q) (2 * q) x) :
    ∃ u : ZVec s, IsMinMod (Hfinal (matZtoR GZ) q) 3 u ∧ x = smulZ q u :=
  L2Zero_subset_U3 (Geps_posDef hG (epsFinal_pos hG q)) (by omega : 0 < q) hx0 hx

theorem U4_zero_final {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q) {u : ZVec s}
    (hu0 : InQcoset q 0 u) (hu : IsMinMod (Hfinal (matZtoR GZ) q) (4 * q) u) :
    ∃ u1 u2 : ZVec s,
      IsMinMod (Hfinal (matZtoR GZ) q) 3 u1 ∧
      IsMinMod (Hfinal (matZtoR GZ) q) 3 u2 ∧
      u = smulZ q u1 + smulZ (2 * q) u2 :=
  U4_zero_corollary (Geps_posDef hG (epsFinal_pos hG q)) (by omega : 0 < q) hu0 hu

/-- Flat mod-`3^s` Dijkstra for `Hfinal`, with the box hypothesis discharged internally. -/
theorem flat_dijkstra_mod3_closed {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q) :
    ∃ R : U3Rep (Hfinal (matZtoR GZ) q),
      (∀ c, IsMinMod (Hfinal (matZtoR GZ) q) 3 (R.toVec c) ∧ toV (R.toVec c) = c) ∧
      (∀ c u, IsMinMod (Hfinal (matZtoR GZ) q) 3 u → toV u = c → u = R.toVec c) ∧
      (∀ st : DState s,
          Reachable (Hfinal (matZtoR GZ) q)
              (Rfinset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)).toList st →
          st.settled.card ≤ 3 ^ s ∧
          DijkstraInv R
            (Rfinset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)).toList st ∧
          (∃ st' : DState s,
              Reachable (Hfinal (matZtoR GZ) q)
                (Rfinset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)).toList st' ∧
              st'.settled = Finset.univ ∧
              st'.settled.card = 3 ^ s ∧
              ∀ c, st'.tab c = some (R.toVec c))) ∧
      (3 ^ s * (Rfinset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)).card < 2 * 6 ^ s) ∧
      (Fintype.card (V3 s) = 3 ^ s ∧ Fintype.card (Fin s) = s) := by
  exact flat_dijkstra_mod3 (G := matZtoR GZ) (M := shiftM (matZtoR GZ) q)
    (ε := epsFinal (matZtoR GZ) q) hG (epsFinal_pos hG q)
    (epsFinal_lt_eps0 hG q)
    (fun m hm hm8 x hx => epsFinal_box_bound hG hm (by omega : m ≤ 8 * q) hx)

theorem dijkstra_working_table_bound (s : ℕ) :
    Fintype.card (V3 s) = 3 ^ s ∧ Fintype.card (Fin s) = s ∧
      Fintype.card (V3 s) * Fintype.card (Fin s) = s * 3 ^ s := by
  refine ⟨card_V3 s, by simp, ?_⟩
  rw [card_V3 s]
  simp [mul_comm]

end ShiftCVP
end VoronoiHalving6sFullLean4

#print axioms VoronoiHalving6sFullLean4.ShiftCVP.card_U3_final
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.card_U3Plus_final
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.card_L2Shift_final
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.U4Shift_subset_pairSum_final
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.L2Shift_subset_shiftTripleSum_final
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.L2Shift_zero_subset_image_final
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.U4Shift_subset_pruned_final
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.card_pairLeLex_final
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.L2Zero_final_subset_U3
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.U4_zero_final
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.D2_shift_entry_bit_bound
#print axioms VoronoiHalving6sFullLean4.ShiftCVP.flat_dijkstra_mod3_closed
