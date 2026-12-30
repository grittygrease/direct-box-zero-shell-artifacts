import VoronoiHalving6sFullLean4.KroneckerTieBreak
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# `Λ / 4Λ` lexicographic halving: main formalization

This file proves, for any positive-definite Gram matrix `H`:

* `card_U3_eq_three_pow`: `|U₃(H)| = 3^s` (under the box/no-tie hypotheses).
* `halving_inclusion_U4`: every `4`-coset minimum `u` decomposes as
  `u = v₁ + 2 • v₂` with `v₁ ∈ L₂(H)`, `v₂ ∈ U₃(H)` and `⟨v₁, v₂⟩_H ≤ 0`.
* `L2_add_two_U3_subset_U8`: `L₂(H) + 2 U₃(H) ⊆ U₈(H)`.
* `voronoi_gauge_parent_connectivity`: every nonzero `u ∈ U₃(H)` has a strictly
  norm-decreasing parent `u - r ∈ U₃(H)` with `r ∈ L₂(H) \ {0}`.
* `flat_dijkstra_mod3`: flat Dijkstra on `(Fin s → ZMod 3)` with edge set
  `L₂(H) \ {0}`: termination in at most `3^s` settled steps, exactness (every
  coset settles to its unique `U₃(H)` representative), `< 2 · 6^s` relaxations,
  and a table of `3^s` entries of dimension `s`.
-/

namespace VoronoiHalving6sFullLean4

open scoped BigOperators
open Matrix

noncomputable section

/-! ## Elementary quadratic-form facts for a positive-definite form -/

lemma transpose_eq_of_posDef {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef) :
    Hᵀ = H := by
  have h := hH.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma qZ_nonneg {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef) (x : ZVec s) :
    0 ≤ qZ H x := by
  simpa [qZ, qfR] using hH.posSemidef.dotProduct_mulVec_nonneg (castR x)

lemma qZ_eq_zero_iff {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef) (x : ZVec s) :
    qZ H x = 0 ↔ x = 0 := by
  constructor
  · intro hq
    by_contra hx
    have hcast : castR (s := s) x ≠ 0 := by
      intro hc
      apply hx
      funext i
      have hi := congr_fun hc i
      simp [castR] at hi
      exact_mod_cast hi
    have hpos := hH.dotProduct_mulVec_pos hcast
    have hpos' : 0 < qZ H x := by
      simpa [qfR, qZ] using hpos
    linarith
  · intro hx
    rw [hx, qZ_zero]

lemma qZ_pos_of_ne {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef) {x : ZVec s}
    (hx : x ≠ 0) : 0 < qZ H x :=
  lt_of_le_of_ne (qZ_nonneg hH x) (Ne.symm fun h0 => hx ((qZ_eq_zero_iff hH x).mp h0))

lemma ipZ_self {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (x : ZVec s) :
    ipZ H x x = qZ H x := rfl

lemma isMinMod_iff {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hHt : Hᵀ = H)
    {m : ℕ} (hm : 0 < m) (x : ZVec s) :
    IsMinMod H m x ↔ ∀ z : ZVec s, 2 * ipZ H x z + (m : ℝ) * qZ H z ≥ 0 := by
  constructor
  · intro hx z
    have h := hx z
    rw [qZ_add hHt, ipZ_smulZ_right, qZ_smulZ] at h
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · intro h z
    have hz := h z
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [qZ_add hHt, ipZ_smulZ_right, qZ_smulZ]
    nlinarith

lemma IsMinMod.ineq {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hHt : Hᵀ = H)
    {m : ℕ} (hm : 0 < m) {x : ZVec s} (hx : IsMinMod H m x) (z : ZVec s) :
    2 * ipZ H x z + (m : ℝ) * qZ H z ≥ 0 :=
  (isMinMod_iff hHt hm x).mp hx z

/-! ## Finite sublevel boxes and existence of coset minima -/

lemma invDiagSum_nonneg' {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef) :
    0 ≤ invDiagSum H :=
  invDiagSum_nonneg hH

lemma mem_box_sublevel {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {T : ℝ} (hT : 0 ≤ T) {x : ZVec s} (hx : qZ H x ≤ T) :
    x ∈ box (s := s) (Nat.ceil (Real.sqrt (invDiagSum H * T))) := by
  rw [mem_box]
  intro i
  have hcoord : ((x i : ℝ)) ^ 2 ≤ invDiagSum H * T := by
    have h1 := coord_sq_le_invDiagSum hH x i
    exact le_trans h1 (mul_le_mul_of_nonneg_left hx (invDiagSum_nonneg' hH))
  have hB0 : 0 ≤ invDiagSum H * T := mul_nonneg (invDiagSum_nonneg' hH) hT
  have habs : |(x i : ℝ)| ≤ Real.sqrt (invDiagSum H * T) := by
    have hsq : ((x i : ℝ)) ^ 2 ≤ (Real.sqrt (invDiagSum H * T)) ^ 2 := by
      rwa [Real.sq_sqrt hB0]
    have h := sq_le_sq.mp hsq
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using h
  have hle : Real.sqrt (invDiagSum H * T) ≤
      ((Nat.ceil (Real.sqrt (invDiagSum H * T)) : ℕ) : ℝ) := Nat.le_ceil _
  have habs2 : |(x i : ℝ)| ≤
      ((Nat.ceil (Real.sqrt (invDiagSum H * T)) : ℕ) : ℝ) := habs.trans hle
  have h1 : ((|x i| : ℤ) : ℝ) ≤
      ((Nat.ceil (Real.sqrt (invDiagSum H * T)) : ℕ) : ℝ) := by
    simpa [Int.cast_abs] using habs2
  exact_mod_cast h1

lemma exists_minMod_coset {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {m : ℕ} (_hm : 0 < m) (x0 : ZVec s) :
    ∃ x z : ZVec s, IsMinMod H m x ∧ x = x0 + smulZ m z := by
  classical
  let T : ℝ := qZ H x0
  have hT : 0 ≤ T := qZ_nonneg hH x0
  let N : ℕ := Nat.ceil (Real.sqrt (invDiagSum H * T))
  let S : Finset (ZVec s) :=
    (box (s := s) N).filter (fun y => (∃ z : ZVec s, y = x0 + smulZ m z) ∧ qZ H y ≤ T)
  have hx0S : x0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨?_, ⟨⟨0, ?_⟩, le_rfl⟩⟩
    · exact mem_box_sublevel hH hT (x := x0) le_rfl
    · simp
  obtain ⟨x, hxS, hxmin⟩ := Finset.exists_min_image S (fun y => qZ H y) ⟨x0, hx0S⟩
  rcases Finset.mem_filter.mp hxS with ⟨hxbox, hxcoset, hxq⟩
  rcases hxcoset with ⟨z0, hxeq⟩
  refine ⟨x, z0, ?_, hxeq⟩
  intro w
  by_contra hle
  have hlt : qZ H (x + smulZ m w) < qZ H x := lt_of_not_ge hle
  let y : ZVec s := x + smulZ m w
  have hycoset : ∃ z : ZVec s, y = x0 + smulZ m z := by
    refine ⟨z0 + w, ?_⟩
    show x + smulZ m w = x0 + smulZ m (z0 + w)
    rw [hxeq, smulZ_add]
    abel
  have hyq : qZ H y ≤ T := le_trans (le_of_lt hlt) hxq
  have hybox : y ∈ box (s := s) N := mem_box_sublevel hH hT hyq
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hybox, hycoset, hyq⟩
  have hmin := hxmin y hyS
  linarith

/-! ## Mod-2 residue map and no-tie predicates -/

abbrev V2 (s : ℕ) := Fin s → ZMod 2
abbrev V3 (s : ℕ) := Fin s → ZMod 3

def toV2 {s : ℕ} (x : ZVec s) : V2 s := fun i => (x i : ZMod 2)

@[simp] lemma toV2_zero {s : ℕ} : toV2 (0 : ZVec s) = 0 := by
  ext i; simp [toV2]

@[simp] lemma toV2_add {s : ℕ} (x y : ZVec s) : toV2 (x + y) = toV2 x + toV2 y := by
  ext i; simp [toV2]

@[simp] lemma toV2_sub {s : ℕ} (x y : ZVec s) : toV2 (x - y) = toV2 x - toV2 y := by
  ext i; simp [toV2]

@[simp] lemma toV2_neg {s : ℕ} (x : ZVec s) : toV2 (-x) = -toV2 x := by
  ext i; simp [toV2]

@[simp] lemma toV2_smulZ {s : ℕ} (m : ℕ) (x : ZVec s) :
    toV2 (smulZ m x) = (m : ZMod 2) • toV2 x := by
  ext i
  simp [toV2, smulZ]

@[simp]
lemma toV2_smulZ_two {s : ℕ} (x : ZVec s) : toV2 (smulZ 2 x) = 0 := by
  ext i
  simp only [toV2, smulZ, Pi.zero_apply]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨1, by norm_num⟩
  change (((2 : ℤ) * x i : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul, h2, zero_mul]

lemma toV2_eq_iff_modEq {s : ℕ} (x y : ZVec s) :
    toV2 x = toV2 y ↔ ∀ i : Fin s, x i ≡ y i [ZMOD 2] := by
  constructor
  · intro h i
    have hi := congr_fun h i
    simpa [toV2] using (ZMod.intCast_eq_intCast_iff (x i) (y i) 2).mp hi
  · intro h
    ext i
    exact (ZMod.intCast_eq_intCast_iff (x i) (y i) 2).mpr (h i)

lemma exists_eq_add_smulZ_two_of_toV2_eq {s : ℕ} {x y : ZVec s}
    (h : toV2 x = toV2 y) : ∃ z : ZVec s, y = x + smulZ 2 z := by
  have hmod := (toV2_eq_iff_modEq x y).mp h
  have hk' : ∀ i : Fin s, ∃ z : ℤ, y i - x i = (2 : ℤ) * z := by
    intro i
    exact Int.modEq_iff_dvd.mp (hmod i)
  choose z hz using hk'
  refine ⟨z, ?_⟩
  ext i
  have hi := hz i
  simp only [Pi.add_apply, smulZ]
  change y i = x i + (2 : ℤ) * z i
  linarith

/-- No non-antipodal equal-`qZ` pairs on the box. -/
def NoTiesOnBox {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) : Prop :=
  ∀ x ∈ box (s := s) M, ∀ y ∈ box (s := s) M, qZ H x = qZ H y → x = y ∨ x = -y

/-- `U₃(H)` restricted to the box: `3`-coset minima in `[-M, M]^s`. -/
noncomputable def U3Finset {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) :
    Finset (ZVec s) := by
  classical
  exact (box (s := s) M).filter (fun x => IsMinMod H 3 x)

/-- Nonzero `2`-coset minima (relevant vectors) in the box. -/
noncomputable def Rfinset {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (M : ℕ) :
    Finset (ZVec s) := by
  classical
  exact (box (s := s) M).filter (fun r => r ≠ 0 ∧ IsMinMod H 2 r)

@[simp] lemma mem_U3Finset {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {M : ℕ} {x : ZVec s} :
    x ∈ U3Finset H M ↔ x ∈ box (s := s) M ∧ IsMinMod H 3 x := by
  classical
  unfold U3Finset
  simp

@[simp] lemma mem_Rfinset {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {M : ℕ} {r : ZVec s} :
    r ∈ Rfinset H M ↔ r ∈ box (s := s) M ∧ r ≠ 0 ∧ IsMinMod H 2 r := by
  classical
  unfold Rfinset
  simp

lemma Rfinset_neg_mem {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {M : ℕ} {r : ZVec s}
    (hr : r ∈ Rfinset H M) : -r ∈ Rfinset H M := by
  rcases mem_Rfinset.mp hr with ⟨hrbox, hrne, hrmin⟩
  exact mem_Rfinset.mpr ⟨box_neg_mem hrbox, neg_ne_zero.mpr hrne, IsMinMod.neg hrmin⟩

/-! ## `U₃` representatives and cardinality `3^s` -/

lemma isMinMod3_eq_of_toV_eq {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {M : ℕ}
    (hbox3 : ∀ x : ZVec s, IsMinMod H 3 x → x ∈ box (s := s) M)
    (hnotie : NoTiesOnBox H M) {x y : ZVec s}
    (hx : IsMinMod H 3 x) (hy : IsMinMod H 3 y) (hxy : toV x = toV y) : x = y := by
  obtain ⟨z, hz⟩ := exists_eq_add_smulZ_three_of_toV_eq hxy
  have hqx : qZ H x ≤ qZ H y := by
    have h := hx z
    rwa [← hz] at h
  have hqy : qZ H y ≤ qZ H x := by
    have h := hy (-z)
    have harg : y + smulZ 3 (-z) = x := by
      rw [hz]
      ext i
      simp [smulZ]
    rw [harg] at h
    exact h
  have hq : qZ H x = qZ H y := le_antisymm hqx hqy
  rcases hnotie x (hbox3 x hx) y (hbox3 y hy) hq with h | h
  · exact h
  · have hneg : toV x = -toV x := by
      calc toV x = toV (-y) := by rw [h]
        _ = -toV y := by rw [toV_neg]
        _ = -toV x := by rw [← hxy]
    have hc0 : toV x = 0 := by
      funext i
      have hi : toV x i = -toV x i := by simpa using congr_fun hneg i
      have hsum : toV x i + toV x i = 0 := by
        have h1 := congrArg (fun z => z + toV x i) hi
        rw [neg_add_cancel] at h1
        exact h1
      have h2 : (2 : ZMod 3) * toV x i = 0 := by
        have h2eq : (2 : ZMod 3) * toV x i = toV x i + toV x i := by ring
        rw [h2eq, hsum]
      have hne : (2 : ZMod 3) ≠ 0 := by
        intro hh
        have hdvd : (3 : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 3).mp hh
        omega
      rcases mul_eq_zero.mp h2 with h2' | h2'
      · exact absurd h2' hne
      · exact h2'
    obtain ⟨w, hw⟩ := exists_eq_add_smulZ_three_of_toV_eq (x := (0 : ZVec s)) (y := x)
      (by simpa using hc0.symm)
    have hxq0 : qZ H x ≤ 0 := by
      have h := hx (-w)
      have harg : x + smulZ 3 (-w) = 0 := by
        rw [hw]
        ext i
        simp [smulZ]
      rw [harg, qZ_zero] at h
      exact h
    have hx0 : x = 0 := (qZ_eq_zero_iff hH x).mp (le_antisymm hxq0 (qZ_nonneg hH x))
    have hy0 : y = 0 := by
      have h1 : -y = 0 := by rw [← h, hx0]
      exact neg_eq_zero.mp h1
    rw [hx0, hy0]

lemma exists_u3_rep {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    (c : V3 s) :
    ∃ u : ZVec s, IsMinMod H 3 u ∧ toV u = c := by
  classical
  let x0 : ZVec s := fun i => (((c i).val : ℕ) : ℤ)
  have hx0 : toV x0 = c := by
    funext i
    simp only [toV, x0, Int.cast_natCast]
    exact ZMod.natCast_zmod_val (c i)
  obtain ⟨u, z, hu, hueq⟩ := exists_minMod_coset hH (by norm_num : 0 < 3) x0
  refine ⟨u, hu, ?_⟩
  rw [hueq, toV_add, toV_smulZ_three, add_zero, hx0]

theorem card_U3_eq_three_pow {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {M : ℕ}
    (hbox3 : ∀ x : ZVec s, IsMinMod H 3 x → x ∈ box (s := s) M)
    (hnotie : NoTiesOnBox H M) :
    (U3Finset H M).card = 3 ^ s := by
  classical
  have himg : (U3Finset H M).image toV = (Finset.univ : Finset (V3 s)) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    obtain ⟨u, hu, hto⟩ := exists_u3_rep (H := H) hH c
    exact ⟨u, mem_U3Finset.mpr ⟨hbox3 u hu, hu⟩, hto⟩
  have hinj : Set.InjOn toV (U3Finset H M : Set (ZVec s)) := by
    intro x hx y hy hxy
    rcases mem_U3Finset.mp hx with ⟨hxM, hxmin⟩
    rcases mem_U3Finset.mp hy with ⟨hyM, hymin⟩
    exact isMinMod3_eq_of_toV_eq hH hbox3 hnotie hxmin hymin hxy
  have hcard := Finset.card_image_of_injOn hinj
  rw [himg] at hcard
  have hV3 : (Finset.univ : Finset (V3 s)).card = 3 ^ s := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
    simp
  rw [hV3] at hcard
  exact hcard.symm

/-! ## Halving inclusion `U₄ ⊆ L₂ + 2 U₃` with `⟨v₁, v₂⟩ ≤ 0` -/

theorem halving_inclusion_U4 {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {u : ZVec s} (hu : IsMinMod H 4 u) :
    ∃ v1 v2 : ZVec s, IsMinMod H 2 v1 ∧ IsMinMod H 3 v2 ∧
      u = v1 + smulZ 2 v2 ∧ ipZ H v1 v2 ≤ 0 := by
  classical
  have hHt : Hᵀ = H := transpose_eq_of_posDef hH
  obtain ⟨v1, z, hv1, hv1eq⟩ := exists_minMod_coset hH (by norm_num : 0 < 2) u
  let v2 : ZVec s := -z
  have hueq : u = v1 + smulZ 2 v2 := by
    rw [hv1eq]
    ext i
    simp [v2, smulZ]
  have h4 := (isMinMod_iff hHt (by norm_num : 0 < 4) u).mp hu
  have h2 := (isMinMod_iff hHt (by norm_num : 0 < 2) v1).mp hv1
  have hv2U3 : IsMinMod H 3 v2 := by
    rw [isMinMod_iff hHt (by norm_num : 0 < 3)]
    intro w
    change 2 * ipZ H v2 w + 3 * qZ H w ≥ 0
    have h4w := h4 w
    have h2w := h2 (-w)
    rw [ipZ_neg_right, qZ_neg] at h2w
    norm_num at h2w
    have hv1_le : ipZ H v1 w ≤ qZ H w := by linarith
    have h4w' : 2 * (ipZ H v1 w + 2 * ipZ H v2 w) + 4 * qZ H w ≥ 0 := by
      have h := h4w
      rw [hueq, ipZ_add_left, ipZ_smulZ_left] at h
      norm_num at h ⊢
      linarith
    linarith
  have hip_le : ipZ H v1 v2 ≤ 0 := by
    have h4neg := h4 (-v2)
    have hexp : ipZ H u (-v2) = -ipZ H v1 v2 - 2 * qZ H v2 := by
      rw [hueq, ipZ_add_left, ipZ_smulZ_left]
      simp only [ipZ_neg_right, ipZ_self]
      norm_num
      ring
    rw [hexp] at h4neg
    simp only [v2, qZ_neg, neg_neg] at h4neg
    norm_num at h4neg
    linarith
  exact ⟨v1, v2, hv1, hv2U3, hueq, hip_le⟩

/-! ## `L₂ + 2 U₃ ⊆ U₈` -/

theorem L2_add_two_U3_subset_U8 {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hHt : Hᵀ = H) {v1 v2 : ZVec s}
    (hv1 : IsMinMod H 2 v1) (hv2 : IsMinMod H 3 v2) :
    IsMinMod H 8 (v1 + smulZ 2 v2) := by
  rw [isMinMod_iff hHt (by norm_num : 0 < 8)]
  intro z
  change 2 * ipZ H (v1 + smulZ 2 v2) z + 8 * qZ H z ≥ 0
  have h1 := (isMinMod_iff hHt (by norm_num : 0 < 2) v1).mp hv1 z
  have h2 := (isMinMod_iff hHt (by norm_num : 0 < 3) v2).mp hv2 z
  norm_num at h1 h2
  have h1' : ipZ H v1 z + qZ H z ≥ 0 := by linarith
  rw [ipZ_add_left, ipZ_smulZ_left]
  norm_num
  linarith

/-! ## No ties for `G_ε` and relevant-vector counting -/

lemma geps_noTiesOnBox {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} {M : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < eps0 G M) : NoTiesOnBox (Geps G M ε) M := by
  intro x hx y hy hEq
  exact Geps_no_ties_box hε0 hε hx hy hEq

lemma Rfinset_nonempty {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {M : ℕ} (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M) (hs : 0 < s) :
    (Rfinset H M).Nonempty := by
  classical
  let i0 : Fin s := ⟨0, hs⟩
  let e : ZVec s := Pi.single i0 (1 : ℤ)
  have he_ne : e ≠ 0 := by
    intro h
    have h0 := congr_fun h i0
    simp only [e, Pi.single_eq_same, Pi.zero_apply] at h0
    norm_num at h0
  obtain ⟨r, z, hrmin, hreq⟩ := exists_minMod_coset hH (by norm_num : 0 < 2) e
  have hr_ne : r ≠ 0 := by
    intro h0
    have heq2 : e = r - smulZ 2 z := by
      rw [hreq]
      ext i
      simp [smulZ]
    have hto : toV2 e = 0 := by
      rw [heq2, h0, zero_sub, toV2_neg, toV2_smulZ_two, neg_zero]
    have hi := congr_fun hto i0
    simp only [toV2, e, Pi.single_eq_same, Pi.zero_apply] at hi
    have hdvd : (2 : ℕ) ∣ 1 := (ZMod.natCast_eq_zero_iff 1 2).mp hi
    omega
  exact ⟨r, mem_Rfinset.mpr ⟨hbox2 r hrmin, hr_ne, hrmin⟩⟩

lemma toV2_ne_zero_of_mem_Rfinset {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {M : ℕ} {r : ZVec s} (hr : r ∈ Rfinset H M) : toV2 r ≠ 0 := by
  intro hzero
  rcases mem_Rfinset.mp hr with ⟨hbox, hrne, hrmin⟩
  obtain ⟨z, hz⟩ := exists_eq_add_smulZ_two_of_toV2_eq (s := s) (x := (0 : ZVec s)) (y := r)
    (by simpa using hzero.symm)
  have hq := hrmin (-z)
  have harg : r + smulZ 2 (-z) = 0 := by
    rw [hz]
    ext i
    simp [smulZ]
  rw [harg, qZ_zero] at hq
  have hr0 : qZ H r = 0 := le_antisymm hq (qZ_nonneg hH r)
  exact hrne ((qZ_eq_zero_iff hH r).mp hr0)

lemma isMinMod2_eq_or_neg_of_toV2_eq {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    {M : ℕ} (hnotie : NoTiesOnBox H M) {x y : ZVec s}
    (hx : IsMinMod H 2 x) (hy : IsMinMod H 2 y)
    (hxy : toV2 x = toV2 y)
    (hxM : x ∈ box (s := s) M) (hyM : y ∈ box (s := s) M) :
    x = y ∨ x = -y := by
  obtain ⟨z, hz⟩ := exists_eq_add_smulZ_two_of_toV2_eq hxy
  have hqx : qZ H x ≤ qZ H y := by
    have h := hx z
    rwa [← hz] at h
  have hqy : qZ H y ≤ qZ H x := by
    have h := hy (-z)
    have harg : y + smulZ 2 (-z) = x := by
      rw [hz]
      ext i
      simp [smulZ]
    rw [harg] at h
    exact h
  exact hnotie x hxM y hyM (le_antisymm hqx hqy)

theorem card_Rfinset_le {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {M : ℕ} (hnotie : NoTiesOnBox H M) :
    (Rfinset H M).card ≤ 2 * (2 ^ s - 1) := by
  classical
  let f : ZVec s → V2 s := toV2
  let T : Finset (V2 s) := (Finset.univ : Finset (V2 s)).erase 0
  have hmap : Set.MapsTo f ↑(Rfinset H M) ↑T := by
    intro r hr
    simp only [Finset.mem_coe, T, Finset.mem_erase, Finset.mem_univ, and_true]
    exact toV2_ne_zero_of_mem_Rfinset hH hr
  have hfib : ∀ c ∈ Finset.image f (Rfinset H M),
      ((Rfinset H M).filter (fun r => f r = c)).card ≤ 2 := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨r0, hr0R, hr0c⟩
    have hsub : (Rfinset H M).filter (fun r => f r = c) ⊆ ({r0, -r0} : Finset (ZVec s)) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrR, hrc⟩
      rcases mem_Rfinset.mp hr0R with ⟨hr0box, hr0ne, hr0min⟩
      rcases mem_Rfinset.mp hrR with ⟨hrbox, hrne, hrmin⟩
      have hxy : toV2 r = toV2 r0 := by
        change f r = f r0
        rw [hrc, ← hr0c]
      rcases isMinMod2_eq_or_neg_of_toV2_eq hnotie hrmin hr0min hxy hrbox hr0box with h | h
      · simp [h]
      · simp [h]
    have hcard2 : ({r0, -r0} : Finset (ZVec s)).card ≤ 2 := by
      calc ({r0, -r0} : Finset (ZVec s)).card
          ≤ ({-r0} : Finset (ZVec s)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    exact Finset.card_le_card hsub |>.trans hcard2
  have h1 := Finset.card_le_mul_card_image (Rfinset H M) 2 hfib
  have himgT : Finset.image f (Rfinset H M) ⊆ T := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨r, hrR, rfl⟩
    exact hmap hrR
  have hcardT : T.card = 2 ^ s - 1 := by
    have hT : T = (Finset.univ : Finset (V2 s)).erase 0 := rfl
    rw [hT, Finset.card_erase_of_mem (Finset.mem_univ _)]
    have hV2 : (Finset.univ : Finset (V2 s)).card = 2 ^ s := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
      simp
    rw [hV2]
  have himg_le : (Finset.image f (Rfinset H M)).card ≤ 2 ^ s - 1 := by
    rw [← hcardT]
    exact Finset.card_le_card himgT
  calc (Rfinset H M).card ≤ 2 * (Finset.image f (Rfinset H M)).card := h1
    _ ≤ 2 * (2 ^ s - 1) := Nat.mul_le_mul_left 2 himg_le

theorem relaxation_bound {s : ℕ} {cardR : ℕ} (hR : cardR ≤ 2 * (2 ^ s - 1)) :
    3 ^ s * cardR < 2 * 6 ^ s := by
  have hlt : 2 ^ s - 1 < 2 ^ s := Nat.sub_lt (by positivity) (by norm_num)
  calc 3 ^ s * cardR ≤ 3 ^ s * (2 * (2 ^ s - 1)) := Nat.mul_le_mul_left _ hR
    _ < 3 ^ s * (2 * 2 ^ s) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlt (by norm_num))
          (by positivity)
    _ = 2 * 6 ^ s := by
        calc 3 ^ s * (2 * 2 ^ s) = 2 * (3 ^ s * 2 ^ s) := by ring
          _ = 2 * (3 * 2) ^ s := by rw [← mul_pow]
          _ = 2 * 6 ^ s := by norm_num

/-! ## Voronoi gauge over the finite relevant set and facet reduction -/

/-- Voronoi Minkowski gauge over a finite nonempty set of relevant vectors. -/
def gaugeR {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (R : Finset (ZVec s))
    (hR : R.Nonempty) (x : ZVec s) : ℝ :=
  R.sup' hR (fun r => 2 * ipZ H x r / qZ H r)

lemma le_gaugeR {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {R : Finset (ZVec s)}
    {hR : R.Nonempty} {x : ZVec s} {r : ZVec s} (hr : r ∈ R) :
    2 * ipZ H x r / qZ H r ≤ gaugeR H R hR x := by
  unfold gaugeR
  exact Finset.le_sup' (s := R) (f := fun r => 2 * ipZ H x r / qZ H r) hr

lemma facet_le_gaugeR_single {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {R : Finset (ZVec s)}
    {hR : R.Nonempty} {x r : ZVec s} (hr : r ∈ R) (hqr : 0 < qZ H r) :
    2 * ipZ H x r ≤ gaugeR H R hR x * qZ H r := by
  have h := le_gaugeR (H := H) (R := R) (hR := hR) (x := x) hr
  have := (div_le_iff₀ hqr).mp h
  linarith

lemma exists_gaugeR_eq {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {R : Finset (ZVec s)}
    {hR : R.Nonempty} (x : ZVec s) :
    ∃ r ∈ R, 2 * ipZ H x r / qZ H r = gaugeR H R hR x := by
  obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_sup' hR (fun r => 2 * ipZ H x r / qZ H r)
  exact ⟨r, hr, heq.symm⟩

lemma gaugeR_le_iff {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {R : Finset (ZVec s)}
    {hR : R.Nonempty} {x : ZVec s} {A : ℝ} :
    gaugeR H R hR x ≤ A ↔ ∀ r ∈ R, 2 * ipZ H x r / qZ H r ≤ A := by
  unfold gaugeR
  exact Finset.sup'_le_iff hR (fun r => 2 * ipZ H x r / qZ H r)

lemma gaugeR_nonneg {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {R : Finset (ZVec s)}
    {hR : R.Nonempty} (hsym : ∀ r ∈ R, -r ∈ R) (x : ZVec s) :
    0 ≤ gaugeR H R hR x := by
  have hRne : R.Nonempty := hR
  obtain ⟨r, hr⟩ := hRne
  have h1 := le_gaugeR (H := H) (R := R) (hR := hR) (x := x) hr
  have h2 := le_gaugeR (H := H) (R := R) (hR := hR) (x := x) (hsym r hr)
  have hneg : 2 * ipZ H x (-r) / qZ H (-r) = -(2 * ipZ H x r / qZ H r) := by
    rw [ipZ_neg_right, qZ_neg]
    ring
  rw [hneg] at h2
  linarith

/-- **Voronoi facet reduction**: for a nonzero lattice vector `w`, its normalized
facet functional is dominated by the gauge over the finite relevant set. -/
theorem facet_le_gaugeR {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {M : ℕ} (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M)
    (hRne : (Rfinset H M).Nonempty) (x : ZVec s) :
    ∀ w : ZVec s, w ≠ 0 →
      2 * ipZ H x w ≤ gaugeR H (Rfinset H M) hRne x * qZ H w := by
  classical
  have hHt : Hᵀ = H := transpose_eq_of_posDef hH
  let R : Finset (ZVec s) := Rfinset H M
  let A : ℝ := gaugeR H R hRne x
  have hA_nonneg : 0 ≤ A :=
    gaugeR_nonneg (H := H) (R := R) (hR := hRne) (fun r hr => Rfinset_neg_mem hr) x
  have hqpos : ∀ r ∈ R, 0 < qZ H r := by
    intro r hr
    exact qZ_pos_of_ne hH (mem_Rfinset.mp hr).2.1
  intro w0 hw0
  let T : ℝ := qZ H w0
  have hT : 0 ≤ T := qZ_nonneg hH w0
  let N : ℕ := Nat.ceil (Real.sqrt (invDiagSum H * T))
  let S : Finset (ZVec s) := box (s := s) N
  have hSclos : ∀ v : ZVec s, qZ H v ≤ T → v ∈ S := fun v hv => mem_box_sublevel hH hT hv
  have hmain : ∀ n : ℕ, ∀ v : ZVec s, v ∈ S → v ≠ 0 → qZ H v ≤ T →
      (S.filter (fun u => qZ H u < qZ H v)).card ≤ n →
      2 * ipZ H x v ≤ A * qZ H v := by
    intro n
    induction n with
    | zero =>
        intro v hvS hvne hvT hcard
        have hrel : IsMinMod H 2 v := by
          by_contra hnot
          unfold IsMinMod at hnot
          push Not at hnot
          obtain ⟨z, hz⟩ := hnot
          have hzlt : qZ H (v + smulZ 2 z) < qZ H v := hz
          let a : ZVec s := v + z
          let b : ZVec s := -z
          have hz_ne : z ≠ 0 := by
            intro hzz
            rw [hzz] at hzlt
            simp only [smulZ_zero, add_zero] at hzlt
            exact lt_irrefl _ hzlt
          have hqv_a : qZ H a < qZ H v := by
            have hsum : qZ H a + qZ H b = (qZ H v + qZ H (v + smulZ 2 z)) / 2 := by
              simp only [a, b, qZ_add hHt, qZ_neg, ipZ_smulZ_right, qZ_smulZ]
              ring
            have hb0 : 0 ≤ qZ H b := qZ_nonneg hH b
            linarith
          have haS : a ∈ S := hSclos a (le_trans (le_of_lt hqv_a) hvT)
          have hamem : a ∈ S.filter (fun u => qZ H u < qZ H v) := by
            simp only [Finset.mem_filter]
            exact ⟨haS, hqv_a⟩
          have hpos_card : 0 < (S.filter (fun u => qZ H u < qZ H v)).card :=
            Finset.card_pos.mpr ⟨a, hamem⟩
          omega
        have hvR : v ∈ R := mem_Rfinset.mpr ⟨hbox2 v hrel, hvne, hrel⟩
        have hle := le_gaugeR (H := H) (R := R) (hR := hRne) (x := x) hvR
        have hq := hqpos v hvR
        have h := (div_le_iff₀ hq).mp hle
        simpa [A] using h
    | succ n ih =>
        intro v hvS hvne hvT hcard
        by_cases hrel : IsMinMod H 2 v
        · have hvR : v ∈ R := mem_Rfinset.mpr ⟨hbox2 v hrel, hvne, hrel⟩
          have hle := le_gaugeR (H := H) (R := R) (hR := hRne) (x := x) hvR
          have hq := hqpos v hvR
          have h := (div_le_iff₀ hq).mp hle
          simpa [A] using h
        · unfold IsMinMod at hrel
          push Not at hrel
          obtain ⟨z, hz⟩ := hrel
          have hzlt : qZ H (v + smulZ 2 z) < qZ H v := hz
          let a : ZVec s := v + z
          let b : ZVec s := -z
          have hab : a + b = v := by
            simp only [a, b]
            ext i
            simp
          have hz_ne : z ≠ 0 := by
            intro hzz
            rw [hzz] at hzlt
            simp at hzlt
          have hsum : qZ H a + qZ H b = (qZ H v + qZ H (v + smulZ 2 z)) / 2 := by
            simp only [a, b, qZ_add hHt, qZ_neg, ipZ_smulZ_right, qZ_smulZ]
            ring
          have hqm : qZ H a + qZ H b < qZ H v := by linarith
          have hqa_nonneg : 0 ≤ qZ H a := qZ_nonneg hH a
          have hqb_nonneg : 0 ≤ qZ H b := qZ_nonneg hH b
          have hqav : qZ H a < qZ H v := by linarith
          have hqbv : qZ H b < qZ H v := by linarith
          have haS : a ∈ S := hSclos a (le_trans (le_of_lt hqav) hvT)
          have hbS : b ∈ S := hSclos b (le_trans (le_of_lt hqbv) hvT)
          have ha_ne : a ≠ 0 := by
            intro ha0
            have hv_eq : v = -z := by
              have := hab
              rw [ha0] at this
              simp only [zero_add, b] at this
              exact this.symm
            have hv2 : v + smulZ 2 z = -v := by
              rw [hv_eq]
              ext i
              simp [smulZ]
              ring
            rw [hv2, qZ_neg] at hzlt
            exact lt_irrefl _ hzlt
          have hb_ne : b ≠ 0 := by
            intro hb0
            exact hz_ne (by
              have := b
              simp only [b] at hb0
              exact neg_eq_zero.mp hb0)
          have hsub : S.filter (fun u => qZ H u < qZ H a) ⊂
              S.filter (fun u => qZ H u < qZ H v) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huS, huv⟩
              exact Finset.mem_filter.mpr ⟨huS, lt_trans huv hqav⟩
            · intro heq
              have hamem : a ∈ S.filter (fun u => qZ H u < qZ H v) :=
                Finset.mem_filter.mpr ⟨haS, hqav⟩
              rw [← heq] at hamem
              rcases Finset.mem_filter.mp hamem with ⟨_, hlt⟩
              exact lt_irrefl _ hlt
          have hcard_a : (S.filter (fun u => qZ H u < qZ H a)).card ≤ n := by
            have hltcard := Finset.card_lt_card hsub
            omega
          have hsubb : S.filter (fun u => qZ H u < qZ H b) ⊂
              S.filter (fun u => qZ H u < qZ H v) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huS, huv⟩
              exact Finset.mem_filter.mpr ⟨huS, lt_trans huv hqbv⟩
            · intro heq
              have hbmem : b ∈ S.filter (fun u => qZ H u < qZ H v) :=
                Finset.mem_filter.mpr ⟨hbS, hqbv⟩
              rw [← heq] at hbmem
              rcases Finset.mem_filter.mp hbmem with ⟨_, hlt⟩
              exact lt_irrefl _ hlt
          have hcard_b : (S.filter (fun u => qZ H u < qZ H b)).card ≤ n := by
            have hltcard := Finset.card_lt_card hsubb
            omega
          have iha := ih a haS ha_ne (le_trans (le_of_lt hqav) hvT) hcard_a
          have ihb := ih b hbS hb_ne (le_trans (le_of_lt hqbv) hvT) hcard_b
          have hip : ipZ H x v = ipZ H x a + ipZ H x b := by
            rw [← hab, ipZ_add_right]
          have hqab_le : qZ H a + qZ H b ≤ qZ H v := le_of_lt hqm
          have hmul := mul_le_mul_of_nonneg_left hqab_le hA_nonneg
          calc 2 * ipZ H x v = 2 * ipZ H x a + 2 * ipZ H x b := by rw [hip]; ring
            _ ≤ A * qZ H a + A * qZ H b := add_le_add iha ihb
            _ = A * (qZ H a + qZ H b) := by ring
            _ ≤ A * qZ H v := hmul
  have hw0S : w0 ∈ S := hSclos w0 le_rfl
  have hres := hmain (S.filter (fun u => qZ H u < qZ H w0)).card w0 hw0S hw0 le_rfl le_rfl
  simpa [A, T] using hres

/-! ## Monotone Voronoi-gauge parent connectivity -/

lemma gaugeR_step_le {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {M : ℕ} (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M)
    (hRne : (Rfinset H M).Nonempty) {x rstar : ZVec s}
    (hrstar : rstar ∈ Rfinset H M)
    (hxr : 2 * ipZ H x rstar = gaugeR H (Rfinset H M) hRne x * qZ H rstar)
    (hA1 : 1 ≤ gaugeR H (Rfinset H M) hRne x) :
    gaugeR H (Rfinset H M) hRne (x - rstar) ≤ gaugeR H (Rfinset H M) hRne x := by
  classical
  have hHt : Hᵀ = H := transpose_eq_of_posDef hH
  set R := Rfinset H M
  set A := gaugeR H R hRne x
  have hqpos : ∀ r ∈ R, 0 < qZ H r := fun r hr => qZ_pos_of_ne hH (mem_Rfinset.mp hr).2.1
  have hfac : ∀ w : ZVec s, w ≠ 0 → 2 * ipZ H x w ≤ A * qZ H w :=
    facet_le_gaugeR hH hbox2 hRne x
  have hxle : ∀ r ∈ R, 2 * ipZ H x r ≤ A * qZ H r := by
    intro r hr
    have h := le_gaugeR (H := H) (R := R) (hR := hRne) (x := x) hr
    exact (div_le_iff₀ (hqpos r hr)).mp h
  rw [gaugeR_le_iff]
  intro s' hs'
  have hqs := hqpos s' hs'
  rw [div_le_iff₀ hqs]
  by_cases hnonneg : 0 ≤ ipZ H rstar s'
  · have hx_s := hxle s' hs'
    have hsubexp : ipZ H (x - rstar) s' = ipZ H x s' - ipZ H rstar s' :=
      ipZ_sub_left H x rstar s'
    rw [hsubexp]
    linarith
  · push Not at hnonneg
    by_cases heq : s' = -rstar
    · subst heq
      rw [ipZ_sub_left, ipZ_neg_right, ipZ_neg_right, qZ_neg, ipZ_self]
      have hAq : A * qZ H rstar = 2 * ipZ H x rstar := hxr.symm
      have hq := hqpos rstar hrstar
      nlinarith [hAq, hA1, hq]
    · have hw_ne : rstar + s' ≠ 0 := by
        intro hw
        have hw' : s' + rstar = 0 := by
          rw [add_comm]
          exact hw
        exact heq (eq_neg_of_add_eq_zero_left hw')
      have hw := hfac (rstar + s') hw_ne
      rw [ipZ_add_right, qZ_add hHt] at hw
      have hxr' : 2 * ipZ H x rstar = A * qZ H rstar := hxr
      have hstep : 2 * ipZ H x s' ≤ 2 * A * ipZ H rstar s' + A * qZ H s' := by
        nlinarith
      have hsubexp : 2 * ipZ H (x - rstar) s' = 2 * ipZ H x s' - 2 * ipZ H rstar s' := by
        rw [ipZ_sub_left]
        ring
      rw [hsubexp]
      have hneg : (2 * A - 2) * ipZ H rstar s' ≤ 0 := by
        have hcoef : 0 ≤ 2 * A - 2 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hcoef (le_of_lt hnonneg)
      nlinarith

theorem voronoi_gauge_parent_connectivity {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {M : ℕ}
    (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M)
    {u : ZVec s} (hu : IsMinMod H 3 u) (hu0 : u ≠ 0) :
    ∃ r : ZVec s, IsMinMod H 2 r ∧ r ≠ 0 ∧
      IsMinMod H 3 (u - r) ∧ qZ H (u - r) < qZ H u := by
  classical
  have hHt : Hᵀ = H := transpose_eq_of_posDef hH
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · exfalso
      apply hu0
      funext i
      exact Fin.elim0 i
    · exact h
  have hRne : (Rfinset H M).Nonempty := Rfinset_nonempty hH hbox2 hs
  set R := Rfinset H M
  set A := gaugeR H R hRne u
  have hqpos : ∀ r ∈ R, 0 < qZ H r := fun r hr => qZ_pos_of_ne hH (mem_Rfinset.mp hr).2.1
  have hfac : ∀ w : ZVec s, w ≠ 0 → 2 * ipZ H u w ≤ A * qZ H w :=
    facet_le_gaugeR hH hbox2 hRne u
  have hqu := qZ_pos_of_ne hH hu0
  have hA2 : 2 ≤ A := by
    have h := hfac u hu0
    rw [ipZ_self] at h
    nlinarith [h, hqu]
  have hA3 : A ≤ 3 := by
    rw [gaugeR_le_iff]
    intro r hr
    have h3 := (isMinMod_iff hHt (by norm_num : 0 < 3) u).mp hu (-r)
    rw [ipZ_neg_right, qZ_neg] at h3
    norm_num at h3
    have hq := hqpos r hr
    rw [div_le_iff₀ hq]
    linarith
  obtain ⟨rstar, hrstar_mem, hrstar_eq⟩ := exists_gaugeR_eq (H := H) (R := R) (hR := hRne) u
  have hqstar := hqpos rstar hrstar_mem
  have hxr : 2 * ipZ H u rstar = A * qZ H rstar := by
    have := (div_eq_iff (ne_of_gt hqstar)).mp hrstar_eq
    simpa [A] using this
  have hgauge_le : gaugeR H R hRne (u - rstar) ≤ A :=
    gaugeR_step_le hH hbox2 hRne hrstar_mem hxr (by linarith)
  have hmem3 : IsMinMod H 3 (u - rstar) := by
    rw [isMinMod_iff hHt (by norm_num : 0 < 3)]
    intro z
    change 2 * ipZ H (u - rstar) z + 3 * qZ H z ≥ 0
    by_cases hz : z = 0
    · subst hz
      simp
    · have hzq := qZ_nonneg hH z
      have h1 := facet_le_gaugeR hH hbox2 hRne (u - rstar) z hz
      have h1n := facet_le_gaugeR hH hbox2 hRne (u - rstar) (-z) (neg_ne_zero.mpr hz)
      have h2 := hgauge_le
      have h3 := hA3
      have h1' : 2 * ipZ H (u - rstar) z ≤ 3 * qZ H z := by
        calc 2 * ipZ H (u - rstar) z
            ≤ gaugeR H R hRne (u - rstar) * qZ H z := h1
          _ ≤ A * qZ H z := mul_le_mul_of_nonneg_right h2 hzq
          _ ≤ 3 * qZ H z := mul_le_mul_of_nonneg_right h3 hzq
      have h1n' : 2 * ipZ H (u - rstar) (-z) ≤ 3 * qZ H (-z) := by
        have hzqn := qZ_nonneg hH (-z)
        calc 2 * ipZ H (u - rstar) (-z)
            ≤ gaugeR H R hRne (u - rstar) * qZ H (-z) := h1n
          _ ≤ A * qZ H (-z) := mul_le_mul_of_nonneg_right h2 hzqn
          _ ≤ 3 * qZ H (-z) := mul_le_mul_of_nonneg_right h3 hzqn
      rw [ipZ_neg_right, qZ_neg] at h1n'
      linarith
  have hdec : qZ H (u - rstar) < qZ H u := by
    rw [qZ_sub hHt]
    have hAq := hxr
    have hq := hqstar
    nlinarith [hA2]
  refine ⟨rstar, (mem_Rfinset.mp hrstar_mem).2.2, (mem_Rfinset.mp hrstar_mem).2.1, hmem3, hdec⟩

/-! ## Flat mod-3 Dijkstra -/

/-- Snapshot of the flat Dijkstra algorithm: settled cosets and current table. -/
structure DState (s : ℕ) where
  settled : Finset (V3 s)
  tab : V3 s → Option (ZVec s)

/-- Initial table: the zero coset has candidate `0`, all others none. -/
def initDState (s : ℕ) : DState s :=
  { settled := ∅
    tab := fun c => if c = 0 then some (0 : ZVec s) else none }

/-- Relax one edge: update the target coset `c'` with candidate `x'` if better. -/
def relaxOne {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (c' : V3 s) (x' : ZVec s)
    (tab : V3 s → Option (ZVec s)) : V3 s → Option (ZVec s) :=
  fun c =>
    if c = c' then
      match tab c with
      | none => some x'
      | some old => if qZ H x' < qZ H old then some x' else some old
    else tab c

/-- Relax a list of edges from settled coset `c` with exact representative `x`. -/
def relaxSeq {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (c : V3 s) (x : ZVec s) :
    List (ZVec s) → (V3 s → Option (ZVec s)) → (V3 s → Option (ZVec s))
  | [], tab => tab
  | r :: rs, tab => relaxSeq H c x rs (relaxOne H (c + toV r) (x + r) tab)

lemma relaxOne_mono {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {c' : V3 s} {x' : ZVec s}
    {tab : V3 s → Option (ZVec s)} {d : V3 s} {y : ZVec s}
    (hy : tab d = some y) :
    ∃ y', relaxOne H c' x' tab d = some y' ∧ qZ H y' ≤ qZ H y := by
  unfold relaxOne
  by_cases h : d = c'
  · rw [ite_eq_left h, hy]
    dsimp only
    split_ifs with hlt
    · exact ⟨x', rfl, le_of_lt hlt⟩
    · exact ⟨y, rfl, le_rfl⟩
  · rw [ite_eq_right h]
    exact ⟨y, hy, le_rfl⟩

lemma relaxSeq_mono {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {c : V3 s} {x : ZVec s}
    (L : List (ZVec s)) {tab : V3 s → Option (ZVec s)} {d : V3 s} {y : ZVec s}
    (hy : tab d = some y) :
    ∃ y', relaxSeq H c x L tab d = some y' ∧ qZ H y' ≤ qZ H y := by
  induction L generalizing tab d y with
  | nil => exact ⟨y, hy, le_rfl⟩
  | cons r rs ih =>
      obtain ⟨y1, hy1, hle1⟩ := relaxOne_mono (H := H) (c' := c + toV r) (x' := x + r) hy
      obtain ⟨y2, hy2, hle2⟩ := ih (tab := relaxOne H (c + toV r) (x + r) tab) hy1
      exact ⟨y2, hy2, le_trans hle2 hle1⟩

lemma relaxOne_coset {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {c' : V3 s} {x' : ZVec s}
    {tab : V3 s → Option (ZVec s)}
    (hx' : toV x' = c')
    (htab : ∀ d y, tab d = some y → toV y = d) :
    ∀ d y, relaxOne H c' x' tab d = some y → toV y = d := by
  intro d y hy
  unfold relaxOne at hy
  by_cases h : d = c'
  · rw [ite_eq_left h] at hy
    cases htd : tab d with
    | none =>
        rw [htd] at hy
        dsimp only at hy
        simp only [Option.some.injEq] at hy
        subst hy
        rw [h]
        exact hx'
    | some old =>
        rw [htd] at hy
        dsimp only at hy
        split_ifs at hy with hlt
        · simp only [Option.some.injEq] at hy
          subst hy
          rw [h]
          exact hx'
        · simp only [Option.some.injEq] at hy
          subst hy
          exact htab d old htd
  · rw [ite_eq_right h] at hy
    exact htab d y hy

lemma relaxSeq_coset {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {c : V3 s} {x : ZVec s} :
    ∀ (L : List (ZVec s)) (tab : V3 s → Option (ZVec s)),
      (∀ d y, tab d = some y → toV y = d) → toV x = c →
      ∀ d y, relaxSeq H c x L tab d = some y → toV y = d := by
  intro L
  induction L with
  | nil =>
      intro tab htab hx d y hy
      exact htab d y hy
  | cons r rs ih =>
      intro tab htab hx d y hy
      have hxr : toV (x + r) = c + toV r := by rw [toV_add, hx]
      have htab1 := relaxOne_coset (H := H) (c' := c + toV r) (x' := x + r) hxr htab
      exact ih (relaxOne H (c + toV r) (x + r) tab) htab1 hx d y hy

lemma relaxOne_lower {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {rep : V3 s → ZVec s}
    {c' : V3 s} {x' : ZVec s} {tab : V3 s → Option (ZVec s)}
    (hmin : qZ H (rep c') ≤ qZ H x')
    (htab : ∀ d y, tab d = some y → qZ H (rep d) ≤ qZ H y) :
    ∀ d y, relaxOne H c' x' tab d = some y → qZ H (rep d) ≤ qZ H y := by
  intro d y hy
  unfold relaxOne at hy
  by_cases h : d = c'
  · rw [ite_eq_left h] at hy
    cases htd : tab d with
    | none =>
        rw [htd] at hy
        dsimp only at hy
        simp only [Option.some.injEq] at hy
        subst hy
        rw [h]
        exact hmin
    | some old =>
        rw [htd] at hy
        dsimp only at hy
        split_ifs at hy with hlt
        · simp only [Option.some.injEq] at hy
          subst hy
          rw [h]
          exact hmin
        · simp only [Option.some.injEq] at hy
          subst hy
          exact htab d old htd
  · rw [ite_eq_right h] at hy
    exact htab d y hy

lemma relaxSeq_lower {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {rep : V3 s → ZVec s}
    {c : V3 s} {x : ZVec s} :
    ∀ (L : List (ZVec s)) (tab : V3 s → Option (ZVec s)),
      (∀ d z, toV z = d → qZ H (rep d) ≤ qZ H z) →
      (∀ d y, tab d = some y → qZ H (rep d) ≤ qZ H y) → toV x = c →
      ∀ d y, relaxSeq H c x L tab d = some y → qZ H (rep d) ≤ qZ H y := by
  intro L
  induction L with
  | nil =>
      intro tab hrep htab hx d y hy
      exact htab d y hy
  | cons r rs ih =>
      intro tab hrep htab hx d y hy
      have hxr : toV (x + r) = c + toV r := by rw [toV_add, hx]
      have hminr : qZ H (rep (c + toV r)) ≤ qZ H (x + r) := hrep _ _ hxr
      have htab1 := relaxOne_lower (rep := rep) (c' := c + toV r) (x' := x + r)
        hminr htab
      exact ih (relaxOne H (c + toV r) (x + r) tab) hrep htab1 hx d y hy

lemma relaxOne_target_le {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {c' : V3 s} {x' : ZVec s}
    {tab : V3 s → Option (ZVec s)} :
    ∃ y, relaxOne H c' x' tab c' = some y ∧ qZ H y ≤ qZ H x' := by
  unfold relaxOne
  rw [ite_eq_left (rfl : c' = c')]
  cases htd : tab c' with
  | none =>
      dsimp only
      exact ⟨x', rfl, le_rfl⟩
  | some old =>
      dsimp only
      split_ifs with hlt
      · exact ⟨x', rfl, le_rfl⟩
      · exact ⟨old, rfl, le_of_not_gt hlt⟩

lemma relaxSeq_mem_le {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} {c : V3 s} {x : ZVec s} :
    ∀ (L : List (ZVec s)) (tab : V3 s → Option (ZVec s)) (r : ZVec s),
      toV x = c → (∀ d y, tab d = some y → toV y = d) → r ∈ L →
      ∃ y, relaxSeq H c x L tab (c + toV r) = some y ∧ qZ H y ≤ qZ H (x + r) := by
  intro L
  induction L with
  | nil =>
      intro tab r hx hcoset hr
      cases hr
  | cons r0 rs ih =>
      intro tab r hx hcoset hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · obtain ⟨y1, hy1, hle1⟩ :=
          relaxOne_target_le (H := H) (c' := c + toV r) (x' := x + r) (tab := tab)
        obtain ⟨y2, hy2, hle2⟩ :=
          relaxSeq_mono (H := H) (c := c) (x := x) rs
            (tab := relaxOne H (c + toV r) (x + r) tab) hy1
        exact ⟨y2, by simpa [relaxSeq] using hy2, le_trans hle2 hle1⟩
      · have hx0 : toV (x + r0) = c + toV r0 := by rw [toV_add, hx]
        have htab1 := relaxOne_coset (H := H) (c' := c + toV r0) (x' := x + r0) hx0 hcoset
        obtain ⟨y, hy, hle⟩ :=
          ih (relaxOne H (c + toV r0) (x + r0) tab) r hx htab1 hmem
        exact ⟨y, by simpa [relaxSeq] using hy, hle⟩

/-- One Dijkstra step: settle a labeled unsettled coset of minimal current label and
relax all edges of `L` from it. -/
def DStep {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (L : List (ZVec s))
    (st st' : DState s) : Prop :=
  ∃ c x, c ∉ st.settled ∧ st.tab c = some x ∧
    (∀ c' ∉ st.settled, ∀ y, st.tab c' = some y → qZ H x ≤ qZ H y) ∧
    st'.settled = insert c st.settled ∧
    st'.tab = relaxSeq H c x L st.tab

/-- Reachability from the initial snapshot by Dijkstra steps. -/
inductive Reachable {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) (L : List (ZVec s)) :
    DState s → Prop
  | init : Reachable H L (initDState s)
  | step {st st' : DState s} : Reachable H L st → DStep H L st st' → Reachable H L st'

lemma card_V3 (s : ℕ) : Fintype.card (V3 s) = 3 ^ s := by
  rw [Fintype.card_fun, ZMod.card]
  simp

lemma card_V2 (s : ℕ) : Fintype.card (V2 s) = 2 ^ s := by
  rw [Fintype.card_fun, ZMod.card]
  simp

/-- A chosen system of unique `U₃` representatives, one per mod-3 coset. -/
structure U3Rep {s : ℕ} (H : Matrix (Fin s) (Fin s) ℝ) where
  toVec : V3 s → ZVec s
  coset : ∀ c, toV (toVec c) = c
  isMinMod : ∀ c, IsMinMod H 3 (toVec c)
  unique : ∀ c u, IsMinMod H 3 u → toV u = c → u = toVec c
  zero : toVec 0 = 0

namespace U3Rep

variable {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (R : U3Rep H)

lemma min (c : V3 s) (z : ZVec s) (hz : toV z = c) : qZ H (R.toVec c) ≤ qZ H z := by
  have hto : toV (R.toVec c) = toV z := by rw [R.coset, hz]
  obtain ⟨w, hw⟩ := exists_eq_add_smulZ_three_of_toV_eq hto
  have h := R.isMinMod c w
  rwa [← hw] at h

lemma eq_of_q_eq {y : ZVec s} {c : V3 s} (hyc : toV y = c)
    (hq : qZ H y = qZ H (R.toVec c)) : y = R.toVec c := by
  have hy_min : IsMinMod H 3 y := by
    intro z
    have hz : toV (y + smulZ 3 z) = c := by
      rw [toV_add, toV_smulZ_three, add_zero, hyc]
    have h := R.min c (y + smulZ 3 z) hz
    rw [hq]
    exact h
  exact R.unique c y hy_min hyc

end U3Rep

lemma exists_u3Rep {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (hH : H.PosDef)
    {M : ℕ} (hbox3 : ∀ x : ZVec s, IsMinMod H 3 x → x ∈ box (s := s) M)
    (hnotie : NoTiesOnBox H M) : Nonempty (U3Rep H) := by
  classical
  have hex : ∀ c : V3 s, ∃ u : ZVec s, IsMinMod H 3 u ∧ toV u = c ∧
      ∀ v : ZVec s, IsMinMod H 3 v → toV v = c → v = u := by
    intro c
    obtain ⟨u, hu, hto⟩ := exists_u3_rep (H := H) hH c
    refine ⟨u, hu, hto, ?_⟩
    intro v hv hvc
    exact isMinMod3_eq_of_toV_eq hH hbox3 hnotie hv hu (by rw [hvc, hto])
  let toVec : V3 s → ZVec s := fun c => Classical.choose (hex c)
  have hmin : ∀ c, IsMinMod H 3 (toVec c) := fun c =>
    (Classical.choose_spec (hex c)).1
  have hto : ∀ c, toV (toVec c) = c := fun c =>
    (Classical.choose_spec (hex c)).2.1
  have huniq : ∀ (c : V3 s) (u : ZVec s), IsMinMod H 3 u → toV u = c → u = toVec c :=
    fun c u hu huc => (Classical.choose_spec (hex c)).2.2 u hu huc
  have hzero : toVec 0 = 0 := by
    have h0min : IsMinMod H 3 (0 : ZVec s) := by
      intro z
      rw [zero_add, qZ_zero, qZ_smulZ]
      have hz := qZ_nonneg hH z
      nlinarith
    have hz := huniq 0 0 h0min (by simp)
    exact hz.symm
  exact ⟨{ toVec := toVec, coset := hto, isMinMod := hmin, unique := huniq, zero := hzero }⟩

/-- Invariant of a flat-Dijkstra snapshot. -/
def DijkstraInv {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (R : U3Rep H) (L : List (ZVec s))
    (st : DState s) : Prop :=
  (∀ c ∈ st.settled, st.tab c = some (R.toVec c)) ∧
  (∀ c x, st.tab c = some x → toV x = c ∧ qZ H (R.toVec c) ≤ qZ H x) ∧
  (st.tab 0 = some 0) ∧
  (∀ p ∈ st.settled, ∀ r ∈ L, ∀ c : V3 s,
    R.toVec c = R.toVec p + r → c ∈ st.settled ∨ st.tab c = some (R.toVec c))

lemma relaxSeq_exact_of_lower {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (R : U3Rep H)
    {c : V3 s} {x : ZVec s} (L : List (ZVec s)) {tab : V3 s → Option (ZVec s)}
    (hcoset : ∀ d y, tab d = some y → toV y = d)
    (hlower : ∀ d y, tab d = some y → qZ H (R.toVec d) ≤ qZ H y)
    (hx : toV x = c) {d : V3 s} (hd : tab d = some (R.toVec d)) :
    relaxSeq H c x L tab d = some (R.toVec d) := by
  obtain ⟨y, hy, hle⟩ := relaxSeq_mono (H := H) (c := c) (x := x) L hd
  have hto : toV y = d :=
    relaxSeq_coset (H := H) (c := c) (x := x) L tab hcoset hx d y hy
  have hge : qZ H (R.toVec d) ≤ qZ H y :=
    relaxSeq_lower (H := H) (rep := R.toVec) (c := c) (x := x) L tab (R.min) hlower hx d y hy
  have hq : qZ H y = qZ H (R.toVec d) := le_antisymm hle hge
  have hyeq : y = R.toVec d := R.eq_of_q_eq hto hq
  rw [hyeq] at hy
  exact hy

lemma exists_min_unsettled_labeled {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {M : ℕ}
    (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M)
    (R : U3Rep H) (L : List (ZVec s))
    (hLmem : ∀ r ∈ Rfinset H M, r ∈ L) {st : DState s}
    (hP3 : st.tab 0 = some 0)
    (hP4 : ∀ p ∈ st.settled, ∀ r ∈ L, ∀ c : V3 s,
      R.toVec c = R.toVec p + r → c ∈ st.settled ∨ st.tab c = some (R.toVec c))
    (hne : ∃ c : V3 s, c ∉ st.settled) :
    ∃ cstar : V3 s, cstar ∉ st.settled ∧ st.tab cstar = some (R.toVec cstar) ∧
      ∀ d ∉ st.settled, qZ H (R.toVec cstar) ≤ qZ H (R.toVec d) := by
  classical
  let U : Finset (V3 s) := (Finset.univ : Finset (V3 s)).filter (fun d => d ∉ st.settled)
  have hUne : U.Nonempty := by
    rcases hne with ⟨c, hc⟩
    exact ⟨c, by simp [U, hc]⟩
  obtain ⟨cstar, hcstarU, hcstarmin⟩ :=
    Finset.exists_min_image U (fun d => qZ H (R.toVec d)) hUne
  have hcstar_notin : cstar ∉ st.settled := by simpa [U] using hcstarU
  have hminrep : ∀ d ∉ st.settled, qZ H (R.toVec cstar) ≤ qZ H (R.toVec d) := by
    intro d hd
    exact hcstarmin d (by simp [U, hd])
  refine ⟨cstar, hcstar_notin, ?_, hminrep⟩
  by_cases hc0 : cstar = 0
  · subst hc0
    rw [R.zero]
    exact hP3
  · have hne0 : R.toVec cstar ≠ 0 := by
      intro h0
      apply hc0
      have h := R.coset cstar
      rw [h0] at h
      have h' : (0 : V3 s) = cstar := by simpa using h
      exact h'.symm
    obtain ⟨r, hrmin, hrne, hrepminus, hdec⟩ :=
      voronoi_gauge_parent_connectivity hH hbox2 (R.isMinMod cstar) hne0
    let pvec : ZVec s := R.toVec cstar - r
    let pc : V3 s := toV pvec
    have hpc_eq : R.toVec pc = pvec := (R.unique pc pvec hrepminus rfl).symm
    have hpc_notin : pc ∈ st.settled := by
      by_contra hnot
      have hle := hminrep pc hnot
      have hle' : qZ H (R.toVec cstar) ≤ qZ H pvec := by
        rw [← hpc_eq]
        exact hle
      linarith
    have hrR : r ∈ Rfinset H M := mem_Rfinset.mpr ⟨hbox2 r hrmin, hrne, hrmin⟩
    have hrL : r ∈ L := hLmem r hrR
    have hrepc : R.toVec cstar = R.toVec pc + r := by
      rw [hpc_eq]
      simp only [pvec]
      abel
    rcases hP4 pc hpc_notin r hrL cstar hrepc with hmem | htab
    · exact absurd hmem hcstar_notin
    · exact htab

lemma DStep_exact_of_inv {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {M : ℕ}
    (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M)
    (R : U3Rep H) (L : List (ZVec s))
    (hLmem : ∀ r ∈ Rfinset H M, r ∈ L) {st : DState s}
    (hinv : DijkstraInv R L st) {c : V3 s} {x : ZVec s}
    (hc : c ∉ st.settled) (htab : st.tab c = some x)
    (hmin : ∀ c' ∉ st.settled, ∀ y, st.tab c' = some y → qZ H x ≤ qZ H y) :
    x = R.toVec c := by
  rcases hinv with ⟨_, hP2, hP3, hP4⟩
  obtain ⟨cstar, hcs_not, htabstar, hminrep⟩ :=
    exists_min_unsettled_labeled hH hbox2 R L hLmem hP3 hP4 ⟨c, hc⟩
  have hx_le : qZ H x ≤ qZ H (R.toVec cstar) := hmin cstar hcs_not _ htabstar
  have hstar_le : qZ H (R.toVec cstar) ≤ qZ H (R.toVec c) := hminrep c hc
  have hc_le : qZ H (R.toVec c) ≤ qZ H x := (hP2 c x htab).2
  have hqx : qZ H x = qZ H (R.toVec c) := le_antisymm (le_trans hx_le hstar_le) hc_le
  exact R.eq_of_q_eq (hP2 c x htab).1 hqx

lemma dijkstra_inv_init {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ} (R : U3Rep H)
    (L : List (ZVec s)) : DijkstraInv R L (initDState s) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    simp [initDState] at hc
  · intro c x hx
    unfold initDState at hx
    by_cases hc : c = 0
    · subst hc
      simp only [↓reduceIte, Option.some.injEq] at hx
      subst hx
      refine ⟨?_, ?_⟩
      · simp
      · rw [R.zero]
    · simp [hc] at hx
  · simp [initDState]
  · intro p hp
    simp [initDState] at hp

lemma dijkstra_step_preserves {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {M : ℕ}
    (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M)
    (R : U3Rep H) (L : List (ZVec s))
    (hLmem : ∀ r ∈ Rfinset H M, r ∈ L) {st st' : DState s}
    (hinv : DijkstraInv R L st) (hstep : DStep H L st st') :
    DijkstraInv R L st' := by
  classical
  rcases hinv with ⟨hP1, hP2, hP3, hP4⟩
  obtain ⟨c0, x0, hc0, htab0, hmin0, hsettled', htab'⟩ := hstep
  have hx0eq : x0 = R.toVec c0 :=
    DStep_exact_of_inv hH hbox2 R L hLmem ⟨hP1, hP2, hP3, hP4⟩ hc0 htab0 hmin0
  have hx0coset : toV x0 = c0 := by rw [hx0eq]; exact R.coset c0
  have htab0' : st.tab c0 = some (R.toVec c0) := by rw [← hx0eq]; exact htab0
  have hcoset := fun d y hy => (hP2 d y hy).1
  have hlower := fun d y hy => (hP2 d y hy).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [hsettled'] at hc
    rcases Finset.mem_insert.mp hc with rfl | hcS
    · have hres := relaxSeq_exact_of_lower (H := H) R L hcoset hlower hx0coset htab0'
      simpa [htab'] using hres
    · have hres := relaxSeq_exact_of_lower (H := H) R L hcoset hlower hx0coset (hP1 c hcS)
      simpa [htab'] using hres
  · intro c x hx
    have hy : relaxSeq H c0 x0 L st.tab c = some x := by simpa [htab'] using hx
    refine ⟨?_, ?_⟩
    · exact relaxSeq_coset (H := H) (c := c0) (x := x0) L st.tab hcoset hx0coset c x hy
    · exact relaxSeq_lower (H := H) (rep := R.toVec) (c := c0) (x := x0) L st.tab
        (R.min) hlower hx0coset c x hy
  · have h0 : st.tab 0 = some (R.toVec 0) := by rw [R.zero]; exact hP3
    have hres := relaxSeq_exact_of_lower (H := H) R L hcoset hlower hx0coset h0
    simpa [htab', R.zero] using hres
  · intro p hp r hr c hrepc
    rw [hsettled'] at hp
    rcases Finset.mem_insert.mp hp with hp_eq | hpS
    · rw [hp_eq] at hrepc
      have hc_eq : c = c0 + toV r := by
        have h := congrArg toV hrepc
        rw [R.coset c, toV_add, R.coset c0] at h
        exact h
      obtain ⟨y, hy, hle⟩ :=
        relaxSeq_mem_le (H := H) (c := c0) (x := x0) L st.tab r hx0coset hcoset hr
      rw [← hc_eq] at hy
      have hto_y : toV y = c :=
        relaxSeq_coset (H := H) (c := c0) (x := x0) L st.tab hcoset hx0coset c y hy
      have hlow_y : qZ H (R.toVec c) ≤ qZ H y :=
        relaxSeq_lower (H := H) (rep := R.toVec) (c := c0) (x := x0) L st.tab
          (R.min) hlower hx0coset c y hy
      have hle' : qZ H y ≤ qZ H (R.toVec c0 + r) := by
        simpa [hx0eq] using hle
      have hq_le : qZ H y ≤ qZ H (R.toVec c) := by rwa [← hrepc] at hle'
      have hqeq : qZ H y = qZ H (R.toVec c) := le_antisymm hq_le hlow_y
      have hyeq : y = R.toVec c := R.eq_of_q_eq hto_y hqeq
      rw [hyeq] at hy
      exact Or.inr (by simpa [htab'] using hy)
    · rcases hP4 p hpS r hr c hrepc with hcS | htabc
      · refine Or.inl ?_
        rw [hsettled']
        exact Finset.mem_insert_of_mem hcS
      · have hres := relaxSeq_exact_of_lower (H := H) R L hcoset hlower hx0coset htabc
        exact Or.inr (by simpa [htab'] using hres)

lemma reachable_invariant {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {M : ℕ}
    (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M)
    (R : U3Rep H) (L : List (ZVec s))
    (hLmem : ∀ r ∈ Rfinset H M, r ∈ L) {st : DState s}
    (hreach : Reachable H L st) : DijkstraInv R L st := by
  induction hreach with
  | init => exact dijkstra_inv_init R L
  | step _ hstep ih => exact dijkstra_step_preserves hH hbox2 R L hLmem ih hstep

lemma dijkstra_step_exists {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {M : ℕ}
    (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M)
    (R : U3Rep H) (L : List (ZVec s))
    (hLmem : ∀ r ∈ Rfinset H M, r ∈ L) {st : DState s}
    (hinv : DijkstraInv R L st) (hne : ∃ c : V3 s, c ∉ st.settled) :
    ∃ st' : DState s, DStep H L st st' := by
  classical
  rcases hinv with ⟨_, hP2, hP3, hP4⟩
  obtain ⟨cstar, hcs_not, htabstar, hminrep⟩ :=
    exists_min_unsettled_labeled hH hbox2 R L hLmem hP3 hP4 hne
  let st' : DState s :=
    { settled := insert cstar st.settled
      tab := relaxSeq H cstar (R.toVec cstar) L st.tab }
  refine ⟨st', cstar, R.toVec cstar, hcs_not, htabstar, ?_, rfl, rfl⟩
  intro c' hc' y hy
  have h1 : qZ H (R.toVec cstar) ≤ qZ H (R.toVec c') := hminrep c' hc'
  have h2 : qZ H (R.toVec c') ≤ qZ H y := (hP2 c' y hy).2
  linarith

lemma reachable_complete {s : ℕ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hH : H.PosDef) {M : ℕ}
    (hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M)
    (R : U3Rep H) (L : List (ZVec s))
    (hLmem : ∀ r ∈ Rfinset H M, r ∈ L) {st : DState s}
    (hreach : Reachable H L st) :
    ∃ st' : DState s, Reachable H L st' ∧ st'.settled = Finset.univ := by
  classical
  have hcardV : (Finset.univ : Finset (V3 s)).card = 3 ^ s := by
    rw [Finset.card_univ, card_V3]
  have hmain : ∀ n : ℕ, ∀ st : DState s, Reachable H L st →
      st.settled.card + n = 3 ^ s →
      ∃ st' : DState s, Reachable H L st' ∧ st'.settled = Finset.univ := by
    intro n
    induction n with
    | zero =>
        intro st hreach hcard
        have hcard' : st.settled.card = (Finset.univ : Finset (V3 s)).card := by
          rw [hcardV]; omega
        have huniv : st.settled = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (le_of_eq hcard'.symm)
        exact ⟨st, hreach, huniv⟩
    | succ n ih =>
        intro st hreach hcard
        by_cases hfull : st.settled = Finset.univ
        · exact ⟨st, hreach, hfull⟩
        · have hne : ∃ c : V3 s, c ∉ st.settled := by
            by_contra h
            push Not at h
            exact hfull (Finset.eq_univ_of_forall h)
          have hinv := reachable_invariant hH hbox2 R L hLmem hreach
          obtain ⟨st', hstep⟩ := dijkstra_step_exists hH hbox2 R L hLmem hinv hne
          rcases hstep with ⟨c, x, hc, htab, hmin, hsettled, htab'⟩
          have hreach' : Reachable H L st' := Reachable.step hreach ⟨c, x, hc, htab, hmin, hsettled, htab'⟩
          have hcard' : st'.settled.card = st.settled.card + 1 := by
            rw [hsettled]
            exact Finset.card_insert_of_notMem hc
          refine ih st' hreach' ?_
          omega
  have hle : st.settled.card ≤ 3 ^ s := by
    have h := Finset.card_le_card (Finset.subset_univ st.settled)
    rwa [hcardV] at h
  exact hmain (3 ^ s - st.settled.card) st hreach (by omega)

/-! ## Main packaged theorem for `G_ε` -/

theorem flat_dijkstra_mod3 {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ} (hG : G.PosDef)
    {M : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < eps0 G M)
    (hbox : ∀ m : ℕ, 0 < m → m ≤ 8 → ∀ x : ZVec s,
      IsMinMod (Geps G M ε) m x → x ∈ box (s := s) M) :
    ∃ R : U3Rep (Geps G M ε),
      (∀ c, IsMinMod (Geps G M ε) 3 (R.toVec c) ∧ toV (R.toVec c) = c) ∧
      (∀ c u, IsMinMod (Geps G M ε) 3 u → toV u = c → u = R.toVec c) ∧
      (∀ st : DState s,
          Reachable (Geps G M ε) (Rfinset (Geps G M ε) M).toList st →
          st.settled.card ≤ 3 ^ s ∧
          DijkstraInv R (Rfinset (Geps G M ε) M).toList st ∧
          (∃ st' : DState s,
              Reachable (Geps G M ε) (Rfinset (Geps G M ε) M).toList st' ∧
              st'.settled = Finset.univ ∧
              st'.settled.card = 3 ^ s ∧
              ∀ c, st'.tab c = some (R.toVec c))) ∧
      (3 ^ s * (Rfinset (Geps G M ε) M).card < 2 * 6 ^ s) ∧
      (Fintype.card (V3 s) = 3 ^ s ∧ Fintype.card (Fin s) = s) := by
  classical
  set H : Matrix (Fin s) (Fin s) ℝ := Geps G M ε
  have hH : H.PosDef := Geps_posDef hG hε0
  have hnotie : NoTiesOnBox H M := geps_noTiesOnBox (G := G) (M := M) (ε := ε) hε0 hε
  have hbox2 : ∀ x : ZVec s, IsMinMod H 2 x → x ∈ box (s := s) M :=
    fun x hx => hbox 2 (by norm_num) (by norm_num) x hx
  have hbox3 : ∀ x : ZVec s, IsMinMod H 3 x → x ∈ box (s := s) M :=
    fun x hx => hbox 3 (by norm_num) (by norm_num) x hx
  obtain ⟨R⟩ := exists_u3Rep (H := H) hH hbox3 hnotie
  let L : List (ZVec s) := (Rfinset H M).toList
  have hLmem : ∀ r ∈ Rfinset H M, r ∈ L := by
    intro r hr
    exact Finset.mem_toList.mpr hr
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact ⟨R.isMinMod c, R.coset c⟩
  · intro c u hu huc
    exact R.unique c u hu huc
  · intro st hreach
    have hinv := reachable_invariant hH hbox2 R L hLmem hreach
    have hcard : st.settled.card ≤ 3 ^ s := by
      have h := Finset.card_le_card (Finset.subset_univ st.settled)
      rw [Finset.card_univ, card_V3] at h
      exact h
    obtain ⟨st', hreach', huniv⟩ := reachable_complete hH hbox2 R L hLmem hreach
    have hinv' := reachable_invariant hH hbox2 R L hLmem hreach'
    have hcard' : st'.settled.card = 3 ^ s := by
      rw [huniv, Finset.card_univ, card_V3]
    have htab' : ∀ c, st'.tab c = some (R.toVec c) := by
      intro c
      exact hinv'.1 c (by rw [huniv]; exact Finset.mem_univ c)
    exact ⟨hcard, hinv, ⟨st', hreach', huniv, hcard', htab'⟩⟩
  · have hRcard : (Rfinset H M).card ≤ 2 * (2 ^ s - 1) := card_Rfinset_le hH hnotie
    exact relaxation_bound (s := s) hRcard
  · exact ⟨card_V3 s, by simp⟩

/-! ## Discharging the box-membership hypothesis for `G_ε` -/

/-- `flat_dijkstra_mod3` with the box hypothesis discharged by the tight bound
`isMinMod_add_mem_box_of_boxRadius_le`: it suffices that `boxRadius G ≤ M` and
`ε < epsBoxTightOf G (D2R s M)`. -/
theorem flat_dijkstra_mod3_of_epsBoxTight {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {M : ℕ} (hM : boxRadius G ≤ M) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < eps0 G M) (hεbox : ε < epsBoxTightOf G (D2R s M)) :
    ∃ R : U3Rep (Geps G M ε),
      (∀ c, IsMinMod (Geps G M ε) 3 (R.toVec c) ∧ toV (R.toVec c) = c) ∧
      (∀ c u, IsMinMod (Geps G M ε) 3 u → toV u = c → u = R.toVec c) ∧
      (∀ st : DState s,
          Reachable (Geps G M ε) (Rfinset (Geps G M ε) M).toList st →
          st.settled.card ≤ 3 ^ s ∧
          DijkstraInv R (Rfinset (Geps G M ε) M).toList st ∧
          (∃ st' : DState s,
              Reachable (Geps G M ε) (Rfinset (Geps G M ε) M).toList st' ∧
              st'.settled = Finset.univ ∧
              st'.settled.card = 3 ^ s ∧
              ∀ c, st'.tab c = some (R.toVec c))) ∧
      (3 ^ s * (Rfinset (Geps G M ε) M).card < 2 * 6 ^ s) ∧
      (Fintype.card (V3 s) = 3 ^ s ∧ Fintype.card (Fin s) = s) := by
  refine flat_dijkstra_mod3 (G := G) (M := M) hG hε0 hε ?_
  intro m hm hm8 x hx
  exact isMinMod_add_mem_box_of_boxRadius_le (G := G) (D := D2R s M) hG
    (D2R_posDef s M) hM hε0 hεbox hm hm8 hx

/-- `flat_dijkstra_mod3` with the box hypothesis discharged by the perturbative
radius bound `boxRadius_add_le` plus `isMinMod_box_le`: it suffices that
`boxRadius G + 1 ≤ M` and `ε < epsBoxOf G (D2R s M)`. -/
theorem flat_dijkstra_mod3_of_boxRadius_add {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {M : ℕ} (hM : boxRadius G + 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < eps0 G M) (hεbox : ε < epsBoxOf G (D2R s M)) :
    ∃ R : U3Rep (Geps G M ε),
      (∀ c, IsMinMod (Geps G M ε) 3 (R.toVec c) ∧ toV (R.toVec c) = c) ∧
      (∀ c u, IsMinMod (Geps G M ε) 3 u → toV u = c → u = R.toVec c) ∧
      (∀ st : DState s,
          Reachable (Geps G M ε) (Rfinset (Geps G M ε) M).toList st →
          st.settled.card ≤ 3 ^ s ∧
          DijkstraInv R (Rfinset (Geps G M ε) M).toList st ∧
          (∃ st' : DState s,
              Reachable (Geps G M ε) (Rfinset (Geps G M ε) M).toList st' ∧
              st'.settled = Finset.univ ∧
              st'.settled.card = 3 ^ s ∧
              ∀ c, st'.tab c = some (R.toVec c))) ∧
      (3 ^ s * (Rfinset (Geps G M ε) M).card < 2 * 6 ^ s) ∧
      (Fintype.card (V3 s) = 3 ^ s ∧ Fintype.card (Fin s) = s) := by
  refine flat_dijkstra_mod3 (G := G) (M := M) hG hε0 hε ?_
  intro m hm hm8 x hx
  have hH : (Geps G M ε).PosDef := Geps_posDef hG hε0
  have hboxle : boxRadius (Geps G M ε) ≤ boxRadius G + 1 :=
    boxRadius_add_le (G := G) (D := D2R s M) hG (D2R_posDef s M) hε0 hεbox
  exact box_mono (le_trans hboxle hM) (isMinMod_box_le hH hm hm8 hx)

end

end VoronoiHalving6sFullLean4
