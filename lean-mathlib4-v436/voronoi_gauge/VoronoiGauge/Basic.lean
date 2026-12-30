import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Full-Rank Lattices, Voronoi Cells, and Strict/Weak Voronoi-Relevant Vectors

Unconditional pure-mathematics formalization for any real inner product space `E`
equipped with a basis `b : Module.Basis (Fin s) ℝ E` and its full-rank lattice
`lattice b := Submodule.span ℤ (Set.range b)`:

1. Discreteness: bounded closed balls intersect `lattice b` in finite sets.
2. Shortest-vector existence in every coset `x + (m : ℝ) • lattice b` (`m ≥ 1`).
3. Exact characterizations of `Rel b` (strict Voronoi-relevant vectors) via
   unique-up-to-sign shortest vectors in `v + 2 • lattice b`, finiteness,
   `Nat.card (Rel b) ≤ 2 * (2 ^ s - 1)`, central symmetry, spanning of `E`,
   and facet irredundancy.
4. Exact characterization of `closedVoronoi b` and `openVoronoi b` using only `Rel b`,
   plus `closedVoronoi b ∩ lattice b = {0}`.
5. Exact characterization of `RelWeak b = (2 • closedVoronoi b ∩ lattice b) \ {0}`
   via weak shortest vectors in `v + 2 • lattice b`, and proof that the disjunctive
   condition `⟪v, w⟫_ℝ < ‖w‖^2 ∨ ‖v‖ ≤ ‖v - w‖` is equivalent to `⟪v, w⟫_ℝ < ‖w‖^2`
   alone (hence characterizes `Rel b`, not `RelWeak b`).
6. Dilated cell intersections `Uk b k` and `UkOpen b k`, coset-minimization
   characterization, injectivity of `Uk b k → Fin s → ZMod (k + 1)` giving
   `|U_k| ≤ (k + 1)^s` (in particular `|U_4| ≤ 5^s`, `|U_6| ≤ 7^s`,
   `|RelWeak b| ≤ 3^s - 1`), `Rel b ⊆ Uk b 2`, and `Uk b k + Rel b ⊆ Uk b (k + 2)`.
-/

noncomputable section

namespace VoronoiGauge

open scoped InnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : ℕ}

/-- Full-rank lattice generated over `ℤ` by a basis `b : Module.Basis (Fin s) ℝ E`. -/
def lattice (b : Module.Basis (Fin s) ℝ E) : Submodule ℤ E :=
  Submodule.span ℤ (Set.range b)

/-- Closed Voronoi cell `V̄(Λ) = {x : ∀ w ∈ Λ \ {0}, 2⟨x, w⟩ ≤ ‖w‖²}`. -/
def closedVoronoi (b : Module.Basis (Fin s) ℝ E) : Set E :=
  {x | ∀ w ∈ lattice b, w ≠ 0 → 2 * ⟪x, w⟫_ℝ ≤ ‖w‖ ^ 2}

/-- Open Voronoi cell `V(Λ) = {x : ∀ w ∈ Λ \ {0}, 2⟨x, w⟩ < ‖w‖²}`. -/
def openVoronoi (b : Module.Basis (Fin s) ℝ E) : Set E :=
  {x | ∀ w ∈ lattice b, w ≠ 0 → 2 * ⟪x, w⟫_ℝ < ‖w‖ ^ 2}

/-- Strict Voronoi-relevant vectors `Rel(Λ) = {v ∈ Λ \ {0} : ∀ w ∈ Λ \ {0, v}, ⟨v, w⟩ < ‖w‖²}`. -/
def Rel (b : Module.Basis (Fin s) ℝ E) : Set E :=
  {v | v ∈ lattice b ∧ v ≠ 0 ∧ ∀ w ∈ lattice b, w ≠ 0 → w ≠ v → ⟪v, w⟫_ℝ < ‖w‖ ^ 2}

/-- Weak Voronoi-relevant vectors `Rel_weak(Λ) = {v ∈ Λ \ {0} : ∀ w ∈ Λ \ {0}, ⟨v, w⟩ ≤ ‖w‖²}`. -/
def RelWeak (b : Module.Basis (Fin s) ℝ E) : Set E :=
  {v | v ∈ lattice b ∧ v ≠ 0 ∧ ∀ w ∈ lattice b, w ≠ 0 → ⟪v, w⟫_ℝ ≤ ‖w‖ ^ 2}

/-- Dilated closed Voronoi intersection `U_k = k V̄(Λ) ∩ Λ`. -/
def Uk (b : Module.Basis (Fin s) ℝ E) (k : ℝ) : Set E :=
  (k • closedVoronoi b) ∩ (lattice b : Set E)

/-- Dilated open Voronoi intersection `U_k° = k V(Λ) ∩ Λ`. -/
def UkOpen (b : Module.Basis (Fin s) ℝ E) (k : ℝ) : Set E :=
  (k • openVoronoi b) ∩ (lattice b : Set E)

/-- Integer coordinate of a vector with respect to `b` via floor of `b.repr`. -/
def intCoord (b : Module.Basis (Fin s) ℝ E) (x : E) (i : Fin s) : ℤ :=
  ⌊b.repr x i⌋

/-- Coset map `Λ → Λ / mΛ ≅ (ZMod m)^s` via basis coordinates mod `m`. -/
def cosetMap (b : Module.Basis (Fin s) ℝ E) (m : ℕ) (x : E) : Fin s → ZMod m :=
  fun i => (intCoord b x i : ZMod m)

lemma mem_lattice_iff (b : Module.Basis (Fin s) ℝ E) {w : E} :
    w ∈ lattice b ↔ ∀ i : Fin s, ∃ n : ℤ, b.repr w i = (n : ℝ) := by
  constructor
  · intro hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩ i
      rw [b.repr_self, Finsupp.single_apply]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · intro i; exact ⟨0, by simp⟩
    · intro x y _ _ hx hy i
      obtain ⟨m, hm⟩ := hx i
      obtain ⟨n, hn⟩ := hy i
      exact ⟨m + n, by simp [hm, hn]⟩
    · intro c x _ hx i
      obtain ⟨n, hn⟩ := hx i
      refine ⟨c * n, ?_⟩
      simp [map_zsmul, hn]
  · intro h
    choose n hn using h
    have hw_eq : w = ∑ i : Fin s, n i • b i := by
      have := (b.sum_repr w).symm
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hn i, Int.cast_smul_eq_zsmul ℝ]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (n i) (Submodule.subset_span ⟨i, rfl⟩)

lemma intCoord_cast_eq (b : Module.Basis (Fin s) ℝ E) {w : E} (hw : w ∈ lattice b) (i : Fin s) :
    ((intCoord b w i : ℤ) : ℝ) = b.repr w i := by
  obtain ⟨n, hn⟩ := (mem_lattice_iff b).mp hw i
  simp [intCoord, hn]

lemma eq_of_intCoord_eq (b : Module.Basis (Fin s) ℝ E) {u v : E}
    (hu : u ∈ lattice b) (hv : v ∈ lattice b)
    (h : ∀ i : Fin s, intCoord b u i = intCoord b v i) : u = v := by
  apply b.repr.injective
  ext i
  rw [← intCoord_cast_eq b hu i, ← intCoord_cast_eq b hv i, h i]

lemma intCoord_add (b : Module.Basis (Fin s) ℝ E) {u v : E}
    (hu : u ∈ lattice b) (hv : v ∈ lattice b) (i : Fin s) :
    intCoord b (u + v) i = intCoord b u i + intCoord b v i := by
  have huv : u + v ∈ lattice b := (lattice b).add_mem hu hv
  have hcast : ((intCoord b (u + v) i : ℤ) : ℝ) = ((intCoord b u i + intCoord b v i : ℤ) : ℝ) := by
    rw [intCoord_cast_eq b huv, Int.cast_add, intCoord_cast_eq b hu, intCoord_cast_eq b hv]
    simp
  exact_mod_cast hcast

lemma intCoord_neg (b : Module.Basis (Fin s) ℝ E) {u : E}
    (hu : u ∈ lattice b) (i : Fin s) :
    intCoord b (-u) i = -intCoord b u i := by
  have hnu : -u ∈ lattice b := (lattice b).neg_mem hu
  have hcast : ((intCoord b (-u) i : ℤ) : ℝ) = ((-intCoord b u i : ℤ) : ℝ) := by
    rw [intCoord_cast_eq b hnu, Int.cast_neg, intCoord_cast_eq b hu]
    simp
  exact_mod_cast hcast

lemma intCoord_sub (b : Module.Basis (Fin s) ℝ E) {u v : E}
    (hu : u ∈ lattice b) (hv : v ∈ lattice b) (i : Fin s) :
    intCoord b (u - v) i = intCoord b u i - intCoord b v i := by
  rw [sub_eq_add_neg, intCoord_add b hu ((lattice b).neg_mem hv), intCoord_neg b hv, sub_eq_add_neg]

lemma intCoord_zero (b : Module.Basis (Fin s) ℝ E) (i : Fin s) :
    intCoord b 0 i = 0 := by
  simp [intCoord]

lemma intCoord_nat_smul (b : Module.Basis (Fin s) ℝ E) (m : ℕ) {u : E}
    (hu : u ∈ lattice b) (i : Fin s) :
    intCoord b ((m : ℝ) • u) i = (m : ℤ) * intCoord b u i := by
  have hmu : (m : ℝ) • u ∈ lattice b := by
    rw [show (m : ℝ) • u = (m : ℤ) • u by rw [← Int.cast_smul_eq_zsmul ℝ]; simp]
    exact (lattice b).smul_mem (m : ℤ) hu
  have hcast : ((intCoord b ((m : ℝ) • u) i : ℤ) : ℝ) =
      (((m : ℤ) * intCoord b u i : ℤ) : ℝ) := by
    rw [intCoord_cast_eq b hmu, Int.cast_mul, Int.cast_natCast, intCoord_cast_eq b hu]
    simp
  exact_mod_cast hcast

lemma nat_smul_mem_lattice (b : Module.Basis (Fin s) ℝ E) (m : ℕ) {w : E} (hw : w ∈ lattice b) :
    (m : ℝ) • w ∈ lattice b := by
  rw [show (m : ℝ) • w = (m : ℤ) • w by rw [← Int.cast_smul_eq_zsmul ℝ]; simp]
  exact (lattice b).smul_mem (m : ℤ) hw

lemma cosetMap_eq_iff (b : Module.Basis (Fin s) ℝ E) (m : ℕ) {u v : E}
    (hu : u ∈ lattice b) (hv : v ∈ lattice b) :
    cosetMap b m u = cosetMap b m v ↔ ∃ w ∈ lattice b, u - v = (m : ℝ) • w := by
  constructor
  · intro h
    have hdvd : ∀ i : Fin s, (m : ℤ) ∣ (intCoord b u i - intCoord b v i) := by
      intro i
      have hi : (intCoord b u i : ZMod m) = (intCoord b v i : ZMod m) := congrFun h i
      rw [← sub_eq_zero] at hi
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by push_cast; exact hi)
    choose q hq using hdvd
    refine ⟨∑ i : Fin s, q i • b i, ?_, ?_⟩
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (q i) (Submodule.subset_span ⟨i, rfl⟩)
    · apply b.repr.injective
      ext i
      have hLHS : b.repr (u - v) i = ((intCoord b u i - intCoord b v i : ℤ) : ℝ) := by
        rw [map_sub, Finsupp.sub_apply, Int.cast_sub, intCoord_cast_eq b hu, intCoord_cast_eq b hv]
      rw [hLHS, hq i, Int.cast_mul, Int.cast_natCast, map_smul, Finsupp.smul_apply, smul_eq_mul]
      congr 1
      rw [map_sum]
      rw [show (∑ j : Fin s, b.repr (q j • b j)) i = ∑ j : Fin s, b.repr (q j • b j) i by
        induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp]
      rw [Finset.sum_eq_single i]
      · rw [map_zsmul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, zsmul_eq_mul, mul_one]
      · intro j _ hji
        rw [map_zsmul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hji.symm, zsmul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  · rintro ⟨w, hw, hw_eq⟩
    funext i
    have hi : intCoord b u i - intCoord b v i = (m : ℤ) * intCoord b w i := by
      rw [← intCoord_sub b hu hv i, hw_eq, intCoord_nat_smul b m hw i]
    have hzero : ((intCoord b u i - intCoord b v i : ℤ) : ZMod m) = 0 := by
      rw [hi]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (dvd_mul_right _ _)
    push_cast at hzero
    exact sub_eq_zero.mp hzero

lemma cosetMap_surjective (b : Module.Basis (Fin s) ℝ E) (m : ℕ) [NeZero m] :
    ∀ c : Fin s → ZMod m, ∃ u ∈ lattice b, cosetMap b m u = c := by
  intro c
  refine ⟨∑ i : Fin s, ((c i).val : ℤ) • b i, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ ((c i).val : ℤ) (Submodule.subset_span ⟨i, rfl⟩)
  · funext i
    have hu : ∑ j : Fin s, ((c j).val : ℤ) • b j ∈ lattice b :=
      Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ ((c j).val : ℤ) (Submodule.subset_span ⟨j, rfl⟩)
    have hcoord : ((intCoord b (∑ j : Fin s, ((c j).val : ℤ) • b j) i : ℤ) : ℝ) =
        (((c i).val : ℤ) : ℝ) := by
      rw [intCoord_cast_eq b hu i, map_sum]
      rw [show (∑ j : Fin s, b.repr (((c j).val : ℤ) • b j)) i =
            ∑ j : Fin s, b.repr (((c j).val : ℤ) • b j) i by
        induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp]
      rw [Finset.sum_eq_single i]
      · rw [map_zsmul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, zsmul_eq_mul, mul_one]
      · intro j _ hji
        rw [map_zsmul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hji.symm, zsmul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hzi : intCoord b (∑ j : Fin s, ((c j).val : ℤ) • b j) i = ((c i).val : ℤ) := by
      exact_mod_cast hcoord
    change (intCoord b (∑ j : Fin s, ((c j).val : ℤ) • b j) i : ZMod m) = c i
    rw [hzi, Int.cast_natCast, ZMod.natCast_zmod_val]

lemma cosetMap_zero (b : Module.Basis (Fin s) ℝ E) (m : ℕ) : cosetMap b m 0 = 0 := by
  funext i; simp [cosetMap, intCoord_zero]

lemma cosetMap_add (b : Module.Basis (Fin s) ℝ E) (m : ℕ) {u v : E}
    (hu : u ∈ lattice b) (hv : v ∈ lattice b) :
    cosetMap b m (u + v) = cosetMap b m u + cosetMap b m v := by
  funext i
  simp [cosetMap, intCoord_add b hu hv i]

lemma cosetMap_neg (b : Module.Basis (Fin s) ℝ E) (m : ℕ) {u : E} (hu : u ∈ lattice b) :
    cosetMap b m (-u) = -cosetMap b m u := by
  funext i
  simp [cosetMap, intCoord_neg b hu i]

/-! ### Discreteness and Coset Shortest Vectors -/

/-- The intersection of `lattice b` with any closed norm ball `{w | ‖w‖ ≤ R}` is finite. -/
theorem lattice_ball_finite (b : Module.Basis (Fin s) ℝ E) (R : ℝ) :
    {w ∈ (lattice b : Set E) | ‖w‖ ≤ R}.Finite := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let eC : E →L[ℝ] (Fin s → ℝ) := b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  let C : ℝ := ‖eC‖
  let M : ℤ := ⌈C * max R 0⌉
  let box : Finset (Fin s → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M) M
  refine Set.Finite.of_injOn (f := fun w => intCoord b w) (t := (box : Set (Fin s → ℤ))) ?_ ?_
    box.finite_toSet
  · intro w ⟨hw, hwR⟩
    simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : |((intCoord b w i : ℤ) : ℝ)| ≤ ‖eC w‖ := by
      rw [intCoord_cast_eq b hw i]
      have : ‖eC w i‖ ≤ ‖eC w‖ := norm_le_pi_norm (eC w) i
      simpa [eC, Real.norm_eq_abs] using this
    have h2 : ‖eC w‖ ≤ C * max R 0 := by
      calc ‖eC w‖ ≤ C * ‖w‖ := eC.le_opNorm w
        _ ≤ C * max R 0 := by
          gcongr
          exact hwR.trans (le_max_left R 0)
    have h3 : |((intCoord b w i : ℤ) : ℝ)| ≤ (M : ℝ) :=
      h1.trans (h2.trans (Int.le_ceil _))
    have h4 : -(M : ℝ) ≤ (intCoord b w i : ℝ) ∧ (intCoord b w i : ℝ) ≤ (M : ℝ) := abs_le.mp h3
    exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
  · intro u ⟨hu, _⟩ v ⟨hv, _⟩ huv
    exact eq_of_intCoord_eq b hu hv fun i => congrFun huv i

/-- The intersection of `lattice b` with `{w | ‖w‖^2 ≤ B}` is finite. -/
theorem lattice_sqNorm_le_finite (b : Module.Basis (Fin s) ℝ E) (B : ℝ) :
    {w ∈ (lattice b : Set E) | ‖w‖ ^ 2 ≤ B}.Finite := by
  refine (lattice_ball_finite b (max B 0 + 1)).subset ?_
  intro w ⟨hw, hB⟩
  refine ⟨hw, ?_⟩
  have h1 : ‖w‖ ≤ max B 0 + 1 := by
    have hn : 0 ≤ ‖w‖ := norm_nonneg w
    have hB' : ‖w‖ ^ 2 ≤ max B 0 := hB.trans (le_max_left B 0)
    nlinarith
  exact h1

/-- Every coset `u₀ + mΛ` (`m ≥ 1`, `u₀ ∈ Λ`) attains its minimum squared norm. -/
theorem exists_coset_min (b : Module.Basis (Fin s) ℝ E) (m : ℕ) [NeZero m]
    (c : Fin s → ZMod m) :
    ∃ u ∈ lattice b, cosetMap b m u = c ∧
      ∀ y ∈ lattice b, cosetMap b m y = c → ‖u‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  obtain ⟨u₀, hu₀, hc₀⟩ := cosetMap_surjective b m c
  have hfin : {y ∈ (lattice b : Set E) | cosetMap b m y = c ∧ ‖y‖ ^ 2 ≤ ‖u₀‖ ^ 2}.Finite :=
    (lattice_sqNorm_le_finite b (‖u₀‖ ^ 2)).subset fun y hy => ⟨hy.1, hy.2.2⟩
  have hne : hfin.toFinset.Nonempty :=
    ⟨u₀, hfin.mem_toFinset.mpr ⟨hu₀, hc₀, le_rfl⟩⟩
  obtain ⟨u, hu_mem, hu_min⟩ := hfin.toFinset.exists_min_image (fun y => ‖y‖ ^ 2) hne
  obtain ⟨hu_lat, hu_c, _⟩ := hfin.mem_toFinset.mp hu_mem
  refine ⟨u, hu_lat, hu_c, fun y hy hyc => ?_⟩
  by_cases hle : ‖y‖ ^ 2 ≤ ‖u₀‖ ^ 2
  · exact hu_min y (hfin.mem_toFinset.mpr ⟨hy, hyc, hle⟩)
  · have hu_le : ‖u‖ ^ 2 ≤ ‖u₀‖ ^ 2 := (hfin.mem_toFinset.mp hu_mem).2.2
    linarith

/-! ### Basic Properties of `closedVoronoi`, `openVoronoi`, `Rel`, `RelWeak` -/

lemma zero_mem_closedVoronoi (b : Module.Basis (Fin s) ℝ E) : 0 ∈ closedVoronoi b := by
  intro w _ _
  simp only [inner_zero_left, mul_zero]
  positivity

lemma zero_mem_openVoronoi (b : Module.Basis (Fin s) ℝ E) : 0 ∈ openVoronoi b := by
  intro w _ hw
  simp only [inner_zero_left, mul_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr hw)

lemma closedVoronoi_neg_mem (b : Module.Basis (Fin s) ℝ E) {x : E} (hx : x ∈ closedVoronoi b) :
    -x ∈ closedVoronoi b := by
  intro w hw hw0
  have := hx (-w) ((lattice b).neg_mem hw) (neg_ne_zero.mpr hw0)
  simpa using this

lemma openVoronoi_neg_mem (b : Module.Basis (Fin s) ℝ E) {x : E} (hx : x ∈ openVoronoi b) :
    -x ∈ openVoronoi b := by
  intro w hw hw0
  have := hx (-w) ((lattice b).neg_mem hw) (neg_ne_zero.mpr hw0)
  simpa using this

lemma closedVoronoi_inter_lattice (b : Module.Basis (Fin s) ℝ E) :
    closedVoronoi b ∩ (lattice b : Set E) = {0} := by
  ext u
  constructor
  · rintro ⟨hV, hu⟩
    by_contra hu0
    have h := hV u hu hu0
    have hsq : ⟪u, u⟫_ℝ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    linarith
  · rintro rfl
    exact ⟨zero_mem_closedVoronoi b, (lattice b).zero_mem⟩

lemma openVoronoi_subset_closedVoronoi (b : Module.Basis (Fin s) ℝ E) :
    openVoronoi b ⊆ closedVoronoi b :=
  fun _ hx w hw hw0 => (hx w hw hw0).le

lemma rel_neg_mem (b : Module.Basis (Fin s) ℝ E) {v : E} (hv : v ∈ Rel b) : -v ∈ Rel b := by
  obtain ⟨hv_lat, hv0, hrel⟩ := hv
  refine ⟨(lattice b).neg_mem hv_lat, neg_ne_zero.mpr hv0, fun w hw hw0 hwv => ?_⟩
  have h1 := hrel (-w) ((lattice b).neg_mem hw) (neg_ne_zero.mpr hw0)
    (fun h => hwv (by rw [← neg_neg w, h]))
  simpa [inner_neg_left, inner_neg_right] using h1

lemma rel_subset_relWeak (b : Module.Basis (Fin s) ℝ E) : Rel b ⊆ RelWeak b := by
  rintro v ⟨hv_lat, hv0, hrel⟩
  refine ⟨hv_lat, hv0, fun w hw hw0 => ?_⟩
  by_cases hwv : w = v
  · subst hwv; rw [real_inner_self_eq_norm_sq]
  · exact (hrel w hw hw0 hwv).le

/-- Equivalence of `Rel b` with `±v` being the strictly unique shortest vectors in `v + 2Λ`. -/
theorem mem_rel_iff_unique_shortest (b : Module.Basis (Fin s) ℝ E) {v : E} :
    v ∈ Rel b ↔ v ∈ lattice b ∧ v ≠ 0 ∧
      ∀ w ∈ lattice b, w ≠ 0 → w ≠ v → ‖v‖ ^ 2 < ‖v - (2 : ℝ) • w‖ ^ 2 := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun w => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have hid : ‖v - (2 : ℝ) • w‖ ^ 2 - ‖v‖ ^ 2 = 4 * (‖w‖ ^ 2 - ⟪v, w⟫_ℝ) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      inner_smul_right]
    ring
  constructor <;> intro h <;> linarith

/-- Equivalence of `Rel b` in coset form: `±v` are the strictly unique shortest vectors in `cosetMap 2 v`. -/
theorem mem_rel_iff_coset_unique_shortest (b : Module.Basis (Fin s) ℝ E) {v : E} :
    v ∈ Rel b ↔ v ∈ lattice b ∧ v ≠ 0 ∧
      ∀ y ∈ lattice b, cosetMap b 2 y = cosetMap b 2 v → y ≠ v → y ≠ -v → ‖v‖ ^ 2 < ‖y‖ ^ 2 := by
  rw [mem_rel_iff_unique_shortest]
  refine and_congr_right fun hv_lat => and_congr_right fun _ => ?_
  constructor
  · intro h y hy hcy hyv hynv
    obtain ⟨w, hw, hw_eq⟩ := (cosetMap_eq_iff b 2 hv_lat hy).mp hcy.symm
    have hy_eq : y = v - (2 : ℝ) • w := by
      have : v - y = (2 : ℝ) • w := hw_eq
      calc y = v - (v - y) := by abel
        _ = v - (2 : ℝ) • w := by rw [this]
    have hw0 : w ≠ 0 := by
      intro hw0; subst hw0; simp at hy_eq; exact hyv hy_eq
    have hwv : w ≠ v := by
      intro hwv; subst hwv
      apply hynv
      rw [hy_eq]
      module
    rw [hy_eq]
    exact h w hw hw0 hwv
  · intro h w hw hw0 hwv
    set y : E := v - (2 : ℝ) • w
    have hy : y ∈ lattice b := (lattice b).sub_mem hv_lat (nat_smul_mem_lattice b 2 hw)
    have hcy : cosetMap b 2 y = cosetMap b 2 v := by
      refine ((cosetMap_eq_iff b 2 hv_lat hy).mpr ⟨w, hw, ?_⟩).symm
      dsimp [y]; abel
    have hyv : y ≠ v := by
      intro hEq
      have : (2 : ℝ) • w = 0 := by
        have := congrArg (v - ·) hEq
        dsimp [y] at this
        simpa using this
      exact hw0 ((smul_eq_zero.mp this).resolve_left (by norm_num))
    have hynv : y ≠ -v := by
      intro hEq
      have : (2 : ℝ) • (v - w) = 0 := by
        dsimp [y] at hEq
        have := congrArg (· + v) hEq
        simp only [neg_add_cancel] at this
        rw [show (2 : ℝ) • (v - w) = v - (2 : ℝ) • w + v by module]
        exact this
      exact hwv (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))).symm
    exact h y hy hcy hyv hynv

/-- No element of `Rel b` lies in `2Λ` (i.e., `cosetMap b 2 v ≠ 0`). -/
lemma rel_coset_ne_zero (b : Module.Basis (Fin s) ℝ E) {v : E} (hv : v ∈ Rel b) :
    cosetMap b 2 v ≠ 0 := by
  intro hc
  obtain ⟨hv_lat, hv0, hrel⟩ := hv
  have hc' : cosetMap b 2 v = cosetMap b 2 0 := by rw [hc, cosetMap_zero]
  obtain ⟨w, hw, hw_eq⟩ := (cosetMap_eq_iff b 2 hv_lat (lattice b).zero_mem).mp hc'
  rw [sub_zero] at hw_eq
  push_cast at hw_eq
  have hw0 : w ≠ 0 := by intro h; subst h; simp at hw_eq; exact hv0 hw_eq
  have hwv : w ≠ v := by
    intro h; subst h
    have : (1 : ℝ) • w = 0 := by
      calc (1 : ℝ) • w = (2 : ℝ) • w - w := by module
        _ = 0 := by rw [← hw_eq, sub_self]
    exact hv0 (by simpa using this)
  have hlt := hrel w hw hw0 hwv
  have hip : ⟪v, w⟫_ℝ = 2 * ‖w‖ ^ 2 := by
    rw [hw_eq, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  linarith

/-- Finiteness and cardinality bound `|Rel(Λ)| ≤ 2 * (2^s - 1)`. -/
theorem rel_finite_and_card_le (b : Module.Basis (Fin s) ℝ E) :
    (Rel b).Finite ∧ Nat.card (Rel b) ≤ 2 * (2 ^ s - 1) := by
  classical
  let nzCosets : Finset (Fin s → ZMod 2) := Finset.univ.erase 0
  have hnz_card : nzCosets.card = 2 ^ s - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]
  have hpick : ∀ c ∈ nzCosets, ∃ u ∈ lattice b, cosetMap b 2 u = c ∧
      ∀ y ∈ lattice b, cosetMap b 2 y = c → ‖u‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    fun c _ => exists_coset_min b 2 c
  choose rep hrep_lat hrep_c hrep_min using hpick
  let T : Finset E := nzCosets.attach.biUnion fun ⟨c, hc⟩ => {rep c hc, -rep c hc}
  have hsub : Rel b ⊆ (T : Set E) := by
    intro v hv
    have hc_mem : cosetMap b 2 v ∈ nzCosets :=
      Finset.mem_erase.mpr ⟨rel_coset_ne_zero b hv, Finset.mem_univ _⟩
    have hvs := ((mem_rel_iff_coset_unique_shortest b).mp hv).2.2
    let u := rep (cosetMap b 2 v) hc_mem
    have hu_lat : u ∈ lattice b := hrep_lat (cosetMap b 2 v) hc_mem
    have hu_c : cosetMap b 2 u = cosetMap b 2 v := hrep_c (cosetMap b 2 v) hc_mem
    have hu_le : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := hrep_min (cosetMap b 2 v) hc_mem v hv.1 rfl
    have h_or : u = v ∨ u = -v := by
      by_contra hnot
      push Not at hnot
      have hlt := hvs u hu_lat hu_c hnot.1 hnot.2
      linarith
    simp only [Finset.mem_coe, T, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨⟨cosetMap b 2 v, hc_mem⟩, ?_⟩
    rcases h_or with h | h
    · left; exact h.symm
    · right; change v = -u; rw [h, neg_neg]
  have hfin : (Rel b).Finite := T.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have hT_card : T.card ≤ 2 * (2 ^ s - 1) := by
    calc T.card
        ≤ ∑ x ∈ nzCosets.attach, ({rep x.1 x.2, -rep x.1 x.2} : Finset E).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ nzCosets.attach, 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact Finset.card_le_two
      _ = nzCosets.card * 2 := by simp
      _ = 2 * (2 ^ s - 1) := by rw [hnz_card, mul_comm]
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  have hle : hfin.toFinset.card ≤ T.card := by
    refine Finset.card_le_card fun v hv => ?_
    exact Finset.mem_coe.mp (hsub (hfin.mem_toFinset.mp hv))
  exact hle.trans hT_card

theorem rel_finite (b : Module.Basis (Fin s) ℝ E) : (Rel b).Finite :=
  (rel_finite_and_card_le b).1

theorem rel_card_le (b : Module.Basis (Fin s) ℝ E) :
    (rel_finite b).toFinset.card ≤ 2 * (2 ^ s - 1) := by
  have := (rel_finite_and_card_le b).2
  rwa [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (rel_finite b)] at this

/-- Elementary descent induction on lattice vectors ordered by squared norm:
every nonzero `w ∈ Λ` satisfies any predicate closed under orthogonal-or-acute splitting
and holding on `Rel b`. -/
lemma lattice_rel_induction (b : Module.Basis (Fin s) ℝ E) {P : E → Prop}
    (hrel : ∀ v ∈ Rel b, P v)
    (hsplit : ∀ w u : E, w ∈ lattice b → u ∈ lattice b → u ≠ 0 → u ≠ w →
      ‖u‖ ^ 2 ≤ ⟪w, u⟫_ℝ → P u → P (w - u) → P w) :
    ∀ w ∈ lattice b, w ≠ 0 → P w := by
  suffices h : ∀ n : ℕ, ∀ w ∈ lattice b, w ≠ 0 →
      (lattice_sqNorm_le_finite b (‖w‖ ^ 2)).toFinset.card ≤ n → P w by
    intro w hw hw0
    exact h _ w hw hw0 le_rfl
  intro n
  induction n with
  | zero =>
    intro w hw _ hcard
    have hmem : w ∈ (lattice_sqNorm_le_finite b (‖w‖ ^ 2)).toFinset :=
      (lattice_sqNorm_le_finite b (‖w‖ ^ 2)).mem_toFinset.mpr ⟨hw, le_rfl⟩
    have hpos : 0 < (lattice_sqNorm_le_finite b (‖w‖ ^ 2)).toFinset.card :=
      Finset.card_pos.mpr ⟨w, hmem⟩
    omega
  | succ n ih =>
    intro w hw hw0 hcard
    by_cases hw_rel : w ∈ Rel b
    · exact hrel w hw_rel
    · have hex : ∃ u ∈ lattice b, u ≠ 0 ∧ u ≠ w ∧ ‖u‖ ^ 2 ≤ ⟪w, u⟫_ℝ := by
        by_contra hall
        push Not at hall
        exact hw_rel ⟨hw, hw0, hall⟩
      obtain ⟨u, hu, hu0, huw, hge⟩ := hex
      have hu'_lat : w - u ∈ lattice b := (lattice b).sub_mem hw hu
      have hu'0 : w - u ≠ 0 := sub_ne_zero.mpr huw.symm
      have hu_lt : ‖u‖ ^ 2 < ‖w‖ ^ 2 := by
        have h1 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real w u
        have hpos : 0 < ‖w - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu'0)
        linarith
      have hu'_lt : ‖w - u‖ ^ 2 < ‖w‖ ^ 2 := by
        have h1 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real w u
        have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
        linarith
      have hcard_lt : ∀ z ∈ lattice b, ‖z‖ ^ 2 < ‖w‖ ^ 2 →
          (lattice_sqNorm_le_finite b (‖z‖ ^ 2)).toFinset.card ≤ n := by
        intro z _ hz
        have hss : (lattice_sqNorm_le_finite b (‖z‖ ^ 2)).toFinset ⊂
            (lattice_sqNorm_le_finite b (‖w‖ ^ 2)).toFinset := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro t ht
            obtain ⟨ht_lat, ht_le⟩ := (lattice_sqNorm_le_finite b (‖z‖ ^ 2)).mem_toFinset.mp ht
            exact (lattice_sqNorm_le_finite b (‖w‖ ^ 2)).mem_toFinset.mpr ⟨ht_lat, ht_le.trans hz.le⟩
          · intro heq
            have hw_in : w ∈ (lattice_sqNorm_le_finite b (‖w‖ ^ 2)).toFinset :=
              (lattice_sqNorm_le_finite b (‖w‖ ^ 2)).mem_toFinset.mpr ⟨hw, le_rfl⟩
            rw [← heq] at hw_in
            have := ((lattice_sqNorm_le_finite b (‖z‖ ^ 2)).mem_toFinset.mp hw_in).2
            linarith
        have hlt_c := Finset.card_lt_card hss
        omega
      exact hsplit w u hw hu hu0 huw hge
        (ih u hu hu0 (hcard_lt u hu hu_lt))
        (ih (w - u) hu'_lat hu'0 (hcard_lt (w - u) hu'_lat hu'_lt))

/-- `closedVoronoi b` is completely characterized by the finite set `Rel b`. -/
theorem mem_closedVoronoi_iff_rel (b : Module.Basis (Fin s) ℝ E) {x : E} :
    x ∈ closedVoronoi b ↔ ∀ v ∈ Rel b, 2 * ⟪x, v⟫_ℝ ≤ ‖v‖ ^ 2 := by
  constructor
  · intro hx v hv; exact hx v hv.1 hv.2.1
  · intro hx w hw hw0
    refine lattice_rel_induction b (P := fun z => 2 * ⟪x, z⟫_ℝ ≤ ‖z‖ ^ 2) hx ?_ w hw hw0
    intro z u _ _ _ _ hge hu hu'
    have hsum : ‖u‖ ^ 2 + ‖z - u‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      have h1 : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real z u
      linarith
    have hlin : ⟪x, z⟫_ℝ = ⟪x, u⟫_ℝ + ⟪x, z - u⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    linarith

/-- `openVoronoi b` is completely characterized by the finite set `Rel b`. -/
theorem mem_openVoronoi_iff_rel (b : Module.Basis (Fin s) ℝ E) {x : E} :
    x ∈ openVoronoi b ↔ ∀ v ∈ Rel b, 2 * ⟪x, v⟫_ℝ < ‖v‖ ^ 2 := by
  constructor
  · intro hx v hv; exact hx v hv.1 hv.2.1
  · intro hx
    let R := (rel_finite b).toFinset
    let posR := R.filter fun v => 0 < ⟪x, v⟫_ℝ
    obtain ⟨t, ht_gt, ht_bound⟩ : ∃ t : ℝ, 1 < t ∧ ∀ v ∈ Rel b, 2 * ⟪t • x, v⟫_ℝ ≤ ‖v‖ ^ 2 := by
      by_cases hne : posR.Nonempty
      · let f : E → ℝ := fun v => ‖v‖ ^ 2 / (2 * ⟪x, v⟫_ℝ)
        let t := posR.inf' hne f
        have ht_gt : 1 < t := by
          rw [Finset.lt_inf'_iff]
          intro v hv
          have hvR : v ∈ Rel b := (rel_finite b).mem_toFinset.mp (Finset.mem_filter.mp hv).1
          have hpos : 0 < 2 * ⟪x, v⟫_ℝ := by linarith [(Finset.mem_filter.mp hv).2]
          dsimp [f]
          rw [one_lt_div hpos]
          exact hx v hvR
        refine ⟨t, ht_gt, fun v hv => ?_⟩
        rw [inner_smul_left]
        simp only [conj_trivial]
        by_cases hpos : 0 < ⟪x, v⟫_ℝ
        · have hmem : v ∈ posR := Finset.mem_filter.mpr ⟨(rel_finite b).mem_toFinset.mpr hv, hpos⟩
          have hle : t ≤ f v := Finset.inf'_le f hmem
          have hd : 0 < 2 * ⟪x, v⟫_ℝ := by linarith
          calc 2 * (t * ⟪x, v⟫_ℝ) = t * (2 * ⟪x, v⟫_ℝ) := by ring
            _ ≤ f v * (2 * ⟪x, v⟫_ℝ) := by gcongr
            _ = ‖v‖ ^ 2 := by dsimp [f]; field_simp
        · push Not at hpos
          have ht0 : 0 ≤ t := by linarith
          have h1 : 2 * (t * ⟪x, v⟫_ℝ) ≤ 0 := by nlinarith
          have h2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
          linarith
      · refine ⟨2, by norm_num, fun v hv => ?_⟩
        have hnp : ⟪x, v⟫_ℝ ≤ 0 := by
          by_contra h
          push Not at h
          exact hne ⟨v, Finset.mem_filter.mpr ⟨(rel_finite b).mem_toFinset.mpr hv, h⟩⟩
        rw [inner_smul_left]
        simp only [conj_trivial]
        nlinarith [sq_nonneg ‖v‖]
    have htx : t • x ∈ closedVoronoi b := (mem_closedVoronoi_iff_rel b).mpr ht_bound
    intro w hw hw0
    have h1 := htx w hw hw0
    rw [inner_smul_left] at h1
    simp only [conj_trivial] at h1
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    nlinarith

/-- `Rel b` spans `E` over `ℝ`. -/
theorem rel_span_top (b : Module.Basis (Fin s) ℝ E) :
    Submodule.span ℝ (Rel b) = ⊤ := by
  have hlat : ∀ w ∈ lattice b, w ∈ Submodule.span ℝ (Rel b) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; exact Submodule.zero_mem _
    · refine lattice_rel_induction b (P := fun z => z ∈ Submodule.span ℝ (Rel b))
        (fun v hv => Submodule.subset_span hv) ?_ w hw hw0
      intro z u _ _ _ _ _ hu hu'
      have : z = u + (z - u) := by abel
      rw [this]
      exact Submodule.add_mem _ hu hu'
  rw [eq_top_iff, ← b.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact hlat (b i) (Submodule.subset_span ⟨i, rfl⟩)

/-- For `s ≥ 1`, `Rel b` is nonempty. -/
theorem rel_nonempty (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s) : (Rel b).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have htop := rel_span_top b
  rw [hemp, Submodule.span_empty] at htop
  have hmem : b ⟨0, hs⟩ ∈ (⊥ : Submodule ℝ E) := by rw [htop]; trivial
  exact b.ne_zero ⟨0, hs⟩ ((Submodule.mem_bot ℝ).mp hmem)

/-- Every `v ∈ Rel b` is facet-irredundant: `v / 2 ∈ closedVoronoi b` lies on the
hyperplane `2⟨x, v⟩ = ‖v‖²` and strictly satisfies all other Voronoi inequalities. -/
theorem rel_irredundant (b : Module.Basis (Fin s) ℝ E) {v : E} (hv : v ∈ Rel b) :
    ((2⁻¹ : ℝ) • v) ∈ closedVoronoi b ∧
    2 * ⟪(2⁻¹ : ℝ) • v, v⟫_ℝ = ‖v‖ ^ 2 ∧
    ∀ w ∈ lattice b, w ≠ 0 → w ≠ v → 2 * ⟪(2⁻¹ : ℝ) • v, w⟫_ℝ < ‖w‖ ^ 2 := by
  obtain ⟨hv_lat, hv0, hrel⟩ := hv
  have hstrict : ∀ w ∈ lattice b, w ≠ 0 → w ≠ v → 2 * ⟪(2⁻¹ : ℝ) • v, w⟫_ℝ < ‖w‖ ^ 2 := by
    intro w hw hw0 hwv
    rw [inner_smul_left]; simp only [conj_trivial]
    linarith [hrel w hw hw0 hwv]
  have heq : 2 * ⟪(2⁻¹ : ℝ) • v, v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [inner_smul_left]; simp only [conj_trivial]
    rw [real_inner_self_eq_norm_sq]; ring
  refine ⟨fun w hw hw0 => ?_, heq, hstrict⟩
  by_cases hwv : w = v
  · subst hwv; exact heq.le
  · exact (hstrict w hw hw0 hwv).le

/-- Weak relevance characterization: `RelWeak b = (2 • closedVoronoi b ∩ Λ) \ {0}`. -/
theorem mem_relWeak_iff_two_voronoi (b : Module.Basis (Fin s) ℝ E) {v : E} :
    v ∈ RelWeak b ↔ v ∈ Uk b 2 ∧ v ≠ 0 := by
  constructor
  · rintro ⟨hv_lat, hv0, hrel⟩
    refine ⟨⟨?_, hv_lat⟩, hv0⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 : ℝ) ≠ 0)]
    intro w hw hw0
    rw [inner_smul_left]; simp only [conj_trivial]
    linarith [hrel w hw hw0]
  · rintro ⟨⟨hV, hv_lat⟩, hv0⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 : ℝ) ≠ 0)] at hV
    refine ⟨hv_lat, hv0, fun w hw hw0 => ?_⟩
    have h := hV w hw hw0
    rw [inner_smul_left] at h; simp only [conj_trivial] at h
    linarith

/-- Disjunctive weak-relevance typo audit: for `w ≠ 0`,
`⟪v, w⟫_ℝ < ‖w‖² ∨ ‖v‖ ≤ ‖v - w‖` is logically equivalent to `⟪v, w⟫_ℝ < ‖w‖²` alone. -/
theorem disjunctive_rel_iff_strict (v w : E) (hw : w ≠ 0) :
    (⟪v, w⟫_ℝ < ‖w‖ ^ 2 ∨ ‖v‖ ≤ ‖v - w‖) ↔ ⟪v, w⟫_ℝ < ‖w‖ ^ 2 := by
  constructor
  · rintro (h | h)
    · exact h
    · have hsq : ‖v‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by gcongr
      rw [norm_sub_sq_real] at hsq
      have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      linarith
  · exact Or.inl

/-! ### Dilated Cells `U_k`, Coset Minimization, Cardinality Bound, and Sumset Inclusion -/

lemma mem_uk_iff (b : Module.Basis (Fin s) ℝ E) {k : ℝ} (hk : 0 ≤ k) {u : E} :
    u ∈ Uk b k ↔ u ∈ lattice b ∧ ∀ w ∈ lattice b, w ≠ 0 → 2 * ⟪u, w⟫_ℝ ≤ k * ‖w‖ ^ 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    constructor
    · rintro ⟨⟨x, _, rfl⟩, hu⟩
      simp only [zero_smul] at hu ⊢
      exact ⟨hu, fun w _ _ => by simp⟩
    · rintro ⟨hu, h⟩
      have hu0 : u = 0 := by
        by_contra hne
        have := h u hu hne
        rw [real_inner_self_eq_norm_sq, zero_mul] at this
        have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        linarith
      subst hu0
      exact ⟨⟨0, zero_mem_closedVoronoi b, by simp⟩, hu⟩
  · have hkp : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
    constructor
    · rintro ⟨hV, hu⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk0] at hV
      refine ⟨hu, fun w hw hw0 => ?_⟩
      have h := hV w hw hw0
      rw [inner_smul_left] at h; simp only [conj_trivial] at h
      calc 2 * ⟪u, w⟫_ℝ = k * (2 * (k⁻¹ * ⟪u, w⟫_ℝ)) := by field_simp
        _ ≤ k * ‖w‖ ^ 2 := by gcongr
    · rintro ⟨hu, h⟩
      refine ⟨?_, hu⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk0]
      intro w hw hw0
      rw [inner_smul_left]; simp only [conj_trivial]
      have h1 := h w hw hw0
      calc 2 * (k⁻¹ * ⟪u, w⟫_ℝ) = k⁻¹ * (2 * ⟪u, w⟫_ℝ) := by ring
        _ ≤ k⁻¹ * (k * ‖w‖ ^ 2) := by gcongr
        _ = ‖w‖ ^ 2 := by field_simp

lemma mem_ukOpen_iff (b : Module.Basis (Fin s) ℝ E) {k : ℝ} (hk : 0 < k) {u : E} :
    u ∈ UkOpen b k ↔ u ∈ lattice b ∧ ∀ w ∈ lattice b, w ≠ 0 → 2 * ⟪u, w⟫_ℝ < k * ‖w‖ ^ 2 := by
  constructor
  · rintro ⟨hV, hu⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk.ne'] at hV
    refine ⟨hu, fun w hw hw0 => ?_⟩
    have h := hV w hw hw0
    rw [inner_smul_left] at h; simp only [conj_trivial] at h
    calc 2 * ⟪u, w⟫_ℝ = k * (2 * (k⁻¹ * ⟪u, w⟫_ℝ)) := by field_simp
      _ < k * ‖w‖ ^ 2 := by gcongr
  · rintro ⟨hu, h⟩
    refine ⟨?_, hu⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk.ne']
    intro w hw hw0
    rw [inner_smul_left]; simp only [conj_trivial]
    have h1 := h w hw hw0
    calc 2 * (k⁻¹ * ⟪u, w⟫_ℝ) = k⁻¹ * (2 * ⟪u, w⟫_ℝ) := by ring
      _ < k⁻¹ * (k * ‖w‖ ^ 2) := by gcongr
      _ = ‖w‖ ^ 2 := by field_simp

lemma zero_mem_uk (b : Module.Basis (Fin s) ℝ E) {k : ℝ} (hk : 0 ≤ k) : 0 ∈ Uk b k :=
  (mem_uk_iff b hk).mpr ⟨(lattice b).zero_mem, fun w _ _ => by
    simp only [inner_zero_left, mul_zero]; positivity⟩

lemma uk_neg_mem (b : Module.Basis (Fin s) ℝ E) {k : ℝ} {u : E} (hu : u ∈ Uk b k) :
    -u ∈ Uk b k := by
  obtain ⟨⟨x, hx, rfl⟩, hu_lat⟩ := hu
  refine ⟨⟨-x, closedVoronoi_neg_mem b hx, smul_neg k x⟩, (lattice b).neg_mem hu_lat⟩

/-- For integer `k ≥ 1`, `U_k` is exactly the union of all shortest (including tied)
representatives of all cosets of `Λ / kΛ`. -/
theorem mem_uk_iff_coset_min (b : Module.Basis (Fin s) ℝ E) {k : ℕ} (hk : 1 ≤ k) {u : E} :
    u ∈ Uk b (k : ℝ) ↔ u ∈ lattice b ∧
      ∀ y ∈ lattice b, cosetMap b k y = cosetMap b k u → ‖u‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  rw [mem_uk_iff b hk_pos.le]
  refine and_congr_right fun hu_lat => ?_
  constructor
  · intro h y hy hcy
    obtain ⟨w, hw, hw_eq⟩ := (cosetMap_eq_iff b k hu_lat hy).mp hcy.symm
    have hy_eq : y = u - (k : ℝ) • w := by
      calc y = u - (u - y) := by abel
        _ = u - (k : ℝ) • w := by rw [hw_eq]
    rw [hy_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hk_pos.le, inner_smul_right]
    by_cases hw0 : w = 0
    · subst hw0; simp
    · have h1 := h w hw hw0
      nlinarith
  · intro h w hw hw0
    set y : E := u - (k : ℝ) • w
    have hy : y ∈ lattice b := (lattice b).sub_mem hu_lat (nat_smul_mem_lattice b k hw)
    have hcy : cosetMap b k y = cosetMap b k u := by
      refine ((cosetMap_eq_iff b k hu_lat hy).mpr ⟨w, hw, ?_⟩).symm
      dsimp [y]; abel
    have hle := h y hy hcy
    dsimp [y] at hle
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hk_pos.le, inner_smul_right] at hle
    nlinarith

/-- For integer `k ≥ 1`, `U_k°` is exactly the set of strictly unique coset minimizers. -/
theorem mem_ukOpen_iff_coset_unique_min (b : Module.Basis (Fin s) ℝ E) {k : ℕ} (hk : 1 ≤ k) {u : E} :
    u ∈ UkOpen b (k : ℝ) ↔ u ∈ lattice b ∧
      ∀ y ∈ lattice b, cosetMap b k y = cosetMap b k u → y ≠ u → ‖u‖ ^ 2 < ‖y‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  rw [mem_ukOpen_iff b hk_pos]
  refine and_congr_right fun hu_lat => ?_
  constructor
  · intro h y hy hcy hyu
    obtain ⟨w, hw, hw_eq⟩ := (cosetMap_eq_iff b k hu_lat hy).mp hcy.symm
    have hy_eq : y = u - (k : ℝ) • w := by
      calc y = u - (u - y) := by abel
        _ = u - (k : ℝ) • w := by rw [hw_eq]
    have hw0 : w ≠ 0 := by intro hw0; subst hw0; simp at hy_eq; exact hyu hy_eq
    rw [hy_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hk_pos.le, inner_smul_right]
    have h1 := h w hw hw0
    nlinarith
  · intro h w hw hw0
    set y : E := u - (k : ℝ) • w
    have hy : y ∈ lattice b := (lattice b).sub_mem hu_lat (nat_smul_mem_lattice b k hw)
    have hcy : cosetMap b k y = cosetMap b k u := by
      refine ((cosetMap_eq_iff b k hu_lat hy).mpr ⟨w, hw, ?_⟩).symm
      dsimp [y]; abel
    have hyu : y ≠ u := by
      intro hEq
      have : (k : ℝ) • w = 0 := by
        have := congrArg (u - ·) hEq
        dsimp [y] at this; simpa using this
      exact hw0 ((smul_eq_zero.mp this).resolve_left hk_pos.ne')
    have hlt := h y hy hcy hyu
    dsimp [y] at hlt
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hk_pos.le, inner_smul_right] at hlt
    nlinarith

/-- Cardinality bound: `cosetMap b (k + 1)` is injective on `Uk b k`, hence `U_k` is finite
and `|U_k| ≤ (k + 1)^s`. -/
theorem uk_finite_and_card_le (b : Module.Basis (Fin s) ℝ E) (k : ℕ) :
    (Uk b (k : ℝ)).Finite ∧ Nat.card (Uk b (k : ℝ)) ≤ (k + 1) ^ s := by
  have hinj : Set.InjOn (cosetMap b (k + 1)) (Uk b (k : ℝ)) := by
    intro x hx y hy hxy
    have hx_lat : x ∈ lattice b := hx.2
    have hy_lat : y ∈ lattice b := hy.2
    obtain ⟨w, hw, hw_eq⟩ := (cosetMap_eq_iff b (k + 1) hx_lat hy_lat).mp hxy
    have hx' := (mem_uk_iff b (Nat.cast_nonneg k)).mp hx
    have hny' := (mem_uk_iff b (Nat.cast_nonneg k)).mp (uk_neg_mem b hy)
    by_contra hne
    have hw0 : w ≠ 0 := by
      intro h; subst h; simp at hw_eq; exact hne (sub_eq_zero.mp hw_eq)
    have h1 := hx'.2 w hw hw0
    have h2 := hny'.2 w hw hw0
    have hadd : 2 * ⟪x - y, w⟫_ℝ ≤ 2 * (k : ℝ) * ‖w‖ ^ 2 := by
      have : ⟪x - y, w⟫_ℝ = ⟪x, w⟫_ℝ + ⟪-y, w⟫_ℝ := by
        rw [sub_eq_add_neg, inner_add_left]
      linarith
    rw [hw_eq, inner_smul_left, real_inner_self_eq_norm_sq] at hadd
    simp only [conj_trivial, Nat.cast_add, Nat.cast_one] at hadd
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    nlinarith
  have hfin : (Uk b (k : ℝ)).Finite :=
    Set.Finite.of_injOn (Set.mapsTo_univ _ _) hinj (Set.toFinite (Set.univ : Set (Fin s → ZMod (k + 1))))
  refine ⟨hfin, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  calc hfin.toFinset.card
      = (hfin.toFinset.image (cosetMap b (k + 1))).card := by
        rw [Finset.card_image_of_injOn]
        intro x hx y hy
        exact hinj (hfin.mem_toFinset.mp hx) (hfin.mem_toFinset.mp hy)
    _ ≤ (Finset.univ : Finset (Fin s → ZMod (k + 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = (k + 1) ^ s := by
        rw [Finset.card_univ, Fintype.card_pi]
        simp [ZMod.card]

theorem uk_finite (b : Module.Basis (Fin s) ℝ E) (k : ℕ) : (Uk b (k : ℝ)).Finite :=
  (uk_finite_and_card_le b k).1

theorem uk_card_le (b : Module.Basis (Fin s) ℝ E) (k : ℕ) :
    (uk_finite b k).toFinset.card ≤ (k + 1) ^ s := by
  have := (uk_finite_and_card_le b k).2
  rwa [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (uk_finite b k)] at this

/-- Weak-relevance cardinality bound: `|Rel_weak(Λ)| ≤ 3^s - 1`. -/
theorem relWeak_finite_and_card_le (b : Module.Basis (Fin s) ℝ E) :
    (RelWeak b).Finite ∧ Nat.card (RelWeak b) ≤ 3 ^ s - 1 := by
  classical
  have hsub : RelWeak b ⊆ Uk b (2 : ℝ) \ {0} := by
    intro v hv
    have := (mem_relWeak_iff_two_voronoi b).mp hv
    exact ⟨this.1, this.2⟩
  have hfin : (RelWeak b).Finite := ((uk_finite b 2).subset Set.sdiff_subset).subset hsub
  refine ⟨hfin, ?_⟩
  have h0 : (0 : E) ∈ (uk_finite b 2).toFinset :=
    (uk_finite b 2).mem_toFinset.mpr (zero_mem_uk b (by norm_num))
  have hle : hfin.toFinset.card ≤ ((uk_finite b 2).toFinset.erase 0).card := by
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨hvU, hv0⟩ := hsub (hfin.mem_toFinset.mp hv)
    exact Finset.mem_erase.mpr ⟨hv0, (uk_finite b 2).mem_toFinset.mpr hvU⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  calc hfin.toFinset.card
      ≤ ((uk_finite b 2).toFinset.erase 0).card := hle
    _ = (uk_finite b 2).toFinset.card - 1 := Finset.card_erase_of_mem h0
    _ ≤ (2 + 1) ^ s - 1 := Nat.sub_le_sub_right (uk_card_le b 2) 1
    _ = 3 ^ s - 1 := by norm_num

/-- Every strict Voronoi-relevant vector lies in `U_2`. -/
theorem rel_subset_u2 (b : Module.Basis (Fin s) ℝ E) : Rel b ⊆ Uk b 2 :=
  fun _ hv => ((mem_relWeak_iff_two_voronoi b).mp (rel_subset_relWeak b hv)).1

/-- `U_k + Rel(Λ) ⊆ U_{k+2}` for every real `k ≥ 0`. -/
theorem uk_add_rel_subset (b : Module.Basis (Fin s) ℝ E) {k : ℝ} (hk : 0 ≤ k)
    {u v : E} (hu : u ∈ Uk b k) (hv : v ∈ Rel b) : u + v ∈ Uk b (k + 2) := by
  have hu' := (mem_uk_iff b hk).mp hu
  have hv' := (mem_uk_iff b (by norm_num : (0 : ℝ) ≤ 2)).mp (rel_subset_u2 b hv)
  refine (mem_uk_iff b (by linarith)).mpr ⟨(lattice b).add_mem hu'.1 hv'.1, fun w hw hw0 => ?_⟩
  rw [inner_add_left]
  linarith [hu'.2 w hw hw0, hv'.2 w hw hw0]

/-- In particular, `|U_4| ≤ 5^s`, `|U_6| ≤ 7^s`, and `U_4 + Rel(Λ) ⊆ U_6`. -/
theorem u4_card_le (b : Module.Basis (Fin s) ℝ E) :
    (uk_finite b 4).toFinset.card ≤ 5 ^ s := by
  simpa using uk_card_le b 4

theorem u6_card_le (b : Module.Basis (Fin s) ℝ E) :
    (uk_finite b 6).toFinset.card ≤ 7 ^ s := by
  simpa using uk_card_le b 6

theorem u4_add_rel_subset_u6 (b : Module.Basis (Fin s) ℝ E)
    {u v : E} (hu : u ∈ Uk b 4) (hv : v ∈ Rel b) : u + v ∈ Uk b 6 := by
  have := uk_add_rel_subset b (k := 4) (by norm_num) hu hv
  norm_num at this
  exact this

end VoronoiGauge
